import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 78 by 78 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical78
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
namespace ToroidalSide78Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (78*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 78+15 ∧ 3*(3*t+4*q) ≤ 78+8 ∧ 3*p+2*(3*t+4*q) ≤ 78+1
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

end ToroidalSide78Strong
end

section
namespace ToroidalSide78Irreducible
open ToroidalSide78Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 64 then 1 else if word < 1152921504606846976 then 10 else 78

def width (word t q : ℕ) : ℕ :=
  if t < 10 ∧ t+10*q < spanCells word then (word >>> (6*(t+10*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=78-r-2*p-3*t-4*q
  [78-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=78-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 78 ∧ (q=0 ∨ bound < 78*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 78*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 78*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((78*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(78*(e:ℤ)-a*x)+(b:ℤ)*(78*f-a*y)+(c:ℤ)*(78*g-a*p)+(d:ℤ)*(78*k-a*t)+(u:ℤ)*(78*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=78-(a+rest.sum)-2*p-3*t-4*q
  let x:=78-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 78 ∧ (q=0 ∨ bound < 78*u) := of_decide_eq_true ok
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
  have sc : 78*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((78*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 78*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 78*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [78-a,a,0,0,0]) : Wins (a::rest) [78,0,0,0,0] := by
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
  change Wins rest [78-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=78)
    (later : ∀ f : ℕ, f ≤ b*a/78 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [78,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 78-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 78*f ≤ b*a := by
    change score 4 b [78-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((78*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [78-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [78-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [78] [78,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,78,0,0,0] = true)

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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (9*(p+27*(t+10*q))))%512)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (9*(p+27*(t+10*q))))%512)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide78Irreducible

end

section
namespace ToroidalSide78Irreducible
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,2,0,0),(1,2,1,0),(1,1,2,0),(1,1,1,5),(1,1,9,0),(1,1,8,0),(1,1,1,6),(1,2,2,0),(1,1,1,7),(1,1,7,0),(1,1,1,8),(1,1,1,4),(1,1,1,9),(1,1,1,11),(1,1,1,10),(1,1,1,12),(1,1,1,13),(1,2,3,0),(1,1,10,0),(1,1,6,0),(1,3,0,0),(1,2,1,8),(1,2,1,9),(1,2,1,7),(1,1,1,14),(1,1,11,0),(1,2,1,11),(1,1,1,15),(1,2,1,10),(1,2,1,6),(1,2,6,0),(1,1,1,16),(1,2,1,12),(1,2,1,5),(1,3,2,0),(1,1,1,17),(1,1,2,7),(1,1,2,6),(1,2,8,0),(1,2,9,0),(1,1,2,8),(1,2,2,6),(1,2,7,0),(1,2,1,13),(1,3,2,8),(1,1,2,5),(1,2,2,7),(1,2,3,5),(1,3,2,5),(1,2,3,12),(1,3,2,10),(1,2,2,8),(1,2,2,5),(1,2,10,0),(2,3,14,0),(1,1,1,20),(1,1,2,9),(1,3,2,6),(1,1,1,18),(1,2,2,10),(1,3,2,13),(1,2,3,10),(1,3,2,7),(1,1,2,10),(1,3,2,11),(1,2,3,11),(1,2,3,9),(1,2,3,8),(1,3,3,6),(1,2,1,4),(1,1,5,0),(1,3,7,0),(1,3,6,0),(1,1,12,0),(1,2,11,0),(2,3,0,0),(2,3,16,0),(1,2,1,14),(1,1,1,23),(1,1,1,19),(1,3,2,15),(1,3,3,9),(1,1,4,0),(2,3,18,0),(2,3,20,0),(1,2,2,12),(1,2,3,13),(1,3,2,9),(1,3,3,8),(1,1,13,0),(65,78,1,0),(468,546,1,0),(1,3,2,18),(1,1,1,21),(1,1,2,11),(1,3,2,17),(1,3,2,16),(1,3,2,12),(1,1,0,6),(1,2,3,7),(1,1,0,4),(1,1,0,5),(1,2,4,0),(2,5,14,0),(2,3,22,0),(3,4,18,0),(3,4,21,0),(2,3,12,0),(249,350,808,0),(198,319,726,0),(95,117,323,0),(84,137,352,0),(71,77,221,0),(256,318,753,0),(49,72,170,0),(267,354,543,0),(404,581,685,0),(201,276,165,0),(148,173,198,0),(685,1007,733,0),(404,536,274,0),(768,1115,731,0),(9,12,1,0),(30,42,108,0),(35,48,115,0),(36,48,1,0),(36,54,84,0),(4,12,10,0),(14,20,1,0),(32,42,59,0),(8,11,1,0),(72,90,126,0),(79,104,125,0),(15,20,29,0),(6,8,1,0),(66,79,114,0),(60,72,120,0),(30,43,70,0),(30,40,59,0),(95,136,148,0),(28,34,51,0),(97,116,109,0),(33,44,43,0),(39,65,51,0),(96,120,84,0),(90,108,90,0),(45,60,56,0),(168,264,204,0),(68,121,79,0),(15,21,1,0),(50,74,102,0),(20,29,58,0),(39,52,1,0),(75,103,140,0),(47,75,117,0),(29,33,1,0),(44,63,72,0),(119,166,258,0),(97,153,190,0),(38,46,1,0),(129,164,177,0),(112,156,244,0),(86,138,182,0),(56,74,79,0),(129,174,225,0),(46,73,86,0),(41,59,81,0),(72,108,78,0),(196,296,257,0),(94,161,141,0),(346,516,778,0),(624,780,780,0),(682,837,1273,0),(313,434,626,0),(390,468,780,0),(624,780,1248,0),(618,865,1237,0),(313,360,626,0),(1026,1316,1351,0),(136,174,299,0),(36,45,48,0),(74,108,159,0),(135,197,270,0),(397,623,841,0),(309,411,455,0),(159,239,317,0),(80,84,118,0),(28,31,44,0),(108,136,216,0),(780,1092,1,0),(780,1014,1,0),(1739,4962,1222,0),(220,306,189,0),(474,562,219,0),(496,1331,323,0),(267,631,196,0),(1,2,1,15),(11907,18522,63,154666),(8757,12159,63,108991),(6552,10647,11088,84736),(1,2,2,14),(15876,33075,7938,206326),(12285,30429,8190,159076),(14175,43974,13230,182386),(1,1,1,24),(358,477,356,0),(804,1179,366,0),(348,441,243,0),(750,1276,582,0),(276,759,515,0),(311,1170,585,0),(195,1,429,0),(18432,26624,64,217281),(1536,2048,64,17473),(18432,22528,64,201153),(14656,21888,19136,170689),(8384,16128,4544,99905),(7488,17920,7744,91841),(22656,51200,14720,270145),(1,2,2,13),(4224,11712,3904,50625),(1,2,3,14),(10240,10240,26624,127681),(1,1,1,31),(131,155,89,0),(192,240,126,0),(42,48,42,0),(138,205,89,0),(78,139,74,0),(64,160,106,0),(19,100,36,0),(53,177,89,0),(2925,3900,65,31006),(2925,3575,65,29771),(2925,3250,65,28406),(1820,2730,2600,19631),(6175,10400,5525,66626),(2925,6110,1885,31916),(7150,20800,5850,79951),(2925,3250,7150,33021),(1625,65,3900,18656),(208,52,832,3173),(1,1,1,25),(221,285,121,0),(126,140,89,0),(269,345,172,0),(78,195,130,0),(32,119,66,0),(46,259,87,0),(6006,7590,3630,55441),(10890,16170,8448,103753),(7458,13596,4620,72469),(14058,37422,16104,147973),(1,3,2,14),(378,54,1296,5017),(378,756,1296,5017),(42,42,294,793),(1815,2379,1260,0),(680,786,562,0),(1466,2364,1142,0),(804,1714,1206,0),(468,1404,702,0),(302,1580,546,0),(38726,48240,38056,330177),(85291,116714,67335,722998),(30619,50585,19497,265321),(98758,206494,67335,881453),(1,3,3,11),(14405,38190,29279,143716),(15792,23856,56,166321),(10416,18816,8736,112729),(1,3,3,15),(2295,45,11430,34189),(2295,4590,11430,34189),(1564,34,16864,33683),(147,171,183,0),(370,502,259,0),(329,891,466,0),(1,3,3,0),(47,243,104,0),(21964,26588,16184,161501),(45492,65280,35428,345781),(22712,41072,14008,176801),(7956,18972,14688,70381),(680,2584,1700,6461),(8642,11078,58,76561),(4292,5336,58,37121),(8874,13340,812,79751),(3770,9164,3306,36541),(2204,10266,7424,26391),(4656,15408,6864,56441),(2736,48,11328,33871),(912,2736,3888,11551),(6576,13056,31488,84031),(624,48,2688,7961),(38,152,38,621),(2128,8208,8208,32721),(532,38,4408,8761),(266,1064,2318,4581),(28,28,728,711),(448,508,300,0),(110,182,147,0),(44,106,58,0),(168,737,271,0),(210,944,361,0),(12696,15732,8970,82387),(22011,32430,20493,149248),(2484,16560,5175,20494),(6840,7800,60,51121),(8400,9600,60,61741),(3660,5160,3240,28441),(10200,16260,10200,81001),(5100,11040,4440,42661),(3360,14640,9300,33841),(3120,10920,7800,30421),(3180,19920,9960,33481),(840,60,2640,7795),(357,51,1275,3700),(357,714,1275,3700),(1938,1479,9078,20377),(561,3009,3009,7345),(663,51,2346,6922),(1734,2856,8874,19927),(84,210,546,1045),(1932,6342,7140,24355),(924,42,5964,11863),(924,924,5838,11611),(1932,5880,16422,27361),(798,42,5586,11116),(264,1452,33,4285),(132,33,2310,2287),(66,264,1221,1198),(387,508,314,0),(148,711,225,0),(141,554,189,0),(250,1025,367,0),(21,1,87,0),(5740,7280,6510,33601),(16730,47320,23660,115921),(2240,10990,15190,24417),(2030,11550,4060,15401),(16492,22382,16492,108377),(1364,6758,4402,12153),(1240,6820,3038,11161),(1178,15190,4278,11657),(3780,4860,54,28081),(5022,7776,3726,38449),(1,2,2,9),(3078,10746,10746,29161),(2862,13230,13230,31105),(2862,17550,10746,29377),(918,54,4698,9329),(874,46,4462,8849),(874,874,4370,8665),(1472,2898,12374,16577),(690,3818,6762,9385),(782,46,4186,8305),(1196,4738,12006,16033),(1710,6726,38,20089),(1558,6422,38,19185),(570,38,7182,7153),(38,570,646,617),(418,3914,7410,6993),(38,38,646,625),(718,1002,647,0),(650,1067,582,0),(478,1532,599,0),(597,2025,741,0),(93,1,309,0),(79,744,372,0),(32731,48990,39831,174448),(34151,84206,42103,199298),(7668,49487,12496,46768),(19312,103660,51830,136179),(3479,17324,5822,22863),(1065,71,21442,21428),(33216,71872,53376,212801),(12352,55808,27904,86913),(11456,54016,27008,85121),(2112,21760,6656,22401),(192,11840,2112,3585),(6912,61248,20416,57793),(12996,15390,2052,76609),(13908,60021,36537,106135),(12711,58824,39216,104938),(4503,57,17613,35148),(3705,38418,17727,34714),(9800,13600,50,67901),(4300,50,17200,34315),(4300,4300,16850,33615),(8100,17900,33650,65465),(10800,35100,52650,94501),(10100,31200,46800,88551),(3950,50,16150,32222),(2350,7800,19650,23822),(3250,19700,19700,32901),(1100,50,15100,15079),(4042,12384,43,37059),(129,43,1247,1212),(774,1548,7267,7232),(1247,7697,16641,14148),(731,5031,11524,9332),(1247,43,13588,13560),(946,14491,14018,13546),(27,71,30,0),(15,106,48,0),(13,108,54,0),(4248,4248,2088,16633),(10800,10800,7056,42265),(2736,11880,3888,15121),(72,72,864,841),(72,1872,1872,1657),(396,4158,1122,2575),(66,2310,462,925),(594,4752,1650,4357),(60,1020,480,841),(60,60,240,391),(780,6360,3180,5581),(660,6120,3060,5461),(2160,2430,54,11341),(3024,5076,2538,17227),(432,54,1404,2713),(54,864,270,445),(1188,1674,5076,7573),(1134,3294,4374,7615),(1080,2592,4698,7237),(1026,3078,4104,7183),(810,54,2592,5095),(864,3240,3348,5797),(702,3294,3294,5185),(648,2538,2538,4645),(270,54,2430,2401),(108,1458,1296,1243),(48,48,384,343),(336,336,2352,2311),(192,1104,2208,1633),(528,2448,4896,4369),(480,2352,4704,4225),(144,48,1152,1117),(240,2496,2496,2257),(96,1200,1200,1105),(101,596,298,0),(13,216,108,0),(81,442,212,0),(803,73,5548,5516),(2044,18834,17301,16791),(3604,27812,6868,17001),(9792,50796,16932,45901),(8772,47804,17884,44881),(5733,35658,17829,29926),(1701,16758,8379,11656),(2204,58,13108,13071),(1914,15834,15834,13921),(1272,53,6678,6631),(53,2544,583,536),(2279,7632,17543,12986),(4293,12773,28408,24116),(2014,6466,15953,11926),(2279,53,12508,12466),(2014,14469,13462,12456),(1749,14204,14204,12456),(28,138,83,0),(26,119,79,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x930e00000000828c39000000024b34f45300000a30e41251600828c39049459824b34f45355765b,0x0,0⟩,
  ⟨[3],0x13,0x0,0⟩,
  ⟨[4],0xc51c92cd3d14d5,0x3a1cf0200000000000000000000000000000000000000000000000000030180c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x314700000000210620a0000000c51c92cd00000418828c39100214724b34f49510620a30e413598,0x73b9bcc0000000000000000000000000000000000000000000000000397cae4f238e0000000000000000000000000000000000000000000001f0f87c3e05028200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038dc5000000000000000000000000000000000000000000000000000046230c46200000000000000000000000000000000000000000000000188c46231188c400000000000000000000000000000000000000000008c4623118bc0a05028000000000000000000000000000000000000000a05028140a05028140a05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e270c6200000000000000000000000000000000000000000000000000c86432178bc0000000000000000000000000000000000000000000006c361b0d85e2f17800000000000000000000000000000000000000000d0688c4623028140a05000000000000000000000000000000000000068340a05028140a05028140a00000000000000000000000000000000341a05028140a05028140a050281400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000385c1e00bc0000000000000000000000000000000000000000000000032190c8640d1780000000000000000000000000000000000000000001b0d86c361b0bc5e2f000000000000000000000000000000000000000341a0d06834cc05028140a00000000000000000000000000000000001a0d068341a05028140a0502814000000000000000000000000000000d068341a0d028140a05028140a0502800000000000000000000000d068341a0d068140a05028140a05028140a05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfef80000000000000000000000000000000000000000000000000190c864310680000000000000000000000000000000000000000000011c8e472391c1a0d000000000000000000000000000000000000000001a0d068341a0d068340a0000000000000000000000000000000000000d068341a0d068341a05028140000000000000000000000000000000068341a0d068341a0d028140a05028000000000000000000000000000341a0d068341a0d068140a05028140a05000000000000000000000341a0d068341a0d068340a05028140a05028140a00000000000000341a0d068341a0d068341a05028140a05028140a05028140000000000000000000000000000000000000000000000000006f779bb0980000000000000000000000000000000000000000000000006030180c08000000000000000000000000000000000000000000000030180c0603000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x314800000000210624b0000000c520a34f0000041c92ce41200214828c3d14d40c724c390494598,0x6eb73b8000000000000000000000000000000000000000000000000036fb6daed36600000000000000000000000000000000000000000005c2e170b8800a0502800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000365b10000000000000000000000000000000000000000000000000001b0d7ebb5a00000000000000000000000000000000000000000000000d66af55a9d469c0000000000000000000000000000000000000000d306432190c86410080500000000000000000000000000000000000069432190c864320804028140a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d268f440000000000000000000000000000000000000000000000000684763b1589c0000000000000000000000000000000000000000000ac562b158ac4e27138000000000000000000000000000000000000003e1f0f87c3e1f138201008000000000000000000000000000000000a0502814ce1f0f87c1008040201000000000000000000000000000005028140a0804020100804020100804028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003419fcf09c000000000000000000000000000000000000000000000763b1d8ec762713800000000000000000000000000000000000000002b158ac562b1589c4e270000000000000000000000000000000000000f87c3e1f0f87c3e08040201000000000000000000000000000000028140a05028140a05338201008040200000000000000000000000000140a05028140a05028201008040201008040000000000000000000000a05028140a05028141008040201008040201008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cee700000000000000000000000000000000000000000000000000cd9188c461380000000000000000000000000000000000000000001188c46231188c0a050000000000000000000000000000000000000008c46231188c4623028140a00000000000000000000000000000000000a05028140a05028140a05028200000000000000000000000000033405028140a05028140a05028141008040000000000000000000000199028140a05028140a05028140a08040201008000000000000000000330140a05028140a05028140a05040201008040201000000000000000000a05028140a05028140a050282010080402010080402000000000000000000000000000000000000000000000000000000331970980000000000000000000000000000000000000000000065848241209008000000000000000000000000000000000000000000006030180c06030200000000000000000000000000000000000000000000000c06030180c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x21060000000010c51ca0000000841892ce00000314828c3d100110724c39049408624b34f453557,0x32b94000000000000000000000000000000000000000000000000000193c96472000000000000000000000000000000000000000000000000c7964b20c07038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018e000000000000000000000000000000000000000000000000000000c6e3316000000000000000000000000000000000000000000000000062b1388c3e180000000000000000000000000000000000000000000006a351a8d4180c060000000000000000000000000000000000000030a170b85c2e0c06030180c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000613060000000000000000000000000000000000000000000000000003058122914000000000000000000000000000000000000000000000005a2d1688a452280000000000000000000000000000000000000000190c864321913028140a000000000000000000000000000000000000c005c2e170b85c140a0502818000000000000000000000000000000402010170b85c2e1705028140c06030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017fbf1940000000000000000000000000000000000000000000000000bedf2f626130000000000000000000000000000000000000000000bd0b85c40200984c260000000000000000000000000000000000000006432190c86432080502814000000000000000000000000000000000032190c86432190c828140a05028000000000000000000000000000100804020100804020c80a05028140a05000000000000000000000000804020100804020100a05028140a05028140a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e40000000000000000000000000000000000000000000000000005e2ef76138000000000000000000000000000000000000000000005d48040201944e2600000000000000000000000000000000000000002e830180c06030138984c00000000000000000000000000000000000a050287c3e1f0f89c1008040200000000000000000000000000000005028141008040201008040201008050000000000000000000000000028140a0804020100804020100804028140a000000000000000000000140a0504020100804020100804020140a050281400000000000000000a0502820100804020100804020100a05028140a050280000000000000000000000000000000000000000000000000000000173b9000000000000000000000000000000000000000000000002e37012090120000000000000000000000000000000000000000002de030180c060302000000000000000000000000000000000000000016e0180c06030180c0800000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x10c500000000008418800000004314728c00000210624c3900000c620b34f45304520a34f453557,0x16d000000000000000000000000000000000000000000000000000000b65aed400000000000000000000000000000000000000000000000005a6d00f0783c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059ecc0000000000000000000000000000000000000000000000000002cb64b1d8800000000000000000000000000000000000000000000000421a0d01c0e0800000000000000000000000000000000000000000000f0783c0e07040201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c200000000000000000000000000000000000000000000000000000160299100000000000000000000000000000000000000000000000000afd788844220000000000000000000000000000000000000000000000d06859ae830180e0000000000000000000000000000000000000057030180c060180c070381c0000000000000000000000000000000002b6180c0603018060381c0e070380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad110000000000000000000000000000000000000000000000000000566b03515000000000000000000000000000000000000000000000000a653170a8542a000000000000000000000000000000000000000002e170b85c2e2a05030180000000000000000000000000000000002ae170b85c2e170b828180c0603000000000000000000000000000000640b85c2e170b85c2e0c06030180c06000000000000000000000000005028140a05028140a0c030180c06030180e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ad5513000000000000000000000000000000000000000000000002a82e170b84c26000000000000000000000000000000000000000000030180c06030130984c000000000000000000000000000000000001530c86432190c864140a05028000000000000000000000000000000004020100804064322605028140a05000000000000000000000000000020100804020140a05028140a05028140c00000000000000000000000100804020100a05028140a05028140a06030180000000000000000000804020100805028140a05028140a05030180c060300000000000000000000000000000000000000000000000000000000000a90000000000000000000000000000000000000000000000000151a853c26040000000000000000000000000000000000000000000030180c06030180000000000000000000000000000000000000000000180c06030180c08000000000000000000000000000000000000000053806030180c0603000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x8400000000004314700000000210620a0000010c520b34f0000841ca30e4120041c930e412516,0x53698000000000000000000000000000000000000000000000000000296120d0680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029400000000000000000000000000000000000000000000000000000149a451c0000000000000000000000000000000000000000000000000a35141e0f078000000000000000000000000000000000000000000000f87c0f0783c2211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a250c00000000000000000000000000000000000000000000000000050a83409f80000000000000000000000000000000000000000000000084421e840201000000000000000000000000000000000000000000001e0f07820100804020000000000000000000000000000000000000000e070381c0804020100803c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f80000000000000000000000000000000000000000000000000000027a3f1f800000000000000000000000000000000000000000000000013c9d8fc7e3f00000000000000000000000000000000000000000013a1a0d0683a060381c000000000000000000000000000000000001390c06030180c0301c0e0703800000000000000000000000000000009c06030180c060300e070381c0e070000000000000000000000000004de6c1e0f0783c1e0f0381c0e070382010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135150000000000000000000000000000000000000000000000000000298b8542a0000000000000000000000000000000000000000000001a8d46a35150a854000000000000000000000000000000000000009a05c2e170b85c540c060300000000000000000000000000000000004cc2e170b85c2e1706030180c06000000000000000000000000000000140a05028140a0b8a8180c06030180c00000000000000000000000000a05028140a05030180c06030180c060381c0000000000000000000005028140a05028180c06030180c060301c0e070380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000994c42604000000000000000000000000000000000000000000000980904824048100800000000000000000000000000000000000000004bc1209048240804020100000000000000000000000000000000004b806030180c06030200000000000000000000000000000000000000000000000006030180c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x430000000000021060000000010c51c90000000841c92ce0000431892ce4120031882cd3d14d5,0x25a00000000000000000000000000000000000000000000000000000025128f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000964ac0000000000000000000000000000000000000000000000000004a824120d000000000000000000000000000000000000000000000002521209068341a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a00000000000000000000000000000000000000000000000000000024f269280000000000000000000000000000000000000000000000001241983c1e0f0000000000000000000000000000000000000000000001f0f81e0f0784422000000000000000000000000000000000000000008844220783c22110884400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432180000000000000000000000000000000000000000000000000009190c864300000000000000000000000000000000000000000000091108843d070402000000000000000000000000000000000000000000783c1e0f038201008040000000000000000000000000000000000002421c0e070381008040201007800000000000000000000000000002411f0e070381c0e04020100803c1e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f800000000000000000000000000000000000000000000000000000478743a0000000000000000000000000000000000000000000000047468341d0e874000000000000000000000000000000000000000047030180c060740c0703800000000000000000000000000000000000236180c0603018060381c0e07000000000000000000000000000000151a0c06030180c0601c0e070381c0e00000000000000000000000000a06030180c06030183a070381c0e07038200000000000000000000005030180c06030180c070381c0e070381c100804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046630040000000000000000000000000000000000000000000000045c4824048100800000000000000000000000000000000000000000001209048241204020100000000000000000000000000000000000022c030180c06030200000000000000000000000000000000000000001150180c06030180c0800000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x20000000000010c500000000008418800000004314728c00000214828c3d100214728d3d14d5,0x281400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004500000000000000000000000000000000000000000000000000000004221108000000000000000000000000000000000000000000000000021108844a2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011389000000000000000000000000000000000000000000000000000088844241200000000000000000000000000000000000000000000000148221209048240000000000000000000000000000000000000000000c4520904824120d0680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000198000000000000000000000000000000000000000000000000000000cc663300000000000000000000000000000000000000000000000000c6570783c1e0000000000000000000000000000000000000000000003e1f03c1e0f0783c000000000000000000000000000000000000011011088440f0783c1e110880000000000000000000000000000000008788844221103c1e0f088442211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a41000000000000000000000000000000000000000000000000021d0d20904820000000000000000000000000000000000000000002183d1e8f4820e07040000000000000000000000000000000000000010b0f0783c1e070382010080000000000000000000000000000000000850783c1e0f0781c1008040201000000000000000000000000000006032121c0e070381c080402010080401e0000000000000000000000030180e070381c0e07040201008040200f0783c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021004000000000000000000000000000000000000000000000000020e240981008000000000000000000000000000000000000000000001061209012040201000000000000000000000000000000000000001050180c06030180000000000000000000000000000000000000001048180c06030180c08000000000000000000000000000000000000000000000030180c0603000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0x8400000000004314700000000210620a0000010c624b35000210624c390494,0x511c8000000000000000000000000000000000000000000000000000288e4725f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810000000000000000000000000000000000000000000000000000000683a1d00000000000000000000000000000000000000000000000000341d0e8743a0000000000000000000000000000000000000000000005e0e8743a1d1088400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000203000000000000000000000000000000000000000000000000000000580884422000000000000000000000000000000000000000000000007f844221108848000000000000000000000000000000000000000000148a411088442412090000000000000000000000000000000000000005a2d168442212090482412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033000000000000000000000000000000000000000000000000000000198cc66000000000000000000000000000000000000000000000007f18cc0100804000000000000000000000000000000000000000007e870381c08040200f078000000000000000000000000000000000003f0381c0e07020100783c1e0f00000000000000000000000000000001f61c0e070381c0803c1e0f0783c1e00000000000000000000000001c0e070884422110401e0f0783c1e0f08844000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f4040000000000000000000000000000000000000000000000000000f91201008000000000000000000000000000000000000000000000007c09012040201000000000000000000000000000000000000000000180c06030181000000000000000000000000000000000000000007b80c06030180c0800000000000000000000000000000000000000003d9ea030180c06030200000000000000000000000000000000000000000000000000030180c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0x10000000000011060000000010c51c90000010c520a30f00110624b390494,0xf4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000025128947800000000000000000000000000000000000000000000000128944a3c1e0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f30000000000000000000000000000000000000000000000000000000904824000000000000000000000000000000000000000000000000004824120d068000000000000000000000000000000000000000000000c41209068341a0d000000000000000000000000000000000000000006130848341a0d0683a1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f200000000000000000000000000000000000000000000000000000078960b000000000000000000000000000000000000000000000000003c0c00f0783c0000000000000000000000000000000000000000003bcae570783c1e0f08800000000000000000000000000000000000001dc22110881e0f0784422110000000000000000000000000000000000ed1108844220783c22110884422000000000000000000000000000ec75ba85a2d1683c1e110884422110904800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000e97401008000000000000000000000000000000000000000000000007389012040201000000000000000000000000000000000000000007300c06030181000000000000000000000000000000000000000000039406030180c060000000000000000000000000000000000000000391c6030180c06030200000000000000000000000000000000000000000007100c06030180c0800000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0x10000000000000c50000000000851880000000851c92ce0010c520a34e451,0xe1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000288e472000000000000000000000000000000000000000000000000014472391c97c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000683a0000000000000000000000000000000000000000000000000068341d0e874000000000000000000000000000000000000000000000001a0e8743a1d1080000000000000000000000000000000000000000002f0743a1d0e884422100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000381be0000000000000000000000000000000000000000000000000379ba0f08844000000000000000000000000000000000000000000001b8db0784422110880000000000000000000000000000000000000000da168b422110884424120000000000000000000000000000000000006c8b45a2d0884422120904824000000000000000000000000000006c35dac4f2784422110904824120906800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d50000000000000000000000000000000000000000000000000000006a01008000000000000000000000000000000000000000000000000034c26040201000000000000000000000000000000000000000000000c060301810000000000000000000000000000000000000000000001a4030180c060000000000000000000000000000000000000000001a2d00180c06030200000000000000000000000000000000000000000006780c06030180c0800000000000000000000000000000000000000000000000000040603000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0x300000000004314700000000418828c0000841c92ce3d0,0x50283380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004200000000000000000000000000000000000000000000000000000021108840000000000000000000000000000000000000000000000000108844225128000000000000000000000000000000000000000000000844221128944a3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a110884800000000000000000000000000000000000000000000000cc08844241209000000000000000000000000000000000000000000065b28221209048241a000000000000000000000000000000000000003249e4f0904824120d06834000000000000000000000000000000000190c763048241209068341a0d0740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100800000000000000000000000000000000000000000000000000004804020100000000000000000000000000000000000000000000018ac40481000000000000000000000000000000000000000000000000030180c06000000000000000000000000000000000000000000000000180c060301800000000000000000000000000000000000000000061b0806030180c08000000000000000000000000000000000000000000002030180c06030000000000000000000000000000000000000000000000000000000180c0000000000000000000000,0⟩,
  ⟨[16],0x314724b34f,0x40201000000000000000000000000000000000000000000000000000481000000000000000000000000000000000000000000000000000000c06000000000000000000000000000000000000000000000000000006030180000000000000000000000000000000000000000000000000030180c08000000000000000000000000000000000000000000000000180c06030000000000000000000000000000000000000000000000000006030180c0000000000000000000000,0⟩,
  ⟨[17],0x314724b34f,0x40201000000000000000000000000000000000000000000000000006081000000000000000000000000000000000000000000000000000000c06000000000000000000000000000000000000000000000000000006030180000000000000000000000000000000000000000000000000030180c06000000000000000000000000000000000000000000000000180c06030000000000000000000000000000000000000000000000030006030180c0000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x10620a30e,0x1000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000030180000000000000000000000000000000000000000000000000000180c06000000000000000000000000000000000000000000000000000c06030000000000000000000000000000000000000000000000000006030180c0000000000000000000000,0⟩,
  ⟨[19],0x10620a30e,0x1000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000030180000000000000000000000000000000000000000000000000000180c06000000000000000000000000000000000000000000000000000c0603000000000000000000000000000000000000000000000000017e030180c0000000000000000000000,0⟩,
  ⟨[20],0xb,0xc0000000000000000000000,0⟩,
  ⟨[21],0xb,0xc0000000000000000000000,0⟩,
  ⟨[22],0xb,0xc0000000000000000000000,0⟩,
  ⟨[23],0xa,0x0,0⟩,
  ⟨[24],0xa,0x0,0⟩,
  ⟨[25],0xa,0x0,0⟩,
  ⟨[26],0x9,0x0,0⟩,
  ⟨[9,9],0x431882cd3d2,0x26000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000090480000000000000000000000000000000000000000000000000000482412000000000000000000000000000000000000000000000005f0240800000000000000000000000000000000000000000000000002f40800000000000000000000000000000000000000000000000000017800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,8],0x841892cd3d2,0x2400000000000000000000000000000000000000000000000000000012000201000000000000000000000000000000000000000000000000090480000000000000000000000000000000000000000000000000bb0482406000000000000000000000000000000000000000000000005d0240003000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[10,9],0x318828c391,0x90001000000000000000000000000000000000000000000000000090480000000000000000000000000000000000000000000000000005c8241200000000000000000000000000000000000000000000000002e01200018000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,10],0x214724b390,0x48000000000000000000000000000000000000000000000000000048240000000000000000000000000000000000000000000000000000241200000000000000000000000000000000000000000000000000016e090000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,8],0x4318828d3d0,0x800000000000000000000000000000000000000000000000000000009020100000000000000000000000000000000000000000000000009048000000000000000000000000000000000000000000000000000048241200000000000000000000000000000000000000000000000000241203000000000000000000000000000000000000000000000002d56804000000000000000000000000000000000000000000000000016604000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[11,9],0x214728c391,0x48100000000000000000000000000000000000000000000000000048240000000000000000000000000000000000000000000000000000241200000000000000000000000000000000000000000000000002c812090480000000000000000000000000000000000000000000000162090200000000000000000000000000000000000000000000000000b00200000000000000000000000000000000000000000000000000002e8000000000000000000000000000000000,7⟩,
  ⟨[11,10],0x110624b350,0x100000000000000000000000000000000000000000000000000000241200000000000000000000000000000000000000000000000000001204000000000000000000000000000000000000000000000000015e090480000000000000000000000000000000000000000000000000ae048100000000000000000000000000000000000000000000000000568100000000000000000000000000000000000000000000000000001740000000000000000000000000000000,8⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,11],0xc620a34f,0x2604000000000000000000000000000000000000000000000000002613020000000000000000000000000000000000000000000000000013048100000000000000000000000000000000000000000000000000098240800000000000000000000000000000000000000000000000560240800000000000000000000000000000000000000000000000000000600000000000000000000000000000,9⟩,
  ⟨[12,7],0x318828c3d1,0x40201000000000000000000000000000000000000000000000000ab0480000000000000000000000000000000000000000000000000005500c0600000000000000000000000000000000000000000000000002a40603000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[12,8],0x314828c34f,0xa8020100000000000000000000000000000000000000000000000000048000000000000000000000000000000000000000000000000000538241200000000000000000000000000000000000000000000000002981209018000000000000000000000000000000000000000000000014a090000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[12,9],0x210724b350,0x481000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000000000000000000029012000000000000000000000000000000000000000000000000000146090480000000000000000000000000000000000000000000000000a2048000600000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000508000000000000000000000000000000000,7⟩,
  ⟨[12,10],0x110620a30f,0x10000000000000000000000000000000000000000000000000000024120000000000000000000000000000000000000000000000000001400900000000000000000000000000000000000000000000000000009f0480000000000000000000000000000000000000000000000000004f0240000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002740000000000000000000000000000000,8⟩,
  ⟨[12,11],0x851ca30f,0x40000000000000000000000000000000000000000000000000000130480000000000000000000000000000000000000000000000000000982400000000000000000000000000000000000000000000000004e04c12000000000000000000000000000000000000000000000000026c0800000000000000000000000000000000000000000000000001713400000000000000000000000000000,9⟩,
  ⟨[12,12],0x441892ce,0x200000000000000000000000000000000000000000000000000000982400000000000000000000000000000000000000000000000000004c120000000000000000000000000000000000000000000000000264261300000000000000000000000000000000000000000000000001300402000000000000000000000000000000000000000000000000b897000000000000000000000000000,10⟩,
  ⟨[13,6],0x41882cd38f,0x12040201000000000000000000000000000000000000000000000000960180000000000000000000000000000000000000000000000000004a80c06000000000000000000000000000000000000000000000004a00c06030000000000000000000000000000000000000000000000024d2403000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[13,7],0x314728c34f,0x9020100000000000000000000000000000000000000000000000000048000000000000000000000000000000000000000000000000000002440600000000000000000000000000000000000000000000000002400603000000000000000000000000000000000000000000000000011e8e018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[13,8],0x210624c390,0x20100000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000011a0901800000000000000000000000000000000000000000000001188b0180c000000000000000000000000000000000000000000000008a448000000000000000000000000000000000000000000000000000440000000000000000000000000000000000,6⟩,
  ⟨[13,9],0x110620b30f,0x1000000000000000000000000000000000000000000000000000002412000000000000000000000000000000000000000000000000000012090000000000000000000000000000000000000000000000000000090480000000000000000000000000000000000000000000000000874300c0600000000000000000000000000000000000000000000000002140800000000000000000000000000000000000000000000000002100000000000000000000000000000000,7⟩,
  ⟨[13,10],0xc51ca2ce,0x1204000000000000000000000000000000000000000000000000000009048000000000000000000000000000000000000000000000000000048100000000000000000000000000000000000000000000000000418240600000000000000000000000000000000000000000000000000000604000000000000000000000000000000000000000000000000010400000000000000000000000000000,8⟩,
  ⟨[13,11],0x841892cc,0x81020000000000000000000000000000000000000000000000000000098100000000000000000000000000000000000000000000000000000240800000000000000000000000000000000000000000000000002001204000000000000000000000000000000000000000000000000001203020000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[13,12],0x4418828d,0x980000000000000000000000000000000000000000000000000000984c08000000000000000000000000000000000000000000000000004c260400000000000000000000000000000000000000000000000000261302000000000000000000000000000000000000000000000000000901810000000000000000000000000000000000000000000000007f018000000000000000000000000,10⟩,
  ⟨[13,13],0x31482cd,0x4c080400000000000000000000000000000000000000000000000000260402000000000000000000000000000000000000000000000000fc1302010000000000000000000000000000000000000000000000fa1304810000000000000000000000000000000000000000000000007c000000000000000000000000000,11⟩,
  ⟨[14,6],0x214728c34e,0x201000000000000000000000000000000000000000000000000000181000000000000000000000000000000000000000000000000000000c0600000000000000000000000000000000000000000000000001ec060302000000000000000000000000000000000000000000000000f4030180c0000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,7],0x210624c30e,0x2010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000f20301800000000000000000000000000000000000000000000000f0770180c0000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[14,8],0x210624b30e,0x2010000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000000ec090180000000000000000000000000000000000000000000000000750480c0600000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[14,9],0x8418828c,0x600000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[14,10],0x8418828c,0x4000000000000000000000000000000000000000000000000000000048000000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,11],0x314724b,0x100000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[14,12],0x314724b,0x4c0800000000000000000000000000000000000000000000000000002609000000000000000000000000000000000000000000000000000013048000000000000000000000000000000000000000000000000000018100000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[14,13],0x210620b,0x2604000000000000000000000000000000000000000000000000000013020000000000000000000000000000000000000000000000000000020100000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,14],0x210620a,0x2604000000000000000000000000000000000000000000000000000013098100000000000000000000000000000000000000000000000000098100800000000000000000000000000000000000000000000000000240800000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,6],0xc51c92cd,0x180000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[15,7],0xc51c92cd,0x180000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0x8418828c,0x600000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0x418828c,0x48000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000009018000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0x314724b,0x100000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0x314724b,0x1008000000000000000000000000000000000000000000000000000012040000000000000000000000000000000000000000000000000000090200000000000000000000000000000000000000000000000000000181000000000000000000000000000000000000000000000000000000c0000000000000000000000,9⟩,
  ⟨[15,12],0x314724b,0x4c08040000000000000000000000000000000000000000000000000026130200000000000000000000000000000000000000000000000000130981000000000000000000000000000000000000000000000000000480c0800000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[15,13],0x10620a,0x13020100000000000000000000000000000000000000000000000000098100800000000000000000000000000000000000000000000000000240800000000000000000000000000000000000000000000000000000000000000000000000000,11⟩]
def gateData4 : Array RowGate := #[
  ⟨[15,14],0x10620a,0x740981008000000000000000000000000000000000000000000000003984c08040000000000000000000000000000000000000000000000004c1204000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,15],0xc51c9,0x3904c0800000000000000000000000000000000000000000000000001c4260402000000000000000000000000000000000000000000000000e013000000000000000000000000000000000000000000000000000000000000000000000000,13⟩,
  ⟨[16,5],0xc51c92cd,0x200000000000000000000000000000000000000000000000000000000c0800000000000000000000000000000000000000000000000000000603000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[16,6],0xc51c92cd,0x180000000000000000000000000000000000000000000000000000000c0800000000000000000000000000000000000000000000000000001203000000000000000000000000000000000000000000000000000003000000000000000000000000000,4⟩,
  ⟨[16,7],0x418828c,0x600000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000018000000000000000000000000,5⟩,
  ⟨[16,8],0x418828c,0x6000000000000000000000000000000000000000000000000000000030180000000000000000000000000000000000000000000000000000000c0000000000000000000000,6⟩,
  ⟨[16,9],0x314724b,0x18000000000000000000000000000000000000000000000000000000000600000000000000000000,7⟩,
  ⟨[16,10],0x314724b,0x100000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0x10620a,0x4000000000000000000000000000000000000000000000000000000048000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0x10620a,0x130200000000000000000000000000000000000000000000000000000982400000000000000000000000000000000000000000000000000000c0800000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[16,13],0x10620a,0x6f098100000000000000000000000000000000000000000000000000370100800000000000000000000000000000000000000000000000000240800000000000000000000000000000000000000000000000000000600000000000000000000,11⟩,
  ⟨[16,14],0xc51c9,0x984c08000000000000000000000000000000000000000000000000004c0804000000000000000000000000000000000000000000000000001204000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[16,15],0x8,0x0,13⟩,
  ⟨[16,16],0x7,0x0,14⟩,
  ⟨[17,5],0x418828c,0x8000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000c0000000000000000000000,3⟩,
  ⟨[17,6],0x418828c,0x600000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,7],0x418828c,0x600000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000018000000000000000000000000,5⟩,
  ⟨[17,8],0x314724b,0x180000000000000000000000000000000000000000000000000000000c0000000000000000000000,6⟩,
  ⟨[17,9],0x10620a,0x600000000000000000000,7⟩,
  ⟨[17,10],0x10620a,0x4000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000600000000000000000000,8⟩,
  ⟨[17,11],0x9,0x0,9⟩,
  ⟨[17,12],0x8,0x0,10⟩,
  ⟨[17,13],0x8,0x0,11⟩,
  ⟨[17,14],0x8,0x0,12⟩,
  ⟨[17,15],0x7,0x0,13⟩,
  ⟨[17,16],0x7,0x0,14⟩,
  ⟨[17,17],0x7,0x0,15⟩,
  ⟨[18,5],0x418828c,0x8000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000180c0000000000000000000000,3⟩,
  ⟨[18,6],0x418828c,0x6000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000c0000000000000000000000,4⟩,
  ⟨[18,7],0xa,0x0,5⟩,
  ⟨[18,8],0x9,0x0,6⟩,
  ⟨[18,9],0x9,0x0,7⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,10],0x9,0x0,8⟩,
  ⟨[18,11],0x8,0x0,9⟩,
  ⟨[18,12],0x8,0x0,10⟩,
  ⟨[18,13],0x8,0x0,11⟩,
  ⟨[18,14],0x7,0x0,12⟩,
  ⟨[18,15],0x7,0x0,13⟩,
  ⟨[18,16],0x7,0x0,14⟩,
  ⟨[18,17],0x6,0x0,15⟩,
  ⟨[18,18],0x6,0x0,16⟩,
  ⟨[19,5],0xa,0x0,3⟩,
  ⟨[19,6],0xa,0x0,4⟩,
  ⟨[19,7],0x9,0x0,5⟩,
  ⟨[19,8],0x9,0x0,6⟩,
  ⟨[19,9],0x9,0x0,7⟩,
  ⟨[19,10],0x8,0x0,8⟩,
  ⟨[19,11],0x8,0x0,9⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,12],0x8,0x0,10⟩,
  ⟨[19,13],0x7,0x0,11⟩,
  ⟨[19,14],0x7,0x0,12⟩,
  ⟨[19,15],0x7,0x0,13⟩,
  ⟨[19,16],0x6,0x0,14⟩,
  ⟨[19,17],0x6,0x0,15⟩,
  ⟨[19,18],0x6,0x0,16⟩,
  ⟨[19,19],0x6,0x0,17⟩,
  ⟨[20,4],0xa,0x0,2⟩,
  ⟨[20,5],0xa,0x0,3⟩,
  ⟨[20,6],0x9,0x0,4⟩,
  ⟨[20,7],0x9,0x0,5⟩,
  ⟨[20,8],0x9,0x0,6⟩,
  ⟨[20,9],0x8,0x0,7⟩,
  ⟨[20,10],0x8,0x0,8⟩,
  ⟨[20,11],0x8,0x0,9⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,12],0x7,0x0,10⟩,
  ⟨[20,13],0x7,0x0,11⟩,
  ⟨[20,14],0x7,0x0,12⟩,
  ⟨[20,15],0x6,0x0,13⟩,
  ⟨[20,16],0x6,0x0,14⟩,
  ⟨[20,17],0x6,0x0,15⟩,
  ⟨[20,18],0x6,0x0,16⟩,
  ⟨[21,4],0xa,0x0,2⟩,
  ⟨[21,5],0x9,0x0,3⟩,
  ⟨[21,6],0x9,0x0,4⟩,
  ⟨[21,7],0x9,0x0,5⟩,
  ⟨[21,8],0x8,0x0,6⟩,
  ⟨[21,9],0x8,0x0,7⟩,
  ⟨[21,10],0x8,0x0,8⟩,
  ⟨[21,11],0x7,0x0,9⟩,
  ⟨[21,12],0x7,0x0,10⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,13],0x7,0x0,11⟩,
  ⟨[21,14],0x6,0x0,12⟩,
  ⟨[21,15],0x6,0x0,13⟩,
  ⟨[22,4],0x9,0x0,2⟩,
  ⟨[22,5],0x9,0x0,3⟩,
  ⟨[22,6],0x9,0x0,4⟩,
  ⟨[22,7],0x8,0x0,5⟩,
  ⟨[22,8],0x8,0x0,6⟩,
  ⟨[22,9],0x8,0x0,7⟩,
  ⟨[22,10],0x7,0x0,8⟩,
  ⟨[22,11],0x7,0x0,9⟩,
  ⟨[22,12],0x7,0x0,10⟩,
  ⟨[23,4],0x9,0x0,2⟩,
  ⟨[23,5],0x9,0x0,3⟩,
  ⟨[23,6],0x8,0x0,4⟩,
  ⟨[23,7],0x8,0x0,5⟩]
def gateData10 : Array RowGate := #[
  ⟨[23,8],0x8,0x0,6⟩,
  ⟨[23,9],0x7,0x0,7⟩,
  ⟨[24,4],0x9,0x0,2⟩,
  ⟨[24,5],0x8,0x0,3⟩,
  ⟨[24,6],0x8,0x0,4⟩,
  ⟨[9,9,9],0x10728d,0x280381c0e0000000000000000000000000000000000000000000002c1602c160b0582c000000000000000000000000000000000000006d160542a150a854160b058000000000000000000000000000000002008040201008040201008040201,25⟩,
  ⟨[10,9,9],0xc624c,0x148180c000000000000000000000000000000000000000000000001402c0e070381c000000000000000000000000000000000000000016054160b0582c160b058000000000000000000000000000000000010040201008040201008040201,25⟩,
  ⟨[10,10,8],0xc724c,0x148180c0000000000000000000000000000000000000000000006c0582c0e070381c00000000000000000000000000000000000000000a854160b0582c160b058000000000000000000000000000000000010040201008040201008040201,26⟩,
  ⟨[10,10,9],0xc624c,0x38180c000000000000000000000000000000000000000000000001c02c16070381c0000000000000000000000000000000000000000358542a0b0582c160b058000000000000000000000000000000000008040201008040201008040201,27⟩,
  ⟨[10,10,10],0x8520b,0x1c0c00000000000000000000000000000000000000000000000000e0160b0381c0000000000000000000000000000000000000000000b02a150582c160b058000000000000000000000000000000000000040201008040201008040201,28⟩,
  ⟨[11,9,9],0x8624c,0xdc2800000000000000000000000000000000000000000000000270a40e060301800000000000000000000000000000000000000001c0a0160b0581c0e07038000000000000000000000000000000000010040201008040201008040201,25⟩,
  ⟨[11,10,8],0x8624c,0x5028000000000000000000000000000000000000000000000002701c0e060301800000000000000000000000000000000000000001c02c160b0581c0e07038000000000000000000000000000000000010040201008040201008040201,26⟩,
  ⟨[11,10,9],0x4520b,0x2800000000000000000000000000000000000000000000000001380e07030180000000000000000000000000000000000000000000e0500b0582c0e07038000000000000000000000000000000000000040201008040201008040201,27⟩,
  ⟨[11,10,10],0x41cb,0xe0703818000000000000000000000000000000000000000000000500b0582c1607038000000000000000000000000000000000001340201008040201008040201,28⟩,
  ⟨[11,11,8],0x4524b,0x2800000000000000000000000000000000000000000000000000a40e070301800000000000000000000000000000000000000001c0a0160b0582c0e07038000000000000000000000000000000000000040201008040201008040201,29⟩,
  ⟨[11,11,9],0x4520b,0x2800000000000000000000000000000000000000000000000001380e07038180000000000000000000000000000000000000000000e0500b0582c1607038000000000000000000000000000000000000080201008040201008040201,30⟩]
def gateData11 : Array RowGate := #[
  ⟨[11,11,10],0x41c9,0x50070381c00000000000000000000000000000000000000000000070280582c160b038000000000000000000000000000000000000000001008040201008040201,31⟩,
  ⟨[11,11,11],0x31c9,0x70381c000000000000000000000000000000000000000000000582c0582c160b058000000000000000000000000000000000000000002008040201008040201,32⟩,
  ⟨[12,9,9],0x51cb,0x1540c060a05000000000000000000000000000000000000000000000052070381c0e06030000000000000000000000000000000000000040401008040201008040201,25⟩,
  ⟨[12,10,8],0x51cb,0x1540c060a0500000000000000000000000000000000000000000000000e070381c0e06030000000000000000000000000000000000000040201008040201008040201,26⟩,
  ⟨[12,10,9],0x418a,0xc060305000000000000000000000000000000000000000000000000070381c0e07030000000000000000000000000000000000000000201008040201008040201,27⟩,
  ⟨[12,10,10],0x3189,0x603018000000000000000000000000000000000000000000000000b0381c0e07038000000000000000000000000000000000000000001008040201008040201,28⟩,
  ⟨[12,11,8],0x418a,0xc060305000000000000000000000000000000000000000000000000070381c0e07030000000000000000000000000000000000000000201008040201008040201,29⟩,
  ⟨[12,11,9],0x4189,0x520603018000000000000000000000000000000000000000000000000b0381c0e07038000000000000000000000000000000000000000001008040201008040201,30⟩,
  ⟨[12,11,10],0x3189,0x290301800000000000000000000000000000000000000000000000280581c0e07038000000000000000000000000000000000000000001008040201008040201,31⟩,
  ⟨[12,11,11],0x2149,0x301800000000000000000000000000000000000000000000000000582c0e07038000000000000000000000000000000000000000002008040201008040201,32⟩,
  ⟨[12,12,7],0x418a,0xc060305000000000000000000000000000000000000000000000000070381c0e07030000000000000000000000000000000000000000201008040201008040201,33⟩,
  ⟨[12,12,8],0x4189,0x520603018000000000000000000000000000000000000000000000000b0381c0e07038000000000000000000000000000000000000000001008040201008040201,34⟩,
  ⟨[12,12,9],0x3189,0x603018000000000000000000000000000000000000000000000000b0581c0e07038000000000000000000000000000000000000000001008040201008040201,35⟩,
  ⟨[12,12,10],0x2149,0x301800000000000000000000000000000000000000000000000000582c0e07038000000000000000000000000000000000000000001008040201008040201,36⟩,
  ⟨[12,12,11],0x2148,0x1481800000000000000000000000000000000000000000000000001402c1607038000000000000000000000000000000000000000000010040201008040201,37⟩,
  ⟨[12,12,12],0x1108,0x1800000000000000000000000000000000000000000000000000002c160b038000000000000000000000000000000000000000000010080201008040201,38⟩]
def gateData12 : Array RowGate := #[
  ⟨[13,9,9],0x418a,0xac140d86c0000000000000000000000000000000000000000000000007030180c06030000000000000000000000000000000000000000401008040201008040201,25⟩,
  ⟨[13,10,8],0x418a,0xac140d86c0000000000000000000000000000000000000000000000007030180c06030000000000000000000000000000000000000000201008040201008040201,26⟩,
  ⟨[13,10,9],0x3189,0x140a06c0000000000000000000000000000000000000000000000007038180c06030000000000000000000000000000000000000000001008040201008040201,27⟩,
  ⟨[13,10,10],0x218a,0xa05000000000000000000000000000000000000000000000000290381c0c06030000000000000000000000000000000000000009a02008040201008040201,28⟩,
  ⟨[13,11,8],0x3189,0x140a06c0000000000000000000000000000000000000000000000007038180c06030000000000000000000000000000000000000000001008040201008040201,29⟩,
  ⟨[13,11,9],0x3189,0x370a05000000000000000000000000000000000000000000000000290381c0c06030000000000000000000000000000000000000000002008040201008040201,30⟩,
  ⟨[13,11,10],0x2149,0xa05000000000000000000000000000000000000000000000000000381c0e06030000000000000000000000000000000000000000002010040201008040201,31⟩,
  ⟨[13,11,11],0x148,0x1481c0e07030000000000000000000000000000000000000000000010080201008040201,32⟩,
  ⟨[13,12,7],0x3189,0x140a06c0000000000000000000000000000000000000000000000007038180c06030000000000000000000000000000000000000000001008040201008040201,33⟩,
  ⟨[13,12,8],0x3189,0x140a05000000000000000000000000000000000000000000000000070381c0c06030000000000000000000000000000000000000000001008040201008040201,34⟩,
  ⟨[13,12,9],0x2149,0xa05000000000000000000000000000000000000000000000000000381c0e06030000000000000000000000000000000000000000002008040201008040201,35⟩,
  ⟨[13,12,10],0x148,0x381c0e07030000000000000000000000000000000000000000000010040201008040201,36⟩,
  ⟨[13,12,11],0x1108,0x5000000000000000000000000000000000000000000000000000001c0e07038000000000000000000000000000000000000000000010080201008040201,37⟩,
  ⟨[13,12,12],0x1107,0x180000000000000000000000000000000000000000000000000000a00e07038000000000000000000000000000000000000000000000080401008040201,38⟩,
  ⟨[13,13,6],0x4189,0xac140a06c0000000000000000000000000000000000000000000000007038180c06030000000000000000000000000000000000000000001008040201008040201,39⟩,
  ⟨[13,13,7],0x3189,0x370a05000000000000000000000000000000000000000000000000070381c0c06030000000000000000000000000000000000000000001008040201008040201,40⟩]
def gateData13 : Array RowGate := #[
  ⟨[13,13,8],0x3189,0x370a05000000000000000000000000000000000000000000000000290381c0e06030000000000000000000000000000000000000000002008040201008040201,41⟩,
  ⟨[13,13,9],0x2148,0x1b85000000000000000000000000000000000000000000000000000381c0e07030000000000000000000000000000000000000000000010040201008040201,42⟩,
  ⟨[13,13,10],0x1108,0x5000000000000000000000000000000000000000000000000000001c0e07038000000000000000000000000000000000000000000008080201008040201,43⟩,
  ⟨[13,13,11],0x1107,0x180000000000000000000000000000000000000000000000000000a00e07038000000000000000000000000000000000000000000000040201008040201,44⟩,
  ⟨[13,13,12],0x107,0x2c0e07038000000000000000000000000000000000000000000000080201008040201,45⟩,
  ⟨[13,13,13],0x107,0xa01607038000000000000000000000000000000000000000000000080401008040201,46⟩,
  ⟨[14,9,9],0x3189,0x6a0d92c0000000000000000000000000000000000000000000000037030180c140a0000000000000000000000000000000000000000001008040201008040201,25⟩,
  ⟨[14,10,8],0x3189,0x1b0d92c0000000000000000000000000000000000000000000000006030180c140a0000000000000000000000000000000000000000001008040201008040201,26⟩,
  ⟨[14,10,9],0x218a,0xd86c0000000000000000000000000000000000000000000000055030180c060a0000000000000000000000000000000000000009a01008040201008040201,27⟩,
  ⟨[14,10,10],0x148,0x30180c06030000000000000000000000000000000000000000000008040201008040201,28⟩,
  ⟨[14,11,8],0x3189,0x4c0d86c0000000000000000000000000000000000000000000000037030180c060a0000000000000000000000000000000000000000001008040201008040201,29⟩,
  ⟨[14,11,9],0x2148,0xd86c0000000000000000000000000000000000000000000000000030180c06030000000000000000000000000000000000000000000008040201008040201,30⟩,
  ⟨[14,11,10],0x148,0x38180c06030000000000000000000000000000000000000000000010040201008040201,31⟩,
  ⟨[14,11,11],0x108,0x1c0c06030000000000000000000000000000000000000000000010080201008040201,32⟩,
  ⟨[14,12,7],0x218a,0xd86c0000000000000000000000000000000000000000000000037030180c060a0000000000000000000000000000000000000009a01008040201008040201,33⟩,
  ⟨[14,12,8],0x2148,0xd86c0000000000000000000000000000000000000000000000000030180c06030000000000000000000000000000000000000000000008040201008040201,34⟩]
def gateData14 : Array RowGate := #[
  ⟨[14,12,9],0x148,0x38180c06030000000000000000000000000000000000000000000008040201008040201,35⟩,
  ⟨[14,12,10],0x108,0x1c0c06030000000000000000000000000000000000000000000010040201008040201,36⟩,
  ⟨[14,12,11],0x6,0x201008040201,37⟩,
  ⟨[14,12,12],0x6,0x401008040201,38⟩,
  ⟨[14,13,6],0x3189,0x4c0d86c0000000000000000000000000000000000000000000000006030180c060a0000000000000000000000000000000000000000001008040201008040201,39⟩,
  ⟨[14,13,7],0x2148,0xd86c0000000000000000000000000000000000000000000000000030180c06030000000000000000000000000000000000000000000008040201008040201,40⟩,
  ⟨[14,13,8],0x2148,0x2606c0000000000000000000000000000000000000000000000000038180c06030000000000000000000000000000000000000000000008040201008040201,41⟩,
  ⟨[14,13,9],0x108,0x1c0c06030000000000000000000000000000000000000000000010040201008040201,42⟩,
  ⟨[14,13,10],0x6,0x201008040201,43⟩,
  ⟨[14,13,11],0x6,0x201008040201,44⟩,
  ⟨[14,13,12],0x5,0x1008040201,45⟩,
  ⟨[14,13,13],0x5,0x1008040201,46⟩,
  ⟨[14,14,6],0x2148,0xd86c0000000000000000000000000000000000000000000000000030180c06030000000000000000000000000000000000000000000008040201008040201,47⟩,
  ⟨[14,14,7],0x2148,0x2606c0000000000000000000000000000000000000000000000000038180c06030000000000000000000000000000000000000000000008040201008040201,48⟩,
  ⟨[14,14,8],0x2148,0xa06c00000000000000000000000000000000000000000000000000381c0c06030000000000000000000000000000000000000000000008040201008040201,49⟩,
  ⟨[14,14,9],0x6,0x201008040201,50⟩]
def gateData15 : Array RowGate := #[
  ⟨[14,14,10],0x6,0x201008040201,51⟩,
  ⟨[14,14,11],0x5,0x1008040201,52⟩,
  ⟨[14,14,12],0x5,0x1008040201,53⟩,
  ⟨[14,14,13],0x5,0x1008040201,54⟩,
  ⟨[14,14,14],0x5,0x1008040201,55⟩,
  ⟨[15,9,9],0x2148,0x2596c00000000000000000000000000000000000000000000000000a05028140d8000000000000000000000000000000000000000000008040201008040201,25⟩,
  ⟨[15,10,8],0x2148,0x2596c00000000000000000000000000000000000000000000000000a05028140d8000000000000000000000000000000000000000000008040201008040201,26⟩,
  ⟨[15,10,9],0x7,0x40201008040201,27⟩,
  ⟨[15,10,10],0x6,0x201008040201,28⟩,
  ⟨[15,11,8],0x7,0x40201008040201,29⟩,
  ⟨[15,11,9],0x6,0x201008040201,30⟩,
  ⟨[15,11,10],0x6,0x201008040201,31⟩,
  ⟨[15,11,11],0x6,0x201008040201,32⟩,
  ⟨[15,12,7],0x7,0x40201008040201,33⟩,
  ⟨[15,12,8],0x6,0x201008040201,34⟩,
  ⟨[15,12,9],0x6,0x201008040201,35⟩]
def gateData16 : Array RowGate := #[
  ⟨[15,12,10],0x6,0x201008040201,36⟩,
  ⟨[15,12,11],0x6,0x201008040201,37⟩,
  ⟨[15,12,12],0x5,0x1008040201,38⟩,
  ⟨[15,13,6],0x7,0x40201008040201,39⟩,
  ⟨[15,13,7],0x6,0x201008040201,40⟩,
  ⟨[15,13,8],0x6,0x201008040201,41⟩,
  ⟨[15,13,9],0x6,0x201008040201,42⟩,
  ⟨[15,13,10],0x6,0x201008040201,43⟩,
  ⟨[15,13,11],0x5,0x1008040201,44⟩,
  ⟨[15,13,12],0x5,0x1008040201,45⟩,
  ⟨[15,13,13],0x5,0x1008040201,46⟩,
  ⟨[15,14,6],0x6,0x201008040201,47⟩,
  ⟨[15,14,7],0x6,0x201008040201,48⟩,
  ⟨[15,14,8],0x6,0x201008040201,49⟩,
  ⟨[15,14,9],0x6,0x201008040201,50⟩,
  ⟨[15,14,10],0x5,0x1008040201,51⟩]
def gateData17 : Array RowGate := #[
  ⟨[15,14,11],0x5,0x1008040201,52⟩,
  ⟨[15,14,12],0x5,0x1008040201,53⟩,
  ⟨[15,14,13],0x5,0x2008040201,54⟩,
  ⟨[15,14,14],0x4,0x8040201,55⟩,
  ⟨[15,15,6],0x6,0x201008040201,56⟩,
  ⟨[15,15,7],0x6,0x201008040201,57⟩,
  ⟨[15,15,8],0x6,0x201008040201,58⟩,
  ⟨[15,15,9],0x5,0x1008040201,59⟩,
  ⟨[15,15,10],0x5,0x1008040201,60⟩,
  ⟨[15,15,11],0x5,0x1008040201,61⟩,
  ⟨[15,15,12],0x5,0x1008040201,62⟩,
  ⟨[15,15,13],0x4,0x8040201,63⟩,
  ⟨[15,15,14],0x4,0x8040201,64⟩,
  ⟨[15,15,15],0x4,0x8040201,65⟩,
  ⟨[16,9,9],0x7,0x40201008040201,25⟩,
  ⟨[16,10,8],0x7,0x40201008040201,26⟩]
def gateData18 : Array RowGate := #[
  ⟨[16,10,9],0x6,0x201008040201,27⟩,
  ⟨[16,10,10],0x6,0x201008040201,28⟩,
  ⟨[16,11,8],0x6,0x201008040201,29⟩,
  ⟨[16,11,9],0x6,0x201008040201,30⟩,
  ⟨[16,11,10],0x6,0x201008040201,31⟩,
  ⟨[16,11,11],0x6,0x201008040201,32⟩,
  ⟨[16,12,7],0x6,0x201008040201,33⟩,
  ⟨[16,12,8],0x6,0x201008040201,34⟩,
  ⟨[16,12,9],0x6,0x201008040201,35⟩,
  ⟨[16,12,10],0x6,0x201008040201,36⟩,
  ⟨[16,12,11],0x5,0x1008040201,37⟩,
  ⟨[16,12,12],0x5,0x1008040201,38⟩,
  ⟨[16,13,6],0x6,0x201008040201,39⟩,
  ⟨[16,13,7],0x6,0x201008040201,40⟩,
  ⟨[16,13,8],0x6,0x201008040201,41⟩,
  ⟨[16,13,9],0x6,0x201008040201,42⟩]
def gateData19 : Array RowGate := #[
  ⟨[16,13,10],0x5,0x1008040201,43⟩,
  ⟨[16,13,11],0x5,0x1008040201,44⟩,
  ⟨[16,13,12],0x5,0x1008040201,45⟩,
  ⟨[16,13,13],0x5,0x1008040201,46⟩,
  ⟨[16,14,6],0x6,0x201008040201,47⟩,
  ⟨[16,14,7],0x6,0x201008040201,48⟩,
  ⟨[16,14,8],0x6,0x201008040201,49⟩,
  ⟨[16,14,9],0x5,0x1008040201,50⟩,
  ⟨[16,14,10],0x5,0x1008040201,51⟩,
  ⟨[16,14,11],0x5,0x1008040201,52⟩,
  ⟨[16,14,12],0x5,0x1008040201,53⟩,
  ⟨[16,14,13],0x4,0x8040201,54⟩,
  ⟨[16,14,14],0x4,0x8040201,55⟩,
  ⟨[16,15,6],0x6,0x201008040201,56⟩,
  ⟨[16,15,7],0x6,0x201008040201,57⟩,
  ⟨[16,15,8],0x5,0x1008040201,58⟩]
def gateData20 : Array RowGate := #[
  ⟨[16,15,9],0x5,0x1008040201,59⟩,
  ⟨[16,15,10],0x5,0x1008040201,60⟩,
  ⟨[16,15,11],0x5,0x1008040201,61⟩,
  ⟨[16,15,12],0x4,0x8040201,62⟩,
  ⟨[16,15,13],0x4,0x8040201,63⟩,
  ⟨[16,15,14],0x4,0x8040201,64⟩,
  ⟨[16,15,15],0x4,0x8040201,65⟩,
  ⟨[16,16,5],0x6,0x201008040201,66⟩,
  ⟨[16,16,6],0x6,0x201008040201,67⟩,
  ⟨[16,16,7],0x5,0x1008040201,68⟩,
  ⟨[16,16,8],0x5,0x1008040201,69⟩,
  ⟨[16,16,9],0x5,0x1008040201,70⟩,
  ⟨[16,16,10],0x5,0x1008040201,71⟩,
  ⟨[16,16,11],0x4,0x8040201,72⟩,
  ⟨[16,16,12],0x4,0x8040201,73⟩,
  ⟨[16,16,13],0x4,0x8040201,74⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,16,14],0x4,0x8040201,75⟩,
  ⟨[17,9,9],0x6,0x201008040201,25⟩,
  ⟨[17,10,8],0x6,0x201008040201,26⟩,
  ⟨[17,10,9],0x6,0x201008040201,27⟩,
  ⟨[17,10,10],0x6,0x201008040201,28⟩,
  ⟨[17,11,8],0x6,0x201008040201,29⟩,
  ⟨[17,11,9],0x6,0x201008040201,30⟩,
  ⟨[17,11,10],0x6,0x201008040201,31⟩,
  ⟨[17,11,11],0x5,0x1008040201,32⟩,
  ⟨[17,12,7],0x6,0x201008040201,33⟩,
  ⟨[17,12,8],0x6,0x201008040201,34⟩,
  ⟨[17,12,9],0x6,0x201008040201,35⟩,
  ⟨[17,12,10],0x5,0x1008040201,36⟩,
  ⟨[17,12,11],0x5,0x1008040201,37⟩,
  ⟨[17,12,12],0x5,0x1008040201,38⟩,
  ⟨[17,13,6],0x6,0x201008040201,39⟩]
def gateData22 : Array RowGate := #[
  ⟨[17,13,7],0x6,0x201008040201,40⟩,
  ⟨[17,13,8],0x6,0x201008040201,41⟩,
  ⟨[17,13,9],0x5,0x1008040201,42⟩,
  ⟨[17,13,10],0x5,0x1008040201,43⟩,
  ⟨[17,13,11],0x5,0x1008040201,44⟩,
  ⟨[17,13,12],0x5,0x1008040201,45⟩,
  ⟨[17,13,13],0x4,0x8040201,46⟩,
  ⟨[17,14,6],0x6,0x201008040201,47⟩,
  ⟨[17,14,7],0x6,0x201008040201,48⟩,
  ⟨[17,14,8],0x5,0x1008040201,49⟩,
  ⟨[17,14,9],0x5,0x1008040201,50⟩,
  ⟨[17,14,10],0x5,0x1008040201,51⟩,
  ⟨[17,14,11],0x5,0x1008040201,52⟩,
  ⟨[17,14,12],0x4,0x8040201,53⟩,
  ⟨[17,14,13],0x4,0x8040201,54⟩,
  ⟨[17,15,6],0x6,0x201008040201,56⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,15,7],0x5,0x1008040201,57⟩,
  ⟨[17,15,8],0x5,0x1008040201,58⟩,
  ⟨[17,15,9],0x5,0x1008040201,59⟩,
  ⟨[17,15,10],0x5,0x1008040201,60⟩,
  ⟨[17,15,11],0x4,0x8040201,61⟩,
  ⟨[17,15,12],0x4,0x8040201,62⟩,
  ⟨[17,16,5],0x6,0x201008040201,66⟩,
  ⟨[17,16,6],0x5,0x1008040201,67⟩,
  ⟨[17,16,7],0x5,0x1008040201,68⟩,
  ⟨[17,16,8],0x5,0x1008040201,69⟩,
  ⟨[17,16,9],0x5,0x1008040201,70⟩,
  ⟨[17,16,10],0x4,0x8040201,71⟩,
  ⟨[17,16,11],0x4,0x8040201,72⟩,
  ⟨[17,17,5],0x5,0x1008040201,78⟩,
  ⟨[17,17,6],0x5,0x1008040201,79⟩,
  ⟨[17,17,7],0x5,0x1008040201,80⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,17,8],0x5,0x1008040201,81⟩,
  ⟨[17,17,9],0x4,0x8040201,82⟩,
  ⟨[17,17,10],0x4,0x8040201,83⟩,
  ⟨[18,9,9],0x6,0x201008040201,25⟩,
  ⟨[18,10,8],0x6,0x201008040201,26⟩,
  ⟨[18,10,9],0x6,0x201008040201,27⟩,
  ⟨[18,10,10],0x6,0x201008040201,28⟩,
  ⟨[18,11,8],0x6,0x201008040201,29⟩,
  ⟨[18,11,9],0x6,0x201008040201,30⟩,
  ⟨[18,11,10],0x5,0x1008040201,31⟩,
  ⟨[18,11,11],0x5,0x1008040201,32⟩,
  ⟨[18,12,7],0x6,0x201008040201,33⟩,
  ⟨[18,12,8],0x6,0x201008040201,34⟩,
  ⟨[18,12,9],0x5,0x1008040201,35⟩,
  ⟨[18,12,10],0x5,0x1008040201,36⟩,
  ⟨[18,12,11],0x5,0x1008040201,37⟩]
def gateData25 : Array RowGate := #[
  ⟨[18,12,12],0x5,0x1008040201,38⟩,
  ⟨[18,13,6],0x6,0x201008040201,39⟩,
  ⟨[18,13,7],0x6,0x201008040201,40⟩,
  ⟨[18,13,8],0x5,0x1008040201,41⟩,
  ⟨[18,13,9],0x5,0x1008040201,42⟩,
  ⟨[18,13,10],0x5,0x1008040201,43⟩,
  ⟨[18,13,11],0x5,0x1008040201,44⟩,
  ⟨[18,14,6],0x6,0x201008040201,47⟩,
  ⟨[18,14,7],0x5,0x1008040201,48⟩,
  ⟨[18,14,8],0x5,0x1008040201,49⟩,
  ⟨[18,14,9],0x5,0x1008040201,50⟩,
  ⟨[18,14,10],0x5,0x1008040201,51⟩,
  ⟨[18,15,6],0x5,0x1008040201,56⟩,
  ⟨[18,15,7],0x5,0x1008040201,57⟩,
  ⟨[18,15,8],0x5,0x1008040201,58⟩,
  ⟨[18,15,9],0x5,0x1008040201,59⟩]
def gateData26 : Array RowGate := #[
  ⟨[18,16,5],0x5,0x1008040201,66⟩,
  ⟨[18,16,6],0x5,0x1008040201,67⟩,
  ⟨[18,16,7],0x5,0x1008040201,68⟩,
  ⟨[18,16,8],0x5,0x1008040201,69⟩,
  ⟨[18,17,5],0x5,0x1008040201,78⟩,
  ⟨[18,17,6],0x5,0x1008040201,79⟩,
  ⟨[18,17,7],0x5,0x1008040201,80⟩,
  ⟨[18,18,5],0x5,0x1008040201,91⟩,
  ⟨[18,18,6],0x5,0x1008040201,92⟩,
  ⟨[19,9,9],0x6,0x201008040201,25⟩,
  ⟨[19,10,8],0x6,0x201008040201,26⟩,
  ⟨[19,10,9],0x6,0x201008040201,27⟩,
  ⟨[19,10,10],0x5,0x1008040201,28⟩,
  ⟨[19,11,8],0x6,0x201008040201,29⟩,
  ⟨[19,11,9],0x5,0x1008040201,30⟩,
  ⟨[19,11,10],0x5,0x1008040201,31⟩]
def gateData27 : Array RowGate := #[
  ⟨[19,12,7],0x6,0x201008040201,33⟩,
  ⟨[19,12,8],0x5,0x1008040201,34⟩,
  ⟨[19,12,9],0x5,0x1008040201,35⟩,
  ⟨[19,13,6],0x6,0x201008040201,39⟩,
  ⟨[19,13,7],0x5,0x1008040201,40⟩,
  ⟨[19,13,8],0x5,0x1008040201,41⟩,
  ⟨[19,14,6],0x5,0x1008040201,47⟩,
  ⟨[19,14,7],0x5,0x1008040201,48⟩,
  ⟨[19,15,6],0x5,0x1008040201,56⟩,
  ⟨[19,16,5],0x5,0x1008040201,66⟩,
  ⟨[20,9,9],0x6,0x201008040201,25⟩,
  ⟨[20,10,8],0x6,0x201008040201,26⟩,
  ⟨[9,9,9,9],0x2148,0x1005400000000000000000000000000000000000000000000000001008090480a8000000000000000000000000000000000000000000010080402008040201,165⟩,
  ⟨[10,9,9,9],0x1147,0x2c0000000000000000000000000000000000000000000000000100802a150a8000000000000000000000000000000000000000000000080402008040201,165⟩,
  ⟨[10,10,9,9],0x1107,0x5400000000000000000000000000000000000000000000000000008040150a8000000000000000000000000000000000000000000000080402008040201,166⟩,
  ⟨[10,10,10,8],0x1107,0x5400000000000000000000000000000000000000000000000000008040150a8000000000000000000000000000000000000000000000080402008040201,167⟩]
def gateData28 : Array RowGate := #[
  ⟨[10,10,10,9],0x1107,0x5400000000000000000000000000000000000000000000000000008040150a8000000000000000000000000000000000000000000000080402008040201,168⟩,
  ⟨[10,10,10,10],0xc7,0x40150a8000000000000000000000000000000000000000000000080402008040201,169⟩,
  ⟨[11,9,9,9],0x1107,0x2c0000000000000000000000000000000000000000000000000001242a15058000000000000000000000000000000000000000000000080402008040201,165⟩,
  ⟨[11,10,9,9],0x107,0x8040150a8000000000000000000000000000000000000000000000080402008040201,166⟩,
  ⟨[11,10,10,8],0x1107,0x2c00000000000000000000000000000000000000000000000000008040150a8000000000000000000000000000000000000000000000080402008040201,167⟩,
  ⟨[11,10,10,9],0xc7,0x40150a8000000000000000000000000000000000000000000000080402008040201,168⟩,
  ⟨[11,10,10,10],0xc6,0x40150a8000000000000000000000000000000000000000000000000402008040201,169⟩,
  ⟨[11,11,9,9],0xc7,0x40150a8000000000000000000000000000000000000000000000080402008040201,170⟩,
  ⟨[11,11,10,8],0xc7,0x40150a8000000000000000000000000000000000000000000000080402008040201,171⟩,
  ⟨[11,11,10,9],0xc6,0x94150a8000000000000000000000000000000000000000000000000402010040201,172⟩,
  ⟨[11,11,10,10],0x86,0x200a8000000000000000000000000000000000000000000000002c02010040201,173⟩,
  ⟨[11,11,11,8],0xc6,0x94150a8000000000000000000000000000000000000000000000000402010040201,174⟩,
  ⟨[11,11,11,9],0xc6,0x94150a8000000000000000000000000000000000000000000000000402010040201,175⟩,
  ⟨[11,11,11,10],0x85,0x200a8000000000000000000000000000000000000000000000000002010040201,176⟩,
  ⟨[11,11,11,11],0x85,0x4a0a8000000000000000000000000000000000000000000000000002010040201,177⟩,
  ⟨[12,9,9,9],0x107,0x1a4580b058000000000000000000000000000000000000000000000080402008040201,165⟩]
def gateData29 : Array RowGate := #[
  ⟨[12,10,9,9],0xc7,0x580b058000000000000000000000000000000000000000000000080402008040201,166⟩,
  ⟨[12,10,10,8],0xc7,0x580b058000000000000000000000000000000000000000000000080402008040201,167⟩,
  ⟨[12,10,10,9],0xc6,0x580b058000000000000000000000000000000000000000000000000402008040201,168⟩,
  ⟨[12,10,10,10],0x85,0x15058000000000000000000000000000000000000000000000000002010040201,169⟩,
  ⟨[12,11,9,9],0xc6,0x920b058000000000000000000000000000000000000000000000000402010040201,170⟩,
  ⟨[12,11,10,8],0xc6,0x920b058000000000000000000000000000000000000000000000000402010040201,171⟩,
  ⟨[12,11,10,9],0x85,0x15058000000000000000000000000000000000000000000000000002010040201,172⟩,
  ⟨[12,11,10,10],0x4,0x10040201,173⟩,
  ⟨[12,11,11,8],0xc5,0x9215058000000000000000000000000000000000000000000000000002010040201,174⟩,
  ⟨[12,11,11,9],0x4,0x10040201,175⟩,
  ⟨[12,11,11,10],0x4,0x10040201,176⟩,
  ⟨[12,11,11,11],0x4,0x10040201,177⟩,
  ⟨[12,12,9,9],0x85,0x15058000000000000000000000000000000000000000000000000002010040201,178⟩,
  ⟨[12,12,10,8],0x85,0x15058000000000000000000000000000000000000000000000000002010040201,179⟩,
  ⟨[12,12,10,9],0x4,0x10040201,180⟩,
  ⟨[12,12,10,10],0x4,0x10040201,181⟩]
def gateData30 : Array RowGate := #[
  ⟨[12,12,11,8],0x4,0x10040201,182⟩,
  ⟨[12,12,11,9],0x4,0x10040201,183⟩,
  ⟨[12,12,11,10],0x4,0x10040201,184⟩,
  ⟨[12,12,11,11],0x4,0x10080201,185⟩,
  ⟨[12,12,12,7],0x4,0x10040201,186⟩,
  ⟨[12,12,12,8],0x4,0x10040201,187⟩,
  ⟨[12,12,12,9],0x4,0x10040201,188⟩,
  ⟨[12,12,12,10],0x4,0x10080201,189⟩,
  ⟨[12,12,12,11],0x4,0x10080201,190⟩,
  ⟨[12,12,12,12],0x3,0x80201,191⟩,
  ⟨[13,9,9,9],0x5,0x2008040201,165⟩,
  ⟨[13,10,9,9],0x5,0x2008040201,166⟩,
  ⟨[13,10,10,8],0x5,0x2008040201,167⟩,
  ⟨[13,10,10,9],0x5,0x2008040201,168⟩,
  ⟨[13,10,10,10],0x4,0x10040201,169⟩,
  ⟨[13,11,9,9],0x5,0x2010040201,170⟩]
def gateData31 : Array RowGate := #[
  ⟨[13,11,10,8],0x5,0x2010040201,171⟩,
  ⟨[13,11,10,9],0x4,0x10040201,172⟩,
  ⟨[13,11,10,10],0x4,0x10040201,173⟩,
  ⟨[13,11,11,8],0x4,0x10040201,174⟩,
  ⟨[13,11,11,9],0x4,0x10040201,175⟩,
  ⟨[13,11,11,10],0x4,0x10040201,176⟩,
  ⟨[13,11,11,11],0x4,0x10080201,177⟩,
  ⟨[13,12,9,9],0x4,0x10040201,178⟩,
  ⟨[13,12,10,8],0x4,0x10040201,179⟩,
  ⟨[13,12,10,9],0x4,0x10040201,180⟩,
  ⟨[13,12,10,10],0x4,0x10080201,181⟩,
  ⟨[13,12,11,8],0x4,0x10040201,182⟩,
  ⟨[13,12,11,9],0x4,0x10040201,183⟩,
  ⟨[13,12,11,10],0x4,0x10080201,184⟩,
  ⟨[13,12,11,11],0x4,0xb0080201,185⟩,
  ⟨[13,12,12,7],0x4,0x10040201,186⟩]
def gateData32 : Array RowGate := #[
  ⟨[13,12,12,8],0x4,0x10040201,187⟩,
  ⟨[13,12,12,9],0x4,0x10080201,188⟩,
  ⟨[13,12,12,10],0x4,0xb0080201,189⟩,
  ⟨[13,12,12,11],0x3,0x80201,190⟩,
  ⟨[13,12,12,12],0x3,0x80201,191⟩,
  ⟨[13,13,9,9],0x4,0x10040201,192⟩,
  ⟨[13,13,10,8],0x4,0x10040201,193⟩,
  ⟨[13,13,10,9],0x4,0x10080201,194⟩,
  ⟨[13,13,10,10],0x4,0xb0080201,195⟩,
  ⟨[13,13,11,8],0x4,0x10080201,196⟩,
  ⟨[13,13,11,9],0x4,0x10080201,197⟩,
  ⟨[13,13,11,10],0x4,0xb0080201,198⟩,
  ⟨[13,13,11,11],0x3,0x580201,199⟩,
  ⟨[13,13,12,7],0x4,0x10080201,200⟩,
  ⟨[13,13,12,8],0x4,0x10080201,201⟩,
  ⟨[13,13,12,9],0x4,0xb0080201,202⟩]
def gateData33 : Array RowGate := #[
  ⟨[13,13,12,10],0x3,0x580201,203⟩,
  ⟨[13,13,12,11],0x3,0x80201,204⟩,
  ⟨[13,13,12,12],0x3,0x80201,205⟩,
  ⟨[13,13,13,6],0x4,0x10040201,206⟩,
  ⟨[13,13,13,7],0x4,0x10080201,207⟩,
  ⟨[13,13,13,8],0x4,0x10040201,208⟩,
  ⟨[13,13,13,9],0x3,0x80201,209⟩,
  ⟨[13,13,13,10],0x3,0x80201,210⟩,
  ⟨[13,13,13,11],0x3,0x80201,211⟩,
  ⟨[13,13,13,12],0x3,0x580201,212⟩,
  ⟨[13,13,13,13],0x3,0x580201,213⟩,
  ⟨[14,9,9,9],0x5,0x2008040201,165⟩,
  ⟨[14,10,9,9],0x5,0x2008040201,166⟩,
  ⟨[14,10,10,8],0x5,0x2008040201,167⟩,
  ⟨[14,10,10,9],0x4,0x8040201,168⟩,
  ⟨[14,10,10,10],0x4,0x10040201,169⟩]
def gateData34 : Array RowGate := #[
  ⟨[14,11,9,9],0x4,0x10040201,170⟩,
  ⟨[14,11,10,8],0x4,0x10040201,171⟩,
  ⟨[14,11,10,9],0x4,0x10040201,172⟩,
  ⟨[14,11,10,10],0x4,0x10040201,173⟩,
  ⟨[14,11,11,8],0x4,0x10040201,174⟩,
  ⟨[14,11,11,9],0x4,0x10040201,175⟩,
  ⟨[14,11,11,10],0x4,0x10040201,176⟩,
  ⟨[14,11,11,11],0x4,0x10080201,177⟩,
  ⟨[14,12,9,9],0x4,0xb0040201,178⟩,
  ⟨[14,12,10,8],0x4,0xb0040201,179⟩,
  ⟨[14,12,10,9],0x4,0x10040201,180⟩,
  ⟨[14,12,10,10],0x4,0x10080201,181⟩,
  ⟨[14,12,11,8],0x4,0x10040201,182⟩,
  ⟨[14,12,11,9],0x4,0x10040201,183⟩,
  ⟨[14,12,11,10],0x4,0x10080201,184⟩,
  ⟨[14,12,11,11],0x3,0x80201,185⟩]
def gateData35 : Array RowGate := #[
  ⟨[14,12,12,7],0x4,0x10040201,186⟩,
  ⟨[14,12,12,8],0x4,0x10040201,187⟩,
  ⟨[14,12,12,9],0x4,0x10080201,188⟩,
  ⟨[14,12,12,10],0x3,0x80201,189⟩,
  ⟨[14,12,12,11],0x3,0x80201,190⟩,
  ⟨[14,12,12,12],0x3,0x580201,191⟩,
  ⟨[14,13,9,9],0x4,0x10040201,192⟩,
  ⟨[14,13,10,8],0x4,0x10040201,193⟩,
  ⟨[14,13,10,9],0x4,0x10080201,194⟩,
  ⟨[14,13,10,10],0x4,0xb0080201,195⟩,
  ⟨[14,13,11,8],0x4,0x10080201,196⟩,
  ⟨[14,13,11,9],0x4,0x10080201,197⟩,
  ⟨[14,13,11,10],0x3,0x80201,198⟩,
  ⟨[14,13,11,11],0x3,0x580201,199⟩,
  ⟨[14,13,12,7],0x4,0x10080201,200⟩,
  ⟨[14,13,12,8],0x4,0x10080201,201⟩]
def gateData36 : Array RowGate := #[
  ⟨[14,13,12,9],0x3,0x80201,202⟩,
  ⟨[14,13,12,10],0x3,0x580201,203⟩,
  ⟨[14,13,12,11],0x3,0x580201,204⟩,
  ⟨[14,13,13,6],0x4,0x10040201,206⟩,
  ⟨[14,13,13,7],0x4,0x10080201,207⟩,
  ⟨[14,13,13,8],0x3,0x80201,208⟩,
  ⟨[14,13,13,9],0x3,0x80201,209⟩,
  ⟨[14,13,13,10],0x3,0x580201,210⟩,
  ⟨[14,14,9,9],0x4,0x10080201,214⟩,
  ⟨[14,14,10,8],0x4,0x10080201,215⟩,
  ⟨[14,14,10,9],0x4,0xb0080201,216⟩,
  ⟨[14,14,10,10],0x3,0x580201,217⟩,
  ⟨[14,14,11,8],0x4,0x10080201,218⟩,
  ⟨[14,14,11,9],0x3,0x80201,219⟩,
  ⟨[14,14,11,10],0x3,0x580201,220⟩,
  ⟨[14,14,11,11],0x3,0x580201,221⟩]
def gateData37 : Array RowGate := #[
  ⟨[14,14,12,7],0x4,0xb0080201,222⟩,
  ⟨[14,14,12,8],0x3,0x80201,223⟩,
  ⟨[14,14,12,9],0x3,0x580201,224⟩,
  ⟨[14,14,12,10],0x3,0x580201,225⟩,
  ⟨[14,14,13,6],0x4,0x10080201,228⟩,
  ⟨[14,14,13,7],0x3,0x80201,229⟩,
  ⟨[14,14,13,8],0x3,0x80201,230⟩,
  ⟨[14,14,13,9],0x3,0x580201,231⟩,
  ⟨[14,14,14,6],0x3,0x80201,236⟩,
  ⟨[14,14,14,7],0x3,0x80201,237⟩,
  ⟨[14,14,14,8],0x3,0x80201,238⟩,
  ⟨[15,9,9,9],0x5,0x2008040201,165⟩,
  ⟨[15,10,9,9],0x4,0x10040201,166⟩,
  ⟨[15,10,10,8],0x4,0x10040201,167⟩,
  ⟨[15,10,10,9],0x4,0x8040201,168⟩,
  ⟨[15,10,10,10],0x4,0x10040201,169⟩]
def gateData38 : Array RowGate := #[
  ⟨[15,11,9,9],0x4,0x10040201,170⟩,
  ⟨[15,11,10,8],0x4,0x10040201,171⟩,
  ⟨[15,11,10,9],0x4,0x10040201,172⟩,
  ⟨[15,11,10,10],0x4,0xb0040201,173⟩,
  ⟨[15,11,11,8],0x4,0x10040201,174⟩,
  ⟨[15,11,11,9],0x4,0x10040201,175⟩,
  ⟨[15,11,11,10],0x4,0x10040201,176⟩,
  ⟨[15,11,11,11],0x3,0x80201,177⟩,
  ⟨[15,12,9,9],0x4,0xb0040201,178⟩,
  ⟨[15,12,10,8],0x4,0xb0040201,179⟩,
  ⟨[15,12,10,9],0x4,0xb0040201,180⟩,
  ⟨[15,12,10,10],0x4,0x10080201,181⟩,
  ⟨[15,12,11,8],0x4,0xb0040201,182⟩,
  ⟨[15,12,11,9],0x4,0x10040201,183⟩,
  ⟨[15,12,11,10],0x3,0x80201,184⟩,
  ⟨[15,12,12,7],0x4,0xb0040201,186⟩]
def gateData39 : Array RowGate := #[
  ⟨[15,12,12,8],0x4,0x10040201,187⟩,
  ⟨[15,12,12,9],0x3,0x80201,188⟩,
  ⟨[15,13,9,9],0x4,0xb0040201,192⟩,
  ⟨[15,13,10,8],0x4,0xb0040201,193⟩,
  ⟨[15,13,10,9],0x4,0x10080201,194⟩,
  ⟨[15,13,10,10],0x3,0x80201,195⟩,
  ⟨[15,13,11,8],0x4,0x10080201,196⟩,
  ⟨[15,13,11,9],0x3,0x80201,197⟩,
  ⟨[15,13,12,7],0x4,0x10080201,200⟩,
  ⟨[15,13,12,8],0x3,0x80201,201⟩,
  ⟨[15,13,13,6],0x4,0x10040201,206⟩,
  ⟨[15,13,13,7],0x3,0x80201,207⟩,
  ⟨[15,14,9,9],0x4,0x10080201,214⟩,
  ⟨[15,14,10,8],0x4,0x10080201,215⟩,
  ⟨[15,14,10,9],0x3,0x80201,216⟩,
  ⟨[15,14,11,8],0x3,0x80201,218⟩]
def gateData40 : Array RowGate := #[
  ⟨[15,14,12,7],0x3,0x80201,222⟩,
  ⟨[15,14,13,6],0x3,0x80201,228⟩,
  ⟨[15,15,9,9],0x3,0x80201,245⟩,
  ⟨[15,15,10,8],0x3,0x80201,246⟩,
  ⟨[16,9,9,9],0x4,0x8040201,165⟩,
  ⟨[16,10,9,9],0x4,0x10040201,166⟩,
  ⟨[16,10,10,8],0x4,0x10040201,167⟩,
  ⟨[16,10,10,9],0x4,0x10040201,168⟩,
  ⟨[16,10,10,10],0x4,0x10040201,169⟩,
  ⟨[16,11,9,9],0x4,0x10040201,170⟩,
  ⟨[16,11,10,8],0x4,0x10040201,171⟩,
  ⟨[16,11,10,9],0x4,0x10040201,172⟩,
  ⟨[16,11,11,8],0x4,0x10040201,174⟩,
  ⟨[16,12,9,9],0x4,0xb0040201,178⟩,
  ⟨[16,12,10,8],0x4,0xb0040201,179⟩,
  ⟨[17,9,9,9],0x4,0x8040201,165⟩]
def gateData41 : Array RowGate := #[
  ⟨[9,9,9,9,9],0x84,0x682a0000000000000000000000000000000000000000000000000000010040201,444⟩,
  ⟨[10,9,9,9,9],0x44,0x240000000000000000000000000000000000000000000000000000010040201,444⟩,
  ⟨[10,10,9,9,9],0x44,0x240000000000000000000000000000000000000000000000000000010080201,445⟩,
  ⟨[10,10,10,9,9],0x44,0x2a0000000000000000000000000000000000000000000000000000010080201,446⟩,
  ⟨[10,10,10,10,8],0x44,0x2a0000000000000000000000000000000000000000000000000000010080201,447⟩,
  ⟨[10,10,10,10,9],0x3,0x80201,448⟩,
  ⟨[10,10,10,10,10],0x3,0x80201,449⟩,
  ⟨[11,9,9,9,9],0x4,0x10080201,444⟩,
  ⟨[11,10,9,9,9],0x3,0x80201,445⟩,
  ⟨[11,10,10,9,9],0x3,0x80201,446⟩,
  ⟨[11,10,10,10,8],0x3,0x80201,447⟩,
  ⟨[11,10,10,10,9],0x3,0x80201,448⟩,
  ⟨[11,10,10,10,10],0x3,0x80201,449⟩,
  ⟨[11,11,9,9,9],0x3,0x80201,450⟩,
  ⟨[11,11,10,9,9],0x3,0x80201,451⟩,
  ⟨[11,11,10,10,8],0x3,0x80201,452⟩]
def gateData42 : Array RowGate := #[
  ⟨[11,11,10,10,9],0x3,0x80201,453⟩,
  ⟨[11,11,10,10,10],0x3,0x80201,454⟩,
  ⟨[11,11,11,9,9],0x3,0x80201,455⟩,
  ⟨[11,11,11,10,8],0x3,0x80201,456⟩,
  ⟨[11,11,11,10,9],0x3,0x80201,457⟩,
  ⟨[11,11,11,10,10],0x3,0x580401,458⟩,
  ⟨[11,11,11,11,8],0x3,0x80201,459⟩,
  ⟨[11,11,11,11,9],0x3,0x80201,460⟩,
  ⟨[11,11,11,11,10],0x2,0x401,461⟩,
  ⟨[11,11,11,11,11],0x2,0x401,462⟩,
  ⟨[12,9,9,9,9],0x3,0x80201,444⟩,
  ⟨[12,10,9,9,9],0x3,0x80201,445⟩,
  ⟨[12,10,10,9,9],0x3,0x80201,446⟩,
  ⟨[12,10,10,10,8],0x3,0x80201,447⟩,
  ⟨[12,10,10,10,9],0x3,0x80201,448⟩,
  ⟨[12,10,10,10,10],0x3,0x580201,449⟩]
def gateData43 : Array RowGate := #[
  ⟨[12,11,9,9,9],0x3,0x80201,450⟩,
  ⟨[12,11,10,9,9],0x3,0x580201,451⟩,
  ⟨[12,11,10,10,8],0x3,0x80201,452⟩,
  ⟨[12,11,10,10,9],0x3,0x580201,453⟩,
  ⟨[12,11,10,10,10],0x3,0x80201,454⟩,
  ⟨[12,11,11,9,9],0x3,0x580201,455⟩,
  ⟨[12,11,11,10,8],0x3,0x580201,456⟩,
  ⟨[12,11,11,10,9],0x3,0x80201,457⟩,
  ⟨[12,11,11,10,10],0x2,0x401,458⟩,
  ⟨[12,11,11,11,8],0x3,0x80201,459⟩,
  ⟨[12,11,11,11,9],0x2,0x201,460⟩,
  ⟨[12,12,9,9,9],0x3,0x580201,463⟩,
  ⟨[12,12,10,9,9],0x3,0x580201,464⟩,
  ⟨[12,12,10,10,8],0x3,0x580201,465⟩,
  ⟨[12,12,10,10,9],0x3,0x80201,466⟩,
  ⟨[12,12,10,10,10],0x2,0x401,467⟩]
def gateData44 : Array RowGate := #[
  ⟨[12,12,11,9,9],0x3,0x80201,468⟩,
  ⟨[12,12,11,10,8],0x3,0x80201,469⟩,
  ⟨[12,12,11,10,9],0x2,0x401,470⟩,
  ⟨[12,12,11,11,8],0x2,0x201,472⟩,
  ⟨[12,12,12,9,9],0x2,0x401,476⟩,
  ⟨[12,12,12,10,8],0x2,0x401,477⟩,
  ⟨[13,9,9,9,9],0x3,0x80201,444⟩,
  ⟨[13,10,9,9,9],0x3,0x80201,445⟩,
  ⟨[13,10,10,9,9],0x3,0x80201,446⟩,
  ⟨[13,10,10,10,8],0x3,0x80201,447⟩,
  ⟨[13,10,10,10,9],0x3,0x80201,448⟩,
  ⟨[13,11,9,9,9],0x3,0x80201,450⟩,
  ⟨[13,11,10,9,9],0x3,0x580201,451⟩,
  ⟨[13,11,10,10,8],0x3,0x80201,452⟩,
  ⟨[13,12,9,9,9],0x3,0x580201,463⟩,
  ⟨[14,9,9,9,9],0x3,0x80201,444⟩]
def gateData45 : Array RowGate := #[
  ⟨[9,9,9,9,9,9],0x2,0x201,656⟩,
  ⟨[10,9,9,9,9,9],0x2,0x201,656⟩,
  ⟨[10,10,9,9,9,9],0x2,0x401,657⟩,
  ⟨[10,10,10,9,9,9],0x2,0x401,658⟩,
  ⟨[10,10,10,10,9,9],0x2,0x401,659⟩,
  ⟨[10,10,10,10,10,8],0x2,0x401,660⟩,
  ⟨[11,9,9,9,9,9],0x2,0x201,656⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 727
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [120,120,120,120,120,120,120,120,2,135,135,135,135,135,135,2,147,147,147,147,147,2,156,156,156,2,162,162,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [327,327,327,327,327,66,374,374,374,374,66,416,416,66,441,66,66,66,66,66,66,66,66,66,66,3,381,381,381,78,420,420,78,78,78,78,78,78,78,78,78,78,78,3,423,91,91,91,91,91,91,91,91,91,91,3,105,105,105,105,105,105,105,105,105,3,121,121,121,121,121,121,121,3,136,136,136,136,136,136,3,148,148,148,148,3,157,157,157,3,163,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [531,531,531,531,206,579,579,579,206,634,206,206,206,206,206,206,206,206,206,39,596,596,228,641,228,228,228,228,228,228,228,228,39,259,259,259,259,259,259,259,259,39,300,300,300,300,300,300,39,351,351,351,351,351,39,401,401,401,39,435,435,39,39,39,39,39,39,39,39,39,39,39,4,600,600,236,236,236,236,236,236,236,236,236,47,267,267,267,267,267,267,267,47,308,308,308,308,308,308,47,359,359,359,359,47,407,407,407,47,438,47,47,47,47,47,47,47,47,47,47,47,4,276,276,276,276,276,276,276,56,317,317,317,317,317,56,367,367,367,367,56,412,412,56,440,56,56,56,56,56,56,56,56,56,56,4,328,328,328,328,328,67,375,375,375,67,417,417,67,67,67,67,67,67,67,67,67,67,67,4,382,382,382,79,421,79,79,79,79,79,79,79,79,79,79,4,424,92,92,92,92,92,92,92,92,92,92,4,106,106,106,106,106,106,106,106,4,122,122,122,122,122,122,122,4,137,137,137,137,137,4,149,149,149,149,4,158,158,4,164,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [484,484,484,484,484,484,186,511,511,511,511,511,186,560,560,560,186,623,623,186,186,186,186,186,186,186,186,186,33,525,525,525,525,200,574,574,574,200,632,200,200,200,200,200,200,200,200,200,33,592,592,222,640,222,222,222,222,222,222,222,222,33,253,253,253,253,253,253,253,253,33,294,294,294,294,294,294,33,345,345,345,345,345,33,395,395,395,33,432,432,33,33,33,33,33,33,33,33,33,33,33,5,532,532,532,532,207,580,580,207,635,207,207,207,207,207,207,207,207,40,597,597,229,229,229,229,229,229,229,229,229,40,260,260,260,260,260,260,260,40,301,301,301,301,301,301,40,352,352,352,352,40,402,402,402,40,436,40,40,40,40,40,40,40,40,40,40,40,5,601,237,237,237,237,237,237,237,237,48,268,268,268,268,268,268,268,48,309,309,309,309,309,48,360,360,360,360,48,408,408,48,439,48,48,48,48,48,48,48,48,48,48,5,277,277,277,277,277,277,57,318,318,318,318,318,57,368,368,368,57,413,413,57,57,57,57,57,57,57,57,57,57,57,5,329,329,329,329,68,376,376,376,68,418,68,68,68,68,68,68,68,68,68,68,5,383,383,80,422,80,80,80,80,80,80,80,80,80,80,5,93,93,93,93,93,93,93,93,93,5,107,107,107,107,107,107,107,107,5,123,123,123,123,123,123,5,138,138,138,138,138,5,150,150,150,5,159,159,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [725,660,660,660,660,660,660,447,666,666,666,666,447,685,685,685,447,713,447,447,447,447,447,447,447,447,167,671,671,671,671,452,690,690,452,717,452,452,452,452,452,452,452,167,701,701,465,465,465,465,465,465,465,465,167,492,492,492,492,492,492,167,541,541,541,541,541,167,605,605,605,167,646,646,167,167,167,167,167,167,167,167,167,167,26,675,675,675,456,694,694,456,456,456,456,456,456,456,456,171,705,469,469,469,469,469,469,469,171,496,496,496,496,496,496,171,545,545,545,545,171,609,609,609,171,650,171,171,171,171,171,171,171,171,171,26,709,477,477,477,477,477,477,477,179,504,504,504,504,504,179,553,553,553,553,179,617,617,179,654,179,179,179,179,179,179,179,179,179,26,518,518,518,518,518,193,567,567,567,193,627,627,193,193,193,193,193,193,193,193,193,26,585,585,585,215,637,215,215,215,215,215,215,215,215,215,26,643,246,246,246,246,246,246,246,246,26,287,287,287,287,287,287,287,26,338,338,338,338,338,26,388,388,388,388,26,426,426,26,443,26,26,26,26,26,26,26,26,26,26,26,6,678,678,678,459,697,459,459,459,459,459,459,459,174,707,472,472,472,472,472,472,472,174,499,499,499,499,499,174,548,548,548,548,174,612,612,174,652,174,174,174,174,174,174,174,174,174,29,480,480,480,480,480,480,182,507,507,507,507,507,182,556,556,556,182,620,620,182,182,182,182,182,182,182,182,182,29,521,521,521,521,196,570,570,570,196,630,196,196,196,196,196,196,196,196,196,29,588,588,218,639,218,218,218,218,218,218,218,218,29,249,249,249,249,249,249,249,249,29,290,290,290,290,290,290,29,341,341,341,341,341,29,391,391,391,29,429,429,29,29,29,29,29,29,29,29,29,29,29,6,485,485,485,485,485,485,187,512,512,512,512,187,561,561,561,187,624,187,187,187,187,187,187,187,187,187,34,526,526,526,526,201,575,575,201,633,201,201,201,201,201,201,201,201,34,593,593,223,223,223,223,223,223,223,223,223,34,254,254,254,254,254,254,254,34,295,295,295,295,295,295,34,346,346,346,346,34,396,396,396,34,433,34,34,34,34,34,34,34,34,34,34,34,6,533,533,533,208,581,581,208,208,208,208,208,208,208,208,208,41,598,230,230,230,230,230,230,230,230,41,261,261,261,261,261,261,261,41,302,302,302,302,302,41,353,353,353,353,41,403,403,41,437,41,41,41,41,41,41,41,41,41,41,6,602,238,238,238,238,238,238,238,238,49,269,269,269,269,269,269,49,310,310,310,310,310,49,361,361,361,49,409,409,49,49,49,49,49,49,49,49,49,49,49,6,278,278,278,278,278,278,58,319,319,319,319,58,369,369,369,58,414,58,58,58,58,58,58,58,58,58,58,6,330,330,330,330,69,377,377,69,419,69,69,69,69,69,69,69,69,69,69,6,384,384,81,81,81,81,81,81,81,81,81,81,6,94,94,94,94,94,94,94,94,94,6,108,108,108,108,108,108,108,6,124,124,124,124,124,124,6,139,139,139,139,6,151,151,151,6,160,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [720,720,720,720,656,721,721,656,726,656,656,656,656,656,656,444,722,722,657,657,657,657,657,657,657,444,663,663,663,663,663,444,682,682,682,682,444,710,710,444,719,444,444,444,444,444,444,444,444,165,723,658,658,658,658,658,658,445,664,664,664,664,664,445,683,683,683,445,711,711,445,445,445,445,445,445,445,445,165,669,669,669,669,450,688,688,688,450,715,450,450,450,450,450,450,450,450,165,699,699,463,718,463,463,463,463,463,463,463,165,490,490,490,490,490,490,490,165,539,539,539,539,539,165,603,603,603,603,165,644,644,165,655,165,165,165,165,165,165,165,165,165,25,724,659,659,659,659,659,659,446,665,665,665,665,446,684,684,684,446,712,446,446,446,446,446,446,446,446,166,670,670,670,670,451,689,689,451,716,451,451,451,451,451,451,451,166,700,700,464,464,464,464,464,464,464,464,166,491,491,491,491,491,491,166,540,540,540,540,540,166,604,604,604,166,645,645,166,166,166,166,166,166,166,166,166,166,25,674,674,674,455,693,693,455,455,455,455,455,455,455,455,170,704,468,468,468,468,468,468,468,170,495,495,495,495,495,495,170,544,544,544,544,170,608,608,608,170,649,170,170,170,170,170,170,170,170,170,25,708,476,476,476,476,476,476,476,178,503,503,503,503,503,178,552,552,552,552,178,616,616,178,653,178,178,178,178,178,178,178,178,178,25,517,517,517,517,517,192,566,566,566,192,626,626,192,192,192,192,192,192,192,192,192,25,584,584,584,214,636,214,214,214,214,214,214,214,214,214,25,642,245,245,245,245,245,245,245,245,25,286,286,286,286,286,286,286,25,337,337,337,337,337,25,387,387,387,387,25,425,425,25,442,25,25,25,25,25,25,25,25,25,25,25,7,661,661,661,661,661,448,667,667,667,667,448,686,686,448,714,448,448,448,448,448,448,448,168,672,672,672,453,691,691,453,453,453,453,453,453,453,453,168,702,466,466,466,466,466,466,466,168,493,493,493,493,493,493,168,542,542,542,542,168,606,606,606,168,647,168,168,168,168,168,168,168,168,168,27,676,676,676,457,695,457,457,457,457,457,457,457,172,706,470,470,470,470,470,470,470,172,497,497,497,497,497,172,546,546,546,546,172,610,610,172,651,172,172,172,172,172,172,172,172,172,27,478,478,478,478,478,478,180,505,505,505,505,505,180,554,554,554,180,618,618,180,180,180,180,180,180,180,180,180,27,519,519,519,519,194,568,568,568,194,628,194,194,194,194,194,194,194,194,194,27,586,586,216,638,216,216,216,216,216,216,216,216,27,247,247,247,247,247,247,247,247,27,288,288,288,288,288,288,27,339,339,339,339,339,27,389,389,389,27,427,427,27,27,27,27,27,27,27,27,27,27,27,7,679,679,460,698,460,460,460,460,460,460,460,175,473,473,473,473,473,473,175,500,500,500,500,500,175,549,549,549,175,613,613,175,175,175,175,175,175,175,175,175,30,481,481,481,481,481,481,183,508,508,508,508,183,557,557,557,183,621,183,183,183,183,183,183,183,183,183,30,522,522,522,522,197,571,571,197,631,197,197,197,197,197,197,197,197,30,589,589,219,219,219,219,219,219,219,219,219,30,250,250,250,250,250,250,250,30,291,291,291,291,291,291,30,342,342,342,342,30,392,392,392,30,430,30,30,30,30,30,30,30,30,30,30,30,7,486,486,486,486,486,188,513,513,513,513,188,562,562,188,625,188,188,188,188,188,188,188,188,35,527,527,527,202,576,576,202,202,202,202,202,202,202,202,202,35,594,224,224,224,224,224,224,224,224,35,255,255,255,255,255,255,255,35,296,296,296,296,296,35,347,347,347,347,35,397,397,35,434,35,35,35,35,35,35,35,35,35,35,7,534,534,534,209,582,209,209,209,209,209,209,209,209,42,599,231,231,231,231,231,231,231,231,42,262,262,262,262,262,262,42,303,303,303,303,303,42,354,354,354,42,404,404,42,42,42,42,42,42,42,42,42,42,42,7,239,239,239,239,239,239,239,50,270,270,270,270,270,270,50,311,311,311,311,50,362,362,362,50,410,50,50,50,50,50,50,50,50,50,50,7,279,279,279,279,279,59,320,320,320,320,59,370,370,59,415,59,59,59,59,59,59,59,59,59,59,7,331,331,331,70,378,378,70,70,70,70,70,70,70,70,70,70,7,385,82,82,82,82,82,82,82,82,82,82,7,95,95,95,95,95,95,95,95,7,109,109,109,109,109,109,109,7,125,125,125,125,125,7,140,140,140,140,7,152,152,7,161,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [662,662,662,662,662,449,668,668,668,449,687,687,449,449,449,449,449,449,449,449,169,673,673,673,454,692,454,454,454,454,454,454,454,169,703,467,467,467,467,467,467,467,169,494,494,494,494,494,169,543,543,543,543,169,607,607,169,648,169,169,169,169,169,169,169,169,169,28,677,677,458,696,458,458,458,458,458,458,458,173,471,471,471,471,471,471,173,498,498,498,498,498,173,547,547,547,173,611,611,173,173,173,173,173,173,173,173,173,28,479,479,479,479,479,479,181,506,506,506,506,181,555,555,555,181,619,181,181,181,181,181,181,181,181,181,28,520,520,520,520,195,569,569,195,629,195,195,195,195,195,195,195,195,28,587,587,217,217,217,217,217,217,217,217,217,28,248,248,248,248,248,248,248,28,289,289,289,289,289,289,28,340,340,340,340,28,390,390,390,28,428,28,28,28,28,28,28,28,28,28,28,28,8,680,680,461,461,461,461,461,461,461,176,474,474,474,474,474,474,176,501,501,501,501,176,550,550,550,176,614,176,176,176,176,176,176,176,176,176,31,482,482,482,482,482,184,509,509,509,509,184,558,558,184,622,184,184,184,184,184,184,184,184,31,523,523,523,198,572,572,198,198,198,198,198,198,198,198,198,31,590,220,220,220,220,220,220,220,220,31,251,251,251,251,251,251,251,31,292,292,292,292,292,31,343,343,343,343,31,393,393,31,431,31,31,31,31,31,31,31,31,31,31,8,487,487,487,487,487,189,514,514,514,189,563,563,189,189,189,189,189,189,189,189,189,36,528,528,528,203,577,203,203,203,203,203,203,203,203,36,595,225,225,225,225,225,225,225,225,36,256,256,256,256,256,256,36,297,297,297,297,297,36,348,348,348,36,398,398,36,36,36,36,36,36,36,36,36,36,36,8,535,535,210,583,210,210,210,210,210,210,210,210,43,232,232,232,232,232,232,232,43,263,263,263,263,263,263,43,304,304,304,304,43,355,355,355,43,405,43,43,43,43,43,43,43,43,43,43,8,240,240,240,240,240,240,240,51,271,271,271,271,271,51,312,312,312,312,51,363,363,51,411,51,51,51,51,51,51,51,51,51,51,8,280,280,280,280,280,60,321,321,321,60,371,371,60,60,60,60,60,60,60,60,60,60,8,332,332,332,71,379,71,71,71,71,71,71,71,71,71,71,8,386,83,83,83,83,83,83,83,83,83,8,96,96,96,96,96,96,96,96,8,110,110,110,110,110,110,8,126,126,126,126,126,8,141,141,141,8,153,153,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [681,462,462,462,462,462,462,462,177,475,475,475,475,475,177,502,502,502,502,177,551,551,177,615,177,177,177,177,177,177,177,177,32,483,483,483,483,483,185,510,510,510,185,559,559,185,185,185,185,185,185,185,185,185,32,524,524,524,199,573,199,199,199,199,199,199,199,199,32,591,221,221,221,221,221,221,221,221,32,252,252,252,252,252,252,32,293,293,293,293,293,32,344,344,344,32,394,394,32,32,32,32,32,32,32,32,32,32,32,9,488,488,488,488,190,515,515,515,190,564,190,190,190,190,190,190,190,190,37,529,529,204,578,204,204,204,204,204,204,204,204,37,226,226,226,226,226,226,226,37,257,257,257,257,257,257,37,298,298,298,298,37,349,349,349,37,399,37,37,37,37,37,37,37,37,37,37,9,536,536,211,211,211,211,211,211,211,211,44,233,233,233,233,233,233,233,44,264,264,264,264,264,44,305,305,305,305,44,356,356,44,406,44,44,44,44,44,44,44,44,44,44,9,241,241,241,241,241,241,52,272,272,272,272,272,52,313,313,313,52,364,364,52,52,52,52,52,52,52,52,52,52,9,281,281,281,281,61,322,322,322,61,372,61,61,61,61,61,61,61,61,61,61,9,333,333,72,380,72,72,72,72,72,72,72,72,72,9,84,84,84,84,84,84,84,84,84,9,97,97,97,97,97,97,97,9,111,111,111,111,111,111,9,127,127,127,127,9,142,142,142,9,154,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [489,489,489,489,191,516,516,191,565,191,191,191,191,191,191,191,191,38,530,530,205,205,205,205,205,205,205,205,38,227,227,227,227,227,227,227,38,258,258,258,258,258,38,299,299,299,299,38,350,350,38,400,38,38,38,38,38,38,38,38,38,38,10,537,212,212,212,212,212,212,212,212,45,234,234,234,234,234,234,45,265,265,265,265,265,45,306,306,306,45,357,357,45,45,45,45,45,45,45,45,45,45,10,242,242,242,242,242,242,53,273,273,273,273,53,314,314,314,53,365,53,53,53,53,53,53,53,53,53,53,10,282,282,282,282,62,323,323,62,373,62,62,62,62,62,62,62,62,62,10,334,334,73,73,73,73,73,73,73,73,73,73,10,85,85,85,85,85,85,85,85,10,98,98,98,98,98,98,98,10,112,112,112,112,112,10,128,128,128,128,10,143,143,10,155,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [538,213,213,213,213,213,213,213,46,235,235,235,235,235,235,46,266,266,266,266,46,307,307,307,46,358,46,46,46,46,46,46,46,46,46,46,11,243,243,243,243,243,54,274,274,274,274,54,315,315,54,366,54,54,54,54,54,54,54,54,54,11,283,283,283,63,324,324,63,63,63,63,63,63,63,63,63,63,11,335,74,74,74,74,74,74,74,74,74,11,86,86,86,86,86,86,86,86,11,99,99,99,99,99,99,11,113,113,113,113,113,11,129,129,129,11,144,144,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [244,244,244,244,244,55,275,275,275,55,316,316,55,55,55,55,55,55,55,55,55,55,12,284,284,284,64,325,64,64,64,64,64,64,64,64,64,12,336,75,75,75,75,75,75,75,75,75,12,87,87,87,87,87,87,87,12,100,100,100,100,100,100,12,114,114,114,114,12,130,130,130,12,145,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [285,285,65,326,65,65,65,65,65,65,65,65,65,13,76,76,76,76,76,76,76,76,13,88,88,88,88,88,88,88,13,101,101,101,101,101,13,115,115,115,115,13,131,131,13,146,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [77,77,77,77,77,77,77,77,14,89,89,89,89,89,89,14,102,102,102,102,102,14,116,116,116,14,132,132,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [90,90,90,90,90,90,15,103,103,103,103,15,117,117,117,15,133,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [104,104,104,104,16,118,118,16,134,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [119,119,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [19,19,19,19,19,19,19,19,0]
  | 22 => [20,20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,21,0]
  | 24 => [22,22,22,22,0]
  | 25 => [23,23,0]
  | 26 => [24,0]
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
  | 76 => []
  | 77 => []
  | 78 => [0]
  | _ => []


end ToroidalSide78Irreducible
end

section
namespace ToroidalSide78Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide78Irreducible
end

section
namespace ToroidalSide78Irreducible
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
end ToroidalSide78Irreducible
end

section
namespace ToroidalSide78Irreducible
private theorem gateBlocks_0_11 (b : ℕ) (low : 0 ≤ b) (high : b < 11) : gateBlock b=true := by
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

private theorem gateBlocks_11_23 (b : ℕ) (low : 11 ≤ b) (high : b < 23) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock21
  · exact gateBlock22

private theorem gateBlocks_0_23 (b : ℕ) (low : 0 ≤ b) (high : b < 23) : gateBlock b=true := by
  by_cases bound : b < 11
  · exact gateBlocks_0_11 b low bound
  · exact gateBlocks_11_23 b (by omega) high

private theorem gateBlocks_23_34 (b : ℕ) (low : 23 ≤ b) (high : b < 34) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock23
  · exact gateBlock24
  · exact gateBlock25
  · exact gateBlock26
  · exact gateBlock27
  · exact gateBlock28
  · exact gateBlock29
  · exact gateBlock30
  · exact gateBlock31
  · exact gateBlock32
  · exact gateBlock33

private theorem gateBlocks_34_46 (b : ℕ) (low : 34 ≤ b) (high : b < 46) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_23_46 (b : ℕ) (low : 23 ≤ b) (high : b < 46) : gateBlock b=true := by
  by_cases bound : b < 34
  · exact gateBlocks_23_34 b low bound
  · exact gateBlocks_34_46 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 46) : gateBlock b=true := by
  by_cases bound : b < 23
  · exact gateBlocks_0_23 b low bound
  · exact gateBlocks_23_46 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 727:=hi
  have group:=gateBlocks (i/16) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide78Irreducible
end

section
namespace ToroidalSide78Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 78 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 39 2 0 78

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 78 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 78 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=78) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 78 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 39 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide78Irreducible
end

section
namespace ToroidalSide78Irreducible
open ToroidalSide78Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 78)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=78 ∧ b*a/78 < width (gateData id).cap 0 0)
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
  (enum 38 b b (78-b)).map (b::·)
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

private theorem byFirst_21_30 (b : ℕ) (low : 21 ≤ b) (high : b < 30) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_30_40 (b : ℕ) (low : 30 ≤ b) (high : b < 40) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first30
  · exact first31
  · exact first32
  · exact first33
  · exact first34
  · exact first35
  · exact first36
  · exact first37
  · exact first38
  · exact first39

private theorem byFirst_21_40 (b : ℕ) (low : 21 ≤ b) (high : b < 40) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 30
  · exact byFirst_21_30 b low bound
  · exact byFirst_30_40 b (by omega) high

private theorem byFirst_2_40 (b : ℕ) (low : 2 ≤ b) (high : b < 40) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 21
  · exact byFirst_2_21 b low bound
  · exact byFirst_21_40 b (by omega) high

private theorem byFirst_40_49 (b : ℕ) (low : 40 ≤ b) (high : b < 49) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first40
  · exact first41
  · exact first42
  · exact first43
  · exact first44
  · exact first45
  · exact first46
  · exact first47
  · exact first48

private theorem byFirst_49_59 (b : ℕ) (low : 49 ≤ b) (high : b < 59) : cover (initial b) (origins b) = true := by
  interval_cases b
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

private theorem byFirst_40_59 (b : ℕ) (low : 40 ≤ b) (high : b < 59) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 49
  · exact byFirst_40_49 b low bound
  · exact byFirst_49_59 b (by omega) high

private theorem byFirst_59_69 (b : ℕ) (low : 59 ≤ b) (high : b < 69) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_69_79 (b : ℕ) (low : 69 ≤ b) (high : b < 79) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first69
  · exact first70
  · exact first71
  · exact first72
  · exact first73
  · exact first74
  · exact first75
  · exact first76
  · exact first77
  · exact first78

private theorem byFirst_59_79 (b : ℕ) (low : 59 ≤ b) (high : b < 79) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 69
  · exact byFirst_59_69 b low bound
  · exact byFirst_69_79 b (by omega) high

private theorem byFirst_40_79 (b : ℕ) (low : 40 ≤ b) (high : b < 79) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 59
  · exact byFirst_40_59 b low bound
  · exact byFirst_59_79 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 79) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 40
  · exact byFirst_2_40 b low bound
  · exact byFirst_40_79 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [78,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  unfold rootOK at h
  generalize s.reverse = w at h ⊢
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 78 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=78 ∧
      b*a/78 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide78Irreducible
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
namespace ToroidalSide78Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 78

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

end ToroidalSide78Strong
end

section
namespace ToroidalSide78Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 78 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [78,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[78,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [78,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide78Strong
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
namespace ToroidalSide78Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide78Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→78 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 78 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [78,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=78)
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
  change c.sum=78 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 78 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=78)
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

end ToroidalSide78Irreducible
end

section
namespace ToroidalSide78Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide78Strong
theorem shape78 (A : K→Finset K) (mass : (∑i,(A i).card)=78)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide78Irreducible
end
end ToroidalR8Vertical78

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H4 :=
  ToroidalR8Vertical78.ToroidalSide78Irreducible.shape78
