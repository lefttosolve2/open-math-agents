import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 95 by 95 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical95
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
namespace ToroidalSide95Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (95*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 95+15 ∧ 3*(3*t+4*q) ≤ 95+8 ∧ 3*p+2*(3*t+4*q) ≤ 95+1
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

end ToroidalSide95Strong
end

section
namespace ToroidalSide95Irreducible
open ToroidalSide95Strong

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
  let y:=95-r-2*p-3*t-4*q
  [95-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=95-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 95 ∧ (q=0 ∨ bound < 95*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 95*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 95*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((95*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(95*(e:ℤ)-a*x)+(b:ℤ)*(95*f-a*y)+(c:ℤ)*(95*g-a*p)+(d:ℤ)*(95*k-a*t)+(u:ℤ)*(95*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=95-(a+rest.sum)-2*p-3*t-4*q
  let x:=95-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 95 ∧ (q=0 ∨ bound < 95*u) := of_decide_eq_true ok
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
  have sc : 95*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((95*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 95*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 95*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [95-a,a,0,0,0]) : Wins (a::rest) [95,0,0,0,0] := by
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
  change Wins rest [95-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=95)
    (later : ∀ f : ℕ, f ≤ b*a/95 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [95,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 95-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 95*f ≤ b*a := by
    change score 4 b [95-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((95*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [95-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [95-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [95] [95,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,95,0,0,0] = true)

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
end ToroidalSide95Irreducible

end

section
namespace ToroidalSide95Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,1,2,0),(1,2,3,0),(1,2,1,0),(1,2,0,0),(1,1,1,11),(1,2,2,0),(1,1,1,10),(1,1,1,12),(1,1,1,5),(1,1,1,9),(1,1,1,13),(1,1,1,6),(1,1,1,8),(1,1,8,0),(1,1,1,7),(1,1,1,14),(1,1,7,0),(1,1,1,15),(1,1,1,4),(1,1,1,16),(1,1,9,0),(1,1,1,17),(1,2,1,10),(1,2,1,13),(1,2,1,11),(1,2,1,12),(1,1,1,18),(1,2,1,14),(1,2,8,0),(1,2,1,9),(1,2,1,8),(1,1,6,0),(1,2,7,0),(1,2,2,10),(1,3,2,0),(1,2,2,11),(1,1,1,19),(1,3,0,0),(1,1,2,10),(1,2,1,7),(1,2,1,15),(1,2,1,5),(1,2,2,6),(1,1,1,20),(1,2,2,12),(1,1,10,0),(1,2,2,13),(1,1,2,11),(1,2,2,9),(1,1,2,12),(1,1,1,21),(1,1,2,9),(1,1,2,8),(1,1,2,7),(1,2,2,8),(1,1,1,22),(1,2,3,12),(1,2,1,6),(1,1,1,23),(1,1,2,6),(1,2,9,0),(1,2,3,13),(1,2,2,7),(1,2,3,10),(1,2,6,0),(1,2,1,16),(1,3,2,12),(1,3,2,14),(1,2,2,5),(1,3,2,5),(1,1,2,5),(1,2,2,14),(1,2,3,14),(1,3,2,8),(1,1,5,0),(1,1,2,14),(1,2,1,17),(1,3,2,10),(1,2,3,8),(2,3,0,0),(1,2,3,11),(1,3,2,16),(1,2,3,6),(1,1,2,15),(1,1,1,27),(1,1,1,26),(1,3,2,17),(1,3,2,6),(1,2,3,15),(1,3,2,19),(1,3,2,11),(1,3,2,7),(1,1,1,24),(1,3,2,15),(1,2,5,0),(1,3,6,0),(1,2,10,0),(1,1,2,13),(1,3,3,9),(1,3,3,6),(1,2,1,4),(190,1,855,0),(475,665,1,0),(1,2,3,16),(1,1,1,28),(1,3,3,11),(2,3,14,0),(1,2,2,15),(1,1,1,25),(1,3,2,18),(1,3,2,13),(570,760,1,0),(1,2,1,18),(1,1,1,33),(1,1,1,32),(1,2,2,16),(1,3,2,21),(1,3,2,20),(1,3,3,12),(1,3,2,9),(1,3,3,10),(1,1,11,0),(2,3,16,0),(1,3,3,0),(87,1,368,0),(285,380,1,0),(1,1,2,16),(1,1,1,30),(1,2,3,17),(570,665,1140,0),(1,1,0,7),(1,2,3,9),(1,3,3,8),(1,2,3,5),(1,1,4,0),(2,5,0,0),(2,5,12,0),(1,2,11,0),(2,3,12,0),(380,685,1510,0),(380,475,1615,0),(190,1,760,0),(111,1,701,0),(293,440,1464,0),(95,1,475,0),(222,376,1042,0),(38,1,190,0),(76,95,323,0),(38,1,171,0),(95,1,380,0),(126,176,1,0),(665,760,1,0),(133,171,1,0),(1,2,1,19),(1,1,1,29),(1,3,2,23),(1,1,1,34),(1,1,1,31),(1,2,3,7),(1,3,4,0),(19683,32805,136081,0),(2,3,18,0),(14283,23805,113023,0),(3,4,24,0),(407,423,1791,0),(832,963,3854,0),(376,396,1651,0),(160,110,590,0),(706,787,2575,0),(661,457,2016,0),(253,372,1008,0),(1127,1206,3428,0),(507,420,1841,0),(602,472,2173,0),(717,736,2492,0),(1263,1568,4148,0),(525,459,1630,0),(905,1154,2815,0),(1263,1595,4121,0),(1299,1816,4409,0),(473,677,1666,0),(239,440,918,0),(704,806,2189,0),(924,1276,3124,0),(97,151,1,0),(521,684,2030,0),(376,305,1582,0),(349,638,1595,0),(1028,1313,4151,0),(380,446,1549,0),(794,984,3544,0),(1021,1111,4219,0),(397,473,1700,0),(536,867,2239,0),(594,945,2888,0),(1038,1050,4164,0),(414,634,1751,0),(314,526,1321,0),(865,799,3427,0),(1357,1547,5357,0),(848,1038,3233,0),(553,462,2417,0),(447,639,1941,0),(293,411,1129,0),(453,582,1575,0),(427,557,2042,0),(349,894,1591,0),(548,666,2196,0),(285,1,1045,0),(848,849,3046,0),(219,329,819,0),(877,995,3317,0),(331,432,1250,0),(887,894,2936,0),(699,811,2755,0),(414,574,1558,0),(278,374,1,0),(705,975,2875,0),(950,1140,3990,0),(994,1196,4071,0),(743,850,2574,0),(509,495,1829,0),(484,780,1640,0),(915,1281,3115,0),(226,395,847,0),(560,705,2190,0),(1104,1096,3476,0),(436,508,1318,0),(429,421,1247,0),(705,1070,2780,0),(760,1140,3420,0),(648,972,2492,0),(431,497,1852,0),(821,1201,3581,0),(554,747,2048,0),(168,1,861,0),(475,570,1900,0),(419,694,1614,0),(1099,1414,3704,0),(708,1142,2451,0),(190,380,665,0),(1089,1324,3457,0),(610,772,1934,0),(131,186,402,0),(1350,1491,4257,0),(716,1169,3449,0),(414,480,1751,0),(609,1040,2505,0),(531,693,1945,0),(787,989,3148,0),(168,1,766,0),(397,317,1588,0),(347,508,1368,0),(1194,1604,4274,0),(475,285,1900,0),(579,979,2011,0),(855,1330,3135,0),(400,553,1302,0),(1113,1415,3678,0),(721,918,2228,0),(217,325,660,0),(489,906,1884,0),(1116,1162,3346,0),(294,456,1131,0),(760,1330,2090,0),(308,636,1450,0),(111,1,709,0),(124,152,674,0),(148,95,766,0),(337,635,1741,0),(166,1,718,0),(143,229,920,0),(261,315,1305,0),(159,265,809,0),(475,748,1687,0),(265,168,1106,0),(309,479,1499,0),(166,1,716,0),(396,571,2006,0),(93,186,427,0),(105,131,381,0),(966,1062,2899,0),(807,938,2789,0),(289,412,1269,0),(751,740,2353,0),(91,113,319,0),(1202,1274,4156,0),(1233,1187,3938,0),(212,131,763,0),(1132,1081,3965,0),(254,316,1066,0),(1494,1507,4472,0),(110,187,374,0),(515,669,1868,0),(554,673,1976,0),(332,313,1143,0),(171,390,1157,0),(136,174,735,0),(411,676,1933,0),(87,1,461,0),(214,281,1208,0),(348,420,1740,0),(760,1235,3230,0),(111,1,780,0),(265,243,1211,0),(301,412,1635,0),(430,471,1761,0),(980,1246,4143,0),(214,333,978,0),(50,95,220,0),(1045,1212,3656,0),(357,591,1336,0),(435,617,1402,0),(1313,1670,4754,0),(1044,1080,3145,0),(45,91,181,0),(1233,1182,3713,0),(554,934,2382,0),(166,1,730,0),(143,213,904,0),(158,194,747,0),(148,222,676,0),(735,914,3214,0),(546,709,2516,0),(553,769,2261,0),(791,1096,2983,0),(759,1084,2819,0),(127,1,755,0),(324,287,1087,0),(396,716,1584,0),(783,1224,3132,0),(1067,1317,3451,0),(720,1146,2361,0),(404,589,1371,0),(629,864,2315,0),(594,852,2790,0),(711,977,2944,0),(222,352,1018,0),(55,110,270,0),(460,642,2107,0),(532,588,2244,0),(83,1,275,0),(396,450,1489,0),(189,255,762,0),(625,843,2235,0),(293,65,1096,0),(744,1178,2542,0),(559,837,1938,0),(87,171,348,0),(980,1013,2947,0),(641,946,2378,0),(767,898,2470,0),(126,208,487,0),(1188,1670,4039,0),(141,288,491,0),(85,193,291,0),(240,438,871,0),(284,483,980,0),(82,131,434,0),(14,1,110,0),(53,70,277,0),(33,57,176,0),(95,152,1,0),(91,165,429,0),(34,1,166,0),(52,101,247,0),(60,95,290,0),(59,98,289,0),(115,167,443,0),(14,1,134,0),(22,52,117,0),(52,81,290,0),(96,135,433,0),(154,202,644,0),(26,33,111,0),(197,241,822,0),(76,126,319,0),(76,122,324,0),(157,228,539,0),(17,28,62,0),(213,239,630,0),(92,103,327,0),(49,88,171,0),(200,200,606,0),(245,290,923,0),(120,145,377,0),(34,34,100,0),(31,50,149,0),(33,1,134,0),(20,91,132,0),(35,40,175,0),(44,68,196,0),(135,217,593,0),(63,90,273,0),(28,44,100,0),(165,241,705,0),(137,193,560,0),(73,63,288,0),(57,82,224,0),(232,331,890,0),(181,289,724,0),(182,228,593,0),(121,160,428,0),(31,45,92,0),(82,164,376,0),(215,274,713,0),(32,47,96,0),(187,220,533,0),(53,52,141,0),(94,171,455,0),(112,208,395,0),(144,198,562,0),(76,107,319,0),(97,151,404,0),(132,163,464,0),(141,180,534,0),(105,129,420,0),(87,128,346,0),(11,30,48,0),(63,69,1,0),(78,132,287,0),(59,89,225,0),(25,36,81,0),(53,98,208,0),(58,74,174,0),(67,99,201,0),(54,85,222,0),(88,158,394,0),(61,129,252,0),(144,226,521,0),(90,134,314,0),(70,78,214,0),(78,96,216,0),(122,188,476,0),(52,84,210,0),(50,83,133,0),(60,74,1,0),(78,106,228,0),(88,106,1,0),(113,153,252,0),(83,130,219,0),(148,294,594,0),(176,1,804,0),(58,289,593,0),(257,151,1116,0),(528,709,2410,0),(88,133,393,0),(58,1,321,0),(785,957,3407,0),(423,626,1878,0),(264,359,1068,0),(271,448,1191,0),(570,871,1693,0),(563,684,2592,0),(556,710,2002,0),(255,141,1058,0),(500,619,2119,0),(179,251,1,0),(532,726,1921,0),(771,1024,2825,0),(866,1309,3464,0),(537,777,2049,0),(310,572,1224,0),(285,285,1140,0),(398,541,1038,0),(637,863,2137,0),(546,739,1773,0),(129,184,485,0),(510,702,1723,0),(570,760,1900,0),(623,738,2121,0),(380,570,1425,0),(218,423,1485,0),(389,693,2092,0),(578,737,2162,0),(277,500,1471,0),(290,423,1369,0),(337,527,1264,0),(148,296,739,0),(444,528,1780,0),(880,1147,3520,0),(193,217,699,0),(375,550,1450,0),(105,219,434,0),(427,683,1376,0),(313,512,1053,0),(747,1039,2589,0),(652,924,2298,0),(243,219,848,0),(162,323,648,0),(349,452,1,0),(141,207,405,0),(300,519,1081,0),(682,952,2290,0),(217,317,700,0),(343,497,1039,0),(225,457,844,0),(248,325,953,0),(352,528,1316,0),(102,141,412,0),(381,514,1190,0),(545,872,2078,0),(137,220,494,0),(100,1,356,0),(419,586,1257,0),(174,233,522,0),(489,788,1624,0),(258,471,921,0),(188,261,1,0),(511,712,1168,0),(276,404,1,0),(327,615,1411,0),(302,505,1415,0),(377,610,1788,0),(425,832,1960,0),(126,222,550,0),(479,652,1788,0),(531,872,2226,0),(98,1,442,0),(339,474,1200,0),(885,1112,3540,0),(872,1181,3488,0),(643,712,2446,0),(289,429,1148,0),(205,379,789,0),(412,566,1390,0),(794,1030,2779,0),(449,659,1701,0),(481,717,1259,0),(700,1164,2321,0),(218,282,858,0),(579,826,2130,0),(203,276,609,0),(197,292,588,0),(167,221,695,0),(205,305,820,0),(347,493,1041,0),(889,1220,3159,0),(432,604,1714,0),(294,487,1171,0),(566,1017,1981,0),(190,307,767,0),(380,475,1235,0),(190,1,665,0),(475,665,1235,0),(244,331,785,0),(341,502,1023,0),(697,992,2281,0),(162,216,545,0),(192,262,684,0),(479,706,1437,0),(285,380,855,0),(172,249,508,0),(665,950,1995,0),(283,458,1056,0),(475,760,1520,0),(615,1138,2094,0),(70,145,281,0),(289,357,1,0),(691,989,1675,0),(302,436,906,0),(389,650,1039,0),(250,309,1,0),(615,791,1758,0),(535,736,1605,0),(505,680,1240,0),(899,1310,2483,0),(315,481,950,0),(883,1154,3015,0),(1131,1222,3785,0),(113,184,435,0),(266,284,941,0),(545,760,1730,0),(677,967,2079,0),(299,500,1098,0),(148,242,497,0),(115,215,393,0),(151,206,508,0),(577,769,1729,0),(179,259,617,0),(345,520,1030,0),(690,1016,2138,0),(323,543,1110,0),(274,366,1,0),(665,950,1425,0),(280,372,1,0),(316,418,922,0),(215,306,1,0),(354,529,1212,0),(552,992,1768,0),(380,570,1140,0),(533,814,1807,0),(285,570,1140,0),(270,337,1,0),(354,529,953,0),(190,285,570,0),(241,395,646,0),(701,795,2085,0),(347,507,1083,0),(305,427,917,0),(553,782,1164,0),(721,1080,1807,0),(27,31,1,0),(1045,1330,1,0),(98,140,619,0),(42,94,191,0),(180,211,673,0),(57,75,198,0),(62,98,248,0),(132,181,341,0),(193,250,504,0),(160,241,549,0),(26,40,163,0),(37,60,205,0),(17,24,74,0),(25,47,151,0),(14,27,83,0),(11,11,66,0),(32,55,147,0),(60,72,271,0),(21,39,114,0),(14,20,75,0),(57,85,214,0),(38,58,163,0),(44,71,215,0),(16,27,85,0),(15,26,77,0),(24,28,1,0),(32,71,191,0),(72,86,255,0),(39,44,156,0),(25,40,120,0),(69,89,262,0),(75,115,325,0),(27,64,147,0),(52,86,207,0),(12,19,43,0),(30,49,122,0),(26,43,121,0),(77,103,303,0),(27,34,83,0),(17,24,63,0),(22,39,100,0),(41,68,164,0),(32,46,1,0),(665,1045,1,0),(766,1234,2713,0),(200,308,838,0),(643,838,3094,0),(472,658,2647,0),(854,1352,3897,0),(407,418,1619,0),(262,382,1222,0),(778,1246,2619,0),(207,447,2166,0),(493,784,2780,0),(905,856,3429,0),(292,534,1436,0),(712,822,2556,0),(565,904,2876,0),(723,1043,3047,0),(331,600,1586,0),(1363,1783,5274,0),(791,1273,3324,0),(377,624,1560,0),(1471,1927,5789,0),(775,1112,2696,0),(451,734,1804,0),(304,607,1205,0),(88,113,1,0),(1219,1444,5132,0),(682,1077,2722,0),(448,691,2293,0),(380,665,1900,0),(665,950,1,0),(890,926,3482,0),(834,1426,4000,0),(587,799,2163,0),(499,859,2436,0),(251,372,870,0),(485,750,1940,0),(1581,2341,6740,0),(1177,1675,4654,0),(1099,1431,4613,0),(774,1420,3519,0),(770,1095,3080,0),(787,1288,3148,0),(927,1289,4447,0),(339,435,1111,0),(787,1210,3148,0),(268,505,1072,0),(446,533,1,0),(1435,1711,1801,0),(805,1099,1671,0),(54756,79092,78,690847),(8052,10675,61,128589),(850,1096,1091,0),(1000,1385,1995,0),(1210,1635,2175,0),(2150,3289,3771,0),(22776,37440,78,304981),(54756,73008,78,688195),(89388,126984,83304,1124449),(91182,133926,107952,1145665),(121680,176436,212940,1551421),(15054,28470,25350,194923),(11163,14884,14884,178365),(1,1,2,17),(1197,1368,741,0),(1687,2340,2992,0),(810,1135,1525,0),(60840,85176,78,787645),(7800,10218,78,98125),(1771,2421,1884,0),(1338,1597,1878,0),(863,1136,1118,0),(2265,3186,2655,0),(1960,3080,2857,0),(1915,3435,2590,0),(54756,73008,78,704107),(54756,73008,78,696151),(68484,89076,111384,875161),(36504,78,85176,501229),(20008,25010,20618,319397),(1819,2185,1444,0),(2306,2892,2344,0),(645,951,1034,0),(2632,3602,1915,0),(60840,79092,78,781015),(80418,110838,135252,1048867),(62946,94380,109980,836707),(32760,56160,73164,454819),(32526,27612,75894,445537),(1725,2004,6486,0),(883,1166,3156,0),(201,272,741,0),(145,235,1,0),(1251,1763,5817,0),(738,1002,2771,0),(417,776,2066,0),(908,1359,3768,0),(442,645,1713,0),(154,290,607,0),(17538,28361,79,202241),(4740,6320,32627,59409),(7742,16116,42976,98593),(7268,11060,30178,91009),(5451,11060,27413,70785),(93,106,1,0),(872,1042,2990,0),(413,534,1427,0),(757,1125,2930,0),(434,662,1727,0),(130,250,511,0),(5451,9322,79,64465),(12877,32311,113128,179489),(12561,24806,96854,166849),(14615,26307,87295,185809),(9559,12719,39974,120081),(8137,12640,40685,104913),(4345,79,20382,58145),(537,652,1,0),(526,817,1267,0),(431,584,1095,0),(777,1110,2977,0),(633,878,1706,0),(833,1309,3009,0),(499,779,1667,0),(185,201,559,0),(35155,47953,79,400689),(19987,32627,69362,243953),(36103,51034,123635,442401),(137,205,1,0),(830,1056,1791,0),(873,1147,1748,0),(633,854,1548,0),(450,660,1235,0),(1501,2349,4064,0),(31679,42897,79,362769),(22594,33654,65965,269233),(197,271,1,0),(822,1048,1775,0),(508,802,1021,0),(39500,52298,79,452513),(15876,23814,63,233857),(155,175,1,0),(624,1055,882,0),(973,1355,1407,0),(2086,3020,4110,0),(56169,81133,79,669921),(38552,51350,79,444929),(8001,12852,63,119953),(8757,13230,16947,130033),(865,1273,1178,0),(728,935,1251,0),(1542,2233,2673,0),(1028,1607,2183,0),(22357,35392,79,278081),(14931,19513,79,174433),(13983,21330,12719,164321),(24490,36498,40211,291985),(19845,27783,63,294337),(22806,34209,21735,335665),(7938,11907,15876,118945),(668,986,975,0),(1143,1620,2222,0),(1719,2746,2951,0),(1990,3200,2976,0),(18723,24964,79,223729),(43845,57591,79,515713),(51192,77578,86031,630737),(35392,57275,52930,423441),(4661,79,10823,59409),(3024,3402,63,44353),(3969,5670,63,59473),(29799,42714,38871,442513),(23247,34209,34587,344737),(9891,19782,16443,148177),(1457,47,9024,30849),(1664,1981,2777,0),(813,1177,683,0),(615,916,711,0),(2877,4521,3603,0),(875,1865,1225,0),(56169,74892,79,674977),(27808,41475,45583,343809),(47321,73312,51982,562481),(10033,15563,22199,127665),(27783,31752,63,409249),(35721,47628,35721,526177),(30996,48699,36603,461665),(12915,19467,21483,193537),(11907,63,19845,177409),(1440,1603,2425,0),(808,1074,818,0),(1270,1778,2108,0),(3675,5315,4315,0),(1424,2450,1756,0),(1225,2835,2025,0),(24885,30099,79,291985),(78605,102305,114234,940417),(95985,132404,160765,1169201),(35550,57986,56248,444929),(17538,32311,35076,227521),(26307,41712,57749,337489),(15563,79,33259,198449),(31752,39690,63,475777),(24066,28602,6300,350785),(1457,47,5264,30865),(97,122,1,0),(91,143,299,0),(185,277,738,0),(286,377,1095,0),(121,163,502,0),(169,315,799,0),(251,362,1031,0),(91,130,314,0),(38,69,156,0),(42,69,156,0),(13,1,47,0),(4640,6640,23040,52801),(4800,7200,21600,54001),(4000,5280,17520,46801),(21,29,1,0),(143,198,286,0),(150,183,444,0),(269,339,1057,0),(133,190,532,0),(123,144,352,0),(89,130,356,0),(100,144,354,0),(55,94,222,0),(70,115,251,0),(38,95,133,0),(4400,9200,31520,54961),(5760,10400,30400,68161),(3680,5440,18240,44401),(1040,2320,5440,13441),(99,123,1,0),(110,152,277,0),(166,261,581,0),(136,191,499,0),(266,418,931,0),(174,290,559,0),(8960,12800,80,96241),(1760,2400,5920,19441),(4000,6240,15200,46801),(50,68,1,0),(99,106,1,0),(199,259,487,0),(204,272,458,0),(361,532,950,0),(3360,4160,80,35521),(8960,12800,80,96961),(7280,10080,15440,79441),(1760,1600,5120,20641),(104,110,1,0),(82,84,1,0),(154,199,439,0),(267,365,644,0),(8480,10720,80,90481),(10240,14080,80,110401),(9120,13760,15040,101281),(13200,19920,30720,149041),(1105,2080,65,15406),(67,74,1,0),(286,390,486,0),(428,644,840,0),(180,270,395,0),(4160,5280,80,44641),(10240,14080,80,111121),(13280,19920,24640,149041),(6640,10560,14560,76081),(3640,5720,65,49921),(3380,5915,6760,46801),(363,449,601,0),(267,365,478,0),(111,164,194,0),(101,193,227,0),(3200,4000,80,34801),(10240,12800,80,109921),(13520,18080,14080,148081),(14160,21200,14240,155281),(15200,20320,19840,165121),(1105,1560,65,15016),(5070,7605,5070,68446),(1235,2145,2470,17161),(350,50,1950,6466),(169,242,320,0),(239,346,369,0),(1440,2240,80,16801),(16160,21920,13760,178081),(11680,16480,8080,127201),(15680,24160,19040,174721),(18880,27520,24960,207361),(5135,7215,65,70201),(2860,4290,3120,39001),(2535,3965,3900,34711),(910,1820,1625,12676),(100,400,650,1966),(376,486,364,0),(433,637,553,0),(529,803,718,0),(121,235,172,0),(70,139,105,0),(210,482,315,0),(3840,5120,80,42961),(12400,15520,14880,135361),(20640,27600,15360,223921),(8800,14800,13200,100801),(26720,40800,34880,293761),(2600,3510,65,35881),(7865,10660,5850,105691),(3640,5785,4940,50116),(5070,6890,8320,69031),(1105,2340,2015,15406),(1,2,3,19),(700,50,2300,12931),(233,375,1,0),(451,516,1,0),(746,1031,1745,0),(771,1061,2687,0),(143,230,554,0),(651,971,2230,0),(388,560,1475,0),(809,1201,3158,0),(444,851,1739,0),(28269,43011,163053,307315),(28269,48033,161109,310717),(8748,15957,42444,99793),(2592,4941,12555,30619),(299,447,1,0),(244,284,1,0),(908,1179,2405,0),(595,850,1665,0),(170,240,555,0),(315,436,847,0),(486,729,1607,0),(928,1515,3256,0),(335,536,1048,0),(230,405,825,0),(36855,47790,81,362881),(11016,15795,81,109999),(32643,46008,85779,335665),(21951,34425,81810,232471),(26082,38718,77679,276697),(28269,45198,113076,310717),(29403,44307,103113,325459),(185,215,1,0),(607,814,993,0),(339,485,787,0),(672,970,1455,0),(1097,1669,2779,0),(45927,65610,81,466075),(52488,77517,129033,542053),(190,220,1,0),(702,909,1071,0),(331,517,753,0),(1028,1406,2244,0),(949,1386,1961,0),(473,664,1137,0),(1304,1990,3240,0),(559,963,1535,0),(7776,12150,81,81649),(19683,26244,81,195049),(71928,108378,153576,748441),(32805,53622,80757,351541),(1584,2112,2124,0),(1285,1561,2113,0),(669,1170,1040,0),(854,1244,1465,0),(177,321,459,0),(54,1,134,0),(33615,48924,81,348139),(34020,43011,81,333397),(60588,88128,133812,630505),(20493,35964,43821,223399),(11859,20234,67,151019),(1393,1911,1671,0),(1092,1279,1579,0),(596,855,707,0),(860,1193,1290,0),(52488,65610,81,528445),(17091,21465,81,170101),(63099,86913,57348,644113),(94527,134784,95742,961633),(31509,58077,54513,343603),(111537,177147,183708,1166887),(15477,23852,67,195105),(265,3816,4081,5937),(1453,1719,2383,0),(843,1283,989,0),(850,1224,1219,0),(1144,1875,1704,0),(16929,26811,81,184843),(12474,13932,81,120205),(75006,107730,70956,780193),(93393,133650,95823,958231),(61803,105138,75087,654319),(67392,107325,101088,705349),(58158,97443,95580,612361),(34773,48843,67,433357),(19229,30753,15410,241067),(51054,78524,74638,635965),(6201,8268,25069,99443),(1325,53,4346,21547),(654,656,976,0),(1757,2195,1309,0),(623,936,726,0),(2280,3245,2804,0),(337,758,525,0),(47142,55404,81,476281),(59049,72171,81,595351),(43416,47790,81,417313),(33615,47790,67230,357211),(100359,134865,73629,1010395),(42768,69498,44550,449065),(143127,220644,211167,1501417),(45522,85374,75735,493291),(19095,28341,67,244819),(21708,35845,21708,277649),(45426,68139,69479,565615),(665,855,1,0),(781,951,1889,0),(531,708,1588,0),(678,904,2825,0),(950,1330,3325,0),(661,1090,2215,0),(426,657,1505,0),(916,1495,3106,0),(327,615,1135,0),(47068,67240,82,438127),(41738,54448,118900,392289),(36080,54120,137596,350715),(35424,56744,140384,362441),(21566,35178,71996,220663),(17250,21390,69,188371),(470,495,1,0),(915,1098,1735,0),(464,590,1110,0),(1024,1436,2560,0),(1330,1900,3420,0),(740,1132,2118,0),(23534,33620,82,220663),(30750,45018,83394,294217),(285,370,1,0),(1140,1425,1995,0),(518,644,1175,0),(897,1146,1746,0),(604,855,1596,0),(524,786,1286,0),(40344,53792,82,373101),(39688,61008,109552,388025),(85608,135136,227468,848537),(726,863,959,0),(932,1062,1669,0),(1657,2112,2881,0),(829,1445,1540,0),(23534,30258,82,216399),(53300,76588,150060,515945),(18423,27531,69,208105),(293,341,715,0),(389,459,778,0),(1710,2185,3325,0),(629,934,1155,0),(966,1515,1895,0),(41000,47068,82,370969),(36408,41164,82,322999),(53300,66912,91840,496757),(101516,143008,131528,960467),(70110,108486,114636,681175),(47232,82328,81426,466909),(33327,47610,69,375844),(952,5544,6496,16017),(447,526,1000,0),(944,1173,1820,0),(666,989,1061,0),(330,519,568,0),(19270,21894,82,171627),(72898,93070,91184,680109),(90692,133824,96104,867725),(55760,85608,71340,536199),(54202,91840,83558,533001),(25254,33327,69,281659),(9108,13938,12696,104053),(22977,34638,34983,260131),(158,208,371,0),(349,482,903,0),(32702,41002,83,270913),(8051,12201,23655,71713),(22223,30956,71,220669),(292,407,574,0),(966,1219,1946,0),(1051,1453,2433,0),(511,743,1060,0),(566,908,1563,0),(79,1,191,0),(32038,40338,83,266929),(38927,54448,85988,337645),(1084,1257,1536,0),(1384,1614,2487,0),(597,839,1087,0),(151,286,421,0),(73,93,177,0),(34943,41417,83,286849),(62167,83249,123587,533857),(610,639,913,0),(1164,1365,1884,0),(166,225,313,0),(200,394,485,0),(12118,18758,83,111553),(69388,90802,80510,593617),(60424,82502,75364,519913),(15189,22493,24817,134461),(10579,18886,71,114169),(233,267,398,0),(1155,1356,1875,0),(229,294,370,0),(37018,45816,47891,313741),(80095,102837,107402,684253),(10126,15438,13446,89641),(102173,164589,155210,915325),(35287,50410,71,362101),(25205,71,55451,268381),(329,47,1504,5089),(955,1151,1915,0),(153,181,387,0),(1615,2280,3800,0),(837,1295,2053,0),(307,520,807,0),(106,165,271,0),(42336,56448,84,330793),(14112,18816,84,109033),(27888,38640,68544,220837),(80304,122220,195468,663433),(42336,70560,127008,367753),(534,616,945,0),(357,433,638,0),(1171,1818,2053,0),(49392,63504,84,383461),(17640,21168,84,132133),(47544,72660,83748,389929),(60732,80976,117516,474013),(4284,8568,16968,42505),(4340,4836,62,44331),(475,570,950,0),(862,1158,1659,0),(255,402,481,0),(49392,56448,84,370525),(89292,119364,117012,709633),(77616,98784,127008,604297),(73584,104160,96264,583969),(10731,19564,73,105194),(11036,15004,62,114577),(171,209,285,0),(280,353,449,0),(222,289,398,0),(70,105,142,0),(4335,5440,85,29751),(6120,8160,9435,43351),(5185,7480,12835,38591),(5865,9350,18700,46581),(561,925,1,0),(1610,4015,1212,0),(282,320,1,0),(4030,9580,2549,0),(1314,3622,1316,0),(1388,1109,3641,0),(83,109,120,0),(32,40,76,0),(45,66,70,0),(131,164,89,0),(45,54,41,0),(103,147,122,0),(156,217,131,0),(39,62,34,0),(188,496,131,0),(140,375,300,0),(228,380,76,3877),(3344,5168,76,55253),(5776,10032,7904,97433),(1,2,2,18),(2498,3127,1513,0),(806,885,509,0),(586,923,451,0),(1263,2005,918,0),(2195,5228,1489,0),(647,1823,1321,0),(65219,100793,77,1022869),(18865,28721,77,292447),(51359,69377,77,759529),(35728,59059,43120,559945),(32109,59752,28721,505891),(60907,139216,71148,989605),(26950,57750,25487,428275),(1,2,2,17),(125664,314160,106029,1979209),(1,2,3,18),(12859,12859,38423,216217),(1,1,0,18),(1958,2467,1619,0),(1720,1988,1057,0),(533,576,707,0),(1075,1347,570,0),(1438,1725,1438,0),(1771,2623,1149,0),(560,773,572,0),(3465,5760,2881,0),(213,728,444,0),(33462,48672,78,483991),(66924,91260,78,940135),(33462,42588,78,454819),(104988,160524,100152,1506337),(73788,125892,98826,1084669),(108030,274638,71994,1599157),(15600,15600,40092,236029),(36504,78,97344,570181),(1,1,1,40),(1,1,1,39),(1,1,1,38),(700,816,425,0),(1831,2164,1841,0),(719,787,719,0),(280,374,236,0),(2658,4055,2216,0),(875,2359,1823,0),(1001,3449,1859,0),(387,2104,709,0),(205,1,563,0),(50955,59329,79,644641),(58539,70863,79,739441),(68651,81133,79,849409),(46531,50007,79,549841),(58776,86900,29230,776097),(24648,32627,35629,316001),(82081,127506,93615,1095889),(192523,429602,236526,2711281),(228231,497621,162819,3110705),(20382,61620,21646,290721),(22436,31521,58776,322321),(28835,14615,73470,410801),(14805,63,56511,282321),(162,203,187,0),(184,203,165,0),(135,187,171,0),(285,342,228,0),(560,842,497,0),(227,322,227,0),(455,1048,758,0),(118,511,224,0),(374,1104,627,0),(110,605,242,0),(194,825,329,0),(3520,4480,80,42481),(14080,16640,80,163921),(18000,23520,30320,216961),(19120,22640,16080,217921),(12960,20160,8160,159121),(5280,7200,5120,62401),(32320,53920,32160,402001),(35920,96240,22480,459361),(23440,56320,19280,298561),(3250,65,11180,55651),(650,3250,2405,11776),(795,951,605,0),(436,505,407,0),(302,440,221,0),(330,425,330,0),(2073,3293,1489,0),(895,1969,1529,0),(228,631,358,0),(193,835,505,0),(74,302,138,0),(384,2739,913,0),(82539,102465,44307,890191),(96390,108864,80514,1000189),(86427,114939,69903,944623),(77517,95256,107649,833491),(141912,221859,79866,1580797),(45927,65610,45927,504631),(80595,200718,88209,987715),(95256,210843,72252,1111321),(54837,147744,118827,708751),(17755,67,54471,272091),(17755,17755,53533,267401),(17755,17755,52595,262711),(16817,67,51657,258035),(1,3,3,20),(1378,53,7102,28253),(4134,4134,20829,83161),(1,1,1,35),(1895,2115,1310,0),(1890,2335,1729,0),(2294,3257,1626,0),(1421,3675,2625,0),(2233,4298,3082,0),(2452,6130,3499,0),(1666,7044,2726,0),(1900,7315,3135,0),(270,2155,648,0),(116440,137268,132676,1143819),(27880,32390,40590,271831),(177940,252232,119720,1789815),(80606,101598,87330,790973),(224434,368508,204262,2337739),(1,3,3,14),(135956,335544,279620,1609661),(19434,48052,38540,230257),(29274,99220,58302,348583),(31257,42849,69,383917),(28290,43815,1380,349831),(26013,46299,1173,322921),(63342,135999,45333,815374),(1,3,3,18),(4816,56,21168,84501),(2408,9632,10976,43733),(4816,4816,20440,81589),(8904,56,40096,160226),(4515,14577,43,101830),(8471,27993,43,195755),(7740,29670,29670,177841),(13072,57620,36249,317032),(1290,43,10664,31903),(774,3870,6751,20164),(2550,20310,30,101466),(510,30,10950,21867),(1,1,1,45),(1,1,1,44),(2112,2535,1390,0),(2425,2522,1649,0),(56,77,55,0),(715,1323,945,0),(728,1930,985,0),(490,1621,643,0),(942,4123,1493,0),(680,2437,955,0),(325,1940,628,0),(475,3135,1045,0),(143258,185339,59594,1270897),(107983,123753,58681,918313),(193639,285935,155459,1789813),(61254,134626,132385,667321),(2241,10375,4648,24901),(2272,3266,71,25561),(24211,31027,71,259861),(8378,11786,781,91165),(15407,22649,3124,168697),(27193,42600,1278,295645),(41251,64823,21300,452413),(22862,55451,14839,264973),(16685,77390,51901,242821),(4838,18113,16697,81493),(2773,59,10502,41821),(2773,2773,10325,41113),(2773,2773,10148,40405),(4484,9027,28733,77221),(649,59,2537,9973),(1298,2596,5015,19885),(9870,30503,30503,182809),(9212,34357,6533,176605),(8554,33041,6251,169849),(2726,7520,29939,59857),(8601,37130,36989,178285),(1645,47,10951,32749),(235,1645,1739,5113),(1645,1645,10575,31621),(1457,47,10387,31069),(4025,22295,35,111361),(3605,21455,35,107173),(805,5600,805,22309),(805,35,12005,23965),(805,805,11795,23545),(253,23,15479,15469),(680,891,582,0),(570,665,570,0),(3325,5320,3800,0),(1127,2850,1449,0),(1102,3756,1370,0),(1350,4095,1755,0),(1900,6650,2850,0),(1080,3381,1371,0),(103,794,298,0),(432,2370,881,0),(177,1058,353,0),(144648,198240,156576,1215061),(18228,21336,19992,145069),(164976,261576,135240,1394317),(92820,254184,152796,911065),(30324,137760,55104,300301),(58632,245280,98112,583045),(36281,37449,73,330837),(6935,8176,5110,65044),(45844,57305,14819,428803),(42632,47669,4672,379017),(47742,70445,23871,461726),(88695,147825,56648,872059),(60736,123881,41245,613493),(74460,228125,189946,875271),(70445,213306,181916,839136),(13359,74825,35989,171040),(1054,62,3472,13685),(6324,12648,20522,81885),(3162,6324,10292,40965),(8122,16492,37572,113257),(2480,12710,12710,40921),(11966,62,38936,155552),(11966,11966,38254,152824),(14880,48112,73718,222388),(5642,62,18476,73723),(5559,15198,30345,90949),(12138,44370,19686,192479),(12036,43248,37689,202027),(6120,51,33150,99331),(2040,6120,11271,33694),(1224,3060,6783,20230),(15912,61506,119544,299047),(5559,51,31467,94293),(5559,5559,30906,92610),(5800,23800,40,118856),(2680,11480,40,57267),(4920,22040,40,110078),(4640,23800,4640,95085),(1400,7960,4200,31736),(40,40,480,903),(1160,2320,12800,25543),(1160,1160,12360,24663),(1880,40,24240,48434),(522,4176,29,16633),(174,29,6090,6073),(522,522,17893,17876),(428,466,317,0),(133,266,190,0),(505,671,505,0),(242,484,259,0),(113,323,140,0),(78,393,162,0),(29,221,72,0),(92,468,184,0),(2,1,14,0),(26690,37230,16490,194141),(14790,24565,19720,117641),(11815,28475,18360,102511),(6545,26180,18275,64171),(8500,35360,21420,83641),(6120,23205,9435,55081),(935,8840,3570,10541),(1,1,0,8),(11025,13950,7875,91351),(10950,12300,5025,85801),(18675,26850,9075,156151),(30375,54000,19125,264451),(225,2625,1575,3901),(11175,43875,26325,120451),(3825,24600,9075,41551),(2175,75,8025,23931),(3380,4225,65,32111),(4615,6500,3965,44851),(65,1885,1885,3121),(1040,3965,3705,13781),(3315,14625,12350,42771),(3055,15015,12025,41991),(1625,8190,7020,20991),(1040,7670,4095,14301),(495,55,2255,6631),(1485,1485,6545,19501),(1485,1485,6435,19171),(1540,4455,12045,24121),(1155,5830,6490,18701),(2145,9900,12485,35311),(1375,55,6325,18851),(275,1375,1375,4001),(1320,7205,11935,24021),(1045,7425,7425,19141),(1265,55,5995,17871),(315,1035,45,5001),(1485,4815,45,23911),(1395,4635,45,23021),(1305,4455,45,22131),(315,1305,630,5081),(45,270,585,951),(270,1215,540,4741),(315,45,2700,5331),(315,315,2655,5241),(315,315,2610,5151),(675,5265,8235,15121),(585,5085,7920,14671),(135,45,1305,2551),(45,270,495,931),(350,1890,35,7461),(105,630,35,2431),(175,35,4095,4071),(175,175,4025,4001),(175,175,3955,3931),(105,35,3885,3871),(509,580,457,0),(1076,2579,1085,0),(458,2302,806,0),(270,1600,640,0),(416,1918,713,0),(91,1,478,0),(73,1108,554,0),(156520,190060,108360,986851),(102856,146888,132440,704341),(10234,36722,16598,82819),(20812,69316,28724,164863),(20726,145684,82904,208288),(24252,187480,93740,256969),(45892,60368,23331,330562),(19866,23177,13629,137908),(23639,38885,16940,179488),(81620,174405,139524,693001),(9856,55055,23177,106030),(21329,63833,38269,191269),(42658,200893,84623,380458),(39193,206360,82544,373528),(4081,77,12551,37495),(847,14476,4543,11089),(33320,38420,3808,261325),(22916,26588,25704,180541),(27200,38012,17408,223381),(62900,108936,52836,539785),(12988,59704,38284,140149),(12172,58072,37468,137701),(11356,56440,36652,135253),(9588,47872,33728,101647),(476,11696,5848,11017),(5576,49096,24548,75889),(4964,68,32504,64936),(2950,59,10856,32419),(2950,2950,10679,31888),(2950,1475,10325,30826),(2124,3540,30680,33481),(9676,31211,49678,120007),(9145,29264,47554,115228),(8614,29087,45961,112042),(2773,59,10325,30835),(2773,2773,10148,30304),(3776,12331,38645,58447),(1121,7729,6608,16462),(413,5251,5251,9559),(236,59,944,2701),(3068,21358,37760,56863),(8200,25250,8200,100837),(7750,24350,7750,97246),(7300,23450,7300,93655),(6850,22550,6850,90064),(2050,50,13550,27019),(2050,4100,13550,27019),(2050,2050,13100,26119),(1600,12500,15550,27901),(1450,10000,13550,25651),(1300,11900,15250,27901),(3650,50,25700,51328),(3650,3650,25250,50428),(2750,28850,28850,52201),(2300,27950,27950,51301),(1600,50,12200,24337),(2624,10004,41,39889),(4879,19229,41,76798),(451,1886,41,7435),(1312,41,21812,21781),(1312,1312,21443,21412),(1312,656,20705,20674),(943,7954,21976,21034),(820,6724,20377,19558),(943,41,20705,20683),(943,943,20336,20314),(287,6109,11644,11071),(2639,2714,2069,0),(414,1919,633,0),(40,575,165,0),(358,1807,601,0),(340,1368,492,0),(17,1,73,0),(43,555,299,0),(7,219,127,0),(64815,82824,109011,400201),(55332,65250,64119,315985),(25491,75864,31494,177481),(1044,9135,13833,17473),(8700,54375,34365,80041),(7830,46545,28449,72385),(609,87,36975,36969),(168507,224676,93615,1044697),(29625,51745,41475,205401),(61225,151680,91324,454409),(23621,114313,41001,181385),(22041,93299,38789,171905),(20461,106097,34839,171273),(11771,119211,39737,107441),(9875,115419,38473,105545),(33796,39476,14910,224929),(30246,35287,30246,202209),(43594,60847,43594,303313),(10153,35571,34293,96561),(3195,13987,10011,32377),(3621,19809,9301,32377),(3337,20377,11857,34081),(3053,19809,11431,33513),(3053,71,15407,30729),(2485,33157,15691,30673),(21168,22302,63,155233),(26271,35784,26082,204625),(10395,63,31311,93769),(693,10395,2583,7585),(10395,10395,30303,90745),(30618,59913,113463,283777),(2961,17577,14553,34777),(8505,22113,30051,81649),(8127,22491,27279,79129),(2583,16821,14679,36289),(9891,63,29799,89241),(9891,9891,29295,87729),(10836,37611,56511,113937),(8379,38619,38619,90721),(7875,37611,37611,89209),(7371,36603,36603,87697),(9387,63,28287,84713),(9828,63819,54999,110417),(2772,26775,16821,35785),(945,63,26775,26761),(2585,55,13475,26857),(2585,2585,13255,26417),(2585,2585,13035,25977),(6435,27665,44715,76561),(5995,26785,43175,74361),(5555,25905,41635,72161),(5115,25025,40095,69961),(2365,55,12815,25545),(2365,2365,12595,25105),(1925,14905,14905,25961),(1705,14465,14465,25521),(1485,13585,12595,24201),(2145,55,12155,24233),(1705,27225,14465,25521),(611,47,7567,7529),(1833,1833,22231,22193),(1833,1833,21855,21817),(1457,7755,26179,21809),(3995,21761,65283,61289),(3619,21009,63027,59409),(1457,47,21479,21449),(1457,1457,21103,21073),(1081,11797,22513,21433),(893,11421,21949,21057),(1081,47,20351,20329),(521,625,400,0),(444,725,444,0),(448,1840,634,0),(30,193,73,0),(432,1498,553,0),(441,1548,548,0),(113,1,386,0),(99,862,386,0),(5,232,116,0),(71,876,438,0),(20152,26928,19976,100409),(17072,40040,17072,96097),(24024,127072,41360,144824),(30448,156640,68112,202049),(27984,156640,78320,206977),(25520,151712,75856,202049),(88,88,1936,1919),(968,39776,39776,38809),(176,19272,19272,19097),(1,1,0,5),(29565,29241,14904,145153),(46899,47142,31185,231337),(61803,63180,34749,307315),(43578,45198,29322,215461),(97200,135675,112185,538651),(70227,144585,86751,424117),(58563,117450,70146,350407),(52002,174312,74925,322624),(49167,183060,73224,316954),(46332,155763,69255,299944),(43497,171720,68688,299944),(44226,147015,58806,291439),(6723,63342,18873,49897),(11745,108135,36045,96391),(5022,58806,17091,48763),(48026,55648,48026,268325),(44844,101824,76368,304067),(8362,38924,19462,61125),(3922,35372,17686,39369),(7326,35816,15466,56981),(1702,28120,14060,29009),(666,74,2664,5230),(6290,65860,32930,59571),(5254,63788,31894,58535),(4218,56832,29822,55427),(12261,17688,10050,78793),(12328,62712,52126,104623),(14941,80601,51791,126631),(10050,69278,40870,96615),(12127,76849,54002,122410),(1675,67,25393,25369),(603,14338,13333,13133),(3180,60,13080,26055),(3180,6360,13080,26055),(3180,3180,12660,25215),(4140,18960,28440,40321),(7860,26280,39420,70981),(3720,18120,27180,39481),(7020,24600,36900,66781),(3300,17280,25920,38641),(5940,60,24840,49582),(1980,5940,8460,16822),(1020,11820,11820,13441),(4680,24660,24660,46201),(4260,28620,28620,48721),(3840,27780,27780,47881),(1380,60,5940,11789),(780,14760,7380,10081),(960,14520,7260,12601),(60,8040,4020,5041),(2438,53,22684,22639),(2438,2438,22313,22268),(2438,1219,21571,21526),(6201,23214,69642,63442),(5830,21253,66674,60845),(5459,21730,65190,59732),(5088,19769,61851,56764),(2067,53,21571,21533),(2067,2067,21200,21162),(1696,12455,23214,21519),(3021,20723,43460,40440),(53,2809,4293,2969),(1696,53,20458,20427),(1325,22472,22472,21148),(318,7526,7367,7050),(491,1339,532,0),(28,290,173,0),(25,253,164,0),(22,218,91,0),(19,241,149,0),(2136,24119,10858,20293),(8900,47882,27145,61411),(9968,43076,14507,57139),(2581,89,29459,29431),(2047,36223,36223,34177),(89,9523,9523,8011),(979,34087,34087,33109),(35441,43409,39010,159361),(5063,36935,15687,31873),(4565,35939,15023,31375),(4067,34943,14359,30877),(3569,33947,13695,30379),(15554,20174,20174,74845),(7700,28336,16093,48973),(8778,25718,12859,50821),(77,77,308,505),(1925,20020,11935,16171),(847,11396,8239,9703),(1463,19096,11011,16171),(6958,20235,32021,48169),(5538,25631,14626,35785),(6816,31240,23288,47713),(2201,13561,11502,18745),(5822,29252,21726,45157),(497,71,4757,4723),(2059,27619,27619,25561),(1633,26767,26767,25135),(16900,18200,65,88921),(7150,10140,585,39391),(3835,65,12350,24583),(3835,3835,12155,24193),(65,3835,650,1183),(3445,11505,15535,24181),(3315,11245,15210,23791),(3185,10985,14885,23401),(3055,10725,14560,23011),(2925,10465,14235,22621),(2795,10205,13910,22231),(910,65,2990,5869),(1820,3640,5915,11719),(1625,7865,9490,12481),(3055,14755,14755,23401),(715,4030,6175,6631),(2665,13975,13975,22621),(1235,7085,8320,11701),(3445,65,11180,22255),(3055,26455,14755,23401),(2665,25675,14170,23011),(2275,24895,13585,22621),(1885,24115,13000,22231),(3127,59,22007,21955),(3127,3127,21653,21601),(3127,3127,21299,21247),(2773,9853,24013,21241),(295,3953,6549,3895),(2537,9381,23069,20533),(2419,9145,22597,20179),(767,5133,10797,8497),(2773,59,20945,20899),(2773,2773,20591,20545),(2419,12862,23305,20887),(2242,12331,21299,20179),(2065,12154,22243,20179),(1888,11623,20414,19471),(2419,59,19883,19843),(2065,22597,22597,20533),(1711,21889,21889,20179),(1357,21181,21181,19825),(5,60,30,0),(23,144,72,0),(7,54,34,0),(19,136,68,0),(17,132,66,0),(90,90,720,681),(630,6480,6480,5851),(270,3150,3150,2881),(90,1800,1440,1351),(90,1710,1800,1621),(425,5525,850,2126),(3145,18105,6035,14961),(1445,10625,3060,7736),(2635,17085,5695,14451),(1840,11360,5680,9521),(1680,10560,4560,8881),(1520,10720,5360,9201),(675,75,4275,4231),(300,2925,2625,2326),(525,5025,5025,4501),(770,5880,2940,4341),(700,4690,2170,3991),(630,4480,2660,4061),(260,65,1430,1371),(780,780,4095,4036),(780,390,3965,3906),(715,1560,6110,3966),(2080,3835,13065,10986),(2015,4290,12870,10856),(650,1300,5525,3576),(715,65,3965,3911),(715,715,3900,3846),(325,1690,2730,2081),(1235,4355,8710,7476),(585,2470,4355,3771),(650,65,3770,3721),(585,4290,3900,3706),(520,3965,4225,3706),(69,341,205,0),(65,333,199,0),(61,325,193,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x28d3d100000000000b34f45300000000a30e4125160000002cd3d14d55d900000b34f45355765b00a30e41251661a71e2cd3d14d55d96dd7e1,0x0,0⟩,
  ⟨[3],0x17,0x10,0⟩,
  ⟨[4],0x10620a30e41251661a,0xebdd77ae00200801002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000850080e07b6074806c4062a057a04b403d802e601de00c0,0⟩,
  ⟨[5],0xc51c90000000000041882ce00000000314724c3d100000010620a3504950000051c92ce4535980051c92cd3d251765b1892cd3d14d561a71e,0x1d6fad759eb1d5fab755ea9d4fa9751ea1d3fa774d0760ec1d83b0760280500d01bd33a5f4a0a8194328650ca1502a0540a81502a0540a81502a02b0560ac1582b0560ac0500a0140280500a0140280500a0140280500a0140280500de93d23a384708e11c4384808c1182304608c1202404608c11823046090120240480280280500a0140280500a0140280500a0280500500a0140280500a0140280500a014028050140280280500a0140280500a0140280500a0140280500ae8dd17a208708e11c238470901202304608c118230480901200a01402811823046090120240480280500a0140140280500a0140280500a0140500a0140280500500a0140280500a0140280500a0140500a0140280500500a0140280500a0140280500a014028050140280500a0140280280500a0140280500a0140280500a0140280500ae87d0ba0f4009011c2384708e11c0a00a0560ac1582b0560ac0500a0140500a0140280500a02b0140280500a0280500a0140280500a00a0140280500a0140280a0140280500a0140280500500a0140280500a014028050140280500a0140280500a00a0140280500a0140280500a0140280a0140280500a0140280500a00a0140280500a0140280500a0140280500a0280500a0140280500a0140280280500a0140280500a0140280500a0140280500ae7fcfb9ef3ce7611c2384708e11c438140cc198330660cc198330140280500a0140280500a0140280500a00a0280500a0140280500a0140280500500a0140500a0140280500a0140280500a00a0140280500a0280500a0140280500a0140280500a00a0140280500a0140280a0140280500a0140280500a0140280280500a0140280500a0140280a0140280500a0140280500a0140280500500a0140280500a0140280500a0140500a0140280500a0140280500a0140280280500a0140280500a0140280500a0140280a0140280500a0140280500a0140280500500a0140280500a0140280500a0140280500a015ceb9cf38e6fcd801804008010020040080100100000801002004008010020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e424ad246023fd000000000000000000000000000023d1238f233722be222400000000000000000000220321cc217f211c20981ff31f3800000000000000001f0c1eca1e721e041d751cc51bff1b180000000000001ae11a941a3119b8191e1863179216a0159800001561151414b1143813a91304123e116210650f520e290de70d840d0b0c7c0bd70b1c0a4b0964085c073e060a04c0,0⟩,
  ⟨[6],0x10620b0000000000051c930e0000000031892ce41200000010828d3d14d500000520b34f4535570041ca34f45355765b1492cd41251661a71e,0x1cd79a733e65cc79872fe5dcb79672be55ca794727e4dc97920290520a4148290520a40801002004391f22e43c838ff1ee3bc738df1ae33c638bf16e2bc5389f12e23c4387f0e0520a4148290520a41480d0200400870d0520a4148290520a41482902004008010021c3385f0ae13c2383f06e0a0f41602c0580b01602c0580f41e82c0580b01602c0580b01603d07a0f40500a0140281d83b0760ec1d83d01a0340680d0140280500a01a0340680d01a0340680d01a034068100140280500a01a0340680d01a0340680d01a0340681002004382703e05c07806ff0b21642c8590580f41602c0580b01602c0580f41e83ddfc0b01602c0580b01602c0580f41e83d07a0280500a0140280500a0140ec1d80d01a0340680d0140280500a0140280500a01a0340680d01a0340680d01a0280500a0140280500a0140340680d01a0340680d01a0340680d0140280500a0140280500a01a0340680d01a0340680d01a0340680d021bf77e6fbdf40f42c8590b21642c85907a0281582b0560ac1582b0560ac0500a015be41602c0580b01602c0580b00500a07a0f40500a0140280500a0140280500a0140340680d01a0280500a0140280500a0140280500a01a0340680d01a0340500a0140280500a0140280500a0140340680d01a0340680d01a0280500a0140280500a0140280500a01a0340680d01a0340680d01a0340500a0140280500a0140280500a0140340680d01a0340680d01a0340680d01bbe37bef6debbd379ef20ca1943283d0560ac1582b0560ac1582b0140280a02b0560ac1582b0560ac1582b014028050140140280500a0140280500a0140280500a0140280a00a0140280500a0140280500a0140280500a014028068140140280500a0140280500a0140280500a0140280500d01a0340a00a0140280500a0140280500a0140280500a0140280680d01a034068140140280500a0140280500a0140280500a0140280500d01a0340680d01a0340a00a0140280500a0140280500a0140280500a0140280680d01a0340680d01a034068140140280500a0140280500a0140280500a0140280500d01a0340680d01a0340680d01a03778ef0ddfbb801eed04809012024048090010000080100200400801002004004000000000000000200400801002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026bd267b262325aa00000000000000000000000000002573252624c3243f23a5000000000000000000002384234222df226621cc211c20560000000000000000202a1fd21f641ed51e301d751ca41bbd0000000000001b861b2e1ab51a26198118c617f5170e1611000015e51598152a149b13f6133b126a118310860f730e4a0e130db00d370ca80bf80b320a560964085c073e060a04c0,0⟩,
  ⟨[7],0xc51c900000000000418828c00000000214724c3d100000010624b3904940000041ca30f45355600314930e41251661a1082cd3d14d55d96dd,0x6ecdd7bab74ee8dcfb9b72ee4dc7b8b70ee0dbfb782784f09e13c3c80b01602c05edddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd98080100200400801000e01c03807020040080100200400800700e01c038076cbd95b27646c7d8c1403206410c218430500a0140280500a0140280500a014362820040080100200400800801001c0380680d04008010020040080100370200380700e01c03406810020040080100200400801001c0380700e01c03b626c3d85b07606bfd7daf428037d7812c2584b09612c2003706e100200400801002004006e0dc1b837d760a4148290520a4148290520dc080100200400680d01a0340680d01a0a414829020040080100200400680d01a0340680d01a04008010020040080100200400800e01a0340680d01a0340681002004008010020040080100200380700ed75ae75c0a0d6fadb5aeb4d660dc1beb2d6212c2e85d0ba1741b83706fac020040080100200400800dc1b83706fabf570290520a4148290520a41480d01a04008010d5a0340680d01a0340680d01a0340680d02004008010021ab00680d01a0340680d01a0340680d01a0400801002004008010d560340680d01a0340680d01a0340680d02004008010020040080100200340680d01a0340680d01a0340680d0200400801002004008010020040086aad53aa353ea6d4ba901eea30ba1742e85d0ba2801e80dd440ec1d83b0760ec1d83b0760340680d0140280500a0760ec1d83b0760f40680d01a0340500a0140280680d01a0340680d01a0340680d01a0340500a0140280680d01a0340680d01a0340680d01a034068100140280500a01a0340680d01a0340680d01a0340680d01a040080100140280500a01a0340680d01a0340680d01a0340680d01a040080100200400500a0140280680d01a0340680d01a0340680d01a03406810020040080100200400500a0140280680d01a0340680d01a0340680d01a034068100200400801002004008010d43a834fe9ed3ba734de9a04809003802d320100200400801002004004000006980080100200400801002004004000000000000000000000000000000008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000244a241323c623630000000000000000000000000000233722f5229d222f21ab000000000000000000002195215e211120ae202a1f851eca00000000000000001e9e1e5c1df91d801ce61c361b701a940000000000001a681a1b19ad1929188417c916f81611151f000014fe14c7146413e01346129611d010f410020efa0ddc0db00d580cdf0c500bab0af00a1f0938083b072805ff04c0,0⟩,
  ⟨[8],0x4418800000000000214724b0000000010c620a34f0000000851c934f4530000031482cd41251600110828d3d14d55d90c628c3d14d55d96dd,0x1a5f4b695d29a4f49691d21a3f4768d0881102204400c01803006d19a2f45689d11a1f43685d09a0f41681d019fc2e05c0b81702e008010020040180300600c018030020040080100233f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766d03e07c0f81f03e07c0580b01602f3601f03e07c0f81f03e07c0580b01602c05e6b0300600c0180300600c00b01602c0580b01602335669cd199f3306406d997320640c80e01b0360f41e83d07a0c82141b03610b98c10020040080100200400d80700e01c03b3166103e07c0f81f03e07c0f83601c0380700e016040080100200400808403e07c0f80e01c0380700b01602c080100200400801001c0380700e01c0380700e01602c0580b0179832f885cbd9772e03806d96c3c84b09612c1b03606d9681c0380700e01c03806c0d81b036cb208010020040080100200200400800e01c0340682004008010020040080100100200380700e01c0340681002004008010020040080100200380700e01c0380700d01a04008010020040080100200400800e01c0380700e01c0380700d01a04008010020040080100200400800e01c0380700e01c0380700e0179632be56caa0df2a04b09612c2584b06e0dc20040080100200400800dc1b837ca79481c0380700e01c0380700dc1b83706c0340680d01a0340680d0520a41b8100200400801001a0340680d01a0340681002004008010020040080100200340680d01a0340680d02004008010020040080100200400800e01a0340680d01a0340681002004008010020040080100200400700e01c0340680d01a0340680d02004008010020040080100200400800e01c0380700e01a0340680d01a0340681002004008010020040080100200400700e01c0380700e01d9472864fc9d9372664b006008020040080100200400801000000008010020040080100200400400000000001928020040080100200400801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021b6218a214820f0000000000000000000000000000020da20a320561ff31f7a000000000000000000001f6f1f4e1f0c1eb41e461db71d1200000000000000001cfc1cc51c781c151b861ae11a261955000000000000193418fd18a5182c179d16ed1627154b14590000144e142213ca135c12cd1228116d109c0fb50eb80da50d840d420cd40c500bab0af00a1f0938083b072805ff04c0,0⟩,
  ⟨[9],0x314700000000000110620a0000000000851c92cd0000000441882cd41200000210724c3d14d50000c624c39049459808524b39049459869c,0x649c9191f23645c8990f21641c818fc060110220471f63dc798ef1d639c718df1b635c698cf19631c6001804809012114228450e01c00480901202404e2fc5d8b71662bc558a714627c4d89712623c4411022044088148040080100180d01a0340680d01a0100200300600c0680d01a0340680d0080100180300600c01b10e20c3f87820e1dc3986c208410821ac3586b0d6104208410838680c0180300600c01801602c05808c320600c0180300600c03501602c040080118630b8180300600c0180300600580b010020040080100380700e01c0600c0180300600c00b0100200400801002004616c2b8530984106b84b088790f20c81a835c2013c2784f09e0d41a83506b83c0f81f03e07c0f81f06a0380700b01783b0681f03e07c0f81f03e07c0700e01602c0580b0200404208403e07c0f81f03e07c0700b01602c0580b0160400800e01c0380700e01c0380700e01602c0580b01602c0580b0200400700e01c0380700e01c0380700b01602c0580b01602c0580801183305836c158243204b06c0d81c0380700e01c03806c0d81b6080700e01c0380700e01c03606c0d81b607040080100200400801002001c0380700e01c04008010020040080100200801b00e01c0380700e01c04008010020040080100200380700e01c0380700e01c03807010020040080100200400800e01c0380700e01c0380700e01c02c05810020040080100200400800e01c0380700e01c0380700e01c02c0580b01604008010020040080100200380700e01c0380700e01c0380700b01602c0580b01781b02e04c078083e802c020901202404809003802000010020040080100200400800000000c000100200400801002004008008000000000000000000000000004008010020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee61eaf1e6200000000000000000000000000001e571e2b1de91d911d230000000000000000000000001d0d1cd61c891c261bad1b1e00000000000000001b131ae71aa51a4d19d41945189517cf00000000000017b9178d174016dd165915b414f91428134100000000132012de127b11f7115d10ad0fe70f0b0e190d110cfb0cc40c610be80b4e0a9e09d808fc080a070205e404b0,0⟩,
  ⟨[10],0x10c60000000000000851c900000000004418828c00000000314724b3900000010c51cb35049400008520b35049459804420a34f45355765b,0x17feff5fdbf97eefd01702e0700e5f9bf17defb5f5be97cef95f1be0044088110277bef75edbd80440881302604ef5deabd37a2f3de6bcb792f1de2bc2114228450e00240480901217c2284508a0fc04809012030060190320640c8190120240480c018030065e0bbe0eaef5dd0f00e81d5dcbb61e01d03a0740e8380440881101280800c0180301a0340680d01a0340180300600c01aed01a0340680d01a0340180300600c01803006bb206c0d81b03606c0d81b00c0180300600c01804809bb175c29028bad754118280501e03586b0460a014028ba80600c0180300601400b016020045d30300600c0180300601400b01002004008ba57440c0180300600c01803002c040080100200400801c03ae801a0340680d01a03406804008010020040080100180700e01602c0580b01602c0580b034020040080100200400600c01ae7841b9d736e603506b72c2784f09e13c1a83506b728190320640c81903206a0d41a835b9207c0f81f03e07c0f81f01c02c0580b0160400801f03e07c0f81f03e07c0f80b01602c0580b0160400800e01c0380700e01c0380703501602c0580b01602c058100200380700e01c0380700e01c02c0580b01602c0580b01602c040100200380700e01c0380700e01c02c0580b01602c0580b01602c040080100400800e01c0380700e01c0380700b01602c0580b01602c0580b01002004008011722e3dc6b8a00ae20240480901200300400ae18240480901202400e00801002b857040380700e01c0380700400801002005700020040080100200400801001000000000000000000000000000000000000008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c7e1c5d1c1b000000000000000000000000000000001c051bce1b811b1e0000000000000000000000001b131ae71aa51a4d19df195b00000000000000000000193a190318b6185317da1740169000000000000016851664162d15e0156714d8142813621286000000001270123911e1116810d910290f630e870d950c8d0c820c560bfe0b900b010a5c09a108d007e906ec05d904b0,0⟩,
  ⟨[11],0x8500000000000004318800000000000210724b0000000010c520a30e00000008418930e4530000441c930f4535570041c930f45355765b,0x5bfb7d6f41c83c0780f2de5bbb756e6dc5b702e05c0b81cb6d6d6da01702e0700e01cb676cad8db0b5f6bad6dacb5604408811022160298530a60440881102604c2c0580b01600881102204c098130276aad4da8b4f69ad2da4b476882284508a0fc048090120242f84508a114180090120240480c0320640c819032024048090120300600c0320640c819032064048090120300600c0180303c03ab420e81d03ab4167c1d03a0740eacf0440881100d0080100180359d0340680d01a0340c40400600c0180359c0340680d01a0340680400600c0180300600d66ecd59903606c0d81b03606c0300600c018030060120240580bb3006c0d81b03606c0d81b00c0180300600c0240480901214acbd960460a2ca85c0b813c1402805008c1182304608c140280500a2ca0180300600c0180300a00580b010022c9d920300600c0180300600c00b016020040080100380700e01c0600c0180300600c00b010020040080100200700e01c0380580b01602c0580b01602004008010020040080100380700e01c02c0580b01602c0580b010020040080100200400800c0180700e01c0380580b01602c0580b01602004008010020040080100180300600d646c858f00563ac6d8cb1600c01002b140901202404801c010020056240380700e01c0380700e00801002005622c38040080100200400801001000000000000000000000000400801002004008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1119da0000000000000000000000000000000019cf19ae196c1914000000000000000000000000000018fe18d21885182217a900000000000000000000179e177d174616ee168015fc15620000000000000000154c152014de147b13f7135d12a211d10000000011c6119a114d10ea10660fc10f060e350d4e0c5100000c250bd80b750af10a4c099108c007d906dc05c904a0,0⟩,
  ⟨[12],0x440000000000000021470000000000010c620a0000000000841c92cd00000004314828d3d10000431482cd4125160031882ce41251661a,0x2c308110227c4fd85b0960c168340680d2c15810680d01a039073602bfd7eafb5f2bd81502a0540bd7aaf35e00a81502e05c0b8770ee16c0a81502e05c0b8170395debb575ae95ceb95710be17c0600c022044298530a616806011022044088580b014c2980c0220440881102204c1502a0540a8150110220440881102604c0983f07e0fc1fd7007e0fc1f83fade1143803000c0180480903606c0d81b03601804809012026b756d0320640c81900c024048090120240656cad60640c819032064048090120240480c018032b55690320640c819032064048090120240600c0180300603aad00e81885c0b809418831ace110220440620c4188310300600c01803006018808010020045660340680d01a0340681880801002003006acb5900d01a0340680d01a0340200400800c0180300601602c0580b0160680d01a0340a00400800c0180300600c0180580b01602c05808010020040080100200300600c0180300600c0240580b01602c05808010020040080100200300600c0180300600c02404809ac758801561ac157c120020055781202404801c010020055740380700e01c0380700400801002ab8010020040080100200400800000000000002add5a0080100200400801002002000000000000000000000000000000000008010020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017eb17bf00000000000000000000000000000000000017a9177217250000000000000000000000000000171a16f916b7165f15f100000000000000000000000015db15af156214ff148613f7000000000000000013ec13cb1394133c12ce123f119a10df0000000010d410b3107c10240fab0f1c0e6c0da60cca0bd800000bb70b750b1d0aa40a0a095a089407b806c605be04a0,0⟩,
  ⟨[13],0x20000000000000010c60000000000000841c900000000004314828c00000000210624b34f00000210728c3d14d500214828d3d251661a,0x1566ac5570ae15c2b5560ae15c2b0560ad556aa01c04c09813553aa40981302605a0b6a8d5004c0981302d05a0b416d4fa9d536a654b02604c098130de1bc2c01302604c0a8150b61bc3781302604c0a81502a0542d85b0b616c0981302a0540a81502e05c2504a0941282504a0be1240480c018032a505f0be0640600c0180300654903a0740e80c0180300600c022046a401d03a0740e80c0180300601102204408d4703a0740e81d03a0300600c022044088110220441f833a8c0b819833a8b512a18310660cc1981a0340680d01a0620180300600d5080d81b03606c0d83100c01803006013506a001b03606c0d81b0360180300600c02404809a7f4f80d81b03606c0d81b036018030060120240480901202004008010020040190320641880600c024048090120240480c010020040080100200300600c01803006012024048090120240600c0194f40153ca761f401002a740901202400600801002a734e01202404801c0100200400a9b80400801002004008010010000000000053600801002004008010020020000000000000000000000a6a01002004008010020040040000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015cb00000000000000000000000000000000000015c0159f155d000000000000000000000000000000001547151b14ce146b0000000000000000000000001460143f140813b0134212be0000000000000000000012a8127c123a11d7115e10cf102a00000000000010140fe80f9b0f2d0ea90e040d490c780b9100000b7b0b440aec0a7e09ef094a088407a806b605ae0490,0⟩,
  ⟨[14],0x400000000000000314700000000000210620a0000000010c51c92cd0000010c524b3904d500210724c3d14d55d9,0x1cc4f09ea680e41c8390720e41c83c0780e41c8390780f01e05ea674c80a81702e05e9881702e05c0b81c0ee05c0b81702e0700e01c0ec1d80b81702e0700e01c03809a9852fa5d4b43480c022044088530da0440881102204c2c0580220440881102604c0982a0540a80881102204c0981302604c2184308610c0881102604c098130260540a8330940cc2552c0940cc2504aa574a8228450660240480901206c0d81b03606c1980901202404809a534a00c8190320640c8090120240480901803293d260320640c819032064048090120240600c01803004525a480640c8190320640c8190120240480c0180300600c0180200300600c0180300603a0740e8090120240600c0180300600c02204691803a4548401002a40090120030040080151f0480901200700400801002a3c010020040080100200200000000000a3b4700200400801002004008000000000000000051ba34010020040080100200400400000000000000000000000000000000001002004008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b9000000000000000000000000000000000000129812611214000000000000000000000000000011fe11d21190113810ca0000000000000000000010bf109e1067101a0fb70f3e0eaf0000000000000ea40e830e4c0de90d700cd60c260b550a6e00000a580a2c09df097c08f80853079806c705e004e303d0,0⟩,
  ⟨[15],0x1060000000000000c51c900000000008418828c00000008420a30f45400110620b3904945d9,0x2b8570ac1582b8570ac1583506a04c0981302604c0981302d04c0981302605a0b41689d04c0981302d05a0b41a034a334600981302604c3a81302604c0a8150de04c0981302a0540a8150b616c0981302a0540a81502a05c2704e09c04c0a81502a0540a81702e05c2d05a0b41682d05aa2f4582f8490120300600c0320640c8190c60300600c0180328a81d03a0740e80c0180300600c0180468a51303a0740e81d03a0300600c0180300881102344a8881d03a0740e81d03a0300600c0180440881102204403006a2143c1502a0540a81500c018030060110220440881102604c01d0ea1a01c0150ca16090010020054281202400e00801002004010020040080100200200000000000a1342002004008010020040040000000000000283d0600801002004008010010000000000000000000282d0400801002004008010020020000000000000000000000000000000000000000000400801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010461004000000000000000000000000000000000fe30fac0f5f0efc0000000000000000000000000ee60eba0e780e200db20d2e00000000000000000d180cec0c940c260ba20afd0a4209660000095b092f08ed0895081c078206d2060c053004330320,0⟩,
  ⟨[16],0x4300000000000004318800000000004314724b0000000841892cd4130010c51ca34f493558,0x3a0740e61cc1a0340720e41a0340720e41c83c0680d01c8390720f01e03ca060540a81702a0540b81702e0540a81702e05c0b81c0ee0540b81702e05c0e01c0381d83b01702e05c0b81c0380700e026a041a6808690d21a68006d018030060119ff3f82981d018030088110220740e81d03a03006011022044088119fa0a81502a05403008811022044088130273f27d82a0540a81502a0220440881102204c098130273ea7ccf89ee10c21843086044088110220440981302604c098159ed3d4038029e8090010020053cc12003004008010020080100200400800800000000002790040080100200400800800000000000004f1008010020040080100200000000000000000002784ef9dc01002004008010020020000000000000000000000000000000040080100200400800800000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000edb0eba000000000000000000000000000000000eaf0e8e0e4c0df40000000000000000000000000de90dc80d910d440ce10c6800000000000000000c520c260be40b810b080a7909c908f8000008ed08cc0895084807da074b06a605e0050f04280320,0⟩,
  ⟨[17],0x300000000000000014700000000000210720a00000004314728c39100008418930f454558,0x4ed9d93ac2f05e0bc1b83705e0bc1783706e0ae15c0e01c0380700e01c02e0700e01c0380981301c0380700e02604c0981309d0380700e02604c0981302d05b3aa748821041d40881102204674075022044088130260a81502a0220440881302604c09ce708610c2181102204c098130260540ace608610c2184302204c098130260540a81502b396724e309c1382701102604c0981302a0540a81502a05c018029c401c0100204800c010020040080200400801001000000000004e10080100200400800800000000000004e09be0100200400801002000000000000000000026f4dd008010020040080100100000000000000000000000009b936e6d0040080100200400800800000000000000000000000000000000000000000004020040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7600000000000000000000000000000000000000000d3f0cf200000000000000000000000000000cdc0cb00c630c0b0b9d00000000000000000b920b710b3a0aed0a7f09fb096108a60000000008900864082207bf073b069605db04ff04180310,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0xc50000000000000861c900000000214724b35000004314828d3d2517,0x1583506a0ac1a83509c13809816cd904c0981682d05a0981302d05a0b41a03404c0981682d05a0d01a0340733626b87502604c098139ad3540981302604c0acd49a604c098130260540a8159a41382701302604c0a81502a0540bcd109c138270130260540a81502a05c0b8179a133e670720e404c0981502a0540a81702e05c0b81c00401c0100299a0080100200533012007004000000000000100200400800800000000000004cb008010020040080000000000000000000994010020040080100200000000000000000000004c99900100200400801002002000000000000000000000000000000000002010020040080100000000000000000000000000000000000000000000000000000000020040000000000000000000000000000000000b500b19000000000000000000000000000000000b030ac10a740a110000000000000000000009fb09c409770914089b080c075c000000000751073006f906a1063305a404ff0439035d0260,0⟩,
  ⟨[19],0x30000000000000021880000000000051c930e00004314724d3d24d6,0x3a0740e60e41c8340680e41c8390780d01a0390720e41e03c0780540a81502a05c0a81502a0540b81702f31c0a81502a05c0b81702e072630720e40540a81702e05c0b81c03807262cc41360540a81702e05c0b81c0380700e02600401c0100298601c0100200530801802000000000000080100200200000000000001304020040080100200000000000000000002604bf0080100200400800000000000000000000012fa5ecbc008010020040080100000000000000000000000004bb9740100200400801002000000000000000000000000000000000000000000000040080100200400000000000000000000000000000000009d500000000000000000000000000000000000009bf097d0925000000000000000000000000000008ee08a1083e07ba072000000000071506f406bd0670060d057e04d9041303420250,0⟩,
  ⟨[20],0x10620a30e412,0x600801803006008000000000000200400400000000000000020040080000000000000000000008010020040000000000000000000000008010020040080000000000000000000000000020040080100200000000000000000000000000000000200400801002004000000000000000000000000000000000041c03da03820314029001f601460080,0⟩,
  ⟨[21],0x10620a30e412,0x97200c0180397001c000000000025b80700400000000000000020040080000000000000000000008010020040000000000000000000000008010020040080000000000000000000000000020040080100200000000000000000000000000000025b00400801002004000000000000000000000000000000000041c03da03820314029001f601460080,0⟩,
  ⟨[22],0x51c92cd3d1,0x70000000000000e0080000000000000004008000000000000000000000801002000000000000000000000000400801002000000000000000000000000000801002004000000000000000000000000000000004008010020040000000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[23],0x51c92cd3d1,0x70000000000096a01c00000000000000040080000000000000000000008010020000000000000000000000004008010020000000000000000000000000008010020040000000000000000000000000000004b4008010020040000000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[24],0xe,0x20040000000000000000000000000000000000010,0⟩,
  ⟨[25],0xd,0x40000000000000000000000000000000000010,0⟩,
  ⟨[26],0xd,0x40000000000000000000000000000000000010,0⟩,
  ⟨[27],0xd,0x40000000000000000000000000000000000010,0⟩,
  ⟨[28],0xc,0x10,0⟩,
  ⟨[29],0xc,0x10,0⟩,
  ⟨[30],0xc,0x10,0⟩,
  ⟨[31],0xb,0x10,0⟩,
  ⟨[10,10],0x200000000000004314700000000000314828c0000000021482cd3d20000431882cd3d2516,0x600c02c0580b01002c058080100200580b010020040080100800700e0640380700b0160c81900e01c02c0580b0160c80f80e01c02c0580b01602c0581f03e0380700b01602c0580b01602c0583606c0e00801001c0381c0380200400700e01c03a598320640400800e01c0380700e01d2c8190370200400700e01c0380700e01c03a5883706e0400800e01c0380700e01c0380700b0172c0080100200400800e01c0380700e01c0380700b01602c05802006008000030060080000000000c03804000000000000012bc03807008000000000000000000095c01c0380200000000000000000000000012b4010020040000000000000000000000000000000052b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d81000000000000000000000000000000000d760d550d1e0cd100000000000000000000000000000cb00c790c210bb30b2f000000000000000000000b190ae20a8a0a11098208dd081700000000080c07eb07a9075106d8064905a404de04020310,8⟩,
  ⟨[11,9],0x200000000000004314800000000000314828c00000004318828d3d10000441892cd412516,0x600c062094030060740180300600d2ac0d80600c0180300901202c0580b04602c0580801008c1180b016020040080100600c00b01602004008010020044aa03402c0580801002004008010020030350640d41a8320400380700e01c0c81900e01c0380700b0160c81901f01c0380700b01602c05ca903e07c0700e01c0380580b01602c0580b95129c0700e01c0380700b01602c0580b01602c044a601c0380700e01c0380580b01602c0580b0160200400800401c0200000001c038000000000100700e01c020000000000000094a01c0380000000000000000000004a400e000000000000000000000000000000946008010000000000000000000000000000000000001060080000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db8000000000000000000000000000000000dad0d8c0d550cfd00000000000000000000000000000cdc0ca50c4d0bdf0b5b00000000000000000b500b2f0aed0a950a27099808f3083800000000082d080107bf075c06e3065405a404de04020310,7⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,10],0x100000000000000110600000000000210724b00000000210728c3d100000214728c3d14d5,0x180181280600c01a5100600c0180300903e02c1180b0160201182301602c0400801008c0c00b016020040080100200c01801602c04008010020040080112841a82001c038070320640380700e01c02c190320640380700e01c02c0580b0640c80f80e01c0380700b01602c0580b94127c0f83601c0380700e01602c0580b01602c05c9e93a0380700e01c0380700b01602c0580b01602c04008004000018070000000000700e000000000000000380700e000000000000000000093801c0380000000000000000000000009360080100200000000000000000000000000000049a00400000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c790000000000000000000000000000000000000c6e0c420c0000000000000000000000000000000bea0bbe0b710b0e0a95000000000000000000000a7f0a530a0609980914086f07b4000000000000079e0767071a06ac0628058304c803f70310,8⟩,
  ⟨[11,11],0x840000000000010c520a0000000000c624b39000000210728c3914d5,0x300600c0180300601607c0580b04602c058080101041180b016020040080100600c00b016020040080100200402001c0381903601c0380700e9320c81900e01c0380700b0172601903201c0380700e01602c0580b92e0c80f83601c0380700e01602c0580b01602e4b49501c0380700e01c0380580b01602c0580b0160224a0020060080000000601c038000000000049300e01c03800000000000000012480380200e00000000000000000000012440100200400000000000000000000000000049091e00801000000000000000000000000000000000000106008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acc0aa000000000000000000000000000000a950a740a3d09e509770000000000000000000000000956091408b10838079e06ee00000000000006d806ac065f05f1056d04d3041803470260,9⟩,
  ⟨[12,8],0x4300000000000004314700000000004314828c0000000441892cd3d10000441c92ce412557,0x12382981302a0fc180090180c00480c0180300c8090180300600c019234040080100940400800c0181281a0100200300600c0180d01a0100200300600c0180300691806c0d80800c0180300600c0180480905008c1182805008c0f80b01602c05c8b04608c0580b01602c0580891408c0c01801602c0580b010020044890300600c00b01602c05808010020040089100600c00b01602c0580b010020040080100200400e01602c0580b01602c05808010020040080100200300600401c0380200401c038070040080100200e01c020040000000000000001c03807008000000000000000000090e01c03804000000000000000000000000000243000008000000000000000000000000000000000002428000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e360e15000000000000000000000000000000000e0a0de90db20d650000000000000000000000000d5a0d390d020caa0c3c0bb800000000000000000bad0b810b3f0adc0a6309d4092f0874000000000869083d07f0078d0714067a05ca0504041d0320,6⟩,
  ⟨[12,9],0x100000000000000110600000000000214724b00000000214728c39000000318828d3d1516,0x980907e0240600c0320240600c0180300400804a0200400800c09412808010018030060340680400800c0180300600d2100d8080100180300600c018030090500a01183501602c0582303e02c0580b01602e4182304602c0580b01602c040089040600c01801602c0580b010020040089020600c00b01602c0580b010020040080100200748001602c0580b01602c0400801002004008010018038020051fc038070040080100700e010000000000000000700e01c01000000000000000011f80380700e00000000000000000000000023e8070080000000000000000000000000000000011f00000200000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbb0000000000000000000000000000000000000cb00c840c4200000000000000000000000000000c2c0bf50ba80b450acc000000000000000000000ab60a7f0a3209c4094008a607f600000000000007d50793073b06cd063e059904de04020310,7⟩,
  ⟨[12,10],0x840000000000010c620a00000000110624b39000000210724c3904d5,0x2406009018030060080300200402504a0200400600c0940d0080100180300600c0680d0080100180300600c018030410820d40580b0460d40580b01602c1182304602c0580b01602c040230460600580b01602c058080100223d8230300600580b01602c05808010020040088f40380c00b01602c0580b01602004008010020040088f20080180200400a3c0070040000000000001c03804000000000000000023b80700e01c00000000000000000000023b00700e0080000000000000000000000000008ea00001002000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad70aab00000000000000000000000000000aa00a7f0a3d09e5097700000000000000000000096c094008fe089b0822078806d800000000000006c20696064905e6056204c8041803470260,8⟩,
  ⟨[12,11],0x430000000000000841c90000000000c620a34f0000010c624b390495,0x120240600c01002012808010018290250100200300600c0680d0080100180300600c018208350161041183501602c058410460d40580b01602c0584104608c0580b01602c058080111d01181803002c0580b01602c040080100223980e03002c0580b01602c05808010020040080111c80100200400c038020000000047100e01c01000000000000008e001c03807000000000000000000046f8dc01c0100200000000000000000000000011b403802004008000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1109f00000000000000000000000000000000009da09ae096108fe00000000000000000000000008dd089b084307d5074606a100000000000006960675063305d0055704bd040d03470260,9⟩,
  ⟨[12,12],0x20000000000000431480000000000841c930e0000000c620a34f454,0x240600801002004025010020030068d80680400800c0180300606402c2083501602c2082306a02c0580b0161041183501602c0580b016022358410460d40580b01602c058080100223501803002c0580b01602c0580801002004008006008010030060080100000000c018020040000000000000c03807004000000000000000046900601c0100200000000000000000000008d000c01002004000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090f00000000000000000000000000000000090408e308ac0854000000000000000000000000083e081207c5076206de06440000000000000000062305e10589051b048c03e7032c0250,10⟩,
  ⟨[13,8],0x200000000000000210600000000000214724b00000004314828c3910000431882cd3d2516,0x700e04909a168268110220a81501102204c0980600c0b8030060120263381b00c024048090131980c806012024048090120323281900c024048090120240600c0180a0128280620941400801002232025030020040080100223182503402004008010020040068c40680d01a01002004008010018030068c20680d01a010020040080100180300600c01a3000b01606c040080100200400800c0180300600c0180480200e0080100700e0080100200401c038040000000000000117c0380700800000000000000000008bc01c03800000000000000000000000000117403800000000000000000000000000000000000106008000000000000000000000000000000000000000000022e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d130000000000000000000000000000000000000cfd0cd10c8f00000000000000000000000000000c790c420bf50b920b1900000000000000000b0e0aed0ab60a5e09f0096c08d2081700000000080c07eb07a9075106d8064905a404de04020310,6⟩,
  ⟨[13,9],0xc500000000000110620a00000000210724b35000000314728c3914d5,0x116c26811054044088110260181700600c0241700600c0240480903606c03009012024048098b406403009012024048090180301402804a020040088b2094140080100200445804a06004008010020040088ae0680d00801002004008010018034560340680d0080100200400800c018030068ab1500581a010020040080100200300600c0180300600e0080100300e0080100200e01c000000000000045300e01c0200000000000000001148038070000000000000000000000001144038000000000000000000000000000000004500040080000000000000000000000000000000000000089e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b240aed00000000000000000000000000000ae20ab60a740a1c09ae000000000000000000000998096c091f08bc084307b4070400000000000006e306ac065f05f1056d04d3041803470260,7⟩,
  ⟨[13,10],0x430000000000000851c90000000000c620a34f00000110620b350494,0x1340e8110220180302e05c0180480905c06c0300901202404c4e032018048090120240480c0460a00405204a0a00400801009412828010020040080100941281a010020040080100200344d04a0680d00801002004008010018030068980680581a010020040080100200300600c018030020060080100200601c0000000000003807000000000000000022580700e000000000000000000000112803807000000000000000000000000000224802004008000000000000000000000000000000002240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0609e50000000000000000000000000000000009cf0998094b08e800000000000000000000000008c70885082d07bf0730068b00000000000006800654061205ba054104b20402033c0260,8⟩,
  ⟨[13,11],0x10000000000000431880000000000851ca30e0000000c620b34f495,0x22018030060120e8170060120240481b036018048090120240482301008c11828010020290250500200400801111c29025050020040080100200444604a0680d008010020040080100180344503402c0d008010020040080100180300600c00c0100200601c010000000000180700e000000000000022200300e01c000000000000000000110c0180200e000000000000000000000000221002004008000000000000000000000000000001106200020000000000000000000000000000000000000000000087e00000000000000000000000000000000000000000000000000000951000000000000000000000000000000000946092508e3088b0000000000000000000000000875083e07f1078306ff066500000000000000000644060205aa053104a203fd03370250,9⟩,
  ⟨[13,12],0x21060000000000431882cd0000000851ca30e454,0x600c0180300901206c030090120240480b046020040230460a00400801014812828010020040080110f829025050020040080100200400687a06805808010020040080100200300600c00c0100300e0080000000601c010000000000043c00601c01000000000000000010ec0180200e00000000000000000000010e801002004000000000000000000000000000439870008000000000000000000000000000000000000000010dc000000000000000000000000000000000000000000000000007a9077d073b0000000000000000000000000730070f06cd067505fc056d00000000000000000557052004d3046503e10347028c01b0,10⟩,
  ⟨[13,13],0xc500000000000214728c00000004418930e453,0x30060130d8030090120241180886a08c140080110d011828010020040088670c829028010020040080100221881a016020040080100200400800c01801c300060080000300e008000000010bc01807004000000000000021742d00600801000000000000000000021642b0040080100000000000000000000000008550a401002000000000000000000000000000000000000002140000000000000000000000000000000000000000000000006e906b20000000000000000000000000000069c0665061805aa05260000000000000000051b04ef04ad044a03c6032c027101a0,11⟩,
  ⟨[14,7],0x200000000000000210600000000000314724a00000004318828c39100004418828d3d24d4,0x340682084004302a0540a84e02a0540a81702e0c00480c84e0240600c0180640480c0180300600c84c0740600c018030060110230940e80c01803006011022044088310620c419c2405c0200300600d08c1701a00c0180300600d0880d81b00c0180300600c01804c2103606c0d80600c0180300601202404c2005c0200d83100c018030060120240480901307e0f41d0100180300600c01803009012024048090120300100700e0080100700e00801002005070038040000000000000106c03804004000000000000000041a0080100200400000000000000000000000010640200000000000000000000000000000000041800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cfd0000000000000000000000000000000000000ce70cbb0c7900000000000000000000000000000c580c210bd40b710b0300000000000000000af80ad70a950a3d09cf094b08b107f60000000007eb07bf077d072506b70628058304bd03ec0310,5⟩,
  ⟨[14,8],0x10000000000000010c500000000000110620a00000000314724b35000000314828c391493,0x3482f0580a81509c0540a81502e024180090180320a8090180300600c8280740600c018030060118260740e80c01803006011022044128310630481700800c01a0882e0100180300600d0400d00800c0180300600c01a0781b0360180300600c018030090130380d81b0360180300600c0180480901202606c0c0360200d80600c01803006012024048090120240380200401c0380200400803807008000000000000020580700e010000000000000000081401c0200400000000000000000000008120100200000000000000000000000000000020400000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000bf50bd40b9d00000000000000000000000000000b920b660b240acc0a5e000000000000000000000a3d0a0609b9095608dd084e079e000000000000077d074606ee068005fc056204a703e10310,6⟩,
  ⟨[14,9],0x840000000000000c51c900000000110620a30f00000210724b350493,0x4070d210c0a81502a0c00480c0600240600c0180640480c0180300600c80c0740600c018030060110220c41280801001a0282e010018030068080b80400600c0180300680606c0400600c0180300600c0260101b0360180300600c0180300901202600c000360200d80600c018030060120240480901201c010070040080100700e010000000000000380700e00000000000000003ff00e01c0100000000000000000001ff0040080000000000000000000000000003fd7f801c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3d0a110000000000000000000000000000000009f009b9096c09090000000000000000000008fe08d20890083807ca074606a1000000000000068b065f061205af053604a703f703310260,7⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,10],0x20000000000000441880000000000851ca30f0000010c620a34f454,0x1502a02418009018030180190180300600c7f60740e80c01803006011030020128250100180302e05c0200300600c019fd02e0340200300600c018030067f20b80d80800c0180300600c018048097f0fdc0d81b0100180300600c0180300901202404bf6006008013f500e0080000000001c038020000000000000001c0380700000000000000000003f47e601c0200000000000000000000000007e4fc4020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000951000000000000000000000000000000000946091a08d80880000000000000000000000000086a083307e6077806f4064f0000000000000644062305e10589051b048c03e7032c0250,8⟩,
  ⟨[14,11],0x21470000000000441892ce00000008520a34f454,0x90180fc0480c0180300c8190180300600c0180201282501001812825010018030067e00e81700800c0180300600cfbc1701b0100180300600c018030097dcfb40d81b0100180300600c018030090120240180200600801000000fb00380700400000000000fac0380700400000000000000003ea7d201c0380700000000000000000000007d0f9c038020040000000000000000000000000003e6004000000000000000000000000000000000000000007ca0000000000000000000000000000000000000000000000000000080107ca077d00000000000000000000000007720746070406a10628058e00000000000000000578054104e9047b03ec0347028c01b0,9⟩,
  ⟨[14,12],0x10c500000000000214728c0000000441892cd413,0x120240600c0120300600c0180200402504a0200300604a0940400600c018033e40740a00400600c0180300600cf8c0d8080100180300600c0180300901200c0180200400001802004000000007c401c0100200000000000000f840380700400000000000000000007c001c010020000000000000000000000000f7c01000004000000000000000000000000000000000f78000000000000000000000000000000000000000000000000006f906d806a10000000000000000000000000000068b06540607059905150000000000000000050a04de049c043903c00331028101b0,10⟩,
  ⟨[14,13],0x8400000000000110724c0000000031882cd413,0x2406009018030060087ba094040067b8f6c1280800c018033da7b20a00400600c018030067b0f5c0d8080100180300600c018030097ac008013d500600801000000f500180200400000000000f4de900300400800000000000000007a2f40018020040000000000000000000000f3c01002000008000000000000000000000000000000f39e680000000000000000000000000000000000000000000000067b064f00000000000000000000000000000644061805cb056804e40000000000000000000004c30481042903b00321027101a0,11⟩,
  ⟨[14,14],0x10000000000000c520b00000000214728c3d2,0xc798148043cb0a402003006794f241400800c018030060340680d0080100180300600c01803003004f2001802004001e380300400800000000f19e280300400800000000000003c478600c0100200000000000000000003c2004008020020000000000000000000000000001e0bc00000000000000000000000000000000000000000000005b000000000000000000000000000000000058f055805000487000000000000000000000471043a03ed037f02fb02560190,12⟩,
  ⟨[15,7],0x10000000000000010c500000000000210620900000004314724b34f00004418828c390453,0x373bf77c0700e09b0380701302677a155de04d022045dd84d022044088137740a80881102204c098137720440881102604c0981302a0cc17033066ee00300600c025db83000c0180480901206c0d80600c02404809012025db019032018048090120240480c018ed418019032024048090120240600c018031da01900c018048090120240480c0180300600c018009d9807004009d90070040080100276201c020020000000000076001c0200200000000000000001d78040080100100000000000000000001d7004000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0b0000000000000000000000000000000000000c000bdf0ba800000000000000000000000000000b920b660b240acc0a6900000000000000000a5e0a3d0a0609b9095608dd084e07a900000000079e0772073006d8066a05e6054c049c03e10310,5⟩,
  ⟨[15,8],0x840000000000000c51c900000000210620a30e00000214724c34f412,0xeb40e01c038070133ac09a045d584d02204408baa0540440881102604dd482a0220440881302604c0982e0660b80300600cea01800600c02404ba70360180300901202404ba60320180300901202404809018e940c81900c024048090120240600c018e900c81900c024048090120240600c0180300600200401c03802004008038070000000000000001c0380400000000000000001d180700e0100100000000000000000000038040000100000000000000000000000003a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2709fb0000000000000000000000000000000009da09a3095608f30000000000000000000008dd08b1086f081707a90725068b0000000000000675063e05f1058e050a047b03d603260260,6⟩,
  ⟨[15,9],0x430000000000000841880000000000c51ca2ce00000210620b34f452,0x74216c0e01c092135d004d022045cf82a0220440881373c0a80881102204c0981305c0180302e00c0180300973a0c00300601202404b9c03606c0300601202404809012e6c0c80600c024048090120240600c734e640c81900c024048090120240600c018030038027300080100200e01c000000000000380700000000000000001cb80700e0100000000000000000000e58038040000080000000000000000000001ca807000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098d096c000000000000000000000000000000000956092a08e80890000000000000000000000000086f083807eb077d0704066a0000000000000654062805e6058e0515048603e103260260,7⟩,
  ⟨[15,10],0x10000000000000031470000000000841892ce0000000851ca30e413,0x702484d022e5026811022045c982a022044088130261100302e0340180302e05c01803009012e481803100c01804809012025c88300320180300901202404809018e41c7819032018030090120240480901803006002004090010000000000380700000000000000e3803807000000000000000000038d00e01c00000000000000000000000038c00e01000000000000000000000000000000000800000000000000000000000000000000000000000e2c000000000000000000000000000000000000000000000000008960000000000000000000000000000000000000875083e07f100000000000000000000000007db07af076d070a069105f7000000000000000005e105aa055d04ef046b03d103210250,8⟩,
  ⟨[15,11],0xc600000000000314828d0000000851c930d413,0x134088117140a80881102204c1700600c0b81700600c025c482e06201803009012025c401b062018030090120240480970ee180c81900c018048090120240480c01800c0100300e0080000000601c010000000000000300e01c000000000000000070a00c03807000000000000000000000000e008020000000000000000000000000000e1001000000000000000000000000000000000000000e0dc100000000000000000000000000000000000000000000000072006de000000000000000000000000000006bd0686062e05c005310000000000000000051b04e40497043403b00321027101a0,9⟩,
  ⟨[15,12],0x4400000000000210624c0000000441882cd3d2,0x881d02204408b8100c0b80300600c0b81880600c02404b8005c0c403006012024048096fedf80c80600c018048090120240480c00600c0380200000c038020000000000300e008000000000000037d00601c0100000000000000000001be00300401c00000000000000000000000037b004008000000000000000000000000000000001bd37900000000000000000000000000000000000000000000067b064f00000000000000000000000000000639060d05cb056804e4000000000000000004d904ad046b0413039a030b026601a0,10⟩,
  ⟨[15,13],0xc620b00000000214828d3d2,0xe8030066f00e81880600c025bb83a06201803009012025bb01b036018030060120240480901200c0100300e008000006ea00c03802000000000006e800c0180200000000000000001b9b72006008010000000000000000000000371006008010000000000000000000000000000001b809a00000000000000000000000000000000000000000000052004de0486040d0000000000000000000003f703c0036802fa026b01c60100,11⟩,
  ⟨[15,14],0x841ca00000000210724c391,0x6de0e9b703100c019b6b6c0620180300901206c0d81b00c0180300901202404b6b006da801802000da5b4003004000000006ced980180200000000000000d95b23630040080000000000000000000d88038040040000000000000000000000000003611340000000000000000000000000000000000000000004b20486043903cb0000000000000000000003b50389033c02d9025501bb0100,12⟩,
  ⟨[15,15],0x31890000000010c620b390,0x360062019afb5e0620180300903606c0d80600c01804809012d75ae003004d6dad003004000003596b000c01000000000003576acd540100200000000000000001aa0030080100100000000000000000000000006a601000000000000000000000000000000000000000041e03dc037900000000000000000000036e034d030b02b3023a01a000f0,13⟩,
  ⟨[16,6],0x10000000000000010c50000000000010c51c900000004314724b34f00000318828c390453,0x102d481682d0680b4168340680d00982a02604c098130260540ab5102604c0a81502a05da80130260540a81502e05c0bb4f69c1282501b0120240480969a064048090120300634c032024048090180300600c6961240e8090120300600c01803008b4a0920740e8090180300600c018044088116920740e81d0120300600c0180300881102204408802004009a40070040080100268e010020020000000000068c0100200400000000000000001a28040080100100000000000000000001a200700801002000000000000000000000000068601c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc90000000000000000000000000000000000000bbe0b9d0b6600000000000000000000000000000b5b0b3a0b030ab60a5300000000000000000a480a2709f009a3094008c7083807930000000000000772073006d8066a05e6054c049c03e10310,4⟩,
  ⟨[16,7],0x840000000000010c51c800000000210624a30e00000214724c350412,0x2d05a0b416834068d09a0880026d002a8130260559f81302604c0a81502acf80981302a0540a81702ecf4250300120240483001202404809018cf00c8190120240480c0180300c8190120240480c0180300600c6761240e8090120300600c018030088116740740e8090120300600c018030088110220440100200e01c01002004ce4038020000000000067001c0200000000000000000cdc020040080080000000000000000000cd80200400800000000000000000000000000033500e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3d0a1100000000000000000000000000000a0609e509ae096109090000000000000000000008f308c70885082207b4073006960000000000000680064905fc05990515048603d603260260,5⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,8],0x430000000000000841880000000010c61c92ce00000210624b34f452,0x19a02d05a0d199880664154098136621540981302a0559832f02604c0a81502a05d9703001202596830012024048090600cc0480901203006019032024048090180300600c658074048090120300600c01803008b2b6540740e8090120300600c0180300881102201c010070040080100700800000000000ca40380700000000000000001940070080100000000000000000000c9c0200400800000000000000000000000019300700800000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a3098200000000000000000000000000000000096c094008fe08a600000000000000000000089b087a083807eb0788070f0675000000000000065f063305f1058e0515048603e103260260,6⟩,
  ⟨[16,9],0x20000000000000431470000000000841c928d0000010c620a30f411,0xb41685564a15409b2402604c0981564610c0981302a0540a8300120cc04809012c88180090120240480c642064198090120240600c0180640c8090120240600c0180300632063e074048090120300600c0180300881100401c0100200e01c010000000000380700e000000000000018f00700e000000000000000000063a010020020000000000000000000000638c6c0380400000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b70000000000000000000000000000000008ac088b0854080700000000000000000000000007f107c50778071506a70618000000000000060d05ec05aa055204e4046003bb030b0250,7⟩,
  ⟨[16,10],0x210600000000004318828d0000000841c92ce413,0x1b42ab1a0aa04c09b1902604c0981502a18c180090120c018033012024048300600cc04809012030060300320cc048090120300600c018c618b81d03a024048090180300600c0180440180200e0080000000e01c010000000000000700e008000000000000000062c01c02000000000000000000000031562801002000000000000000000000000000000800004000000000000000000000000000000000000c4c00000000000000000000000000000000000000000000000000767073b06f900000000000000000000000006ee06cd068b063305c505360000000000000000052004f404a7044403cb0331028101b0,8⟩,
  ⟨[16,11],0x8500000000000314724c00000004418828d413,0xaa04d8901302604c0a83f0660241f8300120240483f0600cc04809012030180190660240480901803006311032064048090120240600c0180300600300601c0100000e00801000000000038070040000000000000003807004000000000000000000062001c020040000000000000000000000000c3c01000004000000000000000000000000000000000265870000000000000000000000000000000000000000000000006b2067b0000000000000000000000000000065a062305d6057304ef000000000000000004e404b80476041e03b00321027101a0,9⟩,
  ⟨[16,12],0x4300000000000010624b00000000314828d3d2,0x2a81302604c1f8330120241f8300120240480961a0fc180330120240480c018c300c819012024048090180300600c00601c000030040080000061601c010020000000000061401c010020000000000000000184b0800e01c0100000000000000000000003070040100100000000000000000000000000000004cb0600000000000000000000000000000000000000000000062306020000000000000000000000000000000005d60594053104b800000000000000000000049704600408039a030b026601a0,10⟩,
  ⟨[16,13],0x10000000000000851ca00000000210728c391,0x4c1980960a0fc04809012c101f8330120240480c6060640c8090120240480c018031810030060080100060200c01002000000003005fe00c0100200000000000000bf97e8030040080000000000000000000bf0010040040000000000000000000000000002fb00000000000000000000000000000000000000000000056e000000000000000000000000000000000558052104d40466000000000000000000000450042403d7036902e5024b0190,11⟩,
  ⟨[16,14],0x441ca00000000010624a350,0x5f4be57c033012bdd7b2f5066024048095e80640c819012024048090180317980300400979003004008000005e2bc00180200400000000000bbc0180200400000000000000000070080100100000000000000000000000005dc000000000000000000000000000000000000000000465043903ec037e0000000000000000000000000352031002ad023f01b00100,12⟩,
  ⟨[16,15],0x31490000000000c520a350,0x5dabb019aeb5d40cc048095d20640c80901202404809018ba0018025ce00c01002000b997280300400800000000b9171803004008000000000000000300e0100200200000000000000000000005c40100000000000000000000000000000000000000003e703b0034d000000000000000000000000032c02f5029d022f01a000f0,13⟩,
  ⟨[16,16],0x41882ce,0xb8401802004b8001802004000002df006008010000000000000700400000000000000000000000000200000000000000000000000000000000000001fd01bb016300ea0050,14⟩,
  ⟨[17,6],0x400000000000008418700000000210620a30e00000214724b38f412,0x780f01e05e02a05c0a81702e05c0a81702e05c0e01c02e05c0b81c0380700e2de0b40240600c0181240600c01803008add0c60300600c02204408adc03a0300600c02204408811022b6c3682a0180300881102204408813026b681502a018030088110220440881302604c0980200401c01002004008020040040000000000001c02004004000000000000016c8040080080000000000000000000b616b8040080100100000000000000000000002d600001002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b400000000000000000000000000000000099e0972093008e30000000000000000000008cd08a1085f080707990715067b0000000000000665062e05e1057e0505046b03c603160250,4⟩,
  ⟨[17,7],0x30000000000000031870000000010c51c92ce00000210724b34f452,0x3c0780f00a81702eb540a81702e05c0e01502e05c0b81c0380716a0090180300480c0180300601d0180300600c0220440e81d0180300601102204408ad30da0300600c0220440881102204d692d10540300600c0220440881102204c09813004008038020040096800700400000000000b3c0380400400000000000001670040080080000000000000000000b34020040080080000000000000000000001662cb0000100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000946000000000000000000000000000000000000092508e3089600000000000000000000088b086a083307e60783070a0670000000000000065a062e05e1057e0505047603d103160250,5⟩,
  ⟨[17,8],0x100000000000000110600000000008418828d0000010c620a34e411,0xf00b81502e05c0b81502e05c0b81c03802406009018030060490180300600c0220743180c018030088110220740e80c0180300881102204408aca5920a80600c01804408811022044098130040080100200e01c00000000000038070000000000000000003807008000000000000000000059001c020040040000000000000000000000b1c020000080000000000000000000000000002c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086a000000000000000000000000000000000000085f083307f100000000000000000000000007db07af076d071506a70618000000000000060d05ec05aa055204e4045503bb030b0250,6⟩,
  ⟨[17,9],0x100000000000000110500000000004418828c0000000851ca30e3d0,0x3c58ab100a81702e0540b81702e07004ac3012030062c20120300600c018b040e80c01803006011022b000e8630180300601102204408abf57c0a80600c018044088110220440980200401c010000000000380700000000000000af40380700000000000000000002bc00e0100200000000000000000000002bb00e010000020000000000000000000000000ae8000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc00000000000000000000000000000000000007f107c5078e00000000000000000000000007830757071506bd064f05cb000000000000000005b5057e053104c3043f03a503000250,7⟩,
  ⟨[17,10],0x8500000000000314724c00000004318828d3d2,0x1502eae40a81702e05c250090181242480c018030248490c60300600c0221240e863018030060110220455c01d03a0300600c0180440881102204401002000000038020000000000000e01c000000000000000000e01c00000000000000000000015b8070080000000000000000000000000002b60080000000000000000000000000000000000015a800000000000000000000000000000000000000000000000691065a00000000000000000000000000000639060205b5055204ce000000000000000004c304a204600408039a030b026601a0,8⟩,
  ⟨[17,11],0x314724b34f,0x1c0100000e0080000000001c010000000000000000e01c000000000000000000001c02000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,9⟩,
  ⟨[17,12],0x214724b34f,0x380000601c0100000000c038020000000000000601c010000000000000000000c03802000000000000000000000000e00800000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,10⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,13],0x10620a30f,0xc0380200000c03802000000000030060080000000000000003004008000000000000000000001c010000000000000000000000000000010000000000000000000000000000000000000000291024f01f7018901050060,11⟩,
  ⟨[17,14],0xc51c930f,0xad00180256600c01000000ac80180200000000000562008010000000000000000001c020020000000000000000000000000000020000000000000000000000000000000000000270023901ec018901050060,12⟩,
  ⟨[17,15],0x51c92ce,0x1582af006008002ae55a00c01000000001562ab0040080000000000000004008008000000000000000000000000000000000000000000000000000000000000021301c6016300ea0050,13⟩,
  ⟨[17,16],0x41882ce,0xaa954803004aa153803004000002a654a008010000000000000700800800000000000000000000015200000000000000000000000000000000000001fd01bb016300ea0050,14⟩,
  ⟨[17,17],0x118828d,0x12a354400c01802000a85500030040080000000000c03802000000000000000000000400000000000000000000000000000000001e701a5014d00df0050,15⟩,
  ⟨[18,6],0xc51c92cd3d1,0x4008010020000000000000800800000000000000040080000000000000000000008010010000000000000000000000004008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cf0398034b02e8026f01e0013b0080,4⟩,
  ⟨[18,7],0x8418828c390,0x400800000000000010000000000000000800000000000000000000080080000000000000000000000020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003820356031402bc024e01ca01300080,5⟩,
  ⟨[18,8],0x418828c390,0x100000000003800000000000000080000000000000000000008008000000000000000000000002004000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,6⟩,
  ⟨[18,9],0x314724b34f,0x4000000000000080000000000000000008000000000000000000000001001000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,7⟩,
  ⟨[18,10],0x314724b34f,0x1c010000040080000000001c010000000000000000e008000000000000000000001002000000000000000000000000000801000000000000000000000000000000001000000000000000000000000000000000000000030402cd0280021d01a401150070,8⟩,
  ⟨[18,11],0x214724b34f,0x380000e0080100000001c010020000000000000e01c010000000000000000001c02002000000000000000000000000e01002000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,9⟩,
  ⟨[18,12],0x10620a30e,0x1802000000038020040000000000e008010000000000000000e0080100000000000000000000020040000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,10⟩,
  ⟨[18,13],0xc51c930f,0xc010000060080100000000c0100200000000000006008010000000000000000001c020020000000000000000000000000a7c000000000000000000000000000000000000000270023901ec018901050060,11⟩,
  ⟨[18,14],0xc51c92cd,0x53c00c0129d0060080100053800c010020000000029b0060080100000000000000008010010000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,12⟩,
  ⟨[18,15],0x41882ce,0xa6801802004a640180200400000298006008010000000000000700801001000000000000000000000200000000000000000000000000000000000001fd01bb016300ea0050,13⟩,
  ⟨[18,16],0x118828d,0x129752c00c01002000a554a0030040080000000001c01000000000000000000000000400000000000000000000000000000000001e701a5014d00df0050,14⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,17],0x114728d,0x4a4d4900300400948a9000600801000000a3c01802000000000000000000000400800000000000000000000000000000001d1019a014d00df0050,15⟩,
  ⟨[18,18],0x110728d,0xd4728d0060094628b51400c01002000a2544007004000000000000000028700801000000000000000000000000000001c6019a014d00df0050,16⟩,
  ⟨[19,5],0xc51c92cd3d1,0x4008010020000000000000800800000000000000040080000000000000000000008010020000000000000000000000004008010010000000000000000000000000002010020040000000000000000000000000000000000000000000000000000000000000000000000000000003cf0398034b02e8026f01e0013b0080,3⟩,
  ⟨[19,6],0x418828c390,0x1000000000000000080000000000000000000008008000000000000000000000002004004000000000000000000000000000804008000000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,4⟩,
  ⟨[19,7],0x418828c390,0x1000000000000000080000000000000000000008008000000000000000000000003804004000000000000000000000000000001008000000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,5⟩,
  ⟨[19,8],0x314724b34f,0x8000000000000000000000001001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,6⟩,
  ⟨[19,9],0x314724b34f,0x40000000000001c0000000000000000008000000000000000000000001002000000000000000000000000000e00001000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,7⟩,
  ⟨[19,10],0x14724b34f,0xe0080000000001c010000000000000000e01c000000000000000000001c020000000000000000000000000008010000000000000000000000000000000a180000000000000000000000000000000000000002bd0270020d019401050060,8⟩,
  ⟨[19,11],0x10620a30e,0x3802000000038020000000000000e008000000000000000000e0100000000000000000000000020040000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,9⟩,
  ⟨[19,12],0x10620a30e,0x1807000000018070040000000000601c01000000000000000060080100000000000000000000038040000000000000000000000000000020000000000000000000000000000000000000286024401ec017e00fa0060,10⟩,
  ⟨[19,13],0xc51c92cd,0x601c0000300e0080000000600c0100000000000003004008000000000000000000e008000000000000000000000000004000000000000000000000000000000000024f021801cb016800ef0060,11⟩,
  ⟨[19,14],0x51c92cd,0x28550800c01000506a080180200000000281500008010000000000000000e010010000000000000000000000004000000000000000000000000000000000020801bb015800df0050,12⟩,
  ⟨[19,15],0x418828c,0x4fe9f8018024fa9f0018020000013da7a0040080000000000002004004000000000000000000000800000000000000000000000000000001dc019a014200d40050,13⟩,
  ⟨[19,16],0x114728d,0x69e53c0030040013ba760040080000000001c02002000000000000000000027500000000000000000000000000000000001d1019a014d00df0050,14⟩,
  ⟨[19,17],0x114728d,0x69d13980300600939271006008010000009c001807004000000000000000000400800000000000000000000000000000001d1019a014d00df0050,15⟩,
  ⟨[19,18],0xc624c,0x1378030069b9368030040080026c00601c00000000000000000080100000000000000000000000000000169012700c40040,16⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,19],0x8620b,0x9ac01a6a4d29a00180200499d33003004000000000000100000000000000000000000000000153011100b90040,17⟩,
  ⟨[20,5],0x418828c390,0x1000000000000000080000000000000000000008010000000000000000000000002004004000000000000000000000000002004008000000000000000000000000000000000000020040000000000000000000000000000000000346030402ac023e01ba01200070,3⟩,
  ⟨[20,6],0x418828c390,0x1000000000000000080000000000000000000008010000000000000000000000002004004000000000000000000000000002004008000000000000000000000000000000000000000040000000000000000000000000000000000346030402ac023e01ba01200070,4⟩,
  ⟨[20,7],0x314724b34f,0x8000000000000000000000001001000000000000000000000000000801000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,5⟩,
  ⟨[20,8],0x14724b34f,0x400000000000010000000000000000000800000000000000000000000100100000000000000000000000000080100000000000000000000000000000000100000000000000000000000000000000000000002bd0270020d019401050060,6⟩,
  ⟨[20,9],0x14724b34f,0xe0000000000001c0100000000000000008008000000000000000000001c02000000000000000000000000000e0100100000000000000000000000000000000200000000000000000000000000000000000002bd0270020d019401050060,7⟩,
  ⟨[20,10],0x10620a30e,0x3802000000010020000000000000e00800000000000000000080080000000000000000000000020040000000000000000000000000000000040000000000000000000000000000000000286024401ec017e00fa0060,8⟩,
  ⟨[20,11],0x10620a30e,0x3807000000038020040000000000e008010000000000000000e0100100000000000000000000038040040000000000000000000000000000000080000000000000000000000000000000286024401ec017e00fa0060,9⟩,
  ⟨[20,12],0x51c92cd,0x70040000000000e00801000000000000070040080000000000000000008000000000000000000000000000000000000000000000000000000000000000020801bb015800df0050,10⟩,
  ⟨[20,13],0x51c92cd,0x265006008000004c800c0100200000000263006008010000000000000000e008000000000000000000000000004000000000000000000000000000000000020801bb015800df0050,11⟩,
  ⟨[20,14],0x418828c,0x4c400c010024c200c01002000001300030040080000000000002002000000000000000000000000000000000000000000000000000000001dc019a014200d40050,12⟩,
  ⟨[20,15],0x114728d,0x497c018020040012f0030040080000000001c02002000000000000000000000400800000000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[20,16],0xa,0x10,14⟩,
  ⟨[20,17],0x9,0x10,15⟩,
  ⟨[20,18],0x9,0x10,16⟩,
  ⟨[20,19],0x9,0x10,17⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,20],0x8,0x10,18⟩,
  ⟨[21,5],0x418828c390,0x1000000000000000080000000000000000000008010000000000000000000000002004004000000000000000000000000002004008000000000000000000000000000000000010020040000000000000000000000000000000000346030402ac023e01ba01200070,3⟩,
  ⟨[21,6],0x14724b34f,0x800000000000000000000000100100000000000000000000000000080100000000000000000000000000000000000200400000000000000000000000000000000002bd0270020d019401050060,4⟩,
  ⟨[21,7],0x14724b34f,0x800000000000000000000000100100000000000000000000000000080100000000000000000000000000000000000000400000000000000000000000000000000002bd0270020d019401050060,5⟩,
  ⟨[21,8],0x14724b34f,0x4000000000000100000000000000000008000000000000000000000001002000000000000000000000000000e0100000000000000000000000000000000100000000000000000000000000000000000000002bd0270020d019401050060,6⟩,
  ⟨[21,9],0x10620a30e,0x10000000000000000800000000000000000000080000000000000000000000000020020000000000000000000000000000020000000000000000000000000000000000000286024401ec017e00fa0060,7⟩,
  ⟨[21,10],0x51c92cd,0x20000000000000400000000000000000020000000000000000000000008000000000000000000000000000004000000000000000000000000000000000020801bb015800df0050,8⟩,
  ⟨[21,11],0x51c92cd,0x70040000000000400800000000000000070040000000000000000000008008000000000000000000000000004008000000000000000000000000000000020801bb015800df0050,9⟩,
  ⟨[21,12],0xb,0x10,10⟩,
  ⟨[21,13],0xa,0x10,11⟩,
  ⟨[21,14],0xa,0x10,12⟩,
  ⟨[21,15],0xa,0x10,13⟩,
  ⟨[21,16],0x9,0x10,14⟩,
  ⟨[21,17],0x9,0x10,15⟩,
  ⟨[21,18],0x9,0x10,16⟩,
  ⟨[21,19],0x8,0x10,17⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,20],0x8,0x10,18⟩,
  ⟨[21,21],0x8,0x10,19⟩,
  ⟨[22,5],0x14724b34f,0x800000000000000000000000100200000000000000000000000000080100000000000000000000000000000000100200400000000000000000000000000000000002bd0270020d019401050060,3⟩,
  ⟨[22,6],0x14724b34f,0x800000000000000000000000100100000000000000000000000000080100000000000000000000000000000000100200400000000000000000000000000000000002bd0270020d019401050060,4⟩,
  ⟨[22,7],0x14724b34f,0x80000000000000000008000000000000000000000001c0100000000000000000000000000080100000000000000000000000000000009740200400000000000000000000000000000000002bd0270020d019401050060,5⟩,
  ⟨[22,8],0xc,0x10,6⟩,
  ⟨[22,9],0xb,0x10,7⟩,
  ⟨[22,10],0xb,0x10,8⟩,
  ⟨[22,11],0xb,0x10,9⟩,
  ⟨[22,12],0xa,0x10,10⟩,
  ⟨[22,13],0xa,0x10,11⟩,
  ⟨[22,14],0xa,0x10,12⟩,
  ⟨[22,15],0x9,0x10,13⟩,
  ⟨[22,16],0x9,0x10,14⟩,
  ⟨[22,17],0x9,0x10,15⟩,
  ⟨[22,18],0x8,0x10,16⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,19],0x8,0x10,17⟩,
  ⟨[22,20],0x8,0x10,18⟩,
  ⟨[22,21],0x8,0x10,19⟩,
  ⟨[22,22],0x7,0x10,20⟩,
  ⟨[23,5],0xc,0x10,3⟩,
  ⟨[23,6],0xc,0x10,4⟩,
  ⟨[23,7],0xc,0x10,5⟩,
  ⟨[23,8],0xb,0x10,6⟩,
  ⟨[23,9],0xb,0x10,7⟩,
  ⟨[23,10],0xb,0x10,8⟩,
  ⟨[23,11],0xa,0x10,9⟩,
  ⟨[23,12],0xa,0x10,10⟩,
  ⟨[23,13],0xa,0x10,11⟩,
  ⟨[23,14],0x9,0x10,12⟩,
  ⟨[23,15],0x9,0x10,13⟩,
  ⟨[23,16],0x9,0x10,14⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,17],0x8,0x10,15⟩,
  ⟨[23,18],0x8,0x10,16⟩,
  ⟨[23,19],0x8,0x10,17⟩,
  ⟨[23,20],0x8,0x10,18⟩,
  ⟨[23,21],0x7,0x10,19⟩,
  ⟨[23,22],0x7,0x10,20⟩,
  ⟨[23,23],0x7,0x10,21⟩,
  ⟨[24,4],0xc,0x10,2⟩,
  ⟨[24,5],0xc,0x10,3⟩,
  ⟨[24,6],0xc,0x10,4⟩,
  ⟨[24,7],0xb,0x10,5⟩,
  ⟨[24,8],0xb,0x10,6⟩,
  ⟨[24,9],0xb,0x10,7⟩,
  ⟨[24,10],0xa,0x10,8⟩,
  ⟨[24,11],0xa,0x10,9⟩,
  ⟨[24,12],0xa,0x10,10⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,13],0x9,0x10,11⟩,
  ⟨[24,14],0x9,0x10,12⟩,
  ⟨[24,15],0x9,0x10,13⟩,
  ⟨[24,16],0x8,0x10,14⟩,
  ⟨[24,17],0x8,0x10,15⟩,
  ⟨[24,18],0x8,0x10,16⟩,
  ⟨[24,19],0x8,0x10,17⟩,
  ⟨[24,20],0x7,0x10,18⟩,
  ⟨[24,21],0x7,0x10,19⟩,
  ⟨[24,22],0x7,0x10,20⟩,
  ⟨[24,23],0x7,0x10,21⟩,
  ⟨[25,4],0xc,0x10,2⟩,
  ⟨[25,5],0xc,0x10,3⟩,
  ⟨[25,6],0xb,0x10,4⟩,
  ⟨[25,7],0xb,0x10,5⟩,
  ⟨[25,8],0xb,0x10,6⟩]
def gateData13 : Array RowGate := #[
  ⟨[25,9],0xa,0x10,7⟩,
  ⟨[25,10],0xa,0x10,8⟩,
  ⟨[25,11],0xa,0x10,9⟩,
  ⟨[25,12],0x9,0x10,10⟩,
  ⟨[25,13],0x9,0x10,11⟩,
  ⟨[25,14],0x9,0x10,12⟩,
  ⟨[25,15],0x8,0x10,13⟩,
  ⟨[25,16],0x8,0x10,14⟩,
  ⟨[25,17],0x8,0x10,15⟩,
  ⟨[25,18],0x8,0x10,16⟩,
  ⟨[25,19],0x7,0x10,17⟩,
  ⟨[25,20],0x7,0x10,18⟩,
  ⟨[26,4],0xc,0x10,2⟩,
  ⟨[26,5],0xb,0x10,3⟩,
  ⟨[26,6],0xb,0x10,4⟩,
  ⟨[26,7],0xb,0x10,5⟩]
def gateData14 : Array RowGate := #[
  ⟨[26,8],0xa,0x10,6⟩,
  ⟨[26,9],0xa,0x10,7⟩,
  ⟨[26,10],0xa,0x10,8⟩,
  ⟨[26,11],0x9,0x10,9⟩,
  ⟨[26,12],0x9,0x10,10⟩,
  ⟨[26,13],0x9,0x10,11⟩,
  ⟨[26,14],0x8,0x10,12⟩,
  ⟨[26,15],0x8,0x10,13⟩,
  ⟨[26,16],0x8,0x10,14⟩,
  ⟨[26,17],0x8,0x10,15⟩,
  ⟨[27,4],0xb,0x10,2⟩,
  ⟨[27,5],0xb,0x10,3⟩,
  ⟨[27,6],0xb,0x10,4⟩,
  ⟨[27,7],0xa,0x10,5⟩,
  ⟨[27,8],0xa,0x10,6⟩,
  ⟨[27,9],0xa,0x10,7⟩]
def gateData15 : Array RowGate := #[
  ⟨[27,10],0x9,0x10,8⟩,
  ⟨[27,11],0x9,0x10,9⟩,
  ⟨[27,12],0x9,0x10,10⟩,
  ⟨[27,13],0x8,0x10,11⟩,
  ⟨[27,14],0x8,0x10,12⟩,
  ⟨[28,4],0xb,0x10,2⟩,
  ⟨[28,5],0xb,0x10,3⟩,
  ⟨[28,6],0xa,0x10,4⟩,
  ⟨[28,7],0xa,0x10,5⟩,
  ⟨[28,8],0xa,0x10,6⟩,
  ⟨[28,9],0x9,0x10,7⟩,
  ⟨[28,10],0x9,0x10,8⟩,
  ⟨[28,11],0x9,0x10,9⟩,
  ⟨[29,4],0xb,0x10,2⟩,
  ⟨[29,5],0xa,0x10,3⟩,
  ⟨[29,6],0xa,0x10,4⟩]
def gateData16 : Array RowGate := #[
  ⟨[29,7],0xa,0x10,5⟩,
  ⟨[29,8],0x9,0x10,6⟩,
  ⟨[30,4],0xa,0x10,2⟩,
  ⟨[30,5],0xa,0x10,3⟩,
  ⟨[10,10,10],0x214724c391,0x180200600c0380200400c0180700400801002006008010020000000000000000c01002004000000000000000000000001c0100000000000000000000000000000000025c00000000000000000000000000000000000000000000033002f902ac024901c5012b0070,30⟩,
  ⟨[11,10,10],0x110624b390,0x200601c0100200601c010020040092d803006008010000000000000300600801000000000000000000012d00200000800000000000000000000000000000000000000000000000000000000000000000000000030402d80296023301ba01200070,30⟩,
  ⟨[11,11,9],0x210724c390,0x6008018070040092c8030040080100200400c01802004008000000000012c00300400801000000000000000000012b80200000000000000000000000000000000000000000000000000000000000000000000000000000031a02ee02a1023e01ba01200070,31⟩,
  ⟨[11,11,10],0xc620b350,0x30060092b0030040080100200600c01002004008000004aa00c0180200400000000000000002540040000100000000000000000000000004a60000000000000000000000000000000000000000002b202700218019f01100060,32⟩,
  ⟨[11,11,11],0xc520a34f,0x129003006944018030040092800300600c010020040012780300e008010000000000000049c008010000040000000000000000000000000000000000000000000000000000000000000000291025a0202019401050060,33⟩,
  ⟨[12,10,10],0x110620b350,0xc018030040080180300e0080100200600c010020000000000000600c01002000000000000000000000700400800000000000000000000000000049a0100000000000000000000000000000000000000002ee02c20280022801af01200070,30⟩,
  ⟨[12,11,9],0x210624b390,0x180300600c010020060080380200400801803004008010000000000000300400801000000000000000000012600300400000000000000000000000000000049600000000000000000000000000000000000000000030402d80296023301ba01200070,31⟩,
  ⟨[12,11,10],0xc520a34f,0x180300600c01007004008018030040080100200000001803004008000000000000000049401c010020000000000000000000000000924020000000000000000000000000000000000000291025a0202019401050060,32⟩,
  ⟨[12,11,11],0x851ca34f,0x600d2400300600c0100300600c0100200400123803006008010000000000000048c00c038020040000000000000000000000000020000000000000000000000000000000000000286024f0202019401050060,33⟩,
  ⟨[12,12,8],0x210724b390,0xc01803006008010030060080100200400001803004008010000000000000300400801000000000000000000012280200400000000000000000000000000000000800000000000000000000000000000000000000000030f02e30296023301ba01200070,34⟩,
  ⟨[12,12,9],0x10c620b350,0x180300600c0180300401c0100200600c010020040080000048800c0100200400000000000000002430060080000000000000000000000000000d00100000000000000000000000000000000000000002e302c20280022801af01200070,35⟩,
  ⟨[12,12,10],0x851c930f,0x180300600c0180300400c0180300400801000006008010020000000000000000c0380200000000000000000000000001a0020000000000000000000000000000000000000270023901ec018901050060,36⟩]
def gateData17 : Array RowGate := #[
  ⟨[12,12,11],0x841c930e,0x48400d2080300600d2000300600c010020048fc01803004008000000000011f00300e008000000000000000000000000004000000000000000000000000000000000025a022e01e1017e00fa0060,37⟩,
  ⟨[12,12,12],0x31882cd,0x23d00600d1e23b00600c0100247400c018020040000000047200c03802000000000000000000000000000000000000000000000000000000001f201b0015800df0050,38⟩,
  ⟨[13,10,10],0xc520a34f,0x180200400c038020040091c003006008010000000000180300e008010000000000000046e0080100000400000000000000000000001fc000000000000000000000000000000000000000291025a0202019401050060,30⟩,
  ⟨[13,11,9],0x10c520b350,0x30060080100300e0080100200600c010020040000000046c0080180200400800000000000002350040000000000000000000000000000004680000000000000000000000000000000000000000002d802b70280022801af01200070,31⟩,
  ⟨[13,11,10],0x851ca30f,0xc01a3300601c0100200600c010020040000023200600c01002000000000000008c40100200000000000000000000000008c038800000000000000000000000000000000000027b024401f7018901050060,32⟩,
  ⟨[13,11,11],0x841c930f,0x22f0068b8018030048b4018030060080100245800c03807004000000000008ac0180200400001000000000000000001fc388000000000000000000000000000000000000265023901ec018901050060,33⟩,
  ⟨[13,12,8],0x10c624b350,0xc0180200400c018020040080122a00600c01002004000000004520080180200400000000000000000020040000000000000000000000000000000d00000000000000000000000000000000000000000002ee02cd028b022801af01200070,34⟩,
  ⟨[13,12,9],0x8520a34f,0x300600c01807004009140030060080100200000113802006008010000000000000044c8940100000000000000000000000000001a0000000000000000000000000000000000000000291025a0202019401050060,35⟩,
  ⟨[13,12,10],0x441c930e,0xc018030060091200300600c0100200488c010070040080000000000111003004000000000000000000000000034000000000000000000000000000000000000025a022e01e1017e00fa0060,36⟩,
  ⟨[13,12,11],0x431492cd,0x110a2000600c018030060080121f43c00c038020040000000043a01c0100000000000000000000000040000000000000000000000000000000000223020201cb016800ef0060,37⟩,
  ⟨[13,12,12],0x214828d,0x180343800c0180300486c0180300e0080100000000c03802000000000000000000000400000000000000000000000000000000001dc01a5014d00df0050,38⟩,
  ⟨[13,13,8],0xc520a34f,0x180300400c018020040090d003006008010020000010c80200400801000000000000004300080100000000000000000000000000001c4000000000000000000000000000000000000000291025a0202019401050060,39⟩,
  ⟨[13,13,9],0x851c930f,0x180342e00c01807004858018030040080100042a00801002004000000000008500100200000000000000000000000001fc388000000000000000000000000000000000000270023901ec018901050060,40⟩,
  ⟨[13,13,10],0x31482cd,0x600c0180300600c01002426008038020040000000042400801000000000000000000000006800000000000000000000000000000000001e701b0015800df0050,41⟩,
  ⟨[13,13,11],0x31482cd,0x42200c0180300600c0180342000c018070040080000041e00c01002000000000000000000000400000000000000000000000000000000001e701b0015800df0050,42⟩,
  ⟨[13,13,12],0x214728d,0x20e0068350600300600d05a0a00600c0100200082401807004000000000000000000400800000000000000000000000000000001d1019a014d00df0050,43⟩]
def gateData18 : Array RowGate := #[
  ⟨[13,13,13],0x110728d,0x82103a0600600d02a0440600c018020048090080300e008000000000000020000801000000000000000000000000000001c6019a014d00df0050,44⟩,
  ⟨[14,10,10],0xc51ca2ce,0x180300600c01803004008018030040080000000000c0180700400800000000000000040040080000000000000000000000020000000000000000000000000000000000000265022e01e1017300fa0060,30⟩,
  ⟨[14,11,9],0x10c520a2cd,0xc0180300600c01803004008018030040080100000000001803004008010000000000000000400800000000000000000000000000000000000000000000000000000000000002960275023e01e6017800ff0070,31⟩,
  ⟨[14,11,10],0x841c930e,0x600c01803006008018030040080100000000c0180200400000000000000ff8070080080000000000000000000000ff004000000000000000000000000000000000025a022e01e1017e00fa0060,32⟩,
  ⟨[14,11,11],0x4418928d,0xcfe80300600c01803006008010023f800c018070040000000000001c020020040000000000000000000008000000000000000000000000000000022e020201c0015d00ef0060,33⟩,
  ⟨[14,12,8],0x10c520a2cd,0xc0180300400c01002004008018030040080100000000001803004008000000000000000000400000000000000000000000000000000000000000000000000000000000000002960275023e01e6017800ff0070,34⟩,
  ⟨[14,12,9],0x851ca2ce,0x300600c0180300600801803004008010000007ec0180300400800000000000000030040080000000000000000000000000000000000000000000000000000000000000265022e01e1017300fa0060,35⟩,
  ⟨[14,12,10],0x4418928d,0xc0180300600c01803006008010023f400c018020040000000000001c010020000000000000000000000008000000000000000000000000000000022e020201c0015d00ef0060,36⟩,
  ⟨[14,12,11],0x431482cd,0x1f93f000c0180300600c010023ee00c01802004000000003ec00c038020040000000000000000004000010000000000000000000000000000021801f701c0016800ef0060,37⟩,
  ⟨[14,12,12],0x214728d,0x1f50067d0f9803006008f9003006008010000007c401807004000000000000000009800000000000000000000000000000000001d1019a014d00df0050,38⟩,
  ⟨[14,13,8],0x851ca2ce,0x300600c0180200400801803004008010000007c00180200400800000000000000070040000000000000000000000000000000000000000000000000000000000000000265022e01e1017300fa0060,39⟩,
  ⟨[14,13,9],0x8418928c,0xc0180300600c01803006008010020007bc0180200400800000000000038020000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,40⟩,
  ⟨[14,13,10],0x31482cd,0x600c0180300600c010023dc00c01802004000000003da00c0380200400000000000000001ec00000000000000000000000000000000001e701b0015800df0050,41⟩,
  ⟨[14,13,11],0x314828d,0x7acf50033d200c018030067a0f38030060080100000079801807004000000000000000000400000000000000000000000000000000001dc01a5014d00df0050,42⟩,
  ⟨[14,13,12],0x210620b,0x7944b9e43c600c019e23c200c0100200000c0200200000000000000000000000000000000000000000000018f0163012100c90050,43⟩,
  ⟨[14,13,13],0x10620b,0x1e03be778019dd3b876c0180200476803804004000000000000100000000000000000000000000000153011100b90040,44⟩]
def gateData19 : Array RowGate := #[
  ⟨[14,14,7],0x851ca2ce,0x300600c018020040080180300400801000000764ec00300400800000000000000020040000000000000000000000000000000000000000000000000000000000000000265022e01e1017300fa0060,45⟩,
  ⟨[14,14,8],0x8418928c,0xc01803006008010030060080100200075c0180200400800000000000010000000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,46⟩,
  ⟨[14,14,9],0x431482cd,0x300600c01003006008010023ac00c01002000000000003aa00c010020000000000000000000000000000000000000000000000000000000021801f701c0016800ef0060,47⟩,
  ⟨[14,14,10],0x214728d,0x300675001803006008e98030060080000000074803804004000000000000000009800000000000000000000000000000000001d1019a014d00df0050,48⟩,
  ⟨[14,14,11],0x214728d,0x1d112e740e780300600ce71cd00601c010000007300180400800800000000000001cb00800000000000000000000000000000001d1019a014d00df0050,49⟩,
  ⟨[14,14,12],0xc520b,0x728e480339071c0180200471803804004000000000000100000000000000000000000000000148011100b90040,50⟩,
  ⟨[14,14,13],0xc520b,0x714e20033867080180300400c03804008000000000000100200000000000000000000000000148011100b90040,51⟩,
  ⟨[14,14,14],0x4520a,0x382700df9be37a6f0dd80300e01001000000000020040000000000000000000000013d010600ae0040,52⟩,
  ⟨[15,10,10],0x841c930e,0x600c01803004008dd0030060080100000000c0180700400000000000000dc8070040100100000000000000000000dc000000000000000000000000000000000000025a022e01e1017e00fa0060,30⟩,
  ⟨[15,11,9],0x8418a2ce,0xc018030060080100300e008010000006dc0180300400800000000000000020040000000000000000000000000db000000000000000000000000000000000000024f022301e1017300fa0060,31⟩,
  ⟨[15,11,10],0x418828c,0x36a00c0180200600c03802004000018030040080000000000003802000000000000000000000000000000000000000000000000000000001dc019a014200d40050,32⟩,
  ⟨[15,11,11],0x314724c,0x36800c019b300600c0100200601c0100200000000004004010000000000000000000800000000000000000000000000000001bb0184013700d40050,33⟩,
  ⟨[15,12,8],0x851ca2ce,0x300400c0180200400801803004008010000006c80180300400800000000000000020000000000000000000000000000000000000000000000000000000000000000000265022e01e1017300fa0060,34⟩,
  ⟨[15,12,9],0x418828c,0x600c0180200600c03802004000018030040080000000000001002000000000000000000000000000000000000000000000000000000001dc019a014200d40050,35⟩,
  ⟨[15,12,10],0x314724c,0x36200c019b000600c0100200601c0100200000000002004000000000000000000000800000000000000000000000000000001bb0184013700d40050,36⟩,
  ⟨[15,12,11],0x14724c,0x1af35c00c0180235a00c038020040000000700400800000000000000000080100000000000000000000000000000174012700c40040,37⟩]
def gateData20 : Array RowGate := #[
  ⟨[15,12,12],0x10620b,0x1ac00600c0180300601c0100200001c01000000000000000000100000000000000000000000000000153011100b90040,38⟩,
  ⟨[15,13,8],0x8418828c,0x180300600c0100200600c010020040000100300400800000000000010000000000000000000000000000000000000000000000000000000000021801ec01aa015200e40060,39⟩,
  ⟨[15,13,9],0x418828c,0x35600c0180335400c01807004008d480200e0080000000000001802000000000000000000000000000000000000000000000000000000001dc019a014200d40050,40⟩,
  ⟨[15,13,10],0x14724c,0x1a834e00c0180234c00c0380200000000007004008000000000000000034a0000000000000000000000000000000174012700c40040,41⟩,
  ⟨[15,13,11],0x210620b,0x6900180300600c0180300601c0100000001c0100000000000000000010000000000000000000000000000018f0163012100c90050,42⟩,
  ⟨[15,13,12],0x10620b,0x1a334400c019a134000c0180200400c03802000000000000000100200000000000000000000000000153011100b90040,43⟩,
  ⟨[15,13,13],0xc520b,0x67ccf00333a6700180300466c01807004000000000000100200400000000000000000000000148011100b90040,44⟩,
  ⟨[15,14,7],0x8418828c,0xcd00300600c0100200600c01002004000cc80300400800000000000010000000000000000000000000000000000000000000000000000000000021801ec01aa015200e40060,45⟩,
  ⟨[15,14,8],0x418828c,0x33000c0180232e00c01802004008cb00200e0080000000000001000000000000000000000000000000000000000000000000000000000001dc019a014200d40050,46⟩,
  ⟨[15,14,9],0x314724b,0x6540180332800c0180200464c0100700000000000004008000000000000000000000000000000000000000000000000001b00179012c00c90050,47⟩,
  ⟨[15,14,10],0x210620b,0xc0180300600c0180300601c000000000100100000000000000000010000000000000000000000000000018f0163012100c90050,48⟩,
  ⟨[15,14,11],0x10620b,0x19200600c0199100600c0380000001c02002000000000000000100200000000000000000000000000153011100b90040,49⟩,
  ⟨[15,14,12],0xc520b,0x640c780331c6340180300463001807004000000000000100200400000000000000000000000148011100b90040,50⟩,
  ⟨[15,14,13],0x451ca,0x258c598a12a00c0180300e01000000000000020040080000000000000000000013200fb00ae0040,51⟩,
  ⟨[15,14,14],0x441ca,0x4a18931061cc318500601001000000000020040080000000000000000000012700fb00ae0040,52⟩,
  ⟨[15,15,7],0x418828c,0x30800c0180230600c01802004008c11810060080100000000001000000000000000000000000000000000000000000000000000000000001dc019a014200d40050,53⟩]
def gateData21 : Array RowGate := #[
  ⟨[15,15,8],0x314724b,0x600018032fe00c018020045f80100700000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,54⟩,
  ⟨[15,15,9],0x210620b,0xc0180300600c01003004008000000000080100000000000000000000000000000000000000000000000018f0163012100c90050,55⟩,
  ⟨[15,15,10],0x10620b,0x17d00600c0197c00600c0100000001c01000000000000000000100200000000000000000000000000153011100b90040,56⟩,
  ⟨[15,15,11],0xc520b,0x5ecbd0032f200c0180700000c03804000000000000000000200000000000000000000000000148011100b90040,57⟩,
  ⟨[15,15,12],0x451ca,0x258bc17712a00c0180300e00800000000000000040000000000000000000000013200fb00ae0040,58⟩,
  ⟨[15,15,13],0x441ca,0x4a1762ea5d0b997200601001000000000020040080000000000000000000012700fb00ae0040,59⟩,
  ⟨[15,15,14],0x418a,0x2e25c0b796e2da01c02002000000b6004000000000000000000000000e0009e0030,60⟩,
  ⟨[15,15,15],0x3189,0xb596a2d25a00180700800000004008000000000000000000000d500930030,61⟩,
  ⟨[16,10,10],0x418828c,0x600c0180200600c01002000000018070040000000000000002004004000000000000000000000800000000000000000000000000000001dc019a014200d40050,30⟩,
  ⟨[16,11,9],0x418828c,0x600c0180200601c01002000000018020040000000000000003802000000000000000000000000000000000000000000000000000000001dc019a014200d40050,31⟩,
  ⟨[16,11,10],0x314724c,0x600c01803006008010000060080100000000000004004000000000000000000000001000000000000000000000000000001bb0184013700d40050,32⟩,
  ⟨[16,11,11],0x314724b,0x59c018032cc00c0180200400c018020040000000000e010020000000000000000000000000000000000000000000000001b00179012c00c90050,33⟩,
  ⟨[16,12,8],0x418828c,0x60080100200600801002000000018020040000000000000003802000000000000000000000000000000000000000000000000000000001dc019a014200d40050,34⟩,
  ⟨[16,12,9],0x418828c,0x600c0180300600c01802004000018030040080000000000001807004000000000000000000000000000000000000000000000000000001dc019a014200d40050,35⟩,
  ⟨[16,12,10],0x314724b,0x594018032c800c0180200400c018020040000000000e010010000000000000000000000000000000000000000000000001b00179012c00c90050,36⟩,
  ⟨[16,12,11],0x10620b,0x16300600c010030060080100000001c02000000000000000000100000000000000000000000000000153011100b90040,37⟩]
def gateData22 : Array RowGate := #[
  ⟨[16,12,12],0x10620b,0x1622c200c0196000601c0100200000c02002000000000000000100000000000000000000000000000153011100b90040,38⟩,
  ⟨[16,13,8],0x418828c,0x600c0100200600c01002004000018030040080000000000003802000000000000000000000000000000000000000000000000000000001dc019a014200d40050,39⟩,
  ⟨[16,13,9],0x314724b,0xc0180300600c0180200400c018020000000000000e008000000000000000000000000000000000000000000000000001b00179012c00c90050,40⟩,
  ⟨[16,13,10],0x10620b,0x15f00600c010030060080000000001c02000000000000000000000000000000000000000000000000153011100b90040,41⟩,
  ⟨[16,13,11],0x210620a,0xaf08f2ba570ad8032b400c03802000000018040040000000000000000000000000000000000000000001840158011600be0050,42⟩,
  ⟨[16,13,12],0xc51ca,0x1592b055cab1550060080100700800800000000000020000000000000000000000000013200fb00ae0040,43⟩,
  ⟨[16,13,13],0xc51c9,0x2a854c019522a200c0180200601c02000000000000040000000000000000000000012700f000a30040,44⟩,
  ⟨[16,14,7],0x418828c,0x600c0100200600c01002004000a80030040080000000000003802000000000000000000000000000000000000000000000000000000001dc019a014200d40050,45⟩,
  ⟨[16,14,8],0x314724b,0xc0180200600c0100200400c0180200000000000000008000000000000000000000000000000000000000000000000001b00179012c00c90050,46⟩,
  ⟨[16,14,9],0x10620b,0x3006008010030060080000000001c01000000000000000000000000000000000000000000000000153011100b90040,47⟩,
  ⟨[16,14,10],0x10620b,0x14f29c00c0194d00601c0100000001002002000000000000000100000000000000000000000000000153011100b90040,48⟩,
  ⟨[16,14,11],0x10620a,0x29852ca514929051c0180700400003804008000000000000000200000000000000000000000000148010600ae0040,49⟩,
  ⟨[16,14,12],0x451ca,0xca314500600c0100300e01000000000000020040000000000000000000000013200fb00ae0040,50⟩,
  ⟨[16,14,13],0x441ca,0x3f14412600c0180300e01000000000000020040080000000000000000000012700fb00ae0040,51⟩,
  ⟨[16,14,14],0x441ca,0x49143284504a013f00601c01000000000020040080000000000000000000012700fb00ae0040,52⟩,
  ⟨[16,15,7],0x314724b,0xc0180200600c010020044f80180200400000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,53⟩]
def gateData23 : Array RowGate := #[
  ⟨[16,15,8],0x10620b,0x3006008010030060080000000000000000000000000000000000000000000000000000000000000153011100b90040,54⟩,
  ⟨[16,15,9],0x210620a,0x9e80327800c0180227600c01002000000010040000000000000000000000000000000000000000000001840158011600be0050,55⟩,
  ⟨[16,15,10],0xc51ca,0x13a27200c9c0030040080000200000000000000000020000000000000000000000000013200fb00ae0040,56⟩,
  ⟨[16,15,11],0xc51c9,0x26e4d80193500600c0380200e01000000000000000000000000000000000000000012700f000a30040,57⟩,
  ⟨[16,15,12],0x441ca,0x3f13412600c0180300e00800000000000020040000000000000000000000012700fb00ae0040,58⟩,
  ⟨[16,15,13],0x441ca,0x490912664c89893000601c01000000000020040080000000000000000000012700fb00ae0040,59⟩,
  ⟨[16,15,14],0x3189,0x9792e25a4b00180700400000004008000000000000000000000d500930030,60⟩,
  ⟨[16,15,15],0x2148,0x4ac4812a00601000000008010000000000000000000bf00880030,61⟩,
  ⟨[16,16,6],0x314724b,0x4a40180225000c0100200449c0180200400000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,62⟩,
  ⟨[16,16,7],0x314724b,0x4980180324a00c018020044909180300400800000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,63⟩,
  ⟨[16,16,8],0x210620a,0x9100324200c0180224000c01002000000010000000000000000000000000000000000000000000000001840158011600be0050,64⟩,
  ⟨[16,16,9],0x10620a,0x23e4780180323a470018020040008d802000000000000000000000000000000000000000000000148010600ae0040,65⟩,
  ⟨[16,16,10],0xc51c9,0x23400c0191900600c0100200e00800000000000000000000000000000000000000012700f000a30040,66⟩,
  ⟨[16,16,11],0x441ca,0x3f11800600c0100300e00000000000000020040000000000000000000000012700fb00ae0040,67⟩,
  ⟨[16,16,12],0x441ca,0x8b89122c4540191400601c00000000000020040080000000000000000000012700fb00ae0040,68⟩,
  ⟨[16,16,13],0x4189,0x44c8911122043c0180700000000004008000000000000000000000d500930030,69⟩]
def gateData24 : Array RowGate := #[
  ⟨[16,16,14],0x2148,0x4384800300800800000008010000000000000000000bf00880030,70⟩,
  ⟨[16,16,15],0x2148,0x4348610b0fa01c01000008010000000000000000000bf00880030,71⟩,
  ⟨[16,16,16],0x6,0x2000000000000000010,72⟩,
  ⟨[17,10,10],0x314724c,0x600c010030040080100000601c0000000000000004004000000000000000000000800000000000000000000000000000001bb0184013700d40050,30⟩,
  ⟨[17,11,9],0x314724c,0x600c010070040080100000401c0000000000000002000000000000000000000000000000000000000000000000000000001bb0184013700d40050,31⟩,
  ⟨[17,11,10],0x314724b,0x4280180300600c0380200400c0100200000000000008008000000000000000000001000000000000000000000000000001b00179012c00c90050,32⟩,
  ⟨[17,11,11],0x10620b,0x10900600c010030040080000000001002000000000000000000100000000000000000000000000000153011100b90040,33⟩,
  ⟨[17,12,8],0x418828c,0x600c0100200600c01002004000018020040000000000000001802000000000000000000000000000000000000000000000000000000001dc019a014200d40050,34⟩,
  ⟨[17,12,9],0x314724b,0xc0180300600c0380200400c0100200000000000006008000000000000000000000000000000000000000000000000001b00179012c00c90050,35⟩,
  ⟨[17,12,10],0x10620b,0x10800600c010030040080000000001001000000000000000000100000000000000000000000000000153011100b90040,36⟩,
  ⟨[17,12,11],0x10620a,0x20e00c0180300600c0100200000003804000000000000000000200000000000000000000000000148010600ae0040,37⟩,
  ⟨[17,12,12],0x451ca,0xc018030040080000700400000000000000020040000000000000000000000013200fb00ae0040,38⟩,
  ⟨[17,13,8],0x314724b,0xc0180200600c0100200400c0100200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,39⟩,
  ⟨[17,13,9],0x314724b,0x4180180320a00c01802004410018020000000000000e008000000000000000000000000000000000000000000000000001b00179012c00c90050,40⟩,
  ⟨[17,13,10],0x10620a,0x20600c0180300600c0100000000003804000000000000000000200000000000000000000000000148010600ae0040,41⟩,
  ⟨[17,13,11],0x10620a,0x204404800031fe00c0180200000001807004000000000000000200400000000000000000000000148010600ae0040,42⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,13,12],0xc51c9,0x1fc3f47e0fb1f400c0100200601c01000000000000040000000000000000000000012700f000a30040,43⟩,
  ⟨[17,13,13],0x441ca,0x338f91f000c010f700601000000000000020040080000000000000000000012700fb00ae0040,44⟩,
  ⟨[17,14,7],0x314724b,0xc0180200600c010020043d80100200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,45⟩,
  ⟨[17,14,8],0x314724b,0x3d4018031e800c018020043cc018020000000000000e008000000000000000000000000000000000000000000000000001b00179012c00c90050,46⟩,
  ⟨[17,14,9],0x10620a,0x600c0180200600c0100000000003802000000000000000000000000000000000000000000000148010600ae0040,47⟩,
  ⟨[17,14,10],0x10620a,0x1e43c4018031e000c0180200000003804004000000000000000200000000000000000000000000148010600ae0040,48⟩,
  ⟨[17,14,11],0xc51c9,0x1de3b8768ec00600c0100000e01000000000000000040000000000000000000000012700f000a30040,49⟩,
  ⟨[17,14,12],0x441ca,0x478eb1d400c010e900601000000000000020040080000000000000000000012700fb00ae0040,50⟩,
  ⟨[17,14,13],0x441ca,0x338e811c234018e700e01001000000000020040080000000000000000000012700fb00ae0040,51⟩,
  ⟨[17,14,14],0x7,0x10,52⟩,
  ⟨[17,15,7],0x314724b,0x398018031ca00c018020043907180200400000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,53⟩,
  ⟨[17,15,8],0x10620a,0x600c0180200600c0100000000001000000000000000000000000000000000000000000000000148010600ae0040,54⟩,
  ⟨[17,15,9],0x10620a,0x1c400c018031c200c0100200000001807000000000000000000000000000000000000000000000148010600ae0040,55⟩,
  ⟨[17,15,10],0xc51c9,0x1c037c018de0060080100000e00800000000000000040000000000000000000000012700f000a30040,56⟩,
  ⟨[17,15,11],0x441ca,0x338dd00601c0100300800800000000000020000000000000000000000000012700fb00ae0040,57⟩,
  ⟨[17,15,12],0x441ca,0x338dc11c234018db00e010010000000006d0040000000000000000000000012700fb00ae0040,58⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,15,13],0x7,0x10,59⟩,
  ⟨[17,15,14],0x7,0x10,60⟩,
  ⟨[17,15,15],0x7,0x1000000000000000000010,61⟩,
  ⟨[17,16,6],0x10620b,0xd9006008010d80040080000000000000000000000000000000000000000000000000000000000000153011100b90040,62⟩,
  ⟨[17,16,7],0x10620a,0x600c018021ae00c0100200000001000000000000000000000000000000000000000000000000148010600ae0040,63⟩,
  ⟨[17,16,8],0x10620a,0x1ac00c018031aa00c0100200000001802000000000000000000000000000000000000000000000148010600ae0040,64⟩,
  ⟨[17,16,9],0xc51c9,0x1a800c018d30060080100000600800000000000000000000000000000000000000012700f000a30040,65⟩,
  ⟨[17,16,10],0x441ca,0x690d10060080100300800800000000000020000000000000000000000000012700fb00ae0040,66⟩,
  ⟨[17,16,11],0x441ca,0x338d019e00c010ce00e00800000000000020040000000000000000000000012700fb00ae0040,67⟩,
  ⟨[17,16,12],0x7,0x10,68⟩,
  ⟨[17,16,13],0x7,0x10,69⟩,
  ⟨[17,16,14],0x7,0x1000000000000000000010,70⟩,
  ⟨[17,16,15],0x6,0x10,71⟩,
  ⟨[17,16,16],0x6,0x2000000000000000010,72⟩,
  ⟨[17,17,6],0x10620a,0x19a00c0180219832c0180300400801000000000000000000000000000000000000000000000000148010600ae0040,73⟩,
  ⟨[17,17,7],0x10620a,0x19400c018031923200180200400001802000000000000000000000000000000000000000000000148010600ae0040,74⟩]
def gateData27 : Array RowGate := #[
  ⟨[17,17,8],0xc51c9,0x18e318018c518800c0100200600800000000000000000000000000000000000000012700f000a30040,75⟩,
  ⟨[17,17,9],0xc51c9,0x186308018c11802fc0180217c00c00000000000000000000000000000000000000012700f000a30040,76⟩,
  ⟨[17,17,10],0x441ca,0x338bd17800c010bb00e008000000000005d0040000000000000000000000012700fb00ae0040,77⟩,
  ⟨[17,17,11],0x7,0x10,78⟩,
  ⟨[17,17,12],0x7,0x10,79⟩,
  ⟨[17,17,13],0x7,0x1000000000000000000010,80⟩,
  ⟨[17,17,14],0x6,0x10,81⟩,
  ⟨[17,17,15],0x6,0x2000000000000000010,82⟩,
  ⟨[17,17,16],0x6,0x2000000000000000010,83⟩,
  ⟨[17,17,17],0x6,0x2004000000000000010,84⟩,
  ⟨[18,10,10],0x314724b,0xc018030060080100200000c0380200000000000008010010000000000000000000000000000000000000000000000001b00179012c00c90050,30⟩,
  ⟨[18,11,9],0x314724b,0xc018030060080100200000c038020000000000000e008000000000000000000000000000000000000000000000000001b00179012c00c90050,31⟩,
  ⟨[18,11,10],0x10620a,0x600c010020060080100000000002002000000000000000000000000000000000000000000000148010600ae0040,32⟩,
  ⟨[18,11,11],0x10620a,0x17200c0180200600c0100200000003804004000000000000000000000000000000000000000000148010600ae0040,33⟩,
  ⟨[18,12,8],0x314724b,0xc010020060080100200000c010020000000000000e008000000000000000000000000000000000000000000000000001b00179012c00c90050,34⟩,
  ⟨[18,12,9],0x10620a,0x600c010020060080000000000003802000000000000000000000000000000000000000000000148010600ae0040,35⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,12,10],0x10620a,0x17000c0180200600c0100000000003804000000000000000000000000000000000000000000000148010600ae0040,36⟩,
  ⟨[18,12,11],0x10620a,0x16e2d80180316a00c0380200000001804000000000000000000200000000000000000000000000148010600ae0040,37⟩,
  ⟨[18,12,12],0x8,0x10,38⟩,
  ⟨[18,13,8],0x10620a,0x6008010020060080000000000000000000000000000000000000000000000000000000000000148010600ae0040,39⟩,
  ⟨[18,13,9],0x10620a,0x600c0100200600c0100000000001000000000000000000000000000000000000000000000000148010600ae0040,40⟩,
  ⟨[18,13,10],0x451ca,0xc018070040000000400000000000000000020000000000000000000000000013200fb00ae0040,41⟩,
  ⟨[18,13,11],0x8,0x10,42⟩,
  ⟨[18,13,12],0x8,0x10,43⟩,
  ⟨[18,13,13],0x7,0x10,44⟩,
  ⟨[18,14,7],0x10620a,0x6008010020060080100000000000000000000000000000000000000000000000000000000000148010600ae0040,45⟩,
  ⟨[18,14,8],0x10620a,0x600c0100200600c0100000000001000000000000000000000000000000000000000000000000148010600ae0040,46⟩,
  ⟨[18,14,9],0x10620a,0x16800c0180216600c0100200000001802000000000000000000000000000000000000000000000148010600ae0040,47⟩,
  ⟨[18,14,10],0x8,0x10,48⟩,
  ⟨[18,14,11],0x8,0x10,49⟩,
  ⟨[18,14,12],0x7,0x10,50⟩,
  ⟨[18,14,13],0x7,0x10,51⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,14,14],0x7,0x1000000000000000000010,52⟩,
  ⟨[18,15,7],0x10620a,0x600c0100216400c0100200000000000000000000000000000000000000000000000000000000148010600ae0040,53⟩,
  ⟨[18,15,8],0x10620a,0x16200c0180216000c0100200000001000000000000000000000000000000000000000000000000148010600ae0040,54⟩,
  ⟨[18,15,9],0x8,0x10,55⟩,
  ⟨[18,15,10],0x8,0x10,56⟩,
  ⟨[18,15,11],0x7,0x10,57⟩,
  ⟨[18,15,12],0x7,0x10,58⟩,
  ⟨[18,15,13],0x7,0x1000000000000000000010,59⟩,
  ⟨[18,15,14],0x7,0x10,60⟩,
  ⟨[18,15,15],0x6,0x10,61⟩,
  ⟨[18,16,6],0x10620a,0x15e00c0100215c00c0100200000000000000000000000000000000000000000000000000000000148010600ae0040,62⟩,
  ⟨[18,16,7],0x10620a,0x15a00c018021582ac0180200400001000000000000000000000000000000000000000000000000148010600ae0040,63⟩,
  ⟨[18,16,8],0x8,0x10,64⟩,
  ⟨[18,16,9],0x8,0x10,65⟩,
  ⟨[18,16,10],0x7,0x10,66⟩,
  ⟨[18,16,11],0x7,0x10,67⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,16,12],0x7,0x10,68⟩,
  ⟨[18,16,13],0x7,0x10,69⟩,
  ⟨[18,16,14],0x6,0x10,70⟩,
  ⟨[18,16,15],0x6,0x10,71⟩,
  ⟨[18,16,16],0x6,0x2000000000000000010,72⟩,
  ⟨[18,17,6],0x10620a,0x1542a40180215029c5300300400801000000000000000000000000000000000000000000000000148010600ae0040,73⟩,
  ⟨[18,17,7],0x8,0x10,74⟩,
  ⟨[18,17,8],0x8,0x10,75⟩,
  ⟨[18,17,9],0x7,0x10,76⟩,
  ⟨[18,17,10],0x7,0x10,77⟩,
  ⟨[18,17,11],0x7,0x10,78⟩,
  ⟨[18,17,12],0x7,0x10,79⟩,
  ⟨[18,17,13],0x6,0x10,80⟩,
  ⟨[18,17,14],0x6,0x10,81⟩,
  ⟨[18,17,15],0x6,0x2000000000000000010,82⟩,
  ⟨[18,17,16],0x6,0x2000000000000000010,83⟩]
def gateData31 : Array RowGate := #[
  ⟨[18,17,17],0x5,0x4000000000000010,84⟩,
  ⟨[18,18,6],0x8,0x10,85⟩,
  ⟨[18,18,7],0x8,0x10,86⟩,
  ⟨[18,18,8],0x7,0x10,87⟩,
  ⟨[18,18,9],0x7,0x10,88⟩,
  ⟨[18,18,10],0x7,0x10,89⟩,
  ⟨[18,18,11],0x7,0x10,90⟩,
  ⟨[18,18,12],0x6,0x10,91⟩,
  ⟨[18,18,13],0x6,0x10,92⟩,
  ⟨[18,18,14],0x6,0x10,93⟩,
  ⟨[18,18,15],0x6,0x2000000000000000010,94⟩,
  ⟨[18,18,16],0x5,0x4000000000000010,95⟩,
  ⟨[18,18,17],0x5,0x4000000000000010,96⟩,
  ⟨[18,18,18],0x5,0x4008000000000010,97⟩,
  ⟨[19,10,10],0x9,0x10,30⟩,
  ⟨[19,11,9],0x9,0x10,31⟩]
def gateData32 : Array RowGate := #[
  ⟨[19,11,10],0x8,0x10,32⟩,
  ⟨[19,11,11],0x8,0x10,33⟩,
  ⟨[19,12,8],0x9,0x10,34⟩,
  ⟨[19,12,9],0x8,0x10,35⟩,
  ⟨[19,12,10],0x8,0x10,36⟩,
  ⟨[19,12,11],0x8,0x10,37⟩,
  ⟨[19,12,12],0x8,0x10,38⟩,
  ⟨[19,13,8],0x8,0x10,39⟩,
  ⟨[19,13,9],0x8,0x10,40⟩,
  ⟨[19,13,10],0x8,0x10,41⟩,
  ⟨[19,13,11],0x8,0x10,42⟩,
  ⟨[19,13,12],0x7,0x10,43⟩,
  ⟨[19,13,13],0x7,0x10,44⟩,
  ⟨[19,14,7],0x8,0x10,45⟩,
  ⟨[19,14,8],0x8,0x10,46⟩,
  ⟨[19,14,9],0x8,0x10,47⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,14,10],0x8,0x10,48⟩,
  ⟨[19,14,11],0x7,0x10,49⟩,
  ⟨[19,14,12],0x7,0x10,50⟩,
  ⟨[19,14,13],0x7,0x10,51⟩,
  ⟨[19,14,14],0x7,0x1000000000000000000010,52⟩,
  ⟨[19,15,7],0x8,0x10,53⟩,
  ⟨[19,15,8],0x8,0x10,54⟩,
  ⟨[19,15,9],0x8,0x10,55⟩,
  ⟨[19,15,10],0x7,0x10,56⟩,
  ⟨[19,15,11],0x7,0x10,57⟩,
  ⟨[19,15,12],0x7,0x10,58⟩,
  ⟨[19,15,13],0x7,0x1000000000000000000010,59⟩,
  ⟨[19,15,14],0x6,0x10,60⟩,
  ⟨[19,15,15],0x6,0x2000000000000000010,61⟩,
  ⟨[19,16,6],0x8,0x10,62⟩,
  ⟨[19,16,7],0x8,0x10,63⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,16,8],0x8,0x10,64⟩,
  ⟨[19,16,9],0x7,0x10,65⟩,
  ⟨[19,16,10],0x7,0x10,66⟩,
  ⟨[19,16,11],0x7,0x10,67⟩,
  ⟨[19,16,12],0x7,0x10,68⟩,
  ⟨[19,16,13],0x6,0x10,69⟩,
  ⟨[19,16,14],0x6,0x10,70⟩,
  ⟨[19,16,15],0x6,0x2000000000000000010,71⟩,
  ⟨[19,16,16],0x6,0x2004000000000000010,72⟩,
  ⟨[19,17,6],0x8,0x10,73⟩,
  ⟨[19,17,7],0x8,0x10,74⟩,
  ⟨[19,17,8],0x7,0x10,75⟩,
  ⟨[19,17,9],0x7,0x10,76⟩,
  ⟨[19,17,10],0x7,0x10,77⟩,
  ⟨[19,17,11],0x7,0x10,78⟩,
  ⟨[19,17,12],0x6,0x10,79⟩]
def gateData35 : Array RowGate := #[
  ⟨[19,17,13],0x6,0x10,80⟩,
  ⟨[19,17,14],0x6,0x2000000000000000010,81⟩,
  ⟨[19,17,15],0x6,0x2000000000000000010,82⟩,
  ⟨[19,17,16],0x5,0x10,83⟩,
  ⟨[19,17,17],0x5,0x4000000000000010,84⟩,
  ⟨[19,18,6],0x8,0x10,85⟩,
  ⟨[19,18,7],0x7,0x10,86⟩,
  ⟨[19,18,8],0x7,0x10,87⟩,
  ⟨[19,18,9],0x7,0x10,88⟩,
  ⟨[19,18,10],0x7,0x10,89⟩,
  ⟨[19,18,11],0x6,0x10,90⟩,
  ⟨[19,18,12],0x6,0x10,91⟩,
  ⟨[19,18,13],0x6,0x2000000000000000010,92⟩,
  ⟨[19,18,14],0x6,0x10,93⟩,
  ⟨[19,18,15],0x5,0x10,94⟩,
  ⟨[19,18,16],0x5,0x4000000000000010,95⟩]
def gateData36 : Array RowGate := #[
  ⟨[19,18,17],0x5,0x4000000000000010,96⟩,
  ⟨[19,18,18],0x5,0x4008000000000010,97⟩,
  ⟨[19,19,5],0x8,0x10,98⟩,
  ⟨[19,19,6],0x7,0x10,99⟩,
  ⟨[19,19,7],0x7,0x10,100⟩,
  ⟨[19,19,8],0x7,0x10,101⟩,
  ⟨[19,19,9],0x7,0x10,102⟩,
  ⟨[19,19,10],0x6,0x10,103⟩,
  ⟨[19,19,11],0x6,0x10,104⟩,
  ⟨[19,19,12],0x6,0x10,105⟩,
  ⟨[19,19,13],0x6,0x10,106⟩,
  ⟨[19,19,14],0x5,0x10,107⟩,
  ⟨[19,19,15],0x5,0x10,108⟩,
  ⟨[19,19,16],0x5,0x4000000000000010,109⟩,
  ⟨[19,19,17],0x5,0x4000000000000010,110⟩,
  ⟨[19,19,18],0x5,0x4008000000000010,111⟩]
def gateData37 : Array RowGate := #[
  ⟨[19,19,19],0x4,0x8000000000010,112⟩,
  ⟨[20,10,10],0x8,0x10,30⟩,
  ⟨[20,11,9],0x8,0x10,31⟩,
  ⟨[20,11,10],0x8,0x10,32⟩,
  ⟨[20,11,11],0x8,0x10,33⟩,
  ⟨[20,12,8],0x8,0x10,34⟩,
  ⟨[20,12,9],0x8,0x10,35⟩,
  ⟨[20,12,10],0x8,0x10,36⟩,
  ⟨[20,12,11],0x8,0x10,37⟩,
  ⟨[20,12,12],0x7,0x10,38⟩,
  ⟨[20,13,8],0x8,0x10,39⟩,
  ⟨[20,13,9],0x8,0x10,40⟩,
  ⟨[20,13,10],0x8,0x10,41⟩,
  ⟨[20,13,11],0x7,0x10,42⟩,
  ⟨[20,13,12],0x7,0x10,43⟩,
  ⟨[20,13,13],0x7,0x10,44⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,14,7],0x8,0x10,45⟩,
  ⟨[20,14,8],0x8,0x10,46⟩,
  ⟨[20,14,9],0x8,0x10,47⟩,
  ⟨[20,14,10],0x7,0x10,48⟩,
  ⟨[20,14,11],0x7,0x10,49⟩,
  ⟨[20,14,12],0x7,0x10,50⟩,
  ⟨[20,14,13],0x7,0x10,51⟩,
  ⟨[20,14,14],0x6,0x10,52⟩,
  ⟨[20,15,7],0x8,0x10,53⟩,
  ⟨[20,15,8],0x8,0x10,54⟩,
  ⟨[20,15,9],0x7,0x10,55⟩,
  ⟨[20,15,10],0x7,0x10,56⟩,
  ⟨[20,15,11],0x7,0x10,57⟩,
  ⟨[20,15,12],0x7,0x10,58⟩,
  ⟨[20,15,13],0x6,0x10,59⟩,
  ⟨[20,15,14],0x6,0x10,60⟩]
def gateData39 : Array RowGate := #[
  ⟨[20,15,15],0x6,0x2000000000000000010,61⟩,
  ⟨[20,16,6],0x8,0x10,62⟩,
  ⟨[20,16,7],0x8,0x10,63⟩,
  ⟨[20,16,8],0x7,0x10,64⟩,
  ⟨[20,16,9],0x7,0x10,65⟩,
  ⟨[20,16,10],0x7,0x10,66⟩,
  ⟨[20,16,11],0x7,0x10,67⟩,
  ⟨[20,16,12],0x6,0x10,68⟩,
  ⟨[20,16,13],0x6,0x10,69⟩,
  ⟨[20,16,14],0x6,0x10,70⟩,
  ⟨[20,16,15],0x6,0x2000000000000000010,71⟩,
  ⟨[20,16,16],0x5,0x4000000000000010,72⟩,
  ⟨[20,17,6],0x8,0x10,73⟩,
  ⟨[20,17,7],0x7,0x10,74⟩,
  ⟨[20,17,8],0x7,0x10,75⟩,
  ⟨[20,17,9],0x7,0x10,76⟩]
def gateData40 : Array RowGate := #[
  ⟨[20,17,10],0x7,0x10,77⟩,
  ⟨[20,17,11],0x6,0x10,78⟩,
  ⟨[20,17,12],0x6,0x10,79⟩,
  ⟨[20,17,13],0x6,0x10,80⟩,
  ⟨[20,17,14],0x6,0x2000000000000000010,81⟩,
  ⟨[20,17,15],0x5,0x10,82⟩,
  ⟨[20,17,16],0x5,0x4000000000000010,83⟩,
  ⟨[20,17,17],0x5,0x4000000000000010,84⟩,
  ⟨[20,18,6],0x7,0x10,85⟩,
  ⟨[20,18,7],0x7,0x10,86⟩,
  ⟨[20,18,8],0x7,0x10,87⟩,
  ⟨[20,18,9],0x7,0x10,88⟩,
  ⟨[20,18,10],0x6,0x10,89⟩,
  ⟨[20,18,11],0x6,0x10,90⟩,
  ⟨[20,18,12],0x6,0x10,91⟩,
  ⟨[20,18,13],0x6,0x2000000000000000010,92⟩]
def gateData41 : Array RowGate := #[
  ⟨[20,18,14],0x5,0x10,93⟩,
  ⟨[20,18,15],0x5,0x4000000000000010,94⟩,
  ⟨[20,18,16],0x5,0x4000000000000010,95⟩,
  ⟨[20,18,17],0x5,0x4000000000000010,96⟩,
  ⟨[20,19,5],0x7,0x10,98⟩,
  ⟨[20,19,6],0x7,0x10,99⟩,
  ⟨[20,19,7],0x7,0x10,100⟩,
  ⟨[20,19,8],0x7,0x10,101⟩,
  ⟨[20,19,9],0x6,0x10,102⟩,
  ⟨[20,19,10],0x6,0x10,103⟩,
  ⟨[20,19,11],0x6,0x10,104⟩,
  ⟨[20,19,12],0x6,0x10,105⟩,
  ⟨[20,19,13],0x5,0x10,106⟩,
  ⟨[20,19,14],0x5,0x10,107⟩,
  ⟨[20,19,15],0x5,0x10,108⟩,
  ⟨[20,19,16],0x5,0x4000000000000010,109⟩]
def gateData42 : Array RowGate := #[
  ⟨[20,20,5],0x7,0x10,113⟩,
  ⟨[20,20,6],0x7,0x10,114⟩,
  ⟨[20,20,7],0x7,0x10,115⟩,
  ⟨[20,20,8],0x6,0x10,116⟩,
  ⟨[20,20,9],0x6,0x10,117⟩,
  ⟨[20,20,10],0x6,0x10,118⟩,
  ⟨[20,20,11],0x6,0x10,119⟩,
  ⟨[20,20,12],0x5,0x10,120⟩,
  ⟨[20,20,13],0x5,0x10,121⟩,
  ⟨[20,20,14],0x5,0x10,122⟩,
  ⟨[20,20,15],0x5,0x4000000000000010,123⟩,
  ⟨[21,10,10],0x8,0x10,30⟩,
  ⟨[21,11,9],0x8,0x10,31⟩,
  ⟨[21,11,10],0x8,0x10,32⟩,
  ⟨[21,11,11],0x8,0x10,33⟩,
  ⟨[21,12,8],0x8,0x10,34⟩]
def gateData43 : Array RowGate := #[
  ⟨[21,12,9],0x8,0x10,35⟩,
  ⟨[21,12,10],0x8,0x10,36⟩,
  ⟨[21,12,11],0x7,0x10,37⟩,
  ⟨[21,12,12],0x7,0x10,38⟩,
  ⟨[21,13,8],0x8,0x10,39⟩,
  ⟨[21,13,9],0x8,0x10,40⟩,
  ⟨[21,13,10],0x7,0x10,41⟩,
  ⟨[21,13,11],0x7,0x10,42⟩,
  ⟨[21,13,12],0x7,0x10,43⟩,
  ⟨[21,13,13],0x7,0x10,44⟩,
  ⟨[21,14,7],0x8,0x10,45⟩,
  ⟨[21,14,8],0x8,0x10,46⟩,
  ⟨[21,14,9],0x7,0x10,47⟩,
  ⟨[21,14,10],0x7,0x10,48⟩,
  ⟨[21,14,11],0x7,0x10,49⟩,
  ⟨[21,14,12],0x7,0x10,50⟩]
def gateData44 : Array RowGate := #[
  ⟨[21,14,13],0x6,0x10,51⟩,
  ⟨[21,14,14],0x6,0x10,52⟩,
  ⟨[21,15,7],0x8,0x10,53⟩,
  ⟨[21,15,8],0x7,0x10,54⟩,
  ⟨[21,15,9],0x7,0x10,55⟩,
  ⟨[21,15,10],0x7,0x10,56⟩,
  ⟨[21,15,11],0x7,0x10,57⟩,
  ⟨[21,15,12],0x6,0x10,58⟩,
  ⟨[21,15,13],0x6,0x10,59⟩,
  ⟨[21,15,14],0x6,0x10,60⟩,
  ⟨[21,15,15],0x6,0x2000000000000000010,61⟩,
  ⟨[21,16,6],0x8,0x10,62⟩,
  ⟨[21,16,7],0x7,0x10,63⟩,
  ⟨[21,16,8],0x7,0x10,64⟩,
  ⟨[21,16,9],0x7,0x10,65⟩,
  ⟨[21,16,10],0x7,0x10,66⟩]
def gateData45 : Array RowGate := #[
  ⟨[21,16,11],0x6,0x10,67⟩,
  ⟨[21,16,12],0x6,0x10,68⟩,
  ⟨[21,16,13],0x6,0x10,69⟩,
  ⟨[21,16,14],0x6,0x10,70⟩,
  ⟨[21,16,15],0x5,0x10,71⟩,
  ⟨[21,16,16],0x5,0x4000000000000010,72⟩,
  ⟨[21,17,6],0x7,0x10,73⟩,
  ⟨[21,17,7],0x7,0x10,74⟩,
  ⟨[21,17,8],0x7,0x10,75⟩,
  ⟨[21,17,9],0x7,0x10,76⟩,
  ⟨[21,17,10],0x6,0x10,77⟩,
  ⟨[21,17,11],0x6,0x10,78⟩,
  ⟨[21,17,12],0x6,0x10,79⟩,
  ⟨[21,17,13],0x6,0x10,80⟩,
  ⟨[21,17,14],0x5,0x10,81⟩,
  ⟨[21,17,15],0x5,0x10,82⟩]
def gateData46 : Array RowGate := #[
  ⟨[21,18,6],0x7,0x10,85⟩,
  ⟨[21,18,7],0x7,0x10,86⟩,
  ⟨[21,18,8],0x7,0x10,87⟩,
  ⟨[21,18,9],0x6,0x10,88⟩,
  ⟨[21,18,10],0x6,0x10,89⟩,
  ⟨[21,18,11],0x6,0x10,90⟩,
  ⟨[21,18,12],0x6,0x10,91⟩,
  ⟨[21,18,13],0x5,0x10,92⟩,
  ⟨[21,18,14],0x5,0x10,93⟩,
  ⟨[21,19,5],0x7,0x10,98⟩,
  ⟨[21,19,6],0x7,0x10,99⟩,
  ⟨[21,19,7],0x7,0x10,100⟩,
  ⟨[21,19,8],0x6,0x10,101⟩,
  ⟨[21,19,9],0x6,0x10,102⟩,
  ⟨[21,19,10],0x6,0x10,103⟩,
  ⟨[21,19,11],0x6,0x10,104⟩]
def gateData47 : Array RowGate := #[
  ⟨[21,19,12],0x5,0x10,105⟩,
  ⟨[21,19,13],0x5,0x10,106⟩,
  ⟨[21,20,5],0x7,0x10,113⟩,
  ⟨[21,20,6],0x7,0x10,114⟩,
  ⟨[21,20,7],0x6,0x10,115⟩,
  ⟨[21,20,8],0x6,0x10,116⟩,
  ⟨[21,20,9],0x6,0x10,117⟩,
  ⟨[21,20,10],0x6,0x10,118⟩,
  ⟨[21,20,11],0x5,0x10,119⟩,
  ⟨[21,20,12],0x5,0x10,120⟩,
  ⟨[21,21,5],0x7,0x10,129⟩,
  ⟨[21,21,6],0x6,0x10,130⟩,
  ⟨[21,21,7],0x6,0x10,131⟩,
  ⟨[21,21,8],0x6,0x10,132⟩,
  ⟨[21,21,9],0x6,0x10,133⟩,
  ⟨[21,21,10],0x5,0x10,134⟩]
def gateData48 : Array RowGate := #[
  ⟨[21,21,11],0x5,0x10,135⟩,
  ⟨[22,10,10],0x8,0x10,30⟩,
  ⟨[22,11,9],0x8,0x10,31⟩,
  ⟨[22,11,10],0x8,0x10,32⟩,
  ⟨[22,11,11],0x7,0x10,33⟩,
  ⟨[22,12,8],0x8,0x10,34⟩,
  ⟨[22,12,9],0x8,0x10,35⟩,
  ⟨[22,12,10],0x7,0x10,36⟩,
  ⟨[22,12,11],0x7,0x10,37⟩,
  ⟨[22,12,12],0x7,0x10,38⟩,
  ⟨[22,13,8],0x8,0x10,39⟩,
  ⟨[22,13,9],0x7,0x10,40⟩,
  ⟨[22,13,10],0x7,0x10,41⟩,
  ⟨[22,13,11],0x7,0x10,42⟩,
  ⟨[22,13,12],0x7,0x10,43⟩,
  ⟨[22,13,13],0x6,0x10,44⟩]
def gateData49 : Array RowGate := #[
  ⟨[22,14,7],0x8,0x10,45⟩,
  ⟨[22,14,8],0x7,0x10,46⟩,
  ⟨[22,14,9],0x7,0x10,47⟩,
  ⟨[22,14,10],0x7,0x10,48⟩,
  ⟨[22,14,11],0x7,0x10,49⟩,
  ⟨[22,14,12],0x6,0x10,50⟩,
  ⟨[22,14,13],0x6,0x10,51⟩,
  ⟨[22,14,14],0x6,0x10,52⟩,
  ⟨[22,15,7],0x7,0x10,53⟩,
  ⟨[22,15,8],0x7,0x10,54⟩,
  ⟨[22,15,9],0x7,0x10,55⟩,
  ⟨[22,15,10],0x7,0x10,56⟩,
  ⟨[22,15,11],0x6,0x10,57⟩,
  ⟨[22,15,12],0x6,0x10,58⟩,
  ⟨[22,15,13],0x6,0x10,59⟩,
  ⟨[22,15,14],0x6,0x2000000000000000010,60⟩]
def gateData50 : Array RowGate := #[
  ⟨[22,16,6],0x7,0x10,62⟩,
  ⟨[22,16,7],0x7,0x10,63⟩,
  ⟨[22,16,8],0x7,0x10,64⟩,
  ⟨[22,16,9],0x7,0x10,65⟩,
  ⟨[22,16,10],0x6,0x10,66⟩,
  ⟨[22,16,11],0x6,0x10,67⟩,
  ⟨[22,16,12],0x6,0x10,68⟩,
  ⟨[22,16,13],0x6,0x2000000000000000010,69⟩,
  ⟨[22,17,6],0x7,0x10,73⟩,
  ⟨[22,17,7],0x7,0x10,74⟩,
  ⟨[22,17,8],0x7,0x10,75⟩,
  ⟨[22,17,9],0x6,0x10,76⟩,
  ⟨[22,17,10],0x6,0x10,77⟩,
  ⟨[22,17,11],0x6,0x10,78⟩,
  ⟨[22,17,12],0x6,0x10,79⟩,
  ⟨[22,18,6],0x7,0x10,85⟩]
def gateData51 : Array RowGate := #[
  ⟨[22,18,7],0x7,0x10,86⟩,
  ⟨[22,18,8],0x6,0x10,87⟩,
  ⟨[22,18,9],0x6,0x10,88⟩,
  ⟨[22,18,10],0x6,0x10,89⟩,
  ⟨[22,18,11],0x6,0x10,90⟩,
  ⟨[22,19,5],0x7,0x10,98⟩,
  ⟨[22,19,6],0x7,0x10,99⟩,
  ⟨[22,19,7],0x6,0x10,100⟩,
  ⟨[22,19,8],0x6,0x10,101⟩,
  ⟨[22,19,9],0x6,0x10,102⟩,
  ⟨[22,19,10],0x6,0x10,103⟩,
  ⟨[22,20,5],0x7,0x10,113⟩,
  ⟨[22,20,6],0x6,0x10,114⟩,
  ⟨[22,20,7],0x6,0x10,115⟩,
  ⟨[22,20,8],0x6,0x10,116⟩,
  ⟨[22,20,9],0x6,0x10,117⟩]
def gateData52 : Array RowGate := #[
  ⟨[22,21,5],0x6,0x10,129⟩,
  ⟨[22,21,6],0x6,0x10,130⟩,
  ⟨[22,21,7],0x6,0x10,131⟩,
  ⟨[22,21,8],0x6,0x10,132⟩,
  ⟨[22,22,5],0x6,0x10,146⟩,
  ⟨[22,22,6],0x6,0x10,147⟩,
  ⟨[22,22,7],0x6,0x10,148⟩,
  ⟨[23,10,10],0x8,0x10,30⟩,
  ⟨[23,11,9],0x8,0x10,31⟩,
  ⟨[23,11,10],0x7,0x10,32⟩,
  ⟨[23,11,11],0x7,0x10,33⟩,
  ⟨[23,12,8],0x8,0x10,34⟩,
  ⟨[23,12,9],0x7,0x10,35⟩,
  ⟨[23,12,10],0x7,0x10,36⟩,
  ⟨[23,12,11],0x7,0x10,37⟩,
  ⟨[23,12,12],0x7,0x10,38⟩]
def gateData53 : Array RowGate := #[
  ⟨[23,13,8],0x7,0x10,39⟩,
  ⟨[23,13,9],0x7,0x10,40⟩,
  ⟨[23,13,10],0x7,0x10,41⟩,
  ⟨[23,13,11],0x7,0x10,42⟩,
  ⟨[23,13,12],0x6,0x10,43⟩,
  ⟨[23,13,13],0x6,0x10,44⟩,
  ⟨[23,14,7],0x7,0x10,45⟩,
  ⟨[23,14,8],0x7,0x10,46⟩,
  ⟨[23,14,9],0x7,0x10,47⟩,
  ⟨[23,14,10],0x7,0x10,48⟩,
  ⟨[23,14,11],0x6,0x10,49⟩,
  ⟨[23,14,12],0x6,0x10,50⟩,
  ⟨[23,15,7],0x7,0x10,53⟩,
  ⟨[23,15,8],0x7,0x10,54⟩,
  ⟨[23,15,9],0x7,0x10,55⟩,
  ⟨[23,15,10],0x6,0x10,56⟩]
def gateData54 : Array RowGate := #[
  ⟨[23,15,11],0x6,0x10,57⟩,
  ⟨[23,16,6],0x7,0x10,62⟩,
  ⟨[23,16,7],0x7,0x10,63⟩,
  ⟨[23,16,8],0x7,0x10,64⟩,
  ⟨[23,16,9],0x6,0x10,65⟩,
  ⟨[23,16,10],0x6,0x10,66⟩,
  ⟨[23,17,6],0x7,0x10,73⟩,
  ⟨[23,17,7],0x7,0x10,74⟩,
  ⟨[23,17,8],0x6,0x10,75⟩,
  ⟨[23,17,9],0x6,0x10,76⟩,
  ⟨[23,18,6],0x7,0x10,85⟩,
  ⟨[23,18,7],0x6,0x10,86⟩,
  ⟨[23,18,8],0x6,0x10,87⟩,
  ⟨[23,19,5],0x7,0x10,98⟩,
  ⟨[23,19,6],0x6,0x10,99⟩,
  ⟨[23,19,7],0x6,0x10,100⟩]
def gateData55 : Array RowGate := #[
  ⟨[23,20,5],0x6,0x10,113⟩,
  ⟨[23,20,6],0x6,0x10,114⟩,
  ⟨[23,21,5],0x6,0x10,129⟩,
  ⟨[24,10,10],0x7,0x10,30⟩,
  ⟨[24,11,9],0x7,0x10,31⟩,
  ⟨[24,11,10],0x7,0x10,32⟩,
  ⟨[24,11,11],0x7,0x10,33⟩,
  ⟨[24,12,8],0x7,0x10,34⟩,
  ⟨[24,12,9],0x7,0x10,35⟩,
  ⟨[24,12,10],0x7,0x10,36⟩,
  ⟨[24,12,11],0x7,0x10,37⟩,
  ⟨[24,13,8],0x7,0x10,39⟩,
  ⟨[24,13,9],0x7,0x10,40⟩,
  ⟨[24,13,10],0x7,0x10,41⟩,
  ⟨[24,14,7],0x7,0x10,45⟩,
  ⟨[24,14,8],0x7,0x10,46⟩]
def gateData56 : Array RowGate := #[
  ⟨[24,14,9],0x7,0x10,47⟩,
  ⟨[24,15,7],0x7,0x10,53⟩,
  ⟨[24,15,8],0x7,0x10,54⟩,
  ⟨[24,16,6],0x7,0x10,62⟩,
  ⟨[24,16,7],0x7,0x10,63⟩,
  ⟨[24,17,6],0x7,0x10,73⟩,
  ⟨[25,10,10],0x7,0x10,30⟩,
  ⟨[25,11,9],0x7,0x10,31⟩,
  ⟨[25,12,8],0x7,0x10,34⟩,
  ⟨[10,10,10,10],0xc624c,0x901201e088110120240480908c044084108210420840901200a0040080100200400801002004008010169012700c40040,260⟩,
  ⟨[11,10,10,10],0x8520b,0x780f03c0480900f01e08810812024048090120240140080100200400801002004008010148011100b90040,260⟩,
  ⟨[11,11,10,10],0x8520b,0xf00f0d80480901201e08811021024048090120241440280100200400801002004008010148011100b90040,261⟩,
  ⟨[11,11,11,9],0x8520b,0x780f03c0480901201e08810821024048090120240040280100200400801002004008010148011100b90040,262⟩,
  ⟨[11,11,11,10],0x4520b,0xf0440880901202423011022042048090120241440080500200400801002004008010148011100b90040,263⟩,
  ⟨[11,11,11,11],0x441ca,0x78220240480902204408410812024048028010020040080100200400801012700fb00ae0040,264⟩,
  ⟨[12,10,10,10],0x4520b,0x1603c03c0780f01e1b00f0120240480900f01e0140080100200400801002004008010148011100b90040,260⟩]
def gateData57 : Array RowGate := #[
  ⟨[12,11,10,10],0x441cb,0x580f00f01e03c0f01e0240480901201e1440280100200400801002004008010132010600b90040,261⟩,
  ⟨[12,11,11,9],0x4520b,0x1603c0780780f01e1b00f0120240480901201e1440280100200400801002004008010148011100b90040,262⟩,
  ⟨[12,11,11,10],0x41ca,0x1e01e03c078220440480901202404802805002004008010020040080100eb009e0030,263⟩,
  ⟨[12,11,11,11],0x31c9,0x780780f0440880901202404809005002004008010020040080100e000930030,264⟩,
  ⟨[12,12,10,10],0x41ca,0x1e01e03c078220440480901202404802801002004008010020040080100eb009e0030,265⟩,
  ⟨[12,12,11,9],0x4420a,0x580f00f01e03c11022024048090120240480280100200400801002004008010132010600ae0040,266⟩,
  ⟨[12,12,11,10],0x31c9,0x780780f0440880901202404809005002004008010020040080100e000930030,267⟩,
  ⟨[12,12,11,11],0x3189,0x900f01e088110120240480900500a004008010020040080100d500930030,268⟩,
  ⟨[12,12,12,8],0x4420a,0x580f00f01e03c11022024048090120240480280100200400801002004008010132010600ae0040,269⟩,
  ⟨[12,12,12,9],0x4189,0x780780f01e0880901202404809005002004008010020040080100d500930030,270⟩,
  ⟨[12,12,12,10],0x3189,0x900f01e088110120240480900500a004008010020040080100d500930030,271⟩,
  ⟨[12,12,12,11],0x3189,0x3601201e088108120240480905100a004008010020040080100d500930030,272⟩,
  ⟨[12,12,12,12],0x2148,0x48090220420480901200a014028010020040080100bf00880030,273⟩,
  ⟨[13,10,10,10],0x41ca,0x3e02c0580b01e02403c0780f01e03c00805002004008010020040080100eb009e0030,260⟩,
  ⟨[13,11,10,10],0x318a,0xf80b01603c0480780f01e03c0280100a004008010020040080100e0009e0030,261⟩,
  ⟨[13,11,11,9],0x418a,0x7c0580b0160240480780f01e03c02801002004008010020040080100e0009e0030,262⟩]
def gateData58 : Array RowGate := #[
  ⟨[13,11,11,10],0x3189,0x781602c0780901201e03c07805002014008010020040080100d500930030,263⟩,
  ⟨[13,11,11,11],0x3189,0x3e00f02c0780901202403c07805002004008010020040080100d500930030,264⟩,
  ⟨[13,12,10,10],0x3189,0x781602c0780901201e03c07801002004008010020040080100d500930030,265⟩,
  ⟨[13,12,11,9],0x3189,0x781602c0480901201e03c07801002004008010020040080100d500930030,266⟩,
  ⟨[13,12,11,10],0x3189,0x3e00f02c0780901202403c07805002004008010020040080100d500930030,267⟩,
  ⟨[13,12,11,11],0x3189,0xf00f01e0780f0120240480780500a004008010020040080100d500930030,268⟩,
  ⟨[13,12,12,8],0x4189,0x2940781602c0480901201e03c07801002004008010020040080100d500930030,269⟩,
  ⟨[13,12,12,9],0x3189,0x780f02c0780901202403c07805002004008010020040080100d500930030,270⟩,
  ⟨[13,12,12,10],0x2149,0x1e03c0f0120240480780500a004008010020040080100ca00930030,271⟩,
  ⟨[13,12,12,11],0x2148,0x3c078220240480901200a004008010020040080100bf00880030,272⟩,
  ⟨[13,12,12,12],0x1107,0x1e08809012024014028010020040080100a9007d0030,273⟩,
  ⟨[13,13,10,10],0x3189,0x3e00f02c0780901202403c07805002004008010020040080100d500930030,274⟩,
  ⟨[13,13,11,9],0x3189,0x1f00f02c0780901202403c07805002004008010020040080100d500930030,275⟩,
  ⟨[13,13,11,10],0x3189,0xf00f01e1b00f0120240480780500a004008010020040080100d500930030,276⟩,
  ⟨[13,13,11,11],0x2148,0x3c078220240480901200a004008010020040080100bf00880030,277⟩,
  ⟨[13,13,12,8],0x4189,0x2900780f02c0780901202403c07805002004008010020040080100d500930030,278⟩]
def gateData59 : Array RowGate := #[
  ⟨[13,13,12,9],0x3189,0xf00f01e0780f0120240480780500a004008010020040080100d500930030,279⟩,
  ⟨[13,13,12,10],0x2148,0x3c078220240480901200a014008010020040080100bf00880030,280⟩,
  ⟨[13,13,12,11],0x1107,0x1e08809012024014008010020040080100a9007d0030,281⟩,
  ⟨[13,13,12,12],0x1107,0x1e08809012024014028010020040080100a9007d0030,282⟩,
  ⟨[13,13,13,8],0x3189,0xf00f01e0780901202404807805002004008010020040080100d500930030,283⟩,
  ⟨[13,13,13,9],0x2148,0x3c078220240480901200a004008010020040080100bf00880030,284⟩,
  ⟨[13,13,13,10],0x1107,0x1e08809012024014028010020040080100a9007d0030,285⟩,
  ⟨[13,13,13,11],0x1107,0x1e08809012024014028010020040080100a9007d0030,286⟩,
  ⟨[13,13,13,12],0x107,0x88090120240140280100200400801006d0020,287⟩,
  ⟨[13,13,13,13],0x1107,0x2408811012024014028050020040080100a9007d0030,288⟩,
  ⟨[14,10,10,10],0x318a,0x581782f07c03c0780f02c05802805002004008010020040080100e0009e0030,260⟩,
  ⟨[14,11,10,10],0x3189,0x5181605e0f80780f01e03c0b00500a004008010020040080100d500930030,261⟩,
  ⟨[14,11,11,9],0x3189,0xb01605e0f80780f01e03c0b005002004008010020040080100d500930030,262⟩,
  ⟨[14,11,11,10],0x3189,0x1f01602c0780f00f01e03c0780500a014008010020040080100d500930030,263⟩,
  ⟨[14,11,11,11],0x2149,0x2c0580f00f01e03c0785100a014008010020040080100ca00930030,264⟩,
  ⟨[14,12,10,10],0x3189,0x1f01602c0780780f01e03c0780500a004008010020040080100d500930030,265⟩]
def gateData60 : Array RowGate := #[
  ⟨[14,12,11,9],0x3189,0x1f01602c0780780f01e03c07805002004008010020040080100d500930030,266⟩,
  ⟨[14,12,11,10],0x2189,0x1602c0780f00f01e03c0785100a014008010020040080100d500930030,267⟩,
  ⟨[14,12,11,11],0x2148,0xf80b01e01e03c0780f00a014008010020040080100bf00880030,268⟩,
  ⟨[14,12,12,8],0x3189,0xb01602c0780780f01e03c07805002004008010020040080100d500930030,269⟩,
  ⟨[14,12,12,9],0x3189,0x1f01602c0780f00f01e03c0780500a004008010020040080100d500930030,270⟩,
  ⟨[14,12,12,10],0x1108,0x1601e03c0780f00a014008010020040080100b400880030,271⟩,
  ⟨[14,12,12,11],0x1107,0x2c0480780f01e004008010020040080100a9007d0030,272⟩,
  ⟨[14,12,12,12],0x107,0x780900f01e0140280100200400801006d0020,273⟩,
  ⟨[14,13,10,10],0x2149,0x2c0580f00f01e03c0785100a014008010020040080100ca00930030,274⟩,
  ⟨[14,13,11,9],0x3189,0x1f01602c0780f00f01e03c0780500a004008010020040080100d500930030,275⟩,
  ⟨[14,13,11,10],0x2148,0xf80b01e01e03c0780f00a014008010020040080100bf00880030,276⟩,
  ⟨[14,13,11,11],0x1107,0x2c0480780f01e004008010020040080100a9007d0030,277⟩,
  ⟨[14,13,12,8],0x3189,0x1f01602c0780f00f01e03c0780500a004008010020040080100d500930030,278⟩,
  ⟨[14,13,12,9],0x2148,0x580b01e01e03c0780f00a014008010020040080100bf00880030,279⟩,
  ⟨[14,13,12,10],0x1107,0x2c0480780f01e014028010020040080100a9007d0030,280⟩,
  ⟨[14,13,12,11],0x1107,0x2c0780900f01e014008010020040080100a9007d0030,281⟩]
def gateData61 : Array RowGate := #[
  ⟨[14,13,12,12],0x1107,0x1e2880901201e014028010020040080100a9007d0030,282⟩,
  ⟨[14,13,13,8],0x2148,0x580b01201e03c0780f002014008010020040080100bf00880030,283⟩,
  ⟨[14,13,13,9],0x1107,0x2c0480780f01e004008010020040080100a9007d0030,284⟩,
  ⟨[14,13,13,10],0x107,0x780900f01e0140280100200400801006d0020,285⟩,
  ⟨[14,13,13,11],0x1107,0x1e0780901201e014028010020040080100a9007d0030,286⟩,
  ⟨[14,13,13,12],0x107,0x88090120240140280100200400801006d0020,287⟩,
  ⟨[14,13,13,13],0xc7,0x110120240140280500200400801006d0020,288⟩,
  ⟨[14,14,10,10],0x2148,0xf80b01201e03c0780f002014008010020040080100bf00880030,289⟩,
  ⟨[14,14,11,9],0x2148,0x580b01201e03c0780f002004008010020040080100bf00880030,290⟩,
  ⟨[14,14,11,10],0x1107,0x2c0480780f01e004008010020040080100a9007d0030,291⟩,
  ⟨[14,14,11,11],0x1107,0x2c0480900f01e014008010020040080100a9007d0030,292⟩,
  ⟨[14,14,12,8],0x2148,0x580b01201e03c0780f002004008010020040080100bf00880030,293⟩,
  ⟨[14,14,12,9],0x1107,0x2c0480780f01e004008010020040080100a9007d0030,294⟩,
  ⟨[14,14,12,10],0x1107,0x2c0480900f01e014008010020040080100a9007d0030,295⟩,
  ⟨[14,14,12,11],0x1107,0x1e0780901201e014008010020040080100a9007d0030,296⟩,
  ⟨[14,14,12,12],0x107,0x88090120240140280100200400801006d0020,297⟩]
def gateData62 : Array RowGate := #[
  ⟨[14,14,13,8],0x1107,0x2c0480780f01e004008010020040080100a9007d0030,298⟩,
  ⟨[14,14,13,9],0x1107,0x2c0480900f01e004008010020040080100a9007d0030,299⟩,
  ⟨[14,14,13,10],0x1107,0x1e0780901201e014028010020040080100a9007d0030,300⟩,
  ⟨[14,14,13,11],0x1107,0x1e08809012024014028010020040080100a9007d0030,301⟩,
  ⟨[14,14,13,12],0x5,0x1002004008010010,302⟩,
  ⟨[14,14,13,13],0x5,0x5002004008010010,303⟩,
  ⟨[14,14,14,7],0x1107,0x2c0480780f01e004008010020040080100a9007d0030,304⟩,
  ⟨[14,14,14,8],0x1107,0x2c0480900f01e004008010020040080100a9007d0030,305⟩,
  ⟨[14,14,14,9],0x1107,0x1e0780901201e014008010020040080100a9007d0030,306⟩,
  ⟨[14,14,14,10],0x107,0x88090120240140280100200400801006d0020,307⟩,
  ⟨[14,14,14,11],0xc7,0x90120240140280100200400801006d0020,308⟩,
  ⟨[14,14,14,12],0x5,0x5002004008010010,309⟩,
  ⟨[14,14,14,13],0x5,0x5002004008010010,310⟩,
  ⟨[14,14,14,14],0x85,0x880900500a0040080100570020,311⟩,
  ⟨[15,10,10,10],0x218a,0x1787b07c0580b01602c05802805002004008010020040080100e0009e0030,260⟩,
  ⟨[15,11,10,10],0x2149,0x5e0bc0781602c0580b00500a004008010020040080100ca00930030,261⟩]
def gateData63 : Array RowGate := #[
  ⟨[15,11,11,9],0x3189,0x3102f05e0f80781602c0580b005002004008010020040080100d500930030,262⟩,
  ⟨[15,11,11,10],0x2148,0x1881783e01e0580b01600a014008010020040080100bf00880030,263⟩,
  ⟨[15,11,11,11],0x108,0x1e03c0b01600a014008010020040080100780020,264⟩,
  ⟨[15,12,10,10],0x2148,0x1881780f01e0580b01600a004008010020040080100bf00880030,265⟩,
  ⟨[15,12,11,9],0x2148,0xbc1780f01e0580b016002004008010020040080100bf00880030,266⟩,
  ⟨[15,12,11,10],0x108,0x1e03c0b01600a014008010020040080100780020,267⟩,
  ⟨[15,12,11,11],0x1107,0x5e03c0780f02c014008010020040080100a9007d0030,268⟩,
  ⟨[15,12,12,8],0x2148,0xbc1780f01e0580b016002004008010020040080100bf00880030,269⟩,
  ⟨[15,12,12,9],0x2148,0x1881783e01e03c0b01600a004008010020040080100bf00880030,270⟩,
  ⟨[15,12,12,10],0x108,0x1e03c0781600a014008010020040080100780020,271⟩,
  ⟨[15,12,12,11],0x108,0x3c03c0780f0a2014008010020040080100780020,272⟩,
  ⟨[15,12,12,12],0x6,0x2801002004008010010,273⟩,
  ⟨[15,13,10,10],0x108,0x1e03c0b01600a014008010020040080100780020,274⟩,
  ⟨[15,13,11,9],0x2148,0x1881783e01e03c0b01600a004008010020040080100bf00880030,275⟩,
  ⟨[15,13,11,10],0x1107,0x5e03c0780f02c014008010020040080100a9007d0030,276⟩,
  ⟨[15,13,11,11],0x108,0x3c03c0780f00a014008010020040080100780020,277⟩]
def gateData64 : Array RowGate := #[
  ⟨[15,13,12,8],0x2148,0xbc1783e01e03c0b01600a004008010020040080100bf00880030,278⟩,
  ⟨[15,13,12,9],0x1107,0x5e03c0780f02c014008010020040080100a9007d0030,279⟩,
  ⟨[15,13,12,10],0x108,0x3c03c0780f0a2014028010020040080100780020,280⟩,
  ⟨[15,13,12,11],0x6,0x2801002004008010010,281⟩,
  ⟨[15,13,12,12],0x5,0x5002004008010010,282⟩,
  ⟨[15,13,13,8],0x1107,0x5e03c0780f02c014008010020040080100a9007d0030,283⟩,
  ⟨[15,13,13,9],0x108,0x1e03c0780f00a014008010020040080100780020,284⟩,
  ⟨[15,13,13,10],0x6,0x2801002004008010010,285⟩,
  ⟨[15,13,13,11],0x5,0x1002004008010010,286⟩,
  ⟨[15,13,13,12],0x5,0x5002004008010010,287⟩,
  ⟨[15,13,13,13],0x5,0x5002004008010010,288⟩,
  ⟨[15,14,10,10],0x1107,0x5e03c0780f02c014008010020040080100a9007d0030,289⟩,
  ⟨[15,14,11,9],0x1107,0x5e03c0780f02c004008010020040080100a9007d0030,290⟩,
  ⟨[15,14,11,10],0x108,0x3c03c0780f0a2014008010020040080100780020,291⟩,
  ⟨[15,14,11,11],0x6,0x2801002004008010010,292⟩,
  ⟨[15,14,12,8],0x1107,0x5e03c0780f02c004008010020040080100a9007d0030,293⟩]
def gateData65 : Array RowGate := #[
  ⟨[15,14,12,9],0x1107,0x5e03c0780f01e014008010020040080100a9007d0030,294⟩,
  ⟨[15,14,12,10],0x6,0x2801002004008010010,295⟩,
  ⟨[15,14,12,11],0x5,0x1002004008010010,296⟩,
  ⟨[15,14,12,12],0x5,0x5002004008010010,297⟩,
  ⟨[15,14,13,8],0x1107,0x5e03c0780f01e014008010020040080100a9007d0030,298⟩,
  ⟨[15,14,13,9],0x6,0x801002004008010010,299⟩,
  ⟨[15,14,13,10],0x5,0x1002004008010010,300⟩,
  ⟨[15,14,13,11],0x5,0x1002004008010010,301⟩,
  ⟨[15,14,13,12],0x5,0x1002004008010010,302⟩,
  ⟨[15,14,13,13],0x5,0x5002004008010010,303⟩,
  ⟨[15,14,14,7],0x1107,0x5e03c0780f01e014008010020040080100a9007d0030,304⟩,
  ⟨[15,14,14,8],0x6,0x801002004008010010,305⟩,
  ⟨[15,14,14,9],0x5,0x1002004008010010,306⟩,
  ⟨[15,14,14,10],0x5,0x5002004008010010,307⟩,
  ⟨[15,14,14,11],0x5,0x1002004008010010,308⟩,
  ⟨[15,14,14,12],0x5,0x5002004008010010,309⟩]
def gateData66 : Array RowGate := #[
  ⟨[15,14,14,13],0x5,0x5002004008010010,310⟩,
  ⟨[15,14,14,14],0x4,0xa004008010010,311⟩,
  ⟨[15,15,10,10],0x108,0x3c03c0780f0a2014008010020040080100780020,312⟩,
  ⟨[15,15,11,9],0x1107,0x5e0780780f01e014008010020040080100a9007d0030,313⟩,
  ⟨[15,15,11,10],0x6,0x2801002004008010010,314⟩,
  ⟨[15,15,11,11],0x5,0x1002004008010010,315⟩,
  ⟨[15,15,12,8],0x1107,0x5e03c0780f01e014008010020040080100a9007d0030,316⟩,
  ⟨[15,15,12,9],0x6,0x2801002004008010010,317⟩,
  ⟨[15,15,12,10],0x5,0x1002004008010010,318⟩,
  ⟨[15,15,12,11],0x5,0x5002004008010010,319⟩,
  ⟨[15,15,12,12],0x5,0x5002004008010010,320⟩,
  ⟨[15,15,13,8],0x6,0x801002004008010010,321⟩,
  ⟨[15,15,13,9],0x5,0x1002004008010010,322⟩,
  ⟨[15,15,13,10],0x5,0x5002004008010010,323⟩,
  ⟨[15,15,13,11],0x5,0x1002004008010010,324⟩,
  ⟨[15,15,13,12],0x5,0x5002004008010010,325⟩]
def gateData67 : Array RowGate := #[
  ⟨[15,15,13,13],0x5,0x5002004008010010,326⟩,
  ⟨[15,15,14,7],0x6,0x801002004008010010,327⟩,
  ⟨[15,15,14,8],0x5,0x1002004008010010,328⟩,
  ⟨[15,15,14,9],0x5,0x1002004008010010,329⟩,
  ⟨[15,15,14,10],0x5,0x1002004008010010,330⟩,
  ⟨[15,15,14,11],0x5,0x5002004008010010,331⟩,
  ⟨[15,15,14,12],0x5,0x5002004008010010,332⟩,
  ⟨[15,15,14,13],0x4,0xa004008010010,333⟩,
  ⟨[15,15,14,14],0x4,0xa004008010010,334⟩,
  ⟨[15,15,15,7],0x5,0x1002004008010010,335⟩,
  ⟨[15,15,15,8],0x5,0x1002004008010010,336⟩,
  ⟨[15,15,15,9],0x5,0x1002004008010010,337⟩,
  ⟨[15,15,15,10],0x5,0x5002004008010010,338⟩,
  ⟨[15,15,15,11],0x5,0x5002004008010010,339⟩,
  ⟨[15,15,15,12],0x4,0xa004008010010,340⟩,
  ⟨[15,15,15,13],0x4,0xa004008010010,341⟩]
def gateData68 : Array RowGate := #[
  ⟨[15,15,15,14],0x4,0xa004008010010,342⟩,
  ⟨[15,15,15,15],0x4,0xa014008010010,343⟩,
  ⟨[16,10,10,10],0x2148,0x22c3d81602c0581782f00a004008010020040080100bf00880030,260⟩,
  ⟨[16,11,10,10],0x148,0x6202c0580b02f00a014008010020040080100780020,261⟩,
  ⟨[16,11,11,9],0x2148,0x22c3d86202c0580b02f002004008010020040080100bf00880030,262⟩,
  ⟨[16,11,11,10],0x6,0x801002004008010010,263⟩,
  ⟨[16,11,11,11],0x6,0x801002004008010010,264⟩,
  ⟨[16,12,10,10],0x6,0x801002004008010010,265⟩,
  ⟨[16,12,11,9],0x6,0x801002004008010010,266⟩,
  ⟨[16,12,11,10],0x6,0x801002004008010010,267⟩,
  ⟨[16,12,11,11],0x6,0x801002004008010010,268⟩,
  ⟨[16,12,12,8],0x6,0x801002004008010010,269⟩,
  ⟨[16,12,12,9],0x6,0x801002004008010010,270⟩,
  ⟨[16,12,12,10],0x6,0x801002004008010010,271⟩,
  ⟨[16,12,12,11],0x6,0x801002004008010010,272⟩,
  ⟨[16,12,12,12],0x5,0x1002004008010010,273⟩]
def gateData69 : Array RowGate := #[
  ⟨[16,13,10,10],0x6,0x801002004008010010,274⟩,
  ⟨[16,13,11,9],0x6,0x801002004008010010,275⟩,
  ⟨[16,13,11,10],0x6,0x801002004008010010,276⟩,
  ⟨[16,13,11,11],0x6,0x801002004008010010,277⟩,
  ⟨[16,13,12,8],0x6,0x801002004008010010,278⟩,
  ⟨[16,13,12,9],0x6,0x801002004008010010,279⟩,
  ⟨[16,13,12,10],0x6,0x2801002004008010010,280⟩,
  ⟨[16,13,12,11],0x5,0x1002004008010010,281⟩,
  ⟨[16,13,12,12],0x5,0x5002004008010010,282⟩,
  ⟨[16,13,13,8],0x6,0x801002004008010010,283⟩,
  ⟨[16,13,13,9],0x6,0x801002004008010010,284⟩,
  ⟨[16,13,13,10],0x5,0x1002004008010010,285⟩,
  ⟨[16,13,13,11],0x5,0x1002004008010010,286⟩,
  ⟨[16,13,13,12],0x5,0x5002004008010010,287⟩,
  ⟨[16,13,13,13],0x5,0x5002004008010010,288⟩,
  ⟨[16,14,10,10],0x6,0x801002004008010010,289⟩]
def gateData70 : Array RowGate := #[
  ⟨[16,14,11,9],0x6,0x801002004008010010,290⟩,
  ⟨[16,14,11,10],0x6,0x801002004008010010,291⟩,
  ⟨[16,14,11,11],0x5,0x1002004008010010,292⟩,
  ⟨[16,14,12,8],0x6,0x801002004008010010,293⟩,
  ⟨[16,14,12,9],0x6,0x801002004008010010,294⟩,
  ⟨[16,14,12,10],0x5,0x1002004008010010,295⟩,
  ⟨[16,14,12,11],0x5,0x1002004008010010,296⟩,
  ⟨[16,14,12,12],0x5,0x5002004008010010,297⟩,
  ⟨[16,14,13,8],0x6,0x801002004008010010,298⟩,
  ⟨[16,14,13,9],0x5,0x1002004008010010,299⟩,
  ⟨[16,14,13,10],0x5,0x1002004008010010,300⟩,
  ⟨[16,14,13,11],0x5,0x1002004008010010,301⟩,
  ⟨[16,14,13,12],0x5,0x5002004008010010,302⟩,
  ⟨[16,14,13,13],0x5,0x5002004008010010,303⟩,
  ⟨[16,14,14,7],0x6,0x801002004008010010,304⟩,
  ⟨[16,14,14,8],0x5,0x1002004008010010,305⟩]
def gateData71 : Array RowGate := #[
  ⟨[16,14,14,9],0x5,0x1002004008010010,306⟩,
  ⟨[16,14,14,10],0x5,0x5002004008010010,307⟩,
  ⟨[16,14,14,11],0x5,0x5002004008010010,308⟩,
  ⟨[16,14,14,12],0x5,0x500a004008010010,309⟩,
  ⟨[16,14,14,13],0x4,0x2004008010010,310⟩,
  ⟨[16,14,14,14],0x4,0xa004008010010,311⟩,
  ⟨[16,15,10,10],0x6,0x801002004008010010,312⟩,
  ⟨[16,15,11,9],0x6,0x801002004008010010,313⟩,
  ⟨[16,15,11,10],0x5,0x1002004008010010,314⟩,
  ⟨[16,15,11,11],0x5,0x1002004008010010,315⟩,
  ⟨[16,15,12,8],0x6,0x801002004008010010,316⟩,
  ⟨[16,15,12,9],0x5,0x1002004008010010,317⟩,
  ⟨[16,15,12,10],0x5,0x1002004008010010,318⟩,
  ⟨[16,15,12,11],0x5,0x5002004008010010,319⟩,
  ⟨[16,15,12,12],0x5,0x5002004008010010,320⟩,
  ⟨[16,15,13,8],0x5,0x1002004008010010,321⟩]
def gateData72 : Array RowGate := #[
  ⟨[16,15,13,9],0x5,0x1002004008010010,322⟩,
  ⟨[16,15,13,10],0x5,0x5002004008010010,323⟩,
  ⟨[16,15,13,11],0x5,0x5002004008010010,324⟩,
  ⟨[16,15,13,12],0x5,0x5002004008010010,325⟩,
  ⟨[16,15,13,13],0x4,0x2004008010010,326⟩,
  ⟨[16,15,14,7],0x5,0x1002004008010010,327⟩,
  ⟨[16,15,14,8],0x5,0x1002004008010010,328⟩,
  ⟨[16,15,14,9],0x5,0x1002004008010010,329⟩,
  ⟨[16,15,14,10],0x5,0x5002004008010010,330⟩,
  ⟨[16,15,14,11],0x5,0x5002004008010010,331⟩,
  ⟨[16,15,14,12],0x4,0x2004008010010,332⟩,
  ⟨[16,15,14,13],0x4,0xa004008010010,333⟩,
  ⟨[16,15,14,14],0x4,0xa004008010010,334⟩,
  ⟨[16,15,15,7],0x5,0x1002004008010010,335⟩,
  ⟨[16,15,15,8],0x5,0x1002004008010010,336⟩,
  ⟨[16,15,15,9],0x5,0x5002004008010010,337⟩]
def gateData73 : Array RowGate := #[
  ⟨[16,15,15,10],0x5,0x5002004008010010,338⟩,
  ⟨[16,15,15,11],0x4,0x2004008010010,339⟩,
  ⟨[16,15,15,12],0x4,0xa004008010010,340⟩,
  ⟨[16,15,15,13],0x4,0xa004008010010,341⟩,
  ⟨[16,15,15,14],0x4,0xa004008010010,342⟩,
  ⟨[16,15,15,15],0x4,0xa014008010010,343⟩,
  ⟨[16,16,10,10],0x5,0x1002004008010010,344⟩,
  ⟨[16,16,11,9],0x5,0x1002004008010010,345⟩,
  ⟨[16,16,11,10],0x5,0x1002004008010010,346⟩,
  ⟨[16,16,11,11],0x5,0x1002004008010010,347⟩,
  ⟨[16,16,12,8],0x5,0x1002004008010010,348⟩,
  ⟨[16,16,12,9],0x5,0x1002004008010010,349⟩,
  ⟨[16,16,12,10],0x5,0x1002004008010010,350⟩,
  ⟨[16,16,12,11],0x5,0x5002004008010010,351⟩,
  ⟨[16,16,12,12],0x5,0x5002004008010010,352⟩,
  ⟨[16,16,13,8],0x5,0x1002004008010010,353⟩]
def gateData74 : Array RowGate := #[
  ⟨[16,16,13,9],0x5,0x1002004008010010,354⟩,
  ⟨[16,16,13,10],0x5,0x5002004008010010,355⟩,
  ⟨[16,16,13,11],0x5,0x1002004008010010,356⟩,
  ⟨[16,16,13,12],0x4,0x2004008010010,357⟩,
  ⟨[16,16,13,13],0x4,0x2004008010010,358⟩,
  ⟨[16,16,14,7],0x5,0x1002004008010010,359⟩,
  ⟨[16,16,14,8],0x5,0x1002004008010010,360⟩,
  ⟨[16,16,14,9],0x5,0x5002004008010010,361⟩,
  ⟨[16,16,14,10],0x5,0x5002004008010010,362⟩,
  ⟨[16,16,14,11],0x4,0x2004008010010,363⟩,
  ⟨[16,16,14,12],0x4,0xa004008010010,364⟩,
  ⟨[16,16,14,13],0x4,0xa004008010010,365⟩,
  ⟨[16,16,14,14],0x4,0xa004008010010,366⟩,
  ⟨[16,16,15,7],0x5,0x1002004008010010,367⟩,
  ⟨[16,16,15,8],0x5,0x5002004008010010,368⟩,
  ⟨[16,16,15,9],0x5,0x1002004008010010,369⟩]
def gateData75 : Array RowGate := #[
  ⟨[16,16,15,10],0x4,0x2004008010010,370⟩,
  ⟨[16,16,15,11],0x4,0x2004008010010,371⟩,
  ⟨[16,16,15,12],0x4,0xa004008010010,372⟩,
  ⟨[16,16,15,13],0x4,0xa004008010010,373⟩,
  ⟨[16,16,15,14],0x4,0xa014008010010,374⟩,
  ⟨[16,16,15,15],0x3,0x14008010010,375⟩,
  ⟨[16,16,16,6],0x5,0x1002004008010010,376⟩,
  ⟨[16,16,16,7],0x5,0x1002004008010010,377⟩,
  ⟨[16,16,16,8],0x5,0x1002004008010010,378⟩,
  ⟨[16,16,16,9],0x4,0x2004008010010,379⟩,
  ⟨[16,16,16,10],0x4,0x2004008010010,380⟩,
  ⟨[16,16,16,11],0x4,0xa004008010010,381⟩,
  ⟨[16,16,16,12],0x4,0xa004008010010,382⟩,
  ⟨[16,16,16,13],0x4,0xa004008010010,383⟩,
  ⟨[16,16,16,14],0x3,0x14008010010,384⟩,
  ⟨[16,16,16,15],0x3,0x14008010010,385⟩]
def gateData76 : Array RowGate := #[
  ⟨[17,10,10,10],0x7,0x400801002004008010010,260⟩,
  ⟨[17,11,10,10],0x6,0x801002004008010010,261⟩,
  ⟨[17,11,11,9],0x6,0x801002004008010010,262⟩,
  ⟨[17,11,11,10],0x6,0x801002004008010010,263⟩,
  ⟨[17,11,11,11],0x6,0x801002004008010010,264⟩,
  ⟨[17,12,10,10],0x6,0x801002004008010010,265⟩,
  ⟨[17,12,11,9],0x6,0x801002004008010010,266⟩,
  ⟨[17,12,11,10],0x6,0x801002004008010010,267⟩,
  ⟨[17,12,11,11],0x6,0x801002004008010010,268⟩,
  ⟨[17,12,12,8],0x6,0x801002004008010010,269⟩,
  ⟨[17,12,12,9],0x6,0x801002004008010010,270⟩,
  ⟨[17,12,12,10],0x6,0x801002004008010010,271⟩,
  ⟨[17,12,12,11],0x5,0x1002004008010010,272⟩,
  ⟨[17,12,12,12],0x5,0x1002004008010010,273⟩,
  ⟨[17,13,10,10],0x6,0x801002004008010010,274⟩,
  ⟨[17,13,11,9],0x6,0x801002004008010010,275⟩]
def gateData77 : Array RowGate := #[
  ⟨[17,13,11,10],0x6,0x801002004008010010,276⟩,
  ⟨[17,13,11,11],0x5,0x1002004008010010,277⟩,
  ⟨[17,13,12,8],0x6,0x801002004008010010,278⟩,
  ⟨[17,13,12,9],0x6,0x801002004008010010,279⟩,
  ⟨[17,13,12,10],0x5,0x1002004008010010,280⟩,
  ⟨[17,13,12,11],0x5,0x1002004008010010,281⟩,
  ⟨[17,13,12,12],0x5,0x5002004008010010,282⟩,
  ⟨[17,13,13,8],0x6,0x801002004008010010,283⟩,
  ⟨[17,13,13,9],0x5,0x1002004008010010,284⟩,
  ⟨[17,13,13,10],0x5,0x1002004008010010,285⟩,
  ⟨[17,13,13,11],0x5,0x1002004008010010,286⟩,
  ⟨[17,13,13,12],0x5,0x5002004008010010,287⟩,
  ⟨[17,13,13,13],0x5,0x5002004008010010,288⟩,
  ⟨[17,14,10,10],0x6,0x801002004008010010,289⟩,
  ⟨[17,14,11,9],0x6,0x801002004008010010,290⟩,
  ⟨[17,14,11,10],0x5,0x1002004008010010,291⟩]
def gateData78 : Array RowGate := #[
  ⟨[17,14,11,11],0x5,0x1002004008010010,292⟩,
  ⟨[17,14,12,8],0x6,0x801002004008010010,293⟩,
  ⟨[17,14,12,9],0x5,0x1002004008010010,294⟩,
  ⟨[17,14,12,10],0x5,0x1002004008010010,295⟩,
  ⟨[17,14,12,11],0x5,0x1002004008010010,296⟩,
  ⟨[17,14,12,12],0x5,0x5002004008010010,297⟩,
  ⟨[17,14,13,8],0x5,0x1002004008010010,298⟩,
  ⟨[17,14,13,9],0x5,0x1002004008010010,299⟩,
  ⟨[17,14,13,10],0x5,0x1002004008010010,300⟩,
  ⟨[17,14,13,11],0x5,0x1002004008010010,301⟩,
  ⟨[17,14,13,12],0x5,0x5002004008010010,302⟩,
  ⟨[17,14,13,13],0x4,0x2004008010010,303⟩,
  ⟨[17,14,14,7],0x5,0x1002004008010010,304⟩,
  ⟨[17,14,14,8],0x5,0x1002004008010010,305⟩,
  ⟨[17,14,14,9],0x5,0x1002004008010010,306⟩,
  ⟨[17,14,14,10],0x5,0x5002004008010010,307⟩]
def gateData79 : Array RowGate := #[
  ⟨[17,14,14,11],0x5,0x5002004008010010,308⟩,
  ⟨[17,14,14,12],0x4,0xa004008010010,309⟩,
  ⟨[17,14,14,13],0x4,0xa004008010010,310⟩,
  ⟨[17,14,14,14],0x4,0xa004008010010,311⟩,
  ⟨[17,15,10,10],0x5,0x1002004008010010,312⟩,
  ⟨[17,15,11,9],0x5,0x1002004008010010,313⟩,
  ⟨[17,15,11,10],0x5,0x1002004008010010,314⟩,
  ⟨[17,15,11,11],0x5,0x1002004008010010,315⟩,
  ⟨[17,15,12,8],0x5,0x1002004008010010,316⟩,
  ⟨[17,15,12,9],0x5,0x1002004008010010,317⟩,
  ⟨[17,15,12,10],0x5,0x1002004008010010,318⟩,
  ⟨[17,15,12,11],0x5,0x5002004008010010,319⟩,
  ⟨[17,15,12,12],0x5,0x5002004008010010,320⟩,
  ⟨[17,15,13,8],0x5,0x1002004008010010,321⟩,
  ⟨[17,15,13,9],0x5,0x1002004008010010,322⟩,
  ⟨[17,15,13,10],0x5,0x5002004008010010,323⟩]
def gateData80 : Array RowGate := #[
  ⟨[17,15,13,11],0x5,0x5002004008010010,324⟩,
  ⟨[17,15,13,12],0x4,0x2004008010010,325⟩,
  ⟨[17,15,13,13],0x4,0xa004008010010,326⟩,
  ⟨[17,15,14,7],0x5,0x1002004008010010,327⟩,
  ⟨[17,15,14,8],0x5,0x1002004008010010,328⟩,
  ⟨[17,15,14,9],0x5,0x1002004008010010,329⟩,
  ⟨[17,15,14,10],0x5,0x5002004008010010,330⟩,
  ⟨[17,15,14,11],0x4,0x2004008010010,331⟩,
  ⟨[17,15,14,12],0x4,0xa004008010010,332⟩,
  ⟨[17,15,14,13],0x4,0xa004008010010,333⟩,
  ⟨[17,15,14,14],0x4,0xa004008010010,334⟩,
  ⟨[17,15,15,7],0x5,0x1002004008010010,335⟩,
  ⟨[17,15,15,8],0x5,0x1002004008010010,336⟩,
  ⟨[17,15,15,9],0x5,0x5002004008010010,337⟩,
  ⟨[17,15,15,10],0x4,0x2004008010010,338⟩,
  ⟨[17,15,15,11],0x4,0xa004008010010,339⟩]
def gateData81 : Array RowGate := #[
  ⟨[17,15,15,12],0x4,0xa004008010010,340⟩,
  ⟨[17,15,15,13],0x4,0xa004008010010,341⟩,
  ⟨[17,15,15,14],0x4,0x4e004008010010,342⟩,
  ⟨[17,16,10,10],0x5,0x1002004008010010,344⟩,
  ⟨[17,16,11,9],0x5,0x1002004008010010,345⟩,
  ⟨[17,16,11,10],0x5,0x1002004008010010,346⟩,
  ⟨[17,16,11,11],0x5,0x1002004008010010,347⟩,
  ⟨[17,16,12,8],0x5,0x1002004008010010,348⟩,
  ⟨[17,16,12,9],0x5,0x1002004008010010,349⟩,
  ⟨[17,16,12,10],0x5,0x1002004008010010,350⟩,
  ⟨[17,16,12,11],0x5,0x5002004008010010,351⟩,
  ⟨[17,16,12,12],0x4,0x2004008010010,352⟩,
  ⟨[17,16,13,8],0x5,0x1002004008010010,353⟩,
  ⟨[17,16,13,9],0x5,0x1002004008010010,354⟩,
  ⟨[17,16,13,10],0x5,0x5002004008010010,355⟩,
  ⟨[17,16,13,11],0x4,0x2004008010010,356⟩]
def gateData82 : Array RowGate := #[
  ⟨[17,16,13,12],0x4,0xa004008010010,357⟩,
  ⟨[17,16,13,13],0x4,0x2004008010010,358⟩,
  ⟨[17,16,14,7],0x5,0x1002004008010010,359⟩,
  ⟨[17,16,14,8],0x5,0x1002004008010010,360⟩,
  ⟨[17,16,14,9],0x5,0x5002004008010010,361⟩,
  ⟨[17,16,14,10],0x4,0x2004008010010,362⟩,
  ⟨[17,16,14,11],0x4,0x2004008010010,363⟩,
  ⟨[17,16,14,12],0x4,0xa004008010010,364⟩,
  ⟨[17,16,14,13],0x4,0xa004008010010,365⟩,
  ⟨[17,16,14,14],0x4,0xa004008010010,366⟩,
  ⟨[17,16,15,7],0x5,0x1002004008010010,367⟩,
  ⟨[17,16,15,8],0x5,0x5002004008010010,368⟩,
  ⟨[17,16,15,9],0x4,0x2004008010010,369⟩,
  ⟨[17,16,15,10],0x4,0xa004008010010,370⟩,
  ⟨[17,16,15,11],0x4,0x2004008010010,371⟩,
  ⟨[17,16,15,12],0x4,0xa004008010010,372⟩]
def gateData83 : Array RowGate := #[
  ⟨[17,16,15,13],0x4,0xa004008010010,373⟩,
  ⟨[17,16,16,6],0x5,0x1002004008010010,376⟩,
  ⟨[17,16,16,7],0x5,0x1002004008010010,377⟩,
  ⟨[17,16,16,8],0x4,0x2004008010010,378⟩,
  ⟨[17,16,16,9],0x4,0x2004008010010,379⟩,
  ⟨[17,16,16,10],0x4,0x2004008010010,380⟩,
  ⟨[17,16,16,11],0x4,0xa004008010010,381⟩,
  ⟨[17,16,16,12],0x4,0xa004008010010,382⟩,
  ⟨[17,17,10,10],0x5,0x1002004008010010,387⟩,
  ⟨[17,17,11,9],0x5,0x1002004008010010,388⟩,
  ⟨[17,17,11,10],0x5,0x1002004008010010,389⟩,
  ⟨[17,17,11,11],0x5,0x5002004008010010,390⟩,
  ⟨[17,17,12,8],0x5,0x1002004008010010,391⟩,
  ⟨[17,17,12,9],0x5,0x1002004008010010,392⟩,
  ⟨[17,17,12,10],0x5,0x5002004008010010,393⟩,
  ⟨[17,17,12,11],0x4,0x2004008010010,394⟩]
def gateData84 : Array RowGate := #[
  ⟨[17,17,12,12],0x4,0xa004008010010,395⟩,
  ⟨[17,17,13,8],0x5,0x1002004008010010,396⟩,
  ⟨[17,17,13,9],0x5,0x1002004008010010,397⟩,
  ⟨[17,17,13,10],0x4,0x2004008010010,398⟩,
  ⟨[17,17,13,11],0x4,0x2004008010010,399⟩,
  ⟨[17,17,13,12],0x4,0x2004008010010,400⟩,
  ⟨[17,17,13,13],0x4,0xa004008010010,401⟩,
  ⟨[17,17,14,7],0x5,0x1002004008010010,402⟩,
  ⟨[17,17,14,8],0x5,0x1002004008010010,403⟩,
  ⟨[17,17,14,9],0x4,0x2004008010010,404⟩,
  ⟨[17,17,14,10],0x4,0x2004008010010,405⟩,
  ⟨[17,17,14,11],0x4,0x2004008010010,406⟩,
  ⟨[17,17,14,12],0x4,0xa004008010010,407⟩,
  ⟨[17,17,14,13],0x4,0xa004008010010,408⟩,
  ⟨[17,17,15,7],0x5,0x1002004008010010,410⟩,
  ⟨[17,17,15,8],0x4,0x2004008010010,411⟩]
def gateData85 : Array RowGate := #[
  ⟨[17,17,15,9],0x4,0x2004008010010,412⟩,
  ⟨[17,17,15,10],0x4,0x2004008010010,413⟩,
  ⟨[17,17,15,11],0x4,0xa004008010010,414⟩,
  ⟨[17,17,15,12],0x4,0xa004008010010,415⟩,
  ⟨[17,17,16,6],0x5,0x5002004008010010,419⟩,
  ⟨[17,17,16,7],0x4,0x2004008010010,420⟩,
  ⟨[17,17,16,8],0x4,0x2004008010010,421⟩,
  ⟨[17,17,16,9],0x4,0x2004008010010,422⟩,
  ⟨[17,17,16,10],0x4,0xa004008010010,423⟩,
  ⟨[17,17,16,11],0x4,0xa004008010010,424⟩,
  ⟨[17,17,17,6],0x4,0x2004008010010,430⟩,
  ⟨[17,17,17,7],0x4,0x2004008010010,431⟩,
  ⟨[17,17,17,8],0x4,0x2004008010010,432⟩,
  ⟨[17,17,17,9],0x4,0x2004008010010,433⟩,
  ⟨[17,17,17,10],0x4,0xa004008010010,434⟩,
  ⟨[18,10,10,10],0x6,0x801002004008010010,260⟩]
def gateData86 : Array RowGate := #[
  ⟨[18,11,10,10],0x6,0x801002004008010010,261⟩,
  ⟨[18,11,11,9],0x6,0x801002004008010010,262⟩,
  ⟨[18,11,11,10],0x6,0x801002004008010010,263⟩,
  ⟨[18,11,11,11],0x6,0x801002004008010010,264⟩,
  ⟨[18,12,10,10],0x6,0x801002004008010010,265⟩,
  ⟨[18,12,11,9],0x6,0x801002004008010010,266⟩,
  ⟨[18,12,11,10],0x6,0x801002004008010010,267⟩,
  ⟨[18,12,11,11],0x5,0x1002004008010010,268⟩,
  ⟨[18,12,12,8],0x6,0x801002004008010010,269⟩,
  ⟨[18,12,12,9],0x6,0x801002004008010010,270⟩,
  ⟨[18,12,12,10],0x5,0x1002004008010010,271⟩,
  ⟨[18,12,12,11],0x5,0x1002004008010010,272⟩,
  ⟨[18,12,12,12],0x5,0x5002004008010010,273⟩,
  ⟨[18,13,10,10],0x6,0x801002004008010010,274⟩,
  ⟨[18,13,11,9],0x6,0x801002004008010010,275⟩,
  ⟨[18,13,11,10],0x5,0x1002004008010010,276⟩]
def gateData87 : Array RowGate := #[
  ⟨[18,13,11,11],0x5,0x1002004008010010,277⟩,
  ⟨[18,13,12,8],0x6,0x801002004008010010,278⟩,
  ⟨[18,13,12,9],0x5,0x1002004008010010,279⟩,
  ⟨[18,13,12,10],0x5,0x1002004008010010,280⟩,
  ⟨[18,13,12,11],0x5,0x5002004008010010,281⟩,
  ⟨[18,13,12,12],0x5,0x5002004008010010,282⟩,
  ⟨[18,13,13,8],0x5,0x1002004008010010,283⟩,
  ⟨[18,13,13,9],0x5,0x1002004008010010,284⟩,
  ⟨[18,13,13,10],0x5,0x5002004008010010,285⟩,
  ⟨[18,13,13,11],0x5,0x1002004008010010,286⟩,
  ⟨[18,13,13,12],0x5,0x5002004008010010,287⟩,
  ⟨[18,13,13,13],0x4,0x2004008010010,288⟩,
  ⟨[18,14,10,10],0x5,0x1002004008010010,289⟩,
  ⟨[18,14,11,9],0x5,0x1002004008010010,290⟩,
  ⟨[18,14,11,10],0x5,0x1002004008010010,291⟩,
  ⟨[18,14,11,11],0x5,0x1002004008010010,292⟩]
def gateData88 : Array RowGate := #[
  ⟨[18,14,12,8],0x5,0x1002004008010010,293⟩,
  ⟨[18,14,12,9],0x5,0x1002004008010010,294⟩,
  ⟨[18,14,12,10],0x5,0x1002004008010010,295⟩,
  ⟨[18,14,12,11],0x5,0x1002004008010010,296⟩,
  ⟨[18,14,12,12],0x5,0x5002004008010010,297⟩,
  ⟨[18,14,13,8],0x5,0x1002004008010010,298⟩,
  ⟨[18,14,13,9],0x5,0x1002004008010010,299⟩,
  ⟨[18,14,13,10],0x5,0x1002004008010010,300⟩,
  ⟨[18,14,13,11],0x5,0x1002004008010010,301⟩,
  ⟨[18,14,13,12],0x4,0x2004008010010,302⟩,
  ⟨[18,14,13,13],0x4,0x2004008010010,303⟩,
  ⟨[18,14,14,7],0x5,0x1002004008010010,304⟩,
  ⟨[18,14,14,8],0x5,0x1002004008010010,305⟩,
  ⟨[18,14,14,9],0x5,0x1002004008010010,306⟩,
  ⟨[18,14,14,10],0x5,0x5002004008010010,307⟩,
  ⟨[18,14,14,11],0x4,0x2004008010010,308⟩]
def gateData89 : Array RowGate := #[
  ⟨[18,14,14,12],0x4,0xa004008010010,309⟩,
  ⟨[18,14,14,13],0x4,0xa004008010010,310⟩,
  ⟨[18,15,10,10],0x5,0x1002004008010010,312⟩,
  ⟨[18,15,11,9],0x5,0x1002004008010010,313⟩,
  ⟨[18,15,11,10],0x5,0x1002004008010010,314⟩,
  ⟨[18,15,11,11],0x5,0x1002004008010010,315⟩,
  ⟨[18,15,12,8],0x5,0x1002004008010010,316⟩,
  ⟨[18,15,12,9],0x5,0x1002004008010010,317⟩,
  ⟨[18,15,12,10],0x5,0x1002004008010010,318⟩,
  ⟨[18,15,12,11],0x5,0x5002004008010010,319⟩,
  ⟨[18,15,12,12],0x4,0x2004008010010,320⟩,
  ⟨[18,15,13,8],0x5,0x1002004008010010,321⟩,
  ⟨[18,15,13,9],0x5,0x1002004008010010,322⟩,
  ⟨[18,15,13,10],0x5,0x5002004008010010,323⟩,
  ⟨[18,15,13,11],0x4,0x2004008010010,324⟩,
  ⟨[18,15,13,12],0x4,0x2004008010010,325⟩]
def gateData90 : Array RowGate := #[
  ⟨[18,15,13,13],0x4,0xa004008010010,326⟩,
  ⟨[18,15,14,7],0x5,0x1002004008010010,327⟩,
  ⟨[18,15,14,8],0x5,0x1002004008010010,328⟩,
  ⟨[18,15,14,9],0x5,0x1002004008010010,329⟩,
  ⟨[18,15,14,10],0x4,0x2004008010010,330⟩,
  ⟨[18,15,14,11],0x4,0x2004008010010,331⟩,
  ⟨[18,15,14,12],0x4,0xa004008010010,332⟩,
  ⟨[18,15,15,7],0x5,0x1002004008010010,335⟩,
  ⟨[18,15,15,8],0x5,0x1002004008010010,336⟩,
  ⟨[18,15,15,9],0x4,0x2004008010010,337⟩,
  ⟨[18,15,15,10],0x4,0x2004008010010,338⟩,
  ⟨[18,15,15,11],0x4,0xa004008010010,339⟩,
  ⟨[18,16,10,10],0x5,0x1002004008010010,344⟩,
  ⟨[18,16,11,9],0x5,0x1002004008010010,345⟩,
  ⟨[18,16,11,10],0x5,0x1002004008010010,346⟩,
  ⟨[18,16,11,11],0x5,0x1002004008010010,347⟩]
def gateData91 : Array RowGate := #[
  ⟨[18,16,12,8],0x5,0x1002004008010010,348⟩,
  ⟨[18,16,12,9],0x5,0x1002004008010010,349⟩,
  ⟨[18,16,12,10],0x5,0x1002004008010010,350⟩,
  ⟨[18,16,12,11],0x4,0x2004008010010,351⟩,
  ⟨[18,16,12,12],0x4,0x2004008010010,352⟩,
  ⟨[18,16,13,8],0x5,0x1002004008010010,353⟩,
  ⟨[18,16,13,9],0x5,0x1002004008010010,354⟩,
  ⟨[18,16,13,10],0x4,0x2004008010010,355⟩,
  ⟨[18,16,13,11],0x4,0x2004008010010,356⟩,
  ⟨[18,16,13,12],0x4,0xa004008010010,357⟩,
  ⟨[18,16,14,7],0x5,0x1002004008010010,359⟩,
  ⟨[18,16,14,8],0x5,0x1002004008010010,360⟩,
  ⟨[18,16,14,9],0x4,0x2004008010010,361⟩,
  ⟨[18,16,14,10],0x4,0x2004008010010,362⟩,
  ⟨[18,16,14,11],0x4,0x2004008010010,363⟩,
  ⟨[18,16,15,7],0x5,0x1002004008010010,367⟩]
def gateData92 : Array RowGate := #[
  ⟨[18,16,15,8],0x4,0x2004008010010,368⟩,
  ⟨[18,16,15,9],0x4,0x2004008010010,369⟩,
  ⟨[18,16,15,10],0x4,0xa004008010010,370⟩,
  ⟨[18,16,16,6],0x5,0x1002004008010010,376⟩,
  ⟨[18,16,16,7],0x4,0x2004008010010,377⟩,
  ⟨[18,16,16,8],0x4,0x2004008010010,378⟩,
  ⟨[18,16,16,9],0x4,0x2004008010010,379⟩,
  ⟨[18,17,10,10],0x5,0x1002004008010010,387⟩,
  ⟨[18,17,11,9],0x5,0x1002004008010010,388⟩,
  ⟨[18,17,11,10],0x5,0x1002004008010010,389⟩,
  ⟨[18,17,11,11],0x4,0x2004008010010,390⟩,
  ⟨[18,17,12,8],0x5,0x1002004008010010,391⟩,
  ⟨[18,17,12,9],0x5,0x1002004008010010,392⟩,
  ⟨[18,17,12,10],0x4,0x2004008010010,393⟩,
  ⟨[18,17,12,11],0x4,0x2004008010010,394⟩,
  ⟨[18,17,12,12],0x4,0xa004008010010,395⟩]
def gateData93 : Array RowGate := #[
  ⟨[18,17,13,8],0x5,0x1002004008010010,396⟩,
  ⟨[18,17,13,9],0x4,0x2004008010010,397⟩,
  ⟨[18,17,13,10],0x4,0x2004008010010,398⟩,
  ⟨[18,17,13,11],0x4,0x2004008010010,399⟩,
  ⟨[18,17,14,7],0x5,0x1002004008010010,402⟩,
  ⟨[18,17,14,8],0x4,0x2004008010010,403⟩,
  ⟨[18,17,14,9],0x4,0x2004008010010,404⟩,
  ⟨[18,17,14,10],0x4,0x2004008010010,405⟩,
  ⟨[18,17,15,7],0x4,0x2004008010010,410⟩,
  ⟨[18,17,15,8],0x4,0x2004008010010,411⟩,
  ⟨[18,17,15,9],0x4,0x2004008010010,412⟩,
  ⟨[18,17,16,6],0x4,0x2004008010010,419⟩,
  ⟨[18,17,16,7],0x4,0x2004008010010,420⟩,
  ⟨[18,17,16,8],0x4,0x2004008010010,421⟩,
  ⟨[18,17,17,6],0x4,0x2004008010010,430⟩,
  ⟨[18,17,17,7],0x4,0x2004008010010,431⟩]
def gateData94 : Array RowGate := #[
  ⟨[18,18,10,10],0x5,0x1002004008010010,442⟩,
  ⟨[18,18,11,9],0x5,0x1002004008010010,443⟩,
  ⟨[18,18,11,10],0x4,0x2004008010010,444⟩,
  ⟨[18,18,11,11],0x4,0x2004008010010,445⟩,
  ⟨[18,18,12,8],0x5,0x1002004008010010,446⟩,
  ⟨[18,18,12,9],0x4,0x2004008010010,447⟩,
  ⟨[18,18,12,10],0x4,0x2004008010010,448⟩,
  ⟨[18,18,12,11],0x4,0x2004008010010,449⟩,
  ⟨[18,18,13,8],0x4,0x2004008010010,451⟩,
  ⟨[18,18,13,9],0x4,0x2004008010010,452⟩,
  ⟨[18,18,13,10],0x4,0xa004008010010,453⟩,
  ⟨[18,18,14,7],0x4,0x2004008010010,457⟩,
  ⟨[18,18,14,8],0x4,0x2004008010010,458⟩,
  ⟨[18,18,14,9],0x4,0x2004008010010,459⟩,
  ⟨[18,18,15,7],0x4,0x2004008010010,465⟩,
  ⟨[18,18,15,8],0x4,0x2004008010010,466⟩]
def gateData95 : Array RowGate := #[
  ⟨[18,18,16,6],0x4,0x2004008010010,474⟩,
  ⟨[18,18,16,7],0x4,0x2004008010010,475⟩,
  ⟨[18,18,17,6],0x4,0x2004008010010,485⟩,
  ⟨[19,10,10,10],0x6,0x801002004008010010,260⟩,
  ⟨[19,11,10,10],0x6,0x801002004008010010,261⟩,
  ⟨[19,11,11,9],0x6,0x801002004008010010,262⟩,
  ⟨[19,11,11,10],0x6,0x801002004008010010,263⟩,
  ⟨[19,11,11,11],0x5,0x1002004008010010,264⟩,
  ⟨[19,12,10,10],0x6,0x801002004008010010,265⟩,
  ⟨[19,12,11,9],0x6,0x801002004008010010,266⟩,
  ⟨[19,12,11,10],0x5,0x1002004008010010,267⟩,
  ⟨[19,12,11,11],0x5,0x1002004008010010,268⟩,
  ⟨[19,12,12,8],0x6,0x801002004008010010,269⟩,
  ⟨[19,12,12,9],0x5,0x1002004008010010,270⟩,
  ⟨[19,12,12,10],0x5,0x1002004008010010,271⟩,
  ⟨[19,12,12,11],0x5,0x1002004008010010,272⟩]
def gateData96 : Array RowGate := #[
  ⟨[19,12,12,12],0x5,0x5002004008010010,273⟩,
  ⟨[19,13,10,10],0x5,0x1002004008010010,274⟩,
  ⟨[19,13,11,9],0x5,0x1002004008010010,275⟩,
  ⟨[19,13,11,10],0x5,0x1002004008010010,276⟩,
  ⟨[19,13,11,11],0x5,0x1002004008010010,277⟩,
  ⟨[19,13,12,8],0x5,0x1002004008010010,278⟩,
  ⟨[19,13,12,9],0x5,0x1002004008010010,279⟩,
  ⟨[19,13,12,10],0x5,0x1002004008010010,280⟩,
  ⟨[19,13,12,11],0x5,0x5002004008010010,281⟩,
  ⟨[19,13,12,12],0x5,0x5002004008010010,282⟩,
  ⟨[19,13,13,8],0x5,0x1002004008010010,283⟩,
  ⟨[19,13,13,9],0x5,0x1002004008010010,284⟩,
  ⟨[19,13,13,10],0x5,0x5002004008010010,285⟩,
  ⟨[19,13,13,11],0x5,0x5002004008010010,286⟩,
  ⟨[19,13,13,12],0x4,0x2004008010010,287⟩,
  ⟨[19,14,10,10],0x5,0x1002004008010010,289⟩]
def gateData97 : Array RowGate := #[
  ⟨[19,14,11,9],0x5,0x1002004008010010,290⟩,
  ⟨[19,14,11,10],0x5,0x1002004008010010,291⟩,
  ⟨[19,14,11,11],0x5,0x1002004008010010,292⟩,
  ⟨[19,14,12,8],0x5,0x1002004008010010,293⟩,
  ⟨[19,14,12,9],0x5,0x1002004008010010,294⟩,
  ⟨[19,14,12,10],0x5,0x1002004008010010,295⟩,
  ⟨[19,14,12,11],0x5,0x5002004008010010,296⟩,
  ⟨[19,14,12,12],0x4,0x2004008010010,297⟩,
  ⟨[19,14,13,8],0x5,0x1002004008010010,298⟩,
  ⟨[19,14,13,9],0x5,0x1002004008010010,299⟩,
  ⟨[19,14,13,10],0x5,0x5002004008010010,300⟩,
  ⟨[19,14,13,11],0x4,0x2004008010010,301⟩,
  ⟨[19,14,14,7],0x5,0x1002004008010010,304⟩,
  ⟨[19,14,14,8],0x5,0x1002004008010010,305⟩,
  ⟨[19,14,14,9],0x5,0x5002004008010010,306⟩,
  ⟨[19,14,14,10],0x4,0x2004008010010,307⟩]
def gateData98 : Array RowGate := #[
  ⟨[19,15,10,10],0x5,0x1002004008010010,312⟩,
  ⟨[19,15,11,9],0x5,0x1002004008010010,313⟩,
  ⟨[19,15,11,10],0x5,0x1002004008010010,314⟩,
  ⟨[19,15,11,11],0x5,0x5002004008010010,315⟩,
  ⟨[19,15,12,8],0x5,0x1002004008010010,316⟩,
  ⟨[19,15,12,9],0x5,0x1002004008010010,317⟩,
  ⟨[19,15,12,10],0x5,0x5002004008010010,318⟩,
  ⟨[19,15,12,11],0x4,0x2004008010010,319⟩,
  ⟨[19,15,13,8],0x5,0x1002004008010010,321⟩,
  ⟨[19,15,13,9],0x5,0x1002004008010010,322⟩,
  ⟨[19,15,13,10],0x4,0x2004008010010,323⟩,
  ⟨[19,15,14,7],0x5,0x1002004008010010,327⟩,
  ⟨[19,15,14,8],0x5,0x1002004008010010,328⟩,
  ⟨[19,15,14,9],0x4,0x2004008010010,329⟩,
  ⟨[19,15,15,7],0x5,0x1002004008010010,335⟩,
  ⟨[19,15,15,8],0x4,0x2004008010010,336⟩]
def gateData99 : Array RowGate := #[
  ⟨[19,16,10,10],0x5,0x1002004008010010,344⟩,
  ⟨[19,16,11,9],0x5,0x1002004008010010,345⟩,
  ⟨[19,16,11,10],0x5,0x5002004008010010,346⟩,
  ⟨[19,16,11,11],0x4,0x2004008010010,347⟩,
  ⟨[19,16,12,8],0x5,0x1002004008010010,348⟩,
  ⟨[19,16,12,9],0x5,0x1002004008010010,349⟩,
  ⟨[19,16,12,10],0x4,0x2004008010010,350⟩,
  ⟨[19,16,13,8],0x5,0x1002004008010010,353⟩,
  ⟨[19,16,13,9],0x4,0x2004008010010,354⟩,
  ⟨[19,16,14,7],0x5,0x1002004008010010,359⟩,
  ⟨[19,16,14,8],0x4,0x2004008010010,360⟩,
  ⟨[19,16,15,7],0x4,0x2004008010010,367⟩,
  ⟨[19,16,16,6],0x4,0x2004008010010,376⟩,
  ⟨[19,17,10,10],0x5,0x5002004008010010,387⟩,
  ⟨[19,17,11,9],0x5,0x5002004008010010,388⟩,
  ⟨[19,17,11,10],0x4,0x2004008010010,389⟩]
def gateData100 : Array RowGate := #[
  ⟨[19,17,12,8],0x5,0x1002004008010010,391⟩,
  ⟨[19,17,12,9],0x4,0x2004008010010,392⟩,
  ⟨[19,17,13,8],0x4,0x2004008010010,396⟩,
  ⟨[19,17,14,7],0x4,0x2004008010010,402⟩,
  ⟨[19,18,10,10],0x4,0x2004008010010,442⟩,
  ⟨[19,18,11,9],0x4,0x2004008010010,443⟩,
  ⟨[19,18,12,8],0x4,0x2004008010010,446⟩,
  ⟨[20,10,10,10],0x6,0x801002004008010010,260⟩,
  ⟨[20,11,10,10],0x6,0x801002004008010010,261⟩,
  ⟨[20,11,11,9],0x6,0x801002004008010010,262⟩,
  ⟨[20,11,11,10],0x5,0x1002004008010010,263⟩,
  ⟨[20,11,11,11],0x5,0x1002004008010010,264⟩,
  ⟨[20,12,10,10],0x5,0x1002004008010010,265⟩,
  ⟨[20,12,11,9],0x5,0x1002004008010010,266⟩,
  ⟨[20,12,11,10],0x5,0x1002004008010010,267⟩,
  ⟨[20,12,11,11],0x5,0x1002004008010010,268⟩]
def gateData101 : Array RowGate := #[
  ⟨[20,12,12,8],0x5,0x1002004008010010,269⟩,
  ⟨[20,12,12,9],0x5,0x1002004008010010,270⟩,
  ⟨[20,12,12,10],0x5,0x1002004008010010,271⟩,
  ⟨[20,12,12,11],0x5,0x1002004008010010,272⟩,
  ⟨[20,13,10,10],0x5,0x1002004008010010,274⟩,
  ⟨[20,13,11,9],0x5,0x1002004008010010,275⟩,
  ⟨[20,13,11,10],0x5,0x1002004008010010,276⟩,
  ⟨[20,13,11,11],0x5,0x1002004008010010,277⟩,
  ⟨[20,13,12,8],0x5,0x1002004008010010,278⟩,
  ⟨[20,13,12,9],0x5,0x1002004008010010,279⟩,
  ⟨[20,13,12,10],0x5,0x1002004008010010,280⟩,
  ⟨[20,13,13,8],0x5,0x1002004008010010,283⟩,
  ⟨[20,13,13,9],0x5,0x1002004008010010,284⟩,
  ⟨[20,14,10,10],0x5,0x1002004008010010,289⟩,
  ⟨[20,14,11,9],0x5,0x1002004008010010,290⟩,
  ⟨[20,14,11,10],0x5,0x1002004008010010,291⟩]
def gateData102 : Array RowGate := #[
  ⟨[20,14,12,8],0x5,0x1002004008010010,293⟩,
  ⟨[20,14,12,9],0x5,0x1002004008010010,294⟩,
  ⟨[20,14,13,8],0x5,0x1002004008010010,298⟩,
  ⟨[20,14,14,7],0x5,0x1002004008010010,304⟩,
  ⟨[20,15,10,10],0x5,0x1002004008010010,312⟩,
  ⟨[20,15,11,9],0x5,0x1002004008010010,313⟩,
  ⟨[20,15,12,8],0x5,0x1002004008010010,316⟩,
  ⟨[21,10,10,10],0x6,0x801002004008010010,260⟩,
  ⟨[21,11,10,10],0x5,0x1002004008010010,261⟩,
  ⟨[21,11,11,9],0x5,0x1002004008010010,262⟩,
  ⟨[21,11,11,10],0x5,0x1002004008010010,263⟩,
  ⟨[21,12,10,10],0x5,0x1002004008010010,265⟩,
  ⟨[21,12,11,9],0x5,0x1002004008010010,266⟩,
  ⟨[21,12,12,8],0x5,0x1002004008010010,269⟩,
  ⟨[10,10,10,10,10],0x1147,0x210c01802604c098014028050020040080100b4007d0030,905⟩,
  ⟨[11,10,10,10,10],0x1107,0x4210821021042014028050020040080100a9007d0030,905⟩]
def gateData103 : Array RowGate := #[
  ⟨[11,11,10,10,10],0xc7,0x210210420140280500200400801006d0020,906⟩,
  ⟨[11,11,11,10,10],0xc7,0x2104c0420140280500200400801006d0020,907⟩,
  ⟨[11,11,11,11,9],0xc7,0x2104c0420140280500200400801006d0020,908⟩,
  ⟨[11,11,11,11,10],0xc6,0x600981300280500a0040080100620020,909⟩,
  ⟨[11,11,11,11,11],0xc6,0x600981300280500a0040080100620020,910⟩,
  ⟨[12,10,10,10,10],0x107,0x108210210420140280500200400801006d0020,905⟩,
  ⟨[12,11,10,10,10],0xc6,0x42042084028050020040080100620020,906⟩,
  ⟨[12,11,11,10,10],0xc6,0x42042084028050020040080100620020,907⟩,
  ⟨[12,11,11,11,9],0xc6,0x42042084028050020040080100620020,908⟩,
  ⟨[12,11,11,11,10],0xc6,0x610420840280500a0040080100620020,909⟩,
  ⟨[12,11,11,11,11],0x85,0x1081080500a0040080100570020,910⟩,
  ⟨[12,12,10,10,10],0xc6,0x610420840280500a0040080100620020,911⟩,
  ⟨[12,12,11,10,10],0x86,0x840841380500a0040080100620020,912⟩,
  ⟨[12,12,11,11,9],0xc6,0x610420840280500a0040080100620020,913⟩,
  ⟨[12,12,11,11,10],0x85,0x1081080500a0040080100570020,914⟩,
  ⟨[12,12,11,11,11],0x85,0x1841080500a0040080100570020,915⟩]
def gateData104 : Array RowGate := #[
  ⟨[12,12,12,10,10],0x85,0x1081080500a0040080100570020,916⟩,
  ⟨[12,12,12,11,9],0xc5,0xc21081080500a0040080100570020,917⟩,
  ⟨[12,12,12,11,10],0x85,0x1841080500a0040080100570020,918⟩,
  ⟨[12,12,12,11,11],0x85,0x1802600500a0040080100570020,919⟩,
  ⟨[12,12,12,12,8],0xc5,0xc21081080500a0040080100570020,920⟩,
  ⟨[12,12,12,12,9],0x85,0x1301080500a0040080100570020,921⟩,
  ⟨[12,12,12,12,10],0x85,0x1802600500a0040080100570020,922⟩,
  ⟨[12,12,12,12,11],0x84,0x3004c00a00400801004c0020,923⟩,
  ⟨[12,12,12,12,12],0x4,0xa014008010010,924⟩,
  ⟨[13,10,10,10,10],0xc7,0x110120240140280500200400801006d0020,905⟩,
  ⟨[13,11,10,10,10],0x5,0x500a004008010010,906⟩,
  ⟨[13,11,11,10,10],0xc5,0x840841080500a0040080100570020,907⟩,
  ⟨[13,11,11,11,9],0xc5,0x840841080500a0040080100570020,908⟩,
  ⟨[13,11,11,11,10],0xc5,0x1140841080500a0040080100570020,909⟩,
  ⟨[13,11,11,11,11],0x4,0xa004008010010,910⟩,
  ⟨[13,12,10,10,10],0x85,0x841080500a0040080100570020,911⟩]
def gateData105 : Array RowGate := #[
  ⟨[13,12,11,10,10],0x85,0x1081080500a0040080100570020,912⟩,
  ⟨[13,12,11,11,9],0xc5,0x1140841080500a0040080100570020,913⟩,
  ⟨[13,12,11,11,10],0x4,0xa004008010010,914⟩,
  ⟨[13,12,11,11,11],0x4,0xa004008010010,915⟩,
  ⟨[13,12,12,10,10],0x4,0xa004008010010,916⟩,
  ⟨[13,12,12,11,9],0x4,0xa004008010010,917⟩,
  ⟨[13,12,12,11,10],0x4,0xa004008010010,918⟩,
  ⟨[13,12,12,11,11],0x4,0xa004008010010,919⟩,
  ⟨[13,12,12,12,8],0x4,0xa004008010010,920⟩,
  ⟨[13,12,12,12,9],0x4,0xa004008010010,921⟩,
  ⟨[13,12,12,12,10],0x4,0xa004008010010,922⟩,
  ⟨[13,12,12,12,11],0x4,0xa004008010010,923⟩,
  ⟨[13,12,12,12,12],0x4,0xa014008010010,924⟩,
  ⟨[13,13,10,10,10],0x85,0x1081080500a0040080100570020,925⟩,
  ⟨[13,13,11,10,10],0x4,0xa004008010010,926⟩,
  ⟨[13,13,11,11,9],0x4,0xa004008010010,927⟩]
def gateData106 : Array RowGate := #[
  ⟨[13,13,11,11,10],0x4,0xa004008010010,928⟩,
  ⟨[13,13,11,11,11],0x4,0xa004008010010,929⟩,
  ⟨[13,13,12,10,10],0x4,0xa004008010010,930⟩,
  ⟨[13,13,12,11,9],0x4,0xa004008010010,931⟩,
  ⟨[13,13,12,11,10],0x4,0xa004008010010,932⟩,
  ⟨[13,13,12,11,11],0x4,0xa004008010010,933⟩,
  ⟨[13,13,12,12,8],0x4,0xa004008010010,934⟩,
  ⟨[13,13,12,12,9],0x4,0xa004008010010,935⟩,
  ⟨[13,13,12,12,10],0x4,0xa014008010010,936⟩,
  ⟨[13,13,12,12,11],0x4,0xa014008010010,937⟩,
  ⟨[13,13,12,12,12],0x3,0x14008010010,938⟩,
  ⟨[13,13,13,10,10],0x4,0xa004008010010,939⟩,
  ⟨[13,13,13,11,9],0x4,0xa004008010010,940⟩,
  ⟨[13,13,13,11,10],0x44,0x2100a00400801004c0020,941⟩,
  ⟨[13,13,13,11,11],0x4,0xa014008010010,942⟩,
  ⟨[13,13,13,12,8],0x4,0xa004008010010,943⟩]
def gateData107 : Array RowGate := #[
  ⟨[13,13,13,12,9],0x4,0xa004008010010,944⟩,
  ⟨[13,13,13,12,10],0x4,0xa014008010010,945⟩,
  ⟨[13,13,13,12,11],0x3,0x14008010010,946⟩,
  ⟨[13,13,13,12,12],0x3,0x14008010010,947⟩,
  ⟨[13,13,13,13,8],0x4,0xa004008010010,948⟩,
  ⟨[13,13,13,13,9],0x4,0xa014008010010,949⟩,
  ⟨[13,13,13,13,10],0x3,0x14008010010,950⟩,
  ⟨[13,13,13,13,11],0x3,0x14008010010,951⟩,
  ⟨[13,13,13,13,12],0x3,0x9c008010010,952⟩,
  ⟨[13,13,13,13,13],0x3,0x14008010010,953⟩,
  ⟨[13,14,14,14,14],0x2,0x28010010,1005⟩,
  ⟨[14,10,10,10,10],0x5,0x5002004008010010,905⟩,
  ⟨[14,11,10,10,10],0x5,0x500a004008010010,906⟩,
  ⟨[14,11,11,10,10],0x5,0x500a004008010010,907⟩,
  ⟨[14,11,11,11,9],0x5,0x500a004008010010,908⟩,
  ⟨[14,11,11,11,10],0x4,0xa004008010010,909⟩]
def gateData108 : Array RowGate := #[
  ⟨[14,11,11,11,11],0x4,0xa004008010010,910⟩,
  ⟨[14,12,10,10,10],0x5,0x500a004008010010,911⟩,
  ⟨[14,12,11,10,10],0x4,0xa004008010010,912⟩,
  ⟨[14,12,11,11,9],0x4,0xa004008010010,913⟩,
  ⟨[14,12,11,11,10],0x4,0xa004008010010,914⟩,
  ⟨[14,12,11,11,11],0x4,0xa014008010010,915⟩,
  ⟨[14,12,12,10,10],0x4,0xa004008010010,916⟩,
  ⟨[14,12,12,11,9],0x4,0xa004008010010,917⟩,
  ⟨[14,12,12,11,10],0x4,0xa014008010010,918⟩,
  ⟨[14,12,12,11,11],0x4,0xa004008010010,919⟩,
  ⟨[14,12,12,12,8],0x4,0xa004008010010,920⟩,
  ⟨[14,12,12,12,9],0x4,0xa004008010010,921⟩,
  ⟨[14,12,12,12,10],0x4,0xa004008010010,922⟩,
  ⟨[14,12,12,12,11],0x4,0xa004008010010,923⟩,
  ⟨[14,12,12,12,12],0x3,0x14008010010,924⟩,
  ⟨[14,13,10,10,10],0x4,0xa004008010010,925⟩]
def gateData109 : Array RowGate := #[
  ⟨[14,13,11,10,10],0x4,0xa014008010010,926⟩,
  ⟨[14,13,11,11,9],0x4,0xa004008010010,927⟩,
  ⟨[14,13,11,11,10],0x4,0xa014008010010,928⟩,
  ⟨[14,13,11,11,11],0x4,0xa004008010010,929⟩,
  ⟨[14,13,12,10,10],0x4,0xa014008010010,930⟩,
  ⟨[14,13,12,11,9],0x4,0xa014008010010,931⟩,
  ⟨[14,13,12,11,10],0x4,0xa004008010010,932⟩,
  ⟨[14,13,12,11,11],0x4,0xa004008010010,933⟩,
  ⟨[14,13,12,12,8],0x4,0xa004008010010,934⟩,
  ⟨[14,13,12,12,9],0x4,0xa004008010010,935⟩,
  ⟨[14,13,12,12,10],0x4,0x4e014008010010,936⟩,
  ⟨[14,13,12,12,11],0x3,0x14008010010,937⟩,
  ⟨[14,13,12,12,12],0x3,0x14008010010,938⟩,
  ⟨[14,13,13,10,10],0x4,0xa004008010010,939⟩,
  ⟨[14,13,13,11,9],0x4,0xa004008010010,940⟩,
  ⟨[14,13,13,11,10],0x44,0x2100a00400801004c0020,941⟩]
def gateData110 : Array RowGate := #[
  ⟨[14,13,13,11,11],0x3,0x14008010010,942⟩,
  ⟨[14,13,13,12,8],0x4,0xa004008010010,943⟩,
  ⟨[14,13,13,12,9],0x4,0xa004008010010,944⟩,
  ⟨[14,13,13,12,10],0x3,0x14008010010,945⟩,
  ⟨[14,13,13,12,11],0x3,0x14008010010,946⟩,
  ⟨[14,13,13,12,12],0x3,0x14008010010,947⟩,
  ⟨[14,13,13,13,8],0x4,0xa004008010010,948⟩,
  ⟨[14,13,13,13,9],0x3,0x14008010010,949⟩,
  ⟨[14,13,13,13,10],0x3,0x14008010010,950⟩,
  ⟨[14,13,13,13,11],0x3,0x14008010010,951⟩,
  ⟨[14,13,13,13,12],0x3,0x9c008010010,952⟩,
  ⟨[14,13,13,13,13],0x3,0x14008010010,953⟩,
  ⟨[14,14,10,10,10],0x4,0xa014008010010,954⟩,
  ⟨[14,14,11,10,10],0x4,0xa014008010010,955⟩,
  ⟨[14,14,11,11,9],0x4,0xa014008010010,956⟩,
  ⟨[14,14,11,11,10],0x4,0xa004008010010,957⟩]
def gateData111 : Array RowGate := #[
  ⟨[14,14,11,11,11],0x4,0x4e014008010010,958⟩,
  ⟨[14,14,12,10,10],0x4,0xa004008010010,959⟩,
  ⟨[14,14,12,11,9],0x4,0xa004008010010,960⟩,
  ⟨[14,14,12,11,10],0x44,0x2104e01400801004c0020,961⟩,
  ⟨[14,14,12,11,11],0x3,0x14008010010,962⟩,
  ⟨[14,14,12,12,8],0x4,0xa004008010010,963⟩,
  ⟨[14,14,12,12,9],0x4,0xa004008010010,964⟩,
  ⟨[14,14,12,12,10],0x3,0x14008010010,965⟩,
  ⟨[14,14,12,12,11],0x3,0x14008010010,966⟩,
  ⟨[14,14,12,12,12],0x3,0x9c008010010,967⟩,
  ⟨[14,14,13,10,10],0x4,0x4e014008010010,968⟩,
  ⟨[14,14,13,11,9],0x4,0xa004008010010,969⟩,
  ⟨[14,14,13,11,10],0x3,0x14008010010,970⟩,
  ⟨[14,14,13,11,11],0x3,0x14008010010,971⟩,
  ⟨[14,14,13,12,8],0x4,0xa004008010010,972⟩,
  ⟨[14,14,13,12,9],0x3,0x14008010010,973⟩]
def gateData112 : Array RowGate := #[
  ⟨[14,14,13,12,10],0x3,0x14008010010,974⟩,
  ⟨[14,14,13,12,11],0x3,0x14008010010,975⟩,
  ⟨[14,14,13,12,12],0x3,0x14008010010,976⟩,
  ⟨[14,14,13,13,8],0x3,0x14008010010,977⟩,
  ⟨[14,14,13,13,9],0x3,0x14008010010,978⟩,
  ⟨[14,14,13,13,10],0x3,0x9c008010010,979⟩,
  ⟨[14,14,13,13,11],0x3,0x14008010010,980⟩,
  ⟨[14,14,13,13,12],0x3,0x9c008010010,981⟩,
  ⟨[14,14,13,13,13],0x3,0x9c008010010,982⟩,
  ⟨[14,14,14,10,10],0x3,0x14008010010,983⟩,
  ⟨[14,14,14,11,9],0x3,0x14008010010,984⟩,
  ⟨[14,14,14,11,10],0x3,0x14008010010,985⟩,
  ⟨[14,14,14,11,11],0x3,0x14008010010,986⟩,
  ⟨[14,14,14,12,8],0x3,0x14008010010,987⟩,
  ⟨[14,14,14,12,9],0x3,0x14008010010,988⟩,
  ⟨[14,14,14,12,10],0x3,0x14008010010,989⟩]
def gateData113 : Array RowGate := #[
  ⟨[14,14,14,12,11],0x3,0x14008010010,990⟩,
  ⟨[14,14,14,12,12],0x3,0x9c008010010,991⟩,
  ⟨[14,14,14,13,8],0x3,0x14008010010,992⟩,
  ⟨[14,14,14,13,9],0x3,0x14008010010,993⟩,
  ⟨[14,14,14,13,10],0x3,0x14008010010,994⟩,
  ⟨[14,14,14,13,11],0x3,0x14008010010,995⟩,
  ⟨[14,14,14,14,7],0x3,0x14008010010,998⟩,
  ⟨[14,14,14,14,8],0x3,0x14008010010,999⟩,
  ⟨[14,14,14,14,9],0x3,0x14008010010,1000⟩,
  ⟨[14,14,14,14,10],0x3,0x9c008010010,1001⟩,
  ⟨[14,14,14,14,11],0x3,0x9c008010010,1002⟩,
  ⟨[15,10,10,10,10],0x5,0x5002004008010010,905⟩,
  ⟨[15,11,10,10,10],0x5,0x500a004008010010,906⟩,
  ⟨[15,11,11,10,10],0x4,0xa004008010010,907⟩,
  ⟨[15,11,11,11,9],0x4,0xa004008010010,908⟩,
  ⟨[15,11,11,11,10],0x4,0xa004008010010,909⟩]
def gateData114 : Array RowGate := #[
  ⟨[15,11,11,11,11],0x4,0xa004008010010,910⟩,
  ⟨[15,12,10,10,10],0x4,0xa004008010010,911⟩,
  ⟨[15,12,11,10,10],0x4,0xa004008010010,912⟩,
  ⟨[15,12,11,11,9],0x4,0xa004008010010,913⟩,
  ⟨[15,12,11,11,10],0x4,0xa004008010010,914⟩,
  ⟨[15,12,11,11,11],0x4,0xa014008010010,915⟩,
  ⟨[15,12,12,10,10],0x4,0xa004008010010,916⟩,
  ⟨[15,12,12,11,9],0x4,0xa004008010010,917⟩,
  ⟨[15,12,12,11,10],0x4,0xa014008010010,918⟩,
  ⟨[15,12,12,11,11],0x4,0xa014008010010,919⟩,
  ⟨[15,12,12,12,8],0x4,0xa004008010010,920⟩,
  ⟨[15,12,12,12,9],0x4,0xa004008010010,921⟩,
  ⟨[15,12,12,12,10],0x4,0xa014008010010,922⟩,
  ⟨[15,12,12,12,11],0x3,0x4008010010,923⟩,
  ⟨[15,12,12,12,12],0x3,0x14008010010,924⟩,
  ⟨[15,13,10,10,10],0x4,0xa004008010010,925⟩]
def gateData115 : Array RowGate := #[
  ⟨[15,13,11,10,10],0x4,0xa014008010010,926⟩,
  ⟨[15,13,11,11,9],0x4,0xa004008010010,927⟩,
  ⟨[15,13,11,11,10],0x4,0xa014008010010,928⟩,
  ⟨[15,13,11,11,11],0x4,0xa014008010010,929⟩,
  ⟨[15,13,12,10,10],0x4,0xa014008010010,930⟩,
  ⟨[15,13,12,11,9],0x4,0xa014008010010,931⟩,
  ⟨[15,13,12,11,10],0x4,0xa014008010010,932⟩,
  ⟨[15,13,12,11,11],0x3,0x4008010010,933⟩,
  ⟨[15,13,12,12,8],0x4,0xa004008010010,934⟩,
  ⟨[15,13,12,12,9],0x4,0xa014008010010,935⟩,
  ⟨[15,13,12,12,10],0x3,0x14008010010,936⟩,
  ⟨[15,13,12,12,11],0x3,0x14008010010,937⟩,
  ⟨[15,13,12,12,12],0x3,0x14008010010,938⟩,
  ⟨[15,13,13,10,10],0x4,0xa014008010010,939⟩,
  ⟨[15,13,13,11,9],0x4,0xa014008010010,940⟩,
  ⟨[15,13,13,11,10],0x3,0x4008010010,941⟩]
def gateData116 : Array RowGate := #[
  ⟨[15,13,13,11,11],0x3,0x14008010010,942⟩,
  ⟨[15,13,13,12,8],0x4,0xa004008010010,943⟩,
  ⟨[15,13,13,12,9],0x3,0x4008010010,944⟩,
  ⟨[15,13,13,12,10],0x3,0x14008010010,945⟩,
  ⟨[15,13,13,12,11],0x3,0x14008010010,946⟩,
  ⟨[15,13,13,12,12],0x3,0x14008010010,947⟩,
  ⟨[15,13,13,13,8],0x3,0x4008010010,948⟩,
  ⟨[15,13,13,13,9],0x3,0x14008010010,949⟩,
  ⟨[15,13,13,13,10],0x3,0x14008010010,950⟩,
  ⟨[15,13,13,13,11],0x3,0x14008010010,951⟩,
  ⟨[15,14,10,10,10],0x4,0xa014008010010,954⟩,
  ⟨[15,14,11,10,10],0x4,0xa014008010010,955⟩,
  ⟨[15,14,11,11,9],0x4,0xa014008010010,956⟩,
  ⟨[15,14,11,11,10],0x4,0xa014008010010,957⟩,
  ⟨[15,14,11,11,11],0x3,0x14008010010,958⟩,
  ⟨[15,14,12,10,10],0x4,0xa014008010010,959⟩]
def gateData117 : Array RowGate := #[
  ⟨[15,14,12,11,9],0x4,0xa014008010010,960⟩,
  ⟨[15,14,12,11,10],0x3,0x14008010010,961⟩,
  ⟨[15,14,12,11,11],0x3,0x14008010010,962⟩,
  ⟨[15,14,12,12,8],0x4,0xa014008010010,963⟩,
  ⟨[15,14,12,12,9],0x3,0x4008010010,964⟩,
  ⟨[15,14,12,12,10],0x3,0x9c008010010,965⟩,
  ⟨[15,14,12,12,11],0x3,0x14008010010,966⟩,
  ⟨[15,14,12,12,12],0x3,0x224008010010,967⟩,
  ⟨[15,14,13,10,10],0x3,0x14008010010,968⟩,
  ⟨[15,14,13,11,9],0x3,0x4008010010,969⟩,
  ⟨[15,14,13,11,10],0x3,0x14008010010,970⟩,
  ⟨[15,14,13,11,11],0x3,0x14008010010,971⟩,
  ⟨[15,14,13,12,8],0x3,0x4008010010,972⟩,
  ⟨[15,14,13,12,9],0x3,0x14008010010,973⟩,
  ⟨[15,14,13,12,10],0x3,0x14008010010,974⟩,
  ⟨[15,14,13,12,11],0x3,0x14008010010,975⟩]
def gateData118 : Array RowGate := #[
  ⟨[15,14,13,13,8],0x3,0x14008010010,977⟩,
  ⟨[15,14,13,13,9],0x3,0x14008010010,978⟩,
  ⟨[15,14,13,13,10],0x3,0x224008010010,979⟩,
  ⟨[15,14,14,10,10],0x3,0x14008010010,983⟩,
  ⟨[15,14,14,11,9],0x3,0x14008010010,984⟩,
  ⟨[15,14,14,11,10],0x3,0x14008010010,985⟩,
  ⟨[15,14,14,11,11],0x3,0x14008010010,986⟩,
  ⟨[15,14,14,12,8],0x3,0x14008010010,987⟩,
  ⟨[15,14,14,12,9],0x3,0x14008010010,988⟩,
  ⟨[15,14,14,12,10],0x3,0x14008010010,989⟩,
  ⟨[15,14,14,13,8],0x3,0x14008010010,992⟩,
  ⟨[15,14,14,13,9],0x3,0x14008010010,993⟩,
  ⟨[15,14,14,14,7],0x3,0x14008010010,998⟩,
  ⟨[15,14,14,14,8],0x3,0x14008010010,999⟩,
  ⟨[15,15,10,10,10],0x4,0x4e014008010010,1006⟩,
  ⟨[15,15,11,10,10],0x4,0x4e014008010010,1007⟩]
def gateData119 : Array RowGate := #[
  ⟨[15,15,11,11,9],0x4,0xa014008010010,1008⟩,
  ⟨[15,15,11,11,10],0x3,0x14008010010,1009⟩,
  ⟨[15,15,11,11,11],0x3,0x9c008010010,1010⟩,
  ⟨[15,15,12,10,10],0x3,0x14008010010,1011⟩,
  ⟨[15,15,12,11,9],0x3,0x14008010010,1012⟩,
  ⟨[15,15,12,11,10],0x3,0x9c008010010,1013⟩,
  ⟨[15,15,12,11,11],0x3,0x14008010010,1014⟩,
  ⟨[15,15,12,12,8],0x3,0x14008010010,1015⟩,
  ⟨[15,15,12,12,9],0x3,0x14008010010,1016⟩,
  ⟨[15,15,12,12,10],0x3,0x9c008010010,1017⟩,
  ⟨[15,15,12,12,11],0x3,0x9c008010010,1018⟩,
  ⟨[15,15,13,10,10],0x3,0x9c008010010,1020⟩,
  ⟨[15,15,13,11,9],0x3,0x14008010010,1021⟩,
  ⟨[15,15,13,11,10],0x3,0x14008010010,1022⟩,
  ⟨[15,15,13,11,11],0x3,0x9c008010010,1023⟩,
  ⟨[15,15,13,12,8],0x3,0x14008010010,1024⟩]
def gateData120 : Array RowGate := #[
  ⟨[15,15,13,12,9],0x3,0x14008010010,1025⟩,
  ⟨[15,15,13,12,10],0x3,0x9c008010010,1026⟩,
  ⟨[15,15,13,13,8],0x3,0x14008010010,1029⟩,
  ⟨[15,15,13,13,9],0x3,0x9c008010010,1030⟩,
  ⟨[15,15,14,10,10],0x3,0x14008010010,1035⟩,
  ⟨[15,15,14,11,9],0x3,0x14008010010,1036⟩,
  ⟨[15,15,14,11,10],0x3,0x9c008010010,1037⟩,
  ⟨[15,15,14,12,8],0x3,0x14008010010,1039⟩,
  ⟨[15,15,14,12,9],0x3,0x14008010010,1040⟩,
  ⟨[15,15,14,13,8],0x3,0x14008010010,1044⟩,
  ⟨[15,15,14,14,7],0x3,0x14008010010,1050⟩,
  ⟨[15,15,15,10,10],0x3,0x9c008010010,1058⟩,
  ⟨[15,15,15,11,9],0x3,0x14008010010,1059⟩,
  ⟨[15,15,15,12,8],0x3,0x14008010010,1062⟩,
  ⟨[16,10,10,10,10],0x5,0x500a004008010010,905⟩,
  ⟨[16,11,10,10,10],0x4,0xa004008010010,906⟩]
def gateData121 : Array RowGate := #[
  ⟨[16,11,11,10,10],0x4,0xa004008010010,907⟩,
  ⟨[16,11,11,11,9],0x4,0xa004008010010,908⟩,
  ⟨[16,11,11,11,10],0x4,0xa004008010010,909⟩,
  ⟨[16,11,11,11,11],0x4,0xa004008010010,910⟩,
  ⟨[16,12,10,10,10],0x4,0xa004008010010,911⟩,
  ⟨[16,12,11,10,10],0x4,0xa004008010010,912⟩,
  ⟨[16,12,11,11,9],0x4,0xa004008010010,913⟩,
  ⟨[16,12,11,11,10],0x4,0xa004008010010,914⟩,
  ⟨[16,12,11,11,11],0x4,0xa014008010010,915⟩,
  ⟨[16,12,12,10,10],0x4,0xa004008010010,916⟩,
  ⟨[16,12,12,11,9],0x4,0xa004008010010,917⟩,
  ⟨[16,12,12,11,10],0x4,0xa014008010010,918⟩,
  ⟨[16,12,12,11,11],0x3,0x14008010010,919⟩,
  ⟨[16,12,12,12,8],0x4,0xa004008010010,920⟩,
  ⟨[16,12,12,12,9],0x4,0xa004008010010,921⟩,
  ⟨[16,12,12,12,10],0x3,0x14008010010,922⟩]
def gateData122 : Array RowGate := #[
  ⟨[16,12,12,12,11],0x3,0x14008010010,923⟩,
  ⟨[16,13,10,10,10],0x4,0x4e004008010010,925⟩,
  ⟨[16,13,11,10,10],0x4,0xa014008010010,926⟩,
  ⟨[16,13,11,11,9],0x4,0xa004008010010,927⟩,
  ⟨[16,13,11,11,10],0x4,0xa014008010010,928⟩,
  ⟨[16,13,11,11,11],0x3,0x14008010010,929⟩,
  ⟨[16,13,12,10,10],0x4,0xa014008010010,930⟩,
  ⟨[16,13,12,11,9],0x4,0xa014008010010,931⟩,
  ⟨[16,13,12,11,10],0x3,0x14008010010,932⟩,
  ⟨[16,13,12,11,11],0x3,0x14008010010,933⟩,
  ⟨[16,13,12,12,8],0x4,0xa004008010010,934⟩,
  ⟨[16,13,12,12,9],0x3,0x14008010010,935⟩,
  ⟨[16,13,12,12,10],0x3,0x14008010010,936⟩,
  ⟨[16,13,13,10,10],0x3,0x14008010010,939⟩,
  ⟨[16,13,13,11,9],0x3,0x14008010010,940⟩,
  ⟨[16,13,13,11,10],0x3,0x14008010010,941⟩]
def gateData123 : Array RowGate := #[
  ⟨[16,13,13,12,8],0x3,0x4008010010,943⟩,
  ⟨[16,13,13,12,9],0x3,0x14008010010,944⟩,
  ⟨[16,13,13,13,8],0x3,0x14008010010,948⟩,
  ⟨[16,14,10,10,10],0x4,0xa014008010010,954⟩,
  ⟨[16,14,11,10,10],0x4,0xa014008010010,955⟩,
  ⟨[16,14,11,11,9],0x4,0xa014008010010,956⟩,
  ⟨[16,14,11,11,10],0x3,0x14008010010,957⟩,
  ⟨[16,14,11,11,11],0x3,0x14008010010,958⟩,
  ⟨[16,14,12,10,10],0x3,0x14008010010,959⟩,
  ⟨[16,14,12,11,9],0x3,0x14008010010,960⟩,
  ⟨[16,14,12,11,10],0x3,0x14008010010,961⟩,
  ⟨[16,14,12,12,8],0x3,0x14008010010,963⟩,
  ⟨[16,14,12,12,9],0x3,0x14008010010,964⟩,
  ⟨[16,14,13,10,10],0x3,0x14008010010,968⟩,
  ⟨[16,14,13,11,9],0x3,0x14008010010,969⟩,
  ⟨[16,14,13,12,8],0x3,0x14008010010,972⟩]
def gateData124 : Array RowGate := #[
  ⟨[16,15,10,10,10],0x4,0x4e014008010010,1006⟩,
  ⟨[16,15,11,10,10],0x3,0x14008010010,1007⟩,
  ⟨[16,15,11,11,9],0x3,0x14008010010,1008⟩,
  ⟨[16,15,11,11,10],0x3,0x14008010010,1009⟩,
  ⟨[16,15,12,10,10],0x3,0x14008010010,1011⟩,
  ⟨[16,15,12,11,9],0x3,0x14008010010,1012⟩,
  ⟨[16,15,12,12,8],0x3,0x14008010010,1015⟩,
  ⟨[16,16,10,10,10],0x3,0x14008010010,1090⟩,
  ⟨[16,16,11,10,10],0x3,0x9c008010010,1091⟩,
  ⟨[16,16,11,11,9],0x3,0x14008010010,1092⟩,
  ⟨[17,10,10,10,10],0x4,0xa004008010010,905⟩,
  ⟨[17,11,10,10,10],0x4,0xa004008010010,906⟩,
  ⟨[17,11,11,10,10],0x4,0xa004008010010,907⟩,
  ⟨[17,11,11,11,9],0x4,0xa004008010010,908⟩,
  ⟨[17,11,11,11,10],0x4,0xa004008010010,909⟩,
  ⟨[17,11,11,11,11],0x4,0xa004008010010,910⟩]
def gateData125 : Array RowGate := #[
  ⟨[17,12,10,10,10],0x4,0xa004008010010,911⟩,
  ⟨[17,12,11,10,10],0x4,0xa004008010010,912⟩,
  ⟨[17,12,11,11,9],0x4,0xa004008010010,913⟩,
  ⟨[17,12,11,11,10],0x4,0x4e004008010010,914⟩,
  ⟨[17,12,12,10,10],0x4,0x4e004008010010,916⟩,
  ⟨[17,12,12,11,9],0x4,0xa004008010010,917⟩,
  ⟨[17,12,12,12,8],0x4,0xa004008010010,920⟩,
  ⟨[17,13,10,10,10],0x4,0x4e004008010010,925⟩,
  ⟨[17,13,11,10,10],0x4,0x4e014008010010,926⟩,
  ⟨[17,13,11,11,9],0x4,0x4e004008010010,927⟩,
  ⟨[17,14,10,10,10],0x4,0x4e014008010010,954⟩,
  ⟨[18,10,10,10,10],0x4,0xa004008010010,905⟩,
  ⟨[18,11,10,10,10],0x4,0xa004008010010,906⟩,
  ⟨[10,10,10,10,10,10],0x84,0x5088800a01400801004c0020,1646⟩,
  ⟨[10,13,13,13,11,10],0x2,0x28010010,1709⟩,
  ⟨[10,14,13,13,11,10],0x2,0x28010010,1759⟩]
def gateData126 : Array RowGate := #[
  ⟨[10,14,14,12,11,10],0x2,0x28010010,1779⟩,
  ⟨[11,10,10,10,10,10],0x44,0x4c00a01400801004c0020,1646⟩,
  ⟨[11,11,10,10,10,10],0x44,0x8800a01400801004c0020,1647⟩,
  ⟨[11,11,11,10,10,10],0x3,0x14008010010,1648⟩,
  ⟨[11,11,11,11,10,10],0x3,0x14008010010,1649⟩,
  ⟨[11,11,11,11,11,9],0x3,0x14008010010,1650⟩,
  ⟨[11,11,11,11,11,10],0x3,0x14008010010,1651⟩,
  ⟨[11,11,11,11,11,11],0x3,0x14008010010,1652⟩,
  ⟨[12,10,10,10,10,10],0x3,0x14008010010,1646⟩,
  ⟨[12,11,10,10,10,10],0x3,0x14008010010,1647⟩,
  ⟨[12,11,11,10,10,10],0x3,0x14008010010,1648⟩,
  ⟨[12,11,11,11,10,10],0x3,0x14008010010,1649⟩,
  ⟨[12,11,11,11,11,9],0x3,0x14008010010,1650⟩,
  ⟨[12,11,11,11,11,10],0x3,0x14008010010,1651⟩,
  ⟨[12,11,11,11,11,11],0x3,0x14008010010,1652⟩,
  ⟨[12,12,10,10,10,10],0x3,0x14008010010,1653⟩]
def gateData127 : Array RowGate := #[
  ⟨[12,12,11,10,10,10],0x3,0x14008010010,1654⟩,
  ⟨[12,12,11,11,10,10],0x3,0x14008010010,1655⟩,
  ⟨[12,12,11,11,11,9],0x3,0x14008010010,1656⟩,
  ⟨[12,12,11,11,11,10],0x3,0x14008010010,1657⟩,
  ⟨[12,12,11,11,11,11],0x2,0x28010010,1658⟩,
  ⟨[12,12,12,10,10,10],0x3,0x14008010010,1659⟩,
  ⟨[12,12,12,11,10,10],0x3,0x9c028010010,1660⟩,
  ⟨[12,12,12,11,11,9],0x3,0x14008010010,1661⟩,
  ⟨[12,12,12,11,11,10],0x2,0x28010010,1662⟩,
  ⟨[12,12,12,11,11,11],0x2,0x28010010,1663⟩,
  ⟨[12,12,12,12,10,10],0x2,0x28010010,1664⟩,
  ⟨[12,12,12,12,11,9],0x2,0x8010010,1665⟩,
  ⟨[12,12,12,12,11,10],0x2,0x28010010,1666⟩,
  ⟨[12,12,12,12,11,11],0x2,0x28010010,1667⟩,
  ⟨[12,12,12,12,12,8],0x2,0x8010010,1668⟩,
  ⟨[12,12,12,12,12,9],0x2,0x28010010,1669⟩]
def gateData128 : Array RowGate := #[
  ⟨[12,12,12,12,12,10],0x2,0x28010010,1670⟩,
  ⟨[12,12,12,12,12,11],0x2,0x8010010,1671⟩,
  ⟨[13,10,10,10,10,10],0x3,0x14008010010,1646⟩,
  ⟨[13,11,10,10,10,10],0x3,0x14008010010,1647⟩,
  ⟨[13,11,11,10,10,10],0x3,0x9c008010010,1648⟩,
  ⟨[13,11,11,11,10,10],0x3,0x14008010010,1649⟩,
  ⟨[13,11,11,11,11,9],0x3,0x14008010010,1650⟩,
  ⟨[13,11,11,11,11,10],0x3,0x14008010010,1651⟩,
  ⟨[13,11,11,11,11,11],0x2,0x8010010,1652⟩,
  ⟨[13,12,10,10,10,10],0x3,0x9c008010010,1653⟩,
  ⟨[13,12,11,10,10,10],0x3,0x14008010010,1654⟩,
  ⟨[13,12,11,11,10,10],0x3,0x14008010010,1655⟩,
  ⟨[13,12,11,11,11,9],0x3,0x14008010010,1656⟩,
  ⟨[13,12,11,11,11,10],0x2,0x8010010,1657⟩,
  ⟨[13,12,11,11,11,11],0x2,0x28010010,1658⟩,
  ⟨[13,12,12,10,10,10],0x3,0x14008010010,1659⟩]
def gateData129 : Array RowGate := #[
  ⟨[13,12,12,11,10,10],0x2,0x28010010,1660⟩,
  ⟨[13,12,12,11,11,9],0x2,0x8010010,1661⟩,
  ⟨[13,12,12,11,11,10],0x2,0x28010010,1662⟩,
  ⟨[13,12,12,12,10,10],0x2,0x28010010,1664⟩,
  ⟨[13,12,12,12,11,9],0x2,0x8010010,1665⟩,
  ⟨[13,12,12,12,12,8],0x2,0x8010010,1668⟩,
  ⟨[13,13,10,10,10,10],0x3,0x14008010010,1673⟩,
  ⟨[13,13,11,11,10,10],0x2,0x8010010,1675⟩,
  ⟨[13,13,11,11,11,9],0x2,0x8010010,1676⟩,
  ⟨[13,13,11,11,11,10],0x2,0x8010010,1677⟩,
  ⟨[13,13,12,10,10,10],0x2,0x28010010,1679⟩,
  ⟨[13,13,12,11,10,10],0x2,0x28010010,1680⟩,
  ⟨[13,13,12,11,11,9],0x2,0x8010010,1681⟩,
  ⟨[13,13,13,10,10,10],0x2,0x28010010,1693⟩,
  ⟨[14,10,10,10,10,10],0x3,0x14008010010,1646⟩,
  ⟨[14,11,10,10,10,10],0x3,0x14008010010,1647⟩]
def gateData130 : Array RowGate := #[
  ⟨[14,11,11,10,10,10],0x3,0x9c028010010,1648⟩,
  ⟨[14,11,11,11,10,10],0x3,0x9c008010010,1649⟩,
  ⟨[14,11,11,11,11,9],0x3,0x9c008010010,1650⟩,
  ⟨[14,12,10,10,10,10],0x3,0x9c008010010,1653⟩,
  ⟨[14,13,10,10,10,10],0x3,0x9c008010010,1673⟩,
  ⟨[15,10,10,10,10,10],0x3,0x14008010010,1646⟩,
  ⟨[10,10,10,10,10,10,10],0x2,0x8010010,2013⟩,
  ⟨[11,10,10,10,10,10,10],0x2,0x8010010,2013⟩,
  ⟨[11,11,10,10,10,10,10],0x2,0x28010010,2017⟩,
  ⟨[11,11,11,10,10,10,10],0x2,0x28010010,2018⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 2090
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [183,183,183,183,183,183,183,183,183,183,2,203,203,203,203,203,203,203,203,203,2,220,220,220,220,220,220,220,2,234,234,234,234,234,234,2,245,245,245,245,2,253,253,253,2,258,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [578,578,578,578,578,578,578,578,98,660,660,660,660,660,660,98,745,745,745,745,745,98,821,821,821,98,877,877,98,98,98,98,98,98,98,98,98,98,98,98,98,3,672,672,672,672,672,672,113,754,754,754,754,113,827,827,827,113,880,113,113,113,113,113,113,113,113,113,113,113,113,113,3,762,762,762,762,129,832,832,129,882,129,129,129,129,129,129,129,129,129,129,129,129,3,836,836,146,146,146,146,146,146,146,146,146,146,146,146,146,3,164,164,164,164,164,164,164,164,164,164,164,3,184,184,184,184,184,184,184,184,184,184,3,204,204,204,204,204,204,204,204,3,221,221,221,221,221,221,221,3,235,235,235,235,235,3,246,246,246,246,3,254,254,3,259,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [1206,1206,1206,1206,1206,376,1329,1329,1329,1329,376,1475,1475,376,1596,376,376,376,376,376,376,376,376,376,376,62,1364,1364,1364,419,1499,1499,419,419,419,419,419,419,419,419,419,419,419,62,1520,474,474,474,474,474,474,474,474,474,474,62,542,542,542,542,542,542,542,542,542,62,625,625,625,625,625,625,625,62,715,715,715,715,715,715,62,800,800,800,800,62,865,865,865,62,899,62,62,62,62,62,62,62,62,62,62,62,62,62,4,1370,1370,1370,430,1502,430,430,430,430,430,430,430,430,430,430,73,1522,485,485,485,485,485,485,485,485,485,485,73,553,553,553,553,553,553,553,553,73,636,636,636,636,636,636,636,73,726,726,726,726,726,73,808,808,808,808,73,870,870,73,901,73,73,73,73,73,73,73,73,73,73,73,73,73,4,497,497,497,497,497,497,497,497,497,85,565,565,565,565,565,565,565,565,85,648,648,648,648,648,648,85,736,736,736,736,736,85,815,815,815,85,874,874,85,85,85,85,85,85,85,85,85,85,85,85,85,4,579,579,579,579,579,579,579,99,661,661,661,661,661,661,99,746,746,746,746,99,822,822,822,99,878,99,99,99,99,99,99,99,99,99,99,99,99,99,4,673,673,673,673,673,114,755,755,755,755,114,828,828,114,881,114,114,114,114,114,114,114,114,114,114,114,114,4,763,763,763,130,833,833,130,130,130,130,130,130,130,130,130,130,130,130,130,4,837,147,147,147,147,147,147,147,147,147,147,147,147,4,165,165,165,165,165,165,165,165,165,165,165,4,185,185,185,185,185,185,185,185,185,4,205,205,205,205,205,205,205,205,4,222,222,222,222,222,222,4,236,236,236,236,236,4,247,247,247,4,255,255,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [1814,1814,1814,998,1900,998,998,998,998,998,998,998,998,998,304,1930,1050,1050,1050,1050,1050,1050,1050,1050,304,1134,1134,1134,1134,1134,1134,1134,304,1260,1260,1260,1260,1260,304,1419,1419,1419,1419,304,1564,1564,304,1635,304,304,304,304,304,304,304,304,304,304,304,45,1073,1073,1073,1073,1073,1073,1073,1073,327,1157,1157,1157,1157,1157,1157,327,1283,1283,1283,1283,1283,327,1441,1441,1441,327,1579,1579,327,327,327,327,327,327,327,327,327,327,327,45,1189,1189,1189,1189,1189,1189,359,1314,1314,1314,1314,359,1466,1466,1466,359,1593,359,359,359,359,359,359,359,359,359,359,359,45,1351,1351,1351,1351,402,1492,1492,402,1603,402,402,402,402,402,402,402,402,402,402,45,1515,1515,457,457,457,457,457,457,457,457,457,457,457,45,525,525,525,525,525,525,525,525,525,45,608,608,608,608,608,608,608,608,45,698,698,698,698,698,698,45,784,784,784,784,784,45,854,854,854,45,894,894,45,45,45,45,45,45,45,45,45,45,45,45,45,45,5,1081,1081,1081,1081,1081,1081,1081,335,1165,1165,1165,1165,1165,1165,335,1291,1291,1291,1291,335,1447,1447,1447,335,1582,335,335,335,335,335,335,335,335,335,335,335,53,1197,1197,1197,1197,1197,367,1322,1322,1322,1322,367,1471,1471,367,1595,367,367,367,367,367,367,367,367,367,367,53,1358,1358,1358,410,1496,1496,410,410,410,410,410,410,410,410,410,410,410,53,1518,465,465,465,465,465,465,465,465,465,465,53,533,533,533,533,533,533,533,533,533,53,616,616,616,616,616,616,616,53,706,706,706,706,706,706,53,792,792,792,792,53,860,860,860,53,897,53,53,53,53,53,53,53,53,53,53,53,53,53,5,1207,1207,1207,1207,1207,377,1330,1330,1330,377,1476,1476,377,377,377,377,377,377,377,377,377,377,377,63,1365,1365,1365,420,1500,420,420,420,420,420,420,420,420,420,420,63,1521,475,475,475,475,475,475,475,475,475,475,63,543,543,543,543,543,543,543,543,63,626,626,626,626,626,626,626,63,716,716,716,716,716,63,801,801,801,801,63,866,866,63,900,63,63,63,63,63,63,63,63,63,63,63,63,63,5,1371,1371,431,1503,431,431,431,431,431,431,431,431,431,431,74,486,486,486,486,486,486,486,486,486,74,554,554,554,554,554,554,554,554,74,637,637,637,637,637,637,74,727,727,727,727,727,74,809,809,809,74,871,871,74,74,74,74,74,74,74,74,74,74,74,74,74,5,498,498,498,498,498,498,498,498,498,86,566,566,566,566,566,566,566,86,649,649,649,649,649,649,86,737,737,737,737,86,816,816,816,86,875,86,86,86,86,86,86,86,86,86,86,86,86,86,5,580,580,580,580,580,580,580,100,662,662,662,662,662,100,747,747,747,747,100,823,823,100,879,100,100,100,100,100,100,100,100,100,100,100,100,5,674,674,674,674,674,115,756,756,756,115,829,829,115,115,115,115,115,115,115,115,115,115,115,115,115,5,764,764,764,131,834,131,131,131,131,131,131,131,131,131,131,131,131,5,838,148,148,148,148,148,148,148,148,148,148,148,148,5,166,166,166,166,166,166,166,166,166,166,5,186,186,186,186,186,186,186,186,186,5,206,206,206,206,206,206,206,5,223,223,223,223,223,223,5,237,237,237,237,5,248,248,248,5,256,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [2046,2046,1668,2069,1668,1668,1668,1668,1668,1668,1668,920,1688,1688,1688,1688,1688,1688,1688,920,1738,1738,1738,1738,1738,920,1834,1834,1834,1834,920,1949,1949,920,2006,920,920,920,920,920,920,920,920,920,269,1702,1702,1702,1702,1702,1702,934,1752,1752,1752,1752,1752,934,1848,1848,1848,934,1962,1962,934,934,934,934,934,934,934,934,934,934,269,1781,1781,1781,1781,963,1875,1875,1875,963,1979,963,963,963,963,963,963,963,963,963,269,1911,1911,1015,1990,1015,1015,1015,1015,1015,1015,1015,1015,1015,269,1099,1099,1099,1099,1099,1099,1099,1099,269,1225,1225,1225,1225,1225,1225,1225,269,1384,1384,1384,1384,1384,269,1532,1532,1532,1532,269,1616,1616,269,1645,269,269,269,269,269,269,269,269,269,269,269,34,1711,1711,1711,1711,1711,1711,943,1761,1761,1761,1761,943,1857,1857,1857,943,1968,943,943,943,943,943,943,943,943,943,278,1790,1790,1790,1790,972,1884,1884,972,1983,972,972,972,972,972,972,972,972,972,278,1919,1919,1024,1024,1024,1024,1024,1024,1024,1024,1024,278,1108,1108,1108,1108,1108,1108,1108,1108,278,1234,1234,1234,1234,1234,1234,278,1393,1393,1393,1393,1393,278,1541,1541,1541,278,1624,1624,278,278,278,278,278,278,278,278,278,278,278,278,34,1805,1805,1805,987,1895,1895,987,987,987,987,987,987,987,987,987,293,1927,1039,1039,1039,1039,1039,1039,1039,1039,1039,293,1123,1123,1123,1123,1123,1123,1123,293,1249,1249,1249,1249,1249,1249,293,1408,1408,1408,1408,293,1555,1555,1555,293,1632,293,293,293,293,293,293,293,293,293,293,293,34,1933,1062,1062,1062,1062,1062,1062,1062,1062,316,1146,1146,1146,1146,1146,1146,1146,316,1272,1272,1272,1272,1272,316,1430,1430,1430,1430,316,1572,1572,316,1638,316,316,316,316,316,316,316,316,316,316,316,34,1178,1178,1178,1178,1178,1178,348,1303,1303,1303,1303,1303,348,1456,1456,1456,348,1588,1588,348,348,348,348,348,348,348,348,348,348,348,34,1340,1340,1340,1340,391,1483,1483,1483,391,1600,391,391,391,391,391,391,391,391,391,391,391,34,1508,1508,446,1606,446,446,446,446,446,446,446,446,446,446,34,514,514,514,514,514,514,514,514,514,514,34,597,597,597,597,597,597,597,597,34,687,687,687,687,687,687,687,34,773,773,773,773,773,34,843,843,843,843,34,887,887,34,904,34,34,34,34,34,34,34,34,34,34,34,34,34,6,1716,1716,1716,1716,1716,948,1766,1766,1766,1766,948,1862,1862,948,1970,948,948,948,948,948,948,948,948,948,283,1795,1795,1795,977,1888,1888,977,977,977,977,977,977,977,977,977,283,1922,1029,1029,1029,1029,1029,1029,1029,1029,1029,283,1113,1113,1113,1113,1113,1113,1113,283,1239,1239,1239,1239,1239,1239,283,1398,1398,1398,1398,283,1546,1546,1546,283,1627,283,283,283,283,283,283,283,283,283,283,283,39,1810,1810,1810,992,1898,992,992,992,992,992,992,992,992,992,298,1929,1044,1044,1044,1044,1044,1044,1044,1044,298,1128,1128,1128,1128,1128,1128,1128,298,1254,1254,1254,1254,1254,298,1413,1413,1413,1413,298,1560,1560,298,1634,298,298,298,298,298,298,298,298,298,298,298,39,1067,1067,1067,1067,1067,1067,1067,1067,321,1151,1151,1151,1151,1151,1151,321,1277,1277,1277,1277,1277,321,1435,1435,1435,321,1576,1576,321,321,321,321,321,321,321,321,321,321,321,39,1183,1183,1183,1183,1183,1183,353,1308,1308,1308,1308,353,1461,1461,1461,353,1591,353,353,353,353,353,353,353,353,353,353,353,39,1345,1345,1345,1345,396,1488,1488,396,1602,396,396,396,396,396,396,396,396,396,396,39,1512,1512,451,451,451,451,451,451,451,451,451,451,451,39,519,519,519,519,519,519,519,519,519,39,602,602,602,602,602,602,602,602,39,692,692,692,692,692,692,39,778,778,778,778,778,39,848,848,848,39,891,891,39,39,39,39,39,39,39,39,39,39,39,39,39,39,6,1815,1815,999,1901,999,999,999,999,999,999,999,999,305,1051,1051,1051,1051,1051,1051,1051,1051,305,1135,1135,1135,1135,1135,1135,305,1261,1261,1261,1261,1261,305,1420,1420,1420,305,1565,1565,305,305,305,305,305,305,305,305,305,305,305,46,1074,1074,1074,1074,1074,1074,1074,328,1158,1158,1158,1158,1158,1158,328,1284,1284,1284,1284,328,1442,1442,1442,328,1580,328,328,328,328,328,328,328,328,328,328,328,46,1190,1190,1190,1190,1190,360,1315,1315,1315,1315,360,1467,1467,360,1594,360,360,360,360,360,360,360,360,360,360,46,1352,1352,1352,403,1493,1493,403,403,403,403,403,403,403,403,403,403,403,46,1516,458,458,458,458,458,458,458,458,458,458,46,526,526,526,526,526,526,526,526,526,46,609,609,609,609,609,609,609,46,699,699,699,699,699,699,46,785,785,785,785,46,855,855,855,46,895,46,46,46,46,46,46,46,46,46,46,46,46,46,6,1082,1082,1082,1082,1082,1082,1082,336,1166,1166,1166,1166,1166,336,1292,1292,1292,1292,336,1448,1448,336,1583,336,336,336,336,336,336,336,336,336,336,54,1198,1198,1198,1198,1198,368,1323,1323,1323,368,1472,1472,368,368,368,368,368,368,368,368,368,368,368,54,1359,1359,1359,411,1497,411,411,411,411,411,411,411,411,411,411,54,1519,466,466,466,466,466,466,466,466,466,466,54,534,534,534,534,534,534,534,534,54,617,617,617,617,617,617,617,54,707,707,707,707,707,54,793,793,793,793,54,861,861,54,898,54,54,54,54,54,54,54,54,54,54,54,54,54,6,1208,1208,1208,1208,378,1331,1331,1331,378,1477,378,378,378,378,378,378,378,378,378,378,64,1366,1366,421,1501,421,421,421,421,421,421,421,421,421,421,64,476,476,476,476,476,476,476,476,476,64,544,544,544,544,544,544,544,544,64,627,627,627,627,627,627,64,717,717,717,717,717,64,802,802,802,64,867,867,64,64,64,64,64,64,64,64,64,64,64,64,64,6,1372,1372,432,432,432,432,432,432,432,432,432,432,75,487,487,487,487,487,487,487,487,487,75,555,555,555,555,555,555,555,75,638,638,638,638,638,638,75,728,728,728,728,75,810,810,810,75,872,75,75,75,75,75,75,75,75,75,75,75,75,75,6,499,499,499,499,499,499,499,499,87,567,567,567,567,567,567,567,87,650,650,650,650,650,87,738,738,738,738,87,817,817,87,876,87,87,87,87,87,87,87,87,87,87,87,87,6,581,581,581,581,581,581,101,663,663,663,663,663,101,748,748,748,101,824,824,101,101,101,101,101,101,101,101,101,101,101,101,101,6,675,675,675,675,116,757,757,757,116,830,116,116,116,116,116,116,116,116,116,116,116,116,6,765,765,132,835,132,132,132,132,132,132,132,132,132,132,132,132,6,149,149,149,149,149,149,149,149,149,149,149,6,167,167,167,167,167,167,167,167,167,167,6,187,187,187,187,187,187,187,187,6,207,207,207,207,207,207,207,6,224,224,224,224,224,6,238,238,238,238,6,249,249,6,257,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [2021,2021,2021,2021,2021,1650,2028,2028,2028,2028,1650,2054,2054,1650,2082,1650,1650,1650,1650,1650,1650,1650,1650,908,2034,2034,2034,1656,2060,2060,1656,1656,1656,1656,1656,1656,1656,1656,908,2072,1676,1676,1676,1676,1676,1676,1676,1676,908,1726,1726,1726,1726,1726,1726,908,1822,1822,1822,1822,1822,908,1937,1937,1937,908,1997,1997,908,908,908,908,908,908,908,908,908,908,262,2039,2039,2039,1661,2065,1661,1661,1661,1661,1661,1661,1661,1661,913,2076,1681,1681,1681,1681,1681,1681,1681,913,1731,1731,1731,1731,1731,1731,913,1827,1827,1827,1827,913,1942,1942,1942,913,2002,913,913,913,913,913,913,913,913,913,913,262,1695,1695,1695,1695,1695,1695,1695,927,1745,1745,1745,1745,1745,927,1841,1841,1841,1841,927,1955,1955,927,2009,927,927,927,927,927,927,927,927,927,262,1774,1774,1774,1774,1774,956,1868,1868,1868,956,1973,1973,956,956,956,956,956,956,956,956,956,956,262,1904,1904,1904,1008,1986,1008,1008,1008,1008,1008,1008,1008,1008,1008,262,1993,1092,1092,1092,1092,1092,1092,1092,1092,1092,262,1218,1218,1218,1218,1218,1218,1218,262,1377,1377,1377,1377,1377,1377,262,1525,1525,1525,1525,262,1609,1609,1609,262,1641,262,262,262,262,262,262,262,262,262,262,262,262,31,2043,2043,1665,2068,1665,1665,1665,1665,1665,1665,1665,917,1685,1685,1685,1685,1685,1685,1685,917,1735,1735,1735,1735,1735,917,1831,1831,1831,1831,917,1946,1946,917,2005,917,917,917,917,917,917,917,917,917,266,1699,1699,1699,1699,1699,1699,931,1749,1749,1749,1749,1749,931,1845,1845,1845,931,1959,1959,931,931,931,931,931,931,931,931,931,931,266,1778,1778,1778,1778,960,1872,1872,1872,960,1977,960,960,960,960,960,960,960,960,960,266,1908,1908,1012,1989,1012,1012,1012,1012,1012,1012,1012,1012,1012,266,1096,1096,1096,1096,1096,1096,1096,1096,266,1222,1222,1222,1222,1222,1222,1222,266,1381,1381,1381,1381,1381,266,1529,1529,1529,1529,266,1613,1613,266,1644,266,266,266,266,266,266,266,266,266,266,266,31,1708,1708,1708,1708,1708,1708,940,1758,1758,1758,1758,940,1854,1854,1854,940,1966,940,940,940,940,940,940,940,940,940,275,1787,1787,1787,1787,969,1881,1881,969,1982,969,969,969,969,969,969,969,969,969,275,1916,1916,1021,1021,1021,1021,1021,1021,1021,1021,1021,275,1105,1105,1105,1105,1105,1105,1105,1105,275,1231,1231,1231,1231,1231,1231,275,1390,1390,1390,1390,1390,275,1538,1538,1538,275,1621,1621,275,275,275,275,275,275,275,275,275,275,275,275,31,1802,1802,1802,984,1892,1892,984,984,984,984,984,984,984,984,984,290,1925,1036,1036,1036,1036,1036,1036,1036,1036,1036,290,1120,1120,1120,1120,1120,1120,1120,290,1246,1246,1246,1246,1246,1246,290,1405,1405,1405,1405,290,1552,1552,1552,290,1630,290,290,290,290,290,290,290,290,290,290,290,31,1932,1059,1059,1059,1059,1059,1059,1059,1059,313,1143,1143,1143,1143,1143,1143,1143,313,1269,1269,1269,1269,1269,313,1427,1427,1427,1427,313,1569,1569,313,1637,313,313,313,313,313,313,313,313,313,313,313,31,1175,1175,1175,1175,1175,1175,345,1300,1300,1300,1300,1300,345,1453,1453,1453,345,1585,1585,345,345,345,345,345,345,345,345,345,345,345,31,1337,1337,1337,1337,388,1480,1480,1480,388,1598,388,388,388,388,388,388,388,388,388,388,388,31,1505,1505,443,1605,443,443,443,443,443,443,443,443,443,443,31,511,511,511,511,511,511,511,511,511,511,31,594,594,594,594,594,594,594,594,31,684,684,684,684,684,684,684,31,770,770,770,770,770,31,840,840,840,840,31,884,884,31,903,31,31,31,31,31,31,31,31,31,31,31,31,31,7,2047,2047,1669,1669,1669,1669,1669,1669,1669,1669,921,1689,1689,1689,1689,1689,1689,921,1739,1739,1739,1739,1739,921,1835,1835,1835,921,1950,1950,921,921,921,921,921,921,921,921,921,921,270,1703,1703,1703,1703,1703,1703,935,1753,1753,1753,1753,935,1849,1849,1849,935,1963,935,935,935,935,935,935,935,935,935,270,1782,1782,1782,1782,964,1876,1876,964,1980,964,964,964,964,964,964,964,964,964,270,1912,1912,1016,1016,1016,1016,1016,1016,1016,1016,1016,270,1100,1100,1100,1100,1100,1100,1100,1100,270,1226,1226,1226,1226,1226,1226,270,1385,1385,1385,1385,1385,270,1533,1533,1533,270,1617,1617,270,270,270,270,270,270,270,270,270,270,270,270,35,1712,1712,1712,1712,1712,944,1762,1762,1762,1762,944,1858,1858,944,1969,944,944,944,944,944,944,944,944,944,279,1791,1791,1791,973,1885,1885,973,973,973,973,973,973,973,973,973,279,1920,1025,1025,1025,1025,1025,1025,1025,1025,1025,279,1109,1109,1109,1109,1109,1109,1109,279,1235,1235,1235,1235,1235,1235,279,1394,1394,1394,1394,279,1542,1542,1542,279,1625,279,279,279,279,279,279,279,279,279,279,279,35,1806,1806,1806,988,1896,988,988,988,988,988,988,988,988,988,294,1928,1040,1040,1040,1040,1040,1040,1040,1040,294,1124,1124,1124,1124,1124,1124,1124,294,1250,1250,1250,1250,1250,294,1409,1409,1409,1409,294,1556,1556,294,1633,294,294,294,294,294,294,294,294,294,294,294,35,1063,1063,1063,1063,1063,1063,1063,1063,317,1147,1147,1147,1147,1147,1147,317,1273,1273,1273,1273,1273,317,1431,1431,1431,317,1573,1573,317,317,317,317,317,317,317,317,317,317,317,35,1179,1179,1179,1179,1179,1179,349,1304,1304,1304,1304,349,1457,1457,1457,349,1589,349,349,349,349,349,349,349,349,349,349,349,35,1341,1341,1341,1341,392,1484,1484,392,1601,392,392,392,392,392,392,392,392,392,392,35,1509,1509,447,447,447,447,447,447,447,447,447,447,447,35,515,515,515,515,515,515,515,515,515,35,598,598,598,598,598,598,598,598,35,688,688,688,688,688,688,35,774,774,774,774,774,35,844,844,844,35,888,888,35,35,35,35,35,35,35,35,35,35,35,35,35,35,7,1717,1717,1717,1717,1717,949,1767,1767,1767,949,1863,1863,949,949,949,949,949,949,949,949,949,284,1796,1796,1796,978,1889,978,978,978,978,978,978,978,978,978,284,1923,1030,1030,1030,1030,1030,1030,1030,1030,284,1114,1114,1114,1114,1114,1114,1114,284,1240,1240,1240,1240,1240,284,1399,1399,1399,1399,284,1547,1547,284,1628,284,284,284,284,284,284,284,284,284,284,284,40,1811,1811,993,1899,993,993,993,993,993,993,993,993,299,1045,1045,1045,1045,1045,1045,1045,1045,299,1129,1129,1129,1129,1129,1129,299,1255,1255,1255,1255,1255,299,1414,1414,1414,299,1561,1561,299,299,299,299,299,299,299,299,299,299,299,40,1068,1068,1068,1068,1068,1068,1068,322,1152,1152,1152,1152,1152,1152,322,1278,1278,1278,1278,322,1436,1436,1436,322,1577,322,322,322,322,322,322,322,322,322,322,322,40,1184,1184,1184,1184,1184,354,1309,1309,1309,1309,354,1462,1462,354,1592,354,354,354,354,354,354,354,354,354,354,40,1346,1346,1346,397,1489,1489,397,397,397,397,397,397,397,397,397,397,397,40,1513,452,452,452,452,452,452,452,452,452,452,40,520,520,520,520,520,520,520,520,520,40,603,603,603,603,603,603,603,40,693,693,693,693,693,693,40,779,779,779,779,40,849,849,849,40,892,40,40,40,40,40,40,40,40,40,40,40,40,40,7,1816,1816,1000,1000,1000,1000,1000,1000,1000,1000,1000,306,1052,1052,1052,1052,1052,1052,1052,306,1136,1136,1136,1136,1136,1136,306,1262,1262,1262,1262,306,1421,1421,1421,306,1566,306,306,306,306,306,306,306,306,306,306,306,47,1075,1075,1075,1075,1075,1075,1075,329,1159,1159,1159,1159,1159,329,1285,1285,1285,1285,329,1443,1443,329,1581,329,329,329,329,329,329,329,329,329,329,47,1191,1191,1191,1191,1191,361,1316,1316,1316,361,1468,1468,361,361,361,361,361,361,361,361,361,361,361,47,1353,1353,1353,404,1494,404,404,404,404,404,404,404,404,404,404,47,1517,459,459,459,459,459,459,459,459,459,459,47,527,527,527,527,527,527,527,527,47,610,610,610,610,610,610,610,47,700,700,700,700,700,47,786,786,786,786,47,856,856,47,896,47,47,47,47,47,47,47,47,47,47,47,47,47,7,1083,1083,1083,1083,1083,1083,337,1167,1167,1167,1167,1167,337,1293,1293,1293,337,1449,1449,337,337,337,337,337,337,337,337,337,337,337,55,1199,1199,1199,1199,369,1324,1324,1324,369,1473,369,369,369,369,369,369,369,369,369,369,55,1360,1360,412,1498,412,412,412,412,412,412,412,412,412,412,55,467,467,467,467,467,467,467,467,467,55,535,535,535,535,535,535,535,535,55,618,618,618,618,618,618,55,708,708,708,708,708,55,794,794,794,55,862,862,55,55,55,55,55,55,55,55,55,55,55,55,55,7,1209,1209,1209,1209,379,1332,1332,379,1478,379,379,379,379,379,379,379,379,379,379,65,1367,1367,422,422,422,422,422,422,422,422,422,422,65,477,477,477,477,477,477,477,477,477,65,545,545,545,545,545,545,545,65,628,628,628,628,628,628,65,718,718,718,718,65,803,803,803,65,868,65,65,65,65,65,65,65,65,65,65,65,65,65,7,1373,433,433,433,433,433,433,433,433,433,433,76,488,488,488,488,488,488,488,488,76,556,556,556,556,556,556,556,76,639,639,639,639,639,76,729,729,729,729,76,811,811,76,873,76,76,76,76,76,76,76,76,76,76,76,76,7,500,500,500,500,500,500,500,500,88,568,568,568,568,568,568,88,651,651,651,651,651,88,739,739,739,88,818,818,88,88,88,88,88,88,88,88,88,88,88,88,88,7,582,582,582,582,582,582,102,664,664,664,664,102,749,749,749,102,825,102,102,102,102,102,102,102,102,102,102,102,102,7,676,676,676,676,117,758,758,117,831,117,117,117,117,117,117,117,117,117,117,117,117,7,766,766,133,133,133,133,133,133,133,133,133,133,133,133,7,150,150,150,150,150,150,150,150,150,150,150,7,168,168,168,168,168,168,168,168,168,7,188,188,188,188,188,188,188,188,7,208,208,208,208,208,208,7,225,225,225,225,225,7,239,239,239,7,250,250,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [2086,2086,2086,2013,2087,2087,2013,2013,2013,2013,2013,2013,2013,1646,2088,2017,2017,2017,2017,2017,2017,2017,1646,2024,2024,2024,2024,2024,1646,2050,2050,2050,2050,1646,2078,2078,1646,2085,1646,1646,1646,1646,1646,1646,1646,1646,905,2089,2018,2018,2018,2018,2018,2018,1647,2025,2025,2025,2025,2025,1647,2051,2051,2051,1647,2079,2079,1647,1647,1647,1647,1647,1647,1647,1647,1647,905,2031,2031,2031,2031,1653,2057,2057,2057,1653,2083,1653,1653,1653,1653,1653,1653,1653,1653,905,2070,2070,1673,2084,1673,1673,1673,1673,1673,1673,1673,1673,905,1723,1723,1723,1723,1723,1723,1723,905,1819,1819,1819,1819,1819,1819,905,1934,1934,1934,1934,905,1994,1994,1994,905,2011,905,905,905,905,905,905,905,905,905,905,260,2019,2019,2019,2019,2019,2019,1648,2026,2026,2026,2026,1648,2052,2052,2052,1648,2080,1648,1648,1648,1648,1648,1648,1648,1648,906,2032,2032,2032,2032,1654,2058,2058,1654,2016,1654,1654,1654,1654,1654,1654,1654,1654,906,2014,2015,1674,1674,1674,1674,1674,1674,1674,1674,906,1724,1724,1724,1724,1724,1724,1724,906,1820,1820,1820,1820,1820,906,1935,1935,1935,1935,906,1995,1995,906,2012,906,906,906,906,906,906,906,906,906,906,260,2037,2037,2037,1659,2063,2063,1659,1659,1659,1659,1659,1659,1659,1659,911,2074,1679,1679,1679,1679,1679,1679,1679,1679,911,1729,1729,1729,1729,1729,1729,911,1825,1825,1825,1825,1825,911,1940,1940,1940,911,2000,2000,911,911,911,911,911,911,911,911,911,911,260,2077,1693,1693,1693,1693,1693,1693,1693,925,1743,1743,1743,1743,1743,1743,925,1839,1839,1839,1839,925,1953,1953,1953,925,2007,925,925,925,925,925,925,925,925,925,925,260,1772,1772,1772,1772,1772,954,1866,1866,1866,1866,954,1971,1971,954,2010,954,954,954,954,954,954,954,954,954,260,1902,1902,1902,1006,1984,1984,1006,1006,1006,1006,1006,1006,1006,1006,1006,1006,260,1991,1090,1090,1090,1090,1090,1090,1090,1090,1090,260,1216,1216,1216,1216,1216,1216,1216,1216,260,1375,1375,1375,1375,1375,1375,260,1523,1523,1523,1523,1523,260,1607,1607,1607,260,1639,1639,260,260,260,260,260,260,260,260,260,260,260,260,30,2020,2020,2020,2020,2020,1649,2027,2027,2027,2027,1649,2053,2053,1649,2081,1649,1649,1649,1649,1649,1649,1649,1649,907,2033,2033,2033,1655,2059,2059,1655,1655,1655,1655,1655,1655,1655,1655,907,2071,1675,1675,1675,1675,1675,1675,1675,1675,907,1725,1725,1725,1725,1725,1725,907,1821,1821,1821,1821,1821,907,1936,1936,1936,907,1996,1996,907,907,907,907,907,907,907,907,907,907,261,2038,2038,2038,1660,2064,1660,1660,1660,1660,1660,1660,1660,1660,912,2075,1680,1680,1680,1680,1680,1680,1680,912,1730,1730,1730,1730,1730,1730,912,1826,1826,1826,1826,912,1941,1941,1941,912,2001,912,912,912,912,912,912,912,912,912,912,261,1694,1694,1694,1694,1694,1694,1694,926,1744,1744,1744,1744,1744,926,1840,1840,1840,1840,926,1954,1954,926,2008,926,926,926,926,926,926,926,926,926,261,1773,1773,1773,1773,1773,955,1867,1867,1867,955,1972,1972,955,955,955,955,955,955,955,955,955,955,261,1903,1903,1903,1007,1985,1007,1007,1007,1007,1007,1007,1007,1007,1007,261,1992,1091,1091,1091,1091,1091,1091,1091,1091,1091,261,1217,1217,1217,1217,1217,1217,1217,261,1376,1376,1376,1376,1376,1376,261,1524,1524,1524,1524,261,1608,1608,1608,261,1640,261,261,261,261,261,261,261,261,261,261,261,261,30,2042,2042,1664,2067,1664,1664,1664,1664,1664,1664,1664,916,1684,1684,1684,1684,1684,1684,1684,916,1734,1734,1734,1734,1734,916,1830,1830,1830,1830,916,1945,1945,916,2004,916,916,916,916,916,916,916,916,916,265,1698,1698,1698,1698,1698,1698,930,1748,1748,1748,1748,1748,930,1844,1844,1844,930,1958,1958,930,930,930,930,930,930,930,930,930,930,265,1777,1777,1777,1777,959,1871,1871,1871,959,1976,959,959,959,959,959,959,959,959,959,265,1907,1907,1011,1988,1011,1011,1011,1011,1011,1011,1011,1011,1011,265,1095,1095,1095,1095,1095,1095,1095,1095,265,1221,1221,1221,1221,1221,1221,1221,265,1380,1380,1380,1380,1380,265,1528,1528,1528,1528,265,1612,1612,265,1643,265,265,265,265,265,265,265,265,265,265,265,30,1707,1707,1707,1707,1707,1707,939,1757,1757,1757,1757,939,1853,1853,1853,939,1965,939,939,939,939,939,939,939,939,939,274,1786,1786,1786,1786,968,1880,1880,968,1981,968,968,968,968,968,968,968,968,968,274,1915,1915,1020,1020,1020,1020,1020,1020,1020,1020,1020,274,1104,1104,1104,1104,1104,1104,1104,1104,274,1230,1230,1230,1230,1230,1230,274,1389,1389,1389,1389,1389,274,1537,1537,1537,274,1620,1620,274,274,274,274,274,274,274,274,274,274,274,274,30,1801,1801,1801,983,1891,1891,983,983,983,983,983,983,983,983,983,289,1924,1035,1035,1035,1035,1035,1035,1035,1035,1035,289,1119,1119,1119,1119,1119,1119,1119,289,1245,1245,1245,1245,1245,1245,289,1404,1404,1404,1404,289,1551,1551,1551,289,1629,289,289,289,289,289,289,289,289,289,289,289,30,1931,1058,1058,1058,1058,1058,1058,1058,1058,312,1142,1142,1142,1142,1142,1142,1142,312,1268,1268,1268,1268,1268,312,1426,1426,1426,1426,312,1568,1568,312,1636,312,312,312,312,312,312,312,312,312,312,312,30,1174,1174,1174,1174,1174,1174,344,1299,1299,1299,1299,1299,344,1452,1452,1452,344,1584,1584,344,344,344,344,344,344,344,344,344,344,344,30,1336,1336,1336,1336,387,1479,1479,1479,387,1597,387,387,387,387,387,387,387,387,387,387,387,30,1504,1504,442,1604,442,442,442,442,442,442,442,442,442,442,30,510,510,510,510,510,510,510,510,510,510,30,593,593,593,593,593,593,593,593,30,683,683,683,683,683,683,683,30,769,769,769,769,769,30,839,839,839,839,30,883,883,30,902,30,30,30,30,30,30,30,30,30,30,30,30,30,8,2022,2022,2022,2022,2022,1651,2029,2029,2029,1651,2055,2055,1651,1651,1651,1651,1651,1651,1651,1651,909,2035,2035,2035,1657,2061,1657,1657,1657,1657,1657,1657,1657,1657,909,2073,1677,1677,1677,1677,1677,1677,1677,909,1727,1727,1727,1727,1727,1727,909,1823,1823,1823,1823,909,1938,1938,1938,909,1998,909,909,909,909,909,909,909,909,909,909,263,2040,2040,1662,2066,1662,1662,1662,1662,1662,1662,1662,914,1682,1682,1682,1682,1682,1682,1682,914,1732,1732,1732,1732,1732,914,1828,1828,1828,1828,914,1943,1943,914,2003,914,914,914,914,914,914,914,914,914,263,1696,1696,1696,1696,1696,1696,928,1746,1746,1746,1746,1746,928,1842,1842,1842,928,1956,1956,928,928,928,928,928,928,928,928,928,928,263,1775,1775,1775,1775,957,1869,1869,1869,957,1974,957,957,957,957,957,957,957,957,957,263,1905,1905,1009,1987,1009,1009,1009,1009,1009,1009,1009,1009,1009,263,1093,1093,1093,1093,1093,1093,1093,1093,263,1219,1219,1219,1219,1219,1219,1219,263,1378,1378,1378,1378,1378,263,1526,1526,1526,1526,263,1610,1610,263,1642,263,263,263,263,263,263,263,263,263,263,263,32,2044,2044,1666,1666,1666,1666,1666,1666,1666,1666,918,1686,1686,1686,1686,1686,1686,918,1736,1736,1736,1736,1736,918,1832,1832,1832,918,1947,1947,918,918,918,918,918,918,918,918,918,918,267,1700,1700,1700,1700,1700,1700,932,1750,1750,1750,1750,932,1846,1846,1846,932,1960,932,932,932,932,932,932,932,932,932,267,1779,1779,1779,1779,961,1873,1873,961,1978,961,961,961,961,961,961,961,961,961,267,1909,1909,1013,1013,1013,1013,1013,1013,1013,1013,1013,267,1097,1097,1097,1097,1097,1097,1097,1097,267,1223,1223,1223,1223,1223,1223,267,1382,1382,1382,1382,1382,267,1530,1530,1530,267,1614,1614,267,267,267,267,267,267,267,267,267,267,267,267,32,1709,1709,1709,1709,1709,941,1759,1759,1759,1759,941,1855,1855,941,1967,941,941,941,941,941,941,941,941,941,276,1788,1788,1788,970,1882,1882,970,970,970,970,970,970,970,970,970,276,1917,1022,1022,1022,1022,1022,1022,1022,1022,1022,276,1106,1106,1106,1106,1106,1106,1106,276,1232,1232,1232,1232,1232,1232,276,1391,1391,1391,1391,276,1539,1539,1539,276,1622,276,276,276,276,276,276,276,276,276,276,276,32,1803,1803,1803,985,1893,985,985,985,985,985,985,985,985,985,291,1926,1037,1037,1037,1037,1037,1037,1037,1037,291,1121,1121,1121,1121,1121,1121,1121,291,1247,1247,1247,1247,1247,291,1406,1406,1406,1406,291,1553,1553,291,1631,291,291,291,291,291,291,291,291,291,291,291,32,1060,1060,1060,1060,1060,1060,1060,1060,314,1144,1144,1144,1144,1144,1144,314,1270,1270,1270,1270,1270,314,1428,1428,1428,314,1570,1570,314,314,314,314,314,314,314,314,314,314,314,32,1176,1176,1176,1176,1176,1176,346,1301,1301,1301,1301,346,1454,1454,1454,346,1586,346,346,346,346,346,346,346,346,346,346,346,32,1338,1338,1338,1338,389,1481,1481,389,1599,389,389,389,389,389,389,389,389,389,389,32,1506,1506,444,444,444,444,444,444,444,444,444,444,444,32,512,512,512,512,512,512,512,512,512,32,595,595,595,595,595,595,595,595,32,685,685,685,685,685,685,32,771,771,771,771,771,32,841,841,841,32,885,885,32,32,32,32,32,32,32,32,32,32,32,32,32,32,8,2048,1670,1670,1670,1670,1670,1670,1670,922,1690,1690,1690,1690,1690,1690,922,1740,1740,1740,1740,922,1836,1836,1836,922,1951,922,922,922,922,922,922,922,922,922,271,1704,1704,1704,1704,1704,936,1754,1754,1754,1754,936,1850,1850,936,1964,936,936,936,936,936,936,936,936,936,271,1783,1783,1783,965,1877,1877,965,965,965,965,965,965,965,965,965,271,1913,1017,1017,1017,1017,1017,1017,1017,1017,1017,271,1101,1101,1101,1101,1101,1101,1101,271,1227,1227,1227,1227,1227,1227,271,1386,1386,1386,1386,271,1534,1534,1534,271,1618,271,271,271,271,271,271,271,271,271,271,271,36,1713,1713,1713,1713,1713,945,1763,1763,1763,945,1859,1859,945,945,945,945,945,945,945,945,945,280,1792,1792,1792,974,1886,974,974,974,974,974,974,974,974,974,280,1921,1026,1026,1026,1026,1026,1026,1026,1026,280,1110,1110,1110,1110,1110,1110,1110,280,1236,1236,1236,1236,1236,280,1395,1395,1395,1395,280,1543,1543,280,1626,280,280,280,280,280,280,280,280,280,280,280,36,1807,1807,989,1897,989,989,989,989,989,989,989,989,295,1041,1041,1041,1041,1041,1041,1041,1041,295,1125,1125,1125,1125,1125,1125,295,1251,1251,1251,1251,1251,295,1410,1410,1410,295,1557,1557,295,295,295,295,295,295,295,295,295,295,295,36,1064,1064,1064,1064,1064,1064,1064,318,1148,1148,1148,1148,1148,1148,318,1274,1274,1274,1274,318,1432,1432,1432,318,1574,318,318,318,318,318,318,318,318,318,318,318,36,1180,1180,1180,1180,1180,350,1305,1305,1305,1305,350,1458,1458,350,1590,350,350,350,350,350,350,350,350,350,350,36,1342,1342,1342,393,1485,1485,393,393,393,393,393,393,393,393,393,393,393,36,1510,448,448,448,448,448,448,448,448,448,448,36,516,516,516,516,516,516,516,516,516,36,599,599,599,599,599,599,599,36,689,689,689,689,689,689,36,775,775,775,775,36,845,845,845,36,889,36,36,36,36,36,36,36,36,36,36,36,36,36,8,1718,1718,1718,1718,950,1768,1768,1768,950,1864,950,950,950,950,950,950,950,950,950,285,1797,1797,979,1890,979,979,979,979,979,979,979,979,285,1031,1031,1031,1031,1031,1031,1031,1031,285,1115,1115,1115,1115,1115,1115,285,1241,1241,1241,1241,1241,285,1400,1400,1400,285,1548,1548,285,285,285,285,285,285,285,285,285,285,285,41,1812,1812,994,994,994,994,994,994,994,994,994,300,1046,1046,1046,1046,1046,1046,1046,300,1130,1130,1130,1130,1130,1130,300,1256,1256,1256,1256,300,1415,1415,1415,300,1562,300,300,300,300,300,300,300,300,300,300,300,41,1069,1069,1069,1069,1069,1069,1069,323,1153,1153,1153,1153,1153,323,1279,1279,1279,1279,323,1437,1437,323,1578,323,323,323,323,323,323,323,323,323,323,41,1185,1185,1185,1185,1185,355,1310,1310,1310,355,1463,1463,355,355,355,355,355,355,355,355,355,355,355,41,1347,1347,1347,398,1490,398,398,398,398,398,398,398,398,398,398,41,1514,453,453,453,453,453,453,453,453,453,453,41,521,521,521,521,521,521,521,521,41,604,604,604,604,604,604,604,41,694,694,694,694,694,41,780,780,780,780,41,850,850,41,893,41,41,41,41,41,41,41,41,41,41,41,41,41,8,1817,1001,1001,1001,1001,1001,1001,1001,1001,307,1053,1053,1053,1053,1053,1053,1053,307,1137,1137,1137,1137,1137,307,1263,1263,1263,1263,307,1422,1422,307,1567,307,307,307,307,307,307,307,307,307,307,48,1076,1076,1076,1076,1076,1076,330,1160,1160,1160,1160,1160,330,1286,1286,1286,330,1444,1444,330,330,330,330,330,330,330,330,330,330,330,48,1192,1192,1192,1192,362,1317,1317,1317,362,1469,362,362,362,362,362,362,362,362,362,362,48,1354,1354,405,1495,405,405,405,405,405,405,405,405,405,405,48,460,460,460,460,460,460,460,460,460,48,528,528,528,528,528,528,528,528,48,611,611,611,611,611,611,48,701,701,701,701,701,48,787,787,787,48,857,857,48,48,48,48,48,48,48,48,48,48,48,48,48,8,1084,1084,1084,1084,1084,1084,338,1168,1168,1168,1168,338,1294,1294,1294,338,1450,338,338,338,338,338,338,338,338,338,338,56,1200,1200,1200,1200,370,1325,1325,370,1474,370,370,370,370,370,370,370,370,370,370,56,1361,1361,413,413,413,413,413,413,413,413,413,413,56,468,468,468,468,468,468,468,468,468,56,536,536,536,536,536,536,536,56,619,619,619,619,619,619,56,709,709,709,709,56,795,795,795,56,863,56,56,56,56,56,56,56,56,56,56,56,56,56,8,1210,1210,1210,380,1333,1333,380,380,380,380,380,380,380,380,380,380,66,1368,423,423,423,423,423,423,423,423,423,423,66,478,478,478,478,478,478,478,478,66,546,546,546,546,546,546,546,66,629,629,629,629,629,66,719,719,719,719,66,804,804,66,869,66,66,66,66,66,66,66,66,66,66,66,66,8,1374,434,434,434,434,434,434,434,434,434,77,489,489,489,489,489,489,489,489,77,557,557,557,557,557,557,77,640,640,640,640,640,77,730,730,730,77,812,812,77,77,77,77,77,77,77,77,77,77,77,77,77,8,501,501,501,501,501,501,501,89,569,569,569,569,569,569,89,652,652,652,652,89,740,740,740,89,819,89,89,89,89,89,89,89,89,89,89,89,89,8,583,583,583,583,583,103,665,665,665,665,103,750,750,103,826,103,103,103,103,103,103,103,103,103,103,103,103,8,677,677,677,118,759,759,118,118,118,118,118,118,118,118,118,118,118,118,8,767,134,134,134,134,134,134,134,134,134,134,134,134,8,151,151,151,151,151,151,151,151,151,151,8,169,169,169,169,169,169,169,169,169,8,189,189,189,189,189,189,189,8,209,209,209,209,209,209,8,226,226,226,226,8,240,240,240,8,251,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [2023,2023,2023,2023,1652,2030,2030,2030,1652,2056,1652,1652,1652,1652,1652,1652,1652,1652,910,2036,2036,1658,2062,1658,1658,1658,1658,1658,1658,1658,910,1678,1678,1678,1678,1678,1678,1678,910,1728,1728,1728,1728,1728,910,1824,1824,1824,1824,910,1939,1939,910,1999,910,910,910,910,910,910,910,910,910,264,2041,2041,1663,1663,1663,1663,1663,1663,1663,1663,915,1683,1683,1683,1683,1683,1683,915,1733,1733,1733,1733,1733,915,1829,1829,1829,915,1944,1944,915,915,915,915,915,915,915,915,915,915,264,1697,1697,1697,1697,1697,1697,929,1747,1747,1747,1747,929,1843,1843,1843,929,1957,929,929,929,929,929,929,929,929,929,264,1776,1776,1776,1776,958,1870,1870,958,1975,958,958,958,958,958,958,958,958,958,264,1906,1906,1010,1010,1010,1010,1010,1010,1010,1010,1010,264,1094,1094,1094,1094,1094,1094,1094,1094,264,1220,1220,1220,1220,1220,1220,264,1379,1379,1379,1379,1379,264,1527,1527,1527,264,1611,1611,264,264,264,264,264,264,264,264,264,264,264,264,33,2045,1667,1667,1667,1667,1667,1667,1667,919,1687,1687,1687,1687,1687,1687,919,1737,1737,1737,1737,919,1833,1833,1833,919,1948,919,919,919,919,919,919,919,919,919,268,1701,1701,1701,1701,1701,933,1751,1751,1751,1751,933,1847,1847,933,1961,933,933,933,933,933,933,933,933,933,268,1780,1780,1780,962,1874,1874,962,962,962,962,962,962,962,962,962,268,1910,1014,1014,1014,1014,1014,1014,1014,1014,1014,268,1098,1098,1098,1098,1098,1098,1098,268,1224,1224,1224,1224,1224,1224,268,1383,1383,1383,1383,268,1531,1531,1531,268,1615,268,268,268,268,268,268,268,268,268,268,268,33,1710,1710,1710,1710,1710,942,1760,1760,1760,942,1856,1856,942,942,942,942,942,942,942,942,942,277,1789,1789,1789,971,1883,971,971,971,971,971,971,971,971,971,277,1918,1023,1023,1023,1023,1023,1023,1023,1023,277,1107,1107,1107,1107,1107,1107,1107,277,1233,1233,1233,1233,1233,277,1392,1392,1392,1392,277,1540,1540,277,1623,277,277,277,277,277,277,277,277,277,277,277,33,1804,1804,986,1894,986,986,986,986,986,986,986,986,292,1038,1038,1038,1038,1038,1038,1038,1038,292,1122,1122,1122,1122,1122,1122,292,1248,1248,1248,1248,1248,292,1407,1407,1407,292,1554,1554,292,292,292,292,292,292,292,292,292,292,292,33,1061,1061,1061,1061,1061,1061,1061,315,1145,1145,1145,1145,1145,1145,315,1271,1271,1271,1271,315,1429,1429,1429,315,1571,315,315,315,315,315,315,315,315,315,315,315,33,1177,1177,1177,1177,1177,347,1302,1302,1302,1302,347,1455,1455,347,1587,347,347,347,347,347,347,347,347,347,347,33,1339,1339,1339,390,1482,1482,390,390,390,390,390,390,390,390,390,390,390,33,1507,445,445,445,445,445,445,445,445,445,445,33,513,513,513,513,513,513,513,513,513,33,596,596,596,596,596,596,596,33,686,686,686,686,686,686,33,772,772,772,772,33,842,842,842,33,886,33,33,33,33,33,33,33,33,33,33,33,33,33,9,2049,1671,1671,1671,1671,1671,1671,1671,923,1691,1691,1691,1691,1691,923,1741,1741,1741,1741,923,1837,1837,923,1952,923,923,923,923,923,923,923,923,923,272,1705,1705,1705,1705,1705,937,1755,1755,1755,937,1851,1851,937,937,937,937,937,937,937,937,937,272,1784,1784,1784,966,1878,966,966,966,966,966,966,966,966,966,272,1914,1018,1018,1018,1018,1018,1018,1018,1018,272,1102,1102,1102,1102,1102,1102,1102,272,1228,1228,1228,1228,1228,272,1387,1387,1387,1387,272,1535,1535,272,1619,272,272,272,272,272,272,272,272,272,272,272,37,1714,1714,1714,1714,946,1764,1764,1764,946,1860,946,946,946,946,946,946,946,946,946,281,1793,1793,975,1887,975,975,975,975,975,975,975,975,281,1027,1027,1027,1027,1027,1027,1027,1027,281,1111,1111,1111,1111,1111,1111,281,1237,1237,1237,1237,1237,281,1396,1396,1396,281,1544,1544,281,281,281,281,281,281,281,281,281,281,281,37,1808,1808,990,990,990,990,990,990,990,990,990,296,1042,1042,1042,1042,1042,1042,1042,296,1126,1126,1126,1126,1126,1126,296,1252,1252,1252,1252,296,1411,1411,1411,296,1558,296,296,296,296,296,296,296,296,296,296,296,37,1065,1065,1065,1065,1065,1065,1065,319,1149,1149,1149,1149,1149,319,1275,1275,1275,1275,319,1433,1433,319,1575,319,319,319,319,319,319,319,319,319,319,37,1181,1181,1181,1181,1181,351,1306,1306,1306,351,1459,1459,351,351,351,351,351,351,351,351,351,351,351,37,1343,1343,1343,394,1486,394,394,394,394,394,394,394,394,394,394,37,1511,449,449,449,449,449,449,449,449,449,449,37,517,517,517,517,517,517,517,517,37,600,600,600,600,600,600,600,37,690,690,690,690,690,37,776,776,776,776,37,846,846,37,890,37,37,37,37,37,37,37,37,37,37,37,37,37,9,1719,1719,1719,1719,951,1769,1769,951,1865,951,951,951,951,951,951,951,951,286,1798,1798,980,980,980,980,980,980,980,980,980,286,1032,1032,1032,1032,1032,1032,1032,286,1116,1116,1116,1116,1116,1116,286,1242,1242,1242,1242,286,1401,1401,1401,286,1549,286,286,286,286,286,286,286,286,286,286,286,42,1813,995,995,995,995,995,995,995,995,301,1047,1047,1047,1047,1047,1047,1047,301,1131,1131,1131,1131,1131,301,1257,1257,1257,1257,301,1416,1416,301,1563,301,301,301,301,301,301,301,301,301,301,42,1070,1070,1070,1070,1070,1070,324,1154,1154,1154,1154,1154,324,1280,1280,1280,324,1438,1438,324,324,324,324,324,324,324,324,324,324,324,42,1186,1186,1186,1186,356,1311,1311,1311,356,1464,356,356,356,356,356,356,356,356,356,356,42,1348,1348,399,1491,399,399,399,399,399,399,399,399,399,399,42,454,454,454,454,454,454,454,454,454,42,522,522,522,522,522,522,522,522,42,605,605,605,605,605,605,42,695,695,695,695,695,42,781,781,781,42,851,851,42,42,42,42,42,42,42,42,42,42,42,42,42,9,1818,1002,1002,1002,1002,1002,1002,1002,1002,308,1054,1054,1054,1054,1054,1054,308,1138,1138,1138,1138,1138,308,1264,1264,1264,308,1423,1423,308,308,308,308,308,308,308,308,308,308,308,49,1077,1077,1077,1077,1077,1077,331,1161,1161,1161,1161,331,1287,1287,1287,331,1445,331,331,331,331,331,331,331,331,331,331,49,1193,1193,1193,1193,363,1318,1318,363,1470,363,363,363,363,363,363,363,363,363,363,49,1355,1355,406,406,406,406,406,406,406,406,406,406,49,461,461,461,461,461,461,461,461,461,49,529,529,529,529,529,529,529,49,612,612,612,612,612,612,49,702,702,702,702,49,788,788,788,49,858,49,49,49,49,49,49,49,49,49,49,49,49,49,9,1085,1085,1085,1085,1085,339,1169,1169,1169,1169,339,1295,1295,339,1451,339,339,339,339,339,339,339,339,339,339,57,1201,1201,1201,371,1326,1326,371,371,371,371,371,371,371,371,371,371,57,1362,414,414,414,414,414,414,414,414,414,414,57,469,469,469,469,469,469,469,469,57,537,537,537,537,537,537,537,57,620,620,620,620,620,57,710,710,710,710,57,796,796,57,864,57,57,57,57,57,57,57,57,57,57,57,57,9,1211,1211,1211,381,1334,381,381,381,381,381,381,381,381,381,381,67,1369,424,424,424,424,424,424,424,424,424,67,479,479,479,479,479,479,479,479,67,547,547,547,547,547,547,67,630,630,630,630,630,67,720,720,720,67,805,805,67,67,67,67,67,67,67,67,67,67,67,67,67,9,435,435,435,435,435,435,435,435,435,78,490,490,490,490,490,490,490,78,558,558,558,558,558,558,78,641,641,641,641,78,731,731,731,78,813,78,78,78,78,78,78,78,78,78,78,78,78,9,502,502,502,502,502,502,502,90,570,570,570,570,570,90,653,653,653,653,90,741,741,90,820,90,90,90,90,90,90,90,90,90,90,90,90,9,584,584,584,584,584,104,666,666,666,104,751,751,104,104,104,104,104,104,104,104,104,104,104,104,9,678,678,678,119,760,119,119,119,119,119,119,119,119,119,119,119,119,9,768,135,135,135,135,135,135,135,135,135,135,135,9,152,152,152,152,152,152,152,152,152,152,9,170,170,170,170,170,170,170,170,9,190,190,190,190,190,190,190,9,210,210,210,210,210,9,227,227,227,227,9,241,241,9,252,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [1672,1672,1672,1672,1672,1672,924,1692,1692,1692,1692,1692,924,1742,1742,1742,924,1838,1838,924,924,924,924,924,924,924,924,924,273,1706,1706,1706,1706,938,1756,1756,1756,938,1852,938,938,938,938,938,938,938,938,938,273,1785,1785,967,1879,967,967,967,967,967,967,967,967,273,1019,1019,1019,1019,1019,1019,1019,1019,273,1103,1103,1103,1103,1103,1103,273,1229,1229,1229,1229,1229,273,1388,1388,1388,273,1536,1536,273,273,273,273,273,273,273,273,273,273,273,38,1715,1715,1715,1715,947,1765,1765,947,1861,947,947,947,947,947,947,947,947,282,1794,1794,976,976,976,976,976,976,976,976,976,282,1028,1028,1028,1028,1028,1028,1028,282,1112,1112,1112,1112,1112,1112,282,1238,1238,1238,1238,282,1397,1397,1397,282,1545,282,282,282,282,282,282,282,282,282,282,282,38,1809,991,991,991,991,991,991,991,991,297,1043,1043,1043,1043,1043,1043,1043,297,1127,1127,1127,1127,1127,297,1253,1253,1253,1253,297,1412,1412,297,1559,297,297,297,297,297,297,297,297,297,297,38,1066,1066,1066,1066,1066,1066,320,1150,1150,1150,1150,1150,320,1276,1276,1276,320,1434,1434,320,320,320,320,320,320,320,320,320,320,320,38,1182,1182,1182,1182,352,1307,1307,1307,352,1460,352,352,352,352,352,352,352,352,352,352,38,1344,1344,395,1487,395,395,395,395,395,395,395,395,395,395,38,450,450,450,450,450,450,450,450,450,38,518,518,518,518,518,518,518,518,38,601,601,601,601,601,601,38,691,691,691,691,691,38,777,777,777,38,847,847,38,38,38,38,38,38,38,38,38,38,38,38,38,10,1720,1720,1720,952,1770,1770,952,952,952,952,952,952,952,952,952,287,1799,981,981,981,981,981,981,981,981,287,1033,1033,1033,1033,1033,1033,1033,287,1117,1117,1117,1117,1117,287,1243,1243,1243,1243,287,1402,1402,287,1550,287,287,287,287,287,287,287,287,287,287,43,1722,996,996,996,996,996,996,996,996,302,1048,1048,1048,1048,1048,1048,302,1132,1132,1132,1132,1132,302,1258,1258,1258,302,1417,1417,302,302,302,302,302,302,302,302,302,302,302,43,1071,1071,1071,1071,1071,1071,325,1155,1155,1155,1155,325,1281,1281,1281,325,1439,325,325,325,325,325,325,325,325,325,325,43,1187,1187,1187,1187,357,1312,1312,357,1465,357,357,357,357,357,357,357,357,357,357,43,1349,1349,400,400,400,400,400,400,400,400,400,400,43,455,455,455,455,455,455,455,455,455,43,523,523,523,523,523,523,523,43,606,606,606,606,606,606,43,696,696,696,696,43,782,782,782,43,852,43,43,43,43,43,43,43,43,43,43,43,43,43,10,1003,1003,1003,1003,1003,1003,1003,309,1055,1055,1055,1055,1055,1055,309,1139,1139,1139,1139,309,1265,1265,1265,309,1424,309,309,309,309,309,309,309,309,309,309,50,1078,1078,1078,1078,1078,332,1162,1162,1162,1162,332,1288,1288,332,1446,332,332,332,332,332,332,332,332,332,332,50,1194,1194,1194,364,1319,1319,364,364,364,364,364,364,364,364,364,364,50,1356,407,407,407,407,407,407,407,407,407,407,50,462,462,462,462,462,462,462,462,50,530,530,530,530,530,530,530,50,613,613,613,613,613,50,703,703,703,703,50,789,789,50,859,50,50,50,50,50,50,50,50,50,50,50,50,10,1086,1086,1086,1086,1086,340,1170,1170,1170,340,1296,1296,340,340,340,340,340,340,340,340,340,340,58,1202,1202,1202,372,1327,372,372,372,372,372,372,372,372,372,372,58,1363,415,415,415,415,415,415,415,415,415,58,470,470,470,470,470,470,470,470,58,538,538,538,538,538,538,58,621,621,621,621,621,58,711,711,711,58,797,797,58,58,58,58,58,58,58,58,58,58,58,58,58,10,1212,1212,382,1335,382,382,382,382,382,382,382,382,382,68,425,425,425,425,425,425,425,425,425,68,480,480,480,480,480,480,480,68,548,548,548,548,548,548,68,631,631,631,631,68,721,721,721,68,806,68,68,68,68,68,68,68,68,68,68,68,68,10,436,436,436,436,436,436,436,436,79,491,491,491,491,491,491,491,79,559,559,559,559,559,79,642,642,642,642,79,732,732,79,814,79,79,79,79,79,79,79,79,79,79,79,79,10,503,503,503,503,503,503,91,571,571,571,571,571,91,654,654,654,91,742,742,91,91,91,91,91,91,91,91,91,91,91,91,10,585,585,585,585,105,667,667,667,105,752,105,105,105,105,105,105,105,105,105,105,105,105,10,679,679,120,761,120,120,120,120,120,120,120,120,120,120,120,10,136,136,136,136,136,136,136,136,136,136,136,10,153,153,153,153,153,153,153,153,153,10,171,171,171,171,171,171,171,171,10,191,191,191,191,191,191,10,211,211,211,211,211,10,228,228,228,10,242,242,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [1721,1721,1721,953,1771,953,953,953,953,953,953,953,953,288,1800,982,982,982,982,982,982,982,982,288,1034,1034,1034,1034,1034,1034,288,1118,1118,1118,1118,1118,288,1244,1244,1244,288,1403,1403,288,288,288,288,288,288,288,288,288,288,288,44,997,997,997,997,997,997,997,303,1049,1049,1049,1049,1049,1049,303,1133,1133,1133,1133,303,1259,1259,1259,303,1418,303,303,303,303,303,303,303,303,303,303,44,1072,1072,1072,1072,1072,326,1156,1156,1156,1156,326,1282,1282,326,1440,326,326,326,326,326,326,326,326,326,326,44,1188,1188,1188,358,1313,1313,358,358,358,358,358,358,358,358,358,358,44,1350,401,401,401,401,401,401,401,401,401,401,44,456,456,456,456,456,456,456,456,44,524,524,524,524,524,524,524,44,607,607,607,607,607,44,697,697,697,697,44,783,783,44,853,44,44,44,44,44,44,44,44,44,44,44,44,11,1004,1004,1004,1004,1004,1004,1004,310,1056,1056,1056,1056,1056,310,1140,1140,1140,1140,310,1266,1266,310,1425,310,310,310,310,310,310,310,310,310,310,51,1079,1079,1079,1079,1079,333,1163,1163,1163,333,1289,1289,333,333,333,333,333,333,333,333,333,333,51,1195,1195,1195,365,1320,365,365,365,365,365,365,365,365,365,365,51,1357,408,408,408,408,408,408,408,408,408,51,463,463,463,463,463,463,463,463,51,531,531,531,531,531,531,51,614,614,614,614,614,51,704,704,704,51,790,790,51,51,51,51,51,51,51,51,51,51,51,51,51,11,1087,1087,1087,1087,341,1171,1171,1171,341,1297,341,341,341,341,341,341,341,341,341,341,59,1203,1203,373,1328,373,373,373,373,373,373,373,373,373,59,416,416,416,416,416,416,416,416,416,59,471,471,471,471,471,471,471,59,539,539,539,539,539,539,59,622,622,622,622,59,712,712,712,59,798,59,59,59,59,59,59,59,59,59,59,59,59,11,1213,1213,383,383,383,383,383,383,383,383,383,383,69,426,426,426,426,426,426,426,426,69,481,481,481,481,481,481,481,69,549,549,549,549,549,69,632,632,632,632,69,722,722,69,807,69,69,69,69,69,69,69,69,69,69,69,69,11,437,437,437,437,437,437,437,437,80,492,492,492,492,492,492,80,560,560,560,560,560,80,643,643,643,80,733,733,80,80,80,80,80,80,80,80,80,80,80,80,11,504,504,504,504,504,504,92,572,572,572,572,92,655,655,655,92,743,92,92,92,92,92,92,92,92,92,92,92,92,11,586,586,586,586,106,668,668,106,753,106,106,106,106,106,106,106,106,106,106,106,11,680,680,121,121,121,121,121,121,121,121,121,121,121,121,11,137,137,137,137,137,137,137,137,137,137,11,154,154,154,154,154,154,154,154,154,11,172,172,172,172,172,172,172,11,192,192,192,192,192,192,11,212,212,212,212,11,229,229,229,11,243,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [1005,1005,1005,1005,1005,1005,311,1057,1057,1057,1057,1057,311,1141,1141,1141,311,1267,1267,311,311,311,311,311,311,311,311,311,311,52,1080,1080,1080,1080,334,1164,1164,1164,334,1290,334,334,334,334,334,334,334,334,334,334,52,1196,1196,366,1321,366,366,366,366,366,366,366,366,366,52,409,409,409,409,409,409,409,409,409,52,464,464,464,464,464,464,464,52,532,532,532,532,532,532,52,615,615,615,615,52,705,705,705,52,791,52,52,52,52,52,52,52,52,52,52,52,52,12,1088,1088,1088,1088,342,1172,1172,342,1298,342,342,342,342,342,342,342,342,342,60,1204,1204,374,374,374,374,374,374,374,374,374,374,60,417,417,417,417,417,417,417,417,60,472,472,472,472,472,472,472,60,540,540,540,540,540,60,623,623,623,623,60,713,713,60,799,60,60,60,60,60,60,60,60,60,60,60,60,12,1214,384,384,384,384,384,384,384,384,384,70,427,427,427,427,427,427,427,427,70,482,482,482,482,482,482,70,550,550,550,550,550,70,633,633,633,70,723,723,70,70,70,70,70,70,70,70,70,70,70,70,12,438,438,438,438,438,438,438,81,493,493,493,493,493,493,81,561,561,561,561,81,644,644,644,81,734,81,81,81,81,81,81,81,81,81,81,81,81,12,505,505,505,505,505,93,573,573,573,573,93,656,656,93,744,93,93,93,93,93,93,93,93,93,93,93,12,587,587,587,107,669,669,107,107,107,107,107,107,107,107,107,107,107,107,12,681,122,122,122,122,122,122,122,122,122,122,122,12,138,138,138,138,138,138,138,138,138,138,12,155,155,155,155,155,155,155,155,12,173,173,173,173,173,173,173,12,193,193,193,193,193,12,213,213,213,213,12,230,230,12,244,12,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [1089,1089,1089,343,1173,1173,343,343,343,343,343,343,343,343,343,343,61,1205,375,375,375,375,375,375,375,375,375,61,418,418,418,418,418,418,418,418,61,473,473,473,473,473,473,61,541,541,541,541,541,61,624,624,624,61,714,714,61,61,61,61,61,61,61,61,61,61,61,61,13,1215,385,385,385,385,385,385,385,385,385,71,428,428,428,428,428,428,428,71,483,483,483,483,483,483,71,551,551,551,551,71,634,634,634,71,724,71,71,71,71,71,71,71,71,71,71,71,71,13,439,439,439,439,439,439,439,82,494,494,494,494,494,82,562,562,562,562,82,645,645,82,735,82,82,82,82,82,82,82,82,82,82,82,13,506,506,506,506,506,94,574,574,574,94,657,657,94,94,94,94,94,94,94,94,94,94,94,94,13,588,588,588,108,670,108,108,108,108,108,108,108,108,108,108,108,13,682,123,123,123,123,123,123,123,123,123,123,123,13,139,139,139,139,139,139,139,139,139,13,156,156,156,156,156,156,156,156,13,174,174,174,174,174,174,13,194,194,194,194,194,13,214,214,214,13,231,231,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [386,386,386,386,386,386,386,386,72,429,429,429,429,429,429,429,72,484,484,484,484,484,72,552,552,552,552,72,635,635,72,725,72,72,72,72,72,72,72,72,72,72,72,14,440,440,440,440,440,440,83,495,495,495,495,495,83,563,563,563,83,646,646,83,83,83,83,83,83,83,83,83,83,83,83,14,507,507,507,507,95,575,575,575,95,658,95,95,95,95,95,95,95,95,95,95,95,14,589,589,109,671,109,109,109,109,109,109,109,109,109,109,109,14,124,124,124,124,124,124,124,124,124,124,14,140,140,140,140,140,140,140,140,140,14,157,157,157,157,157,157,157,14,175,175,175,175,175,175,14,195,195,195,195,14,215,215,215,14,232,14,14,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [441,441,441,441,441,441,84,496,496,496,496,84,564,564,564,84,647,84,84,84,84,84,84,84,84,84,84,84,15,508,508,508,508,96,576,576,96,659,96,96,96,96,96,96,96,96,96,96,96,15,590,590,110,110,110,110,110,110,110,110,110,110,110,15,125,125,125,125,125,125,125,125,125,125,15,141,141,141,141,141,141,141,141,15,158,158,158,158,158,158,158,15,176,176,176,176,176,15,196,196,196,196,15,216,216,15,233,15,15,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [509,509,509,97,577,577,97,97,97,97,97,97,97,97,97,97,97,16,591,111,111,111,111,111,111,111,111,111,111,111,16,126,126,126,126,126,126,126,126,126,16,142,142,142,142,142,142,142,142,16,159,159,159,159,159,159,16,177,177,177,177,177,16,197,197,197,16,217,217,16,16,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [592,112,112,112,112,112,112,112,112,112,112,17,127,127,127,127,127,127,127,127,127,17,143,143,143,143,143,143,143,17,160,160,160,160,160,160,17,178,178,178,178,17,198,198,198,17,218,17,17,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [128,128,128,128,128,128,128,128,18,144,144,144,144,144,144,144,18,161,161,161,161,161,18,179,179,179,179,18,199,199,18,219,18,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [145,145,145,145,145,145,19,162,162,162,162,162,19,180,180,180,19,200,200,19,19,19,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [163,163,163,163,20,181,181,181,20,201,20,20,20,20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [182,182,21,202,21,21,21,21,21,21,21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,23,23,23,23,23,23,0]
  | 26 => [24,24,24,24,24,24,24,24,24,0]
  | 27 => [25,25,25,25,25,25,25,25,0]
  | 28 => [26,26,26,26,26,26,0]
  | 29 => [27,27,27,27,27,0]
  | 30 => [28,28,28,0]
  | 31 => [29,29,0]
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
  | 94 => []
  | 95 => [0]
  | _ => []


end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock5 : gateBlock 5=true := by decide +kernel

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock6 : gateBlock 6=true := by decide +kernel

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock7 : gateBlock 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock8 : gateBlock 8=true := by decide +kernel

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock9 : gateBlock 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock10 : gateBlock 10=true := by decide +kernel

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock11 : gateBlock 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock12 : gateBlock 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock13 : gateBlock 13=true := by decide +kernel

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock64 : gateBlock 64=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock65 : gateBlock 65=true := by decide +kernel

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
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

private theorem gateBlocks_9_19 (b : ℕ) (low : 9 ≤ b) (high : b < 19) : gateBlock b=true := by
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
  · exact gateBlock18

private theorem gateBlocks_0_19 (b : ℕ) (low : 0 ≤ b) (high : b < 19) : gateBlock b=true := by
  by_cases bound : b < 9
  · exact gateBlocks_0_9 b low bound
  · exact gateBlocks_9_19 b (by omega) high

private theorem gateBlocks_19_29 (b : ℕ) (low : 19 ≤ b) (high : b < 29) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_29_39 (b : ℕ) (low : 29 ≤ b) (high : b < 39) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_19_39 (b : ℕ) (low : 19 ≤ b) (high : b < 39) : gateBlock b=true := by
  by_cases bound : b < 29
  · exact gateBlocks_19_29 b low bound
  · exact gateBlocks_29_39 b (by omega) high

private theorem gateBlocks_0_39 (b : ℕ) (low : 0 ≤ b) (high : b < 39) : gateBlock b=true := by
  by_cases bound : b < 19
  · exact gateBlocks_0_19 b low bound
  · exact gateBlocks_19_39 b (by omega) high

private theorem gateBlocks_39_49 (b : ℕ) (low : 39 ≤ b) (high : b < 49) : gateBlock b=true := by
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

private theorem gateBlocks_49_59 (b : ℕ) (low : 49 ≤ b) (high : b < 59) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_39_59 (b : ℕ) (low : 39 ≤ b) (high : b < 59) : gateBlock b=true := by
  by_cases bound : b < 49
  · exact gateBlocks_39_49 b low bound
  · exact gateBlocks_49_59 b (by omega) high

private theorem gateBlocks_59_69 (b : ℕ) (low : 59 ≤ b) (high : b < 69) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock59
  · exact gateBlock60
  · exact gateBlock61
  · exact gateBlock62
  · exact gateBlock63
  · exact gateBlock64
  · exact gateBlock65
  · exact gateBlock66
  · exact gateBlock67
  · exact gateBlock68

private theorem gateBlocks_69_79 (b : ℕ) (low : 69 ≤ b) (high : b < 79) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_59_79 (b : ℕ) (low : 59 ≤ b) (high : b < 79) : gateBlock b=true := by
  by_cases bound : b < 69
  · exact gateBlocks_59_69 b low bound
  · exact gateBlocks_69_79 b (by omega) high

private theorem gateBlocks_39_79 (b : ℕ) (low : 39 ≤ b) (high : b < 79) : gateBlock b=true := by
  by_cases bound : b < 59
  · exact gateBlocks_39_59 b low bound
  · exact gateBlocks_59_79 b (by omega) high

private theorem gateBlocks_0_79 (b : ℕ) (low : 0 ≤ b) (high : b < 79) : gateBlock b=true := by
  by_cases bound : b < 39
  · exact gateBlocks_0_39 b low bound
  · exact gateBlocks_39_79 b (by omega) high

private theorem gateBlocks_79_89 (b : ℕ) (low : 79 ≤ b) (high : b < 89) : gateBlock b=true := by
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

private theorem gateBlocks_89_99 (b : ℕ) (low : 89 ≤ b) (high : b < 99) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_79_99 (b : ℕ) (low : 79 ≤ b) (high : b < 99) : gateBlock b=true := by
  by_cases bound : b < 89
  · exact gateBlocks_79_89 b low bound
  · exact gateBlocks_89_99 b (by omega) high

private theorem gateBlocks_99_109 (b : ℕ) (low : 99 ≤ b) (high : b < 109) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_109_119 (b : ℕ) (low : 109 ≤ b) (high : b < 119) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_99_119 (b : ℕ) (low : 99 ≤ b) (high : b < 119) : gateBlock b=true := by
  by_cases bound : b < 109
  · exact gateBlocks_99_109 b low bound
  · exact gateBlocks_109_119 b (by omega) high

private theorem gateBlocks_79_119 (b : ℕ) (low : 79 ≤ b) (high : b < 119) : gateBlock b=true := by
  by_cases bound : b < 99
  · exact gateBlocks_79_99 b low bound
  · exact gateBlocks_99_119 b (by omega) high

private theorem gateBlocks_119_129 (b : ℕ) (low : 119 ≤ b) (high : b < 129) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_119_139 (b : ℕ) (low : 119 ≤ b) (high : b < 139) : gateBlock b=true := by
  by_cases bound : b < 129
  · exact gateBlocks_119_129 b low bound
  · exact gateBlocks_129_139 b (by omega) high

private theorem gateBlocks_139_149 (b : ℕ) (low : 139 ≤ b) (high : b < 149) : gateBlock b=true := by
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

private theorem gateBlocks_149_159 (b : ℕ) (low : 149 ≤ b) (high : b < 159) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock149
  · exact gateBlock150
  · exact gateBlock151
  · exact gateBlock152
  · exact gateBlock153
  · exact gateBlock154
  · exact gateBlock155
  · exact gateBlock156
  · exact gateBlock157
  · exact gateBlock158

private theorem gateBlocks_139_159 (b : ℕ) (low : 139 ≤ b) (high : b < 159) : gateBlock b=true := by
  by_cases bound : b < 149
  · exact gateBlocks_139_149 b low bound
  · exact gateBlocks_149_159 b (by omega) high

private theorem gateBlocks_119_159 (b : ℕ) (low : 119 ≤ b) (high : b < 159) : gateBlock b=true := by
  by_cases bound : b < 139
  · exact gateBlocks_119_139 b low bound
  · exact gateBlocks_139_159 b (by omega) high

private theorem gateBlocks_79_159 (b : ℕ) (low : 79 ≤ b) (high : b < 159) : gateBlock b=true := by
  by_cases bound : b < 119
  · exact gateBlocks_79_119 b low bound
  · exact gateBlocks_119_159 b (by omega) high

private theorem gateBlocks_0_159 (b : ℕ) (low : 0 ≤ b) (high : b < 159) : gateBlock b=true := by
  by_cases bound : b < 79
  · exact gateBlocks_0_79 b low bound
  · exact gateBlocks_79_159 b (by omega) high

private theorem gateBlocks_159_168 (b : ℕ) (low : 159 ≤ b) (high : b < 168) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock159
  · exact gateBlock160
  · exact gateBlock161
  · exact gateBlock162
  · exact gateBlock163
  · exact gateBlock164
  · exact gateBlock165
  · exact gateBlock166
  · exact gateBlock167

private theorem gateBlocks_168_178 (b : ℕ) (low : 168 ≤ b) (high : b < 178) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_159_178 (b : ℕ) (low : 159 ≤ b) (high : b < 178) : gateBlock b=true := by
  by_cases bound : b < 168
  · exact gateBlocks_159_168 b low bound
  · exact gateBlocks_168_178 b (by omega) high

private theorem gateBlocks_178_188 (b : ℕ) (low : 178 ≤ b) (high : b < 188) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock178
  · exact gateBlock179
  · exact gateBlock180
  · exact gateBlock181
  · exact gateBlock182
  · exact gateBlock183
  · exact gateBlock184
  · exact gateBlock185
  · exact gateBlock186
  · exact gateBlock187

private theorem gateBlocks_188_198 (b : ℕ) (low : 188 ≤ b) (high : b < 198) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_178_198 (b : ℕ) (low : 178 ≤ b) (high : b < 198) : gateBlock b=true := by
  by_cases bound : b < 188
  · exact gateBlocks_178_188 b low bound
  · exact gateBlocks_188_198 b (by omega) high

private theorem gateBlocks_159_198 (b : ℕ) (low : 159 ≤ b) (high : b < 198) : gateBlock b=true := by
  by_cases bound : b < 178
  · exact gateBlocks_159_178 b low bound
  · exact gateBlocks_178_198 b (by omega) high

private theorem gateBlocks_198_208 (b : ℕ) (low : 198 ≤ b) (high : b < 208) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_208_218 (b : ℕ) (low : 208 ≤ b) (high : b < 218) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock208
  · exact gateBlock209
  · exact gateBlock210
  · exact gateBlock211
  · exact gateBlock212
  · exact gateBlock213
  · exact gateBlock214
  · exact gateBlock215
  · exact gateBlock216
  · exact gateBlock217

private theorem gateBlocks_198_218 (b : ℕ) (low : 198 ≤ b) (high : b < 218) : gateBlock b=true := by
  by_cases bound : b < 208
  · exact gateBlocks_198_208 b low bound
  · exact gateBlocks_208_218 b (by omega) high

private theorem gateBlocks_218_228 (b : ℕ) (low : 218 ≤ b) (high : b < 228) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock218
  · exact gateBlock219
  · exact gateBlock220
  · exact gateBlock221
  · exact gateBlock222
  · exact gateBlock223
  · exact gateBlock224
  · exact gateBlock225
  · exact gateBlock226
  · exact gateBlock227

private theorem gateBlocks_228_238 (b : ℕ) (low : 228 ≤ b) (high : b < 238) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_218_238 (b : ℕ) (low : 218 ≤ b) (high : b < 238) : gateBlock b=true := by
  by_cases bound : b < 228
  · exact gateBlocks_218_228 b low bound
  · exact gateBlocks_228_238 b (by omega) high

private theorem gateBlocks_198_238 (b : ℕ) (low : 198 ≤ b) (high : b < 238) : gateBlock b=true := by
  by_cases bound : b < 218
  · exact gateBlocks_198_218 b low bound
  · exact gateBlocks_218_238 b (by omega) high

private theorem gateBlocks_159_238 (b : ℕ) (low : 159 ≤ b) (high : b < 238) : gateBlock b=true := by
  by_cases bound : b < 198
  · exact gateBlocks_159_198 b low bound
  · exact gateBlocks_198_238 b (by omega) high

private theorem gateBlocks_238_248 (b : ℕ) (low : 238 ≤ b) (high : b < 248) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_248_258 (b : ℕ) (low : 248 ≤ b) (high : b < 258) : gateBlock b=true := by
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

private theorem gateBlocks_238_258 (b : ℕ) (low : 238 ≤ b) (high : b < 258) : gateBlock b=true := by
  by_cases bound : b < 248
  · exact gateBlocks_238_248 b low bound
  · exact gateBlocks_248_258 b (by omega) high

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

private theorem gateBlocks_258_278 (b : ℕ) (low : 258 ≤ b) (high : b < 278) : gateBlock b=true := by
  by_cases bound : b < 268
  · exact gateBlocks_258_268 b low bound
  · exact gateBlocks_268_278 b (by omega) high

private theorem gateBlocks_238_278 (b : ℕ) (low : 238 ≤ b) (high : b < 278) : gateBlock b=true := by
  by_cases bound : b < 258
  · exact gateBlocks_238_258 b low bound
  · exact gateBlocks_258_278 b (by omega) high

private theorem gateBlocks_278_288 (b : ℕ) (low : 278 ≤ b) (high : b < 288) : gateBlock b=true := by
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
  · exact gateBlock287

private theorem gateBlocks_288_298 (b : ℕ) (low : 288 ≤ b) (high : b < 298) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_278_298 (b : ℕ) (low : 278 ≤ b) (high : b < 298) : gateBlock b=true := by
  by_cases bound : b < 288
  · exact gateBlocks_278_288 b low bound
  · exact gateBlocks_288_298 b (by omega) high

private theorem gateBlocks_298_308 (b : ℕ) (low : 298 ≤ b) (high : b < 308) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock298
  · exact gateBlock299
  · exact gateBlock300
  · exact gateBlock301
  · exact gateBlock302
  · exact gateBlock303
  · exact gateBlock304
  · exact gateBlock305
  · exact gateBlock306
  · exact gateBlock307

private theorem gateBlocks_308_318 (b : ℕ) (low : 308 ≤ b) (high : b < 318) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock308
  · exact gateBlock309
  · exact gateBlock310
  · exact gateBlock311
  · exact gateBlock312
  · exact gateBlock313
  · exact gateBlock314
  · exact gateBlock315
  · exact gateBlock316
  · exact gateBlock317

private theorem gateBlocks_298_318 (b : ℕ) (low : 298 ≤ b) (high : b < 318) : gateBlock b=true := by
  by_cases bound : b < 308
  · exact gateBlocks_298_308 b low bound
  · exact gateBlocks_308_318 b (by omega) high

private theorem gateBlocks_278_318 (b : ℕ) (low : 278 ≤ b) (high : b < 318) : gateBlock b=true := by
  by_cases bound : b < 298
  · exact gateBlocks_278_298 b low bound
  · exact gateBlocks_298_318 b (by omega) high

private theorem gateBlocks_238_318 (b : ℕ) (low : 238 ≤ b) (high : b < 318) : gateBlock b=true := by
  by_cases bound : b < 278
  · exact gateBlocks_238_278 b low bound
  · exact gateBlocks_278_318 b (by omega) high

private theorem gateBlocks_159_318 (b : ℕ) (low : 159 ≤ b) (high : b < 318) : gateBlock b=true := by
  by_cases bound : b < 238
  · exact gateBlocks_159_238 b low bound
  · exact gateBlocks_238_318 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 318) : gateBlock b=true := by
  by_cases bound : b < 159
  · exact gateBlocks_0_159 b low bound
  · exact gateBlocks_159_318 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 2090 := hi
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 95 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 47 2 0 95

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 95 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 95 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=95) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 95 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 47 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
open ToroidalSide95Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 95)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=95 ∧ b*a/95 < width (gateData id).cap 0 0)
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
  (enum 46 b b (95-b)).map (b::·)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first95 : cover (initial 95) (origins 95) = true := by decide +kernel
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

private theorem byFirst_25_37 (b : ℕ) (low : 25 ≤ b) (high : b < 37) : cover (initial b) (origins b) = true := by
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
  · exact first36

private theorem byFirst_37_49 (b : ℕ) (low : 37 ≤ b) (high : b < 49) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first48

private theorem byFirst_25_49 (b : ℕ) (low : 25 ≤ b) (high : b < 49) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 37
  · exact byFirst_25_37 b low bound
  · exact byFirst_37_49 b (by omega) high

private theorem byFirst_2_49 (b : ℕ) (low : 2 ≤ b) (high : b < 49) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 25
  · exact byFirst_2_25 b low bound
  · exact byFirst_25_49 b (by omega) high

private theorem byFirst_49_60 (b : ℕ) (low : 49 ≤ b) (high : b < 60) : cover (initial b) (origins b) = true := by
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
  · exact first59

private theorem byFirst_60_72 (b : ℕ) (low : 60 ≤ b) (high : b < 72) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first71

private theorem byFirst_49_72 (b : ℕ) (low : 49 ≤ b) (high : b < 72) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 60
  · exact byFirst_49_60 b low bound
  · exact byFirst_60_72 b (by omega) high

private theorem byFirst_72_84 (b : ℕ) (low : 72 ≤ b) (high : b < 84) : cover (initial b) (origins b) = true := by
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
  · exact first83

private theorem byFirst_84_96 (b : ℕ) (low : 84 ≤ b) (high : b < 96) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first95

private theorem byFirst_72_96 (b : ℕ) (low : 72 ≤ b) (high : b < 96) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 84
  · exact byFirst_72_84 b low bound
  · exact byFirst_84_96 b (by omega) high

private theorem byFirst_49_96 (b : ℕ) (low : 49 ≤ b) (high : b < 96) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 72
  · exact byFirst_49_72 b low bound
  · exact byFirst_72_96 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 96) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 49
  · exact byFirst_2_49 b low bound
  · exact byFirst_49_96 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [95,0,0,0,0] := by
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
  · have eq : a = 95 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=95 ∧
      b*a/95 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide95Irreducible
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
namespace ToroidalSide95Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 95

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

end ToroidalSide95Strong
end

section
namespace ToroidalSide95Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 95 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [95,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[95,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [95,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide95Strong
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
namespace ToroidalSide95Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide95Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→95 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 95 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [95,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=95)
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
  change c.sum=95 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 95 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=95)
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

end ToroidalSide95Irreducible
end

section
namespace ToroidalSide95Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide95Strong
theorem shape95 (A : K→Finset K) (mass : (∑i,(A i).card)=95)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide95Irreducible
end
end ToroidalR8Vertical95

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical95.ToroidalSide95Irreducible.shape95
