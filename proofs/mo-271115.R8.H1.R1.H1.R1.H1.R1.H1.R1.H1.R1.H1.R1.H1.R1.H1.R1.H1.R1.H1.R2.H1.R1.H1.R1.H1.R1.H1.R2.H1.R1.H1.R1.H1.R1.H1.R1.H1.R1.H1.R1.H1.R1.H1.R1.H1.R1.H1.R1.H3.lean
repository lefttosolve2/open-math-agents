import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 93 by 93 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical93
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
namespace ToroidalSide93Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (93*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 93+15 ∧ 3*(3*t+4*q) ≤ 93+8 ∧ 3*p+2*(3*t+4*q) ≤ 93+1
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

end ToroidalSide93Strong
end

section
namespace ToroidalSide93Irreducible
open ToroidalSide93Strong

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
  let y:=93-r-2*p-3*t-4*q
  [93-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=93-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 93 ∧ (q=0 ∨ bound < 93*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 93*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 93*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((93*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(93*(e:ℤ)-a*x)+(b:ℤ)*(93*f-a*y)+(c:ℤ)*(93*g-a*p)+(d:ℤ)*(93*k-a*t)+(u:ℤ)*(93*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=93-(a+rest.sum)-2*p-3*t-4*q
  let x:=93-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 93 ∧ (q=0 ∨ bound < 93*u) := of_decide_eq_true ok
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
  have sc : 93*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((93*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 93*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 93*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [93-a,a,0,0,0]) : Wins (a::rest) [93,0,0,0,0] := by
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
  change Wins rest [93-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=93)
    (later : ∀ f : ℕ, f ≤ b*a/93 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [93,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 93-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 93*f ≤ b*a := by
    change score 4 b [93-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((93*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [93-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [93-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [93] [93,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,93,0,0,0] = true)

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
end ToroidalSide93Irreducible

end

section
namespace ToroidalSide93Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,1,2,0),(1,2,1,0),(1,2,3,0),(1,2,0,0),(1,1,1,11),(1,2,2,0),(1,1,1,10),(1,1,1,9),(1,1,1,5),(1,1,1,12),(1,1,1,13),(1,1,1,6),(1,1,1,8),(1,1,1,7),(1,1,7,0),(1,1,1,14),(1,1,8,0),(1,1,1,15),(1,1,1,4),(1,2,1,10),(1,1,1,16),(1,2,1,13),(1,2,1,11),(1,2,1,12),(1,1,1,17),(1,2,1,8),(1,2,1,9),(1,1,1,18),(1,2,1,14),(1,1,9,0),(1,2,1,7),(1,3,2,0),(1,3,0,0),(1,2,7,0),(1,2,2,10),(1,2,1,5),(1,1,6,0),(1,2,8,0),(1,1,1,19),(1,2,2,11),(1,2,1,6),(1,1,1,20),(1,2,1,15),(1,1,2,13),(1,2,2,6),(1,1,2,11),(1,2,2,8),(1,1,1,21),(1,1,2,12),(1,1,2,8),(1,1,2,10),(1,2,2,9),(1,1,2,7),(1,2,2,12),(1,2,3,12),(1,1,2,9),(1,1,2,6),(1,3,2,12),(1,2,3,13),(1,2,3,10),(1,3,2,10),(1,2,2,13),(1,2,3,11),(1,1,1,22),(1,2,1,4),(1,1,2,14),(1,3,2,14),(1,1,5,0),(1,1,1,23),(1,2,1,16),(1,2,2,7),(1,1,2,5),(1,1,1,24),(1,3,2,6),(1,2,2,5),(1,3,2,8),(1,2,3,14),(1,2,3,6),(2,3,0,0),(1,3,3,0),(1,2,1,17),(1,1,1,27),(1,2,6,0),(1,2,9,0),(1,2,3,15),(1,3,2,15),(1,3,2,17),(1,3,3,9),(1,1,10,0),(1,1,2,15),(1,2,2,14),(1,2,2,15),(1,2,3,9),(1,1,1,28),(1,3,2,11),(1,3,2,9),(1,2,3,8),(1,3,2,5),(2,3,14,0),(1,1,1,26),(1,3,2,19),(1,3,2,16),(1,3,3,11),(1,2,5,0),(93,124,1,0),(1,1,0,9),(1,1,1,25),(1,3,2,13),(1,3,3,12),(1,3,2,7),(1,1,2,17),(1,2,3,16),(1,1,1,29),(1,3,2,21),(1,1,1,33),(1,3,2,18),(1,1,0,8),(1,3,3,6),(1,3,6,0),(558,744,1,0),(155,217,1,0),(1,2,2,16),(1,1,2,16),(1,2,3,17),(1,3,2,20),(1,3,3,10),(1,1,0,4),(2,5,0,0),(2,3,12,0),(558,558,1953,0),(55,1,222,0),(279,1,1116,0),(186,279,620,0),(186,1,930,0),(303,303,1067,0),(93,186,372,0),(33,1,167,0),(31,1,155,0),(478,448,1383,0),(218,209,645,0),(80,136,1,0),(117,153,1,0),(744,1023,2418,0),(61,88,1,0),(387,500,1,0),(279,465,744,0),(1209,1953,4278,0),(217,310,1,0),(1,2,2,17),(1,2,1,18),(1,1,1,34),(1,1,1,36),(1,1,1,35),(1,3,3,18),(1,3,3,8),(1,2,3,5),(1,1,4,0),(279,465,0,0),(2,5,10,0),(1,1,11,0),(2,3,16,0),(3,4,0,0),(3,4,18,0),(300,341,812,0),(174,262,1185,0),(482,575,1875,0),(429,553,1792,0),(389,325,1556,0),(321,438,1284,0),(558,668,2012,0),(337,551,1402,0),(528,318,1902,0),(864,906,3420,0),(313,208,1175,0),(414,414,1627,0),(782,949,2889,0),(363,515,1242,0),(96,144,1,0),(414,600,1441,0),(363,516,1241,0),(496,686,1650,0),(474,791,1832,0),(55,1,253,0),(228,351,842,0),(135,264,532,0),(279,558,1023,0),(744,1302,2418,0),(212,380,1062,0),(930,1302,3255,0),(355,460,1257,0),(397,642,1293,0),(505,754,1638,0),(849,978,2210,0),(1350,1650,3531,0),(300,402,798,0),(1007,1383,2766,0),(439,632,1153,0),(518,785,2246,0),(140,85,738,0),(287,166,1148,0),(513,693,2094,0),(1211,1357,4243,0),(640,595,1982,0),(372,372,1302,0),(274,296,854,0),(1357,1320,3997,0),(1210,1243,3724,0),(74,110,293,0),(427,687,1913,0),(43,1,399,0),(85,121,425,0),(299,567,1188,0),(85,1,358,0),(311,425,1503,0),(155,235,788,0),(109,218,493,0),(263,283,967,0),(186,279,744,0),(640,676,1990,0),(274,319,831,0),(54,1,420,0),(186,93,930,0),(664,923,2530,0),(295,316,1366,0),(555,546,2211,0),(133,206,605,0),(295,469,1074,0),(165,286,771,0),(123,621,582,0),(200,395,697,0),(274,292,827,0),(473,760,2127,0),(535,834,2127,0),(39,1,198,0),(111,184,406,0),(115,573,586,0),(524,659,1595,0),(298,296,938,0),(258,257,760,0),(515,699,1533,0),(123,528,582,0),(301,463,1041,0),(263,67,858,0),(362,637,1231,0),(340,469,1063,0),(924,962,2807,0),(456,503,1415,0),(651,837,1,0),(150,269,690,0),(27,1,115,0),(93,124,403,0),(95,184,465,0),(57,1,278,0),(65,15,272,0),(83,128,377,0),(184,258,737,0),(64,114,366,0),(111,99,533,0),(156,285,685,0),(124,186,1,0),(217,341,837,0),(108,91,361,0),(160,196,616,0),(50,1,168,0),(131,174,573,0),(113,106,456,0),(95,135,380,0),(176,176,605,0),(127,143,413,0),(116,201,531,0),(62,1,310,0),(81,14,369,0),(41,71,194,0),(214,273,764,0),(80,129,376,0),(61,198,310,0),(103,84,393,0),(67,95,318,0),(50,1,199,0),(111,164,396,0),(125,140,421,0),(166,261,633,0),(39,51,128,0),(165,204,469,0),(191,266,823,0),(130,172,521,0),(161,269,681,0),(52,1,195,0),(342,370,1054,0),(124,248,434,0),(164,206,451,0),(332,418,996,0),(63,96,190,0),(161,149,482,0),(34,47,104,0),(278,266,812,0),(81,90,243,0),(320,432,882,0),(101,135,269,0),(317,381,855,0),(244,336,656,0),(334,456,912,0),(186,279,496,0),(316,527,1365,0),(128,108,728,0),(183,286,845,0),(223,365,963,0),(660,908,2589,0),(567,450,2151,0),(221,322,956,0),(158,233,624,0),(165,1,673,0),(502,751,1915,0),(558,852,1662,0),(481,805,2008,0),(102,141,341,0),(62,124,248,0),(430,602,1294,0),(237,405,1215,0),(153,185,574,0),(432,576,1338,0),(378,456,951,0),(414,729,1848,0),(781,1216,3124,0),(265,345,1073,0),(144,288,709,0),(607,929,2007,0),(472,576,1498,0),(66,138,246,0),(623,802,1574,0),(904,1146,2623,0),(332,443,1115,0),(504,723,1770,0),(279,372,930,0),(535,856,2075,0),(465,744,1674,0),(553,775,1663,0),(235,429,899,0),(727,999,1747,0),(344,516,1000,0),(451,630,886,0),(372,558,1,0),(522,870,2031,0),(74,133,438,0),(785,1182,3140,0),(412,710,1743,0),(372,471,1455,0),(204,390,858,0),(242,341,836,0),(930,1488,3255,0),(186,372,651,0),(171,257,1,0),(573,772,1920,0),(67,87,1,0),(279,372,1,0),(662,879,1864,0),(372,558,1116,0),(396,538,1069,0),(297,375,735,0),(1209,1674,2976,0),(227,1,596,0),(206,357,1,0),(558,837,1953,0),(837,1116,2232,0),(294,441,850,0),(209,266,919,0),(616,784,1659,0),(282,432,846,0),(271,357,802,0),(483,582,1065,0),(731,923,1617,0),(585,729,1804,0),(1116,1581,3069,0),(558,744,1488,0),(667,833,1497,0),(279,372,651,0),(346,460,916,0),(538,773,1311,0),(251,354,679,0),(363,528,957,0),(217,310,682,0),(238,336,737,0),(37,62,137,0),(185,258,586,0),(100,166,366,0),(175,245,448,0),(50,68,168,0),(17,21,69,0),(69,106,139,0),(50,65,119,0),(128,165,298,0),(304,464,1,0),(202,269,1,0),(536,804,1505,0),(59,96,188,0),(156,159,468,0),(683,850,1442,0),(558,646,1405,0),(918,1323,2241,0),(465,837,1209,0),(1116,1395,2604,0),(244,351,632,0),(465,651,1116,0),(499,750,1249,0),(415,617,1054,0),(126,1,316,0),(68,86,1,0),(219,291,511,0),(510,768,1,0),(486,803,519,0),(883,1031,1,0),(1070,1282,1961,0),(560,935,2675,0),(408,570,1743,0),(1205,1551,4355,0),(117,195,528,0),(651,930,1,0),(1205,1565,3551,0),(1115,1521,4060,0),(615,945,2158,0),(1336,2004,4210,0),(279,465,1023,0),(930,1209,1,0),(324,378,1112,0),(370,479,1470,0),(40,51,180,0),(240,236,847,0),(262,330,1151,0),(121,155,478,0),(17,23,80,0),(377,455,1043,0),(88,182,475,0),(247,300,821,0),(205,274,563,0),(429,573,1561,0),(250,368,897,0),(35,39,1,0),(200,356,613,0),(507,845,2441,0),(507,845,2703,0),(777,1054,2811,0),(372,651,1767,0),(436,679,1,0),(465,670,1670,0),(1055,1442,3690,0),(929,1185,2875,0),(362,587,1225,0),(744,1023,1,0),(1182,1660,3572,0),(486,810,1806,0),(1411,1822,1614,0),(825,1034,1371,0),(1740,2175,1878,0),(1069,1452,1917,0),(990,1374,1538,0),(283,445,565,0),(28880,40432,76,374681),(51984,69312,76,658921),(63612,91884,24624,802333),(63536,92416,69312,801041),(86640,121296,132848,1096909),(50692,69464,82612,642125),(5192,5959,9735,84253),(833,1047,1179,0),(1607,2013,1268,0),(1250,1771,1760,0),(849,1317,1128,0),(1973,3258,2849,0),(57760,80864,76,754529),(17328,23104,76,220933),(63612,98952,53352,837217),(37620,54340,19456,479333),(23864,38912,24396,310081),(84588,133304,92720,1073653),(73872,106476,106476,934117),(38076,62700,53200,479333),(6667,8201,9794,108325),(495,605,1267,0),(1307,1757,807,0),(1138,1396,1085,0),(2289,3127,2568,0),(2071,2955,2419,0),(1395,2685,1686,0),(57760,80864,76,767449),(28880,37544,76,372097),(70072,105184,53352,921197),(8360,76,19760,116281),(547,745,1,0),(497,801,1655,0),(750,900,2400,0),(567,795,2176,0),(289,519,1,0),(531,644,1,0),(978,1366,2943,0),(744,1209,2604,0),(28182,40656,77,325249),(33,47,1,0),(901,1212,3019,0),(27258,39732,77,317857),(189,261,1,0),(857,1312,1425,0),(335,575,895,0),(32263,44737,77,374529),(14884,22326,61,218625),(1952,2135,6039,29281),(331,375,1,0),(412,557,341,0),(53361,77077,77,636945),(37268,49742,77,431201),(11858,23716,29645,150305),(9455,15250,61,141521),(345,389,1,0),(649,786,928,0),(1239,1623,852,0),(1812,2385,3183,0),(725,1174,1748,0),(53361,71148,77,635713),(43197,56595,77,506353),(68915,92323,12166,790945),(76461,110572,94941,899361),(26565,36960,43890,314161),(14701,20069,61,216673),(730,1034,792,0),(1329,1854,2222,0),(2883,4371,4650,0),(536,984,1049,0),(14399,25102,77,186033),(42273,55671,77,498961),(54593,72765,61677,648033),(66759,90167,11935,772465),(16555,24948,15631,195889),(71610,106722,105875,853777),(23254,34804,38577,278433),(11319,18788,18788,135521),(8296,9150,61,121025),(13237,19032,61,198129),(4575,61,10004,70273),(1522,1869,923,0),(256,321,120,0),(2424,3333,1744,0),(2700,3523,2921,0),(2836,4157,3353,0),(3235,4868,4081,0),(53361,71148,77,643105),(11473,15323,77,136753),(64449,93093,56749,781089),(37884,50589,1001,438593),(6699,10087,6622,80081),(12089,77,27797,155233),(19642,21594,61,286945),(9638,13420,61,144449),(6771,7198,19215,101505),(1179,1297,776,0),(1497,2033,1147,0),(647,963,667,0),(1526,2426,1594,0),(1290,2393,1533,0),(1275,3114,2076,0),(37037,50589,77,457073),(41349,49742,77,486641),(67837,96712,65373,826673),(20174,35497,20174,255025),(12243,26334,27181,158929),(15128,19032,61,226433),(12444,15799,18605,186417),(9394,61,12322,138593),(35,52,1,0),(228,342,718,0),(288,432,1265,0),(90,177,471,0),(177,235,617,0),(243,332,768,0),(12168,16224,78,127141),(9360,9516,29796,99451),(6084,6084,18252,66691),(154,162,1,0),(146,194,1,0),(207,279,432,0),(171,228,506,0),(456,684,1442,0),(118,169,385,0),(241,407,820,0),(217,372,806,0),(8580,13728,29016,96331),(8502,10140,27144,94771),(76,81,1,0),(177,222,1,0),(102,142,248,0),(217,303,581,0),(186,310,682,0),(12168,18252,78,132211),(3666,7332,14508,43681),(188,206,1,0),(217,248,1,0),(147,189,257,0),(74,97,175,0),(340,488,776,0),(194,286,588,0),(6084,9126,78,66691),(40,52,1,0),(186,217,1,0),(124,150,256,0),(208,260,389,0),(478,699,1153,0),(142,236,329,0),(14196,20280,78,156391),(14196,20280,78,154831),(14820,22620,32682,166921),(7956,14742,18564,92431),(6615,10584,63,89776),(3528,3339,10962,47881),(248,279,1,0),(118,156,53,0),(217,248,465,0),(437,556,606,0),(540,729,842,0),(412,592,679,0),(339,551,651,0),(16224,22308,78,178231),(5226,7254,78,56941),(5382,10764,13182,63961),(1890,2961,63,25831),(173,184,1,0),(184,202,235,0),(63,80,97,0),(616,831,889,0),(368,539,601,0),(119,176,207,0),(18252,24336,78,202411),(13104,16068,78,140401),(29640,39312,21216,322921),(19578,26832,8580,211381),(18876,26988,25662,207481),(9261,13230,63,125686),(8631,13608,19089,119386),(365,413,364,0),(229,260,258,0),(267,361,378,0),(614,870,920,0),(54,108,77,0),(3042,4056,78,33931),(16224,20280,78,175501),(29250,38922,20046,320581),(20202,28470,4368,220351),(14196,20280,16224,156001),(11700,18096,15444,131041),(7056,9702,63,95761),(546,630,214,0),(582,690,594,0),(762,1081,811,0),(584,847,675,0),(562,936,721,0),(168,351,244,0),(18252,24336,78,204751),(19344,26598,16458,215671),(11232,16224,9984,124801),(64740,103584,76596,718771),(8127,9639,63,109306),(1,3,3,19),(219,357,1,0),(353,417,1,0),(702,967,1868,0),(418,589,1273,0),(922,1450,3091,0),(31205,49928,124820,329589),(285,429,1,0),(346,410,1,0),(795,1060,2254,0),(178,207,1,0),(585,786,951,0),(813,1119,1821,0),(315,499,751,0),(738,1224,2058,0),(24253,38631,79,253275),(369,429,1,0),(559,754,931,0),(939,1283,1961,0),(473,786,1089,0),(1581,2232,3720,0),(419,751,1004,0),(43687,62410,79,446825),(23463,39105,67782,255487),(1342,1863,1240,0),(1677,2382,2915,0),(31600,45978,79,327377),(12956,17301,79,129403),(17854,31600,20066,192445),(25517,41712,49059,270971),(21125,33800,65,264811),(10725,19045,32175,138321),(606,771,993,0),(748,1161,961,0),(1047,1353,1763,0),(49928,62410,79,504337),(10744,13509,79,107283),(66992,91719,27887,677979),(33180,42423,32785,329589),(22041,34760,36735,232261),(29575,42250,65,365821),(1887,51,8109,30717),(103,139,224,0),(810,1237,943,0),(432,576,845,0),(1912,2682,2646,0),(780,1705,1520,0),(15168,24174,79,165901),(66439,91166,26228,676873),(15326,26544,19118,165901),(52298,97723,70073,566273),(93615,149784,156025,989871),(3774,5661,16881,62133),(654,867,384,0),(723,942,672,0),(2808,3868,3328,0),(1685,2545,1920,0),(1042,1611,1323,0),(19,1,29,0),(48980,60672,79,504337),(23621,33259,79,249957),(36024,52061,20224,376041),(47321,59803,4503,465627),(24648,38947,24095,261017),(66123,124109,88164,710053),(79474,149942,104675,832819),(38025,54925,65,478661),(15730,25805,32110,203841),(27170,41990,51870,345801),(21710,35555,43420,278461),(1173,51,4794,20021),(547,646,1,0),(587,739,1630,0),(582,778,1743,0),(266,399,776,0),(335,536,1131,0),(573,954,2106,0),(38400,57600,80,361921),(23680,37600,78080,230881),(11725,15477,67,128038),(436,523,1,0),(300,413,1160,0),(930,1116,2046,0),(921,1182,2007,0),(1231,1950,3413,0),(38400,57600,80,365041),(30160,48800,62320,292241),(27600,48800,70000,275601),(53,63,1,0),(1023,1302,1953,0),(381,441,915,0),(1129,1614,1777,0),(1451,2050,3244,0),(779,1312,1845,0),(36480,49760,80,340081),(66240,102560,70720,630241),(24800,39360,64560,245441),(13467,22445,49379,156781),(660,735,945,0),(1023,1395,1209,0),(441,509,961,0),(1981,2712,3394,0),(1838,2850,3154,0),(1213,1884,2426,0),(38400,51200,80,357761),(76800,115200,115200,736321),(59840,89760,115440,577201),(67440,112400,144960,669761),(3953,7571,67,47035),(10720,18760,34505,126296),(8978,8978,26934,106263),(651,744,1302,0),(1399,1684,1809,0),(893,1051,1879,0),(1032,1423,1603,0),(847,1202,1408,0),(1767,2883,3162,0),(51200,64000,80,476321),(38400,44800,80,345281),(63200,82560,72640,590721),(102560,148000,136960,977601),(98560,147840,152960,947441),(4757,7638,67,54874),(1512,6534,8046,23167),(903,1137,1305,0),(376,435,730,0),(586,794,1050,0),(2117,3036,3299,0),(1536,2355,2715,0),(19360,22400,80,176801),(44800,51200,80,401441),(59920,77760,53360,559521),(54480,77200,63520,517921),(102720,154080,145600,989041),(51360,85600,84240,505441),(67440,115200,112400,659361),(11926,17554,67,135877),(37788,56682,68139,431146),(22445,35912,49379,261301),(378,54,1512,5643),(155,200,312,0),(383,528,880,0),(8505,13041,81,74845),(6885,11178,14580,61561),(131,153,1,0),(132,171,209,0),(527,744,1240,0),(192,264,451,0),(301,524,709,0),(159,276,424,0),(13122,17496,81,111457),(8910,13851,11583,78409),(11826,19683,23652,106273),(249,298,360,0),(360,494,594,0),(389,537,716,0),(13122,17496,81,112105),(17172,26649,23409,152605),(11907,17982,23571,105949),(260,295,470,0),(153,194,238,0),(620,829,1045,0),(5427,7533,81,48277),(4617,6804,81,41473),(23976,30861,13527,202501),(34182,48843,43983,298081),(21627,32805,35559,192457),(10935,8262,16848,93961),(11109,15870,69,112609),(45,58,78,0),(59,82,115,0),(42,95,92,0),(5508,7614,81,49249),(1701,2430,81,15229),(26163,33048,11016,220321),(18144,25029,22923,157789),(7209,10935,10611,64153),(7695,81,11907,67069),(11109,15870,69,113437),(45,270,45,733),(558,651,1,0),(661,783,1415,0),(1050,1400,1651,0),(541,689,1175,0),(537,771,1522,0),(1055,1629,2358,0),(14760,21320,82,117261),(48872,69946,63468,383351),(1416,1720,1695,0),(530,661,882,0),(1321,1887,2393,0),(20172,26896,82,158753),(40344,53792,82,313897),(67240,94136,67240,524965),(5084,10168,12874,45101),(1200,1500,60,12541),(164,199,374,0),(762,882,1189,0),(1299,1863,2160,0),(1503,2329,2700,0),(40344,47068,82,305779),(60024,76014,40098,460021),(34932,45920,53382,274209),(32144,45018,53710,257071),(13448,20172,20172,106437),(13448,82,20172,105535),(35287,50410,71,320992),(18176,25276,71,162449),(40683,68586,97270,388158),(7200,11400,60,77221),(733,847,1305,0),(511,793,928,0),(244,376,496,0),(11039,16766,83,82171),(34445,41334,83,233231),(43990,62582,17098,312081),(56440,80593,104746,410851),(1116,1581,1,0),(3438,7898,2998,0),(847,1344,314,0),(3099,7917,1935,0),(27,41,1,0),(1125,2775,898,0),(262,318,1,0),(972,1214,1221,0),(2271,5032,2284,0),(706,2103,501,0),(571,1205,1205,0),(1822,4475,959,0),(499,612,659,0),(164,254,229,0),(793,1203,437,0),(454,623,270,0),(77,121,72,0),(497,1381,363,0),(498,1205,445,0),(12075,21300,75,197551),(6675,10500,75,104851),(7125,12750,750,112501),(12900,28200,6150,208801),(11850,23700,4875,187201),(20100,46125,15150,319951),(20475,56700,12525,320851),(4125,75,12000,69751),(1,1,1,30),(1544,1931,2672,0),(1302,1557,750,0),(1732,2322,1430,0),(2763,3439,2017,0),(1743,2783,1098,0),(3287,5939,2256,0),(2256,5490,2037,0),(57760,92416,76,863057),(21128,30552,76,303621),(11476,19836,7980,170545),(34732,65968,20748,514217),(166820,384332,111720,2505189),(225264,485184,155952,3341113),(84968,216752,61712,1258409),(70680,233472,42408,1031017),(23788,16264,61636,363053),(25612,25460,63992,383725),(1,3,2,23),(778,1255,541,0),(2781,3461,1781,0),(917,1014,1041,0),(753,1088,631,0),(666,1109,658,0),(1059,2793,1199,0),(843,2013,621,0),(1099,4246,2123,0),(345,2091,697,0),(24255,42735,77,351121),(21021,27489,77,273505),(39501,51821,77,508817),(50897,77231,17479,677601),(18711,27027,3773,242705),(14014,25179,5698,190961),(131208,345884,67606,1823361),(122584,291137,82313,1689073),(30646,20328,76615,428737),(22099,77,56903,321553),(1525,61,5917,29361),(391,511,329,0),(491,526,346,0),(1128,1597,1037,0),(822,1051,556,0),(454,1151,798,0),(89,384,159,0),(257,886,443,0),(292,1527,509,0),(4836,7176,78,61621),(858,1170,78,10531),(7176,9360,78,85801),(21762,31434,15366,267541),(19422,25896,1638,228151),(11856,19968,8736,149761),(53820,100776,31668,677821),(50934,120120,36426,659881),(28782,62400,19266,365431),(16458,53274,12168,218011),(28236,77688,18564,362701),(10998,24960,25662,149761),(16068,9126,37206,209431),(1008,63,3528,17401),(1008,1008,3465,17086),(1,3,2,24),(1584,4128,12288,36826),(1007,1461,762,0),(1779,2038,1500,0),(1892,2833,1073,0),(537,1017,417,0),(421,990,748,0),(177,612,465,0),(229,764,493,0),(84,420,182,0),(40053,57354,79,467839),(22357,23542,79,233367),(41159,47084,79,434659),(15405,18644,9480,165901),(66123,80817,25043,702311),(48743,74418,12956,547471),(32706,45425,16353,356133),(67308,117789,35076,773095),(168507,449352,131061,2027299),(116683,282267,87848,1379183),(16575,65,51025,254871),(5525,16575,17355,86521),(16575,16575,49205,245771),(15665,65,48295,241235),(1,3,3,21),(10608,36465,36465,218583),(3774,51,19686,78597),(3774,3774,19329,77169),(851,4440,37,26503),(1213,1869,998,0),(1247,1641,1389,0),(1464,2328,1131,0),(1676,3636,3087,0),(1796,3903,2602,0),(846,4785,1595,0),(729,3605,1119,0),(60720,80960,33840,627121),(66960,81840,66800,669761),(66960,74400,34160,635441),(48480,69120,34080,499201),(20480,26720,17200,203841),(145760,217440,78880,1480961),(93120,165760,58880,973441),(102080,229520,104080,1125281),(172800,384000,121600,1861601),(27840,85200,56800,336961),(29145,39865,67,357111),(6968,10921,4288,87101),(34840,63985,32428,447695),(1,3,3,15),(9126,35856,11988,155234),(2214,54,9882,39365),(4428,8856,19710,78677),(2214,4428,9882,39365),(8154,54,37260,148890),(1722,6970,41,41653),(1271,5371,41,32072),(5740,27757,5740,138646),(3444,41,29356,87985),(3444,3444,28823,86386),(140,28,3304,6579),(1,1,1,49),(1,1,1,48),(548,682,328,0),(670,753,500,0),(65,91,62,0),(205,400,284,0),(257,750,375,0),(187,858,286,0),(289,1470,490,0),(217,930,310,0),(58,477,161,0),(9477,11907,2916,84889),(8262,9963,4131,72577),(28026,40581,17901,260497),(23247,30537,17010,208657),(47304,76869,24219,440965),(1701,6885,3645,19441),(11178,13662,69,119233),(14283,17457,69,150421),(4830,7452,1656,54097),(4623,6624,5106,50785),(12282,19941,9936,137725),(8694,21045,9798,103501),(1,3,3,14),(207,7590,2967,9661),(6210,27393,21735,87289),(1254,3021,11913,23797),(3990,13110,12825,63901),(285,57,1140,4381),(171,855,741,2785),(855,855,3192,12589),(285,1254,4959,8029),(399,57,1596,6217),(399,798,1596,6217),(1485,4815,45,28693),(1395,4635,45,27625),(1305,4455,45,26557),(2475,9585,2475,47761),(2295,9225,2295,45973),(495,2430,495,9589),(1485,45,10125,30277),(495,1485,3465,10297),(1485,1485,9765,29197),(1305,45,9585,28669),(1155,6765,33,33721),(231,33,3663,7285),(231,231,3597,7153),(1,1,1,32),(21,21,1533,1525),(756,1069,479,0),(1170,1963,1370,0),(1135,3086,1543,0),(162,840,280,0),(477,1837,583,0),(882,4029,1343,0),(571,2217,739,0),(242,1779,593,0),(262236,322752,141204,2105269),(48872,54776,38868,381547),(57400,83968,26240,472649),(121852,210822,68880,1031889),(24764,64616,41820,247149),(28618,132348,66174,311191),(30504,104632,52316,305779),(15006,75522,25174,147929),(41890,53108,5964,395187),(55167,66882,26696,509994),(40328,45369,40328,362385),(35287,50410,35287,342079),(30246,50410,30246,301467),(33299,71852,30388,345203),(69580,205261,163513,803650),(65675,199510,170116,784906),(24921,118925,63048,306934),(22010,139231,80514,282800),(5880,60,19200,76605),(420,11760,2040,7965),(5880,5880,18540,73965),(10020,46080,44940,153825),(4560,20100,20100,71281),(2220,60,7320,29096),(11100,11100,35700,142616),(18540,112080,102360,308276),(5220,60,17220,68707),(9310,29155,9310,145586),(8771,28077,8771,140207),(1176,4361,8232,21638),(1862,7595,3724,30229),(6909,28077,6909,112168),(98,49,588,1651),(5586,5586,30233,90586),(5586,2793,29155,87352),(1323,11564,11564,30724),(5047,49,29155,87363),(5047,5047,28616,85746),(5130,21774,38,108736),(2356,10488,38,52317),(1368,7562,4104,30141),(1026,38,11742,23431),(38,2052,874,1695),(1026,1026,11324,22595),(1634,38,22192,44342),(432,27,16362,16347),(432,432,16065,16050),(1028,1209,820,0),(700,1197,786,0),(332,495,394,0),(771,1802,901,0),(504,2121,1061,0),(630,2217,1093,0),(351,1275,775,0),(891,3642,1214,0),(121,908,343,0),(109,761,253,0),(152056,190070,66068,1080661),(79431,92794,52954,555271),(54365,86818,30212,408361),(17098,39591,25647,149401),(3818,34362,24817,57271),(7221,35441,28552,84661),(5395,16932,9960,49801),(14691,44073,22161,131971),(14857,84162,28054,138611),(15023,69471,23157,136121),(13197,83,43243,129571),(74387,91834,73073,613931),(14016,15987,14454,111691),(53363,75628,37522,446761),(15038,27375,15038,134321),(219,6643,5475,8761),(10439,44603,35113,123371),(5256,27083,17301,57741),(10074,63072,26499,111691),(803,73,6278,12491),(11907,14175,63,112771),(20160,28539,28665,199711),(5103,23373,23373,73081),(2772,18648,11403,37851),(16758,88263,73962,233731),(1764,22113,16443,33451),(4558,14363,2279,57281),(1431,5088,4293,20191),(4028,13303,2014,53061),(6837,53,30793,92251),(6837,6837,30263,90661),(2279,6837,10653,31831),(5247,30369,30369,85861),(4717,34927,34927,90631),(6307,53,29203,87491),(6307,6307,28673,85901),(4717,47912,30369,86391),(5777,53,27613,82731),(1419,4601,43,22841),(1333,4429,43,21991),(1247,4257,43,21141),(1419,5848,2838,23261),(2623,11008,2623,43911),(473,43,4128,8191),(129,1419,1333,2601),(1419,1419,11868,23671),(989,8643,15437,24941),(602,43,5848,11641),(301,1204,3053,6051),(1518,8448,33,33701),(759,33,18513,18491),(759,759,18183,18161),(759,759,17853,17831),(429,33,17523,17511),(528,653,487,0),(86,562,316,0),(51,362,181,0),(78,507,171,0),(10920,12096,6048,67537),(19824,19824,13104,118189),(50736,65856,29904,323569),(4116,11340,5880,32761),(1764,9576,4368,15625),(3276,15960,8232,29737),(756,3528,1344,6553),(1344,16716,6468,15373),(24300,30600,15300,172801),(16875,26250,15000,126901),(9300,21375,17100,81001),(3075,17250,7275,33301),(8475,25425,15225,76051),(9300,43575,24150,84664),(11475,62850,26475,107551),(5400,36150,16350,58501),(75,75,525,973),(150,5100,2175,3601),(12474,15576,13266,102565),(17490,20130,18942,138799),(4356,6732,5082,37621),(8910,36300,31944,96076),(1386,10296,6402,18217),(8118,37488,24618,91477),(4092,35508,13134,44605),(1848,18744,7392,23761),(66,66,10164,10162),(912,57,3420,10117),(912,912,3363,9946),(912,456,3249,9604),(741,4104,4104,10090),(228,1254,1311,3250),(627,3876,3876,9748),(855,57,3249,9613),(285,855,1140,3286),(342,3249,2052,5131),(1197,9519,7410,18640),(798,57,3078,9109),(627,10374,3876,9748),(2496,7824,2496,31141),(2352,7536,2352,29998),(2208,7248,2208,28855),(624,48,4224,8371),(624,1248,4224,8371),(624,624,4080,8083),(240,2592,2928,4897),(432,3072,4176,7921),(1104,48,7968,15868),(1104,1104,7824,15580),(48,1968,1968,2305),(240,48,1920,3781),(390,1560,39,6121),(1443,5889,39,23446),(390,39,6708,6679),(78,390,1443,1414),(390,195,6357,6328),(273,2418,6708,6436),(273,39,6357,6337),(273,273,6240,6220),(1528,2114,1475,0),(834,2139,1265,0),(80,391,533,0),(76,455,191,0),(96,603,381,0),(54,312,105,0),(5,1,417,0),(158865,178500,85680,856801),(19975,34255,22525,125801),(19805,29665,19805,118321),(44455,108545,57885,303961),(16915,75735,25245,117641),(935,24735,8245,17681),(2125,28815,9605,27881),(15470,56270,18445,108801),(13515,127755,42585,114241),(2295,37995,10115,26521),(59521,79772,59213,377609),(11935,21329,17171,83161),(57365,141680,85316,424425),(25872,139601,46585,202665),(23716,135289,45353,198353),(21560,130977,44121,194041),(3465,77,16401,32713),(2849,39809,21329,36961),(2233,38577,20405,36345),(34500,45609,12972,238465),(38916,46713,38847,264409),(9522,35811,40365,97153),(4968,25875,36777,59113),(3588,26703,20907,41953),(4968,35673,21735,55753),(69,69,2277,2265),(69,10281,10281,9937),(8784,11590,61,69297),(3233,61,9821,29305),(9699,9699,28853,86401),(9699,9699,28365,84937),(305,4697,4697,5857),(7747,36539,36539,86377),(7259,35563,35563,84913),(2257,11529,11529,27817),(9211,61,27877,83481),(9211,9211,27389,82017),(7747,48983,30073,82473),(7015,47519,29341,81009),(6283,46055,28609,79545),(8723,61,26413,79097),(7259,87291,29097,80033),(1159,23851,6405,18057),(2385,53,12561,25033),(795,2385,4293,8497),(477,2385,2809,5529),(5883,24115,41075,70385),(5459,24857,40015,69113),(5035,22101,37683,65297),(2173,53,11925,23769),(2173,2173,11713,23345),(1749,13409,12243,23321),(1537,13409,13409,23745),(1961,53,11289,22505),(1537,25281,13409,23745),(1665,45,20925,20889),(1665,1665,20565,20529),(1665,1665,20205,20169),(3915,20745,62235,58321),(3555,20025,60075,56521),(1305,45,19845,19817),(1305,1305,19485,19457),(315,4725,8505,7561),(945,45,18765,18745),(636,819,774,0),(304,1436,764,0),(56,389,282,0),(258,1436,474,0),(120,732,303,0),(222,1107,369,0),(16,1,372,0),(3,212,212,0),(2,428,429,0),(17114,21930,14620,84281),(17974,70950,23650,105953),(34142,138288,46096,208293),(16168,55642,17200,95117),(30530,99416,41280,186621),(16598,51858,17286,98729),(35948,106984,35948,213109),(14964,117906,39302,102943),(258,19178,2494,6021),(11352,99502,35690,95719),(37999,45978,29151,197975),(119290,178935,138487,669131),(66123,135485,81291,397055),(13114,26149,15642,77974),(1,2,3,7),(42897,164083,70547,274289),(28282,134616,50086,194657),(37367,153023,65570,257146),(34602,161160,64464,255487),(6320,21962,10981,43688),(1343,79,5056,10011),(1738,22989,8453,16038),(2923,36103,19513,33181),(395,9322,5056,7743),(42120,50328,47304,240409),(2160,26784,8136,18691),(5256,36576,18288,44353),(19008,107712,53856,155233),(4608,34560,21312,47377),(1656,72,26784,26762),(1152,30888,30888,29737),(10400,11050,65,63701),(16380,20735,1690,102831),(7085,11830,455,46411),(9490,48165,27365,77351),(17615,83655,55770,149696),(325,13130,6045,10011),(14885,78195,52130,141506),(9035,85020,28340,75986),(7670,77090,26975,73256),(6305,79560,26520,73256),(986,58,4118,8135),(2958,5916,12238,24375),(2958,2958,11832,23563),(2552,10092,20242,25173),(7250,24476,36714,66179),(6844,27028,40542,67397),(2146,7888,13978,21519),(290,58,1276,2458),(1102,5510,4930,9766),(4698,27434,24302,45473),(4292,27434,27434,46285),(3886,26622,26622,45473),(2552,58,11020,21953),(2146,27840,13920,23549),(348,7018,3074,5279),(2244,51,21114,21071),(2244,2244,20757,20714),(204,1122,2193,2150),(5661,21522,64566,58906),(5304,19125,61353,56050),(4947,20094,60282,55336),(1887,51,20043,20007),(1887,1887,19686,19650),(765,6885,12240,10711),(2703,20451,40902,38200),(1530,51,18972,18943),(1173,20808,20808,19636),(37,149,51,0),(1,1,13,0),(7,135,135,0),(1,51,51,0),(1,57,59,0),(14703,14703,7134,57769),(15312,15486,10005,60379),(21402,21402,13833,83521),(17922,17574,11397,69079),(7047,7395,4611,27493),(10353,26622,8874,50287),(609,9309,1479,3829),(4959,34713,11571,29755),(4437,29667,10875,28189),(1305,14877,4089,10963),(2511,3240,2754,11341),(1377,11421,6399,10045),(405,5589,3402,4375),(1053,10773,5913,9721),(891,10449,5670,9559),(4125,5025,5775,19801),(4050,15675,12525,25087),(4125,18000,9750,25051),(3825,18825,8700,24301),(3525,15675,7950,22651),(3225,17625,8175,23101),(825,75,8175,8143),(675,9675,9675,9001),(525,8475,8025,7951),(1,1,0,5),(4002,5037,2001,19873),(69,4692,1863,1795),(3588,15249,8073,23323),(3381,15042,8901,23323),(3174,14490,8073,22633),(2967,14214,8487,22495),(3657,27117,9039,23461),(3243,26289,8763,23047),(2829,25461,8487,22633),(2415,24081,7383,21667),(5796,6552,63,30745),(2520,3780,2079,14239),(1197,63,3906,7699),(1197,1197,3843,7573),(63,1197,378,643),(3213,8379,14175,21925),(3087,8127,13734,21295),(2961,7875,13293,20665),(2835,7623,12852,20035),(2709,7371,12411,19405),(2583,7119,11970,18775),(567,63,1890,3673),(567,1134,1890,3673),(504,2457,2961,3907),(945,3717,3717,6805),(441,2331,2772,3781),(819,4347,4347,7057),(1071,63,3528,6955),(945,8253,4599,7309),(819,8001,4410,7183),(693,7749,4221,7057),(969,57,6897,6847),(969,969,6783,6733),(969,969,6669,6619),(285,1767,5301,2737),(2451,7011,21033,18583),(2337,6783,20349,18013),(741,2907,8721,6499),(285,57,2223,2179),(171,855,1425,1381),(741,3990,7239,6499),(228,1311,2508,2167),(627,3762,6897,6271),(741,57,6213,6175),(627,7011,7011,6385),(38,1,276,0),(33,308,278,0),(28,329,343,0),(23,338,338,0),(18,309,318,0),(17952,95832,31944,77881),(16632,90552,26488,73921),(5104,32824,14344,27721),(13992,87912,29304,73921),(12672,81752,23496,69081),(4814,34528,14857,24901),(4399,30129,17264,25731),(3984,25066,12201,22411),(3354,78,21528,21486),(2964,26754,26754,23791),(858,12714,12714,10141),(13067,76212,25404,63146),(11972,66941,24309,60956),(10877,71832,23944,60956),(9782,62561,22484,57671),(3604,27608,13804,20401),(1632,13464,6732,10201),(2924,26248,13124,20401),(3654,63,19278,19221),(3654,3654,18963,18906),(3654,1827,18333,18276),(10017,21294,63882,53866),(9702,18837,61362,51661),(9387,20034,60102,50716),(9072,17577,57267,48196),(3339,63,18333,18281),(3339,3339,18018,17966),(1008,6489,9954,6931),(441,5229,10458,4726),(2709,11529,20349,17641),(3024,63,17388,17341),(2709,20664,20664,17956),(2394,18522,19719,17326),(7,1,33,0),(5,117,117,0),(41,301,301,0),(37,293,293,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x28c39000000000000a34f4530000000002cd3d14d500000028c39049459800000b34f45355765b0002cd3d14d55d96dd28c39049459869c7a0,0x0,0⟩,
  ⟨[3],0x16,0x10,0⟩,
  ⟨[4],0x10620a30e41251661a,0xbe57c6f85ef00600c01803006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000850080e07b6074806c4062a057a04b403d802e601de00c0,0⟩,
  ⟨[5],0xc51c900000000000418828c00000000014724b3500000000c620a30e4540000041c92cd3d255700018828c3904d661a14828c3904945d96dd,0xbdd7b6f65ebbd57a6f45e7bcd796f25e3bc5786f002a0540a81502a0140280680dbbf77aee84f0ee1dc3b87709e13c2784f09e13c2784f09e13c1282504a094128250140280500a0140280500a0140280500a0140280500dbb976eed5d909212c258630c618c248490981302604c098130248490920504008004a094128250140280500a0280280500a0140280500a0140280500a0140500a00a0140280500a0140280500a0140280500a015762ebdd60c618c3186313a1242604c0981302604c0921240a0140280502604c092124248490280500a0140140280500a0140280500a0280500a0140140280500a0140280500a0140280a0140280500a00a0140280500a0140280500a014028050140280500a0140280280500a0140280500a0140280500a014028055d5ba974c4e842084108210420920501282504a09412825028028050140280500a0140280500500a0140280a0140280500a0140280280500a014028050140280500a0140280500500a0140280500a0140280a0140280500a0140280500500a0140280500a0140280500a0280500a0140280500a0140280280500a0140280500a0140280500a0140500a0140280500a0140280500500a0140280500a0140280500a0140280500aba5746e85cfb9c124210420841082104202805021042084108210420840500a0140280500a0140280500a0140280500500a0280500a0140280500a0140280500500a0140280a0140280500a0140280500a0140140280500a0140280a0140280500a0140280500a0140280280500a0140280500a0140500a0140280500a0140280500a0140280280500a0140280500a014028050140280500a0140280500a0140280500a00a0140280500a0140280500a014028050140280500a0140280500a0140280500a00a0140280500a0140280500a0140280500a015736e65cbb9572410821042084108210080000180300600c0180300600c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022b3227c222f21cc000000000000000000000000000021a0215e2106209820140000000000000000000000001fdd1f901f2d1eb41e251d7500000000000000001d541d121cba1c4c1bc81b2e1a731997000000000000196b191e18bb184217b3170e16481561146400000000142213ca135c12d8123e118e10bd0fcb0ec30da50d6e0d160ca80c240b8a0ada0a140938083b072805ff04c0,0⟩,
  ⟨[6],0x851ca00000000000418930e00000000014728d3d10000000c624c39049400000520b34f4535570001492ce41251661910728d3d14d55d96db,0x2e45c7b8d716e25c3b85706e05bfb7d6f6de5bb040080100200400800780f01e03edd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169c10020040080100200400340780f01f69810020040080100200400800780f01e03c07da5b4968ed103ab43682cfd9eb3a0e81d02e05c0b81702e05c0b81d03a0756701502a0540a81502a0540a80680d01a0340500a01566c100200400801002001a0340680d01e0280500a01a0340680d01a0340680d01a0340680f01e03ecd599b3165ecb595b2964c1d02e05c0b81702e05c0b81d03ab240b81702e05c0b81702e05c0e81d03a0140280500a0140280502a0540e80680d01a0340500a0140280500a0140340680d01a0340680d01a0340500a0140280500a0140340680d01a0340680d01a0340680d0140280500a0140280500d01a0340680d01a0340680d01a0340680fb23642c7d8e09e12c2584b09612c2582e0140941282504a0941282504a0e80500ab1a0b81702e05c0b81702e05c0280503a0740280500a0140280500a0140280500a01a0340680d0140280500a0140280500a0140280500d01a0340680d01a0280500a0140280500a0140280500a01a0340680d01a0340680d0140280500a0140280500a0140280500d01a0340680d01a0340680d01a0280500a0140280500a0140280500a01a0340680d01a0340680d01a0340680db1962ec55890756202584b09612c2584b0740281282504a0941282504a0940500a01561c1282504a0941282504a0941280a014028055860140280500a0140280500a0140280500a01402806d850140280500a0140280500a0140280500a0140280680d01b6100500a0140280500a0140280500a0140280500a01a0340680d01b60c0500a0140280500a0140280500a0140280500a01a0340680d01a034068800140280500a0140280500a0140280500a0140280680d01a0340680d01a0340680a0140280500a0140280500a0140280500a0140340680d01a0340680d01a0340680db05606c057fafc144288510a21440100300600c0180300600c018000000000000000600c0180300600c0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002460242923dc236e000000000000000000000000000023422300229d2219217f000000000000000000000000214820fb208d1ffe1f591e9e00000000000000001e7d1e3b1dd81d541cba1c0a1b441a680000000000001a3119d9196018d1182c177116a015b914bc000000001485142213a9130f125f119910bd0fcb0ec30db00d840d370cc90c3a0b950ada0a0909220825071205e904c0,0⟩,
  ⟨[7],0x8418900000000000314728c00000000010620b3500000000851ca34f4530000041ca30f45355700010828d3d14d55d90c624c39049459869b,0xafb5f2bdd7aaf35e2bbd76aeb5d2b9d7207c0f81f03e07c024048090135c6b856fadd5b6b656bad55a6b4567acd596b256303606c0d81b03606c0700e01c0380d81b03606c0d81b0360380700e01c03ab1561ac018aafd5eabb570310620b21642c89c13818831062ab606c0d81b03606c0d80f01e0380755a03606c0d81b03606c0d80f01c0380700e01b5640d81b03606c0d81b03606c0700e01c0380700eab155eab555aa954c1b04d09a1342686f06c0d824048090120240480900d81b036aa4080100200400801002004003c0780f01e0340680d01a034068200400801b00f01e03c0780f01a0340680d01a0340780f01e03c0780f01e03c0780f01c0340680d01a0340680f01e03c0780f01e03c0780f01e0380700eaa3542a7d4ea9b532a5d4aa935201b547a8c1343786f0de1bc2403606d51424048090120240480900d81b03606c02aa2020040080100200400801000d01a03c0780f0140340680d01a0340680d01a0340680d01e03c0780f01e0280680d01a0340680d01a0340680d01a03c0780f01e03c0780f0140340680d01a0340680d01a0340680d01e03c0780f01e03c0780f01e0280680d01a0340680d01a0340680d01a03c0780f01e03c0780f01e03c0780fa8750aa083aa814fe9f53da794ec1d00d0540a81502a0540a81503a01a0369d02a0540a81502a0540a81500d01a0340680a0140280502a0540a81502a0540340680d01a0340500a0140280680d01a0340680d01a0340680d01a0340780a0140280500d01a0340680d01a0340680d01a0340680f01e03c0500a0140280680d01a0340680d01a0340680d01a0340780f01e03c0780a0140280500d01a0340680d01a0340680d01a0340680f01e03c0780f01e03c0500a0140280680d01a0340680d01a0340680d01a0340780f01e03c0780f01e03c07d39a714de9b535a694ce9900200e01c0380700e01c038020014c40180300600c0180300600c00000000000000000000000000000000c01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220e21e221a0213d0000000000000000000000000000211c20e52098202a1fa60000000000000000000000001f7a1f381ee01e671dd81d2800000000000000001d121cdb1c8e1c201b911aec1a311960000000000000193418e7187917f51750169515c414dd13e00000000013b4135c12ee125f11ba10ff102e0f470e4a0d370d160cd40c710bed0b530aa309dd0901080f070705e904c0,0⟩,
  ⟨[8],0x4314700000000000210620a0000000000c51c92ce0000000841882ce4120000031482cd4125160000c624c39049459804520b39049459869c,0x14c297d2ea5b4b295d2aa534a01d83b0760180300600d49e93525a4948e91521a4147e8f51da38180300600c0020040080100540a81502a054040080100200451ba354668c517a2d4568a513a254468850fa1d4341f03e07c0f81f0090120240481c0380700e01c038024048090120268601502a0540a81502a0540480901202404808a1742a84d08a0e0ce830590b2164198330fe1fc3f8590bc0cc1985e03606c0d81b03606c0d80e01c03807505a080700e01c0380700e01c01c0380700e01203c0780f01e03c0e01c0380701980e01c0380480901203c0780f01e03c0700e01c0380700e01c0380480901202404d03a05406804ff9fc16419cfd0c21342684d0600cc19cfc0600c0180300600c0180330660ce7d81b03606c0d81b03606c1980f01e0380700d01a06c0d81b03606c0d81b03603c0780e01c0380700d01a03c0780f01e03c0780f01e03c0780e01c0380700e01c0340680f01e03c0780f01e03c0780f01e0380700e01c0380700e01c0340680f01e03c0780f01e03c0780f01e0380700e01c0380700e01c03804cfa9f218a7c4f79ed3d41b0369e81342684d09a1341b03606d3ce790300600c0180300600d81b0360673c410020040080100200400800780f01e03c0780d01a0340680d01a0801002004003c0780f01e03c0780d01a0340680d01a03c0780f01e03c0780f01e03c0780f01c0340680d01a0340680f01e03c0780f01e03c0780f01e03c0700e01c0340680d01a0340680f01e03c0780f01e03c0780f01e03c0700e01c0380700d01a0340680d01a03c0780f01e03c0780f01e03c0780f01c0380700e01c038074f09df3ba76cec0053ac108210420841080200000c0180300600c01803006000000000013a80180300600c0180300600c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fa61f851f4e1f0100000000000000000000000000001eeb1ebf1e7d1e251db70000000000000000000000001d961d5f1d121caf1c361b9c00000000000000001b861b5a1b181ac01a4719ad18fd1837000000000000181617df1787170e167f15cf1509142d133b00000000131a12d8127511f1115710a70fe10f050e130d0b0d000cc90c710bf80b5e0aae09e8090c081a071205f404c0,0⟩,
  ⟨[9],0x21060000000000010c51c900000000008418828c00000004314724c3d100000210724c3914d500008520a3504535570041ca34f45355765b,0x9d33a273ce69cb39271ce2022044088119c33826fcde9bb3726dcda9b33626bcd601602c0580b0881102206d01602c0580b0193566a4d39a5346684cf99d336664cb9940ec1d83b0760200400800c1b41d83b0760ec0400800c018030180300600c0180300200300600c018034c999131c1ecc698b3101e83d0d01a03406807a0f41e82404809012024012024048089860540a81502a0540a809012020040089853040a81502a0540a81502a024040080100200400e01c0380a81502a0540a81501202004008010020040089812fe5f4bd9780e65dcba0c21841e8390732e41f03e07c0f81a8390720e65c01c0380700e01c0380700700e0120265b81c0380700e01c0380701c80e0120240480901e03c0781c0380700e01c038070070090120240480901203c0780f01c0380700e01c0380700e012024048090120240480901e03c0780e01c0380700e01c0380700901202404809012024048080112d82f4b59692cc18033964184308610c20cc198330600c0180300600c0198330660ce5881b03606c0d81b03606c1980e01c038074b095e06c0d81b03606c0d81b0360380700e01c0380700f01e03c0780f01e03c0781b0360380700e01c0380700e01e03c0780f01e03c0780f01c0380700e01c0380700e01c0240480f01e03c0780f01e03c0780e01c0380700e01c0380700e0120240480901e03c0780f01e03c0780f01c0380700e01c0380700e01c0240480901202404cae95b2b001021042084108210040000180300600c018030060080000095600c0180300600c01803006000000000000000000000000c0180300600c01800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d021cd61c9400000000000000000000000000001c891c681c311be41b810000000000000000000000001b6b1b3f1afd1aa51a3719b3000000000000000019a819871950190318a0181c177716bc00000000000016a6167a162d15ca154614ac13f11320123900000000122311ec1194112610970fe70f2c0e5b0d740c7700000c4b0bfe0b900b010a5c09a108d007e906ec05d904b0,0⟩,
  ⟨[10],0x10c500000000000008418800000000004314724b00000000210620a34f0000010c51cb3504940000441c930f45355700318930e41251661a,0x12aa54ca894f2980d01d03a07652ca494728a50ca093f2780881102204e4ec9c9360440881302604e4d49993125e4b49592924e4949192123c0580b01602c220440881100580b016030060570ae15c2204401602c0600c0180324703891b2301c0389161b8370380700e01d83b0760ec0400600c0180c0180300600c00600c018030069140600c0180300600c00600c0180300600d2240c8190320640c81900c0180300600c0180580b91121e4303490b2101f0340681b8340680480d01a0349060540a81502a0540a8090120200448202a0540a81502a0540a809010020040089032000a81502a0540a81502a0d0040080100200400801c038070760300600c01803006004008010020040080100180700e01c0240480901202404809030020040080100200400600c01a3fc7e8fa0f41cc7c8f71ea3c8350720e63c03e07c0f81f0390720e41cc770380700e01c0380701c80e01202404c768ea0700e01c0380700e01c01c024048090120240780f0380700e01c0380700e01c012024048090120240480f01e0380700e01c0380700e01c1d804809012024048090120200780f01c0380700e01c0380700e01202404809012024048090100200400f01e0380700e01c0380700e01c0240480901202404809012020040080100223a4730051ca38c708de0080046e04208410821008008010028db1b00380700e01c03807004008010028d600c0180300600c018030060000000000000000000000000000000000000180200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ac61aa51a6e000000000000000000000000000000001a581a2c19ea199200000000000000000000000019871966192f18e2187f18060000000000000000000017f017c41782172a16bc162d1588000000000000157d155c152514d8145f13d01320125a117e000000001173114710fa109710130f6e0eb30de20cfb0bfe00000bdd0b9b0b380ab40a1a096a08a407c806d605ce04b0,0⟩,
  ⟨[11],0x8400000000000004314700000000000210620a0000000010c51c92cd00000008418930e4530000031482cd4125160021882cd41251661a,0x23546908c1182504a8d119e334658c80680d01d03b18e3101a03a0740e81d8c31822fc5e8bb1722dc5a022044088118b31622b811022044098130b01602c0580220440981302604e2b4558a914e294518a113e270440881100580b01602c220440880f00580b01602c0601702e05c0b81701602c0580c0180300b81702e05c0b80b01602c0600c0180300644d0711303703807112e250380700e01c4490760ec1d829010020030068900600c0180300600c00800c0180300688e0600c0180300600c01800c0180300600c01a234458880640c8190320640c80600c0180300600c02c058090120240c8190320640c8190320180300600c0180580b01602e2184006910a208240680d2200600c0180120340680d21f81502a0540a815068024048090110f80a81502a0540a815068024048080100221ec3c02a0540a81502a0540a809012020040080100200700e01c1d83b01502a0540a815012020040080100200400801c038070090120240480901202404808010020040080100200300601c038070090120240480901202404808010020040080100200300600c01a1d8048750e61c43700400a1b0210420841080200400a1a80700e01c0380700e008010020050d00180300600c01803006000000000000000000000000c0180300600c018030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189018640000000000000000000000000000000018591838180117b40000000000000000000000000000179e1772173016d8166a00000000000000000000165f163e160715ba155714de144f00000000000000001439140d13cb136812e4124a118f10be000000000000109d1066100e0f950f060e560d900cb40bc200000bac0b6a0b120a990a0a095a089407b806c605be04a0,0⟩,
  ⟨[12],0x430000000000000021060000000000010c51c900000000008418828c00000004314828c3d100000210628c3d14d500214728d3d14d55d9,0x4338641d03a4318600c4188410830bc188410821042342e85b0b215c2a02c0580d01a8530a00b01a0340680d42784d0940d01a0340680e81d84908e1142184107e0f41d018030088110ce19c3380c022044088110b0160338560220440881102204c1602c0580b0088110220440881302604c1e41c0780f20dc1a0780f01e4190881b41e00600c02c058190320640c81900c02c0580b0170600b81702e05c0b80b01602c0580b01905e0b01702e05c0b81701602c0580b0160300600c82b0500b81702e05c0b81701602c0580b0180300600c0181b817c130700bc1783b0760a41782f05e0540a81502a0540a808010020044120300600c0180300bc04008010018034118200600c0180300600c02f0100200300600c01a07c0e0300600c0180300600c0080100180300600c018030090120240486b0320640c8190320200300600c0180300600c02c0480901202404008010020040080100180300600c0180300601602c05c0d00903205c0a00e00a04821042084010020050200380700e01c038020040080140700600c0180300600c018020000000000080d0140180300600c0180300600000000000000000000000000000000600c018030060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001680165f0000000000000000000000000000000000001649161d15db000000000000000000000000000015d015af1578152b14c800000000000000000000000014b21486144413ec137e12fa000000000000000012ef12ce1297123f11d1114d10a80fed0000000000000fd70fab0f690efb0e770dd20d170c460b5f00000b490b120ac50a5709c809230868079706b005b304a0,0⟩,
  ⟨[13],0x20000000000000010c500000000000008418800000000004314724b00000000210620b34f0000010c524b3504d400110624c3914d55d9,0x20240380414c298530a614c2985f0bf006000280500a015bff0500a01582b056ff9fe8280560ac1582b062ff1fdbfa7f2fe00981302604c4d89b02604c0981602c1983a87502604c0b01602c058330660cc04c0981602c0580b01a034138273f709c1382705709c02c0600c01815c2b85c0180300600c018fd80f01e03c0780600c018030088117ea0780f01e03c0300600c01804408811022fd00f01e03c0780f00c01803008811022044088110640f0190327e60dc19032064fc9f886d0da0600300600c019f80190320640c82f00c01803006016fbc0c8190320640c82f00c0180300b01602df73ed0320640c8190320640300600c02c0580b01602c35bec7d6fa80b81702e05c0b81700c0180580b01602c0580b018020040080100200b81702e05c0b80601602c0580b01602c0600c018011f4be800e00810821042008010027cef981082104200801002004f940180300600c0180300400000000000f900180300600c018030060080000000000000000000f8c0180300600c018030060000000000000000000000000000000000000000000000c0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148c00000000000000000000000000000000000014811460142900000000000000000000000000000000141313e713a5134d0000000000000000000000001342132112ea129d123a11c10000000000000000000011ab117f113d10e5106c0fdd0f380000000000000f2d0f0c0ed50e720df90d6a0cba0be90b0d00000b020ad60a940a3109ad09130858078706a005a30490,0⟩,
  ⟨[14],0x400000000000000314700000000000210620a0000000010c51c92cd00000008420a30f4540010c520b350494598,0x2684d0991321042084608210423046094f882084608c1282504a7c2f800b01a034069ef81a0340680e81d7bc1f80d01a03a0740e81d0e61cc0d01a03a0740e81d0500a1eebdc7b6f683380c022044088670e20440881102204c2c0580ba0440881102604c0982c0580b00881102204c0981302604c2384708e11c0881102604c098130260580b03209c1381904e09cf65ec04407e0180580b0160640c8190320640580b01602c05bd702e05c0b81706402c0580b016030063d67aa05c0b81702e05c0580b01602c0600c018031ea3d302e05c0b81702e05c0580b0160300600c018030060087a4f45e801e03c0780f01e03c02c0580c0180300600c0180440880479e010013ce79a01c01002798084108210040080100279600c0180300600c01000000000003ca00600c0180300600c0100000000000000792f200180300600c0180300600000000000000000000000000000000600c0180300600c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b100000000000000000000000000000000000011901159110c000000000000000000000000000010f610ca108810300fc2000000000000000000000fb70f960f5f0f120eaf0e360da700000000000000000d910d650d0d0c9f0c1b0b760abb09df000009d409b3097c092408ab081c076c06a605ca04d803d0,0⟩,
  ⟨[15],0x1060000000000000c51c900000000008418828c0000000841c92cd4120000c51ca30f454558,0x328530a617c328530a617c2f8720500a0140280500a01582b78e0a01402b0560ac18bc60500a01582b0560c41883178af100981302604c3a81302604c0b0160ea1f40981302c0580b0160cc1980981302c0580b01602c068290520a404c0b01602c0580b01a034069e18567841582b056782f002e00b016030063bf77c15c0b80b0180300600c77a0780f01e03c0300600c01803008bbc03c0780f01e0180300600c01804408811776ee80f01e03c0780f00c0180300601102204408811772ee1db82c0580b01602c018030060110220440881102604ddb004004ed5da007004009d98210420080100200400c0180300600c010000000000000300600c0180300600800000000000003b276200c0180300600c0180200000000000000001d83af00600c0180300600c018000000000000000000000000000000000000000000180300600800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6a0f28000000000000000000000000000000000f070ed00e830e200000000000000000000000000e0a0dde0d9c0d440cd60c5200000000000000000c3c0c100bc30b600ae70a5809a808e20000000008c1088a083d07cf074b06a605eb050f04280320,0⟩,
  ⟨[16],0x4300000000000004318800000000004314724b00000004314828c3d100008418930e452517,0x3a0741302601883108210418831082104230460620c42084108c1182304a75c0580b01a02c0580d01a0341f80b01a0340680d01d0fc0580d01a0340680e81d03a1cc3981a0340680d01d03a0740e82875aeb0388710ae0300600c022eadd505d018030088110220780f01e03c0300881102204408ba90580b01600c0220440881102204c09ba874e0b01602c058044088110220440981302604dd33a574811c2384708e0440881102204c0981302604c0b3a3004e880380200408410807004008013a1740084108020000000000073e00c0180300600c010000000000000073c00c0180300600c0180200000000000000001ceb9c73600c0180300600c0180000000000000000000000000000000180300600c018030000000000000000000000000000000000000000000000000c0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dff0dde000000000000000000000000000000000dd30db20d700d180000000000000000000000000d0d0cec0cb50c680c050b8c00000000000000000b810b600b290ad10a6309df093a087f000000000869083d07fb07980714067a05bf04f9041d0320,0⟩,
  ⟨[17],0x210700000000000210620a00000000314724b34f0000431482cd411517,0x1283604a0d81b03284a0941b0360650ca1940e81d03a0740e81d03a0740e81d0500a00e81d03a074140280500adcd01d03a074140280500ac1582b732e603eb970220440881172c1ec0881102204c09b957280b00881102604c0981372611c2381102204c0981302604c0b39208e11c2381102604c098130260580b016722e40290520a404c0981302604c0b01602c0580d0020080080102100e0080100271e084108030000000000071c00c01803006008000000000000038d00600c018030060080000000000000000718e2c0180300600c018030000000000000000000000714e240180300600c018030000000000000000000000000000000000000000000300600c0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bef0bc30b7600000000000000000000000000000b600b340af20a9a0a2c000000000000000000000a0b09d40987092408ab081c077700000000076c074b071406bc064305b405040449036d0270,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x450000000000000851c900000000110620a30e00004314828d3d04d6,0xe417c2f8720e4e201402b0500a01582b0560a01402b0560ac188310500a01582b0560c418831082e1c0881302604dc301302604c0981670a258098130260580b016708e0c098130260580b01602c069c10520a404c0981602c0580b01a034069c0b8012e25c0981602c0580b01a0340680d01d0040840100204201c01002004dfdbf02100e0000000000000c01803006008000000000000037d00600c0180300600800000000000000006f8dec0180300600c01800000000000000000000037a00600c0180300600c000000000000000000000000000000de40180300600c0180300000000000000000000000000000000000000000000000000018030000000000000000000000000000000000ac10a8a000000000000000000000000000000000a740a3d09f0098d0000000000000000000009820956091408bc084e07ca0730000000000725070406cd06750607057804d3042303520260,0⟩,
  ⟨[19],0x210620a30e412,0x100200e0080100204201c00000000001bc0210060000000000000001803006008000000000000000000600c01803000000000000000000000000600c0180300600000000000000000000000000180300600c0180300000000000000000000000000000000000600c018030000000000000000000000000000000000458042c03ea0392032402a0020601560090,0⟩,
  ⟨[20],0x10620a30e412,0x6ee008010046ec01c00000000001ba8210060000000000000001803006008000000000000000000600c01803000000000000000000000000600c018030060000000000000000000000001ba00300600c018030000000000000000000000000001b980300600c01803000000000000000000000000000000000041c03da03820314029001f601460080,0⟩,
  ⟨[21],0x51c92cd3d1,0x7000000000006e401c000000000000000300600c000000000000000000600c01800000000000000000000000300600c01800000000000000000000000000600c0180300600000000000000000000000000037100600c018030000000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[22],0x51c92cd3d1,0x7000000000006e001c000000000000000300600c000000000000000000600c01800000000000000000000000300600c0180000000000000000000000006de00c0180300600000000000000000000000000007900600c018030000000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[23],0x18828c390,0x3800000000000006dc00c000000000000000000600c00000000000000000000000180300600000000000000000000000000180300600c0000000000000000000000000006da00c0180300000000000000000000000000000000002f4029c022e01aa01100060,0⟩,
  ⟨[24],0xd,0x30000000000000000000000000000000000010,0⟩,
  ⟨[25],0xd,0x30000000000000000000000000000000000010,0⟩,
  ⟨[26],0xd,0x30000000000000000000000000000000000010,0⟩,
  ⟨[27],0xc,0x10,0⟩,
  ⟨[28],0xc,0x10,0⟩,
  ⟨[29],0xc,0x10,0⟩,
  ⟨[30],0xb,0x10,0⟩,
  ⟨[31],0xb,0x10,0⟩,
  ⟨[10,10],0x100000000000000210600000000000214728c00000000214728c39100000314728c3914d5,0xc0240400901002004009010020040080100380705e01c0380700906a0380700e0120240485e06a0380700e012024048090120700e00e01c03804809012024048090120cc1983001e03c0780e0600c00780f01c038070300600c00780f01c0380700e01cdb01a80f01e03c0700e01c0380700e01cdac1b00f01e03c0700e01c0380700e01c03804b6a6d203c0780f01e0380700e01c0380700e01c0240480900e0080000400e0000000000e01c010000000000036800e01c0180000000000000000d9c038070000000000000000000000000d980380200000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca50000000000000000000000000000000000000c8f0c630c2100000000000000000000000000000c0b0bd40b870b190a95000000000000000000000a7f0a4809fb098d0909086f07b40000000000000793075c070f06a1061d058304c803f70310,8⟩,
  ⟨[11,9],0x100000000000000210700000000000214828d00000004314828c39000000314828c3914d5,0x602900c0e00300600cd940c80600c0180580b0120241200901202404364048024048090100200402402a0240480901002004008010d8db10180120240480801002004008010019b0b600720e41a80e01c0380703506a0d40700e01c02404b5f06a0d40700e01c02404809012d780e01c01c0380700901202404809012d740e00e01c038070090120240480901202404b5c01c0380700e01c024048090120240480901202004007000000038030000000000700e01c000000000000035b00e01c0180000000000000000d68038000000000000000000000000000d640100000000000000000000000000000000035800400000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce70000000000000000000000000000000000000cd10ca50c5800000000000000000000000000000c420c0b0bb30b450ab600000000000000000aab0a8a0a5309fb098d0909086f07bf000000000000079e0767070f06a1061d058304c803f70310,7⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,10],0xc500000000000110724b00000000110724b39000000210724b350494,0x1480600cd5c0300600c02c0483d0120240483d048024048090100201e824012024048080100200401502a02404809010020040080100201c83501c0380735606a0380700e01c0241a83506a0380700e0120240483506a0700700e01c02404809012025aa81c0380380700e01c02404809012024048096a8d4c0700e01c03807009012024048090120240480800e000038000000000380700e0000000000001c0380700000000000000001a90070000000000000000000000000d44010000000000000000000000000000001a8002000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aed0ab600000000000000000000000000000aab0a7f0a3209cf095600000000000000000000094b091f08d2086f07f6075c06ac0000000000000696066a061d05ba054104b20402033c0260,8⟩,
  ⟨[11,11],0x430000000000000c51ca0000000000c520a34f0000000c620b350494,0x300600c0181e8090120f4048090120201e809012024040080100540a809012024040080100200403501c0381a80e01c0380705e06a0380700e01c0240485e06a0d40700e01c02404809012d3c0e01c01c0380700e01202404809012025a701c0380380700e01c024048090120240480901201c0000000e01c000000000000380700e00000000000001a680700e0000000000000000000000d30010020000000000000000000000000001a5b4a004000000000000000000000000000000000001a480200000000000000000000000000000000000000000000690000000000000000000000000000000000000000000000000000009fb09da0000000000000000000000000000000009b90982093508c700000000000000000000000008a6086f081707a9071a067500000000000000000654061205ba054104b20402033c0260,9⟩,
  ⟨[12,8],0x200000000000000210600000000000314724c00000004314728c39000000318828d3d14d6,0xd1c0b03c05a0fc1680c01805c0b80c0180300602901002014808010018030290100200300600c0180c0080100180300600c018033460320640400600c0180300600c02c05b450480d01a0240120240480904809004809012024043440480540480901202404008010d0c0a81502a0240480901002004008010d080a815012024048090100200400801002004341680024048090120240400801002004008010018030070040099f80700e0080100200e01c018000000000000000e01c03803000000000000000019f00700e00c01800000000000000000000033d00000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce70000000000000000000000000000000000000cd10ca50c6300000000000000000000000000000c420c0b0bbe0b5b0ad700000000000000000acc0aab0a740a2709b90935089b07eb00000000000007ca0788073006c20633058e04d304020310,6⟩,
  ⟨[12,9],0xc500000000000110624b00000000210724b34f00000210724c3904d5,0x780b40601702e0300600c0100a40400800c0a40400800c018030290300200400600c018030066780640400800c0180300600c01805b3b0680900480901209012009012024048096740901200901202404808010ce40a81501202404809010020040086700540a8090120240480801002004008010cdd9b00901202404809010020040080100200400600e00803802004008038070060000000000001c03807000000000000000019a80700e01c01800000000000000000019a00700600000000000000000000000000000066600000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b030acc00000000000000000000000000000ac10a950a5309f00977000000000000000000000961093508e80885080c077d06d800000000000006c20696064905e6056204c8041803470260,7⟩,
  ⟨[12,10],0x430000000000010c620a0000000000c620b34f0000010c620b34f494,0xb40b80c0181002000801010014808010018030400520200400600c018030180300200400600c0180300600c0e40480907a090048090120241202401202404809012021990240480540480901202404008010cc40a81502a02404809012020040080100219801502a0240480901202404008010020040080100080380200401c038000000000000700e008000000000000032f00e01c03800000000000000000019700700e00000000000000000000000000032d000008000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a320a1100000000000000000000000000000a0609e509a3094b08dd00000000000000000000000008bc087a082207a9071a0675000000000000066a0649060705af053604a70402033c0260,8⟩,
  ⟨[12,11],0x10000000000000841890000000000851c930e00000008520a34f454,0xc0800202000801001820008010018030060300600400800c0180300600c0e404b2c0480240480907a090048090120240483d04802404809012024040086560540a81501202404809010020040086540540a80901202404809010020040080100200380200e00800000000ca40380700000000000000ca003807004000000000000000032764c01c03800000000000000000000000064a01c00002000000000000000000000000000000002000000000000000000000000000000000000000000006480000000000000000000000000000000000000000000000000000093000000000000000000000000000000000091a08ee08ac0849000000000000000000000000083307fc07af074c06c8062e0000000000000000061805e10589051b048c03e7032c0250,9⟩,
  ⟨[12,12],0x31470000000000431882cd0000000441c930e413,0xd0040080800200400600c0600400800c018030060720900480907a090048090120241e824012024048090120219182402a0240480901202404008010c880a8150120240480901202004008010020020040040000000400e0080000000000002007004000000000000000032100801c01000000000000000000000032000e01c01000000000000000000000000000000800000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000007880751070400000000000000000000000006f906d80696063e05c505360000000000000000052b04ff04b2044f03cb0331028101b0,10⟩,
  ⟨[13,8],0x10000000000000010c500000000000210724b00000000214724b35000000314728c391495,0x1d63e15821811058044088130260dc0303700c02c05b1e07e0180580b01602d8e83f00c02c0580b01602c0631c02e0180580b01602c0580c0180301a02f63602404008010c6814808010020040086320a40c0080100200400800cc600c018010020040080100180300662e060358180100200400800c0180300600cc598a809032020040080100200300600c0180300601601c0100204201c0100200401c038000000000000062801c03803000000000000000018980700600c000000000000000000000189007000000000000000000000000000000000622c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c0000000000000000000000000000000000000c210c000bc900000000000000000000000000000bb30b870b3a0ad70a5e000000000000000000000a480a1109c4096108e8085907a900000000000007880751070406960612057804bd03f70310,6⟩,
  ⟨[13,9],0x840000000000000c51ca0000000010c620a30f00000210624b350494,0x30f0860b0088110260dc0300b06e0180580b0160640300b01602c0580b61c05c0300b01602c0580b0180301a009010020148090100200400861a0a404008010020040086180600c0080100200400800c019858180d6020040080100200300600c01985309012060040080100200400600c0180300600c01c010070040080100700e00000000000c2003807000000000000000018380700e00c0000000000000000000c1803800000000000000000000000000000182b04000000000000000000000000000000000000001818020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3d0a110000000000000000000000000000000009f009b9096c08fe0000000000000000000008f308d20890083807ca074606a1000000000000068b065f061d05ba054104b20402033c0260,7⟩,
  ⟨[13,10],0x20000000000000841c90000000000c520a30e0000010c620a30f453,0x4408b0200c0dc0300b016c041b80601602c0580b60005c0300b01602c0580b0180900480808002404008010bfc1480901002004008010bf81482901002004008010020032fd030060358080100200400800c018032fc0300240c0080100200400800c0180300600c0080380200401c03800000000002fb00e01c00000000000002fa00e01c0000000000000000000be4038000000000000000000000000000be17b8020000000000000000000000000000000005ec0080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000967000000000000000000000000000000000951092508d808750000000000000000000000000854081d07c5075706d30639000000000000062e060d05cb05730505048103dc03210250,8⟩,
  ⟨[13,11],0x431880000000000841892cd0000000851ca30e453,0x3807001805af50700180580b0160640c80601602c0580b016090048240120200404001202004008010bd0200090100200400801002179818030020040080100200400600cbc80c009030020040080100200300600c0180380200e01c0000000001c03800000000000005e201003807000000000000000017800400e0000000000000000000000001778020040000000000000000000000000000005dcbb401000000000000000000000000000000000000000bb00000000000000000000000000000000000000000000000000081c07fb07b90761000000000000000000000000074b071f06dd067a060105720000000000000000055c052504d8046a03e6034c029101c0,9⟩,
  ⟨[13,12],0x110600000000004314828c0000000041882cd413,0x181780601602c0c80601602c0580b0680900480804802404008010bac2000901002004008010ba81480901002004008010020032e9030024040080100200400800c0180305100e0000000700e0000000000001c0380000000000000000ba00200200000000000000000000005ce01c010000000000000000000000000000b99728020040000000000000000000000000000000000017200000000000000000000000000000000000000000000000071a06ee06ac00000000000000000000000006a10680064905f1058304ff0000000000000000000004d30491043903c00331028101b0,10⟩,
  ⟨[13,13],0x8500000000000110624b0000000031482cd412,0xc02d7180601602c0580904802404008048024040080100217104001202004008010020042e1030024040080100200400800c01828807000010038000000017000700e000000000000016f80400e0080000000000000000000b780200400400000000000000000000000016eadc008008010000000000000000000000000000000002db00000000000000000000000000000000000000000000065a06230000000000000000000000000000061805ec05aa054704ce0000000000000000000004ad0476041e03a50316026601a0,11⟩,
  ⟨[14,7],0x10000000000000010c500000000000314724b00000000314724b38f00004314728c390453,0x415b41f40b0160a40580b01a0340fc1680c5b21701680c018b600b82d0180300600c5ae1701680c01803006011022b580f01e0180300600c022044088110520bc17ad5010020030065a80600400600c018030180300600300600c018030065a60640c80600c0180300600c02c05ad25a20640c81900c0180300600c02c0580b016b416780802e05c0300600c0180580b01602c0580c59c01c0100200e01c0100200401c018020000000000059ab3001803000000000000000016580300600c018000000000000000000165003006000000000000000000000000000000000b24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c0000000000000000000000000000000000000c210c000bc900000000000000000000000000000ba80b710b240ac10a48000000000000000000000a2709f009a3094008c7082d078800000000077d075c072506d8066a05e6054c049c03e10310,5⟩,
  ⟨[14,8],0x840000000000010c51c900000000210620a30e00000214724b390493,0x5900582901602c0681683f05a0302e02d0180300605c05a0300600c0180440f01e0180300600c0220440882905e0a40400800cb1c0400800c018032c60300200300600c018032c50320200300600c01803006016b100c81900c0180300600c0180580b016b0c0c8080320180300600c0180580b01602c05807004b0803802004008038070060000000000001c03807000000000000000016080700600c0000000000000000000b015f80300600c0000000000000000000000002be00001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5e0a3200000000000000000000000000000a270a0609cf0982091f00000000000000000000090908dd089b084307d5075106b700000000000006a1066a061d05ba054104a703f703310260,6⟩,
  ⟨[14,9],0x430000000000000841890000000000c51c930e0000010c620a34f454,0x57a11c0b01607e0b41f82d0180300b82d0180300600c5780780600c018030060110220a4040080520200400600caec0400800c018030060300600400600c0180300600cae95c8190100180300600c0180300b016ae15b8190100180300600c0180300b01602c0580200e0080100700e0000000000001c038070000000000000001c0380700000000000000000002b656a00c01803000000000000000000000056800001800000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098d096c000000000000000000000000000000000956092a08e808850000000000000000000000000864082d07e0077d06f9065f0000000000000654063305f10599052b049c03f7033c0260,7⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,10],0x10000000000000031880000000000841892ce0000000851c930e413,0x2c0fc1680c5660fc1680c0180315901e03c0300600c01804414808052020040060520200400600c019588370100200300600c018032b00320640400600c0180300600c02d57aae0320640400600c0180300600c02c0580b004008038070000000000700e000000000000000380700400000000000000002ad00e01c0180000000000000000000002ac00600c00000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a10000000000000000000000000000000000000880083e07e600000000000000000000000007d007a4076206ff068605ec000000000000000005d6059f055204ef046b03d103210250,8⟩,
  ⟨[14,11],0x210700000000004314828c00000004418930e413,0x3c05a0f01680c01805c0b80c0180300600c05e0a4040080520200400600caac148080100180300600c0600c0080100180300600c018032aa0320640400600c0180300600c02c0580200e01c0000000e008000000000015480700e00000000000000002a854e01c0380200000000000000000002a600e00c018000000000000000000000000000a9401000004000000000000000000000000000000000a9000000000000000000000000000000000000000000000000000751072506d800000000000000000000000006cd06ac0675061d05af052b0000000000000000052004f404b2044f03cb0331028101b0,9⟩,
  ⟨[14,12],0xc500000000000210624b00000000314828d3d2,0x780b40600b0180300600c05e0201480801001814808010018030060520600400800c0180300600ca8c0c8080100180300600c0180300b04201c000070040000000054401c010000000000000054201c01000000000000000000015000700e00800000000000000000000000029f00400c0100000000000000000000000000000014f00000000000000000000000000000000000000000000000064f06180000000000000000000000000000060205d60594053104b800000000000000000000049704600408039a030b026601a0,10⟩,
  ⟨[14,13],0x430000000000000c620a00000000214728c3d2,0x5a0300600c052020040400520200400600c100148080100180300600c0600c0080100180300600c0180300400401002002000000020070040000000000001002007004000000000000000000400801c01000000000000000000000029d0080080180200000000000000000000000000014e29b0000000000000000000000000000000000000000000005e105c000000000000000000000000000000000059f055d05050497000000000000000000000481044a03fd038f030b026601a0,11⟩,
  ⟨[14,14],0x841ca00000000210624b391,0x20008068020040065341000400800c018030180300600400800c0180300600c144010040080080000400800800000000a6402004004000000000000014c0040080080000000000000000000a5c0380200600800000000000000000000000029652a00000000000000000000000000000000000000000049c0470042303b500000000000000000000039f0373033102ce025501bb0100,12⟩,
  ⟨[15,7],0x840000000000010c51c900000000210620a30e00000214724b34f412,0xa500e81d03a0a01405b0860440885d086044088130ba10c0881102604c09a930220440881302604c0981606e0c80c00600c0194900600c0180580b0320640300601602c0580b52205c0300601602c0580b0160314801702e0180580b01602c0580c0180314781702e05c0580b01602c0580c0180300600c00e009470070040080128d0060080000000000146003006008000000000000028b00600c01800000000000000000014500300000c0100000000000000000000002890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2709fb000000000000000000000000000009f009cf0998094b08e80000000000000000000008d208a60864080c079e071a0680000000000000066a063305e60583050a047b03d603260260,5⟩,
  ⟨[15,8],0x30000000000000841890000000010c51ca30e00000210620b34f452,0xe81d05010c2d85d0860440885d08604408813026a20160110220440981302604c1903700c0181b80600c01805a8700c0180300b01602d430190320180300b01602c0580b50aa100b80600c02c0580b01602c0600c506a080b81700c02c0580b01602c0600c0180314080200e0080100200e01c0000000000003807000000000000000014000700e00c00000000000000000009fc0380300600c00000000000000000000013f0070000000080000000000000000000000000009f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097d000000000000000000000000000000000967093b08f9089600000000000000000000088b086a083307e6077806f4065a0000000000000644061805d6057e0505047603d103160250,6⟩,
  ⟨[15,9],0x20000000000000431880000000000841892cd0000010c51ca30e413,0x3a074218560860453e05d086044088134f60b00881102204c0981306e0181b80600c0181b80600c0180580b4f40640300600c02c0580b0169e53c01700c0180580b01602c0580c4ee9d80b80600c02c0580b01602c0600c0180093a80200401c0000000000003807000000000000009d003807000000000000000000027300e00c01800000000000000000000027200e0000000100000000000000000000000009c4000000000000000000000000000000000000000009c0000000000000000000000000000000000000000000000000008c20000000000000000000000000000000008b70896085407fc00000000000000000000000007e607ba07780715069c060d000000000000060205e105aa055d04ef046b03d103210250,7⟩,
  ⟨[15,10],0x210700000000004418828d0000000841c92cd412,0x1702185608604408a6f0580440881102604c1926e06e0180303705e018030060160dc1b80600c0180580b0160640c80600c0180580b01602c05a6d4d805c0b80600c02c0580b01602c0600c0040080380000000135807000000000000009a803807000000000000000013480700e00000000000000000000009a001800000000000000000000000000000133a6600000000000000000000000000000000000000132800000000000000000000000000000000000000000000000767073b06ee00000000000000000000000006e306b70675061d05af05200000000000000000050a04de0491042e03b50326027601b0,8⟩,
  ⟨[15,11],0xc600000000000214724c0000000441892cd3d2,0x2640860453182c022044088130640193102f00c0180326106e0180300601602c0c81900c0180300b01602c05a604be05c0300600c02c0580b01602c0600200e01c0000000801c000000000012f00400e000000000000000025d00801c03800000000000000000012e00700600000000000000000000000000025b0040080000000000000000000000000000000012d2590000000000000000000000000000000000000000000006b206700000000000000000000000000000065a062305d6057304ef000000000000000004e404b804760413039a030b026601a0,9⟩,
  ⟨[15,12],0x8400000000000210620b00000000314728c3d1,0x2704303c0440881105e0c81c02f00c0181c03700c0180300b06e0640300600c02c0580b4b00640c80600c0180580b01602c0585100e000038070000000000400e000000000000012b80400e00000000000000000004ac01c0100000000000000000000000004aa950038020000000000000000000000000000002534a400000000000000000000000000000000000000000061805ec000000000000000000000000000005d605aa056805100497000000000000000000000476043f03f203840300025b01a0,10⟩,
  ⟨[15,13],0x100000000000008520a00000000210724c391,0x44178060700bc0300600c9441c03700c0180300b0169400c81900c0180300b01602c058510040100380000093c038070000000000000801003800000000000000009380200400400000000000000000000009340200700400000000000000000000000000024c49600c00000000000000000000000000000000000000056e000000000000000000000000000000000558052104c9045b000000000000000000000445041903cc036902e5024b0190,11⟩,
  ⟨[15,14],0x441890000000010c620b390,0xbd2502f00c0192482f00c0180300b0320640c80600c0180580b01601002002000920020070000000024700801c000000000000024648a01001000000000000000000012224300e00c01000000000000000000000000048490401800000000000000000000000000000000000045a042e03ec038900000000000000000000037e035d031b02c3024a01b00100,12⟩,
  ⟨[15,15],0x31480000000000851ca30f,0x9001780647e0bc0300600c8f80c80600c0180300b0160100123d00800800000478008010000000000023b47400801000000000000000008e40200200000000000000000000000008e00180000000000000000000000000000000000003b003790321000000000000000000000000030b02d402870219019500f0,13⟩,
  ⟨[16,6],0x840000000000010c51c900000000210620a30e00000314728c34f412,0x158310560c41883146e0b0098130b604c0981602c8d80981302c0580b01a46a04c0981602c0580d01a0348d02701901602c0581701602c0580c01805c0b80b0160300600c0188cc0f00b0160300600c01803008a3203c0780580c0180300600c02204408a314600780f00c0180300600c0220440881102201c0100245e01c010020048b8018020000000000045a00c01803004000000000000011600300600c01800000000000000000011580300600c01800000000000000000000022a0060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a480a1c00000000000000000000000000000a1109f009b9096c09090000000000000000000008f308c70885082d07bf073b06a10000000000000680064905fc058e050a047b03d603260260,4⟩,
  ⟨[16,7],0x30000000000000841890000000010c51ca30e00000210620b34f452,0x158310621f00985b02604c0b22902604c0b01602c8a1138130260580b0160340691301901602c1f80b01602c0601701602c0580c0180311281702e02c0580c0180300600c44888c0f00b0160300600c018030088114448840f01e0160300600c018030088110220440380200e0080100200600c0000000000110003004000000000000010f80300600c00000000000000000008790e80300600c00000000000000000000010e21b006000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097d000000000000000000000000000000000967093b08f9089600000000000000000000088b086a083307e6077806f4065a0000000000000644061805d6057e0505047603d103160250,5⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,8],0x20000000000000431480000000000c51c92cd0000010c620a30e411,0x1583143416c3e0130f604c0981602c8650c0130260580b01603485c1680b42c0fc0580b0168541f80b01602c0600c42805c0580b0160300600c01884d0901e01602c0600c018030060114228400f00b0160300600c018030088110220080380200401c038000000000020f00e01c000000000000020e00e00c00000000000000000008340180300600000000000000000000008300380300600000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d80000000000000000000000000000000008cd08ac0875081d00000000000000000000000007fc07c507780715069c060d000000000000060205e1059f054704d9045503bb030b0250,6⟩,
  ⟨[16,9],0x100000000000000210700000000004418828c0000000841c92cd413,0x5616c3e07b02604c0b20b08e04c0981602c0581683f07e02c05a0a06402c0580b0188240b80b01602c0600c0188200b80b01602c0600c0180300620740c0780580b0180300600c0180440880200401c0000000001c038000000000000040a01c010000000000000000081001803000000000000000000000040601c018030000000000000000000000000808000070000000000000000000000000000000000008040000000000000000000000000000000000000000000000000081d000000000000000000000000000000000000080707db078e00000000000000000000000007830757071506bd064f05cb000000000000000005b50589053c04d9046003d103210250,7⟩,
  ⟨[16,10],0xc600000000000314724c00000004314724c3d2,0x1c40981340004c0981302c058ff82d0160fc1900b01602c1f83201602c0580c01805c0b80b01602c0600c018030ff1fd03c02c0580b0180300600c0180440100200000001000000000000070000000000000000003802000000000000000000000300600c0000000000000000000000001fc00000c000000000000000000000000000000000fd800000000000000000000000000000000000000000000000670062e0000000000000000000000000000060d05d60589052604a2000000000000000004970476043f03f2038f030b026601a0,8⟩,
  ⟨[16,11],0x8500000000000210620b00000000314728c391,0xfd05b3f204c0981302c0c81683c06402c0583c06402c0580b01805c0b80b01602c0600c0187e00b81701602c0580c0180300600c00e008000070040000000000e00800000000000001f700e01c00000000000000000007d8018030040000000000000000000000008038030000000000000000000000000000001f500000000000000000000000000000000000000000000061805e1000000000000000000000000000005cb059f055d0505048c00000000000000000000046b043403e7037902f5025b01a0,9⟩,
  ⟨[16,12],0x30000000000000c51ca00000000210620a350,0xb0098130640c80583c06402c0580b07e05c0580b016030061f402e05c0580b0160300600c01808401007004000000070040000000000001c010000000000000000001c0100000000000000000000001f30060080000000000000000000000000003e400000000000000000000000000000000000000000052c00000000000000000000000000000000050b04d40487041900000000000000000000040303d70395033d02cf02400190,10⟩,
  ⟨[16,13],0x41890000000000c524a350,0xf01900b0160f01900b01602c061f102e05c0580b0160300600c00800800007004000000003e001003802000000000000000100380200000000000000000001ef00e00c0100000000000000000000000003dc7b40000000000000000000000000000000000000003fd03bb035800000000000000000000000003370300029d022f01a000f0,11⟩,
  ⟨[16,14],0xc51c92cd,0x800801004008008000000080100100000000000004008008000000000000000000600c010000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,12⟩,
  ⟨[16,15],0x41882ce,0x10010020000100100200000000004004008000000000000000400400000000000000000000000000180000000000000000000000000000000000001fd01bb016300ea0050,13⟩,
  ⟨[16,16],0x21882ce,0x20047b002002004000001eb00800801000000000001ea0080080000000000000000000000f480300000000000000000000000000000000001fd01bb016300ea0050,14⟩,
  ⟨[17,6],0x20000000000000431470000000010c51c92cd00000210724b34f452,0x1282501a0340680d01a0340680e81d0340680d01d03a0740e9e802e0300602d0180300600c03c0300600c0180440881e03c0300600c022044088113ce0b00600c0180440881102204c099e63ca0b00600c0220440881102604c0981300e00803802004008f20030040000000000000c0180300400000000000000f180300600c01000000000000000007880180300600c0000000000000000000000f09e000000c01802000000000000000000000000077c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093b000000000000000000000000000000000930090f08d8088b000000000000000000000880085f082807db077806ff0670000000000000065a062e05e1057e0505047603d103160250,4⟩,
  ⟨[17,7],0x20000000000000431470000000000c51c92cd0000010c520a30e411,0x8c128380700e0068ef01a0340680e8160340680d01d03a074ee8430187701680c018030ed82d0180300600c0227680f00c01803006011022044ec9d80580300600c0220440881102675ceb02c018030060110220440881302604c0100200400801800000000001d500600800000000000001d400600c010000000000000000074c018030060000000000000000000000748018000060080000000000000000000000001d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c20000000000000000000000000000000008b70896085f081200000000000000000000000007f107ba076d070a0691060200000000000005f705d6059f054704d9045503bb030b0250,5⟩,
  ⟨[17,8],0x100000000000000210600000000008418828c0000000851ca30e410,0x4612c1c0e801a0340680b01a0340680e81d05a10ce782d018030e702d0180300600c39a0780600c018030088113980780600c01803008811022044e59ca0580300600c0220440881102604c0100200e0000000000001c038000000000000039201c0180000000000000000000e400700600c0000000000000000000000e39c600600c01800000000000000000000000038a71000000002000000000000000000000000000000000000000000000000000000000000000000000000000828000000000000000000000000000000000000081207e607a4000000000000000000000000078e0762072006c8065a05d6000000000000000005c00589053c04ce044a03b003000250,6⟩,
  ⟨[17,9],0x314724b34f,0x1c0000000000000000006000000000000000000000000c01800000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,7⟩,
  ⟨[17,10],0x314724b34f,0x80000000e0000000000001c000000000000000000e00c000000000000000000000c01800000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,8⟩,
  ⟨[17,11],0x210620a30e,0x400003800000000038000000000000000e000000000000000000000600c00000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000002c20296025401fc018e010a0070,9⟩,
  ⟨[17,12],0x10620a30e,0x3807000000038070000000000000801c000000000000000000e0080000000000000000000000038020000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,10⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,13],0xc51c92cd,0x80080000700e0000000000e01c0000000000000004004000000000000000000000e008000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,11⟩,
  ⟨[17,14],0x51c92ce,0xe18040040000009400801c00000000000e100400400000000000000000030060080000000000000000000000e0803000000000000000000000000000000000021301c6016300ea0050,12⟩,
  ⟨[17,15],0x41882ce,0x700020020006fc01002000000001be00400800000000000001bd00e0080000000000000000000000de00000000000000000000000000000000000001fd01bb016300ea0050,13⟩,
  ⟨[17,16],0x114728d,0x401001002000000020020040000000000001003802000000000000000000000300000000000000000000000000000000001d1019a014d00df0050,14⟩,
  ⟨[17,17],0x114728d,0x86ec02002004000dd004004008000000006e4dc004000000000000000000000300600000000000000000000000000000001d1019a014d00df0050,15⟩,
  ⟨[18,6],0x418828c390,0x100000000000000006008000000000000000000600c000000000000000000000001803006000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,4⟩,
  ⟨[18,7],0x418828c390,0x180000000000000006008000000000000000000600c000000000000000000000001803006000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,5⟩,
  ⟨[18,8],0x314724b34f,0xc0000000000000000006000000000000000000000000c01800000000000000000000000000600c00000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,6⟩,
  ⟨[18,9],0x314724b34f,0x80000000e0000000000001c0000000000000000006008000000000000000000001c01800000000000000000000000000e00c01800000000000000000000000000000c00000000000000000000000000000000000000030402cd0280021d01a401150070,7⟩,
  ⟨[18,10],0x10620a30e,0x1000000000010000000000000000e00000000000000000000060080000000000000000000000018030000000000000000000000000000018000000000000000000000000000000000000286024401ec017e00fa0060,8⟩,
  ⟨[18,11],0x10620a30e,0x3802000000038020000000000000e008000000000000000000600c0000000000000000000000038030040000000000000000000000000000030000000000000000000000000000000000286024401ec017e00fa0060,9⟩,
  ⟨[18,12],0xc51c92cd,0xe008000070040000000000e00800000000000000070040000000000000000000006008000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,10⟩,
  ⟨[18,13],0x51c92ce,0xdb8070040000000400e008000000000000200700400000000000000000070060080000000000000000000000db000000000000000000000000000000000000021301c6016300ea0050,11⟩,
  ⟨[18,14],0x418828c,0x80080100000801001000000000020040040000000000000001803004000000000000000000000000000000000000000000000000000001dc019a014200d40050,12⟩,
  ⟨[18,15],0x114728d,0x401001002000000020020040000000000001001000000000000000000000000300000000000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[18,16],0x114728d,0x46d402002004000da004004008000000006cc02002000000000000000000009500600000000000000000000000000000001d1019a014d00df0050,14⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,17],0xc624c,0x20020046c802002004000001b1360000000000000000000000600c0000000000000000000000000000169012700c40040,15⟩,
  ⟨[18,18],0x10624c,0x6bcd70040046b4d6004004008001ab3546a4000000000000000012a00c0000000000000000000000000000169012700c40040,16⟩,
  ⟨[19,5],0x418828c390,0x100000000000000006008000000000000000000600c000000000000000000000001803006000000000000000000000000001803006008000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,3⟩,
  ⟨[19,6],0x418828c390,0x100000000000000006008000000000000000000600c000000000000000000000001803006000000000000000000000000000003006008000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,4⟩,
  ⟨[19,7],0x314724b34f,0x80000000000000000006000000000000000000000000c01800000000000000000000000000000c01000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,5⟩,
  ⟨[19,8],0x14724b34f,0xc0000000000000000006000000000000000000000000c01800000000000000000000000000e00c0180000000000000000000000000000000000300000000000000000000000000000000002bd0270020d019401050060,6⟩,
  ⟨[19,9],0x10620a30e,0x600000000000000000000060000000000000000000000000018030000000000000000000000000000000000060000000000000000000000000000000286024401ec017e00fa0060,7⟩,
  ⟨[19,10],0x10620a30e,0x1000000000038000000000000000e000000000000000000000600c0000000000000000000000018030000000000000000000000000000d40000000000000000000000000000000000000286024401ec017e00fa0060,8⟩,
  ⟨[19,11],0xc51c92cd,0x4000000070000000000000e00000000000000000030000000000000000000000006008000000000000000000000000003000000000000000000000000000000000024f021801cb016800ef0060,9⟩,
  ⟨[19,12],0x51c92cd,0x700e0000000000801c0000000000000007004000000000000000000000e008000000000000000000000000003000000000000000000000000000000000020801bb015800df0050,10⟩,
  ⟨[19,13],0x418828c,0xe0080000000e01c00000000000020020000000000000000003802000000000000000000000000600000000000000000000000000000001dc019a014200d40050,11⟩,
  ⟨[19,14],0x418828c,0x34e0100100012801001000000000d30040040000000000000001803004000000000000000000000600000000000000000000000000000001dc019a014200d40050,12⟩,
  ⟨[19,15],0x114728d,0x469401002000000d20020040000000000068c0380200000000000000000001a200000c00000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[19,16],0x14724c,0x1a100800801000340010010020000000000400e00800000000000000000060000000000000000000000000000000174012700c40040,14⟩,
  ⟨[19,17],0x8620b,0x80119f00800801000000678010000000000000000000c0000000000000000000000000000153011100b90040,15⟩,
  ⟨[19,18],0x9,0x10,16⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,19],0x9,0x10,17⟩,
  ⟨[20,5],0x418828c390,0x100000000000000006008000000000000000000600c0000000000000000000000018030060000000000000000000000000ce80300600c000000000000000000000000000000000000030000000000000000000000000000000000346030402ac023e01ba01200070,3⟩,
  ⟨[20,6],0x14724b34f,0x80000000000000000006000000000000000000000000c01800000000000000000000000000600c0180000000000000000000000000000000000000000000000000000000000000000000002bd0270020d019401050060,4⟩,
  ⟨[20,7],0x14724b34f,0xc0000000000000000006000000000000000000000000c01800000000000000000000000000600c0100000000000000000000000000006700000000000000000000000000000000000000002bd0270020d019401050060,5⟩,
  ⟨[20,8],0x10620a30e,0x400000000000000000000060000000000000000000000000018030000000000000000000000000000018030000000000000000000000000000000000286024401ec017e00fa0060,6⟩,
  ⟨[20,9],0x10620a30e,0x600000000000000000000060080000000000000000000000038030000000000000000000000000000000030060000000000000000000000000000000286024401ec017e00fa0060,7⟩,
  ⟨[20,10],0x51c92cd,0x30000000000000000000000006008000000000000000000000000000006000000000000000000000000000000020801bb015800df0050,8⟩,
  ⟨[20,11],0x51c92cd,0x70000000000000e0000000000000000003000000000000000000000000600c000000000000000000000000003000000000000000000000000000000000020801bb015800df0050,9⟩,
  ⟨[20,12],0x418828c,0xe0000000000e00000000000000038000000000000000000001000000000000000000000000000000000000000000000000000000000001dc019a014200d40050,10⟩,
  ⟨[20,13],0x418828c,0x80080000000801c00000000000020070000000000000000003802000000000000000000000000600000000000000000000000000000001dc019a014200d40050,11⟩,
  ⟨[20,14],0xa,0x10,12⟩,
  ⟨[20,15],0xa,0x10,13⟩,
  ⟨[20,16],0x9,0x10,14⟩,
  ⟨[20,17],0x9,0x10,15⟩,
  ⟨[20,18],0x9,0x10,16⟩,
  ⟨[20,19],0x8,0x10,17⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,20],0x8,0x10,18⟩,
  ⟨[21,5],0x14724b34f,0x80000000000000000006000000000000000000000000c01800000000000000000000000000600c0180000000000000000000000000000000180300000000000000000000000000000000002bd0270020d019401050060,3⟩,
  ⟨[21,6],0x14724b34f,0x80000000000000000006000000000000000000000000c01800000000000000000000000000e00c0180000000000000000000000000000000000300000000000000000000000000000000002bd0270020d019401050060,4⟩,
  ⟨[21,7],0x10620a30e,0x60000000000000000000000000018030000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,5⟩,
  ⟨[21,8],0x51c92cd,0x6000000000000000000000000000003000000000000000000000000000000000020801bb015800df0050,6⟩,
  ⟨[21,9],0x51c92cd,0x20000000000000000000000006000000000000000000000000000003006000000000000000000000000000000020801bb015800df0050,7⟩,
  ⟨[21,10],0xb,0x10,8⟩,
  ⟨[21,11],0xb,0x10,9⟩,
  ⟨[21,12],0xa,0x10,10⟩,
  ⟨[21,13],0xa,0x10,11⟩,
  ⟨[21,14],0xa,0x10,12⟩,
  ⟨[21,15],0x9,0x10,13⟩,
  ⟨[21,16],0x9,0x10,14⟩,
  ⟨[21,17],0x9,0x10,15⟩,
  ⟨[21,18],0x8,0x10,16⟩,
  ⟨[21,19],0x8,0x10,17⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,20],0x8,0x10,18⟩,
  ⟨[21,21],0x7,0x10,19⟩,
  ⟨[22,5],0x14724b34f,0x80000000000000000006000000000000000000000000c01800000000000000000000000033600c0180000000000000000000000000006680180300000000000000000000000000000000002bd0270020d019401050060,3⟩,
  ⟨[22,6],0xc,0x10,4⟩,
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
  ⟨[22,17],0x8,0x10,15⟩,
  ⟨[22,18],0x8,0x10,16⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,19],0x8,0x10,17⟩,
  ⟨[22,20],0x7,0x10,18⟩,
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
  ⟨[23,16],0x8,0x10,14⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,17],0x8,0x10,15⟩,
  ⟨[23,18],0x8,0x10,16⟩,
  ⟨[23,19],0x7,0x10,17⟩,
  ⟨[23,20],0x7,0x10,18⟩,
  ⟨[23,21],0x7,0x10,19⟩,
  ⟨[23,22],0x7,0x10,20⟩,
  ⟨[23,23],0x6,0x10,21⟩,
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
  ⟨[24,15],0x8,0x10,13⟩,
  ⟨[24,16],0x8,0x10,14⟩,
  ⟨[24,17],0x8,0x10,15⟩,
  ⟨[24,18],0x7,0x10,16⟩,
  ⟨[24,19],0x7,0x10,17⟩,
  ⟨[24,20],0x7,0x10,18⟩,
  ⟨[24,21],0x7,0x10,19⟩,
  ⟨[25,4],0xc,0x10,2⟩,
  ⟨[25,5],0xb,0x10,3⟩,
  ⟨[25,6],0xb,0x10,4⟩,
  ⟨[25,7],0xb,0x10,5⟩,
  ⟨[25,8],0xa,0x10,6⟩,
  ⟨[25,9],0xa,0x10,7⟩,
  ⟨[25,10],0xa,0x10,8⟩]
def gateData13 : Array RowGate := #[
  ⟨[25,11],0x9,0x10,9⟩,
  ⟨[25,12],0x9,0x10,10⟩,
  ⟨[25,13],0x9,0x10,11⟩,
  ⟨[25,14],0x8,0x10,12⟩,
  ⟨[25,15],0x8,0x10,13⟩,
  ⟨[25,16],0x8,0x10,14⟩,
  ⟨[25,17],0x7,0x10,15⟩,
  ⟨[25,18],0x7,0x10,16⟩,
  ⟨[26,4],0xb,0x10,2⟩,
  ⟨[26,5],0xb,0x10,3⟩,
  ⟨[26,6],0xb,0x10,4⟩,
  ⟨[26,7],0xa,0x10,5⟩,
  ⟨[26,8],0xa,0x10,6⟩,
  ⟨[26,9],0xa,0x10,7⟩,
  ⟨[26,10],0x9,0x10,8⟩,
  ⟨[26,11],0x9,0x10,9⟩]
def gateData14 : Array RowGate := #[
  ⟨[26,12],0x9,0x10,10⟩,
  ⟨[26,13],0x8,0x10,11⟩,
  ⟨[26,14],0x8,0x10,12⟩,
  ⟨[26,15],0x8,0x10,13⟩,
  ⟨[27,4],0xb,0x10,2⟩,
  ⟨[27,5],0xb,0x10,3⟩,
  ⟨[27,6],0xa,0x10,4⟩,
  ⟨[27,7],0xa,0x10,5⟩,
  ⟨[27,8],0xa,0x10,6⟩,
  ⟨[27,9],0x9,0x10,7⟩,
  ⟨[27,10],0x9,0x10,8⟩,
  ⟨[27,11],0x9,0x10,9⟩,
  ⟨[27,12],0x8,0x10,10⟩,
  ⟨[28,4],0xb,0x10,2⟩,
  ⟨[28,5],0xa,0x10,3⟩,
  ⟨[28,6],0xa,0x10,4⟩]
def gateData15 : Array RowGate := #[
  ⟨[28,7],0xa,0x10,5⟩,
  ⟨[28,8],0x9,0x10,6⟩,
  ⟨[28,9],0x9,0x10,7⟩,
  ⟨[29,4],0xa,0x10,2⟩,
  ⟨[29,5],0xa,0x10,3⟩,
  ⟨[29,6],0xa,0x10,4⟩,
  ⟨[10,10,10],0x110624b350,0x801002002004010010020040080119900400801002000000000000080080100000000000000000000000070040000000000000000000000000000003300000000000000000000000000000000000000000002f902cd028b022801af01200070,30⟩,
  ⟨[11,10,10],0x10c620a34f,0x32e0100100232c01001002004008ca804004008010000000000200200400800000000000000003280080000000000000000000000000000000000000000000000000000000000000000000000002cd02ac026a021201a401150070,30⟩,
  ⟨[11,11,9],0x10c620a34f,0x80100100232601001002004008c9007004008010000000000200200400800000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000002cd02ac026a021201a401150070,31⟩,
  ⟨[11,11,10],0xc51ca30e,0x644020043200100100200463c020020040080000031c01c0100200400000000000000010000000000000000000000000000000000000000000000000000000000000000000000270023901ec017e00fa0060,32⟩,
  ⟨[11,11,11],0x841c930f,0x18d00801002004004630020040080080100200801c038020040000000000062c010020000000000000000000000000628c48000000000000000000000000000000000000265023901ec018901050060,33⟩,
  ⟨[12,10,10],0xc51ca30f,0x801001004004008010020080080100200000000004004008010000000000000000001c0100000000000000000000000000001a801800000000000000000000000000000000000027b024401f7018901050060,30⟩,
  ⟨[12,11,9],0x10c520a30f,0x20040080080200200400801188008008010020000000000400400801000000000000000000100100000000000000000000000000001a80000000000000000000000000000000000000002b70296025f0207019901150070,31⟩,
  ⟨[12,11,10],0x841c930e,0x80100200200e008c3804004008010000000100100200400000000000000c3007004000000000000000000000000035000000000000000000000000000000000000025a022e01e1017e00fa0060,32⟩,
  ⟨[12,11,11],0x441892ce,0x400801002004008010020020040080200400e008010000000000000400e00800000000000000000000003d0030000000000000000000000000000000000244021801d6017300fa0060,33⟩,
  ⟨[12,12,8],0x10c620a34f,0x80100200200801001002004008020040040080100000000002002004000000000000000000030a01001000000000000000000000000000000c0000000000000000000000000000000000000002cd02ac026a021201a401150070,34⟩]
def gateData16 : Array RowGate := #[
  ⟨[12,12,9],0x851c930f,0x200400801001007004010020020040080000000800801002000000000000006100200200000000000000000000000001e8018000000000000000000000000000000000000270023901ec018901050060,35⟩,
  ⟨[12,12,10],0x441892ce,0x40080100200400801002002004008c1804004008000000000000000400e00800000000000000000000003d0030000000000000000000000000000000000244021801d6017300fa0060,36⟩,
  ⟨[12,12,11],0x431882cd,0x2004008010c10040080100200400801001002000000000003020100380200000000000000000000000060000000000000000000000000000000223020201c0016800ef0060,37⟩,
  ⟨[12,12,12],0x214728d,0x400860002004008010bf804004008000000005f802007004000000000000000006a00000c00000000000000000000000000001d1019a014d00df0050,38⟩,
  ⟨[13,10,10],0x851c930e,0x40045f402002004008be004004008010000000080380200400000000000000bd80200000000000000000000000000003c8000000000000000000000000000000000000265022e01e1017e00fa0060,30⟩,
  ⟨[13,11,9],0x851ca30e,0x20022f4010010020045e403802004008000002f00080180200400000000000000bb8020000000000000000000000000000000000000000000000000000000000000000000270023901ec017e00fa0060,31⟩,
  ⟨[13,11,10],0x841892cd,0x930085d8020070045d4020020040080017400401c01002000000000002e60080000000000000000000000000000000000000000000000000000000000000239020d01cb016800ef0060,32⟩,
  ⟨[13,11,11],0x31482cd,0x8010020040080100100200801c03802000000000002e401c01000000000000000000000009200000000000000000000000000000000001e701b0015800df0050,33⟩,
  ⟨[13,12,8],0x8520a30e,0x1001004008008010022e201002002004008000002e00080380000400000000000000b7802000000000000000000000000000000000000000000000000000000000000000000027b024401ec017e00fa0060,34⟩,
  ⟨[13,12,9],0x841c92ce,0x24c0200400801c0116e00801001002004000b6802004008010000000000016c0040000000000000000000000000b5800000000000000000000000000000000000024f022301d6017300fa0060,35⟩,
  ⟨[13,12,10],0x431482cd,0x16a00801002004008010010022d200803800000000000002d001c010000000000000000000000092000000000000000000000000000000000021801f701c0016800ef0060,36⟩,
  ⟨[13,12,11],0x4314828d,0x801002004008010020040080100200200400000000000010038020000000000000000000003006000000000000000000000000000000020d01ec01b5015d00ef0060,37⟩,
  ⟨[13,12,12],0x210624c,0x400801002004008010010070000000000400e008000000000000000000600c00000000000000000000000000001a50179013700d40050,38⟩,
  ⟨[13,13,8],0x841c92ce,0x1002004008008011670080100100200400001002004000000000000000000200000000000000000000000000003c800000000000000000000000000000000000024f022301d6017300fa0060,39⟩,
  ⟨[13,13,9],0x4418828d,0x216600801001165008010010020042400100200400000000000008010000000000000000000000164000000000000000000000000000000000022301f701b5015d00ef0060,40⟩,
  ⟨[13,13,10],0x4314828d,0x801002004008010020040040100200200400000000000010010000000000000000000000163000000000000000000000000000000000020d01ec01b5015d00ef0060,41⟩]
def gateData17 : Array RowGate := #[
  ⟨[13,13,11],0x214728d,0x400801002004008010020040040080000000058802002000000000000000000016100600000000000000000000000000000001d1019a014d00df0050,42⟩,
  ⟨[13,13,12],0x10624c,0x5800200400857c0200400e0000015e00801c000000000000000000600c0000000000000000000000000000169012700c40040,43⟩,
  ⟨[13,13,13],0xc624c,0xae95c00856cad00400801c001592b001003802000000000002ae00c0180000000000000000000000000169012700c40040,44⟩,
  ⟨[14,10,10],0x8418928c,0x100200400401001004004008010000000100380200400000000000000010020000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,30⟩,
  ⟨[14,11,9],0x8418928c,0x100200400401001004004008010000000100380200400000000000000010000000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,31⟩,
  ⟨[14,11,10],0x431482cd,0x4008010020040040080100000801c01002000000000002ac01c010020000000000000000000000006000000000000000000000000000000021801f701c0016800ef0060,32⟩,
  ⟨[14,11,11],0x31482cd,0x8010020040080100100200801003802000000000002aa01003803004000000000000000009100000c00000000000000000000000000001e701b0015800df0050,33⟩,
  ⟨[14,12,8],0x8418928c,0x100200400400801004004008010000000100380200400000000000000010000000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,34⟩,
  ⟨[14,12,9],0x4418828d,0x200400801002004008008010020000100100200400000000000010010000000000000000000000000006000000000000000000000000000000022301f701b5015d00ef0060,35⟩,
  ⟨[14,12,10],0x314828d,0x100200400801002002004550020070040000000000001003802004000000000000000009100000c00000000000000000000000000001dc01a5014d00df0050,36⟩,
  ⟨[14,12,11],0x214728d,0x400854c02004008010020040040080000000054802007004000000000000000008f00600001800000000000000000000000001d1019a014d00df0050,37⟩,
  ⟨[14,12,12],0x10620b,0x1510080100215000801c01000000010018020000000000000000c0000300000000000000000000000153011100b90040,38⟩,
  ⟨[14,13,8],0x8418928c,0x1002004008008010040080080100200053c0200200400000000000000010020000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,39⟩,
  ⟨[14,13,9],0x431482cd,0x4008010010040080080100229c010010020000000000029a01003802000000000000000000006a000000000000000000000000000000000021801f701c0016800ef0060,40⟩,
  ⟨[14,13,10],0x214728c,0x8010a60040080100100400800801000000000a5804004008000000000000000000000000000000000000000000000000001c6018f014200d40050,41⟩,
  ⟨[14,13,11],0x210620b,0x224020040080100200400e008010000000100100000000000000000000000000000000000000000000000018f0163012100c90050,42⟩]
def gateData18 : Array RowGate := #[
  ⟨[14,13,12],0xc520b,0x5280200429201003802000520038020000000000000000c0000000600000000000000000000148011100b90040,43⟩,
  ⟨[14,13,13],0xc520a,0xa39460085140200400e008a200400e00c00000000000018000000000000000000000000013d010600ae0040,44⟩,
  ⟨[14,14,7],0x8418928c,0x1002004008008010040080080100200050c0100200400000000000000010000000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,45⟩,
  ⟨[14,14,8],0x431482cd,0x400801001004008008010022840100100200000000000282500010000000000000000000000000000000000000000000000000000000000021801f701c0016800ef0060,46⟩,
  ⟨[14,14,9],0x214728d,0x40082400200400400802004004008000000004fc02002004000000000000000008f00000000000000000000000000000000001d1019a014d00df0050,47⟩,
  ⟨[14,14,10],0x10620b,0x40080100200400e01c0100000000c01000000000000000000000000000000000000000000000000153011100b90040,48⟩,
  ⟨[14,14,11],0x10620b,0x13e27a0100213c00801c010020004ec038020000000000000000c0000000000000000000000000000153011100b90040,49⟩,
  ⟨[14,14,12],0x451ca,0x109d0040080080100400e00800000000000018000000000000000000000000013200fb00ae0040,50⟩,
  ⟨[14,14,13],0x451ca,0x4e49c13726c0100213500801c01000000000018030000000000000000000000013200fb00ae0040,51⟩,
  ⟨[14,14,14],0x441ca,0x459342664c84393100801c01802000000018030000000000000000000000012700fb00ae0040,52⟩,
  ⟨[15,10,10],0x418828c,0x2600100200225e01001002004000020070040080000000000001002000000000000000000000000000000000000000000000000000000001dc019a014200d40050,30⟩,
  ⟨[15,11,9],0x418828c,0x25c0100200225a01c01002004000020030040080000000000001000000000000000000000000000000000000000000000000000000000001dc019a014200d40050,31⟩,
  ⟨[15,11,10],0x314724b,0x4b0020042560100380200401c0380200000000000004008000000000000000000000000000000000000000000000000001b00179012c00c90050,32⟩,
  ⟨[15,11,11],0x210624c,0x12a0084a40200400401c0380000000000007006008000000000000000011c00c00000000000000000000000000001a50179013700d40050,33⟩,
  ⟨[15,12,8],0x418828c,0x80100100200801001002004000020020040000000000000001000000000000000000000000000000000000000000000000000000000001dc019a014200d40050,34⟩,
  ⟨[15,12,9],0x314724b,0x1002004008010038020040080380200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,35⟩]
def gateData19 : Array RowGate := #[
  ⟨[15,12,10],0x210624c,0x12800849c0200400401c0100000000000007004008000000000000000011c00c00000000000000000000000000001a50179013700d40050,36⟩,
  ⟨[15,12,11],0x210620b,0x1002004008010020040040080000000001c010000000000000000000c018000000000000000000000000018f0163012100c90050,37⟩,
  ⟨[15,12,12],0xc520b,0x100200400801001000000010038020000000000000000c0180300000000000000000000000148011100b90040,38⟩,
  ⟨[15,13,8],0x314724b,0x1002002008010010020040080100000000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,39⟩,
  ⟨[15,13,9],0x314724b,0x4980200424a01002002004490010070000000000000e008000000000000000000000000000000000000000000000000001b00179012c00c90050,40⟩,
  ⟨[15,13,10],0x210620b,0x10020040080100200400400800000000008010000000000000000000c000000000000000000000000000018f0163012100c90050,41⟩,
  ⟨[15,13,11],0x10620b,0x40080100200400800801000000010010000000000000000000c0180000000000000000000000000153011100b90040,42⟩,
  ⟨[15,13,12],0xc51ca,0x123008010910040080080000400400000000000000018030060000000000000000000013200fb00ae0040,43⟩,
  ⟨[15,13,13],0x451ca,0x4849011f0080100111e00801c00000000000018030060000000000000000000013200fb00ae0040,44⟩,
  ⟨[15,14,7],0x314724b,0x1002002008010010020040080100000000000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,45⟩,
  ⟨[15,14,8],0x314724b,0x23402004118010020020044740100200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,46⟩,
  ⟨[15,14,9],0x210620b,0x10020040080100100400400800000000008010000000000000000000c000000000000000000000000000018f0163012100c90050,47⟩,
  ⟨[15,14,10],0x10620b,0x40080100200400801c0100000001c010000000000000000000c0180000000000000000000000000153011100b90040,48⟩,
  ⟨[15,14,11],0xc51ca,0x11c008010020040040080000400400000000000000018030000000000000000000000013200fb00ae0040,49⟩,
  ⟨[15,14,12],0x451ca,0x108d91a0080080111900800800000000000018030060000000000000000000013200fb00ae0040,50⟩,
  ⟨[15,14,13],0x441ca,0x8c11722c4540211422601001000000000018030060000000000000000000012700fb00ae0040,51⟩]
def gateData20 : Array RowGate := #[
  ⟨[15,14,14],0x3189,0x8911122043c0380300400000003000000000000000000000000d500930030,52⟩,
  ⟨[15,15,7],0x314724b,0x23402004118010020020044380100200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,53⟩,
  ⟨[15,15,8],0x210620b,0x100200400801001004004008000000000080000000000000000000000000000000000000000000000000018f0163012100c90050,54⟩,
  ⟨[15,15,9],0x10620b,0x40080100200400800801000000010010000000000000000000c0000000000000000000000000000153011100b90040,55⟩,
  ⟨[15,15,10],0xc51ca,0x10d008010020040040080000700400000000000000018000000000000000000000000013200fb00ae0040,56⟩,
  ⟨[15,15,11],0xc51c9,0x21842c0210a0080100100000801c01000000000000030000000000000000000000012700f000a30040,57⟩,
  ⟨[15,15,12],0x441ca,0x8490820e0100110600800800000000000828000060000000000000000000012700fb00ae0040,58⟩,
  ⟨[15,15,13],0x4189,0x410819021164040380300000000003000000000000000000000000d500930030,59⟩,
  ⟨[15,15,14],0x3189,0x800ff1fc3f40200700400000003006000000000000000000000d500930030,60⟩,
  ⟨[15,15,15],0x2148,0x3f07d8fa00801c0100000600c000000000000000000bf00880030,61⟩,
  ⟨[16,10,10],0x314724b,0x10020040080080100200001c0100200000000000006008000000000000000000000000000000000000000000000000001b00179012c00c90050,30⟩,
  ⟨[16,11,9],0x314724b,0x10020040080080100200001c010020000000000000e000000000000000000000000000000000000000000000000000001b00179012c00c90050,31⟩,
  ⟨[16,11,10],0x10624c,0x100200200401c010000000000000700600800000000000000001f20000000000000000000000000000000169012700c40040,32⟩,
  ⟨[16,11,11],0x10620b,0xf80080100100400e0080000000001c018000000000000000000c0000300000000000000000000000153011100b90040,33⟩,
  ⟨[16,12,8],0x314724b,0x100100200800801002000008010000000000000000e000000000000000000000000000000000000000000000000000001b00179012c00c90050,34⟩,
  ⟨[16,12,9],0x314724b,0x1002004008010020020040100380200000000000008008000000000000000000000000000000000000000000000000001b00179012c00c90050,35⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,12,10],0x10620b,0xf7008010010040040080000000001c018000000000000000000c0000000000000000000000000000153011100b90040,36⟩,
  ⟨[16,12,11],0x10620a,0x1ec3d47a00400801c0100200000002003004000000000000000180000000000000000000000000148010600ae0040,37⟩,
  ⟨[16,12,12],0xc51ca,0xf31e4228788040040080000700600800000000000018030000000000000000000000013200fb00ae0040,38⟩,
  ⟨[16,13,8],0x314724b,0x100200200801001002004010010020000000000000e008000000000000000000000000000000000000000000000000001b00179012c00c90050,39⟩,
  ⟨[16,13,9],0x10620b,0x40080080100400e0080000000001c01000000000000000000000000000000000000000000000000153011100b90040,40⟩,
  ⟨[16,13,10],0x10620a,0x1e03bc0200400801c0100200000001003000000000000000000000000000000000000000000000148010600ae0040,41⟩,
  ⟨[16,13,11],0xc51ca,0xee1da228020070040000000200000000000000000018000000000000000000000000013200fb00ae0040,42⟩,
  ⟨[16,13,12],0x451ca,0x10760040080080100400400000000000000018030060000000000000000000013200fb00ae0040,43⟩,
  ⟨[16,13,13],0x441ca,0x758ea008010010e900801c00000000000018030060000000000000000000012700fb00ae0040,44⟩,
  ⟨[16,14,7],0x314724b,0x1002002008010010020040100100000000000000000008000000000000000000000000000000000000000000000000001b00179012c00c90050,45⟩,
  ⟨[16,14,8],0x10620b,0x4008008010040040080000000000000000000000000000000000000000000000000000000000000153011100b90040,46⟩,
  ⟨[16,14,9],0x10620a,0x1d00100200200801c0100200000001003000000000000000000000000000000000000000000000148010600ae0040,47⟩,
  ⟨[16,14,10],0xc51ca,0xe71cc010020070040000000200000000000000000018000000000000000000000000013200fb00ae0040,48⟩,
  ⟨[16,14,11],0xc51c9,0x1120100200400801c0100000800800000000000000030000000000000000000000012700f000a30040,49⟩,
  ⟨[16,14,12],0x441ca,0x20e5008010010e400800800000000000018030060000000000000000000012700fb00ae0040,50⟩,
  ⟨[16,14,13],0x4189,0x38c710e10083800200200000000003006000000000000000000000d500930030,51⟩]
def gateData22 : Array RowGate := #[
  ⟨[16,14,14],0x2148,0x37c6f00400e00800000006000000000000000000000bf00880030,52⟩,
  ⟨[16,15,7],0x10620b,0x4008008010040040080000000000000000000000000000000000000000000000000000000000000153011100b90040,53⟩,
  ⟨[16,15,8],0x10620a,0x1ba0100200200801c0100200000001000000000000000000000000000000000000000000000000148010600ae0040,54⟩,
  ⟨[16,15,9],0xc51ca,0xdc008010020070040000000200000000000000000000000000000000000000000000013200fb00ae0040,55⟩,
  ⟨[16,15,10],0xc51c9,0x1100100200400801c0100000e00800000000000000000000000000000000000000012700f000a30040,56⟩,
  ⟨[16,15,11],0x441ca,0x200400801c0100400e00800000000000018030000000000000000000000012700fb00ae0040,57⟩,
  ⟨[16,15,12],0x4189,0x36c6d0040080100100000000000003006000000000000000000000d500930030,58⟩,
  ⟨[16,15,13],0x4188,0x6c8d81ae3586a80400e00000000006000000000000000000000ca00880030,59⟩,
  ⟨[16,15,14],0x2148,0x350698d20080080000000600c000000000000000000bf00880030,60⟩,
  ⟨[16,15,15],0x6,0x1800000000000000010,61⟩,
  ⟨[16,16,6],0x314724b,0x344020041a00100200200433c0200200400000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,62⟩,
  ⟨[16,16,7],0x10620a,0x19c0100200200801c0100200000001000000000000000000000000000000000000000000000000148010600ae0040,63⟩,
  ⟨[16,16,8],0x10620a,0x19a330020041960100380200400001002000000000000000000000000000000000000000000000148010600ae0040,64⟩,
  ⟨[16,16,9],0xc51c9,0x1100100200400801c0100000800800000000000000000000000000000000000000012700f000a30040,65⟩,
  ⟨[16,16,10],0x441ca,0x200400801c0100400e00000000000000018030000000000000000000000012700fb00ae0040,66⟩,
  ⟨[16,16,11],0x4189,0x328020040040100100000000000003006000000000000000000000d500930030,67⟩]
def gateData23 : Array RowGate := #[
  ⟨[16,16,12],0x2148,0x3240200400400000000006000000000000000000000bf00880030,68⟩,
  ⟨[16,16,13],0x2148,0x320438c70080080000000600c000000000000000000bf00880030,69⟩,
  ⟨[16,16,14],0x6,0x10,70⟩,
  ⟨[16,16,15],0x6,0x1800000000000000010,71⟩,
  ⟨[16,16,16],0x6,0x1803000000000000010,72⟩,
  ⟨[17,10,10],0x314724b,0x3180200418a0100100200401c0100200000000000006008000000000000000000000000000000000000000000000000001b00179012c00c90050,30⟩,
  ⟨[17,11,9],0x314724b,0x3100200418601c0100200001c0100200000000000008000000000000000000000000000000000000000000000000000001b00179012c00c90050,31⟩,
  ⟨[17,11,10],0x10620a,0x1840100100200e0080000000000001802000000000000000000000000000000000000000000000148010600ae0040,32⟩,
  ⟨[17,11,11],0x10620a,0x10c0100200400801c0100000000003803000000000000000000180300000000000000000000000148010600ae0040,33⟩,
  ⟨[17,12,8],0x314724b,0x1002002008010010020040080100000000000000008000000000000000000000000000000000000000000000000000001b00179012c00c90050,34⟩,
  ⟨[17,12,9],0x10620a,0x80100100200e0080000000000001000000000000000000000000000000000000000000000000148010600ae0040,35⟩,
  ⟨[17,12,10],0x10620a,0x10c010020040080080100000000003803000000000000000000180000000000000000000000000148010600ae0040,36⟩,
  ⟨[17,12,11],0x451ca,0x10020020040000000700400000000000000018030000000000000000000000013200fb00ae0040,37⟩,
  ⟨[17,12,12],0x451ca,0x214608040040080000400e00800000000000018030060000000000000000000013200fb00ae0040,38⟩,
  ⟨[17,13,8],0x10620a,0x8010010020040080000000000001000000000000000000000000000000000000000000000000148010600ae0040,39⟩,
  ⟨[17,13,9],0x10620a,0x80100200200801c0100000000003802000000000000000000000000000000000000000000000148010600ae0040,40⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,13,10],0x451ca,0x10020020040000000700000000000000000018000000000000000000000000013200fb00ae0040,41⟩,
  ⟨[17,13,11],0xc51c9,0x1802fc428040080080000000800800000000000000030000000000000000000000012700f000a30040,42⟩,
  ⟨[17,13,12],0x441ca,0x420be008008010bd00800800000000000018030060000000000000000000012700fb00ae0040,43⟩,
  ⟨[17,13,13],0x7,0x10,44⟩,
  ⟨[17,14,7],0x10620a,0x8010010020040000000000000001000000000000000000000000000000000000000000000000148010600ae0040,45⟩,
  ⟨[17,14,8],0x10620a,0x8010020020080080100000000001000000000000000000000000000000000000000000000000148010600ae0040,46⟩,
  ⟨[17,14,9],0x451ca,0x10020020040000000700000000000000000018000000000000000000000000013200fb00ae0040,47⟩,
  ⟨[17,14,10],0xc51c9,0x1782ec020040080080000000e00800000000000000030000000000000000000000012700f000a30040,48⟩,
  ⟨[17,14,11],0xc51c9,0x1742e45c0b700801c0100016c01001000000000000030060000000000000000000012700f000a30040,49⟩,
  ⟨[17,14,12],0x7,0x10,50⟩,
  ⟨[17,14,13],0x7,0x10,51⟩,
  ⟨[17,14,14],0x7,0x10,52⟩,
  ⟨[17,15,7],0x10620a,0x8010020020080080100000000001000000000000000000000000000000000000000000000000148010600ae0040,53⟩,
  ⟨[17,15,8],0x10620a,0x16a010020040080100100200000002002000000000000000000000000000000000000000000000148010600ae0040,54⟩,
  ⟨[17,15,9],0xc51c9,0x168010020040080080000000800800000000000000000000000000000000000000012700f000a30040,55⟩,
  ⟨[17,15,10],0x441ca,0x4200400e0080000400600000000000000598000000000000000000000000012700fb00ae0040,56⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,15,11],0x7,0x10,57⟩,
  ⟨[17,15,12],0x7,0x10,58⟩,
  ⟨[17,15,13],0x7,0x10,59⟩,
  ⟨[17,15,14],0x6,0x10,60⟩,
  ⟨[17,15,15],0x6,0x1800000000000000010,61⟩,
  ⟨[17,16,6],0x10620a,0x8010020020080080100000000001000000000000000000000000000000000000000000000000148010600ae0040,62⟩,
  ⟨[17,16,7],0x10620a,0x164010020040080100100200000002002000000000000000000000000000000000000000000000148010600ae0040,63⟩,
  ⟨[17,16,8],0xc51c9,0x106010020040080080100000800000000000000000000000000000000000000000012700f000a30040,64⟩,
  ⟨[17,16,9],0x441ca,0x200400e008000b100800000000000000018000000000000000000000000012700fb00ae0040,65⟩,
  ⟨[17,16,10],0x7,0x10,66⟩,
  ⟨[17,16,11],0x7,0x10,67⟩,
  ⟨[17,16,12],0x7,0x10,68⟩,
  ⟨[17,16,13],0x6,0x10,69⟩,
  ⟨[17,16,14],0x6,0x10,70⟩,
  ⟨[17,16,15],0x6,0x1800000000000000010,71⟩,
  ⟨[17,16,16],0x6,0x1803000000000000010,72⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,17,6],0x10620a,0x1602bc0200415c2b40200200400056002000000000000000000000000000000000000000000000148010600ae0040,73⟩,
  ⟨[17,17,7],0xc51c9,0x106010020ab0080080100000800000000000000000000000000000000000000000012700f000a30040,74⟩,
  ⟨[17,17,8],0xc51c9,0x1542a4020a814e0100100214c00800000000000000000000000000000000000000012700f000a30040,75⟩,
  ⟨[17,17,9],0x7,0x10,76⟩,
  ⟨[17,17,10],0x7,0x10,77⟩,
  ⟨[17,17,11],0x7,0x10,78⟩,
  ⟨[17,17,12],0x6,0x10,79⟩,
  ⟨[17,17,13],0x6,0x10,80⟩,
  ⟨[17,17,14],0x6,0x1800000000000000010,81⟩,
  ⟨[17,17,15],0x6,0x1800000000000000010,82⟩,
  ⟨[17,17,16],0x5,0x3000000000000010,83⟩,
  ⟨[17,17,17],0x5,0x3000000000000010,84⟩,
  ⟨[18,10,10],0x10620a,0x80080100200e0080000000000001802000000000000000000000000000000000000000000000148010600ae0040,30⟩,
  ⟨[18,11,9],0x10620a,0x8008010000060080000000000000000000000000000000000000000000000000000000000000148010600ae0040,31⟩,
  ⟨[18,11,10],0x10620a,0x14a0100100200801c0100000000003803000000000000000000000000000000000000000000000148010600ae0040,32⟩,
  ⟨[18,11,11],0x8,0x10,33⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,12,8],0x10620a,0x80080100200e0080000000000000000000000000000000000000000000000000000000000000148010600ae0040,34⟩,
  ⟨[18,12,9],0x10620a,0x80100100200801c0100000000001000000000000000000000000000000000000000000000000148010600ae0040,35⟩,
  ⟨[18,12,10],0x8,0x10,36⟩,
  ⟨[18,12,11],0x8,0x10,37⟩,
  ⟨[18,12,12],0x7,0x10,38⟩,
  ⟨[18,13,8],0x10620a,0x8010010020080080100000000001000000000000000000000000000000000000000000000000148010600ae0040,39⟩,
  ⟨[18,13,9],0x8,0x10,40⟩,
  ⟨[18,13,10],0x8,0x10,41⟩,
  ⟨[18,13,11],0x7,0x10,42⟩,
  ⟨[18,13,12],0x7,0x10,43⟩,
  ⟨[18,13,13],0x7,0x10,44⟩,
  ⟨[18,14,7],0x10620a,0x8010010020080000000000000001000000000000000000000000000000000000000000000000148010600ae0040,45⟩,
  ⟨[18,14,8],0x8,0x10,46⟩,
  ⟨[18,14,9],0x8,0x10,47⟩,
  ⟨[18,14,10],0x7,0x10,48⟩,
  ⟨[18,14,11],0x7,0x10,49⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,14,12],0x7,0x10,50⟩,
  ⟨[18,14,13],0x7,0xc00000000000000000010,51⟩,
  ⟨[18,14,14],0x6,0x10,52⟩,
  ⟨[18,15,7],0x8,0x10,53⟩,
  ⟨[18,15,8],0x8,0x10,54⟩,
  ⟨[18,15,9],0x7,0x10,55⟩,
  ⟨[18,15,10],0x7,0x10,56⟩,
  ⟨[18,15,11],0x7,0x10,57⟩,
  ⟨[18,15,12],0x7,0x10,58⟩,
  ⟨[18,15,13],0x6,0x10,59⟩,
  ⟨[18,15,14],0x6,0x10,60⟩,
  ⟨[18,15,15],0x6,0x1800000000000000010,61⟩,
  ⟨[18,16,6],0x8,0x10,62⟩,
  ⟨[18,16,7],0x8,0x10,63⟩,
  ⟨[18,16,8],0x7,0x10,64⟩,
  ⟨[18,16,9],0x7,0x10,65⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,16,10],0x7,0x10,66⟩,
  ⟨[18,16,11],0x7,0x10,67⟩,
  ⟨[18,16,12],0x6,0x10,68⟩,
  ⟨[18,16,13],0x6,0x10,69⟩,
  ⟨[18,16,14],0x6,0x10,70⟩,
  ⟨[18,16,15],0x6,0x1800000000000000010,71⟩,
  ⟨[18,16,16],0x5,0x3000000000000010,72⟩,
  ⟨[18,17,6],0x8,0x10,73⟩,
  ⟨[18,17,7],0x7,0x10,74⟩,
  ⟨[18,17,8],0x7,0x10,75⟩,
  ⟨[18,17,9],0x7,0x10,76⟩,
  ⟨[18,17,10],0x7,0x10,77⟩,
  ⟨[18,17,11],0x6,0x10,78⟩,
  ⟨[18,17,12],0x6,0x10,79⟩,
  ⟨[18,17,13],0x6,0x10,80⟩,
  ⟨[18,17,14],0x6,0x1800000000000000010,81⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,17,15],0x5,0x10,82⟩,
  ⟨[18,17,16],0x5,0x3000000000000010,83⟩,
  ⟨[18,17,17],0x5,0x3000000000000010,84⟩,
  ⟨[18,18,6],0x7,0x10,85⟩,
  ⟨[18,18,7],0x7,0x10,86⟩,
  ⟨[18,18,8],0x7,0x10,87⟩,
  ⟨[18,18,9],0x7,0x10,88⟩,
  ⟨[18,18,10],0x6,0x10,89⟩,
  ⟨[18,18,11],0x6,0x10,90⟩,
  ⟨[18,18,12],0x6,0x10,91⟩,
  ⟨[18,18,13],0x6,0x1800000000000000010,92⟩,
  ⟨[18,18,14],0x5,0x10,93⟩,
  ⟨[18,18,15],0x5,0x3000000000000010,94⟩,
  ⟨[18,18,16],0x5,0x3000000000000010,95⟩,
  ⟨[18,18,17],0x5,0x3006000000000010,96⟩,
  ⟨[18,18,18],0x5,0x3000000000000010,97⟩]
def gateData31 : Array RowGate := #[
  ⟨[19,10,10],0x8,0x10,30⟩,
  ⟨[19,11,9],0x8,0x10,31⟩,
  ⟨[19,11,10],0x8,0x10,32⟩,
  ⟨[19,11,11],0x8,0x10,33⟩,
  ⟨[19,12,8],0x8,0x10,34⟩,
  ⟨[19,12,9],0x8,0x10,35⟩,
  ⟨[19,12,10],0x8,0x10,36⟩,
  ⟨[19,12,11],0x7,0x10,37⟩,
  ⟨[19,12,12],0x7,0x10,38⟩,
  ⟨[19,13,8],0x8,0x10,39⟩,
  ⟨[19,13,9],0x8,0x10,40⟩,
  ⟨[19,13,10],0x7,0x10,41⟩,
  ⟨[19,13,11],0x7,0x10,42⟩,
  ⟨[19,13,12],0x7,0x10,43⟩,
  ⟨[19,13,13],0x7,0x10,44⟩,
  ⟨[19,14,7],0x8,0x10,45⟩]
def gateData32 : Array RowGate := #[
  ⟨[19,14,8],0x8,0x10,46⟩,
  ⟨[19,14,9],0x7,0x10,47⟩,
  ⟨[19,14,10],0x7,0x10,48⟩,
  ⟨[19,14,11],0x7,0x10,49⟩,
  ⟨[19,14,12],0x7,0x10,50⟩,
  ⟨[19,14,13],0x6,0x10,51⟩,
  ⟨[19,14,14],0x6,0x10,52⟩,
  ⟨[19,15,7],0x8,0x10,53⟩,
  ⟨[19,15,8],0x7,0x10,54⟩,
  ⟨[19,15,9],0x7,0x10,55⟩,
  ⟨[19,15,10],0x7,0x10,56⟩,
  ⟨[19,15,11],0x7,0x10,57⟩,
  ⟨[19,15,12],0x6,0x10,58⟩,
  ⟨[19,15,13],0x6,0x10,59⟩,
  ⟨[19,15,14],0x6,0x1800000000000000010,60⟩,
  ⟨[19,15,15],0x6,0x1800000000000000010,61⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,16,6],0x8,0x10,62⟩,
  ⟨[19,16,7],0x7,0x10,63⟩,
  ⟨[19,16,8],0x7,0x10,64⟩,
  ⟨[19,16,9],0x7,0x10,65⟩,
  ⟨[19,16,10],0x7,0x10,66⟩,
  ⟨[19,16,11],0x6,0x10,67⟩,
  ⟨[19,16,12],0x6,0x10,68⟩,
  ⟨[19,16,13],0x6,0x1800000000000000010,69⟩,
  ⟨[19,16,14],0x6,0x10,70⟩,
  ⟨[19,16,15],0x5,0x10,71⟩,
  ⟨[19,16,16],0x5,0x3000000000000010,72⟩,
  ⟨[19,17,6],0x7,0x10,73⟩,
  ⟨[19,17,7],0x7,0x10,74⟩,
  ⟨[19,17,8],0x7,0x10,75⟩,
  ⟨[19,17,9],0x7,0x10,76⟩,
  ⟨[19,17,10],0x6,0x10,77⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,17,11],0x6,0x10,78⟩,
  ⟨[19,17,12],0x6,0x10,79⟩,
  ⟨[19,17,13],0x6,0x10,80⟩,
  ⟨[19,17,14],0x5,0x10,81⟩,
  ⟨[19,17,15],0x5,0x10,82⟩,
  ⟨[19,17,16],0x5,0x3000000000000010,83⟩,
  ⟨[19,17,17],0x5,0x3000000000000010,84⟩,
  ⟨[19,18,6],0x7,0x10,85⟩,
  ⟨[19,18,7],0x7,0x10,86⟩,
  ⟨[19,18,8],0x7,0x10,87⟩,
  ⟨[19,18,9],0x6,0x10,88⟩,
  ⟨[19,18,10],0x6,0x10,89⟩,
  ⟨[19,18,11],0x6,0x10,90⟩,
  ⟨[19,18,12],0x6,0x10,91⟩,
  ⟨[19,18,13],0x5,0x10,92⟩,
  ⟨[19,18,14],0x5,0x10,93⟩]
def gateData35 : Array RowGate := #[
  ⟨[19,18,15],0x5,0x3000000000000010,94⟩,
  ⟨[19,18,16],0x5,0x3000000000000010,95⟩,
  ⟨[19,18,17],0x5,0x3006000000000010,96⟩,
  ⟨[19,18,18],0x4,0x6000000000010,97⟩,
  ⟨[19,19,5],0x7,0x10,98⟩,
  ⟨[19,19,6],0x7,0x10,99⟩,
  ⟨[19,19,7],0x7,0x10,100⟩,
  ⟨[19,19,8],0x6,0x10,101⟩,
  ⟨[19,19,9],0x6,0x10,102⟩,
  ⟨[19,19,10],0x6,0x10,103⟩,
  ⟨[19,19,11],0x6,0x10,104⟩,
  ⟨[19,19,12],0x5,0x10,105⟩,
  ⟨[19,19,13],0x5,0x10,106⟩,
  ⟨[19,19,14],0x5,0x10,107⟩,
  ⟨[19,19,15],0x5,0x3000000000000010,108⟩,
  ⟨[19,19,16],0x5,0x3000000000000010,109⟩]
def gateData36 : Array RowGate := #[
  ⟨[19,19,17],0x4,0x6000000000010,110⟩,
  ⟨[20,10,10],0x8,0x10,30⟩,
  ⟨[20,11,9],0x8,0x10,31⟩,
  ⟨[20,11,10],0x8,0x10,32⟩,
  ⟨[20,11,11],0x7,0x10,33⟩,
  ⟨[20,12,8],0x8,0x10,34⟩,
  ⟨[20,12,9],0x8,0x10,35⟩,
  ⟨[20,12,10],0x7,0x10,36⟩,
  ⟨[20,12,11],0x7,0x10,37⟩,
  ⟨[20,12,12],0x7,0x10,38⟩,
  ⟨[20,13,8],0x8,0x10,39⟩,
  ⟨[20,13,9],0x7,0x10,40⟩,
  ⟨[20,13,10],0x7,0x10,41⟩,
  ⟨[20,13,11],0x7,0x10,42⟩,
  ⟨[20,13,12],0x7,0x10,43⟩,
  ⟨[20,13,13],0x6,0x10,44⟩]
def gateData37 : Array RowGate := #[
  ⟨[20,14,7],0x8,0x10,45⟩,
  ⟨[20,14,8],0x7,0x10,46⟩,
  ⟨[20,14,9],0x7,0x10,47⟩,
  ⟨[20,14,10],0x7,0x10,48⟩,
  ⟨[20,14,11],0x7,0x10,49⟩,
  ⟨[20,14,12],0x6,0x10,50⟩,
  ⟨[20,14,13],0x6,0x10,51⟩,
  ⟨[20,14,14],0x6,0x10,52⟩,
  ⟨[20,15,7],0x7,0x10,53⟩,
  ⟨[20,15,8],0x7,0x10,54⟩,
  ⟨[20,15,9],0x7,0x10,55⟩,
  ⟨[20,15,10],0x7,0x10,56⟩,
  ⟨[20,15,11],0x6,0x10,57⟩,
  ⟨[20,15,12],0x6,0x10,58⟩,
  ⟨[20,15,13],0x6,0x10,59⟩,
  ⟨[20,15,14],0x6,0x1800000000000000010,60⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,15,15],0x5,0x10,61⟩,
  ⟨[20,16,6],0x7,0x10,62⟩,
  ⟨[20,16,7],0x7,0x10,63⟩,
  ⟨[20,16,8],0x7,0x10,64⟩,
  ⟨[20,16,9],0x7,0x10,65⟩,
  ⟨[20,16,10],0x6,0x10,66⟩,
  ⟨[20,16,11],0x6,0x10,67⟩,
  ⟨[20,16,12],0x6,0x10,68⟩,
  ⟨[20,16,13],0x6,0x1800000000000000010,69⟩,
  ⟨[20,16,14],0x5,0x10,70⟩,
  ⟨[20,16,15],0x5,0x3000000000000010,71⟩,
  ⟨[20,16,16],0x5,0x3000000000000010,72⟩,
  ⟨[20,17,6],0x7,0x10,73⟩,
  ⟨[20,17,7],0x7,0x10,74⟩,
  ⟨[20,17,8],0x7,0x10,75⟩,
  ⟨[20,17,9],0x6,0x10,76⟩]
def gateData39 : Array RowGate := #[
  ⟨[20,17,10],0x6,0x10,77⟩,
  ⟨[20,17,11],0x6,0x10,78⟩,
  ⟨[20,17,12],0x6,0x10,79⟩,
  ⟨[20,17,13],0x5,0x10,80⟩,
  ⟨[20,17,14],0x5,0x10,81⟩,
  ⟨[20,17,15],0x5,0x10,82⟩,
  ⟨[20,17,16],0x5,0x3000000000000010,83⟩,
  ⟨[20,18,6],0x7,0x10,85⟩,
  ⟨[20,18,7],0x7,0x10,86⟩,
  ⟨[20,18,8],0x6,0x10,87⟩,
  ⟨[20,18,9],0x6,0x10,88⟩,
  ⟨[20,18,10],0x6,0x10,89⟩,
  ⟨[20,18,11],0x6,0x10,90⟩,
  ⟨[20,18,12],0x5,0x10,91⟩,
  ⟨[20,18,13],0x5,0x10,92⟩,
  ⟨[20,18,14],0x5,0x10,93⟩]
def gateData40 : Array RowGate := #[
  ⟨[20,18,15],0x5,0x3000000000000010,94⟩,
  ⟨[20,19,5],0x7,0x10,98⟩,
  ⟨[20,19,6],0x7,0x10,99⟩,
  ⟨[20,19,7],0x6,0x10,100⟩,
  ⟨[20,19,8],0x6,0x10,101⟩,
  ⟨[20,19,9],0x6,0x10,102⟩,
  ⟨[20,19,10],0x6,0x10,103⟩,
  ⟨[20,19,11],0x5,0x10,104⟩,
  ⟨[20,19,12],0x5,0x10,105⟩,
  ⟨[20,19,13],0x5,0x10,106⟩,
  ⟨[20,19,14],0x5,0x10,107⟩,
  ⟨[20,20,5],0x7,0x10,113⟩,
  ⟨[20,20,6],0x6,0x10,114⟩,
  ⟨[20,20,7],0x6,0x10,115⟩,
  ⟨[20,20,8],0x6,0x10,116⟩,
  ⟨[20,20,9],0x6,0x10,117⟩]
def gateData41 : Array RowGate := #[
  ⟨[20,20,10],0x5,0x10,118⟩,
  ⟨[20,20,11],0x5,0x10,119⟩,
  ⟨[20,20,12],0x5,0x10,120⟩,
  ⟨[20,20,13],0x5,0x10,121⟩,
  ⟨[21,10,10],0x8,0x10,30⟩,
  ⟨[21,11,9],0x8,0x10,31⟩,
  ⟨[21,11,10],0x7,0x10,32⟩,
  ⟨[21,11,11],0x7,0x10,33⟩,
  ⟨[21,12,8],0x8,0x10,34⟩,
  ⟨[21,12,9],0x7,0x10,35⟩,
  ⟨[21,12,10],0x7,0x10,36⟩,
  ⟨[21,12,11],0x7,0x10,37⟩,
  ⟨[21,12,12],0x7,0x10,38⟩,
  ⟨[21,13,8],0x7,0x10,39⟩,
  ⟨[21,13,9],0x7,0x10,40⟩,
  ⟨[21,13,10],0x7,0x10,41⟩]
def gateData42 : Array RowGate := #[
  ⟨[21,13,11],0x7,0x10,42⟩,
  ⟨[21,13,12],0x6,0x10,43⟩,
  ⟨[21,13,13],0x6,0x10,44⟩,
  ⟨[21,14,7],0x7,0x10,45⟩,
  ⟨[21,14,8],0x7,0x10,46⟩,
  ⟨[21,14,9],0x7,0x10,47⟩,
  ⟨[21,14,10],0x7,0x10,48⟩,
  ⟨[21,14,11],0x6,0x10,49⟩,
  ⟨[21,14,12],0x6,0x10,50⟩,
  ⟨[21,14,13],0x6,0x10,51⟩,
  ⟨[21,14,14],0x6,0x10,52⟩,
  ⟨[21,15,7],0x7,0x10,53⟩,
  ⟨[21,15,8],0x7,0x10,54⟩,
  ⟨[21,15,9],0x7,0x10,55⟩,
  ⟨[21,15,10],0x6,0x10,56⟩,
  ⟨[21,15,11],0x6,0x10,57⟩]
def gateData43 : Array RowGate := #[
  ⟨[21,15,12],0x6,0x10,58⟩,
  ⟨[21,15,13],0x6,0x10,59⟩,
  ⟨[21,15,14],0x5,0x10,60⟩,
  ⟨[21,15,15],0x5,0x10,61⟩,
  ⟨[21,16,6],0x7,0x10,62⟩,
  ⟨[21,16,7],0x7,0x10,63⟩,
  ⟨[21,16,8],0x7,0x10,64⟩,
  ⟨[21,16,9],0x6,0x10,65⟩,
  ⟨[21,16,10],0x6,0x10,66⟩,
  ⟨[21,16,11],0x6,0x10,67⟩,
  ⟨[21,16,12],0x6,0x10,68⟩,
  ⟨[21,16,13],0x5,0x10,69⟩,
  ⟨[21,16,14],0x5,0x10,70⟩,
  ⟨[21,17,6],0x7,0x10,73⟩,
  ⟨[21,17,7],0x7,0x10,74⟩,
  ⟨[21,17,8],0x6,0x10,75⟩]
def gateData44 : Array RowGate := #[
  ⟨[21,17,9],0x6,0x10,76⟩,
  ⟨[21,17,10],0x6,0x10,77⟩,
  ⟨[21,17,11],0x6,0x10,78⟩,
  ⟨[21,17,12],0x5,0x10,79⟩,
  ⟨[21,17,13],0x5,0x10,80⟩,
  ⟨[21,18,6],0x7,0x10,85⟩,
  ⟨[21,18,7],0x6,0x10,86⟩,
  ⟨[21,18,8],0x6,0x10,87⟩,
  ⟨[21,18,9],0x6,0x10,88⟩,
  ⟨[21,18,10],0x6,0x10,89⟩,
  ⟨[21,18,11],0x5,0x10,90⟩,
  ⟨[21,18,12],0x5,0x10,91⟩,
  ⟨[21,19,5],0x7,0x10,98⟩,
  ⟨[21,19,6],0x6,0x10,99⟩,
  ⟨[21,19,7],0x6,0x10,100⟩,
  ⟨[21,19,8],0x6,0x10,101⟩]
def gateData45 : Array RowGate := #[
  ⟨[21,19,9],0x6,0x10,102⟩,
  ⟨[21,19,10],0x5,0x10,103⟩,
  ⟨[21,19,11],0x5,0x10,104⟩,
  ⟨[21,20,5],0x6,0x10,113⟩,
  ⟨[21,20,6],0x6,0x10,114⟩,
  ⟨[21,20,7],0x6,0x10,115⟩,
  ⟨[21,20,8],0x6,0x10,116⟩,
  ⟨[21,20,9],0x5,0x10,117⟩,
  ⟨[21,20,10],0x5,0x10,118⟩,
  ⟨[21,21,5],0x6,0x10,129⟩,
  ⟨[21,21,6],0x6,0x10,130⟩,
  ⟨[21,21,7],0x6,0x10,131⟩,
  ⟨[21,21,8],0x5,0x10,132⟩,
  ⟨[21,21,9],0x5,0x10,133⟩,
  ⟨[22,10,10],0x7,0x10,30⟩,
  ⟨[22,11,9],0x7,0x10,31⟩]
def gateData46 : Array RowGate := #[
  ⟨[22,11,10],0x7,0x10,32⟩,
  ⟨[22,11,11],0x7,0x10,33⟩,
  ⟨[22,12,8],0x7,0x10,34⟩,
  ⟨[22,12,9],0x7,0x10,35⟩,
  ⟨[22,12,10],0x7,0x10,36⟩,
  ⟨[22,12,11],0x7,0x10,37⟩,
  ⟨[22,12,12],0x6,0x10,38⟩,
  ⟨[22,13,8],0x7,0x10,39⟩,
  ⟨[22,13,9],0x7,0x10,40⟩,
  ⟨[22,13,10],0x7,0x10,41⟩,
  ⟨[22,13,11],0x6,0x10,42⟩,
  ⟨[22,13,12],0x6,0x10,43⟩,
  ⟨[22,13,13],0x6,0x10,44⟩,
  ⟨[22,14,7],0x7,0x10,45⟩,
  ⟨[22,14,8],0x7,0x10,46⟩,
  ⟨[22,14,9],0x7,0x10,47⟩]
def gateData47 : Array RowGate := #[
  ⟨[22,14,10],0x6,0x10,48⟩,
  ⟨[22,14,11],0x6,0x10,49⟩,
  ⟨[22,14,12],0x6,0x10,50⟩,
  ⟨[22,14,13],0x6,0x10,51⟩,
  ⟨[22,15,7],0x7,0x10,53⟩,
  ⟨[22,15,8],0x7,0x10,54⟩,
  ⟨[22,15,9],0x6,0x10,55⟩,
  ⟨[22,15,10],0x6,0x10,56⟩,
  ⟨[22,15,11],0x6,0x10,57⟩,
  ⟨[22,15,12],0x6,0x10,58⟩,
  ⟨[22,16,6],0x7,0x10,62⟩,
  ⟨[22,16,7],0x7,0x10,63⟩,
  ⟨[22,16,8],0x6,0x10,64⟩,
  ⟨[22,16,9],0x6,0x10,65⟩,
  ⟨[22,16,10],0x6,0x10,66⟩,
  ⟨[22,16,11],0x6,0x10,67⟩]
def gateData48 : Array RowGate := #[
  ⟨[22,17,6],0x7,0x10,73⟩,
  ⟨[22,17,7],0x6,0x10,74⟩,
  ⟨[22,17,8],0x6,0x10,75⟩,
  ⟨[22,17,9],0x6,0x10,76⟩,
  ⟨[22,17,10],0x6,0x10,77⟩,
  ⟨[22,18,6],0x6,0x10,85⟩,
  ⟨[22,18,7],0x6,0x10,86⟩,
  ⟨[22,18,8],0x6,0x10,87⟩,
  ⟨[22,18,9],0x6,0x10,88⟩,
  ⟨[22,19,5],0x6,0x10,98⟩,
  ⟨[22,19,6],0x6,0x10,99⟩,
  ⟨[22,19,7],0x6,0x10,100⟩,
  ⟨[22,19,8],0x6,0x10,101⟩,
  ⟨[22,20,5],0x6,0x10,113⟩,
  ⟨[22,20,6],0x6,0x10,114⟩,
  ⟨[22,20,7],0x6,0x10,115⟩]
def gateData49 : Array RowGate := #[
  ⟨[22,21,5],0x6,0x10,129⟩,
  ⟨[22,21,6],0x6,0x10,130⟩,
  ⟨[22,22,5],0x6,0x10,146⟩,
  ⟨[23,10,10],0x7,0x10,30⟩,
  ⟨[23,11,9],0x7,0x10,31⟩,
  ⟨[23,11,10],0x7,0x10,32⟩,
  ⟨[23,11,11],0x7,0x10,33⟩,
  ⟨[23,12,8],0x7,0x10,34⟩,
  ⟨[23,12,9],0x7,0x10,35⟩,
  ⟨[23,12,10],0x7,0x10,36⟩,
  ⟨[23,12,11],0x6,0x10,37⟩,
  ⟨[23,12,12],0x6,0x10,38⟩,
  ⟨[23,13,8],0x7,0x10,39⟩,
  ⟨[23,13,9],0x7,0x10,40⟩,
  ⟨[23,13,10],0x6,0x10,41⟩,
  ⟨[23,13,11],0x6,0x10,42⟩]
def gateData50 : Array RowGate := #[
  ⟨[23,14,7],0x7,0x10,45⟩,
  ⟨[23,14,8],0x7,0x10,46⟩,
  ⟨[23,14,9],0x6,0x10,47⟩,
  ⟨[23,14,10],0x6,0x10,48⟩,
  ⟨[23,15,7],0x7,0x10,53⟩,
  ⟨[23,15,8],0x6,0x10,54⟩,
  ⟨[23,15,9],0x6,0x10,55⟩,
  ⟨[23,16,6],0x7,0x10,62⟩,
  ⟨[23,16,7],0x6,0x10,63⟩,
  ⟨[23,16,8],0x6,0x10,64⟩,
  ⟨[23,17,6],0x6,0x10,73⟩,
  ⟨[23,17,7],0x6,0x10,74⟩,
  ⟨[23,18,6],0x6,0x10,85⟩,
  ⟨[23,19,5],0x6,0x10,98⟩,
  ⟨[24,10,10],0x7,0x10,30⟩,
  ⟨[24,11,9],0x7,0x10,31⟩]
def gateData51 : Array RowGate := #[
  ⟨[24,11,10],0x7,0x10,32⟩,
  ⟨[24,12,8],0x7,0x10,34⟩,
  ⟨[24,12,9],0x7,0x10,35⟩,
  ⟨[24,13,8],0x7,0x10,39⟩,
  ⟨[24,14,7],0x7,0x10,45⟩,
  ⟨[10,10,10,10],0xc520b,0x8c08010046040080100202081182604c098130260200140080100200400801002004008010148011100b90040,246⟩,
  ⟨[11,10,10,10],0x8520a,0x27024190080100200485202304c04008010020040028010020040080100200400801013d010600ae0040,246⟩,
  ⟨[11,11,10,10],0x441ca,0x90230200400802304c09808010020040008050020040080100200400801012700fb00ae0040,247⟩,
  ⟨[11,11,11,9],0x441ca,0x90230200400802304c09808010020040008050020040080100200400801012700fb00ae0040,248⟩,
  ⟨[11,11,11,10],0x41c9,0x460400801010408c1302602004008001002004008010020040080100e000930030,249⟩,
  ⟨[11,11,11,11],0x3189,0x1181002008c1302604c04008005002004008010020040080100d500930030,250⟩,
  ⟨[12,10,10,10],0x441ca,0xf8270240480906404e04008010020048028010020040080100200400801012700fb00ae0040,246⟩,
  ⟨[12,11,10,10],0x31c9,0x480901204608c0801002004008005002004008010020040080100e000930030,247⟩,
  ⟨[12,11,11,9],0x31c9,0x480901204608c0801002004008005002004008010020040080100e000930030,248⟩,
  ⟨[12,11,11,10],0x3189,0x1381202408c0801002004008050002004008010020040080100d500930030,249⟩,
  ⟨[12,11,11,11],0x2189,0x1202408c118100200400800500a004008010020040080100d500930030,250⟩]
def gateData52 : Array RowGate := #[
  ⟨[12,12,10,10],0x3189,0x1381202408c0801002004008005002004008010020040080100d500930030,251⟩,
  ⟨[12,12,11,9],0x3189,0x1381202408c0801002004008005002004008010020040080100d500930030,252⟩,
  ⟨[12,12,11,10],0x2189,0x1202408c118100200400805000a004008010020040080100d500930030,253⟩,
  ⟨[12,12,11,11],0x2148,0x40090230200400801000a014008010020040080100bf00880030,254⟩,
  ⟨[12,12,12,8],0x31c9,0x480901204608c0801002004008005002004008010020040080100e000930030,255⟩,
  ⟨[12,12,12,9],0x3189,0x801202408c118100200400800500a004008010020040080100d500930030,256⟩,
  ⟨[12,12,12,10],0x2148,0x40090230200400801000a014008010020040080100bf00880030,257⟩,
  ⟨[12,12,12,11],0x2148,0x400802304c0400801000a014008010020040080100bf00880030,258⟩,
  ⟨[12,12,12,12],0x1107,0x2008c13010020014028010020040080100a9007d0030,259⟩,
  ⟨[13,10,10,10],0x3189,0x2a81f03e09c080120240480900100a004008010020040080100d500930030,246⟩,
  ⟨[13,11,10,10],0x3189,0x901f03e09c0801002404809005002004008010020040080100d500930030,247⟩,
  ⟨[13,11,11,9],0x3189,0x901f03e09c0801002404809005002004008010020040080100d500930030,248⟩,
  ⟨[13,11,11,10],0x2149,0x2407c08010020048090a3002004008010020040080100ca00930030,249⟩,
  ⟨[13,11,11,11],0x2148,0x48090270200400801200a004008010020040080100bf00880030,250⟩,
  ⟨[13,12,10,10],0x2149,0x2407c0801002004809005002004008010020040080100ca00930030,251⟩,
  ⟨[13,12,11,9],0x3189,0x5101203e1900801002004809005002004008010020040080100d500930030,252⟩]
def gateData53 : Array RowGate := #[
  ⟨[13,12,11,10],0x2148,0x48090270200400801200a004008010020040080100bf00880030,253⟩,
  ⟨[13,12,11,11],0x2148,0x9c090230200400801000a014008010020040080100bf00880030,254⟩,
  ⟨[13,12,12,8],0x3189,0x901203e09c0801002004809005002004008010020040080100d500930030,255⟩,
  ⟨[13,12,12,9],0x2148,0x48090270200400801200a004008010020040080100bf00880030,256⟩,
  ⟨[13,12,12,10],0x2148,0x9c090230200400801000a014008010020040080100bf00880030,257⟩,
  ⟨[13,12,12,11],0x1107,0x2408c08010020014008010020040080100a9007d0030,258⟩,
  ⟨[13,12,12,12],0x107,0x8c080100200140280100200400801006d0020,259⟩,
  ⟨[13,13,10,10],0x2148,0x48090270200400801200a004008010020040080100bf00880030,260⟩,
  ⟨[13,13,11,9],0x3148,0x4e048090270200400801200a004008010020040080100bf00880030,261⟩,
  ⟨[13,13,11,10],0x2148,0x9c09023020040080100a0004008010020040080100bf00880030,262⟩,
  ⟨[13,13,11,11],0x1107,0x2408c08010020014028010020040080100a9007d0030,263⟩,
  ⟨[13,13,12,8],0x3148,0x4e048090270200400801200a004008010020040080100bf00880030,264⟩,
  ⟨[13,13,12,9],0x2148,0x48090230200400801000a004008010020040080100bf00880030,265⟩,
  ⟨[13,13,12,10],0x1107,0x2408c08010020014008010020040080100a9007d0030,266⟩,
  ⟨[13,13,12,11],0x1107,0x2408c08010020014008010020040080100a9007d0030,267⟩,
  ⟨[13,13,12,12],0x5,0x1002004008010010,268⟩]
def gateData54 : Array RowGate := #[
  ⟨[13,13,13,8],0x2148,0x48090230200400801000a004008010020040080100bf00880030,269⟩,
  ⟨[13,13,13,9],0x1107,0x2404008010020014008010020040080100a9007d0030,270⟩,
  ⟨[13,13,13,10],0x1107,0x2408c08010020014008010020040080100a9007d0030,271⟩,
  ⟨[13,13,13,11],0x107,0x8c080100200140280100200400801006d0020,272⟩,
  ⟨[13,13,13,12],0xc7,0x118100200140280500200400801006d0020,273⟩,
  ⟨[13,13,13,13],0xc6,0x23020040028050020040080100620020,274⟩,
  ⟨[14,10,10,10],0x2149,0xb4168090120240480f80500a004008010020040080100ca00930030,246⟩,
  ⟨[14,11,10,10],0x2149,0x3e168138120240480905000a004008010020040080100ca00930030,247⟩,
  ⟨[14,11,11,9],0x2149,0x3e168138120240480905000a004008010020040080100ca00930030,248⟩,
  ⟨[14,11,11,10],0x2148,0x1540f827024048090120a0014008010020040080100bf00880030,249⟩,
  ⟨[14,11,11,11],0x1108,0x1f04e0480901200a014008010020040080100b400880030,250⟩,
  ⟨[14,12,10,10],0x2148,0x1540f8270240480901200a014008010020040080100bf00880030,251⟩,
  ⟨[14,12,11,9],0x2148,0x7c0f8270240480901200a004008010020040080100bf00880030,252⟩,
  ⟨[14,12,11,10],0x1108,0x1f04e0480901200a014008010020040080100b400880030,253⟩,
  ⟨[14,12,11,11],0x1107,0x3e04009012024014028010020040080100a9007d0030,254⟩,
  ⟨[14,12,12,8],0x2148,0x7c0f8270240480901200a004008010020040080100bf00880030,255⟩]
def gateData55 : Array RowGate := #[
  ⟨[14,12,12,9],0x1108,0x1f0240480901200a014008010020040080100b400880030,256⟩,
  ⟨[14,12,12,10],0x1107,0x3e04009012024014028010020040080100a9007d0030,257⟩,
  ⟨[14,12,12,11],0x107,0x9c080120240140080100200400801006d0020,258⟩,
  ⟨[14,12,12,12],0xc7,0x80100240140280100200400801006d0020,259⟩,
  ⟨[14,13,10,10],0x1108,0x1f0240480901200a014008010020040080100b400880030,260⟩,
  ⟨[14,13,11,9],0x2148,0x1540f8270240480901200a014008010020040080100bf00880030,261⟩,
  ⟨[14,13,11,10],0x1107,0x3e04009012024004008010020040080100a9007d0030,262⟩,
  ⟨[14,13,11,11],0x107,0x9c080120240140280100200400801006d0020,263⟩,
  ⟨[14,13,12,8],0x2148,0x7c0f8270240480901200a014008010020040080100bf00880030,264⟩,
  ⟨[14,13,12,9],0x1107,0x3e04009012024004008010020040080100a9007d0030,265⟩,
  ⟨[14,13,12,10],0x107,0x9c080120240140080100200400801006d0020,266⟩,
  ⟨[14,13,12,11],0x1107,0x2419008010024014008010020040080100a9007d0030,267⟩,
  ⟨[14,13,12,12],0x5,0x1002004008010010,268⟩,
  ⟨[14,13,13,8],0x1107,0x3e04009012024004008010020040080100a9007d0030,269⟩,
  ⟨[14,13,13,9],0x107,0x40080120240140080100200400801006d0020,270⟩,
  ⟨[14,13,13,10],0x1107,0x2419008010024014008010020040080100a9007d0030,271⟩]
def gateData56 : Array RowGate := #[
  ⟨[14,13,13,11],0x107,0x8c080100200140280100200400801006d0020,272⟩,
  ⟨[14,13,13,12],0x5,0x5002004008010010,273⟩,
  ⟨[14,13,13,13],0xc6,0x23020040028050020040080100620020,274⟩,
  ⟨[14,14,10,10],0x1107,0x3e04009012024004008010020040080100a9007d0030,275⟩,
  ⟨[14,14,11,9],0x1107,0x3e04009012024004008010020040080100a9007d0030,276⟩,
  ⟨[14,14,11,10],0x107,0x9c080120240140080100200400801006d0020,277⟩,
  ⟨[14,14,11,11],0x1107,0x2409c08010024014028010020040080100a9007d0030,278⟩,
  ⟨[14,14,12,8],0x1107,0x3e04009012024004008010020040080100a9007d0030,279⟩,
  ⟨[14,14,12,9],0x107,0x40080120240140080100200400801006d0020,280⟩,
  ⟨[14,14,12,10],0x1107,0x2419008010024014028010020040080100a9007d0030,281⟩,
  ⟨[14,14,12,11],0x107,0x8c080100200140280100200400801006d0020,282⟩,
  ⟨[14,14,12,12],0x5,0x5002004008010010,283⟩,
  ⟨[14,14,13,8],0x1107,0x3e04008012024004008010020040080100a9007d0030,284⟩,
  ⟨[14,14,13,9],0x1107,0x2409c08010024014008010020040080100a9007d0030,285⟩,
  ⟨[14,14,13,10],0x107,0x8c080100201400280100200400801006d0020,286⟩,
  ⟨[14,14,13,11],0x5,0x1002004008010010,287⟩]
def gateData57 : Array RowGate := #[
  ⟨[14,14,13,12],0x5,0x5002004008010010,288⟩,
  ⟨[14,14,13,13],0x85,0x8c080050020040080100570020,289⟩,
  ⟨[14,14,14,7],0x1107,0x3e04008012024004008010020040080100a9007d0030,290⟩,
  ⟨[14,14,14,8],0x1107,0x2409c08010024014008010020040080100a9007d0030,291⟩,
  ⟨[14,14,14,9],0x107,0x8c080100200140280100200400801006d0020,292⟩,
  ⟨[14,14,14,10],0x5,0x5002004008010010,293⟩,
  ⟨[14,14,14,11],0x5,0x5002004008010010,294⟩,
  ⟨[14,14,14,12],0x5,0x500a004008010010,295⟩,
  ⟨[14,14,14,13],0x45,0x800500a0040080100570020,296⟩,
  ⟨[14,14,14,14],0x4,0xa004008010010,297⟩,
  ⟨[15,10,10,10],0x2148,0x1685081203e07c0f81f00a004008010020040080100bf00880030,246⟩,
  ⟨[15,11,10,10],0x148,0x5502407c0f81f00a004008010020040080100780020,247⟩,
  ⟨[15,11,11,9],0x148,0x5502407c0f81f00a004008010020040080100780020,248⟩,
  ⟨[15,11,11,10],0x108,0x240480f81f0a0014008010020040080100780020,249⟩,
  ⟨[15,11,11,11],0x108,0xaa0480901f00a014008010020040080100780020,250⟩,
  ⟨[15,12,10,10],0x108,0x240480f81f00a014008010020040080100780020,251⟩]
def gateData58 : Array RowGate := #[
  ⟨[15,12,11,9],0x108,0x240480f81f00a004008010020040080100780020,252⟩,
  ⟨[15,12,11,10],0x108,0xaa0480901f0a0014008010020040080100780020,253⟩,
  ⟨[15,12,11,11],0x6,0x2801002004008010010,254⟩,
  ⟨[15,12,12,8],0x108,0x240480f81f00a004008010020040080100780020,255⟩,
  ⟨[15,12,12,9],0x108,0x240480901f00a014008010020040080100780020,256⟩,
  ⟨[15,12,12,10],0x6,0x2801002004008010010,257⟩,
  ⟨[15,12,12,11],0x5,0x1002004008010010,258⟩,
  ⟨[15,12,12,12],0x5,0x5002004008010010,259⟩,
  ⟨[15,13,10,10],0x108,0x240480901f0a0014008010020040080100780020,260⟩,
  ⟨[15,13,11,9],0x1107,0xb40480901203e014008010020040080100a9007d0030,261⟩,
  ⟨[15,13,11,10],0x6,0x801002004008010010,262⟩,
  ⟨[15,13,11,11],0x5,0x1002004008010010,263⟩,
  ⟨[15,13,12,8],0x1107,0xb40480901203e014008010020040080100a9007d0030,264⟩,
  ⟨[15,13,12,9],0x6,0x801002004008010010,265⟩,
  ⟨[15,13,12,10],0x5,0x1002004008010010,266⟩,
  ⟨[15,13,12,11],0x5,0x1002004008010010,267⟩]
def gateData59 : Array RowGate := #[
  ⟨[15,13,12,12],0x5,0x1002004008010010,268⟩,
  ⟨[15,13,13,8],0x6,0x801002004008010010,269⟩,
  ⟨[15,13,13,9],0x5,0x1002004008010010,270⟩,
  ⟨[15,13,13,10],0x5,0x1002004008010010,271⟩,
  ⟨[15,13,13,11],0x5,0x1002004008010010,272⟩,
  ⟨[15,13,13,12],0x5,0x5002004008010010,273⟩,
  ⟨[15,13,13,13],0xc5,0x46040080050020040080100570020,274⟩,
  ⟨[15,14,10,10],0x6,0x801002004008010010,275⟩,
  ⟨[15,14,11,9],0x6,0x801002004008010010,276⟩,
  ⟨[15,14,11,10],0x5,0x1002004008010010,277⟩,
  ⟨[15,14,11,11],0x5,0x1002004008010010,278⟩,
  ⟨[15,14,12,8],0x6,0x801002004008010010,279⟩,
  ⟨[15,14,12,9],0x5,0x1002004008010010,280⟩,
  ⟨[15,14,12,10],0x5,0x1002004008010010,281⟩,
  ⟨[15,14,12,11],0x5,0x1002004008010010,282⟩,
  ⟨[15,14,12,12],0x5,0x5002004008010010,283⟩]
def gateData60 : Array RowGate := #[
  ⟨[15,14,13,8],0x5,0x1002004008010010,284⟩,
  ⟨[15,14,13,9],0x5,0x1002004008010010,285⟩,
  ⟨[15,14,13,10],0x5,0x1002004008010010,286⟩,
  ⟨[15,14,13,11],0x5,0x1002004008010010,287⟩,
  ⟨[15,14,13,12],0x5,0x5002004008010010,288⟩,
  ⟨[15,14,13,13],0x4,0x2004008010010,289⟩,
  ⟨[15,14,14,7],0x5,0x1002004008010010,290⟩,
  ⟨[15,14,14,8],0x5,0x1002004008010010,291⟩,
  ⟨[15,14,14,9],0x5,0x1002004008010010,292⟩,
  ⟨[15,14,14,10],0x5,0x5002004008010010,293⟩,
  ⟨[15,14,14,11],0x5,0x5002004008010010,294⟩,
  ⟨[15,14,14,12],0x4,0xa004008010010,295⟩,
  ⟨[15,14,14,13],0x4,0xa004008010010,296⟩,
  ⟨[15,14,14,14],0x4,0xa004008010010,297⟩,
  ⟨[15,15,10,10],0x5,0x1002004008010010,298⟩,
  ⟨[15,15,11,9],0x5,0x1002004008010010,299⟩]
def gateData61 : Array RowGate := #[
  ⟨[15,15,11,10],0x5,0x1002004008010010,300⟩,
  ⟨[15,15,11,11],0x5,0x1002004008010010,301⟩,
  ⟨[15,15,12,8],0x5,0x1002004008010010,302⟩,
  ⟨[15,15,12,9],0x5,0x1002004008010010,303⟩,
  ⟨[15,15,12,10],0x5,0x1002004008010010,304⟩,
  ⟨[15,15,12,11],0x5,0x1002004008010010,305⟩,
  ⟨[15,15,12,12],0x5,0x5002004008010010,306⟩,
  ⟨[15,15,13,8],0x5,0x1002004008010010,307⟩,
  ⟨[15,15,13,9],0x5,0x1002004008010010,308⟩,
  ⟨[15,15,13,10],0x5,0x1002004008010010,309⟩,
  ⟨[15,15,13,11],0x5,0x5002004008010010,310⟩,
  ⟨[15,15,13,12],0x4,0x2004008010010,311⟩,
  ⟨[15,15,13,13],0x4,0xa004008010010,312⟩,
  ⟨[15,15,14,7],0x5,0x1002004008010010,313⟩,
  ⟨[15,15,14,8],0x5,0x1002004008010010,314⟩,
  ⟨[15,15,14,9],0x5,0x1002004008010010,315⟩]
def gateData62 : Array RowGate := #[
  ⟨[15,15,14,10],0x5,0x5002004008010010,316⟩,
  ⟨[15,15,14,11],0x4,0x2004008010010,317⟩,
  ⟨[15,15,14,12],0x4,0xa004008010010,318⟩,
  ⟨[15,15,14,13],0x4,0xa004008010010,319⟩,
  ⟨[15,15,14,14],0x4,0xa014008010010,320⟩,
  ⟨[15,15,15,7],0x5,0x1002004008010010,321⟩,
  ⟨[15,15,15,8],0x5,0x1002004008010010,322⟩,
  ⟨[15,15,15,9],0x5,0x5002004008010010,323⟩,
  ⟨[15,15,15,10],0x4,0x2004008010010,324⟩,
  ⟨[15,15,15,11],0x4,0x2004008010010,325⟩,
  ⟨[15,15,15,12],0x4,0xa004008010010,326⟩,
  ⟨[15,15,15,13],0x4,0xa004008010010,327⟩,
  ⟨[15,15,15,14],0x4,0xa014008010010,328⟩,
  ⟨[15,15,15,15],0x3,0x14008010010,329⟩,
  ⟨[16,10,10,10],0x6,0x801002004008010010,246⟩,
  ⟨[16,11,10,10],0x6,0x801002004008010010,247⟩]
def gateData63 : Array RowGate := #[
  ⟨[16,11,11,9],0x6,0x801002004008010010,248⟩,
  ⟨[16,11,11,10],0x6,0x801002004008010010,249⟩,
  ⟨[16,11,11,11],0x6,0x801002004008010010,250⟩,
  ⟨[16,12,10,10],0x6,0x801002004008010010,251⟩,
  ⟨[16,12,11,9],0x6,0x801002004008010010,252⟩,
  ⟨[16,12,11,10],0x6,0x801002004008010010,253⟩,
  ⟨[16,12,11,11],0x5,0x1002004008010010,254⟩,
  ⟨[16,12,12,8],0x6,0x801002004008010010,255⟩,
  ⟨[16,12,12,9],0x6,0x801002004008010010,256⟩,
  ⟨[16,12,12,10],0x5,0x1002004008010010,257⟩,
  ⟨[16,12,12,11],0x5,0x1002004008010010,258⟩,
  ⟨[16,12,12,12],0x5,0x5002004008010010,259⟩,
  ⟨[16,13,10,10],0x6,0x801002004008010010,260⟩,
  ⟨[16,13,11,9],0x6,0x801002004008010010,261⟩,
  ⟨[16,13,11,10],0x5,0x1002004008010010,262⟩,
  ⟨[16,13,11,11],0x5,0x1002004008010010,263⟩]
def gateData64 : Array RowGate := #[
  ⟨[16,13,12,8],0x6,0x801002004008010010,264⟩,
  ⟨[16,13,12,9],0x5,0x1002004008010010,265⟩,
  ⟨[16,13,12,10],0x5,0x1002004008010010,266⟩,
  ⟨[16,13,12,11],0x5,0x1002004008010010,267⟩,
  ⟨[16,13,12,12],0x5,0x5002004008010010,268⟩,
  ⟨[16,13,13,8],0x5,0x1002004008010010,269⟩,
  ⟨[16,13,13,9],0x5,0x1002004008010010,270⟩,
  ⟨[16,13,13,10],0x5,0x1002004008010010,271⟩,
  ⟨[16,13,13,11],0x5,0x5002004008010010,272⟩,
  ⟨[16,13,13,12],0x5,0x5002004008010010,273⟩,
  ⟨[16,13,13,13],0x4,0xa004008010010,274⟩,
  ⟨[16,14,10,10],0x5,0x1002004008010010,275⟩,
  ⟨[16,14,11,9],0x5,0x1002004008010010,276⟩,
  ⟨[16,14,11,10],0x5,0x1002004008010010,277⟩,
  ⟨[16,14,11,11],0x5,0x1002004008010010,278⟩,
  ⟨[16,14,12,8],0x5,0x1002004008010010,279⟩]
def gateData65 : Array RowGate := #[
  ⟨[16,14,12,9],0x5,0x1002004008010010,280⟩,
  ⟨[16,14,12,10],0x5,0x1002004008010010,281⟩,
  ⟨[16,14,12,11],0x5,0x5002004008010010,282⟩,
  ⟨[16,14,12,12],0x5,0x5002004008010010,283⟩,
  ⟨[16,14,13,8],0x5,0x1002004008010010,284⟩,
  ⟨[16,14,13,9],0x5,0x1002004008010010,285⟩,
  ⟨[16,14,13,10],0x5,0x5002004008010010,286⟩,
  ⟨[16,14,13,11],0x5,0x5002004008010010,287⟩,
  ⟨[16,14,13,12],0x4,0xa004008010010,288⟩,
  ⟨[16,14,13,13],0x4,0x2004008010010,289⟩,
  ⟨[16,14,14,7],0x5,0x1002004008010010,290⟩,
  ⟨[16,14,14,8],0x5,0x1002004008010010,291⟩,
  ⟨[16,14,14,9],0x5,0x5002004008010010,292⟩,
  ⟨[16,14,14,10],0x5,0x5002004008010010,293⟩,
  ⟨[16,14,14,11],0x4,0x2004008010010,294⟩,
  ⟨[16,14,14,12],0x4,0xa004008010010,295⟩]
def gateData66 : Array RowGate := #[
  ⟨[16,14,14,13],0x4,0xa004008010010,296⟩,
  ⟨[16,14,14,14],0x4,0xa004008010010,297⟩,
  ⟨[16,15,10,10],0x5,0x1002004008010010,298⟩,
  ⟨[16,15,11,9],0x5,0x1002004008010010,299⟩,
  ⟨[16,15,11,10],0x5,0x1002004008010010,300⟩,
  ⟨[16,15,11,11],0x5,0x5002004008010010,301⟩,
  ⟨[16,15,12,8],0x5,0x1002004008010010,302⟩,
  ⟨[16,15,12,9],0x5,0x1002004008010010,303⟩,
  ⟨[16,15,12,10],0x5,0x5002004008010010,304⟩,
  ⟨[16,15,12,11],0x5,0x5002004008010010,305⟩,
  ⟨[16,15,12,12],0x4,0xa004008010010,306⟩,
  ⟨[16,15,13,8],0x5,0x1002004008010010,307⟩,
  ⟨[16,15,13,9],0x5,0x1002004008010010,308⟩,
  ⟨[16,15,13,10],0x5,0x5002004008010010,309⟩,
  ⟨[16,15,13,11],0x4,0x2004008010010,310⟩,
  ⟨[16,15,13,12],0x4,0x2004008010010,311⟩]
def gateData67 : Array RowGate := #[
  ⟨[16,15,13,13],0x4,0xa004008010010,312⟩,
  ⟨[16,15,14,7],0x5,0x1002004008010010,313⟩,
  ⟨[16,15,14,8],0x5,0x1002004008010010,314⟩,
  ⟨[16,15,14,9],0x5,0x5002004008010010,315⟩,
  ⟨[16,15,14,10],0x4,0x2004008010010,316⟩,
  ⟨[16,15,14,11],0x4,0x2004008010010,317⟩,
  ⟨[16,15,14,12],0x4,0xa004008010010,318⟩,
  ⟨[16,15,14,13],0x4,0xa004008010010,319⟩,
  ⟨[16,15,14,14],0x4,0xa014008010010,320⟩,
  ⟨[16,15,15,7],0x5,0x1002004008010010,321⟩,
  ⟨[16,15,15,8],0x5,0x5002004008010010,322⟩,
  ⟨[16,15,15,9],0x4,0x2004008010010,323⟩,
  ⟨[16,15,15,10],0x4,0x2004008010010,324⟩,
  ⟨[16,15,15,11],0x4,0x2004008010010,325⟩,
  ⟨[16,15,15,12],0x4,0xa004008010010,326⟩,
  ⟨[16,15,15,13],0x4,0xa004008010010,327⟩]
def gateData68 : Array RowGate := #[
  ⟨[16,15,15,14],0x3,0x14008010010,328⟩,
  ⟨[16,15,15,15],0x3,0x14008010010,329⟩,
  ⟨[16,16,10,10],0x5,0x1002004008010010,330⟩,
  ⟨[16,16,11,9],0x5,0x1002004008010010,331⟩,
  ⟨[16,16,11,10],0x5,0x5002004008010010,332⟩,
  ⟨[16,16,11,11],0x5,0x5002004008010010,333⟩,
  ⟨[16,16,12,8],0x5,0x1002004008010010,334⟩,
  ⟨[16,16,12,9],0x5,0x1002004008010010,335⟩,
  ⟨[16,16,12,10],0x5,0x5002004008010010,336⟩,
  ⟨[16,16,12,11],0x4,0x2004008010010,337⟩,
  ⟨[16,16,12,12],0x4,0x2004008010010,338⟩,
  ⟨[16,16,13,8],0x5,0x1002004008010010,339⟩,
  ⟨[16,16,13,9],0x5,0x5002004008010010,340⟩,
  ⟨[16,16,13,10],0x4,0x2004008010010,341⟩,
  ⟨[16,16,13,11],0x4,0x2004008010010,342⟩,
  ⟨[16,16,13,12],0x4,0xa004008010010,343⟩]
def gateData69 : Array RowGate := #[
  ⟨[16,16,13,13],0x4,0xa004008010010,344⟩,
  ⟨[16,16,14,7],0x5,0x1002004008010010,345⟩,
  ⟨[16,16,14,8],0x5,0x5002004008010010,346⟩,
  ⟨[16,16,14,9],0x4,0x2004008010010,347⟩,
  ⟨[16,16,14,10],0x4,0x2004008010010,348⟩,
  ⟨[16,16,14,11],0x4,0x2004008010010,349⟩,
  ⟨[16,16,14,12],0x4,0xa004008010010,350⟩,
  ⟨[16,16,14,13],0x4,0xa004008010010,351⟩,
  ⟨[16,16,14,14],0x3,0x14008010010,352⟩,
  ⟨[16,16,15,7],0x5,0x5002004008010010,353⟩,
  ⟨[16,16,15,8],0x4,0x2004008010010,354⟩,
  ⟨[16,16,15,9],0x4,0x2004008010010,355⟩,
  ⟨[16,16,15,10],0x4,0x2004008010010,356⟩,
  ⟨[16,16,15,11],0x4,0xa004008010010,357⟩,
  ⟨[16,16,15,12],0x4,0xa004008010010,358⟩,
  ⟨[16,16,15,13],0x3,0x4008010010,359⟩]
def gateData70 : Array RowGate := #[
  ⟨[16,16,15,14],0x3,0x14008010010,360⟩,
  ⟨[16,16,16,6],0x5,0x1002004008010010,362⟩,
  ⟨[16,16,16,7],0x4,0x2004008010010,363⟩,
  ⟨[16,16,16,8],0x4,0x2004008010010,364⟩,
  ⟨[16,16,16,9],0x4,0x2004008010010,365⟩,
  ⟨[16,16,16,10],0x4,0xa004008010010,366⟩,
  ⟨[16,16,16,11],0x4,0xa004008010010,367⟩,
  ⟨[16,16,16,12],0x3,0x14008010010,368⟩,
  ⟨[16,16,16,13],0x3,0x14008010010,369⟩,
  ⟨[17,10,10,10],0x6,0x801002004008010010,246⟩,
  ⟨[17,11,10,10],0x6,0x801002004008010010,247⟩,
  ⟨[17,11,11,9],0x6,0x801002004008010010,248⟩,
  ⟨[17,11,11,10],0x6,0x801002004008010010,249⟩,
  ⟨[17,11,11,11],0x5,0x1002004008010010,250⟩,
  ⟨[17,12,10,10],0x6,0x801002004008010010,251⟩,
  ⟨[17,12,11,9],0x6,0x801002004008010010,252⟩]
def gateData71 : Array RowGate := #[
  ⟨[17,12,11,10],0x5,0x1002004008010010,253⟩,
  ⟨[17,12,11,11],0x5,0x1002004008010010,254⟩,
  ⟨[17,12,12,8],0x6,0x801002004008010010,255⟩,
  ⟨[17,12,12,9],0x5,0x1002004008010010,256⟩,
  ⟨[17,12,12,10],0x5,0x1002004008010010,257⟩,
  ⟨[17,12,12,11],0x5,0x1002004008010010,258⟩,
  ⟨[17,12,12,12],0x5,0x5002004008010010,259⟩,
  ⟨[17,13,10,10],0x5,0x1002004008010010,260⟩,
  ⟨[17,13,11,9],0x5,0x1002004008010010,261⟩,
  ⟨[17,13,11,10],0x5,0x1002004008010010,262⟩,
  ⟨[17,13,11,11],0x5,0x1002004008010010,263⟩,
  ⟨[17,13,12,8],0x5,0x1002004008010010,264⟩,
  ⟨[17,13,12,9],0x5,0x1002004008010010,265⟩,
  ⟨[17,13,12,10],0x5,0x1002004008010010,266⟩,
  ⟨[17,13,12,11],0x5,0x1002004008010010,267⟩,
  ⟨[17,13,12,12],0x5,0x5002004008010010,268⟩]
def gateData72 : Array RowGate := #[
  ⟨[17,13,13,8],0x5,0x1002004008010010,269⟩,
  ⟨[17,13,13,9],0x5,0x1002004008010010,270⟩,
  ⟨[17,13,13,10],0x5,0x1002004008010010,271⟩,
  ⟨[17,13,13,11],0x5,0x5002004008010010,272⟩,
  ⟨[17,13,13,12],0x4,0x2004008010010,273⟩,
  ⟨[17,13,13,13],0x4,0xa004008010010,274⟩,
  ⟨[17,14,10,10],0x5,0x1002004008010010,275⟩,
  ⟨[17,14,11,9],0x5,0x1002004008010010,276⟩,
  ⟨[17,14,11,10],0x5,0x1002004008010010,277⟩,
  ⟨[17,14,11,11],0x5,0x1002004008010010,278⟩,
  ⟨[17,14,12,8],0x5,0x1002004008010010,279⟩,
  ⟨[17,14,12,9],0x5,0x1002004008010010,280⟩,
  ⟨[17,14,12,10],0x5,0x1002004008010010,281⟩,
  ⟨[17,14,12,11],0x5,0x5002004008010010,282⟩,
  ⟨[17,14,12,12],0x4,0x2004008010010,283⟩,
  ⟨[17,14,13,8],0x5,0x1002004008010010,284⟩]
def gateData73 : Array RowGate := #[
  ⟨[17,14,13,9],0x5,0x1002004008010010,285⟩,
  ⟨[17,14,13,10],0x5,0x5002004008010010,286⟩,
  ⟨[17,14,13,11],0x4,0x2004008010010,287⟩,
  ⟨[17,14,13,12],0x4,0xa004008010010,288⟩,
  ⟨[17,14,13,13],0x4,0xa004008010010,289⟩,
  ⟨[17,14,14,7],0x5,0x1002004008010010,290⟩,
  ⟨[17,14,14,8],0x5,0x1002004008010010,291⟩,
  ⟨[17,14,14,9],0x5,0x5002004008010010,292⟩,
  ⟨[17,14,14,10],0x4,0x2004008010010,293⟩,
  ⟨[17,14,14,11],0x4,0x2004008010010,294⟩,
  ⟨[17,14,14,12],0x4,0xa004008010010,295⟩,
  ⟨[17,14,14,13],0x4,0xa004008010010,296⟩,
  ⟨[17,14,14,14],0x4,0xa004008010010,297⟩,
  ⟨[17,15,10,10],0x5,0x1002004008010010,298⟩,
  ⟨[17,15,11,9],0x5,0x1002004008010010,299⟩,
  ⟨[17,15,11,10],0x5,0x1002004008010010,300⟩]
def gateData74 : Array RowGate := #[
  ⟨[17,15,11,11],0x5,0x5002004008010010,301⟩,
  ⟨[17,15,12,8],0x5,0x1002004008010010,302⟩,
  ⟨[17,15,12,9],0x5,0x1002004008010010,303⟩,
  ⟨[17,15,12,10],0x5,0x5002004008010010,304⟩,
  ⟨[17,15,12,11],0x4,0x2004008010010,305⟩,
  ⟨[17,15,12,12],0x4,0xa004008010010,306⟩,
  ⟨[17,15,13,8],0x5,0x1002004008010010,307⟩,
  ⟨[17,15,13,9],0x5,0x1002004008010010,308⟩,
  ⟨[17,15,13,10],0x4,0x2004008010010,309⟩,
  ⟨[17,15,13,11],0x4,0x2004008010010,310⟩,
  ⟨[17,15,13,12],0x4,0xa004008010010,311⟩,
  ⟨[17,15,13,13],0x4,0xa004008010010,312⟩,
  ⟨[17,15,14,7],0x5,0x1002004008010010,313⟩,
  ⟨[17,15,14,8],0x5,0x1002004008010010,314⟩,
  ⟨[17,15,14,9],0x4,0x2004008010010,315⟩,
  ⟨[17,15,14,10],0x4,0x2004008010010,316⟩]
def gateData75 : Array RowGate := #[
  ⟨[17,15,14,11],0x4,0xa004008010010,317⟩,
  ⟨[17,15,14,12],0x4,0xa004008010010,318⟩,
  ⟨[17,15,14,13],0x4,0xa004008010010,319⟩,
  ⟨[17,15,15,7],0x5,0x1002004008010010,321⟩,
  ⟨[17,15,15,8],0x4,0x2004008010010,322⟩,
  ⟨[17,15,15,9],0x4,0x2004008010010,323⟩,
  ⟨[17,15,15,10],0x4,0xa004008010010,324⟩,
  ⟨[17,15,15,11],0x4,0x2004008010010,325⟩,
  ⟨[17,15,15,12],0x4,0xa004008010010,326⟩,
  ⟨[17,16,10,10],0x5,0x1002004008010010,330⟩,
  ⟨[17,16,11,9],0x5,0x1002004008010010,331⟩,
  ⟨[17,16,11,10],0x5,0x5002004008010010,332⟩,
  ⟨[17,16,11,11],0x4,0x2004008010010,333⟩,
  ⟨[17,16,12,8],0x5,0x1002004008010010,334⟩,
  ⟨[17,16,12,9],0x5,0x1002004008010010,335⟩,
  ⟨[17,16,12,10],0x4,0x2004008010010,336⟩]
def gateData76 : Array RowGate := #[
  ⟨[17,16,12,11],0x4,0x2004008010010,337⟩,
  ⟨[17,16,12,12],0x4,0xa004008010010,338⟩,
  ⟨[17,16,13,8],0x5,0x1002004008010010,339⟩,
  ⟨[17,16,13,9],0x4,0x2004008010010,340⟩,
  ⟨[17,16,13,10],0x4,0x2004008010010,341⟩,
  ⟨[17,16,13,11],0x4,0xa004008010010,342⟩,
  ⟨[17,16,13,12],0x4,0xa004008010010,343⟩,
  ⟨[17,16,13,13],0x4,0xa004008010010,344⟩,
  ⟨[17,16,14,7],0x5,0x1002004008010010,345⟩,
  ⟨[17,16,14,8],0x4,0x2004008010010,346⟩,
  ⟨[17,16,14,9],0x4,0x2004008010010,347⟩,
  ⟨[17,16,14,10],0x4,0xa004008010010,348⟩,
  ⟨[17,16,14,11],0x4,0x2004008010010,349⟩,
  ⟨[17,16,14,12],0x4,0xa004008010010,350⟩,
  ⟨[17,16,15,7],0x4,0x2004008010010,353⟩,
  ⟨[17,16,15,8],0x4,0x2004008010010,354⟩]
def gateData77 : Array RowGate := #[
  ⟨[17,16,15,9],0x4,0xa004008010010,355⟩,
  ⟨[17,16,15,10],0x4,0x2004008010010,356⟩,
  ⟨[17,16,15,11],0x4,0xa004008010010,357⟩,
  ⟨[17,16,16,6],0x4,0x2004008010010,362⟩,
  ⟨[17,16,16,7],0x4,0x2004008010010,363⟩,
  ⟨[17,16,16,8],0x4,0x2004008010010,364⟩,
  ⟨[17,16,16,9],0x4,0x2004008010010,365⟩,
  ⟨[17,16,16,10],0x4,0xa004008010010,366⟩,
  ⟨[17,17,10,10],0x5,0x1002004008010010,373⟩,
  ⟨[17,17,11,9],0x5,0x1002004008010010,374⟩,
  ⟨[17,17,11,10],0x4,0x2004008010010,375⟩,
  ⟨[17,17,11,11],0x4,0x2004008010010,376⟩,
  ⟨[17,17,12,8],0x5,0x1002004008010010,377⟩,
  ⟨[17,17,12,9],0x4,0x2004008010010,378⟩,
  ⟨[17,17,12,10],0x4,0x2004008010010,379⟩,
  ⟨[17,17,12,11],0x4,0xa004008010010,380⟩]
def gateData78 : Array RowGate := #[
  ⟨[17,17,12,12],0x4,0xa004008010010,381⟩,
  ⟨[17,17,13,8],0x4,0x2004008010010,382⟩,
  ⟨[17,17,13,9],0x4,0x2004008010010,383⟩,
  ⟨[17,17,13,10],0x4,0xa004008010010,384⟩,
  ⟨[17,17,13,11],0x4,0x2004008010010,385⟩,
  ⟨[17,17,13,12],0x4,0xa004008010010,386⟩,
  ⟨[17,17,14,7],0x4,0x2004008010010,388⟩,
  ⟨[17,17,14,8],0x4,0x2004008010010,389⟩,
  ⟨[17,17,14,9],0x4,0xa004008010010,390⟩,
  ⟨[17,17,14,10],0x4,0x2004008010010,391⟩,
  ⟨[17,17,14,11],0x4,0x2004008010010,392⟩,
  ⟨[17,17,15,7],0x4,0x2004008010010,396⟩,
  ⟨[17,17,15,8],0x4,0x2004008010010,397⟩,
  ⟨[17,17,15,9],0x4,0x2004008010010,398⟩,
  ⟨[17,17,15,10],0x4,0xa004008010010,399⟩,
  ⟨[17,17,16,6],0x4,0x2004008010010,405⟩]
def gateData79 : Array RowGate := #[
  ⟨[17,17,16,7],0x4,0x2004008010010,406⟩,
  ⟨[17,17,16,8],0x4,0x2004008010010,407⟩,
  ⟨[17,17,16,9],0x4,0xa004008010010,408⟩,
  ⟨[17,17,17,6],0x4,0x2004008010010,416⟩,
  ⟨[17,17,17,7],0x4,0x2004008010010,417⟩,
  ⟨[17,17,17,8],0x4,0x2004008010010,418⟩,
  ⟨[18,10,10,10],0x6,0x801002004008010010,246⟩,
  ⟨[18,11,10,10],0x6,0x801002004008010010,247⟩,
  ⟨[18,11,11,9],0x6,0x801002004008010010,248⟩,
  ⟨[18,11,11,10],0x5,0x1002004008010010,249⟩,
  ⟨[18,11,11,11],0x5,0x1002004008010010,250⟩,
  ⟨[18,12,10,10],0x5,0x1002004008010010,251⟩,
  ⟨[18,12,11,9],0x5,0x1002004008010010,252⟩,
  ⟨[18,12,11,10],0x5,0x1002004008010010,253⟩,
  ⟨[18,12,11,11],0x5,0x1002004008010010,254⟩,
  ⟨[18,12,12,8],0x5,0x1002004008010010,255⟩]
def gateData80 : Array RowGate := #[
  ⟨[18,12,12,9],0x5,0x1002004008010010,256⟩,
  ⟨[18,12,12,10],0x5,0x1002004008010010,257⟩,
  ⟨[18,12,12,11],0x5,0x1002004008010010,258⟩,
  ⟨[18,12,12,12],0x5,0x5002004008010010,259⟩,
  ⟨[18,13,10,10],0x5,0x1002004008010010,260⟩,
  ⟨[18,13,11,9],0x5,0x1002004008010010,261⟩,
  ⟨[18,13,11,10],0x5,0x1002004008010010,262⟩,
  ⟨[18,13,11,11],0x5,0x1002004008010010,263⟩,
  ⟨[18,13,12,8],0x5,0x1002004008010010,264⟩,
  ⟨[18,13,12,9],0x5,0x1002004008010010,265⟩,
  ⟨[18,13,12,10],0x5,0x1002004008010010,266⟩,
  ⟨[18,13,12,11],0x5,0x1002004008010010,267⟩,
  ⟨[18,13,12,12],0x4,0x2004008010010,268⟩,
  ⟨[18,13,13,8],0x5,0x1002004008010010,269⟩,
  ⟨[18,13,13,9],0x5,0x1002004008010010,270⟩,
  ⟨[18,13,13,10],0x5,0x1002004008010010,271⟩]
def gateData81 : Array RowGate := #[
  ⟨[18,13,13,11],0x4,0x2004008010010,272⟩,
  ⟨[18,13,13,12],0x4,0x2004008010010,273⟩,
  ⟨[18,13,13,13],0x4,0xa004008010010,274⟩,
  ⟨[18,14,10,10],0x5,0x1002004008010010,275⟩,
  ⟨[18,14,11,9],0x5,0x1002004008010010,276⟩,
  ⟨[18,14,11,10],0x5,0x1002004008010010,277⟩,
  ⟨[18,14,11,11],0x5,0x1002004008010010,278⟩,
  ⟨[18,14,12,8],0x5,0x1002004008010010,279⟩,
  ⟨[18,14,12,9],0x5,0x1002004008010010,280⟩,
  ⟨[18,14,12,10],0x5,0x1002004008010010,281⟩,
  ⟨[18,14,12,11],0x4,0x2004008010010,282⟩,
  ⟨[18,14,12,12],0x4,0x2004008010010,283⟩,
  ⟨[18,14,13,8],0x5,0x1002004008010010,284⟩,
  ⟨[18,14,13,9],0x5,0x1002004008010010,285⟩,
  ⟨[18,14,13,10],0x4,0x2004008010010,286⟩,
  ⟨[18,14,13,11],0x4,0x2004008010010,287⟩]
def gateData82 : Array RowGate := #[
  ⟨[18,14,13,12],0x4,0xa004008010010,288⟩,
  ⟨[18,14,14,7],0x5,0x1002004008010010,290⟩,
  ⟨[18,14,14,8],0x5,0x1002004008010010,291⟩,
  ⟨[18,14,14,9],0x4,0x2004008010010,292⟩,
  ⟨[18,14,14,10],0x4,0x2004008010010,293⟩,
  ⟨[18,14,14,11],0x4,0x2004008010010,294⟩,
  ⟨[18,15,10,10],0x5,0x1002004008010010,298⟩,
  ⟨[18,15,11,9],0x5,0x1002004008010010,299⟩,
  ⟨[18,15,11,10],0x5,0x1002004008010010,300⟩,
  ⟨[18,15,11,11],0x4,0x2004008010010,301⟩,
  ⟨[18,15,12,8],0x5,0x1002004008010010,302⟩,
  ⟨[18,15,12,9],0x5,0x1002004008010010,303⟩,
  ⟨[18,15,12,10],0x4,0x2004008010010,304⟩,
  ⟨[18,15,12,11],0x4,0x2004008010010,305⟩,
  ⟨[18,15,12,12],0x4,0xa004008010010,306⟩,
  ⟨[18,15,13,8],0x5,0x1002004008010010,307⟩]
def gateData83 : Array RowGate := #[
  ⟨[18,15,13,9],0x4,0x2004008010010,308⟩,
  ⟨[18,15,13,10],0x4,0x2004008010010,309⟩,
  ⟨[18,15,13,11],0x4,0x2004008010010,310⟩,
  ⟨[18,15,14,7],0x5,0x1002004008010010,313⟩,
  ⟨[18,15,14,8],0x4,0x2004008010010,314⟩,
  ⟨[18,15,14,9],0x4,0x2004008010010,315⟩,
  ⟨[18,15,14,10],0x4,0x2004008010010,316⟩,
  ⟨[18,15,15,7],0x4,0x2004008010010,321⟩,
  ⟨[18,15,15,8],0x4,0x2004008010010,322⟩,
  ⟨[18,15,15,9],0x4,0x2004008010010,323⟩,
  ⟨[18,16,10,10],0x5,0x1002004008010010,330⟩,
  ⟨[18,16,11,9],0x5,0x1002004008010010,331⟩,
  ⟨[18,16,11,10],0x4,0x2004008010010,332⟩,
  ⟨[18,16,11,11],0x4,0x2004008010010,333⟩,
  ⟨[18,16,12,8],0x5,0x1002004008010010,334⟩,
  ⟨[18,16,12,9],0x4,0x2004008010010,335⟩]
def gateData84 : Array RowGate := #[
  ⟨[18,16,12,10],0x4,0x2004008010010,336⟩,
  ⟨[18,16,12,11],0x4,0x2004008010010,337⟩,
  ⟨[18,16,13,8],0x4,0x2004008010010,339⟩,
  ⟨[18,16,13,9],0x4,0x2004008010010,340⟩,
  ⟨[18,16,13,10],0x4,0x2004008010010,341⟩,
  ⟨[18,16,14,7],0x4,0x2004008010010,345⟩,
  ⟨[18,16,14,8],0x4,0x2004008010010,346⟩,
  ⟨[18,16,14,9],0x4,0x2004008010010,347⟩,
  ⟨[18,16,15,7],0x4,0x2004008010010,353⟩,
  ⟨[18,16,15,8],0x4,0x2004008010010,354⟩,
  ⟨[18,16,16,6],0x4,0x2004008010010,362⟩,
  ⟨[18,16,16,7],0x4,0x2004008010010,363⟩,
  ⟨[18,17,10,10],0x4,0x2004008010010,373⟩,
  ⟨[18,17,11,9],0x4,0x2004008010010,374⟩,
  ⟨[18,17,11,10],0x4,0x2004008010010,375⟩,
  ⟨[18,17,11,11],0x4,0x2004008010010,376⟩]
def gateData85 : Array RowGate := #[
  ⟨[18,17,12,8],0x4,0x2004008010010,377⟩,
  ⟨[18,17,12,9],0x4,0x2004008010010,378⟩,
  ⟨[18,17,12,10],0x4,0x2004008010010,379⟩,
  ⟨[18,17,13,8],0x4,0x2004008010010,382⟩,
  ⟨[18,17,13,9],0x4,0x2004008010010,383⟩,
  ⟨[18,17,14,7],0x4,0x2004008010010,388⟩,
  ⟨[18,17,14,8],0x4,0x2004008010010,389⟩,
  ⟨[18,17,15,7],0x4,0x2004008010010,396⟩,
  ⟨[18,17,16,6],0x4,0x2004008010010,405⟩,
  ⟨[18,18,10,10],0x4,0x2004008010010,428⟩,
  ⟨[18,18,11,9],0x4,0x2004008010010,429⟩,
  ⟨[18,18,11,10],0x4,0x2004008010010,430⟩,
  ⟨[18,18,12,8],0x4,0x2004008010010,432⟩,
  ⟨[18,18,12,9],0x4,0x2004008010010,433⟩,
  ⟨[18,18,13,8],0x4,0x2004008010010,437⟩,
  ⟨[18,18,14,7],0x4,0x2004008010010,443⟩]
def gateData86 : Array RowGate := #[
  ⟨[19,10,10,10],0x6,0x801002004008010010,246⟩,
  ⟨[19,11,10,10],0x5,0x1002004008010010,247⟩,
  ⟨[19,11,11,9],0x5,0x1002004008010010,248⟩,
  ⟨[19,11,11,10],0x5,0x1002004008010010,249⟩,
  ⟨[19,11,11,11],0x5,0x1002004008010010,250⟩,
  ⟨[19,12,10,10],0x5,0x1002004008010010,251⟩,
  ⟨[19,12,11,9],0x5,0x1002004008010010,252⟩,
  ⟨[19,12,11,10],0x5,0x1002004008010010,253⟩,
  ⟨[19,12,11,11],0x5,0x1002004008010010,254⟩,
  ⟨[19,12,12,8],0x5,0x1002004008010010,255⟩,
  ⟨[19,12,12,9],0x5,0x1002004008010010,256⟩,
  ⟨[19,12,12,10],0x5,0x1002004008010010,257⟩,
  ⟨[19,12,12,11],0x5,0x5002004008010010,258⟩,
  ⟨[19,12,12,12],0x4,0x2004008010010,259⟩,
  ⟨[19,13,10,10],0x5,0x1002004008010010,260⟩,
  ⟨[19,13,11,9],0x5,0x1002004008010010,261⟩]
def gateData87 : Array RowGate := #[
  ⟨[19,13,11,10],0x5,0x1002004008010010,262⟩,
  ⟨[19,13,11,11],0x5,0x5002004008010010,263⟩,
  ⟨[19,13,12,8],0x5,0x1002004008010010,264⟩,
  ⟨[19,13,12,9],0x5,0x1002004008010010,265⟩,
  ⟨[19,13,12,10],0x5,0x5002004008010010,266⟩,
  ⟨[19,13,12,11],0x4,0x2004008010010,267⟩,
  ⟨[19,13,13,8],0x5,0x1002004008010010,269⟩,
  ⟨[19,13,13,9],0x5,0x1002004008010010,270⟩,
  ⟨[19,13,13,10],0x4,0x2004008010010,271⟩,
  ⟨[19,14,10,10],0x5,0x1002004008010010,275⟩,
  ⟨[19,14,11,9],0x5,0x1002004008010010,276⟩,
  ⟨[19,14,11,10],0x5,0x5002004008010010,277⟩,
  ⟨[19,14,11,11],0x4,0x2004008010010,278⟩,
  ⟨[19,14,12,8],0x5,0x1002004008010010,279⟩,
  ⟨[19,14,12,9],0x5,0x1002004008010010,280⟩,
  ⟨[19,14,12,10],0x4,0x2004008010010,281⟩]
def gateData88 : Array RowGate := #[
  ⟨[19,14,13,8],0x5,0x1002004008010010,284⟩,
  ⟨[19,14,13,9],0x4,0x2004008010010,285⟩,
  ⟨[19,14,14,7],0x5,0x1002004008010010,290⟩,
  ⟨[19,14,14,8],0x4,0x2004008010010,291⟩,
  ⟨[19,15,10,10],0x5,0x1002004008010010,298⟩,
  ⟨[19,15,11,9],0x5,0x1002004008010010,299⟩,
  ⟨[19,15,11,10],0x4,0x2004008010010,300⟩,
  ⟨[19,15,12,8],0x5,0x1002004008010010,302⟩,
  ⟨[19,15,12,9],0x4,0x2004008010010,303⟩,
  ⟨[19,15,13,8],0x4,0x2004008010010,307⟩,
  ⟨[19,15,14,7],0x4,0x2004008010010,313⟩,
  ⟨[19,16,10,10],0x4,0x2004008010010,330⟩,
  ⟨[19,16,11,9],0x4,0x2004008010010,331⟩,
  ⟨[19,16,12,8],0x4,0x2004008010010,334⟩,
  ⟨[20,10,10,10],0x5,0x1002004008010010,246⟩,
  ⟨[20,11,10,10],0x5,0x1002004008010010,247⟩]
def gateData89 : Array RowGate := #[
  ⟨[20,11,11,9],0x5,0x1002004008010010,248⟩,
  ⟨[20,11,11,10],0x5,0x1002004008010010,249⟩,
  ⟨[20,11,11,11],0x5,0x1002004008010010,250⟩,
  ⟨[20,12,10,10],0x5,0x1002004008010010,251⟩,
  ⟨[20,12,11,9],0x5,0x1002004008010010,252⟩,
  ⟨[20,12,11,10],0x5,0x1002004008010010,253⟩,
  ⟨[20,12,12,8],0x5,0x1002004008010010,255⟩,
  ⟨[20,12,12,9],0x5,0x1002004008010010,256⟩,
  ⟨[20,13,10,10],0x5,0x1002004008010010,260⟩,
  ⟨[20,13,11,9],0x5,0x1002004008010010,261⟩,
  ⟨[20,13,12,8],0x5,0x1002004008010010,264⟩,
  ⟨[21,10,10,10],0x5,0x1002004008010010,246⟩,
  ⟨[10,10,10,10,10],0x107,0x1a42284508a0140280500200400801006d0020,821⟩,
  ⟨[11,10,10,10,10],0xc7,0x2282604c0140280500200400801006d0020,821⟩,
  ⟨[11,11,10,10,10],0xc6,0x5408a098028050020040080100620020,822⟩,
  ⟨[11,11,11,10,10],0xc6,0x6908a1140280500a0040080100620020,823⟩]
def gateData90 : Array RowGate := #[
  ⟨[11,11,11,11,9],0xc6,0x6908a1140280500a0040080100620020,824⟩,
  ⟨[11,11,11,11,10],0xc5,0x1401142280500a0040080100570020,825⟩,
  ⟨[11,11,11,11,11],0x85,0x1a42280500a0040080100570020,826⟩,
  ⟨[12,10,10,10,10],0xc6,0x5404c098028050020040080100620020,821⟩,
  ⟨[12,11,10,10,10],0xc6,0x5404c0984f8050020040080100620020,822⟩,
  ⟨[12,11,11,10,10],0x85,0x1501300500a0040080100570020,823⟩,
  ⟨[12,11,11,11,9],0x85,0x1501300500a0040080100570020,824⟩,
  ⟨[12,11,11,11,10],0x85,0x1501300500a0040080100570020,825⟩,
  ⟨[12,11,11,11,11],0x45,0x1300500a0040080100570020,826⟩,
  ⟨[12,12,10,10,10],0x85,0x1501300500a0040080100570020,827⟩,
  ⟨[12,12,11,10,10],0x85,0x1e01300500a0040080100570020,828⟩,
  ⟨[12,12,11,11,9],0x85,0x1e01300500a0040080100570020,829⟩,
  ⟨[12,12,11,11,10],0x45,0x1300500a0040080100570020,830⟩,
  ⟨[12,12,11,11,11],0x45,0x2288100a0140080100570020,831⟩,
  ⟨[12,12,12,10,10],0x45,0x1300500a0040080100570020,832⟩,
  ⟨[12,12,12,11,9],0x45,0x1300500a0040080100570020,833⟩]
def gateData91 : Array RowGate := #[
  ⟨[12,12,12,11,10],0x45,0x2288100a0140080100570020,834⟩,
  ⟨[12,12,12,11,11],0x4,0xa014008010010,835⟩,
  ⟨[12,12,12,12,8],0x85,0x1e01300500a0040080100570020,836⟩,
  ⟨[12,12,12,12,9],0x84,0x3484500a00400801004c0020,837⟩,
  ⟨[12,12,12,12,10],0x4,0xa014008010010,838⟩,
  ⟨[12,12,12,12,11],0x4,0xa014008010010,839⟩,
  ⟨[12,12,12,12,12],0x3,0x14008010010,840⟩,
  ⟨[12,13,13,13,13],0x3,0x14008010010,869⟩,
  ⟨[12,14,13,13,13],0x3,0x14008010010,898⟩,
  ⟨[12,14,14,13,13],0x2,0x28010010,913⟩,
  ⟨[12,14,14,14,13],0x2,0x110010010,920⟩,
  ⟨[12,15,13,13,13],0x2,0x8010010,950⟩,
  ⟨[13,10,10,10,10],0x85,0x98080050020040080100570020,821⟩,
  ⟨[13,11,10,10,10],0xc5,0xa80981300500a0040080100570020,822⟩,
  ⟨[13,11,11,10,10],0x4,0xa004008010010,823⟩,
  ⟨[13,11,11,11,9],0x4,0xa004008010010,824⟩]
def gateData92 : Array RowGate := #[
  ⟨[13,11,11,11,10],0x4,0xa004008010010,825⟩,
  ⟨[13,11,11,11,11],0x44,0x2600a00400801004c0020,826⟩,
  ⟨[13,12,10,10,10],0x4,0xa004008010010,827⟩,
  ⟨[13,12,11,10,10],0x4,0xa004008010010,828⟩,
  ⟨[13,12,11,11,9],0x4,0xa004008010010,829⟩,
  ⟨[13,12,11,11,10],0x4,0xa004008010010,830⟩,
  ⟨[13,12,11,11,11],0x4,0xa014008010010,831⟩,
  ⟨[13,12,12,10,10],0x4,0xa004008010010,832⟩,
  ⟨[13,12,12,11,9],0x4,0xa004008010010,833⟩,
  ⟨[13,12,12,11,10],0x4,0xa014008010010,834⟩,
  ⟨[13,12,12,11,11],0x4,0xa014008010010,835⟩,
  ⟨[13,12,12,12,8],0x4,0xa004008010010,836⟩,
  ⟨[13,12,12,12,9],0x4,0xa004008010010,837⟩,
  ⟨[13,12,12,12,10],0x4,0xa014008010010,838⟩,
  ⟨[13,12,12,12,11],0x3,0x14008010010,839⟩,
  ⟨[13,12,12,12,12],0x3,0x14008010010,840⟩]
def gateData93 : Array RowGate := #[
  ⟨[13,13,10,10,10],0x4,0xa004008010010,841⟩,
  ⟨[13,13,11,10,10],0x4,0xa004008010010,842⟩,
  ⟨[13,13,11,11,9],0x4,0xa004008010010,843⟩,
  ⟨[13,13,11,11,10],0x4,0xa014008010010,844⟩,
  ⟨[13,13,11,11,11],0x4,0xa014008010010,845⟩,
  ⟨[13,13,12,10,10],0x4,0xa014008010010,846⟩,
  ⟨[13,13,12,11,9],0x4,0xa004008010010,847⟩,
  ⟨[13,13,12,11,10],0x4,0xa014008010010,848⟩,
  ⟨[13,13,12,11,11],0x3,0x14008010010,849⟩,
  ⟨[13,13,12,12,8],0x4,0xa004008010010,850⟩,
  ⟨[13,13,12,12,9],0x4,0xa014008010010,851⟩,
  ⟨[13,13,12,12,10],0x3,0x14008010010,852⟩,
  ⟨[13,13,12,12,11],0x3,0x14008010010,853⟩,
  ⟨[13,13,12,12,12],0x3,0x88008010010,854⟩,
  ⟨[13,13,13,10,10],0x4,0xa014008010010,855⟩,
  ⟨[13,13,13,11,9],0x4,0xa004008010010,856⟩]
def gateData94 : Array RowGate := #[
  ⟨[13,13,13,11,10],0x3,0x14008010010,857⟩,
  ⟨[13,13,13,11,11],0x3,0x14008010010,858⟩,
  ⟨[13,13,13,12,8],0x4,0xa004008010010,859⟩,
  ⟨[13,13,13,12,9],0x3,0x14008010010,860⟩,
  ⟨[13,13,13,12,10],0x3,0x14008010010,861⟩,
  ⟨[13,13,13,12,11],0x3,0x14008010010,862⟩,
  ⟨[13,13,13,13,8],0x3,0x14008010010,864⟩,
  ⟨[13,13,13,13,9],0x3,0x14008010010,865⟩,
  ⟨[13,13,13,13,10],0x3,0x14008010010,866⟩,
  ⟨[13,13,13,13,11],0x3,0x88008010010,867⟩,
  ⟨[13,13,13,13,12],0x3,0x88008010010,868⟩,
  ⟨[13,13,13,13,13],0x3,0x14008010010,869⟩,
  ⟨[14,10,10,10,10],0x5,0x5002004008010010,821⟩,
  ⟨[14,11,10,10,10],0x4,0xa004008010010,822⟩,
  ⟨[14,11,11,10,10],0x4,0xa004008010010,823⟩,
  ⟨[14,11,11,11,9],0x4,0xa004008010010,824⟩]
def gateData95 : Array RowGate := #[
  ⟨[14,11,11,11,10],0x4,0xa004008010010,825⟩,
  ⟨[14,11,11,11,11],0x44,0x2600a00400801004c0020,826⟩,
  ⟨[14,12,10,10,10],0x4,0xa004008010010,827⟩,
  ⟨[14,12,11,10,10],0x4,0xa014008010010,828⟩,
  ⟨[14,12,11,11,9],0x4,0xa014008010010,829⟩,
  ⟨[14,12,11,11,10],0x4,0xa004008010010,830⟩,
  ⟨[14,12,11,11,11],0x4,0x44014008010010,831⟩,
  ⟨[14,12,12,10,10],0x4,0xa004008010010,832⟩,
  ⟨[14,12,12,11,9],0x4,0xa004008010010,833⟩,
  ⟨[14,12,12,11,10],0x4,0x44014008010010,834⟩,
  ⟨[14,12,12,11,11],0x3,0x14008010010,835⟩,
  ⟨[14,12,12,12,8],0x4,0xa004008010010,836⟩,
  ⟨[14,12,12,12,9],0x4,0xa004008010010,837⟩,
  ⟨[14,12,12,12,10],0x3,0x14008010010,838⟩,
  ⟨[14,12,12,12,11],0x3,0x14008010010,839⟩,
  ⟨[14,12,12,12,12],0x3,0x14008010010,840⟩]
def gateData96 : Array RowGate := #[
  ⟨[14,13,10,10,10],0x4,0xa014008010010,841⟩,
  ⟨[14,13,11,10,10],0x4,0xa004008010010,842⟩,
  ⟨[14,13,11,11,9],0x4,0xa004008010010,843⟩,
  ⟨[14,13,11,11,10],0x4,0x44014008010010,844⟩,
  ⟨[14,13,11,11,11],0x3,0x14008010010,845⟩,
  ⟨[14,13,12,10,10],0x4,0x44014008010010,846⟩,
  ⟨[14,13,12,11,9],0x4,0xa004008010010,847⟩,
  ⟨[14,13,12,11,10],0x3,0x14008010010,848⟩,
  ⟨[14,13,12,11,11],0x3,0x14008010010,849⟩,
  ⟨[14,13,12,12,8],0x4,0xa004008010010,850⟩,
  ⟨[14,13,12,12,9],0x3,0x14008010010,851⟩,
  ⟨[14,13,12,12,10],0x3,0x14008010010,852⟩,
  ⟨[14,13,12,12,11],0x3,0x14008010010,853⟩,
  ⟨[14,13,12,12,12],0x3,0x88008010010,854⟩,
  ⟨[14,13,13,10,10],0x3,0x14008010010,855⟩,
  ⟨[14,13,13,11,9],0x3,0x4008010010,856⟩]
def gateData97 : Array RowGate := #[
  ⟨[14,13,13,11,10],0x3,0x14008010010,857⟩,
  ⟨[14,13,13,11,11],0x3,0x14008010010,858⟩,
  ⟨[14,13,13,12,8],0x3,0x4008010010,859⟩,
  ⟨[14,13,13,12,9],0x3,0x14008010010,860⟩,
  ⟨[14,13,13,12,10],0x3,0x14008010010,861⟩,
  ⟨[14,13,13,12,11],0x3,0x14008010010,862⟩,
  ⟨[14,13,13,13,8],0x3,0x14008010010,864⟩,
  ⟨[14,13,13,13,9],0x3,0x14008010010,865⟩,
  ⟨[14,13,13,13,10],0x3,0x14008010010,866⟩,
  ⟨[14,13,13,13,11],0x3,0x88008010010,867⟩,
  ⟨[14,13,13,13,12],0x3,0x88028010010,868⟩,
  ⟨[14,14,10,10,10],0x4,0x44014008010010,870⟩,
  ⟨[14,14,11,10,10],0x4,0x44014008010010,871⟩,
  ⟨[14,14,11,11,9],0x4,0x44014008010010,872⟩,
  ⟨[14,14,11,11,10],0x3,0x14008010010,873⟩,
  ⟨[14,14,11,11,11],0x3,0x14008010010,874⟩]
def gateData98 : Array RowGate := #[
  ⟨[14,14,12,10,10],0x3,0x14008010010,875⟩,
  ⟨[14,14,12,11,9],0x3,0x14008010010,876⟩,
  ⟨[14,14,12,11,10],0x3,0x14008010010,877⟩,
  ⟨[14,14,12,11,11],0x3,0x14008010010,878⟩,
  ⟨[14,14,12,12,8],0x3,0x14008010010,879⟩,
  ⟨[14,14,12,12,9],0x3,0x14008010010,880⟩,
  ⟨[14,14,12,12,10],0x3,0x14008010010,881⟩,
  ⟨[14,14,12,12,11],0x3,0x88008010010,882⟩,
  ⟨[14,14,12,12,12],0x3,0x88028010010,883⟩,
  ⟨[14,14,13,10,10],0x3,0x14008010010,884⟩,
  ⟨[14,14,13,11,9],0x3,0x14008010010,885⟩,
  ⟨[14,14,13,11,10],0x3,0x14008010010,886⟩,
  ⟨[14,14,13,11,11],0x3,0x88008010010,887⟩,
  ⟨[14,14,13,12,8],0x3,0x14008010010,888⟩,
  ⟨[14,14,13,12,9],0x3,0x14008010010,889⟩,
  ⟨[14,14,13,12,10],0x3,0x88008010010,890⟩]
def gateData99 : Array RowGate := #[
  ⟨[14,14,13,12,11],0x3,0x14008010010,891⟩,
  ⟨[14,14,13,13,8],0x3,0x14008010010,893⟩,
  ⟨[14,14,13,13,9],0x3,0x88008010010,894⟩,
  ⟨[14,14,13,13,10],0x3,0x14008010010,895⟩,
  ⟨[14,14,13,13,11],0x3,0x88008010010,896⟩,
  ⟨[14,14,14,10,10],0x3,0x14008010010,899⟩,
  ⟨[14,14,14,11,9],0x3,0x14008010010,900⟩,
  ⟨[14,14,14,11,10],0x3,0x88008010010,901⟩,
  ⟨[14,14,14,11,11],0x3,0x14008010010,902⟩,
  ⟨[14,14,14,12,8],0x3,0x14008010010,903⟩,
  ⟨[14,14,14,12,9],0x3,0x88008010010,904⟩,
  ⟨[14,14,14,12,10],0x3,0x14008010010,905⟩,
  ⟨[14,14,14,12,11],0x3,0x88008010010,906⟩,
  ⟨[14,14,14,13,8],0x3,0x14008010010,908⟩,
  ⟨[14,14,14,13,9],0x3,0x14008010010,909⟩,
  ⟨[14,14,14,13,10],0x3,0x88008010010,910⟩]
def gateData100 : Array RowGate := #[
  ⟨[14,14,14,14,7],0x3,0x14008010010,914⟩,
  ⟨[14,14,14,14,8],0x3,0x14008010010,915⟩,
  ⟨[14,14,14,14,9],0x3,0x88008010010,916⟩,
  ⟨[15,10,10,10,10],0x4,0x2004008010010,821⟩,
  ⟨[15,11,10,10,10],0x4,0xa004008010010,822⟩,
  ⟨[15,11,11,10,10],0x4,0xa004008010010,823⟩,
  ⟨[15,11,11,11,9],0x4,0xa004008010010,824⟩,
  ⟨[15,11,11,11,10],0x4,0xa004008010010,825⟩,
  ⟨[15,11,11,11,11],0x4,0xa014008010010,826⟩,
  ⟨[15,12,10,10,10],0x4,0xa004008010010,827⟩,
  ⟨[15,12,11,10,10],0x4,0xa014008010010,828⟩,
  ⟨[15,12,11,11,9],0x4,0xa014008010010,829⟩,
  ⟨[15,12,11,11,10],0x4,0xa014008010010,830⟩,
  ⟨[15,12,11,11,11],0x3,0x14008010010,831⟩,
  ⟨[15,12,12,10,10],0x4,0xa014008010010,832⟩,
  ⟨[15,12,12,11,9],0x4,0xa014008010010,833⟩]
def gateData101 : Array RowGate := #[
  ⟨[15,12,12,11,10],0x3,0x14008010010,834⟩,
  ⟨[15,12,12,11,11],0x3,0x14008010010,835⟩,
  ⟨[15,12,12,12,8],0x4,0xa014008010010,836⟩,
  ⟨[15,12,12,12,9],0x3,0x14008010010,837⟩,
  ⟨[15,12,12,12,10],0x3,0x14008010010,838⟩,
  ⟨[15,12,12,12,11],0x3,0x14008010010,839⟩,
  ⟨[15,12,12,12,12],0x3,0x14008010010,840⟩,
  ⟨[15,13,10,10,10],0x4,0xa014008010010,841⟩,
  ⟨[15,13,11,10,10],0x4,0xa014008010010,842⟩,
  ⟨[15,13,11,11,9],0x4,0xa014008010010,843⟩,
  ⟨[15,13,11,11,10],0x3,0x14008010010,844⟩,
  ⟨[15,13,11,11,11],0x3,0x14008010010,845⟩,
  ⟨[15,13,12,10,10],0x3,0x14008010010,846⟩,
  ⟨[15,13,12,11,9],0x3,0x14008010010,847⟩,
  ⟨[15,13,12,11,10],0x3,0x14008010010,848⟩,
  ⟨[15,13,12,11,11],0x3,0x14008010010,849⟩]
def gateData102 : Array RowGate := #[
  ⟨[15,13,12,12,8],0x3,0x14008010010,850⟩,
  ⟨[15,13,12,12,9],0x3,0x14008010010,851⟩,
  ⟨[15,13,12,12,10],0x3,0x14008010010,852⟩,
  ⟨[15,13,12,12,11],0x3,0x14008010010,853⟩,
  ⟨[15,13,13,10,10],0x3,0x14008010010,855⟩,
  ⟨[15,13,13,11,9],0x3,0x4008010010,856⟩,
  ⟨[15,13,13,11,10],0x3,0x14008010010,857⟩,
  ⟨[15,13,13,11,11],0x3,0x14008010010,858⟩,
  ⟨[15,13,13,12,8],0x3,0x4008010010,859⟩,
  ⟨[15,13,13,12,9],0x3,0x14008010010,860⟩,
  ⟨[15,13,13,12,10],0x3,0x14008010010,861⟩,
  ⟨[15,13,13,13,8],0x3,0x14008010010,864⟩,
  ⟨[15,13,13,13,9],0x3,0x14008010010,865⟩,
  ⟨[15,14,10,10,10],0x4,0x44014008010010,870⟩,
  ⟨[15,14,11,10,10],0x3,0x14008010010,871⟩,
  ⟨[15,14,11,11,9],0x3,0x14008010010,872⟩]
def gateData103 : Array RowGate := #[
  ⟨[15,14,11,11,10],0x3,0x14008010010,873⟩,
  ⟨[15,14,11,11,11],0x3,0x88008010010,874⟩,
  ⟨[15,14,12,10,10],0x3,0x14008010010,875⟩,
  ⟨[15,14,12,11,9],0x3,0x14008010010,876⟩,
  ⟨[15,14,12,11,10],0x3,0x88008010010,877⟩,
  ⟨[15,14,12,11,11],0x3,0x14008010010,878⟩,
  ⟨[15,14,12,12,8],0x3,0x14008010010,879⟩,
  ⟨[15,14,12,12,9],0x3,0x88008010010,880⟩,
  ⟨[15,14,12,12,10],0x3,0x14008010010,881⟩,
  ⟨[15,14,13,10,10],0x3,0x88008010010,884⟩,
  ⟨[15,14,13,11,9],0x3,0x14008010010,885⟩,
  ⟨[15,14,13,11,10],0x3,0x14008010010,886⟩,
  ⟨[15,14,13,12,8],0x3,0x14008010010,888⟩,
  ⟨[15,14,13,12,9],0x3,0x14008010010,889⟩,
  ⟨[15,14,13,13,8],0x3,0x14008010010,893⟩,
  ⟨[15,14,14,10,10],0x3,0x14008010010,899⟩]
def gateData104 : Array RowGate := #[
  ⟨[15,14,14,11,9],0x3,0x14008010010,900⟩,
  ⟨[15,14,14,12,8],0x3,0x14008010010,903⟩,
  ⟨[15,15,10,10,10],0x3,0x14008010010,922⟩,
  ⟨[15,15,11,10,10],0x3,0x88008010010,923⟩,
  ⟨[15,15,11,11,9],0x3,0x88008010010,924⟩,
  ⟨[15,15,11,11,10],0x3,0x88008010010,925⟩,
  ⟨[15,15,11,11,11],0x3,0x88008010010,926⟩,
  ⟨[15,15,12,10,10],0x3,0x88008010010,927⟩,
  ⟨[15,15,12,11,9],0x3,0x88008010010,928⟩,
  ⟨[15,15,12,11,10],0x3,0x88008010010,929⟩,
  ⟨[15,15,12,12,8],0x3,0x88008010010,931⟩,
  ⟨[15,15,12,12,9],0x3,0x88008010010,932⟩,
  ⟨[15,15,13,10,10],0x3,0x88008010010,936⟩,
  ⟨[15,15,13,11,9],0x3,0x14008010010,937⟩,
  ⟨[15,15,13,12,8],0x3,0x14008010010,940⟩,
  ⟨[16,10,10,10,10],0x4,0x2004008010010,821⟩]
def gateData105 : Array RowGate := #[
  ⟨[16,11,10,10,10],0x4,0xa004008010010,822⟩,
  ⟨[16,11,11,10,10],0x4,0xa004008010010,823⟩,
  ⟨[16,11,11,11,9],0x4,0xa004008010010,824⟩,
  ⟨[16,11,11,11,10],0x4,0xa004008010010,825⟩,
  ⟨[16,11,11,11,11],0x3,0x14008010010,826⟩,
  ⟨[16,12,10,10,10],0x4,0xa004008010010,827⟩,
  ⟨[16,12,11,10,10],0x4,0xa014008010010,828⟩,
  ⟨[16,12,11,11,9],0x4,0xa014008010010,829⟩,
  ⟨[16,12,11,11,10],0x3,0x14008010010,830⟩,
  ⟨[16,12,11,11,11],0x3,0x14008010010,831⟩,
  ⟨[16,12,12,10,10],0x3,0x14008010010,832⟩,
  ⟨[16,12,12,11,9],0x3,0x14008010010,833⟩,
  ⟨[16,12,12,11,10],0x3,0x14008010010,834⟩,
  ⟨[16,12,12,12,8],0x3,0x14008010010,836⟩,
  ⟨[16,12,12,12,9],0x3,0x14008010010,837⟩,
  ⟨[16,13,10,10,10],0x4,0xa014008010010,841⟩]
def gateData106 : Array RowGate := #[
  ⟨[16,13,11,10,10],0x3,0x14008010010,842⟩,
  ⟨[16,13,11,11,9],0x3,0x14008010010,843⟩,
  ⟨[16,13,11,11,10],0x3,0x14008010010,844⟩,
  ⟨[16,13,12,10,10],0x3,0x14008010010,846⟩,
  ⟨[16,13,12,11,9],0x3,0x14008010010,847⟩,
  ⟨[16,13,12,12,8],0x3,0x14008010010,850⟩,
  ⟨[16,14,10,10,10],0x3,0x14008010010,870⟩,
  ⟨[16,14,11,10,10],0x3,0x14008010010,871⟩,
  ⟨[16,14,11,11,9],0x3,0x14008010010,872⟩,
  ⟨[16,15,10,10,10],0x3,0x14008010010,922⟩,
  ⟨[17,10,10,10,10],0x4,0xa004008010010,821⟩,
  ⟨[17,11,10,10,10],0x4,0xa004008010010,822⟩,
  ⟨[17,11,11,10,10],0x4,0xa004008010010,823⟩,
  ⟨[17,11,11,11,9],0x4,0xa004008010010,824⟩,
  ⟨[17,12,10,10,10],0x4,0xa004008010010,827⟩,
  ⟨[10,10,10,10,10,10],0x44,0x9e00a01400801004c0020,1436⟩]
def gateData107 : Array RowGate := #[
  ⟨[11,10,10,10,10,10],0x3,0x14008010010,1436⟩,
  ⟨[11,11,10,10,10,10],0x3,0x14008010010,1437⟩,
  ⟨[11,11,11,10,10,10],0x3,0x14008010010,1438⟩,
  ⟨[11,11,11,11,10,10],0x3,0x14008010010,1439⟩,
  ⟨[11,11,11,11,11,9],0x3,0x14008010010,1440⟩,
  ⟨[11,11,11,11,11,11],0x2,0x28010010,1442⟩,
  ⟨[11,12,11,11,11,11],0x2,0x110010010,1448⟩,
  ⟨[11,13,11,11,11,11],0x2,0x28010010,1473⟩,
  ⟨[11,14,11,11,11,11],0x2,0x28010010,1521⟩,
  ⟨[12,10,10,10,10,10],0x3,0x88008010010,1436⟩,
  ⟨[12,11,10,10,10,10],0x3,0x14008010010,1437⟩,
  ⟨[12,11,11,10,10,10],0x3,0x14008010010,1438⟩,
  ⟨[12,11,11,11,10,10],0x3,0x14008010010,1439⟩,
  ⟨[12,11,11,11,11,9],0x3,0x14008010010,1440⟩,
  ⟨[12,11,11,11,11,10],0x2,0x8010010,1441⟩,
  ⟨[12,11,11,11,11,11],0x2,0x28010010,1442⟩]
def gateData108 : Array RowGate := #[
  ⟨[12,12,10,10,10,10],0x3,0x14008010010,1443⟩,
  ⟨[12,12,11,10,10,10],0x3,0x14008010010,1444⟩,
  ⟨[12,12,11,11,10,10],0x2,0x28010010,1445⟩,
  ⟨[12,12,11,11,11,9],0x2,0x28010010,1446⟩,
  ⟨[12,12,11,11,11,10],0x2,0x28010010,1447⟩,
  ⟨[12,12,11,11,11,11],0x2,0x110010010,1448⟩,
  ⟨[12,12,12,10,10,10],0x2,0x28010010,1449⟩,
  ⟨[12,12,12,11,10,10],0x2,0x28010010,1450⟩,
  ⟨[12,12,12,11,11,9],0x2,0x28010010,1451⟩,
  ⟨[12,12,12,11,11,10],0x2,0x110010010,1452⟩,
  ⟨[12,12,12,11,11,11],0x2,0x110010010,1453⟩,
  ⟨[12,12,12,12,10,10],0x2,0x110010010,1454⟩,
  ⟨[12,12,12,12,11,9],0x2,0x110010010,1455⟩,
  ⟨[12,12,12,12,11,10],0x2,0x110010010,1456⟩,
  ⟨[12,12,12,12,12,8],0x2,0x28010010,1458⟩,
  ⟨[12,12,12,12,12,9],0x2,0x8010010,1459⟩]
def gateData109 : Array RowGate := #[
  ⟨[13,10,10,10,10,10],0x3,0x88008010010,1436⟩,
  ⟨[13,11,10,10,10,10],0x3,0x88008010010,1437⟩,
  ⟨[13,11,11,10,10,10],0x3,0x14008010010,1438⟩,
  ⟨[13,11,11,11,10,10],0x2,0x8010010,1439⟩,
  ⟨[13,11,11,11,11,9],0x2,0x8010010,1440⟩,
  ⟨[13,11,11,11,11,10],0x2,0x8010010,1441⟩,
  ⟨[13,12,10,10,10,10],0x3,0x14008010010,1443⟩,
  ⟨[13,12,11,10,10,10],0x2,0x8010010,1444⟩,
  ⟨[13,12,11,11,10,10],0x2,0x28010010,1445⟩,
  ⟨[13,12,11,11,11,9],0x2,0x28010010,1446⟩,
  ⟨[13,12,12,10,10,10],0x2,0x28010010,1449⟩,
  ⟨[13,13,10,10,10,10],0x2,0x28010010,1468⟩,
  ⟨[13,13,11,10,10,10],0x2,0x8010010,1469⟩,
  ⟨[14,10,10,10,10,10],0x3,0x88008010010,1436⟩,
  ⟨[14,11,10,10,10,10],0x3,0x88028010010,1437⟩,
  ⟨[10,10,10,10,10,10,10],0x2,0x28010010,1711⟩]
def gateData110 : Array RowGate := #[
  ⟨[11,10,10,10,10,10,10],0x2,0x28010010,1711⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 1761
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [183,183,183,183,183,183,183,183,183,2,201,201,201,201,201,201,201,201,2,216,216,216,216,216,216,2,228,228,228,228,228,2,237,237,237,2,243,243,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [564,564,564,564,564,564,564,98,641,641,641,641,641,98,716,716,716,716,98,777,777,98,813,98,98,98,98,98,98,98,98,98,98,98,98,3,651,651,651,651,651,113,723,723,723,113,781,781,113,113,113,113,113,113,113,113,113,113,113,113,113,3,729,729,729,129,784,129,129,129,129,129,129,129,129,129,129,129,129,3,786,146,146,146,146,146,146,146,146,146,146,146,146,3,164,164,164,164,164,164,164,164,164,164,3,184,184,184,184,184,184,184,184,184,3,202,202,202,202,202,202,202,3,217,217,217,217,217,217,3,229,229,229,229,3,238,238,238,3,244,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [1121,1121,1121,1121,362,1235,1235,1235,362,1354,362,362,362,362,362,362,362,362,362,362,62,1263,1263,405,1368,405,405,405,405,405,405,405,405,405,405,62,460,460,460,460,460,460,460,460,460,62,528,528,528,528,528,528,528,528,62,609,609,609,609,609,609,62,692,692,692,692,692,62,762,762,762,62,807,807,62,62,62,62,62,62,62,62,62,62,62,62,62,4,1267,1267,416,416,416,416,416,416,416,416,416,416,73,471,471,471,471,471,471,471,471,471,73,539,539,539,539,539,539,539,73,620,620,620,620,620,620,73,701,701,701,701,73,768,768,768,73,810,73,73,73,73,73,73,73,73,73,73,73,73,73,4,483,483,483,483,483,483,483,483,85,551,551,551,551,551,551,551,85,631,631,631,631,631,85,709,709,709,709,85,773,773,85,812,85,85,85,85,85,85,85,85,85,85,85,85,4,565,565,565,565,565,565,99,642,642,642,642,642,99,717,717,717,99,778,778,99,99,99,99,99,99,99,99,99,99,99,99,99,4,652,652,652,652,114,724,724,724,114,782,114,114,114,114,114,114,114,114,114,114,114,114,4,730,730,130,785,130,130,130,130,130,130,130,130,130,130,130,130,4,147,147,147,147,147,147,147,147,147,147,147,4,165,165,165,165,165,165,165,165,165,165,4,185,185,185,185,185,185,185,185,4,203,203,203,203,203,203,203,4,218,218,218,218,218,4,230,230,230,230,4,239,239,4,245,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [1600,1600,914,914,914,914,914,914,914,914,914,290,966,966,966,966,966,966,966,290,1050,1050,1050,1050,1050,1050,290,1173,1173,1173,1173,290,1313,1313,1313,290,1410,290,290,290,290,290,290,290,290,290,290,290,45,989,989,989,989,989,989,989,313,1073,1073,1073,1073,1073,313,1196,1196,1196,1196,313,1331,1331,313,1418,313,313,313,313,313,313,313,313,313,313,45,1105,1105,1105,1105,1105,345,1224,1224,1224,345,1349,1349,345,345,345,345,345,345,345,345,345,345,345,45,1254,1254,1254,388,1365,388,388,388,388,388,388,388,388,388,388,45,1375,443,443,443,443,443,443,443,443,443,443,45,511,511,511,511,511,511,511,511,45,592,592,592,592,592,592,592,45,675,675,675,675,675,45,749,749,749,749,45,800,800,45,820,45,45,45,45,45,45,45,45,45,45,45,45,45,5,997,997,997,997,997,997,321,1081,1081,1081,1081,1081,321,1203,1203,1203,321,1335,1335,321,321,321,321,321,321,321,321,321,321,321,53,1113,1113,1113,1113,353,1230,1230,1230,353,1352,353,353,353,353,353,353,353,353,353,353,53,1259,1259,396,1367,396,396,396,396,396,396,396,396,396,396,53,451,451,451,451,451,451,451,451,451,53,519,519,519,519,519,519,519,519,53,600,600,600,600,600,600,53,683,683,683,683,683,53,756,756,756,53,804,804,53,53,53,53,53,53,53,53,53,53,53,53,53,5,1122,1122,1122,1122,363,1236,1236,363,1355,363,363,363,363,363,363,363,363,363,363,63,1264,1264,406,406,406,406,406,406,406,406,406,406,63,461,461,461,461,461,461,461,461,461,63,529,529,529,529,529,529,529,63,610,610,610,610,610,610,63,693,693,693,693,63,763,763,763,63,808,63,63,63,63,63,63,63,63,63,63,63,63,63,5,1268,417,417,417,417,417,417,417,417,417,417,74,472,472,472,472,472,472,472,472,74,540,540,540,540,540,540,540,74,621,621,621,621,621,74,702,702,702,702,74,769,769,74,811,74,74,74,74,74,74,74,74,74,74,74,74,5,484,484,484,484,484,484,484,484,86,552,552,552,552,552,552,86,632,632,632,632,632,86,710,710,710,86,774,774,86,86,86,86,86,86,86,86,86,86,86,86,86,5,566,566,566,566,566,566,100,643,643,643,643,100,718,718,718,100,779,100,100,100,100,100,100,100,100,100,100,100,100,5,653,653,653,653,115,725,725,115,783,115,115,115,115,115,115,115,115,115,115,115,115,5,731,731,131,131,131,131,131,131,131,131,131,131,131,131,5,148,148,148,148,148,148,148,148,148,148,148,5,166,166,166,166,166,166,166,166,166,5,186,186,186,186,186,186,186,186,5,204,204,204,204,204,204,5,219,219,219,219,219,5,231,231,231,5,240,240,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [1742,1458,1458,1458,1458,1458,1458,1458,836,1483,1483,1483,1483,1483,1483,836,1531,1531,1531,1531,836,1618,1618,1618,836,1693,836,836,836,836,836,836,836,836,836,255,1497,1497,1497,1497,1497,850,1545,1545,1545,1545,850,1632,1632,850,1701,850,850,850,850,850,850,850,850,850,255,1572,1572,1572,879,1654,1654,879,879,879,879,879,879,879,879,879,255,1674,931,931,931,931,931,931,931,931,931,255,1015,1015,1015,1015,1015,1015,1015,255,1138,1138,1138,1138,1138,1138,255,1279,1279,1279,1279,255,1385,1385,1385,255,1430,255,255,255,255,255,255,255,255,255,255,255,34,1506,1506,1506,1506,1506,859,1554,1554,1554,859,1640,1640,859,859,859,859,859,859,859,859,859,264,1581,1581,1581,888,1660,888,888,888,888,888,888,888,888,888,264,1678,940,940,940,940,940,940,940,940,264,1024,1024,1024,1024,1024,1024,1024,264,1147,1147,1147,1147,1147,264,1288,1288,1288,1288,264,1394,1394,264,1434,264,264,264,264,264,264,264,264,264,264,264,34,1593,1593,903,1665,903,903,903,903,903,903,903,903,279,955,955,955,955,955,955,955,955,279,1039,1039,1039,1039,1039,1039,279,1162,1162,1162,1162,1162,279,1303,1303,1303,279,1405,1405,279,279,279,279,279,279,279,279,279,279,279,34,978,978,978,978,978,978,978,302,1062,1062,1062,1062,1062,1062,302,1185,1185,1185,1185,302,1322,1322,1322,302,1415,302,302,302,302,302,302,302,302,302,302,302,34,1094,1094,1094,1094,1094,334,1213,1213,1213,1213,334,1342,1342,334,1421,334,334,334,334,334,334,334,334,334,334,34,1244,1244,1244,377,1360,1360,377,377,377,377,377,377,377,377,377,377,377,34,1372,432,432,432,432,432,432,432,432,432,432,34,500,500,500,500,500,500,500,500,500,34,581,581,581,581,581,581,581,34,664,664,664,664,664,664,34,738,738,738,738,34,791,791,791,34,817,34,34,34,34,34,34,34,34,34,34,34,34,34,6,1510,1510,1510,1510,864,1558,1558,1558,864,1643,864,864,864,864,864,864,864,864,864,269,1585,1585,893,1662,893,893,893,893,893,893,893,893,269,945,945,945,945,945,945,945,945,269,1029,1029,1029,1029,1029,1029,269,1152,1152,1152,1152,1152,269,1293,1293,1293,269,1398,1398,269,269,269,269,269,269,269,269,269,269,269,39,1597,1597,908,908,908,908,908,908,908,908,908,284,960,960,960,960,960,960,960,284,1044,1044,1044,1044,1044,1044,284,1167,1167,1167,1167,284,1308,1308,1308,284,1408,284,284,284,284,284,284,284,284,284,284,284,39,983,983,983,983,983,983,983,307,1067,1067,1067,1067,1067,307,1190,1190,1190,1190,307,1327,1327,307,1417,307,307,307,307,307,307,307,307,307,307,39,1099,1099,1099,1099,1099,339,1218,1218,1218,339,1346,1346,339,339,339,339,339,339,339,339,339,339,339,39,1249,1249,1249,382,1363,382,382,382,382,382,382,382,382,382,382,39,1374,437,437,437,437,437,437,437,437,437,437,39,505,505,505,505,505,505,505,505,39,586,586,586,586,586,586,586,39,669,669,669,669,669,39,743,743,743,743,39,796,796,39,819,39,39,39,39,39,39,39,39,39,39,39,39,39,6,1601,915,915,915,915,915,915,915,915,291,967,967,967,967,967,967,967,291,1051,1051,1051,1051,1051,291,1174,1174,1174,1174,291,1314,1314,291,1411,291,291,291,291,291,291,291,291,291,291,46,990,990,990,990,990,990,314,1074,1074,1074,1074,1074,314,1197,1197,1197,314,1332,1332,314,314,314,314,314,314,314,314,314,314,314,46,1106,1106,1106,1106,346,1225,1225,1225,346,1350,346,346,346,346,346,346,346,346,346,346,46,1255,1255,389,1366,389,389,389,389,389,389,389,389,389,389,46,444,444,444,444,444,444,444,444,444,46,512,512,512,512,512,512,512,512,46,593,593,593,593,593,593,46,676,676,676,676,676,46,750,750,750,46,801,801,46,46,46,46,46,46,46,46,46,46,46,46,46,6,998,998,998,998,998,998,322,1082,1082,1082,1082,322,1204,1204,1204,322,1336,322,322,322,322,322,322,322,322,322,322,54,1114,1114,1114,1114,354,1231,1231,354,1353,354,354,354,354,354,354,354,354,354,354,54,1260,1260,397,397,397,397,397,397,397,397,397,397,54,452,452,452,452,452,452,452,452,452,54,520,520,520,520,520,520,520,54,601,601,601,601,601,601,54,684,684,684,684,54,757,757,757,54,805,54,54,54,54,54,54,54,54,54,54,54,54,54,6,1123,1123,1123,364,1237,1237,364,364,364,364,364,364,364,364,364,364,64,1265,407,407,407,407,407,407,407,407,407,407,64,462,462,462,462,462,462,462,462,64,530,530,530,530,530,530,530,64,611,611,611,611,611,64,694,694,694,694,64,764,764,64,809,64,64,64,64,64,64,64,64,64,64,64,64,6,1269,418,418,418,418,418,418,418,418,418,75,473,473,473,473,473,473,473,473,75,541,541,541,541,541,541,75,622,622,622,622,622,75,703,703,703,75,770,770,75,75,75,75,75,75,75,75,75,75,75,75,75,6,485,485,485,485,485,485,485,87,553,553,553,553,553,553,87,633,633,633,633,87,711,711,711,87,775,87,87,87,87,87,87,87,87,87,87,87,87,6,567,567,567,567,567,101,644,644,644,644,101,719,719,101,780,101,101,101,101,101,101,101,101,101,101,101,101,6,654,654,654,116,726,726,116,116,116,116,116,116,116,116,116,116,116,116,6,732,132,132,132,132,132,132,132,132,132,132,132,132,6,149,149,149,149,149,149,149,149,149,149,6,167,167,167,167,167,167,167,167,167,6,187,187,187,187,187,187,187,6,205,205,205,205,205,205,6,220,220,220,220,6,232,232,232,6,241,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [1716,1716,1716,1716,1440,1725,1725,1725,1440,1748,1440,1440,1440,1440,1440,1440,1440,1440,824,1731,1731,1446,1753,1446,1446,1446,1446,1446,1446,1446,824,1471,1471,1471,1471,1471,1471,1471,824,1519,1519,1519,1519,1519,824,1606,1606,1606,1606,824,1682,1682,824,1709,824,824,824,824,824,824,824,824,824,248,1736,1736,1451,1451,1451,1451,1451,1451,1451,1451,829,1476,1476,1476,1476,1476,1476,829,1524,1524,1524,1524,1524,829,1611,1611,1611,829,1687,1687,829,829,829,829,829,829,829,829,829,829,248,1490,1490,1490,1490,1490,1490,843,1538,1538,1538,1538,843,1625,1625,1625,843,1697,843,843,843,843,843,843,843,843,843,248,1565,1565,1565,1565,872,1647,1647,872,1704,872,872,872,872,872,872,872,872,872,248,1668,1668,924,924,924,924,924,924,924,924,924,248,1008,1008,1008,1008,1008,1008,1008,1008,248,1131,1131,1131,1131,1131,1131,248,1272,1272,1272,1272,1272,248,1378,1378,1378,248,1424,1424,248,248,248,248,248,248,248,248,248,248,248,248,31,1740,1455,1455,1455,1455,1455,1455,1455,833,1480,1480,1480,1480,1480,1480,833,1528,1528,1528,1528,833,1615,1615,1615,833,1691,833,833,833,833,833,833,833,833,833,252,1494,1494,1494,1494,1494,847,1542,1542,1542,1542,847,1629,1629,847,1700,847,847,847,847,847,847,847,847,847,252,1569,1569,1569,876,1651,1651,876,876,876,876,876,876,876,876,876,252,1672,928,928,928,928,928,928,928,928,928,252,1012,1012,1012,1012,1012,1012,1012,252,1135,1135,1135,1135,1135,1135,252,1276,1276,1276,1276,252,1382,1382,1382,252,1428,252,252,252,252,252,252,252,252,252,252,252,31,1503,1503,1503,1503,1503,856,1551,1551,1551,856,1637,1637,856,856,856,856,856,856,856,856,856,261,1578,1578,1578,885,1658,885,885,885,885,885,885,885,885,885,261,1677,937,937,937,937,937,937,937,937,261,1021,1021,1021,1021,1021,1021,1021,261,1144,1144,1144,1144,1144,261,1285,1285,1285,1285,261,1391,1391,261,1433,261,261,261,261,261,261,261,261,261,261,261,31,1590,1590,900,1664,900,900,900,900,900,900,900,900,276,952,952,952,952,952,952,952,952,276,1036,1036,1036,1036,1036,1036,276,1159,1159,1159,1159,1159,276,1300,1300,1300,276,1402,1402,276,276,276,276,276,276,276,276,276,276,276,31,975,975,975,975,975,975,975,299,1059,1059,1059,1059,1059,1059,299,1182,1182,1182,1182,299,1319,1319,1319,299,1413,299,299,299,299,299,299,299,299,299,299,299,31,1091,1091,1091,1091,1091,331,1210,1210,1210,1210,331,1339,1339,331,1420,331,331,331,331,331,331,331,331,331,331,31,1241,1241,1241,374,1357,1357,374,374,374,374,374,374,374,374,374,374,374,31,1370,429,429,429,429,429,429,429,429,429,429,31,497,497,497,497,497,497,497,497,497,31,578,578,578,578,578,578,578,31,661,661,661,661,661,661,31,735,735,735,735,31,788,788,788,31,815,31,31,31,31,31,31,31,31,31,31,31,31,31,7,1743,1459,1459,1459,1459,1459,1459,1459,837,1484,1484,1484,1484,1484,837,1532,1532,1532,1532,837,1619,1619,837,1694,837,837,837,837,837,837,837,837,837,256,1498,1498,1498,1498,1498,851,1546,1546,1546,851,1633,1633,851,851,851,851,851,851,851,851,851,256,1573,1573,1573,880,1655,880,880,880,880,880,880,880,880,880,256,1675,932,932,932,932,932,932,932,932,256,1016,1016,1016,1016,1016,1016,1016,256,1139,1139,1139,1139,1139,256,1280,1280,1280,1280,256,1386,1386,256,1431,256,256,256,256,256,256,256,256,256,256,256,35,1507,1507,1507,1507,860,1555,1555,1555,860,1641,860,860,860,860,860,860,860,860,860,265,1582,1582,889,1661,889,889,889,889,889,889,889,889,265,941,941,941,941,941,941,941,941,265,1025,1025,1025,1025,1025,1025,265,1148,1148,1148,1148,1148,265,1289,1289,1289,265,1395,1395,265,265,265,265,265,265,265,265,265,265,265,35,1594,1594,904,904,904,904,904,904,904,904,904,280,956,956,956,956,956,956,956,280,1040,1040,1040,1040,1040,1040,280,1163,1163,1163,1163,280,1304,1304,1304,280,1406,280,280,280,280,280,280,280,280,280,280,280,35,979,979,979,979,979,979,979,303,1063,1063,1063,1063,1063,303,1186,1186,1186,1186,303,1323,1323,303,1416,303,303,303,303,303,303,303,303,303,303,35,1095,1095,1095,1095,1095,335,1214,1214,1214,335,1343,1343,335,335,335,335,335,335,335,335,335,335,335,35,1245,1245,1245,378,1361,378,378,378,378,378,378,378,378,378,378,35,1373,433,433,433,433,433,433,433,433,433,433,35,501,501,501,501,501,501,501,501,35,582,582,582,582,582,582,582,35,665,665,665,665,665,35,739,739,739,739,35,792,792,35,818,35,35,35,35,35,35,35,35,35,35,35,35,35,7,1511,1511,1511,1511,865,1559,1559,865,1644,865,865,865,865,865,865,865,865,270,1586,1586,894,894,894,894,894,894,894,894,894,270,946,946,946,946,946,946,946,270,1030,1030,1030,1030,1030,1030,270,1153,1153,1153,1153,270,1294,1294,1294,270,1399,270,270,270,270,270,270,270,270,270,270,270,40,1598,909,909,909,909,909,909,909,909,285,961,961,961,961,961,961,961,285,1045,1045,1045,1045,1045,285,1168,1168,1168,1168,285,1309,1309,285,1409,285,285,285,285,285,285,285,285,285,285,40,984,984,984,984,984,984,308,1068,1068,1068,1068,1068,308,1191,1191,1191,308,1328,1328,308,308,308,308,308,308,308,308,308,308,308,40,1100,1100,1100,1100,340,1219,1219,1219,340,1347,340,340,340,340,340,340,340,340,340,340,40,1250,1250,383,1364,383,383,383,383,383,383,383,383,383,383,40,438,438,438,438,438,438,438,438,438,40,506,506,506,506,506,506,506,506,40,587,587,587,587,587,587,40,670,670,670,670,670,40,744,744,744,40,797,797,40,40,40,40,40,40,40,40,40,40,40,40,40,7,1602,916,916,916,916,916,916,916,916,292,968,968,968,968,968,968,292,1052,1052,1052,1052,1052,292,1175,1175,1175,292,1315,1315,292,292,292,292,292,292,292,292,292,292,292,47,991,991,991,991,991,991,315,1075,1075,1075,1075,315,1198,1198,1198,315,1333,315,315,315,315,315,315,315,315,315,315,47,1107,1107,1107,1107,347,1226,1226,347,1351,347,347,347,347,347,347,347,347,347,347,47,1256,1256,390,390,390,390,390,390,390,390,390,390,47,445,445,445,445,445,445,445,445,445,47,513,513,513,513,513,513,513,47,594,594,594,594,594,594,47,677,677,677,677,47,751,751,751,47,802,47,47,47,47,47,47,47,47,47,47,47,47,47,7,999,999,999,999,999,323,1083,1083,1083,1083,323,1205,1205,323,1337,323,323,323,323,323,323,323,323,323,323,55,1115,1115,1115,355,1232,1232,355,355,355,355,355,355,355,355,355,355,55,1261,398,398,398,398,398,398,398,398,398,398,55,453,453,453,453,453,453,453,453,55,521,521,521,521,521,521,521,55,602,602,602,602,602,55,685,685,685,685,55,758,758,55,806,55,55,55,55,55,55,55,55,55,55,55,55,7,1124,1124,1124,365,1238,365,365,365,365,365,365,365,365,365,365,65,1266,408,408,408,408,408,408,408,408,408,65,463,463,463,463,463,463,463,463,65,531,531,531,531,531,531,65,612,612,612,612,612,65,695,695,695,65,765,765,65,65,65,65,65,65,65,65,65,65,65,65,65,7,419,419,419,419,419,419,419,419,419,76,474,474,474,474,474,474,474,76,542,542,542,542,542,542,76,623,623,623,623,76,704,704,704,76,771,76,76,76,76,76,76,76,76,76,76,76,76,7,486,486,486,486,486,486,486,88,554,554,554,554,554,88,634,634,634,634,88,712,712,88,776,88,88,88,88,88,88,88,88,88,88,88,88,7,568,568,568,568,568,102,645,645,645,102,720,720,102,102,102,102,102,102,102,102,102,102,102,102,7,655,655,655,117,727,117,117,117,117,117,117,117,117,117,117,117,117,7,733,133,133,133,133,133,133,133,133,133,133,133,7,150,150,150,150,150,150,150,150,150,150,7,168,168,168,168,168,168,168,168,7,188,188,188,188,188,188,188,7,206,206,206,206,206,7,221,221,221,221,7,233,233,7,242,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [1759,1759,1711,1760,1711,1711,1711,1711,1711,1711,1436,1712,1712,1712,1712,1712,1712,1436,1721,1721,1721,1721,1436,1744,1744,1744,1436,1757,1436,1436,1436,1436,1436,1436,1436,1436,821,1713,1713,1713,1713,1713,1437,1722,1722,1722,1722,1437,1745,1745,1437,1758,1437,1437,1437,1437,1437,1437,1437,1437,821,1728,1728,1728,1443,1750,1750,1443,1443,1443,1443,1443,1443,1443,1443,821,1755,1468,1468,1468,1468,1468,1468,1468,1468,821,1516,1516,1516,1516,1516,1516,821,1603,1603,1603,1603,1603,821,1679,1679,1679,821,1706,1706,821,821,821,821,821,821,821,821,821,821,246,1714,1714,1714,1714,1714,1438,1723,1723,1723,1438,1746,1746,1438,1438,1438,1438,1438,1438,1438,1438,822,1729,1729,1729,1444,1751,1444,1444,1444,1444,1444,1444,1444,1444,822,1756,1469,1469,1469,1469,1469,1469,1469,822,1517,1517,1517,1517,1517,1517,822,1604,1604,1604,1604,822,1680,1680,1680,822,1707,822,822,822,822,822,822,822,822,822,822,246,1734,1734,1449,1754,1449,1449,1449,1449,1449,1449,1449,827,1474,1474,1474,1474,1474,1474,1474,827,1522,1522,1522,1522,1522,827,1609,1609,1609,1609,827,1685,1685,827,1710,827,827,827,827,827,827,827,827,827,246,1488,1488,1488,1488,1488,1488,841,1536,1536,1536,1536,1536,841,1623,1623,1623,841,1695,1695,841,841,841,841,841,841,841,841,841,841,246,1563,1563,1563,1563,870,1645,1645,1645,870,1702,870,870,870,870,870,870,870,870,870,246,1666,1666,922,1705,922,922,922,922,922,922,922,922,922,246,1006,1006,1006,1006,1006,1006,1006,1006,246,1129,1129,1129,1129,1129,1129,1129,246,1270,1270,1270,1270,1270,246,1376,1376,1376,1376,246,1422,1422,246,1435,246,246,246,246,246,246,246,246,246,246,246,30,1715,1715,1715,1715,1439,1724,1724,1724,1439,1747,1439,1439,1439,1439,1439,1439,1439,1439,823,1730,1730,1445,1752,1445,1445,1445,1445,1445,1445,1445,823,1470,1470,1470,1470,1470,1470,1470,823,1518,1518,1518,1518,1518,823,1605,1605,1605,1605,823,1681,1681,823,1708,823,823,823,823,823,823,823,823,823,247,1735,1735,1450,1450,1450,1450,1450,1450,1450,1450,828,1475,1475,1475,1475,1475,1475,828,1523,1523,1523,1523,1523,828,1610,1610,1610,828,1686,1686,828,828,828,828,828,828,828,828,828,828,247,1489,1489,1489,1489,1489,1489,842,1537,1537,1537,1537,842,1624,1624,1624,842,1696,842,842,842,842,842,842,842,842,842,247,1564,1564,1564,1564,871,1646,1646,871,1703,871,871,871,871,871,871,871,871,871,247,1667,1667,923,923,923,923,923,923,923,923,923,247,1007,1007,1007,1007,1007,1007,1007,1007,247,1130,1130,1130,1130,1130,1130,247,1271,1271,1271,1271,1271,247,1377,1377,1377,247,1423,1423,247,247,247,247,247,247,247,247,247,247,247,247,30,1739,1454,1454,1454,1454,1454,1454,1454,832,1479,1479,1479,1479,1479,1479,832,1527,1527,1527,1527,832,1614,1614,1614,832,1690,832,832,832,832,832,832,832,832,832,251,1493,1493,1493,1493,1493,846,1541,1541,1541,1541,846,1628,1628,846,1699,846,846,846,846,846,846,846,846,846,251,1568,1568,1568,875,1650,1650,875,875,875,875,875,875,875,875,875,251,1671,927,927,927,927,927,927,927,927,927,251,1011,1011,1011,1011,1011,1011,1011,251,1134,1134,1134,1134,1134,1134,251,1275,1275,1275,1275,251,1381,1381,1381,251,1427,251,251,251,251,251,251,251,251,251,251,251,30,1502,1502,1502,1502,1502,855,1550,1550,1550,855,1636,1636,855,855,855,855,855,855,855,855,855,260,1577,1577,1577,884,1657,884,884,884,884,884,884,884,884,884,260,1676,936,936,936,936,936,936,936,936,260,1020,1020,1020,1020,1020,1020,1020,260,1143,1143,1143,1143,1143,260,1284,1284,1284,1284,260,1390,1390,260,1432,260,260,260,260,260,260,260,260,260,260,260,30,1589,1589,899,1663,899,899,899,899,899,899,899,899,275,951,951,951,951,951,951,951,951,275,1035,1035,1035,1035,1035,1035,275,1158,1158,1158,1158,1158,275,1299,1299,1299,275,1401,1401,275,275,275,275,275,275,275,275,275,275,275,30,974,974,974,974,974,974,974,298,1058,1058,1058,1058,1058,1058,298,1181,1181,1181,1181,298,1318,1318,1318,298,1412,298,298,298,298,298,298,298,298,298,298,298,30,1090,1090,1090,1090,1090,330,1209,1209,1209,1209,330,1338,1338,330,1419,330,330,330,330,330,330,330,330,330,330,30,1240,1240,1240,373,1356,1356,373,373,373,373,373,373,373,373,373,373,373,30,1369,428,428,428,428,428,428,428,428,428,428,30,496,496,496,496,496,496,496,496,496,30,577,577,577,577,577,577,577,30,660,660,660,660,660,660,30,734,734,734,734,30,787,787,787,30,814,30,30,30,30,30,30,30,30,30,30,30,30,30,8,1717,1718,1719,1720,1441,1726,1726,1441,1749,1441,1441,1441,1441,1441,1441,1441,825,1732,1732,1447,1447,1447,1447,1447,1447,1447,1447,825,1472,1472,1472,1472,1472,1472,825,1520,1520,1520,1520,1520,825,1607,1607,1607,825,1683,1683,825,825,825,825,825,825,825,825,825,825,249,1737,1452,1452,1452,1452,1452,1452,1452,830,1477,1477,1477,1477,1477,1477,830,1525,1525,1525,1525,830,1612,1612,1612,830,1688,830,830,830,830,830,830,830,830,830,249,1491,1491,1491,1491,1491,844,1539,1539,1539,1539,844,1626,1626,844,1698,844,844,844,844,844,844,844,844,844,249,1566,1566,1566,873,1648,1648,873,873,873,873,873,873,873,873,873,249,1669,925,925,925,925,925,925,925,925,925,249,1009,1009,1009,1009,1009,1009,1009,249,1132,1132,1132,1132,1132,1132,249,1273,1273,1273,1273,249,1379,1379,1379,249,1425,249,249,249,249,249,249,249,249,249,249,249,32,1741,1456,1456,1456,1456,1456,1456,1456,834,1481,1481,1481,1481,1481,834,1529,1529,1529,1529,834,1616,1616,834,1692,834,834,834,834,834,834,834,834,834,253,1495,1495,1495,1495,1495,848,1543,1543,1543,848,1630,1630,848,848,848,848,848,848,848,848,848,253,1570,1570,1570,877,1652,877,877,877,877,877,877,877,877,877,253,1673,929,929,929,929,929,929,929,929,253,1013,1013,1013,1013,1013,1013,1013,253,1136,1136,1136,1136,1136,253,1277,1277,1277,1277,253,1383,1383,253,1429,253,253,253,253,253,253,253,253,253,253,253,32,1504,1504,1504,1504,857,1552,1552,1552,857,1638,857,857,857,857,857,857,857,857,857,262,1579,1579,886,1659,886,886,886,886,886,886,886,886,262,938,938,938,938,938,938,938,938,262,1022,1022,1022,1022,1022,1022,262,1145,1145,1145,1145,1145,262,1286,1286,1286,262,1392,1392,262,262,262,262,262,262,262,262,262,262,262,32,1591,1591,901,901,901,901,901,901,901,901,901,277,953,953,953,953,953,953,953,277,1037,1037,1037,1037,1037,1037,277,1160,1160,1160,1160,277,1301,1301,1301,277,1403,277,277,277,277,277,277,277,277,277,277,277,32,976,976,976,976,976,976,976,300,1060,1060,1060,1060,1060,300,1183,1183,1183,1183,300,1320,1320,300,1414,300,300,300,300,300,300,300,300,300,300,32,1092,1092,1092,1092,1092,332,1211,1211,1211,332,1340,1340,332,332,332,332,332,332,332,332,332,332,332,32,1242,1242,1242,375,1358,375,375,375,375,375,375,375,375,375,375,32,1371,430,430,430,430,430,430,430,430,430,430,32,498,498,498,498,498,498,498,498,32,579,579,579,579,579,579,579,32,662,662,662,662,662,32,736,736,736,736,32,789,789,32,816,32,32,32,32,32,32,32,32,32,32,32,32,32,8,1460,1460,1460,1460,1460,1460,838,1485,1485,1485,1485,1485,838,1533,1533,1533,838,1620,1620,838,838,838,838,838,838,838,838,838,257,1499,1499,1499,1499,852,1547,1547,1547,852,1634,852,852,852,852,852,852,852,852,852,257,1574,1574,881,1656,881,881,881,881,881,881,881,881,257,933,933,933,933,933,933,933,933,257,1017,1017,1017,1017,1017,1017,257,1140,1140,1140,1140,1140,257,1281,1281,1281,257,1387,1387,257,257,257,257,257,257,257,257,257,257,257,36,1508,1508,1508,1508,861,1556,1556,861,1642,861,861,861,861,861,861,861,861,266,1583,1583,890,890,890,890,890,890,890,890,890,266,942,942,942,942,942,942,942,266,1026,1026,1026,1026,1026,1026,266,1149,1149,1149,1149,266,1290,1290,1290,266,1396,266,266,266,266,266,266,266,266,266,266,266,36,1595,905,905,905,905,905,905,905,905,281,957,957,957,957,957,957,957,281,1041,1041,1041,1041,1041,281,1164,1164,1164,1164,281,1305,1305,281,1407,281,281,281,281,281,281,281,281,281,281,36,980,980,980,980,980,980,304,1064,1064,1064,1064,1064,304,1187,1187,1187,304,1324,1324,304,304,304,304,304,304,304,304,304,304,304,36,1096,1096,1096,1096,336,1215,1215,1215,336,1344,336,336,336,336,336,336,336,336,336,336,36,1246,1246,379,1362,379,379,379,379,379,379,379,379,379,379,36,434,434,434,434,434,434,434,434,434,36,502,502,502,502,502,502,502,502,36,583,583,583,583,583,583,36,666,666,666,666,666,36,740,740,740,36,793,793,36,36,36,36,36,36,36,36,36,36,36,36,36,8,1512,1512,1512,866,1560,1560,866,866,866,866,866,866,866,866,866,271,1587,895,895,895,895,895,895,895,895,271,947,947,947,947,947,947,947,271,1031,1031,1031,1031,1031,271,1154,1154,1154,1154,271,1295,1295,271,1400,271,271,271,271,271,271,271,271,271,271,41,1599,910,910,910,910,910,910,910,910,286,962,962,962,962,962,962,286,1046,1046,1046,1046,1046,286,1169,1169,1169,286,1310,1310,286,286,286,286,286,286,286,286,286,286,286,41,985,985,985,985,985,985,309,1069,1069,1069,1069,309,1192,1192,1192,309,1329,309,309,309,309,309,309,309,309,309,309,41,1101,1101,1101,1101,341,1220,1220,341,1348,341,341,341,341,341,341,341,341,341,341,41,1251,1251,384,384,384,384,384,384,384,384,384,384,41,439,439,439,439,439,439,439,439,439,41,507,507,507,507,507,507,507,41,588,588,588,588,588,588,41,671,671,671,671,41,745,745,745,41,798,41,41,41,41,41,41,41,41,41,41,41,41,41,8,917,917,917,917,917,917,917,293,969,969,969,969,969,969,293,1053,1053,1053,1053,293,1176,1176,1176,293,1316,293,293,293,293,293,293,293,293,293,293,48,992,992,992,992,992,316,1076,1076,1076,1076,316,1199,1199,316,1334,316,316,316,316,316,316,316,316,316,316,48,1108,1108,1108,348,1227,1227,348,348,348,348,348,348,348,348,348,348,48,1257,391,391,391,391,391,391,391,391,391,391,48,446,446,446,446,446,446,446,446,48,514,514,514,514,514,514,514,48,595,595,595,595,595,48,678,678,678,678,48,752,752,48,803,48,48,48,48,48,48,48,48,48,48,48,48,8,1000,1000,1000,1000,1000,324,1084,1084,1084,324,1206,1206,324,324,324,324,324,324,324,324,324,324,56,1116,1116,1116,356,1233,356,356,356,356,356,356,356,356,356,356,56,1262,399,399,399,399,399,399,399,399,399,56,454,454,454,454,454,454,454,454,56,522,522,522,522,522,522,56,603,603,603,603,603,56,686,686,686,56,759,759,56,56,56,56,56,56,56,56,56,56,56,56,56,8,1125,1125,366,1239,366,366,366,366,366,366,366,366,366,66,409,409,409,409,409,409,409,409,409,66,464,464,464,464,464,464,464,66,532,532,532,532,532,532,66,613,613,613,613,66,696,696,696,66,766,66,66,66,66,66,66,66,66,66,66,66,66,8,420,420,420,420,420,420,420,420,77,475,475,475,475,475,475,475,77,543,543,543,543,543,77,624,624,624,624,77,705,705,77,772,77,77,77,77,77,77,77,77,77,77,77,77,8,487,487,487,487,487,487,89,555,555,555,555,555,89,635,635,635,89,713,713,89,89,89,89,89,89,89,89,89,89,89,89,8,569,569,569,569,103,646,646,646,103,721,103,103,103,103,103,103,103,103,103,103,103,103,8,656,656,118,728,118,118,118,118,118,118,118,118,118,118,118,8,134,134,134,134,134,134,134,134,134,134,134,8,151,151,151,151,151,151,151,151,151,8,169,169,169,169,169,169,169,169,8,189,189,189,189,189,189,8,207,207,207,207,207,8,222,222,222,8,234,234,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [1717,1717,1717,1442,1727,1727,1442,1442,1442,1442,1442,1442,1442,1442,826,1733,1448,1448,1448,1448,1448,1448,1448,826,1473,1473,1473,1473,1473,1473,826,1521,1521,1521,1521,826,1608,1608,1608,826,1684,826,826,826,826,826,826,826,826,826,250,1738,1453,1453,1453,1453,1453,1453,1453,831,1478,1478,1478,1478,1478,831,1526,1526,1526,1526,831,1613,1613,831,1689,831,831,831,831,831,831,831,831,831,250,1492,1492,1492,1492,1492,845,1540,1540,1540,845,1627,1627,845,845,845,845,845,845,845,845,845,250,1567,1567,1567,874,1649,874,874,874,874,874,874,874,874,874,250,1670,926,926,926,926,926,926,926,926,250,1010,1010,1010,1010,1010,1010,1010,250,1133,1133,1133,1133,1133,250,1274,1274,1274,1274,250,1380,1380,250,1426,250,250,250,250,250,250,250,250,250,250,250,33,1457,1457,1457,1457,1457,1457,835,1482,1482,1482,1482,1482,835,1530,1530,1530,835,1617,1617,835,835,835,835,835,835,835,835,835,254,1496,1496,1496,1496,849,1544,1544,1544,849,1631,849,849,849,849,849,849,849,849,849,254,1571,1571,878,1653,878,878,878,878,878,878,878,878,254,930,930,930,930,930,930,930,930,254,1014,1014,1014,1014,1014,1014,254,1137,1137,1137,1137,1137,254,1278,1278,1278,254,1384,1384,254,254,254,254,254,254,254,254,254,254,254,33,1505,1505,1505,1505,858,1553,1553,858,1639,858,858,858,858,858,858,858,858,263,1580,1580,887,887,887,887,887,887,887,887,887,263,939,939,939,939,939,939,939,263,1023,1023,1023,1023,1023,1023,263,1146,1146,1146,1146,263,1287,1287,1287,263,1393,263,263,263,263,263,263,263,263,263,263,263,33,1592,902,902,902,902,902,902,902,902,278,954,954,954,954,954,954,954,278,1038,1038,1038,1038,1038,278,1161,1161,1161,1161,278,1302,1302,278,1404,278,278,278,278,278,278,278,278,278,278,33,977,977,977,977,977,977,301,1061,1061,1061,1061,1061,301,1184,1184,1184,301,1321,1321,301,301,301,301,301,301,301,301,301,301,301,33,1093,1093,1093,1093,333,1212,1212,1212,333,1341,333,333,333,333,333,333,333,333,333,333,33,1243,1243,376,1359,376,376,376,376,376,376,376,376,376,376,33,431,431,431,431,431,431,431,431,431,33,499,499,499,499,499,499,499,499,33,580,580,580,580,580,580,33,663,663,663,663,663,33,737,737,737,33,790,790,33,33,33,33,33,33,33,33,33,33,33,33,33,9,1461,1461,1461,1461,1461,1461,839,1486,1486,1486,1486,839,1534,1534,1534,839,1621,839,839,839,839,839,839,839,839,839,258,1500,1500,1500,1500,853,1548,1548,853,1635,853,853,853,853,853,853,853,853,258,1575,1575,882,882,882,882,882,882,882,882,882,258,934,934,934,934,934,934,934,258,1018,1018,1018,1018,1018,1018,258,1141,1141,1141,1141,258,1282,1282,1282,258,1388,258,258,258,258,258,258,258,258,258,258,258,37,1509,1509,1509,862,1557,1557,862,862,862,862,862,862,862,862,862,267,1584,891,891,891,891,891,891,891,891,267,943,943,943,943,943,943,943,267,1027,1027,1027,1027,1027,267,1150,1150,1150,1150,267,1291,1291,267,1397,267,267,267,267,267,267,267,267,267,267,37,1596,906,906,906,906,906,906,906,906,282,958,958,958,958,958,958,282,1042,1042,1042,1042,1042,282,1165,1165,1165,282,1306,1306,282,282,282,282,282,282,282,282,282,282,282,37,981,981,981,981,981,981,305,1065,1065,1065,1065,305,1188,1188,1188,305,1325,305,305,305,305,305,305,305,305,305,305,37,1097,1097,1097,1097,337,1216,1216,337,1345,337,337,337,337,337,337,337,337,337,337,37,1247,1247,380,380,380,380,380,380,380,380,380,380,37,435,435,435,435,435,435,435,435,435,37,503,503,503,503,503,503,503,37,584,584,584,584,584,584,37,667,667,667,667,37,741,741,741,37,794,37,37,37,37,37,37,37,37,37,37,37,37,37,9,1513,1513,1513,867,1561,867,867,867,867,867,867,867,867,272,1588,896,896,896,896,896,896,896,896,272,948,948,948,948,948,948,272,1032,1032,1032,1032,1032,272,1155,1155,1155,272,1296,1296,272,272,272,272,272,272,272,272,272,272,272,42,911,911,911,911,911,911,911,287,963,963,963,963,963,963,287,1047,1047,1047,1047,287,1170,1170,1170,287,1311,287,287,287,287,287,287,287,287,287,287,42,986,986,986,986,986,310,1070,1070,1070,1070,310,1193,1193,310,1330,310,310,310,310,310,310,310,310,310,310,42,1102,1102,1102,342,1221,1221,342,342,342,342,342,342,342,342,342,342,42,1252,385,385,385,385,385,385,385,385,385,385,42,440,440,440,440,440,440,440,440,42,508,508,508,508,508,508,508,42,589,589,589,589,589,42,672,672,672,672,42,746,746,42,799,42,42,42,42,42,42,42,42,42,42,42,42,9,918,918,918,918,918,918,918,294,970,970,970,970,970,294,1054,1054,1054,1054,294,1177,1177,294,1317,294,294,294,294,294,294,294,294,294,294,49,993,993,993,993,993,317,1077,1077,1077,317,1200,1200,317,317,317,317,317,317,317,317,317,317,49,1109,1109,1109,349,1228,349,349,349,349,349,349,349,349,349,349,49,1258,392,392,392,392,392,392,392,392,392,49,447,447,447,447,447,447,447,447,49,515,515,515,515,515,515,49,596,596,596,596,596,49,679,679,679,49,753,753,49,49,49,49,49,49,49,49,49,49,49,49,49,9,1001,1001,1001,1001,325,1085,1085,1085,325,1207,325,325,325,325,325,325,325,325,325,325,57,1117,1117,357,1234,357,357,357,357,357,357,357,357,357,57,400,400,400,400,400,400,400,400,400,57,455,455,455,455,455,455,455,57,523,523,523,523,523,523,57,604,604,604,604,57,687,687,687,57,760,57,57,57,57,57,57,57,57,57,57,57,57,9,1126,1126,367,367,367,367,367,367,367,367,367,367,67,410,410,410,410,410,410,410,410,67,465,465,465,465,465,465,465,67,533,533,533,533,533,67,614,614,614,614,67,697,697,67,767,67,67,67,67,67,67,67,67,67,67,67,67,9,421,421,421,421,421,421,421,421,78,476,476,476,476,476,476,78,544,544,544,544,544,78,625,625,625,78,706,706,78,78,78,78,78,78,78,78,78,78,78,78,9,488,488,488,488,488,488,90,556,556,556,556,90,636,636,636,90,714,90,90,90,90,90,90,90,90,90,90,90,90,9,570,570,570,570,104,647,647,104,722,104,104,104,104,104,104,104,104,104,104,104,9,657,657,119,119,119,119,119,119,119,119,119,119,119,119,9,135,135,135,135,135,135,135,135,135,135,9,152,152,152,152,152,152,152,152,152,9,170,170,170,170,170,170,170,9,190,190,190,190,190,190,9,208,208,208,208,9,223,223,223,9,235,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [1462,1462,1462,1462,1462,840,1487,1487,1487,1487,840,1535,1535,840,1622,840,840,840,840,840,840,840,840,259,1501,1501,1501,854,1549,1549,854,854,854,854,854,854,854,854,854,259,1576,883,883,883,883,883,883,883,883,259,935,935,935,935,935,935,935,259,1019,1019,1019,1019,1019,259,1142,1142,1142,1142,259,1283,1283,259,1389,259,259,259,259,259,259,259,259,259,259,38,1463,1464,1467,863,1465,863,863,863,863,863,863,863,863,268,1466,892,892,892,892,892,892,892,892,268,944,944,944,944,944,944,268,1028,1028,1028,1028,1028,268,1151,1151,1151,268,1292,1292,268,268,268,268,268,268,268,268,268,268,268,38,907,907,907,907,907,907,907,283,959,959,959,959,959,959,283,1043,1043,1043,1043,283,1166,1166,1166,283,1307,283,283,283,283,283,283,283,283,283,283,38,982,982,982,982,982,306,1066,1066,1066,1066,306,1189,1189,306,1326,306,306,306,306,306,306,306,306,306,306,38,1098,1098,1098,338,1217,1217,338,338,338,338,338,338,338,338,338,338,38,1248,381,381,381,381,381,381,381,381,381,381,38,436,436,436,436,436,436,436,436,38,504,504,504,504,504,504,504,38,585,585,585,585,585,38,668,668,668,668,38,742,742,38,795,38,38,38,38,38,38,38,38,38,38,38,38,10,1514,1514,868,1562,868,868,868,868,868,868,868,868,273,897,897,897,897,897,897,897,273,949,949,949,949,949,949,273,1033,1033,1033,1033,273,1156,1156,1156,273,1297,273,273,273,273,273,273,273,273,273,273,43,912,912,912,912,912,912,912,288,964,964,964,964,964,288,1048,1048,1048,1048,288,1171,1171,288,1312,288,288,288,288,288,288,288,288,288,288,43,987,987,987,987,987,311,1071,1071,1071,311,1194,1194,311,311,311,311,311,311,311,311,311,311,43,1103,1103,1103,343,1222,343,343,343,343,343,343,343,343,343,343,43,1253,386,386,386,386,386,386,386,386,386,43,441,441,441,441,441,441,441,441,43,509,509,509,509,509,509,43,590,590,590,590,590,43,673,673,673,43,747,747,43,43,43,43,43,43,43,43,43,43,43,43,43,10,919,919,919,919,919,919,295,971,971,971,971,971,295,1055,1055,1055,295,1178,1178,295,295,295,295,295,295,295,295,295,295,50,994,994,994,994,318,1078,1078,1078,318,1201,318,318,318,318,318,318,318,318,318,318,50,1110,1110,350,1229,350,350,350,350,350,350,350,350,350,50,393,393,393,393,393,393,393,393,393,50,448,448,448,448,448,448,448,50,516,516,516,516,516,516,50,597,597,597,597,50,680,680,680,50,754,50,50,50,50,50,50,50,50,50,50,50,50,10,1002,1002,1002,1002,326,1086,1086,326,1208,326,326,326,326,326,326,326,326,326,58,1118,1118,358,358,358,358,358,358,358,358,358,358,58,401,401,401,401,401,401,401,401,58,456,456,456,456,456,456,456,58,524,524,524,524,524,58,605,605,605,605,58,688,688,58,761,58,58,58,58,58,58,58,58,58,58,58,58,10,1127,368,368,368,368,368,368,368,368,368,68,411,411,411,411,411,411,411,411,68,466,466,466,466,466,466,68,534,534,534,534,534,68,615,615,615,68,698,698,68,68,68,68,68,68,68,68,68,68,68,68,10,422,422,422,422,422,422,422,79,477,477,477,477,477,477,79,545,545,545,545,79,626,626,626,79,707,79,79,79,79,79,79,79,79,79,79,79,79,10,489,489,489,489,489,91,557,557,557,557,91,637,637,91,715,91,91,91,91,91,91,91,91,91,91,91,10,571,571,571,105,648,648,105,105,105,105,105,105,105,105,105,105,105,105,10,658,120,120,120,120,120,120,120,120,120,120,120,10,136,136,136,136,136,136,136,136,136,136,10,153,153,153,153,153,153,153,153,10,171,171,171,171,171,171,171,10,191,191,191,191,191,10,209,209,209,209,10,224,224,10,236,10,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [1515,1515,869,869,869,869,869,869,869,869,274,898,898,898,898,898,898,898,274,950,950,950,950,950,274,1034,1034,1034,1034,274,1157,1157,274,1298,274,274,274,274,274,274,274,274,274,274,44,913,913,913,913,913,913,289,965,965,965,965,965,289,1049,1049,1049,289,1172,1172,289,289,289,289,289,289,289,289,289,289,44,988,988,988,988,312,1072,1072,1072,312,1195,312,312,312,312,312,312,312,312,312,312,44,1104,1104,344,1223,344,344,344,344,344,344,344,344,344,44,387,387,387,387,387,387,387,387,387,44,442,442,442,442,442,442,442,44,510,510,510,510,510,510,44,591,591,591,591,44,674,674,674,44,748,44,44,44,44,44,44,44,44,44,44,44,44,11,920,920,920,920,920,920,296,972,972,972,972,296,1056,1056,1056,296,1179,296,296,296,296,296,296,296,296,296,296,51,995,995,995,995,319,1079,1079,319,1202,319,319,319,319,319,319,319,319,319,51,1111,1111,351,351,351,351,351,351,351,351,351,351,51,394,394,394,394,394,394,394,394,51,449,449,449,449,449,449,449,51,517,517,517,517,517,51,598,598,598,598,51,681,681,51,755,51,51,51,51,51,51,51,51,51,51,51,51,11,1003,1003,1003,327,1087,1087,327,327,327,327,327,327,327,327,327,327,59,1119,359,359,359,359,359,359,359,359,359,59,402,402,402,402,402,402,402,402,59,457,457,457,457,457,457,59,525,525,525,525,525,59,606,606,606,59,689,689,59,59,59,59,59,59,59,59,59,59,59,59,11,1128,369,369,369,369,369,369,369,369,369,69,412,412,412,412,412,412,412,69,467,467,467,467,467,467,69,535,535,535,535,69,616,616,616,69,699,69,69,69,69,69,69,69,69,69,69,69,69,11,423,423,423,423,423,423,423,80,478,478,478,478,478,80,546,546,546,546,80,627,627,80,708,80,80,80,80,80,80,80,80,80,80,80,11,490,490,490,490,490,92,558,558,558,92,638,638,92,92,92,92,92,92,92,92,92,92,92,92,11,572,572,572,106,649,106,106,106,106,106,106,106,106,106,106,106,11,659,121,121,121,121,121,121,121,121,121,121,121,11,137,137,137,137,137,137,137,137,137,11,154,154,154,154,154,154,154,154,11,172,172,172,172,172,172,11,192,192,192,192,192,11,210,210,210,11,225,225,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [921,921,921,921,921,297,973,973,973,973,297,1057,1057,297,1180,297,297,297,297,297,297,297,297,297,52,996,996,996,320,1080,1080,320,320,320,320,320,320,320,320,320,320,52,1112,352,352,352,352,352,352,352,352,352,52,395,395,395,395,395,395,395,395,52,450,450,450,450,450,450,52,518,518,518,518,518,52,599,599,599,52,682,682,52,52,52,52,52,52,52,52,52,52,52,52,12,1004,1004,1004,328,1088,328,328,328,328,328,328,328,328,328,60,1120,360,360,360,360,360,360,360,360,360,60,403,403,403,403,403,403,403,60,458,458,458,458,458,458,60,526,526,526,526,60,607,607,607,60,690,60,60,60,60,60,60,60,60,60,60,60,60,12,370,370,370,370,370,370,370,370,70,413,413,413,413,413,413,413,70,468,468,468,468,468,70,536,536,536,536,70,617,617,70,700,70,70,70,70,70,70,70,70,70,70,70,12,424,424,424,424,424,424,81,479,479,479,479,479,81,547,547,547,81,628,628,81,81,81,81,81,81,81,81,81,81,81,81,12,491,491,491,491,93,559,559,559,93,639,93,93,93,93,93,93,93,93,93,93,93,12,573,573,107,650,107,107,107,107,107,107,107,107,107,107,107,12,122,122,122,122,122,122,122,122,122,122,12,138,138,138,138,138,138,138,138,138,12,155,155,155,155,155,155,155,12,173,173,173,173,173,173,12,193,193,193,193,12,211,211,211,12,226,12,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [1005,1005,329,1089,329,329,329,329,329,329,329,329,329,61,361,361,361,361,361,361,361,361,61,404,404,404,404,404,404,404,61,459,459,459,459,459,61,527,527,527,527,61,608,608,61,691,61,61,61,61,61,61,61,61,61,61,61,13,371,371,371,371,371,371,371,371,71,414,414,414,414,414,414,71,469,469,469,469,469,71,537,537,537,71,618,618,71,71,71,71,71,71,71,71,71,71,71,71,13,425,425,425,425,425,425,82,480,480,480,480,82,548,548,548,82,629,82,82,82,82,82,82,82,82,82,82,82,13,492,492,492,492,94,560,560,94,640,94,94,94,94,94,94,94,94,94,94,94,13,574,574,108,108,108,108,108,108,108,108,108,108,108,13,123,123,123,123,123,123,123,123,123,123,13,139,139,139,139,139,139,139,139,13,156,156,156,156,156,156,156,13,174,174,174,174,174,13,194,194,194,194,13,212,212,13,227,13,13,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [372,372,372,372,372,372,372,72,415,415,415,415,415,415,72,470,470,470,470,72,538,538,538,72,619,72,72,72,72,72,72,72,72,72,72,72,14,426,426,426,426,426,83,481,481,481,481,83,549,549,83,630,83,83,83,83,83,83,83,83,83,83,83,14,493,493,493,95,561,561,95,95,95,95,95,95,95,95,95,95,95,14,575,109,109,109,109,109,109,109,109,109,109,109,14,124,124,124,124,124,124,124,124,124,14,140,140,140,140,140,140,140,140,14,157,157,157,157,157,157,14,175,175,175,175,175,14,195,195,195,14,213,213,14,14,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [427,427,427,427,427,84,482,482,482,84,550,550,84,84,84,84,84,84,84,84,84,84,84,15,494,494,494,96,562,96,96,96,96,96,96,96,96,96,96,96,15,576,110,110,110,110,110,110,110,110,110,110,15,125,125,125,125,125,125,125,125,125,15,141,141,141,141,141,141,141,15,158,158,158,158,158,158,15,176,176,176,176,15,196,196,196,15,214,15,15,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [495,495,97,563,97,97,97,97,97,97,97,97,97,97,16,111,111,111,111,111,111,111,111,111,111,16,126,126,126,126,126,126,126,126,16,142,142,142,142,142,142,142,16,159,159,159,159,159,16,177,177,177,177,16,197,197,16,215,16,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [112,112,112,112,112,112,112,112,112,17,127,127,127,127,127,127,127,127,17,143,143,143,143,143,143,17,160,160,160,160,160,17,178,178,178,17,198,198,17,17,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [128,128,128,128,128,128,128,18,144,144,144,144,144,144,18,161,161,161,161,18,179,179,179,18,199,18,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [145,145,145,145,145,19,162,162,162,162,19,180,180,19,200,19,19,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [163,163,163,20,181,181,20,20,20,20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [182,21,21,21,21,21,21,21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,23,23,23,23,23,0]
  | 26 => [24,24,24,24,24,24,24,24,0]
  | 27 => [25,25,25,25,25,25,25,0]
  | 28 => [26,26,26,26,26,0]
  | 29 => [27,27,27,27,0]
  | 30 => [28,28,0]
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
  | 88 => []
  | 89 => []
  | 90 => []
  | 91 => []
  | 92 => []
  | 93 => [0]
  | _ => []


end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
def gateBlock (b : ℕ) : Bool :=
  let size := if b < 32 then 2 else 8
  let start := if b < 32 then 2*b else 64+8*(b-32)
  (List.range size).all (fun j=> if start+j < gateCount then gateOK gateData coeffId (start+j) else true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock5 : gateBlock 5=true := by decide +kernel

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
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

private theorem gateBlocks_45_61 (b : ℕ) (low : 45 ≤ b) (high : b < 61) : gateBlock b=true := by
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
  · exact gateBlock60

private theorem gateBlocks_30_61 (b : ℕ) (low : 30 ≤ b) (high : b < 61) : gateBlock b=true := by
  by_cases bound : b < 45
  · exact gateBlocks_30_45 b low bound
  · exact gateBlocks_45_61 b (by omega) high

private theorem gateBlocks_0_61 (b : ℕ) (low : 0 ≤ b) (high : b < 61) : gateBlock b=true := by
  by_cases bound : b < 30
  · exact gateBlocks_0_30 b low bound
  · exact gateBlocks_30_61 b (by omega) high

private theorem gateBlocks_61_76 (b : ℕ) (low : 61 ≤ b) (high : b < 76) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock75

private theorem gateBlocks_76_91 (b : ℕ) (low : 76 ≤ b) (high : b < 91) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock90

private theorem gateBlocks_61_91 (b : ℕ) (low : 61 ≤ b) (high : b < 91) : gateBlock b=true := by
  by_cases bound : b < 76
  · exact gateBlocks_61_76 b low bound
  · exact gateBlocks_76_91 b (by omega) high

private theorem gateBlocks_91_106 (b : ℕ) (low : 91 ≤ b) (high : b < 106) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock105

private theorem gateBlocks_106_122 (b : ℕ) (low : 106 ≤ b) (high : b < 122) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock120
  · exact gateBlock121

private theorem gateBlocks_91_122 (b : ℕ) (low : 91 ≤ b) (high : b < 122) : gateBlock b=true := by
  by_cases bound : b < 106
  · exact gateBlocks_91_106 b low bound
  · exact gateBlocks_106_122 b (by omega) high

private theorem gateBlocks_61_122 (b : ℕ) (low : 61 ≤ b) (high : b < 122) : gateBlock b=true := by
  by_cases bound : b < 91
  · exact gateBlocks_61_91 b low bound
  · exact gateBlocks_91_122 b (by omega) high

private theorem gateBlocks_0_122 (b : ℕ) (low : 0 ≤ b) (high : b < 122) : gateBlock b=true := by
  by_cases bound : b < 61
  · exact gateBlocks_0_61 b low bound
  · exact gateBlocks_61_122 b (by omega) high

private theorem gateBlocks_122_137 (b : ℕ) (low : 122 ≤ b) (high : b < 137) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock135
  · exact gateBlock136

private theorem gateBlocks_137_152 (b : ℕ) (low : 137 ≤ b) (high : b < 152) : gateBlock b=true := by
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
  · exact gateBlock150
  · exact gateBlock151

private theorem gateBlocks_122_152 (b : ℕ) (low : 122 ≤ b) (high : b < 152) : gateBlock b=true := by
  by_cases bound : b < 137
  · exact gateBlocks_122_137 b low bound
  · exact gateBlocks_137_152 b (by omega) high

private theorem gateBlocks_152_167 (b : ℕ) (low : 152 ≤ b) (high : b < 167) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock165
  · exact gateBlock166

private theorem gateBlocks_167_183 (b : ℕ) (low : 167 ≤ b) (high : b < 183) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock180
  · exact gateBlock181
  · exact gateBlock182

private theorem gateBlocks_152_183 (b : ℕ) (low : 152 ≤ b) (high : b < 183) : gateBlock b=true := by
  by_cases bound : b < 167
  · exact gateBlocks_152_167 b low bound
  · exact gateBlocks_167_183 b (by omega) high

private theorem gateBlocks_122_183 (b : ℕ) (low : 122 ≤ b) (high : b < 183) : gateBlock b=true := by
  by_cases bound : b < 152
  · exact gateBlocks_122_152 b low bound
  · exact gateBlocks_152_183 b (by omega) high

private theorem gateBlocks_183_198 (b : ℕ) (low : 183 ≤ b) (high : b < 198) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock195
  · exact gateBlock196
  · exact gateBlock197

private theorem gateBlocks_198_214 (b : ℕ) (low : 198 ≤ b) (high : b < 214) : gateBlock b=true := by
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
  · exact gateBlock208
  · exact gateBlock209
  · exact gateBlock210
  · exact gateBlock211
  · exact gateBlock212
  · exact gateBlock213

private theorem gateBlocks_183_214 (b : ℕ) (low : 183 ≤ b) (high : b < 214) : gateBlock b=true := by
  by_cases bound : b < 198
  · exact gateBlocks_183_198 b low bound
  · exact gateBlocks_198_214 b (by omega) high

private theorem gateBlocks_214_229 (b : ℕ) (low : 214 ≤ b) (high : b < 229) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock225
  · exact gateBlock226
  · exact gateBlock227
  · exact gateBlock228

private theorem gateBlocks_229_245 (b : ℕ) (low : 229 ≤ b) (high : b < 245) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock240
  · exact gateBlock241
  · exact gateBlock242
  · exact gateBlock243
  · exact gateBlock244

private theorem gateBlocks_214_245 (b : ℕ) (low : 214 ≤ b) (high : b < 245) : gateBlock b=true := by
  by_cases bound : b < 229
  · exact gateBlocks_214_229 b low bound
  · exact gateBlocks_229_245 b (by omega) high

private theorem gateBlocks_183_245 (b : ℕ) (low : 183 ≤ b) (high : b < 245) : gateBlock b=true := by
  by_cases bound : b < 214
  · exact gateBlocks_183_214 b low bound
  · exact gateBlocks_214_245 b (by omega) high

private theorem gateBlocks_122_245 (b : ℕ) (low : 122 ≤ b) (high : b < 245) : gateBlock b=true := by
  by_cases bound : b < 183
  · exact gateBlocks_122_183 b low bound
  · exact gateBlocks_183_245 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 245) : gateBlock b=true := by
  by_cases bound : b < 122
  · exact gateBlocks_0_122 b low bound
  · exact gateBlocks_122_245 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 1761 := hi
  by_cases early : i < 64
  · have group := gateBlocks (i/2) (Nat.zero_le _) (by omega)
    simp only [gateBlock, if_pos (show i/2 < 32 by omega)] at group
    have bit := List.all_eq_true.mp group (i%2) (List.mem_range.mpr (by omega))
    rw [show 2*(i/2)+i%2=i by omega,if_pos hi] at bit
    exact bit
  have group := gateBlocks (32+(i-64)/8) (Nat.zero_le _) (by omega)
  simp only [gateBlock, if_neg (show ¬32+(i-64)/8 < 32 by omega)] at group
  have bit := List.all_eq_true.mp group ((i-64)%8) (List.mem_range.mpr (by omega))
  rw [show 64+8*(32+(i-64)/8-32)+(i-64)%8=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 93 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 46 2 0 93

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 93 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 93 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=93) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 93 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 46 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
open ToroidalSide93Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 93)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=93 ∧ b*a/93 < width (gateData id).cap 0 0)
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
  (enum 45 b b (93-b)).map (b::·)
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

private theorem byFirst_71_82 (b : ℕ) (low : 71 ≤ b) (high : b < 82) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_82_94 (b : ℕ) (low : 82 ≤ b) (high : b < 94) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first82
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

private theorem byFirst_71_94 (b : ℕ) (low : 71 ≤ b) (high : b < 94) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 82
  · exact byFirst_71_82 b low bound
  · exact byFirst_82_94 b (by omega) high

private theorem byFirst_48_94 (b : ℕ) (low : 48 ≤ b) (high : b < 94) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 71
  · exact byFirst_48_71 b low bound
  · exact byFirst_71_94 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 94) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 48
  · exact byFirst_2_48 b low bound
  · exact byFirst_48_94 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [93,0,0,0,0] := by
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
  · have eq : a = 93 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=93 ∧
      b*a/93 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide93Irreducible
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
namespace ToroidalSide93Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 93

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

end ToroidalSide93Strong
end

section
namespace ToroidalSide93Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 93 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [93,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[93,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [93,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide93Strong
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
namespace ToroidalSide93Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide93Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→93 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 93 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [93,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=93)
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
  change c.sum=93 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 93 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=93)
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

end ToroidalSide93Irreducible
end

section
namespace ToroidalSide93Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide93Strong
theorem shape93 (A : K→Finset K) (mass : (∑i,(A i).card)=93)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide93Irreducible
end
end ToroidalR8Vertical93

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  ToroidalR8Vertical93.ToroidalSide93Irreducible.shape93
