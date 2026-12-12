import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 86 by 86 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical86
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
namespace ToroidalSide86Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (86*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 86+15 ∧ 3*(3*t+4*q) ≤ 86+8 ∧ 3*p+2*(3*t+4*q) ≤ 86+1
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

end ToroidalSide86Strong
end

section
namespace ToroidalSide86Irreducible
open ToroidalSide86Strong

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
  let y:=86-r-2*p-3*t-4*q
  [86-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=86-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 86 ∧ (q=0 ∨ bound < 86*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 86*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 86*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((86*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(86*(e:ℤ)-a*x)+(b:ℤ)*(86*f-a*y)+(c:ℤ)*(86*g-a*p)+(d:ℤ)*(86*k-a*t)+(u:ℤ)*(86*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=86-(a+rest.sum)-2*p-3*t-4*q
  let x:=86-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 86 ∧ (q=0 ∨ bound < 86*u) := of_decide_eq_true ok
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
  have sc : 86*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((86*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 86*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 86*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [86-a,a,0,0,0]) : Wins (a::rest) [86,0,0,0,0] := by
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
  change Wins rest [86-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=86)
    (later : ∀ f : ℕ, f ≤ b*a/86 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [86,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 86-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 86*f ≤ b*a := by
    change score 4 b [86-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((86*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [86-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [86-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [86] [86,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,86,0,0,0] = true)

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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (10*(p+30*(t+11*q))))%1024)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (10*(p+30*(t+11*q))))%1024)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide86Irreducible

end

section
namespace ToroidalSide86Irreducible
set_option maxRecDepth 16000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,1,2,0),(1,2,1,0),(1,2,3,0),(1,1,1,10),(1,1,1,9),(1,1,1,11),(1,1,1,5),(1,1,1,8),(1,2,2,0),(1,1,1,12),(1,1,1,6),(1,1,1,7),(1,1,7,0),(1,1,1,13),(1,2,0,0),(1,1,1,4),(1,1,1,14),(1,1,1,15),(1,2,1,9),(1,2,1,10),(1,2,1,11),(1,2,1,12),(1,1,6,0),(1,2,1,8),(1,2,1,7),(1,1,8,0),(1,1,1,16),(1,2,1,6),(1,2,7,0),(1,3,2,0),(1,2,1,13),(1,1,1,17),(1,2,2,10),(1,2,1,5),(1,1,2,10),(1,1,2,9),(1,1,2,8),(1,1,1,18),(1,1,1,19),(1,2,2,11),(1,1,2,7),(1,2,2,9),(1,2,1,14),(1,2,2,8),(1,1,2,12),(1,2,2,6),(1,1,2,11),(1,2,3,10),(1,3,2,8),(1,2,2,12),(1,1,2,6),(1,1,5,0),(1,1,1,20),(1,3,2,10),(1,2,1,15),(1,3,2,5),(1,1,1,21),(1,2,3,12),(1,2,3,9),(1,3,2,12),(1,3,2,7),(1,2,3,11),(1,3,2,9),(1,1,2,5),(1,3,2,11),(1,2,5,0),(1,1,9,0),(1,1,2,13),(1,3,2,14),(1,3,2,6),(1,2,2,5),(1,3,2,15),(1,2,2,7),(1,2,6,0),(1,2,1,16),(1,1,1,22),(1,3,3,6),(1,2,1,4),(1,2,2,14),(1,2,2,13),(1,1,1,25),(1,1,1,24),(1,3,2,17),(1,3,2,13),(1,3,3,9),(1,2,8,0),(1,2,3,13),(1,3,3,12),(1,2,3,8),(2,3,12,0),(1,2,3,15),(1,1,1,28),(1,1,1,23),(1,3,3,0),(1,3,2,18),(1,1,0,6),(1,2,3,5),(1,2,3,6),(263,654,997,0),(181,43,758,0),(281,219,962,0),(82,149,320,0),(172,1,946,0),(86,1,387,0),(127,180,420,0),(57,108,282,0),(122,121,488,0),(86,129,344,0),(144,245,526,0),(240,280,1,0),(203,342,748,0),(516,688,1,0),(602,860,1892,0),(256,298,816,0),(1,1,0,16),(1,1,1,32),(1,2,3,14),(1,2,3,7),(1,3,3,8),(1,3,5,0),(2,3,0,0),(2,3,14,0),(387,333,1629,0),(258,309,930,0),(84,99,259,0),(28,60,121,0),(300,353,909,0),(324,346,984,0),(232,142,926,0),(416,423,1671,0),(212,162,795,0),(659,694,2634,0),(517,523,1864,0),(569,549,2353,0),(266,271,870,0),(365,481,1355,0),(820,600,2424,0),(172,1,860,0),(446,458,1799,0),(189,167,731,0),(263,384,1145,0),(296,246,986,0),(487,499,1737,0),(298,318,1049,0),(360,544,1541,0),(230,210,900,0),(326,185,1180,0),(639,737,2418,0),(438,390,1483,0),(401,499,1522,0),(513,514,1691,0),(127,168,472,0),(900,926,2823,0),(179,315,831,0),(43,1,215,0),(105,244,482,0),(72,144,352,0),(38,1,248,0),(136,187,637,0),(72,138,322,0),(38,1,272,0),(136,186,591,0),(90,176,356,0),(208,229,868,0),(122,253,560,0),(86,1,344,0),(193,243,784,0),(148,203,554,0),(548,645,1805,0),(251,416,1032,0),(23,1,228,0),(57,133,303,0),(160,318,630,0),(76,219,365,0),(187,122,740,0),(138,191,588,0),(294,375,1176,0),(141,147,489,0),(251,332,1004,0),(89,157,361,0),(265,311,972,0),(199,227,610,0),(503,834,2034,0),(211,275,1080,0),(490,684,2205,0),(537,903,2234,0),(284,618,1278,0),(86,180,422,0),(284,400,1168,0),(146,1,596,0),(185,166,759,0),(722,730,2877,0),(722,903,2888,0),(205,270,782,0),(212,313,888,0),(477,477,1625,0),(203,203,716,0),(1142,1051,3178,0),(1017,1057,3127,0),(662,859,1789,0),(258,1,688,0),(709,717,2707,0),(158,271,649,0),(185,321,789,0),(138,269,544,0),(316,402,1119,0),(370,506,1492,0),(344,430,1,0),(821,1066,2060,0),(293,437,946,0),(291,419,1213,0),(142,240,515,0),(854,1201,2484,0),(195,287,634,0),(657,876,1858,0),(58,82,1,0),(511,679,1533,0),(722,929,2166,0),(90,162,1,0),(804,1228,2158,0),(71,90,262,0),(74,122,296,0),(475,470,1388,0),(219,223,718,0),(58,102,234,0),(74,1,246,0),(155,191,1,0),(265,349,769,0),(19,50,65,0),(172,215,1,0),(233,313,692,0),(345,492,1078,0),(25,49,99,0),(73,113,262,0),(382,529,1146,0),(240,360,672,0),(348,431,1151,0),(169,245,606,0),(19,34,69,0),(135,217,263,0),(56,87,169,0),(172,258,559,0),(33,62,128,0),(728,1062,2521,0),(602,1032,2064,0),(622,933,2128,0),(75,92,1,0),(82,127,289,0),(161,246,582,0),(289,411,867,0),(536,636,1758,0),(430,626,1311,0),(387,516,1118,0),(304,411,822,0),(305,437,915,0),(461,669,1383,0),(163,224,481,0),(430,602,1075,0),(675,960,1815,0),(236,393,708,0),(66,109,1,0),(86,129,215,0),(71,114,1,0),(258,344,688,0),(156,178,719,0),(225,313,890,0),(195,256,634,0),(271,391,1077,0),(665,773,3867,0),(510,658,2573,0),(220,270,1128,0),(722,939,2533,0),(600,988,2985,0),(583,765,2199,0),(969,1452,3544,0),(361,318,1267,0),(520,631,2376,0),(310,425,1240,0),(396,591,1498,0),(471,500,1419,0),(429,649,1613,0),(166,231,568,0),(257,343,1,0),(184,328,654,0),(336,388,1147,0),(92,142,434,0),(200,220,749,0),(381,404,1386,0),(302,357,1125,0),(136,101,422,0),(148,222,567,0),(143,190,478,0),(151,173,568,0),(51,70,161,0),(160,173,614,0),(170,201,473,0),(143,189,468,0),(177,236,645,0),(1226,1768,1383,0),(22050,29400,70,265441),(41650,58800,71050,508481),(34300,51450,85750,435121),(52780,73990,68390,626081),(221,316,916,0),(247,416,1079,0),(1099,1449,4396,0),(344,516,1376,0),(186,354,759,0),(433,510,1254,0),(912,1023,2693,0),(349,506,1140,0),(344,430,1204,0),(40328,55451,71,429196),(583,652,648,0),(1422,1776,2398,0),(1087,1455,2168,0),(28897,37772,71,309916),(29962,42387,71,323761),(26057,38979,64042,293941),(8236,13845,22081,95851),(940,1059,879,0),(2556,3763,71,28756),(40328,50410,71,430261),(3136,4704,56,43681),(1161,1556,1636,0),(600,1002,1002,0),(18389,24566,71,203416),(67379,93152,42955,735916),(15680,21952,56,218401),(12544,18816,12544,173041),(1,1,2,15),(874,1117,872,0),(777,1081,864,0),(340,550,436,0),(556,908,804,0),(9514,13419,71,107566),(27832,36707,46079,308851),(53179,80585,56374,581491),(15680,18816,56,218401),(4088,6216,4424,57121),(12544,18816,18816,174721),(12283,15478,71,135256),(47144,60208,66456,519721),(53605,76609,72349,601726),(3479,5822,5822,40471),(127729,197877,167773,1415386),(18816,21952,56,262081),(106,179,1,0),(93,124,340,0),(469,589,1390,0),(63,105,252,0),(95,133,388,0),(331,421,1173,0),(130,187,488,0),(120,168,437,0),(32,63,112,0),(10872,13464,48384,112393),(5688,8208,25848,58969),(3744,3744,15696,40321),(122,183,451,0),(151,215,604,0),(268,338,817,0),(144,216,487,0),(135,209,479,0),(12960,18144,72,126505),(13464,18144,52992,139609),(9360,14040,44712,98785),(7344,9936,33480,81145),(168,239,317,0),(258,344,774,0),(12960,18144,72,127513),(7344,10152,26784,75601),(332,454,840,0),(6912,9504,72,69049),(15552,20736,72,152209),(28080,39744,73440,286777),(7776,8424,24624,84169),(169,296,423,0),(7056,9216,72,70057),(791,1034,1406,0),(86,1,215,0),(20736,25920,72,207649),(20736,25920,72,204625),(33696,49248,57024,349777),(30240,44064,56592,314497),(2668,4582,58,34511),(422,508,571,0),(20736,28512,72,214201),(33264,47520,22032,339697),(27000,45144,48240,287281),(6786,9106,58,85261),(8816,13224,9570,110839),(780,891,1140,0),(180,272,202,0),(20736,25920,72,209665),(36360,47664,59760,372961),(39168,56088,34416,397657),(42336,64584,55440,436969),(39744,59400,59400,409249),(7192,8294,58,90133),(14326,20648,9860,179453),(1,1,2,14),(660,44,2860,11411),(391,505,1075,0),(657,706,1850,0),(279,356,1116,0),(119,192,500,0),(384,640,1382,0),(317,546,1209,0),(146,219,471,0),(584,876,2043,0),(362,564,1278,0),(43,1,172,0),(19418,29127,85191,189801),(4818,7227,25550,47451),(10366,18907,50005,109136),(332,396,1418,0),(252,394,930,0),(720,1047,1984,0),(782,1239,2346,0),(10804,18907,73,105340),(17155,28032,70518,170821),(28178,38398,90082,275211),(14454,21754,43508,144249),(946,1204,1806,0),(938,1380,2264,0),(720,1022,1864,0),(240,388,730,0),(258,430,688,0),(10366,14965,73,96799),(21681,34310,75920,224914),(618,854,1172,0),(725,908,1476,0),(37303,53290,73,350182),(580,690,1050,0),(1179,1529,2161,0),(425,674,847,0),(344,344,860,0),(42632,53290,73,392887),(26572,35332,73876,254333),(49713,80811,79132,483042),(9417,16279,18250,93003),(9000,14400,60,104521),(1248,1630,1794,0),(1259,1650,2156,0),(35040,41172,73,318865),(46428,66065,53071,441286),(61685,91031,55699,577942),(59057,91542,93513,568452),(8760,15403,17374,87309),(20520,27720,60,233221),(1598,47,6298,23843),(602,688,903,0),(1950,2536,2466,0),(798,919,1306,0),(2544,3816,2918,0),(2580,4042,3526,0),(1590,2770,2385,0),(42632,53290,73,396683),(63948,79935,111909,597871),(37595,53801,48107,357774),(37814,64021,53582,371060),(103295,171915,157680,1001196),(8280,12240,60,97501),(34140,48480,15900,384541),(12480,20880,18480,145081),(49,72,147,0),(188,261,564,0),(9546,11914,74,78145),(26566,34484,76738,228217),(9546,13172,32190,86137),(107,159,269,0),(113,163,326,0),(13172,16428,74,108337),(5476,8214,19166,51949),(363,469,666,0),(323,458,692,0),(11692,14208,74,95905),(175,244,304,0),(424,567,787,0),(27824,38998,50394,242869),(20572,29674,44178,182929),(9610,15376,62,100813),(111,153,188,0),(331,446,608,0),(6808,9472,74,60385),(27528,35964,31524,234433),(7992,12136,7104,69265),(30414,48396,50246,271729),(3782,6572,62,40921),(340,346,1,0),(647,813,1374,0),(325,539,873,0),(267,320,700,0),(778,1249,2240,0),(95,152,303,0),(344,630,889,0),(4800,6225,75,36301),(28125,39375,90000,223576),(834,928,1621,0),(926,1136,1852,0),(284,567,700,0),(33750,45000,75,259051),(7575,10575,21600,60226),(379,459,859,0),(516,602,946,0),(1965,2620,3187,0),(688,860,1376,0),(271,418,689,0),(51,1,130,0),(33750,39375,75,253276),(56250,73125,90000,436426),(4028,5777,53,43726),(516,602,1032,0),(1118,1290,1978,0),(503,624,690,0),(466,586,918,0),(1344,1959,2499,0),(22650,27750,75,173251),(56250,73125,84375,438076),(54450,76425,73050,429001),(23040,30208,64,209089),(8586,12614,53,93281),(551,627,1005,0),(202,287,385,0),(337,527,776,0),(17328,23104,76,121601),(5776,7220,76,39141),(16644,23864,34276,120081),(2964,4864,8436,22801),(362,475,734,0),(142,193,253,0),(472,686,922,0),(12768,14288,76,85121),(11020,12996,16264,74861),(38152,57608,69692,282341),(333,379,1,0),(1381,3657,903,0),(1049,2500,808,0),(877,1024,1830,0),(1654,2074,1257,0),(1866,2608,1060,0),(1618,2661,1601,0),(2194,5846,2238,0),(1,2,1,17),(47610,76176,69,710839),(40572,59754,69,586501),(1,2,2,16),(214,272,135,0),(483,548,665,0),(523,674,280,0),(527,820,570,0),(829,2136,665,0),(11130,16170,70,151201),(12250,17150,70,162961),(16170,21210,70,208321),(33250,51940,40110,451361),(10430,19390,8540,143921),(37380,87220,14560,514081),(9660,20930,9520,134961),(1,2,2,15),(6580,17150,6020,91281),(3010,70,7770,43681),(2730,2800,6370,38081),(1762,2074,652,0),(2385,3079,1955,0),(1878,2142,1056,0),(544,745,444,0),(2312,5891,1516,0),(1248,2794,998,0),(894,3685,1433,0),(21158,35642,71,281161),(14555,20306,71,179986),(8662,10224,71,100111),(11005,16614,20803,139516),(61770,102311,77248,783841),(161312,428485,131066,2096986),(14555,34932,14200,188506),(15549,46363,15620,200221),(15407,8804,36636,201286),(1,3,2,20),(639,717,551,0),(125,135,143,0),(489,657,250,0),(106,140,106,0),(1201,1895,902,0),(340,935,578,0),(43,175,96,0),(146,559,244,0),(12960,16848,72,146665),(25920,31104,72,282241),(4968,5184,72,50905),(41040,55584,35568,458641),(32184,39312,39528,346249),(32832,50544,33480,376489),(23976,44280,18144,279217),(39888,93888,44424,485353),(51840,114048,41472,610849),(59760,187056,47088,714169),(17640,29952,42696,219241),(1,1,1,27),(1,1,1,26),(1437,1633,1308,0),(2119,2523,1295,0),(1935,2743,1413,0),(430,774,430,0),(1022,2520,1460,0),(1486,5764,2289,0),(215,1518,462,0),(53363,65919,81541,539982),(57743,62853,74606,551370),(56575,79351,38033,576044),(72343,91761,79570,717445),(76577,124903,81395,811396),(53655,163301,57305,616851),(6205,20659,12410,74023),(48545,114172,113077,558962),(1,3,2,19),(432,520,356,0),(500,514,315,0),(28,38,31,0),(497,1183,676,0),(413,915,525,0),(255,1364,451,0),(310,1121,435,0),(215,1419,473,0),(24938,30488,15244,222889),(15688,17834,11692,135865),(45584,67340,41218,428461),(48100,86876,31302,459097),(65046,157472,75776,668221),(13394,40700,25234,146521),(6512,29600,12654,71485),(2914,4216,62,33481),(10788,17918,806,124621),(1736,3410,62,20089),(8308,19902,6634,99325),(1,3,2,16),(6200,21350,11650,99661),(950,50,3800,15049),(494,1786,38,10561),(1482,5396,10754,32209),(2407,2756,1580,0),(889,1031,889,0),(1862,2727,1316,0),(1946,4008,2502,0),(1127,2254,1282,0),(1720,6020,2580,0),(1500,4758,1927,0),(161,879,293,0),(576,3004,1256,0),(76500,99750,79500,636901),(73125,84375,78750,581626),(105825,163800,87300,896776),(88875,243675,148125,869551),(24825,102450,39825,238426),(60075,250275,100125,600601),(1408,2176,64,14785),(32768,40960,64,318209),(7488,10688,2112,74625),(12096,17280,5120,119681),(24000,57600,9216,255553),(45888,130752,33024,489985),(1,3,3,14),(16324,55438,29786,220419),(2968,53,9964,39689),(1272,8904,4717,18701),(2604,5586,22218,44408),(7770,32382,17136,140504),(4746,21756,21756,86912),(3906,42,23142,69334),(2480,16058,31,64153),(1,1,1,29),(778,883,712,0),(300,410,229,0),(1099,2198,1169,0),(894,1549,894,0),(292,834,344,0),(146,653,305,0),(227,1055,494,0),(19912,27360,24396,152001),(43928,76608,32376,337441),(7144,17252,10716,61561),(25764,103968,54416,236811),(25156,92872,37772,220401),(8056,57760,19380,76761),(6864,7458,66,57421),(17424,19602,66,144871),(12540,15840,3630,107251),(17556,22572,8514,149491),(16038,24684,7392,140581),(7722,13926,5148,69301),(5874,17886,1122,56101),(4554,19008,15048,52471),(1,3,3,15),(1012,1886,11086,16611),(3680,16146,6946,53861),(828,46,3956,11761),(2484,2484,11546,34531),(468,2196,36,8681),(1692,8316,36,33171),(1404,8676,1404,25951),(468,36,4536,9021),(500,571,442,0),(923,2189,895,0),(522,2500,1000,0),(97,439,163,0),(603,2665,1066,0),(82,1,424,0),(118426,142373,75306,747055),(57057,84623,48125,380458),(8624,29106,11319,67222),(24409,80850,32956,194041),(16478,115885,65912,165700),(14553,97251,32417,129592),(1,1,0,7),(10472,14416,5236,78337),(36652,56848,27744,280297),(18156,39236,11288,145657),(20672,41344,14076,163405),(15980,68000,34408,156061),(32776,155380,62152,294373),(3196,68,9860,29440),(18231,21889,59,151867),(4720,6903,3304,40888),(9676,45430,28025,107263),(14514,62245,51566,155098),(2050,50,7850,23428),(2050,2050,7700,22978),(2900,9250,29150,44128),(1900,50,7400,22087),(5248,18122,41,72361),(4879,17384,41,69418),(902,3362,41,13339),(82,533,1312,1504),(1189,5822,1189,17380),(2624,41,18860,37657),(2624,2624,18491,36919),(736,4544,32,13564),(736,32,14432,14410),(991,963,599,0),(185,843,256,0),(171,827,274,0),(178,749,250,0),(279,1133,412,0),(23,1,97,0),(19,247,133,0),(56706,69498,45006,316681),(13806,40638,16848,95161),(1092,5226,16068,19097),(3432,21606,13650,31825),(234,78,14742,14737),(31010,44660,22750,202161),(29400,51940,16660,195441),(27300,69650,41790,205801),(9170,45010,16170,71681),(8470,43610,15750,70281),(8680,34510,13790,68881),(4550,46830,15610,42281),(4960,6324,1674,34969),(4402,5022,4402,30009),(10602,15562,8060,76881),(4030,14074,13578,38193),(3782,13578,13020,36953),(1364,7254,4650,13145),(248,2852,1054,3225),(1178,62,6014,11953),(3726,54,11502,34369),(1242,3726,3942,11689),(4104,14310,21654,43657),(3078,11610,11610,31753),(2862,14094,14094,33697),(702,54,2214,6513),(1620,10422,14094,21417),(3456,28782,16578,41905),(2622,9246,2622,27625),(2438,8878,2438,26529),(2254,8510,2254,25433),(874,46,4830,9585),(874,874,4738,9401),(230,2530,2530,3681),(598,5290,5290,9385),(782,46,4554,9041),(598,9982,5290,9385),(570,2470,38,7321),(1558,7030,38,21009),(190,38,2622,2593),(570,570,7638,7609),(418,4218,8018,7601),(418,38,7334,7313),(1433,1609,1159,0),(258,430,258,0),(508,1914,660,0),(385,1249,529,0),(606,1990,796,0),(102,1,344,0),(88,830,415,0),(74,716,358,0),(13746,18328,13667,68573),(17301,41475,20145,99541),(20698,101831,54826,137754),(24174,114787,53957,159265),(16274,102384,40132,120555),(14299,73470,24490,97882),(79,79,1738,1723),(711,27255,26623,26545),(1,1,0,5),(45936,45648,22752,227305),(81216,83304,48096,411265),(41328,41904,27504,205633),(62064,91944,32040,337177),(29880,63720,38232,183961),(40752,136440,54576,252505),(38232,127080,50832,241417),(35712,126360,50544,234865),(35856,118800,47520,235369),(5256,51840,17280,41329),(9000,85104,28368,76105),(33150,38025,33150,188371),(35100,80860,60645,242061),(12805,60580,30290,95551),(11895,49010,28470,90091),(10985,56940,28470,91911),(5720,65,22360,44633),(4810,49855,23725,45046),(260,6500,2925,4551),(5800,6380,58,36541),(19140,26506,22272,127079),(9396,48256,40252,80823),(11136,62292,41528,98253),(9918,64902,43268,98253),(1334,58,19546,19524),(4488,51,18972,37857),(4488,4488,18615,37143),(3774,20094,20094,36415),(3417,21981,21981,37129),(204,2550,3315,3571),(4131,51,17901,35722),(3417,39474,19737,36058),(2703,38046,19023,35344),(4884,15136,44,45298),(4576,14520,44,43457),(4268,13904,44,41616),(1628,44,16060,16024),(1628,1628,15752,15716),(220,3168,6336,3697),(2332,16104,32208,29877),(1320,44,15136,15107),(1012,16412,16412,15401),(25,203,79,0),(22,196,109,0),(19,203,92,0),(2080,11360,4480,12961),(2080,9280,3280,12001),(1040,80,11840,11815),(800,14480,14480,13681),(560,14000,14000,13441),(13320,16650,13172,60163),(12358,20202,12358,58831),(1998,14652,6216,12655),(1776,13098,5846,12211),(518,4292,1480,3775),(6188,26792,13396,41209),(68,68,272,445),(748,9520,4760,6529),(1292,11696,5848,10405),(1240,1922,9548,9883),(2108,10044,6200,14137),(3844,15562,14756,27343),(2356,11594,8618,17857),(992,62,9176,9145),(806,10664,10664,9859),(2576,3808,56,15121),(1400,56,4592,9085),(1400,2800,4592,9085),(1232,5768,5768,9073),(2296,11200,11200,17809),(1064,5432,5432,8737),(1960,8288,9856,15793),(2632,56,8624,17155),(2296,19600,9800,17305),(1960,18928,9464,16969),(1624,18256,9128,16633),(1100,50,8000,7957),(1100,1100,7850,7807),(1900,8050,17050,15151),(1750,8300,16600,14851),(1600,7450,15700,14101),(950,50,7550,7513),(50,1550,1150,751),(16,242,121,0),(102,556,278,0),(92,622,311,0),(82,516,258,0),(1458,81,10206,10171),(2511,26001,26001,23491),(1,1,0,4),(6764,45828,15276,32301),(12388,72048,24016,59661),(5624,43548,14516,32301),(7242,43097,18531,35856),(6532,39476,21371,36211),(2706,66,16566,16526),(198,5676,5676,3301),(5917,37942,18971,32026),(1769,16592,6527,11286),(31,153,92,0),(29,149,89,0),(27,123,84,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x930e00000000000a30e40000000024b34f45300000028c39049458000028c3904945980092cd3d14d55d96ca30e41251661a71e,0x0,0⟩,
  ⟨[3],0x15,0x0,0⟩,
  ⟨[4],0x418828c390494598,0xe3b8de300200000000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x31472400000000841882ce0000000c51c930f44000010620a35049500218828c3914d660520a30e41251765b,0x38be28630000000000000000000000000000000000000000000000000000000000000004e1384e18c6300000000000000000000000000000000000000000000000000000000002308c2308c0802008000000000000000000000000000000000000000000000000000001d0741d0741d020080200c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2788000000000000000000000000000000000000000000000000000000000000000000e43918841000000000000000000000000000000000000000000000000000000000000120481204810441000000000000000000000000000000000000000000000000000000008c2308c2310408020080000000000000000000000000000000000000000000000000802008020080200802008020080000000000000000000000000000000000000000044080200802008020080200802008020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000387e1862000000000000000000000000000000000000000000000000000000000000000390e4391044100000000000000000000000000000000000000000000000000000000004812048120411044100000000000000000000000000000000000000000000000000000110442308c23020080200800000000000000000000000000000000000000000000004411044080200802008020080200800000000000000000000000000000000000000110441104408020080200802008020080200800000000000000000000000000000000011044110440802008020080200802008020080200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1784e0c410000000000000000000000000000000000000000000000000000000000000e4390e43904408000000000000000000000000000000000000000000000000000000008c2308c2308c08020080000000000000000000000000000000000000000000000000004411044110478202008020080000000000000000000000000000000000000000000110441104411044080200802008020080000000000000000000000000000000000004411044110441104408020080200802008020080000000000000000000000000000000441104411044110440802008020080200802008020080000000000000000000000011044110441104411044080200802008020080200802008020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e07800000000000000000000000000000000000000000000000000000000000000e4390e43918811000000000000000000000000000000000000000000000000000000013c4f13c4f13c4f044110000000000000000000000000000000000000000000000000004411044110441104411044080000000000000000000000000000000000000000000000441104411044110441104408020080000000000000000000000000000000000000000044110441104411044110440802008020080000000000000000000000000000000001104411044110441104411044080200802008020080000000000000000000000000000110441104411044110441104408020080200802008020080000000000000000000004411044110441104411044110440802008020080200802008020080000000000000000441104411044110441104411044080200802008020080200802008020080000000000000000000000000000000000000000000000000000000000000037fdfb7ddf004000000000000000000000000000000000000000000000000000000000c0300c0300c03008000000000000000000000000000000000000000000000000000000c0300c0300c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x21470000000000041882c00000000851ca30e0000000c624b39048000010728c39049400318830e4125166041c92ce45255765a,0xdef7a00000000000000000000000000000000000000000000000000000000000000379de377ddb750000000000000000000000000000000000000000000000000000000000320c8320c80d0340d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd373dcb71000000000000000000000000000000000000000000000000000000000000dc36fdbb6ddb36b00000000000000000000000000000000000000000000000000000000c83e0f83e0f80d0340d0000000000000000000000000000000000000000000000036a0681a0681a0681a0340d0340d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da76800000000000000000000000000000000000000000000000000000000000000367d9b65d903400000000000000000000000000000000000000000000000000000000002f0bc2f0bc2f0d034000000000000000000000000000000000000000000000000000741d0741d0741d0740c0300c0000000000000000000000000000000000000000000000201a0681a0681a068340300c0300d00000000000000000000000000000000000000000200c0300c0300c0300c0300c0300d0340d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000363d8b61000000000000000000000000000000000000000000000000000000000000d804711c470bc34000000000000000000000000000000000000000000000000000002f0bc2f0bc2f0bc340d0340000000000000000000000000000000000000000000000001d0741d0741d0741d0d00c0300c00000000000000000000000000000000000000000200802008020080741d0740c0300c0300c000000000000000000000000000000000000200802008020080300c0300c0300c0300c0300c0000000000000000000000000000000200802008020080300c0300c0300c0300c0300c0300d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7f5ed743400000000000000000000000000000000000000000000000000000000004711c4711c470d00800000000000000000000000000000000000000000000000000d702f0bc2f0bc2f0bc0802034000000000000000000000000000000000000000000000d6c1d0741d0741d0741d0200c0300c0000000000000000000000000000000000000000020080200802008020080200c0300c0300c00000000000000000000000000000000000020080200802008020080200c0300c0300c0300c000000000000000000000000000000020080200802008020080200c0300c0300c0300c0300c0000000000000000000000000020080200802008020080200c0300c0300c0300c0300c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035ad6758000000000000000000000000000000000000000000000000000000000000d5f561384e13834000000000000000000000000000000000000000000000000000000008c2308c2308c23020080000000000000000000000000000000000000000000000442308c2308c2308c2308c080200800000000000000000000000000000000000000000440802008020080200802008020080200800000000000000000000000000000000000044080200802008020080200802008020080300c000000000000000000000000000000044080200802008020080200802008020080300c0300c0000000000000000000000000044080200802008020080200802008020080300c0300c0300c00000000000000000000044080200802008020080200802008020080300c0300c0300c0300c000000000000000044080200802008020080200802008020080300c0300c0300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000d5754d4c0400000000000000000000000000000000000000000000000000000000001f07c1f07c1f00800000000000000000000000000000000000000000000000000000000300c0300c0300c0200000000000000000000000000000000000000000000000000000000000300c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x21060000000000031472400000000441882cd0000000c520a34f4400000c620b3904930021482cd3d14d55c31ca30e41251661a,0xd4b5100000000000000000000000000000000000000000000000000000000000000000d434fd3b4d000000000000000000000000000000000000000000000000000000000000d334bd2806018060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349d234700000000000000000000000000000000000000000000000000000000000000346d1744d0f4200000000000000000000000000000000000000000000000000000000004010040100090240900000000000000000000000000000000000000000000000000000370dc4010040024090240600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034100000000000000000000000000000000000000000000000000000000000000000d033fcf85a000000000000000000000000000000000000000000000000000000000000158561e0781685a00000000000000000000000000000000000000000000000000000000b42d0b42d0b40d024090000000000000000000000000000000000000000000000033d064190641906419024090240900000000000000000000000000000000000000000033c064190641906419024090240902409000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033bceb3900000000000000000000000000000000000000000000000000000000000000338cdf361682a0000000000000000000000000000000000000000000000000000000cd4320c8320c84a0a82a000000000000000000000000000000000000000000000000000681a0681a0681a0a80d0340d0000000000000000000000000000000000000000003340681a0681a0681a0682a0340d0340d000000000000000000000000000000000000000c0300c0300c18419064190340d0340d034090000000000000000000000000000000000c0300c0300c0340d0340d0340d0340d03409024090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000333cc877000000000000000000000000000000000000000000000000000000000000cc730cbf2e0a82a0000000000000000000000000000000000000000000000000000000cb4320f83e0f82a0a82a0000000000000000000000000000000000000000000000032c0681a0681a0681a0300c0340d0000000000000000000000000000000000000000caf2a0681a0681a0681a0680c0340d0340d00000000000000000000000000000000000ca40c0300c0300c0300c0300c0340d0340d0340d000000000000000000000000000000ca00c0300c0300c0300c0300c0340d0340d0340d0340d00000000000000000000000000000c0300c0300c0300c0300c0340d0340d0340d0340d0340d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9f2600000000000000000000000000000000000000000000000000000000000000325c9323c88340000000000000000000000000000000000000000000000000000000c843e0f83e0f8770d00c000000000000000000000000000000000000000000000003200741d0741d0741d0740c0300c000000000000000000000000000000000000000000008020080201d0741d074340300c0300c0000000000000000000000000000000000000008020080200c0300c0300c0300c0300c0300c00000000000000000000000000000000008020080200c0300c0300c0300c0300c0300c0340d000000000000000000000000000008020080200c0300c0300c0300c0300c0300c0340d0340d0000000000000000000000008020080200c0300c0300c0300c0300c0300c0340d0340d0340d00000000000000000008020080200c0300c0300c0300c0300c0300c0340d0340d0340d0340d000000000000000000000000000000000000000000000000000000000000000000031fc7b1d00000000000000000000000000000000000000000000000000000000031cc6f1a07c1f0280000000000000000000000000000000000000000000000000000c640300c0300c0300c0200000000000000000000000000000000000000000000000000c600300c0300c0300c03008000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x10c500000000000210620000000000314724b0000000441892ce4000000851ca30f4530010c724c3904945821892ce412516619,0x3170000000000000000000000000000000000000000000000000000000000000000000316c571400000000000000000000000000000000000000000000000000000000000000313c480702c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c471000000000000000000000000000000000000000000000000000000000000000000c3f0ec370c000000000000000000000000000000000000000000000000000000000000c2f0ac24050140500000000000000000000000000000000000000000000000000000000f43d1084201405014070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000308c1f0600000000000000000000000000000000000000000000000000000000000000305c1303c0b010000000000000000000000000000000000000000000000000000000000370dc370dc060180600000000000000000000000000000000000000000000000000000140501405014018060180600000000000000000000000000000000000000000000000015054150541501806018060140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000bfefe15826000000000000000000000000000000000000000000000000000000000000bf6fc1583c0983c000000000000000000000000000000000000000000000000000001906419064190640902409000000000000000000000000000000000000000000000002fb05014050140502602409024060000000000000000000000000000000000000000beaf9050140501405014024090240601806000000000000000000000000000000000000340d0340d0501405014050090240601806018060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be03c000000000000000000000000000000000000000000000000000000000000002f7bdaf50b4260000000000000000000000000000000000000000000000000000000002f4100320c8260982600000000000000000000000000000000000000000000000000bcc1906419064190980d03409000000000000000000000000000000000000000000000bc81906419064190640d0340902409000000000000000000000000000000000000000c184610641906419064190340902409024090000000000000000000000000000000000c0340d0340d0340d0340d0340902409024090240900000000000000000000000000000c0340d0340d0340d0340d03409024090240902409024060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f100000000000000000000000000000000000000000000000000000000000000000002f0bbc2a0000000000000000000000000000000000000000000000000000000002ee0c8320c8320a82a000000000000000000000000000000000000000000000000000004a1284a1284a1282a0a82a000000000000000000000000000000000000000000000bb41a0681a0681a0681a0340d0340d00000000000000000000000000000000000000000300c0300c0300c0681a0a80d0340d0340d000000000000000000000000000000000000300c0300c0300c0340d0340d0340d0340d0340d0000000000000000000000000000000300c0300c0300c0340d0340d0340d0340d0340d0240900000000000000000000000000300c0300c0300c0340d0340d0340d0340d0340d0240902409000000000000000000000300c0300c0300c0340d0340d0340d0340d0340d0240902409024090000000000000000000000000000000000000000000000000000000000000000000000bb2eb000000000000000000000000000000000000000000000000000000000000baae9ba2e701002000000000000000000000000000000000000000000000000000000300c0300c0300c03000000000000000000000000000000000000000000000000000000300c0300c0300c0300800000000000000000000000000000000000000000000000002e600c0300c0300c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x440000000000000851c00000000010c620a00000000210724c3800000431492cd4120000c620b34f45354114828d3d14d55d9,0x2e500000000000000000000000000000000000000000000000000000000000000000b901304c130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8ee2000000000000000000000000000000000000000000000000000000000000002e1b800b02c0f0000000000000000000000000000000000000000000000000000000002dfb7add02c0f03c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dc00000000000000000000000000000000000000000000000000000000000000000002dbb6ad9000000000000000000000000000000000000000000000000000000000000164591640501c0700000000000000000000000000000000000000000000000000000001543d0f43f01c0701c0700000000000000000000000000000000000000000000000000058160581601c0701c0701c070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b603100000000000000000000000000000000000000000000000000000000000000000b5c310c431000000000000000000000000000000000000000000000000000000000042108420880601805000000000000000000000000000000000000000000000000000001505415054150180501405000000000000000000000000000000000000000000000b581505415054150180501405014050000000000000000000000000000000000000000b54150541505415054050140501405014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d400000000000000000000000000000000000000000000000000000000000000000002d30c425000000000000000000000000000000000000000000000000000000000000002d21002b0942500000000000000000000000000000000000000000000000000002d1b40370dc370940902406000000000000000000000000000000000000000000000002cf05014050140502502406018060000000000000000000000000000000000000000002ce05014050140501402406018060180600000000000000000000000000000000000036cd0501405014050140500601806018060180600000000000000000000000000000003409024090240902409024150180601806018060140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ccb2c26000000000000000000000000000000000000000000000000000000000000b2ac9158320982600000000000000000000000000000000000000000000000000000000b42d0b42d0b42609826000000000000000000000000000000000000000000000002c806419064190641909809024090000000000000000000000000000000000000000002c7064190641906419064090240902409000000000000000000000000000000000000000d0340d0340d0340d064260240902409024090000000000000000000000000000000000d0340d0340d0340d024090240902409024090240600000000000000000000000000000d0340d0340d0340d024090240902409024090240601806000000000000000000000000d0340d0340d0340d024090240902409024090240601806018060000000000000000000000000000000000000000000000000000000000000000000000002c6000000000000000000000000000000000000000000000000000000000000002c5b12c317c020000000000000000000000000000000000000000000000000000000b081f07c1f07c0a008000000000000000000000000000000000000000000000000000000c0300c0300c0300c00000000000000000000000000000000000000000000000002c100c0300c0300c0300c0200000000000000000000000000000000000000000000000000000000000000c0300c03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x30000000000000441800000000000851c90000000010c620a30000000210728c3910000841ca30f45354010728c390494598,0x360d83a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c000000000000000000000000000000000000000000000000000000000000000000afc1304c1c000000000000000000000000000000000000000000000000000000000000afabd04c1c0701c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af2bb000000000000000000000000000000000000000000000000000000000000002baae40b02c0f0000000000000000000000000000000000000000000000000000000002b81184602c0f03c0f00000000000000000000000000000000000000000000000000000491244902c0f03c0f03c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b00000000000000000000000000000000000000000000000000000000000000000000590ec3b0000000000000000000000000000000000000000000000000000000000000f43d0ec0701c070000000000000000000000000000000000000000000000000000000154550f43301c0701c070000000000000000000000000000000000000000000000000005c1705c1701c0701c0701c0b00000000000000000000000000000000000000000000005c1705c1705c0701c0701c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc2400000000000000000000000000000000000000000000000000000000000000000adc22090240000000000000000000000000000000000000000000000000000000002b610842088060180500000000000000000000000000000000000000000000000000ad41505415054240180501405000000000000000000000000000000000000000000000ad01505415054150180501405014050000000000000000000000000000000000000000aceb205816058160580501405014050140700000000000000000000000000000000009ac6b005816058160581601405014050140701c070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abc3100000000000000000000000000000000000000000000000000000000000000000abaad094250000000000000000000000000000000000000000000000000000000002ac0dc370dc250942500000000000000000000000000000000000000000000000000aac1405014050140940901806000000000000000000000000000000000000000000000aa8140501405014050090180601806000000000000000000000000000000000000000d034140501405014050140180601806018060000000000000000000000000000000000d034090240902409024090940601806018060180600000000000000000000000000000d034090240902409024090180601806018060180601405000000000000000000000000d0340902409024090240901806018060180601806014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa6a817c020000000000000000000000000000000000000000000000000000000002a707c1f07c0a0080000000000000000000000000000000000000000000000000000a9aa507c1f07c1f0280000802000000000000000000000000000000000000000000000a900300c0300c0300c0200000000000000000000000000000000000000000000000000a8c0300c0300c0300c03008000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x20000000000000031400000000000441880000000000851c92c00000010c620a34f0000441892ce4125000c624b390494598,0x176a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280a028000000000000000000000000000000000000000000000000000000000000002a10a0280d8360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000000000000000000000000000000a7c1204c13000000000000000000000000000000000000000000000000000000000000a7a9d04c1304c1300000000000000000000000000000000000000000000000000000001806004c1304c130701c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a729b0000000000000000000000000000000000000000000000000000000000000029aa640b02c0b0000000000000000000000000000000000000000000000000000000000461187602c0b03c0f00000000000000000000000000000000000000000000000000000491244902c0b03c0f03c0f0000000000000000000000000000000000000000000000002c0b02c0b00b03c0f03c0f03c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b000000000000000000000000000000000000000000000000000000000000000000003b0ec3b000000000000000000000000000000000000000000000000000000000000a603d0a405014070000000000000000000000000000000000000000000000000000000a5c550f4160140701c070000000000000000000000000000000000000000000000000005816058160140701c0701c07000000000000000000000000000000000000000000296a541705c1705c0701c0701c0702c0b0000000000000000000000000000000000000294a4c1705c1705c1701c0701c0702c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f00000000000000000000000000000000000000000000000000000000000000000a4a9108824000000000000000000000000000000000000000000000000000000000000a40420dc24090240000000000000000000000000000000000000000000000000000014050140501409006018060000000000000000000000000000000000000000000000028f05415054150542401806014050000000000000000000000000000000000000000a3a8d054150541505415018060140501405000000000000000000000000000000000000240902415054150541505406014050140501405000000000000000000000000000000024090240601806018060180601405014050140501407000000000000000000000000002409024060180601806018060140501405014050140701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028ca2c02000000000000000000000000000000000000000000000000000000000000a2a8907c04008020000000000000000000000000000000000000000000000000000288a1c1f07c1f02802008020000000000000000000000000000000000000000000000028600c0300c0300c0300000000000000000000000000000000000000000000000000a168400c0300c0300c0300800000000000000000000000000000000000000000000000000000000300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0x1000000000000021470000000000431882800000000841c92cd00000314728c3d14c008520a34f453557,0x14c5214852000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008427000000000000000000000000000000000000000000000000000000000000002830842709c270000000000000000000000000000000000000000000000000000000002820842709c270a028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000281000000000000000000000000000000000000000000000000000000000000000000000f04812000000000000000000000000000000000000000000000000000000000000a027f0481204812000000000000000000000000000000000000000000000000000000015054048120481204c130000000000000000000000000000000000000000000000000018054150120481204c1304c13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016058000000000000000000000000000000000000000000000000000000000000000001600702c0b00000000000000000000000000000000000000000000000000000000027e1185102c0b02c0b000000000000000000000000000000000000000000000000000027d1184602c0b02c0b02c0f0000000000000000000000000000000000000000000000027c080200800b02c0b02c0f03c0f00000000000000000000000000000000000000000027b080200802002c0b02c0f03c0f03c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027a0ec3000000000000000000000000000000000000000000000000000000000000000279108290c0300000000000000000000000000000000000000000000000000000000002780f43d0c00501405000000000000000000000000000000000000000000000000009dc16058160583001405014070000000000000000000000000000000000000000000009d8160581605816014050140701c0700000000000000000000000000000000000002759d0160581605816058050140701c0701c0700000000000000000000000000000000006018060181705c1705c240140701c0701c0701c0b000000000000000000000000000006018060180501405014050140701c0701c0701c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cc02000000000000000000000000000000000000000000000000000000000000002729c41f0080200000000000000000000000000000000000000000000000000000009c26f07c1f02802008020000000000000000000000000000000000000000000000000000c0300c0300c03008000000000000000000000000000000000000000000000000026e00c0300c0300c03008000000000000000000000000000000000000000000000000026d9b00300c0300c0300c020000000000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0xc500000000000210620000000004314724b00000210624b3904800841ca30e453556,0x3a0e84d0000000000000000000000000000000000000000000000000000000000000003a0e84d1344d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c1c0000000000000000000000000000000000000000000000000000000000000000004c1c0701c00000000000000000000000000000000000000000000000000000000000004c1c0701c0842100000000000000000000000000000000000000000000000000000009ac1c0701c084210842100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c000000000000000000000000000000000000000000000000000000000000000000000b03c0f0000000000000000000000000000000000000000000000000000000000000005003c0f03c0f00000000000000000000000000000000000000000000000000000000004903c0f03c0f04812000000000000000000000000000000000000000000000000000002c0b00f03c0f0481204812000000000000000000000000000000000000000000000000380e03803c0f04812048120481300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a82e000000000000000000000000000000000000000000000000000000000000000009a4330b82e0000000000000000000000000000000000000000000000000000000000009a0550c00701c070000000000000000000000000000000000000000000000000000016058160583001c0701c070000000000000000000000000000000000000000000000026705c1705c1701c0701c0702c0b000000000000000000000000000000000000000099a6505c1705c1705c0701c0702c0b02c0b000000000000000000000000000000000009926305c1705c1705c1701c0702c0b02c0b02c0b0000000000000000000000000000000140501405014200802001c0702c0b02c0b02c0b03c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098802000000000000000000000000000000000000000000000000000000000000000009845f0080200000000000000000000000000000000000000000000000000000000026007c1f02802008020000000000000000000000000000000000000000000000000097c0300c0300c0300800000000000000000000000000000000000000000000000000009780300c0300c0300c00000000000000000000000000000000000000000000000000009740300c0300c0300c02000000000000000000000000000000000000000000000000000025c00c0300c0300c03008000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0x20000000000000851c000000000210620a0000010c520a30f4800441892ce412516,0x96e5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c270000000000000000000000000000000000000000000000000000000000000002709c270a02800000000000000000000000000000000000000000000000000000000002709c270a0280a036000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004812000000000000000000000000000000000000000000000000000000000000000000481204813000000000000000000000000000000000000000000000000000000000000048120481304c130000000000000000000000000000000000000000000000000000000150120481304c1304c13000000000000000000000000000000000000000000000000001304c0481304c1304c130701c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e00000000000000000000000000000000000000000000000000000000000000000002590b876000000000000000000000000000000000000000000000000000000000000002581440702c0b000000000000000000000000000000000000000000000000000000095e561182e02c0b02c0b00000000000000000000000000000000000000000000000000954200802002c0b02c0b02c0f00000000000000000000000000000000000000000000095020080200800b02c0b02c0f03c0f000000000000000000000000000000000000025394820080200802002c0b02c0f03c0f03c0f000000000000000000000000000000016519424f0b02c0b02c02c0b02c0f03c0f03c0f048120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000093a4d008020000000000000000000000000000000000000000000000000000000000009301f0100200802000000000000000000000000000000000000000000000000000000300c0300c0300800000000000000000000000000000000000000000000000000000024b00c0300c0300c020000000000000000000000000000000000000000000000000092a4900c0300c0300c03000000000000000000000000000000000000000000000000009224700c0300c0300c030080000000000000000000000000000000000000000000000000000000000000300c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0x20000000000000841800000000021061c90000000851c92cd40000314828d3d04d3,0x1d47500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d83a000000000000000000000000000000000000000000000000000000000000000000d83a0e83a0000000000000000000000000000000000000000000000000000000000000d83a0e83a1344d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c130000000000000000000000000000000000000000000000000000000000000000004c130701c00000000000000000000000000000000000000000000000000000000000004c130701c0701c0000000000000000000000000000000000000000000000000000000000130701c0701c0842100000000000000000000000000000000000000000000000000002460701c0701c084210842100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009145c000000000000000000000000000000000000000000000000000000000000002441400b02c0f0000000000000000000000000000000000000000000000000000000002439085002c0f03c0f00000000000000000000000000000000000000000000000000000200802002c0f03c0f03c0f000000000000000000000000000000000000000000000002410b02c0b00f03c0f03c0f048120000000000000000000000000000000000000000002400b02c0b02c03c0f03c0f0481204812000000000000000000000000000000000008fe3e8f4380e03803c0f03c0f048120481204813000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023c008020000000000000000000000000000000000000000000000000000000000000001f07c020080200000000000000000000000000000000000000000000000000000008ee3a07c0a00800000000000000000000000000000000000000000000000000000000000c0300c0300c02000000000000000000000000000000000000000000000000000023900c0300c0300c0300000000000000000000000000000000000000000000000000002388dc0300c0300c0300800000000000000000000000000000000000000000000000000008d80300c0300c0300c0200000000000000000000000000000000000000000000000000000000000000000004030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[16],0x31800000000000851c800000008418828c3c000210724c390495,0x5e14c530000000000000000000000000000000000000000000000000000000000001785e14c5314852000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008421000000000000000000000000000000000000000000000000000000000000000740842108427000000000000000000000000000000000000000000000000000000000074084210842709c270000000000000000000000000000000000000000000000000000000084210842709c270a02800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d634000000000000000000000000000000000000000000000000000000000000000001400f03c0f0000000000000000000000000000000000000000000000000000000000008ce3203c0f0481200000000000000000000000000000000000000000000000000000008c63003c0f0481204812000000000000000000000000000000000000000000000000008bc380e00f0481204812048130000000000000000000000000000000000000000000008b8380e03804812048120481304c13000000000000000000000000000000000000022d8b22b1304c04812048120481304c1304c1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028020000000000000000000000000000000000000000000000000000000000000000007c020080200000000000000000000000000000000000000000000000000000000022a07c0a0080000000000000000000000000000000000000000000000000000000000000300c0300c0200000000000000000000000000000000000000000000000000000008a40300c0300c0300000000000000000000000000000000000000000000000000000008a00300c0300c0300c000000000000000000000000000000000000000000000000000089e2600c0300c0300c0200000000000000000000000000000000000000000000000000000000000100c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[17],0x8000000000000114700000000110620a34000210620b34f412,0x1745d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000270a0280a0360000000000000000000000000000000000000000000000000000000000270a0280a0360d836000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000481204813000000000000000000000000000000000000000000000000000000000000048120481304c130000000000000000000000000000000000000000000000000000000894120481304c1304c1c000000000000000000000000000000000000000000000000001304c0481304c1304c1c0701c00000000000000000000000000000000000000000022488e220481304c1304c1c0701c07021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c020000000000000000000000000000000000000000000000000000000000000000007c0200802000000000000000000000000000000000000000000000000000000000000884040080000000000000000000000000000000000000000000000000000000000000000c0300c0200000000000000000000000000000000000000000000000000000000022000c0300c0300000000000000000000000000000000000000000000000000000000021f00c0300c0300c00000000000000000000000000000000000000000000000000000021e00c0300c0300c0200000000000000000000000000000000000000000000000000000008740300c0300c030000000000000000000000000000000000000000000000000000000000000000000c0300c000000000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0xc51c92cd3d1,0xa008020000000000000000000000000000000000000000000000000000000000000001f008000000000000000000000000000000000000000000000000000000000000000021c028020000000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000000000300c0300c0000000000000000000000000000000000000000000000000000000000000300c0300c0300000000000000000000000000000000000000000000000000000000000300c0300c0300000000000000000000000000000000000000000000000000000000000000c0300c0300c000000000000000000000000000,0⟩,
  ⟨[19],0x418828c390,0x80000000000000000000000000000000000000000000000000000000000000000000028020000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000000000000c0300c0300c000000000000000000000000000,0⟩,
  ⟨[20],0x418828c390,0x28000000000000000000000000000000000000000000000000000000000000000000086c020000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000000000000c0300c030000000000000000000000000000000000000000000000000000000000008680300c0300c000000000000000000000000000,0⟩,
  ⟨[21],0x14724b34f,0x20000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000000000300c0300c000000000000000000000000000,0⟩,
  ⟨[22],0xc,0xc000000000000000000000000000,0⟩,
  ⟨[23],0xc,0xc000000000000000000000000000,0⟩,
  ⟨[24],0xc,0xc000000000000000000000000000,0⟩,
  ⟨[25],0xb,0x0,0⟩,
  ⟨[26],0xb,0x0,0⟩,
  ⟨[27],0xb,0x0,0⟩,
  ⟨[28],0xa,0x0,0⟩,
  ⟨[10,9],0x31400000000010c520a00000000318828d3c00010c624b34f494,0x2201405000000000000000000000000000000000000000000000000000000000000000150140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000002b024060000000000000000000000000000000000000000000000000000000000000002b024060180600000000000000000000000000000000000000000000000000000000ac14024060180601806000000000000000000000000000000000000000000000000000501402406018060180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a0340d0000000000000000000000000000000000000000000000000000000000000b42d0340d0240900000000000000000000000000000000000000000000000000000000b42d0340d0240902409000000000000000000000000000000000000000000000000008642a0340d0240902409024090000000000000000000000000000000000000000002180a82a0340d0240902409024090240600000000000000000000000000000000000002170340d0340d02409024090240902406018060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000100a008000000000000000000000000000000000000000000000000000000000002160280a00c000000000000000000000000000000000000000000000000000000000002150280a00c00000000000000000000000000000000000000000000000000000000000214028000080000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,10],0x10c000000000008418900000000214728c3c00000c520a30f453,0x5000000000000000000000000000000000000000000000000000000000000000000000501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002409000000000000000000000000000000000000000000000000000000000000000000ac09018060000000000000000000000000000000000000000000000000000000000000ac09018060180600000000000000000000000000000000000000000000000000000140500901806018060180600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000680d0000000000000000000000000000000000000000000000000000000000000002d0b40d0340900000000000000000000000000000000000000000000000000000000002d0b40d03409024090000000000000000000000000000000000000000000000000084c2d0a80d034090240902409000000000000000000000000000000000000000000000848190a80d0340902409024090240900000000000000000000000000000000000002118400d0340d03409024090240902409018060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000000000000a0080200000000000000000000000000000000000000000000000000000000000083c0a028020000000000000000000000000000000000000000000000000000000000008380a028030000000000000000000000000000000000000000000000000000000000008340a0000200000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,8],0x31800000000010c620a0000000441882cd3c000210724b390492,0x3001c0b0000000000000000000000000000000000000000000000000000000000008301701c0b02c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000006018050000000000000000000000000000000000000000000000000000000000000880601805014050000000000000000000000000000000000000000000000000000000054150180501405014050000000000000000000000000000000000000000000000000082c1601805014050140501407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000000000ac09024090000000000000000000000000000000000000000000000000000000000000ac2b024090240600000000000000000000000000000000000000000000000000000000ac2b0240902406018060000000000000000000000000000000000000000000000020a0501402409024060180601806000000000000000000000000000000000000000000209050140240902406018060180601806000000000000000000000000000000000000020802409024090240601806018060180601405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c0000000000000000000000000000000000000000000000000000000000000000000028030000000000000000000000000000000000000000000000000000000000000000a0280a0000000000000000000000000000000000000000000000000000000000000000a0280a000000000000000000000000000000000000000000000000000000000000002070280a00000000000000000000000000000000000000000000000000000000000081a0500800000000000000000000000000000000000000000000000000000000000000810020000000000000000000000000000000000000000000000000000000000000000080c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[11,9],0x11000000000000841c900000000314724c3800010c520a34f453,0x7000000000000000000000000000000000000000000000000000000000000000008080702c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018060000000000000000000000000000000000000000000000000000000000000000008806014050000000000000000000000000000000000000000000000000000000000220540601405014050000000000000000000000000000000000000000000000000000015054060140501405014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040064090000000000000000000000000000000000000000000000000000000000000002b064090240900000000000000000000000000000000000000000000000000000000002b098090240901806000000000000000000000000000000000000000000000000000002b050090240901806018060000000000000000000000000000000000000000000008041409809024090180601806018060000000000000000000000000000000000000000800090240902409018060180601806018050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff00000000000000000000000000000000000000000000000000000000000000000001fe008000000000000000000000000000000000000000000000000000000000000000000a008000000000000000000000000000000000000000000000000000000000000000280a028000000000000000000000000000000000000000000000000000000000000000280a028000000000000000000000000000000000000000000000000000000000001fd7f002008000000000000000000000000000000000000000000000000000000000001fb00800000000000000000000000000000000000000000000000000000000000000001fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[11,10],0x8000000000004314800000000210724c3800000851c930e412,0x1c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000060180500000000000000000000000000000000000000000000000000000000000000022018050140500000000000000000000000000000000000000000000000000000000541501805014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f009000000000000000000000000000000000000000000000000000000000000000000ac190240900000000000000000000000000000000000000000000000000000000003c0ac260240902406000000000000000000000000000000000000000000000000000003c0ac260240902406018060000000000000000000000000000000000000000000007e42b050260240902406018060180600000000000000000000000000000000000000007e014050090240902406018060180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000001f7028020000000000000000000000000000000000000000000000000000000000000000a028020000000000000000000000000000000000000000000000000000000000000000a0280a0000000000000000000000000000000000000000000000000000000000007d80a008020000000000000000000000000000000000000000000000000000000000007d402008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,11],0x400000000000021060000000010c520b3400000441892ce413,0x700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180600000000000000000000000000000000000000000000000000000000000000000018060140500000000000000000000000000000000000000000000000000000000000005406014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000000000003c024090000000000000000000000000000000000000000000000000000000000000003c098090240900000000000000000000000000000000000000000000000000000000f02b098090240901806000000000000000000000000000000000000000000000001f40f02b098090240901806018060000000000000000000000000000000000000000001f3050090240902409018060180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000007c80a008000000000000000000000000000000000000000000000000000000000000000100a008000000000000000000000000000000000000000000000000000000000001f10100a008000000000000000000000000000000000000000000000000000000000001f0028020080000000000000000000000000000000000000000000000000000000007bdee008020000000000000000000000000000000000000000000000000000000000007b402000000000000000000000000000000000000000000000000000000000000000007b0000000000000000000000000000000000000000000,9⟩,
  ⟨[12,8],0x21000000000000851c900000000314828c3800010c620b34f453,0x16045000000000000000000000000000000000000000000000000000000000000000000800f03c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001407000000000000000000000000000000000000000000000000000000000000000290140701c070000000000000000000000000000000000000000000000000000000000160140701c0701c0700000000000000000000000000000000000000000000000000001eb05c0701c0701c0702c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250180600000000000000000000000000000000000000000000000000000000000000022018060180600000000000000000000000000000000000000000000000000000007a822088060180601805000000000000000000000000000000000000000000000000007a415054060180601805014050000000000000000000000000000000000000000000007a01505406018060180501405014050000000000000000000000000000000000000000025e7058060180601805014050140501407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a008020000000000000000000000000000000000000000000000000000000000000280a008000000000000000000000000000000000000000000000000000000000000000280a00c000000000000000000000000000000000000000000000000000000000001e60280a028000000000000000000000000000000000000000000000000000000000001e50280000c0000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[12,9],0x8000000000004318800000000210624b3400000851ca30e413,0x3c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000501c070000000000000000000000000000000000000000000000000000000000000a41601c0701c0700000000000000000000000000000000000000000000000000000007901705c0701c0701c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40600000000000000000000000000000000000000000000000000000000000000000088250180600000000000000000000000000000000000000000000000000000000000008825018060180600000000000000000000000000000000000000000000000000001e308825018060180601405000000000000000000000000000000000000000000000001e205415018060180601405014050000000000000000000000000000000000000000000090540601806018060140501405014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000001f008020000000000000000000000000000000000000000000000000000000000000000a028020000000000000000000000000000000000000000000000000000000000007840a028030000000000000000000000000000000000000000000000000000000000007800a0280300000000000000000000000000000000000000000000000000000000000000800000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,10],0x21070000000010c620a3400000841892cd412,0x1407000000000000000000000000000000000000000000000000000000000000000000140701c070000000000000000000000000000000000000000000000000000000000160580701c0701c070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250000000000000000000000000000000000000000000000000000000000000000000022018060000000000000000000000000000000000000000000000000000000000000c422094060180600000000000000000000000000000000000000000000000000000000c4220940601806018050000000000000000000000000000000000000000000000000008815094060180601805014050000000000000000000000000000000000000000001df05415018060180601805014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100200000000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000002802008000000000000000000000000000000000000000000000000000000000001de0280a008000000000000000000000000000000000000000000000000000000000001dd0280a02800000000000000000000000000000000000000000000000000000000000002028000080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[12,11],0x10c50000000000851c93000000431882cd3d0,0x5000000000000000000000000000000000000000000000000000000000000000000000501c070000000000000000000000000000000000000000000000000000000000000000501c0701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009406000000000000000000000000000000000000000000000000000000000000001dc0c4060180600000000000000000000000000000000000000000000000000000000003108825018060180600000000000000000000000000000000000000000000000000000310882501806018060140500000000000000000000000000000000000000000000076c090540601806018060140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000a00800000000000000000000000000000000000000000000000000000000000000010040080200000000000000000000000000000000000000000000000000000000000001004008020000000000000000000000000000000000000000000000000000000001da0100a028020000000000000000000000000000000000000000000000000000000001d90080a0000200000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,12],0x840000000000431882c000000214728c390,0x1407000000000000000000000000000000000000000000000000000000000000000000140701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000000000002b01806000000000000000000000000000000000000000000000000000000000000760310940601806000000000000000000000000000000000000000000000000000000075c31094060180601805000000000000000000000000000000000000000000000001d60241501806018060180501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000040280200800000000000000000000000000000000000000000000000000000000000004010020080000000000000000000000000000000000000000000000000000000007540401002008000000000000000000000000000000000000000000000000000000000750020100200800000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,7],0x21000000000000c51c800000004318828c38000210620a34f453,0x17013000000000000000000000000000000000000000000000000000000000000000000e01304c1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330b80b000000000000000000000000000000000000000000000000000000000000001d305c0b02c0b0000000000000000000000000000000000000000000000000000000001d20800b02c0b02c0f00000000000000000000000000000000000000000000000000000007440b02c0b02c0f03c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000000000601405000000000000000000000000000000000000000000000000000000000000740290140501405000000000000000000000000000000000000000000000000000000073c15090050140501405000000000000000000000000000000000000000000000000007381605805014050140501c070000000000000000000000000000000000000000000007342905824014050140501c0701c0700000000000000000000000000000000000000007300605c05014050140501c0701c0701c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280200000000000000000000000000000000000000000000000000000000000000000028020080200000000000000000000000000000000000000000000000000000000000072c0a000000000000000000000000000000000000000000000000000000000000000007280a00c000000000000000000000000000000000000000000000000000000000000007240300c000000000000000000000000000000000000000000000000000000000001c871c03000000000000000000000000000000000000000000000000000000000000001c600800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[13,8],0x10c000000000004418800000000314724b3400000c51c930e3d0,0x1c5000000000000000000000000000000000000000000000000000000000000000000003804c1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000000000000000000000000000000000000000000000000000cc2e02c0b00000000000000000000000000000000000000000000000000000000000005c1702c0b02c0b00000000000000000000000000000000000000000000000000000007102002c0b02c0b03c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002201805000000000000000000000000000000000000000000000000000000000000001c301805014050000000000000000000000000000000000000000000000000000000001c20a405014050140500000000000000000000000000000000000000000000000000001c105816014050140501407000000000000000000000000000000000000000000000001c00581601405014050140701c070000000000000000000000000000000000000000001bf0581601405014050140701c0701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a008020000000000000000000000000000000000000000000000000000000000000000a028000000000000000000000000000000000000000000000000000000000000000000a028000000000000000000000000000000000000000000000000000000000000000000a028000000000000000000000000000000000000000000000000000000000000006f80300c000000000000000000000000000000000000000000000000000000000000006f402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,9],0x214700000000210620a3000000841c92cd390,0xb80b000000000000000000000000000000000000000000000000000000000000000330b80b02c0b0000000000000000000000000000000000000000000000000000000001bc0800b02c0b02c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc060000000000000000000000000000000000000000000000000000000000000000008822014050000000000000000000000000000000000000000000000000000000000006ec29090050140500000000000000000000000000000000000000000000000000000006e815090050140501405000000000000000000000000000000000000000000000000006e41609005014050140501c070000000000000000000000000000000000000000000006e00605805014050140501c0701c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006dc0200000000000000000000000000000000000000000000000000000000000000000028020000000000000000000000000000000000000000000000000000000000000000a02802000000000000000000000000000000000000000000000000000000000000001b60280a000000000000000000000000000000000000000000000000000000000000001b502803000000000000000000000000000000000000000000000000000000000000001b4008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[13,10],0x10c60000000000c51c930000004318828c38f,0x2e000000000000000000000000000000000000000000000000000000000000000000002e02c0b00000000000000000000000000000000000000000000000000000000000005c1702c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220180500000000000000000000000000000000000000000000000000000000000000022088050140500000000000000000000000000000000000000000000000000000000003f0a42401405014050000000000000000000000000000000000000000000000000000029058240140501405014070000000000000000000000000000000000000000000006cc160180501405014050140701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000a008000000000000000000000000000000000000000000000000000000000000000280a008000000000000000000000000000000000000000000000000000000000000000280a008000000000000000000000000000000000000000000000000000000000000006c80a028000000000000000000000000000000000000000000000000000000000000006c4020080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[13,11],0x840000000000441882c000000314828c38f,0xcc0b0000000000000000000000000000000000000000000000000000000000000000005c0b02c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000006c0060140500000000000000000000000000000000000000000000000000000000000008822014050140500000000000000000000000000000000000000000000000000000000fc15090050140501405000000000000000000000000000000000000000000000001af0580601405014050140501c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae0280000000000000000000000000000000000000000000000000000000000000000004028020000000000000000000000000000000000000000000000000000000000006b404028020000000000000000000000000000000000000000000000000000000000006b00a028020000000000000000000000000000000000000000000000000000000000006ac04008020000000000000000000000000000000000000000000000000000000000006a802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[13,12],0x200000000000314728000000110724b350,0x2c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a901805000000000000000000000000000000000000000000000000000000000000001a808805014050000000000000000000000000000000000000000000000000000000001a7088240140501405000000000000000000000000000000000000000000000000006981601805014050140501407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000100a008000000000000000000000000000000000000000000000000000000000001a50100a008000000000000000000000000000000000000000000000000000000000001a401002008000000000000000000000000000000000000000000000000000000000001a301002008000000000000000000000000000000000000000000000000000000000001a2008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,13],0x11072400000010c620b350,0x310000000000000000000000000000000000000000000000000000000000000000068431090050000000000000000000000000000000000000000000000000000000001a067c31090050140500000000000000000000000000000000000000000000000000000150180601405014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019e000000000000000000000000000000000000000000000000000000000000000000019d010020000000000000000000000000000000000000000000000000000000000006719b01002000000000000000000000000000000000000000000000000000000000000669990080200000000000000000000000000000000000000000000000000000000019865d9600802000000000000000000000000000000000000000000000000000000000195028020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,7],0x10c000000000004318700000000314724b3400000851c930e390,0x194000000000000000000000000000000000000000000000000000000000000000000002108421000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193000000000000000000000000000000000000000000000000000000000000000000004503c0f0000000000000000000000000000000000000000000000000000000000006482c03c0f0481200000000000000000000000000000000000000000000000000000000019103c0f0481204812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002901405000000000000000000000000000000000000000000000000000000000000001900140501c0700000000000000000000000000000000000000000000000000000000018f0580501c0701c07000000000000000000000000000000000000000000000000000018e05c0501c0701c0701c0b0000000000000000000000000000000000000000000000018d0cc1701c0701c0701c0b02c0b00000000000000000000000000000000000000000018c05c0501c0701c0701c0b02c0b02c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000a008000000000000000000000000000000000000000000000000000000000000000000a00c000000000000000000000000000000000000000000000000000000000000000000a00c0200000000000000000000000000000000000000000000000000000000000062c0300c030000000000000000000000000000000000000000000000000000000000006280000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[14,8],0x8000000000000214700000000210620a3000000841882cd390,0x842100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001140f0000000000000000000000000000000000000000000000000000000000000018903c0f03c120000000000000000000000000000000000000000000000000000000001880b00f03c120481200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a405000000000000000000000000000000000000000000000000000000000000000000a4050140700000000000000000000000000000000000000000000000000000000000061c050140701c070000000000000000000000000000000000000000000000000000000058160140701c0701c0700000000000000000000000000000000000000000000000000618170140701c0701c0702c0b000000000000000000000000000000000000000000000614170140701c0701c0702c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000002802000000000000000000000000000000000000000000000000000000000000000000280a0000000000000000000000000000000000000000000000000000000000000000a00c0300000000000000000000000000000000000000000000000000000000000000184000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[14,9],0x10c60000000010c51c93000000441882cc3cf,0x45000000000000000000000000000000000000000000000000000000000000000000004503c0f00000000000000000000000000000000000000000000000000000000000060c0f03c0f04812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000002901405000000000000000000000000000000000000000000000000000000000000000290a40501c070000000000000000000000000000000000000000000000000000000001820580501c0701c0700000000000000000000000000000000000000000000000000001810900501c0701c0701c0b0000000000000000000000000000000000000000000006017f05c0501c0701c0701c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017e0000000000000000000000000000000000000000000000000000000000000000007c020080000000000000000000000000000000000000000000000000000000000000002802008000000000000000000000000000000000000000000000000000000000000000280a0080000000000000000000000000000000000000000000000000000000000017d0280a00c000000000000000000000000000000000000000000000000000000000000000280300c0000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,10],0x840000000000841882c000000314724b38f,0x1140f0000000000000000000000000000000000000000000000000000000000000000003c0f03c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a405000000000000000000000000000000000000000000000000000000000000000000a405014070000000000000000000000000000000000000000000000000000000000000a4290140701c070000000000000000000000000000000000000000000000000000000058240140701c0701c070000000000000000000000000000000000000000000000017c05c050140701c0701c0702c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017b008000000000000000000000000000000000000000000000000000000000000000000a008020000000000000000000000000000000000000000000000000000000000000000a008020000000000000000000000000000000000000000000000000000000000000000a028020000000000000000000000000000000000000000000000000000000000000000a00c0300000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,11],0x430000000000031482c000000210724c34e,0x45000000000000000000000000000000000000000000000000000000000000000000002003c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a01405000000000000000000000000000000000000000000000000000000000000000290140501c0700000000000000000000000000000000000000000000000000000005e4290900501c0701c07000000000000000000000000000000000000000000000001785dc170140501c0701c0701c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000040100200800000000000000000000000000000000000000000000000000000000000004028020080000000000000000000000000000000000000000000000000000000005d8040280a00800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[14,12],0x21072800000010c620b34f,0xfc05000000000000000000000000000000000000000000000000000000000000000000fc05014070000000000000000000000000000000000000000000000000000000001750fc240140701c07000000000000000000000000000000000000000000000000005d016014050140701c0701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000a00800000000000000000000000000000000000000000000000000000000000000010040080200000000000000000000000000000000000000000000000000000000000001004008020000000000000000000000000000000000000000000000000000000001730100400802000000000000000000000000000000000000000000000000000000000172008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[14,13],0xc62400000000c51ca30e,0x1710fc050000000000000000000000000000000000000000000000000000000000005c16f0900501c07000000000000000000000000000000000000000000000000000016e058050140501c0701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016d010020000000000000000000000000000000000000000000000000000000000000016c010020080000000000000000000000000000000000000000000000000000000000016b010020080000000000000000000000000000000000000000000000000000000005a96901002008000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,14],0x852000000000841ca30e,0x5a03f000000000000000000000000000000000000000000000000000000000000001675982401407000000000000000000000000000000000000000000000000000000005816014050140701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059404000000000000000000000000000000000000000000000000000000000000000005900400802000000000000000000000000000000000000000000000000000000000163588040080200000000000000000000000000000000000000000000000000000005856057c040080200000000000000000000000000000000000000000000000000000005780a0080000000000000000000000000000000000000000000000000000000000000057400000000000000000000000000000000,12⟩,
  ⟨[15,6],0xc000000000004314700000004314724b3400000841c92cd390,0x280d836000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000001204813000000000000000000000000000000000000000000000000000000000000000120481304c1300000000000000000000000000000000000000000000000000000000015c0481304c130701c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000000000000000000000000000000000000000000000000000003301c070000000000000000000000000000000000000000000000000000000000000015b01c0701c0b00000000000000000000000000000000000000000000000000000000015a05c0701c0b02c0b00000000000000000000000000000000000000000000000000001591440701c0b02c0b02c0f000000000000000000000000000000000000000000000001581442001c0b02c0b02c0f03c0f0000000000000000000000000000000000000000001570802001c0b02c0b02c0f03c0f03c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000000000000000000000000000000000000000000300c020000000000000000000000000000000000000000000000000000000000000000a00c030080000000000000000000000000000000000000000000000000000000000000a0000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[15,7],0x314600000000210620a3000000851c92cc390,0x15604812000000000000000000000000000000000000000000000000000000000000001550481204c130000000000000000000000000000000000000000000000000000000000005501204c1304c1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc07000000000000000000000000000000000000000000000000000000000000000000cc0701c0700000000000000000000000000000000000000000000000000000000000054c0701c0702c0b000000000000000000000000000000000000000000000000000000005c3001c0702c0b02c0b000000000000000000000000000000000000000000000000005485101c0702c0b02c0b03c0f0000000000000000000000000000000000000000000005442001c0702c0b02c0b03c0f03c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000150008000000000000000000000000000000000000000000000000000000000000000014f028000000000000000000000000000000000000000000000000000000000000000014e00c030000000000000000000000000000000000000000000000000000000000000014d00c0300000000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0x11060000000010c51c92c00000841892cc38f,0x14c0000000000000000000000000000000000000000000000000000000000000000052c1204813000000000000000000000000000000000000000000000000000000000000528120481304c1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000000000000000000000000000000000000000000000000000003301c070000000000000000000000000000000000000000000000000000000000000003001c0701c0b00000000000000000000000000000000000000000000000000000000001701c0701c0b02c0b00000000000000000000000000000000000000000000000000001490800701c0b02c0b02c0f000000000000000000000000000000000000000000000001480800701c0b02c0b02c0f03c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000280a000000000000000000000000000000000000000000000000000000000000001470280a0000000000000000000000000000000000000000000000000000000000000014600c0300000000000000000000000000000000000000000000000000000000000000000028030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0x850000000000841882c000000214724b38e,0x4812000000000000000000000000000000000000000000000000000000000000001450481204c1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b807000000000000000000000000000000000000000000000000000000000000000000cc0701c070000000000000000000000000000000000000000000000000000000000000cc3001c0702c0b000000000000000000000000000000000000000000000000000000005c3001c0702c0b02c0b0000000000000000000000000000000000000000000000014450c0701c0702c0b02c0b03c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000a008000000000000000000000000000000000000000000000000000000000000000000a008000000000000000000000000000000000000000000000000000000000000000000a00c000000000000000000000000000000000000000000000000000000000000000000a00c0000000000000000000000000000000000000000000000000000000000000050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0x30000000000441882c000000214724b34e,0x120481300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000000000000000000000000000000000000000000000000005043001c070000000000000000000000000000000000000000000000000000000000005003301c0701c0b00000000000000000000000000000000000000000000000000000000cc170c00701c0b02c0b0000000000000000000000000000000000000000000000013f4f82001c0701c0b02c0b02c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000a028020000000000000000000000000000000000000000000000000000000000000000a028020000000000000000000000000000000000000000000000000000000000000013d028020000000000000000000000000000000000000000000000000000000000000013c00c030000000000000000000000000000000000000000000000000000000000000013b008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0x20000000000021472800000010c620a30d,0x481200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0070000000000000000000000000000000000000000000000000000000000000003b0c00701c0700000000000000000000000000000000000000000000000000000000003b0cc0701c0702c0b000000000000000000000000000000000000000000000000004e81701c0701c0702c0b02c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000100a0080000000000000000000000000000000000000000000000000000000000000002802008000000000000000000000000000000000000000000000000000000000000000100a00800000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,12],0xc51c92cd,0x402800000000000000000000000000000000000000000000000000000000000000000040280200000000000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000000000000400802000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[15,13],0x8418828c,0x4e404000000000000000000000000000000000000000000000000000000000000000004e004008000000000000000000000000000000000000000000000000000000000000004dc02008000000000000000000000000000000000000000000000000000000000000004d802008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[15,14],0x418828d,0x4d404010020000000000000000000000000000000000000000000000000000000000004d004008020000000000000000000000000000000000000000000000000000000000004cc040080200000000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,15],0x314724c,0x400802000000000000000000000000000000000000000000000000000000000000001320100200800000000000000000000000000000000000000000000000000000000000131010020080000000000000000000000000000000000000000000000000000000000000a00800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13⟩,
  ⟨[16,6],0x8500000000210620a3000000431c928c34f,0x70210000000000000000000000000000000000000000000000000000000000000001c070210842100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001140b0000000000000000000000000000000000000000000000000000000000000000005c0b02c0b0000000000000000000000000000000000000000000000000000000000004c00b02c0b03c0f00000000000000000000000000000000000000000000000000000004bc2e02c0b03c0f03c0f000000000000000000000000000000000000000000000000004b85002c0b03c0f03c0f048120000000000000000000000000000000000000000000004b42c02c0b03c0f03c0f048120481200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00c020000000000000000000000000000000000000000000000000000000000000012c00c030000000000000000000000000000000000000000000000000000000000000000000c03008000000000000000000000000000000000000000000000000000000000000000280300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,7],0x214724b34f,0x200000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[16,8],0x210620a30e,0x8000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[16,9],0x10620a30e,0x802000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000028020000000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[16,10],0xc51c92cd,0x200000000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000300800000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0xc51c92cd,0x40000000000000000000000000000000000000000000000000000000000000000000004008000000000000000000000000000000000000000000000000000000000000000000a008020000000000000000000000000000000000000000000000000000000000000000a00802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0x8418828c,0x2800000000000000000000000000000000000000000000000000000000000000000000100200000000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000001002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[16,13],0x418828c,0x4ac04008020000000000000000000000000000000000000000000000000000000000004a804008020000000000000000000000000000000000000000000000000000000000004a404008020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[16,14],0x314724c,0x12801002000000000000000000000000000000000000000000000000000000000000001270100200800000000000000000000000000000000000000000000000000000000000126010020080000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[16,15],0x314724b,0x125010020000000000000000000000000000000000000000000000000000000000000012448c0400802000000000000000000000000000000000000000000000000000000000122484040080200000000000000000000000000000000000000000000000000000000000400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13⟩,
  ⟨[16,16],0x10624c,0x480040080000000000000000000000000000000000000000000000000000000000000047d1e0100200800000000000000000000000000000000000000000000000000000011d00800000000000000000000000000000000000000000000000000000000000000470030000000000000000000000000,14⟩,
  ⟨[17,6],0x214724b34f,0x200000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000300c0200000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[17,7],0x10620a30e,0xc000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[17,8],0x10620a30e,0x28000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[17,9],0xc51c92cd,0x200000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[17,10],0xc51c92cd,0xa000000000000000000000000000000000000000000000000000000000000000000000a00800000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[17,11],0x418828c,0x2800000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,12],0x418828c,0x100a000000000000000000000000000000000000000000000000000000000000000000100200800000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,10⟩,
  ⟨[17,13],0x314724c,0x11b010020000000000000000000000000000000000000000000000000000000000000011a0080200000000000000000000000000000000000000000000000000000000000000119008020000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[17,14],0x314724b,0x11801004000000000000000000000000000000000000000000000000000000000000001170100200800000000000000000000000000000000000000000000000000000000000116010020080000000000000000000000000000000000000000000000000000000000000300800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[17,15],0x10620a,0x4540400802000000000000000000000000000000000000000000000000000000000000450040080200000000000000000000000000000000000000000000000000000000000002802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13⟩,
  ⟨[17,16],0x10620a,0x44c0400802000000000000000000000000000000000000000000000000000000000000449110100200800000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,14⟩,
  ⟨[17,17],0x451ca,0x40000000000000000000000000000000000000000000000000000000000000011043c040080200000000000000000000000000000000000000000000000000000000010e010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,15⟩,
  ⟨[18,5],0x14724b34f,0x20000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000000000000000000000000000000000000000000300c020000000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[18,6],0x10620a30e,0x8000000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[18,7],0x10620a30e,0x8000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000,5⟩,
  ⟨[18,8],0xc51c92cd,0x2000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,6⟩,
  ⟨[18,9],0x418828c,0x800000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,7⟩,
  ⟨[18,10],0x418828c,0x800000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,8⟩,
  ⟨[18,11],0x418828c,0x1000000000000000000000000000000000000000000000000000000000000000000000280200000000000000000000000000000000000000000000000000000000000000000028020080000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[18,12],0x418828c,0x100a0000000000000000000000000000000000000000000000000000000000000000001004008000000000000000000000000000000000000000000000000000000000000000100400802000000000000000000000000000000000000000000000000000000000000028020000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,10⟩,
  ⟨[18,13],0x14724b,0x10d010020080000000000000000000000000000000000000000000000000000000000010c010020080000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[18,14],0x10620a,0x42c0400802000000000000000000000000000000000000000000000000000000000000428040080200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,15],0x9,0x0,13⟩,
  ⟨[18,16],0x8,0x0,14⟩,
  ⟨[18,17],0x8,0x0,15⟩,
  ⟨[18,18],0x8,0x0,16⟩,
  ⟨[19,5],0x10620a30e,0xc000000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000c03000000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000,3⟩,
  ⟨[19,6],0x10620a30e,0xc000000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000c03000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,4⟩,
  ⟨[19,7],0x51c92cd,0x300000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[19,8],0x418828c,0x0,6⟩,
  ⟨[19,9],0x418828c,0x800000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,7⟩,
  ⟨[19,10],0x418828c,0x2800000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000,8⟩,
  ⟨[19,11],0xa,0x0,9⟩,
  ⟨[19,12],0x9,0x0,10⟩,
  ⟨[19,13],0x9,0x0,11⟩,
  ⟨[19,14],0x9,0x0,12⟩,
  ⟨[19,15],0x8,0x0,13⟩,
  ⟨[19,16],0x8,0x0,14⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,17],0x8,0x0,15⟩,
  ⟨[19,18],0x7,0x0,16⟩,
  ⟨[19,19],0x7,0x0,17⟩,
  ⟨[20,5],0x51c92cd,0x20000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000,3⟩,
  ⟨[20,6],0x51c92cd,0x20000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000,4⟩,
  ⟨[20,7],0xb,0x0,5⟩,
  ⟨[20,8],0xa,0x0,6⟩,
  ⟨[20,9],0xa,0x0,7⟩,
  ⟨[20,10],0xa,0x0,8⟩,
  ⟨[20,11],0x9,0x0,9⟩,
  ⟨[20,12],0x9,0x0,10⟩,
  ⟨[20,13],0x9,0x0,11⟩,
  ⟨[20,14],0x8,0x0,12⟩,
  ⟨[20,15],0x8,0x0,13⟩,
  ⟨[20,16],0x8,0x0,14⟩,
  ⟨[20,17],0x7,0x0,15⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,18],0x7,0x0,16⟩,
  ⟨[20,19],0x7,0x0,17⟩,
  ⟨[20,20],0x7,0x0,18⟩,
  ⟨[21,5],0xb,0x0,3⟩,
  ⟨[21,6],0xb,0x0,4⟩,
  ⟨[21,7],0xa,0x0,5⟩,
  ⟨[21,8],0xa,0x0,6⟩,
  ⟨[21,9],0xa,0x0,7⟩,
  ⟨[21,10],0x9,0x0,8⟩,
  ⟨[21,11],0x9,0x0,9⟩,
  ⟨[21,12],0x9,0x0,10⟩,
  ⟨[21,13],0x8,0x0,11⟩,
  ⟨[21,14],0x8,0x0,12⟩,
  ⟨[21,15],0x8,0x0,13⟩,
  ⟨[21,16],0x7,0x0,14⟩,
  ⟨[21,17],0x7,0x0,15⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,18],0x7,0x0,16⟩,
  ⟨[21,19],0x7,0x0,17⟩,
  ⟨[21,20],0x6,0x0,18⟩,
  ⟨[21,21],0x6,0x0,19⟩,
  ⟨[22,4],0xb,0x0,2⟩,
  ⟨[22,5],0xb,0x0,3⟩,
  ⟨[22,6],0xa,0x0,4⟩,
  ⟨[22,7],0xa,0x0,5⟩,
  ⟨[22,8],0xa,0x0,6⟩,
  ⟨[22,9],0x9,0x0,7⟩,
  ⟨[22,10],0x9,0x0,8⟩,
  ⟨[22,11],0x9,0x0,9⟩,
  ⟨[22,12],0x8,0x0,10⟩,
  ⟨[22,13],0x8,0x0,11⟩,
  ⟨[22,14],0x8,0x0,12⟩,
  ⟨[22,15],0x7,0x0,13⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,16],0x7,0x0,14⟩,
  ⟨[22,17],0x7,0x0,15⟩,
  ⟨[22,18],0x7,0x0,16⟩,
  ⟨[22,19],0x6,0x0,17⟩,
  ⟨[22,20],0x6,0x0,18⟩,
  ⟨[23,4],0xb,0x0,2⟩,
  ⟨[23,5],0xa,0x0,3⟩,
  ⟨[23,6],0xa,0x0,4⟩,
  ⟨[23,7],0xa,0x0,5⟩,
  ⟨[23,8],0x9,0x0,6⟩,
  ⟨[23,9],0x9,0x0,7⟩,
  ⟨[23,10],0x9,0x0,8⟩,
  ⟨[23,11],0x8,0x0,9⟩,
  ⟨[23,12],0x8,0x0,10⟩,
  ⟨[23,13],0x8,0x0,11⟩,
  ⟨[23,14],0x7,0x0,12⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,15],0x7,0x0,13⟩,
  ⟨[23,16],0x7,0x0,14⟩,
  ⟨[23,17],0x7,0x0,15⟩,
  ⟨[24,4],0xa,0x0,2⟩,
  ⟨[24,5],0xa,0x0,3⟩,
  ⟨[24,6],0xa,0x0,4⟩,
  ⟨[24,7],0x9,0x0,5⟩,
  ⟨[24,8],0x9,0x0,6⟩,
  ⟨[24,9],0x9,0x0,7⟩,
  ⟨[24,10],0x8,0x0,8⟩,
  ⟨[24,11],0x8,0x0,9⟩,
  ⟨[24,12],0x8,0x0,10⟩,
  ⟨[24,13],0x7,0x0,11⟩,
  ⟨[24,14],0x7,0x0,12⟩,
  ⟨[25,4],0xa,0x0,2⟩,
  ⟨[25,5],0xa,0x0,3⟩]
def gateData12 : Array RowGate := #[
  ⟨[25,6],0x9,0x0,4⟩,
  ⟨[25,7],0x9,0x0,5⟩,
  ⟨[25,8],0x9,0x0,6⟩,
  ⟨[25,9],0x8,0x0,7⟩,
  ⟨[25,10],0x8,0x0,8⟩,
  ⟨[25,11],0x8,0x0,9⟩,
  ⟨[26,4],0xa,0x0,2⟩,
  ⟨[26,5],0x9,0x0,3⟩,
  ⟨[26,6],0x9,0x0,4⟩,
  ⟨[26,7],0x9,0x0,5⟩,
  ⟨[26,8],0x8,0x0,6⟩,
  ⟨[27,4],0x9,0x0,2⟩,
  ⟨[27,5],0x9,0x0,3⟩,
  ⟨[10,10,9],0xc51ca30f,0x400804000000000000000000000000000000000000000000000000000000000000000040100200802000000000000000000000000000000000000000000000000000000000004008020080200000000000000000000000000000000000000000000000000000004240400802000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000010800000000000000000000000000000000000,27⟩,
  ⟨[10,10,10],0x8418930e,0x100200000000000000000000000000000000000000000000000000000000000000000010020080200000000000000000000000000000000000000000000000000000000000001002008020080000000000000000000000000000000000000000000000000000000040100200800000000000000000000000000000000000000000000000000000000041c0a0080000000000000000000000000000000000000000000000000000000000000041800000000000000000000000000000000,28⟩,
  ⟨[11,10,9],0x851c930c,0x10040000000000000000000000000000000000000000000000000000000000000010501002008020000000000000000000000000000000000000000000000000000000001040100a0080200000000000000000000000000000000000000000000000000000000010302802008000000000000000000000000000000000000000000000000000000000408020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩]
def gateData13 : Array RowGate := #[
  ⟨[11,10,10],0x441892cd,0x400000000000000000000000000000000000000000000000000000000000000000404040100200000000000000000000000000000000000000000000000000000000000040004010020080200000000000000000000000000000000000000000000000000000ff0100a0080200000000000000000000000000000000000000000000000000000000000a0080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[11,11,8],0x851ca30c,0x1004000000000000000000000000000000000000000000000000000000000000000fe0100200802000000000000000000000000000000000000000000000000000000000004028020080200000000000000000000000000000000000000000000000000000003f402008020080000000000000000000000000000000000000000000000000000000003f0020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[11,11,9],0x441892cd,0x4000000000000000000000000000000000000000000000000000000000000000003ec04010020000000000000000000000000000000000000000000000000000000000003e804008020080000000000000000000000000000000000000000000000000000000f90080a008020000000000000000000000000000000000000000000000000000000000720080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[11,11,10],0x4314828d,0x40000000000000000000000000000000000000000000000000000000000000000000004010040000000000000000000000000000000000000000000000000000000000000000401004008020000000000000000000000000000000000000000000000000000000010040280200800000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000f8000000000000000000000000000000,31⟩,
  ⟨[11,11,11],0x214828d,0x1004000000000000000000000000000000000000000000000000000000000000000f7010040100200000000000000000000000000000000000000000000000000000003d8f5010040080200000000000000000000000000000000000000000000000000000000100a0080000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000,32⟩,
  ⟨[12,10,9],0x8418828c,0x1004000000000000000000000000000000000000000000000000000000000000000000100200802000000000000000000000000000000000000000000000000000000000000010040080200000000000000000000000000000000000000000000000000000000000001002008000000000000000000000000000000000000000000000000000000000000000280200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[12,10,10],0x4314828d,0x400000000000000000000000000000000000000000000000000000000000000000000040100200000000000000000000000000000000000000000000000000000000000000004010020080200000000000000000000000000000000000000000000000000000000100400802000000000000000000000000000000000000000000000000000000000000028020080000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,28⟩,
  ⟨[12,11,8],0x841c928c,0x1004000000000000000000000000000000000000000000000000000000000000000000100200802000000000000000000000000000000000000000000000000000000000004010020080200000000000000000000000000000000000000000000000000000000000400802008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[12,11,9],0x4318828d,0x40000000000000000000000000000000000000000000000000000000000000000000004010020000000000000000000000000000000000000000000000000000000000003d004008020080000000000000000000000000000000000000000000000000000000000100400802000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,30⟩,
  ⟨[12,11,10],0x214828c,0x1004000000000000000000000000000000000000000000000000000000000000000f3010040080200000000000000000000000000000000000000000000000000000003c804010020080000000000000000000000000000000000000000000000000000000003c40a00800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[12,11,11],0x210728c,0x3c004000000000000000000000000000000000000000000000000000000000000000001cc04010020000000000000000000000000000000000000000000000000000000000ef3b8040080200000000000000000000000000000000000000000000000000000003b40400c0200000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,32⟩,
  ⟨[12,12,8],0x441892cc,0x400000000000000000000000000000000000000000000000000000000000000000010040080200000000000000000000000000000000000000000000000000000000000001004008020080000000000000000000000000000000000000000000000000000000ec01002008020000000000000000000000000000000000000000000000000000000000eb0100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[12,12,9],0x314828d,0xea0100400000000000000000000000000000000000000000000000000000000000000004010040080200000000000000000000000000000000000000000000000000000003a404010020080000000000000000000000000000000000000000000000000000000003a004008000000000000000000000000000000000000000000000000000000000000e7000000000000000000000000000000,34⟩,
  ⟨[12,12,10],0x210724c,0x39804000000000000000000000000000000000000000000000000000000000000000001cc04010040000000000000000000000000000000000000000000000000000000000e50100a0080200000000000000000000000000000000000000000000000000000000000400c02000000000000000000000000000000000000000000000000000000000000390000000000000000000000000000,35⟩,
  ⟨[12,12,11],0x110620b,0xe300000000000000000000000000000000000000000000000000000000000000000388e1010040000000000000000000000000000000000000000000000000000000000001b4e00100200800000000000000000000000000000000000000000000000000000000002803008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[12,12,12],0xc520a,0xdf01004000000000000000000000000000000000000000000000000000000000000000de010040080200000000000000000000000000000000000000000000000000000000100a00c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,37⟩]
def gateData14 : Array RowGate := #[
  ⟨[13,10,9],0x4314828d,0x40000000000000000000000000000000000000000000000000000000000000000000004028020000000000000000000000000000000000000000000000000000000000000000400802008000000000000000000000000000000000000000000000000000000000374020280000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000dc000000000000000000000000000000,27⟩,
  ⟨[13,10,10],0x214828d,0x1004000000000000000000000000000000000000000000000000000000000000000db01004008020000000000000000000000000000000000000000000000000000000368040080200000000000000000000000000000000000000000000000000000000000002802008000000000000000000000000000000000000000000000000000000000000d91c4000000000000000000000000000,28⟩,
  ⟨[13,11,8],0x4418928b,0x40000000000000000000000000000000000000000000000000000000000000000036004028020000000000000000000000000000000000000000000000000000000000000100a008020080000000000000000000000000000000000000000000000000000000d700802008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[13,11,9],0x214828d,0x1004000000000000000000000000000000000000000000000000000000000000000d60100a00802000000000000000000000000000000000000000000000000000000035404008020000000000000000000000000000000000000000000000000000000000001c8020000000000000000000000000000000000000000000000000000000000000006f1c4000000000000000000000000000,30⟩,
  ⟨[13,11,10],0x210624a,0x1004000000000000000000000000000000000000000000000000000000000000000000100401002000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000a00800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[13,11,11],0x10620a,0x1c00401004000000000000000000000000000000000000000000000000000000000000350040080200000000000000000000000000000000000000000000000000000000000002802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[13,12,8],0x214828d,0x1002000000000000000000000000000000000000000000000000000000000000000040100200802000000000000000000000000000000000000000000000000000000034c020080200000000000000000000000000000000000000000000000000000000000034802000000000000000000000000000000000000000000000000000000000000000d1000000000000000000000000000000,33⟩,
  ⟨[13,12,9],0x214724a,0x1004000000000000000000000000000000000000000000000000000000000000000040100401002000000000000000000000000000000000000000000000000000000000004010020080000000000000000000000000000000000000000000000000000000000000400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[13,12,10],0x10620a,0x1c00401004000000000000000000000000000000000000000000000000000000000000010040080200000000000000000000000000000000000000000000000000000000000002802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[13,12,11],0xc51c9,0xd001004000000000000000000000000000000000000000000000000000000000000000cf010020080000000000000000000000000000000000000000000000000000000000000a008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[13,12,12],0xc51c9,0xce33404000000000000000000000000000000000000000000000000000000000000000cc32c0400802000000000000000000000000000000000000000000000000000000000004028020000000000000000000000000000000000000000000000000000000000000000300000000000000000000,37⟩,
  ⟨[13,13,7],0x4314828d,0xca00000000000000000000000000000000000000000000000000000000000000000000c9010020000000000000000000000000000000000000000000000000000000000000000401002008020000000000000000000000000000000000000000000000000000000320c700802000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000006f000000000000000000000000000000,38⟩,
  ⟨[13,13,8],0x214724a,0x1004000000000000000000000000000000000000000000000000000000000000000040100400802000000000000000000000000000000000000000000000000000000000004008020080000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[13,13,9],0x210620a,0x31804000000000000000000000000000000000000000000000000000000000000000000100401004000000000000000000000000000000000000000000000000000000000000010040080200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[13,13,10],0xc51c9,0xc501004000000000000000000000000000000000000000000000000000000000000000040100200800000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[13,13,11],0xc51c9,0xc430c04000000000000000000000000000000000000000000000000000000000000000c23040400802000000000000000000000000000000000000000000000000000000000004028020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩]
def gateData15 : Array RowGate := #[
  ⟨[13,13,12],0x84189,0x300bf000000000000000000000000000000000000000000000000000000000000000002f8bd2f004000000000000000000000000000000000000000000000000000000000000010030000000000000000000000000000000000000000000000000000000000000000300c00000000000000000,43⟩,
  ⟨[13,13,13],0x4189,0x2ecba2e4680000000000000000000000000000000000000000000000000000000000002e00a00c0000000000000000000000000000000000000000000000000000000000000300c00000000000000000,44⟩,
  ⟨[14,10,9],0x210620a,0x2802000000000000000000000000000000000000000000000000000000000000000000080200800000000000000000000000000000000000000000000000000000000000000028020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[14,10,10],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000100400802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000c02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[14,11,8],0x210620a,0x2802000000000000000000000000000000000000000000000000000000000000000000080200800000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[14,11,9],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000100a00802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[14,11,10],0x10620a,0x2dc04010020000000000000000000000000000000000000000000000000000000000000100a0080200000000000000000000000000000000000000000000000000000000000000c02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[14,11,11],0xc51c9,0x6e01004000000000000000000000000000000000000000000000000000000000000000b60100200800000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[14,12,8],0x210620a,0x1002000000000000000000000000000000000000000000000000000000000000000000100200802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[14,12,9],0x10620a,0x1004010020000000000000000000000000000000000000000000000000000000000000100a0080200000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[14,12,10],0xc51c9,0x6e01004000000000000000000000000000000000000000000000000000000000000000040280200800000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[14,12,11],0xc51c9,0xb5010040000000000000000000000000000000000000000000000000000000000000006d010040080200000000000000000000000000000000000000000000000000000000000a00c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[14,12,12],0x4189,0x2d00401002000000000000000000000000000000000000000000000000000000000000028030080000000000000000000000000000000000000000000000000000000000000300000000000000000000,37⟩,
  ⟨[14,13,7],0x210620a,0x1002000000000000000000000000000000000000000000000000000000000000000000100200802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[14,13,8],0x10620a,0x1004008020000000000000000000000000000000000000000000000000000000000000100a0080000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[14,13,9],0xc51c9,0x401004000000000000000000000000000000000000000000000000000000000000000040280200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩]
def gateData16 : Array RowGate := #[
  ⟨[14,13,10],0xc51c9,0xb301004000000000000000000000000000000000000000000000000000000000000000040100a0080000000000000000000000000000000000000000000000000000000000000200c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[14,13,11],0x4189,0x2c80401002000000000000000000000000000000000000000000000000000000000000028030000000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[14,13,12],0x84188,0x1b069000000000000000000000000000000000000000000000000000000000000000002c4b02bc040000000000000000000000000000000000000000000000000000000000000100a0000000000000000000000000000000000000000000000000000000000000000000c00000000000000000,43⟩,
  ⟨[14,13,13],0x4188,0x2b8ad1acac0000000000000000000000000000000000000000000000000000000000002ac040280000000000000000000000000000000000000000000000000000000000000000c00000000000000000,44⟩,
  ⟨[14,14,7],0x10620a,0x1004008020000000000000000000000000000000000000000000000000000000000002a8040080200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[14,14,8],0xc51c9,0x401002000000000000000000000000000000000000000000000000000000000000000040280200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[14,14,9],0xc51c9,0xa901004000000000000000000000000000000000000000000000000000000000000000040100a00800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[14,14,10],0x4189,0x2a00401002000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[14,14,11],0x84188,0x1b0a700000000000000000000000000000000000000000000000000000000000000000298a501004000000000000000000000000000000000000000000000000000000000000028030000000000000000000000000000000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[14,14,12],0x4188,0x290a31aca20000000000000000000000000000000000000000000000000000000000000100a0080000000000000000000000000000000000000000000000000000000000000000c00000000000000000,50⟩,
  ⟨[14,14,13],0x3147,0xa12809f000000000000000000000000000000000000000000000000000000000000000040280200000000000000000000000000000000000000000000000000000000000000003000000000000000,51⟩,
  ⟨[14,14,14],0x3147,0x9e2749c0000000000000000000000000000000000000000000000000000000000000009b0100300000000000000000000000000000000000000000000000000000000000000003000000000000000,52⟩,
  ⟨[15,10,9],0x10620a,0x100a00802000000000000000000000000000000000000000000000000000000000000028020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[15,10,10],0x10620a,0x100401002000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000c02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[15,11,8],0x10620a,0x280a00800000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[15,11,9],0x10620a,0x100402802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩]
def gateData17 : Array RowGate := #[
  ⟨[15,11,10],0xc51c9,0x401004000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[15,11,11],0xc51c9,0x6a010040000000000000000000000000000000000000000000000000000000000000009a010020080000000000000000000000000000000000000000000000000000000000000a008000000000000000000000000000000000000000000000000000000000000000000300000000000000000000,32⟩,
  ⟨[15,12,8],0x10620a,0x100400802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[15,12,9],0xc51c9,0x401004000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[15,12,10],0xc51c9,0x6a0100400000000000000000000000000000000000000000000000000000000000000004010020080000000000000000000000000000000000000000000000000000000000000a008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[15,12,11],0xc51c9,0x6719804000000000000000000000000000000000000000000000000000000000000000992600400802000000000000000000000000000000000000000000000000000000000004028020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[15,12,12],0x4188,0x25c9601002000000000000000000000000000000000000000000000000000000000000010030080000000000000000000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[15,13,7],0x10620a,0x100400802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[15,13,8],0xc51c9,0x401002000000000000000000000000000000000000000000000000000000000000000040080000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[15,13,9],0xc51c9,0x401004000000000000000000000000000000000000000000000000000000000000000040100200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[15,13,10],0x4189,0x100400800000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[15,13,11],0x4188,0x2549401002000000000000000000000000000000000000000000000000000000000000010030000000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[15,13,12],0x2148,0x24c690000000000000000000000000000000000000000000000000000000000000000a0080000000000000000000000000000000000000000000000000000000000000000c00000000000000000,43⟩,
  ⟨[15,13,13],0x3147,0x9219468000000000000000000000000000000000000000000000000000000000000000040280200000000000000000000000000000000000000000000000000000000000000000000000000000000,44⟩,
  ⟨[15,14,7],0xc51c9,0x401002000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[15,14,8],0xc51c9,0x401004000000000000000000000000000000000000000000000000000000000000000040100200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩]
def gateData18 : Array RowGate := #[
  ⟨[15,14,9],0xc51c9,0x6719804000000000000000000000000000000000000000000000000000000000000000910100400800000000000000000000000000000000000000000000000000000000000004008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[15,14,10],0x4188,0x2408f01002000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[15,14,11],0x4188,0x2388d19004000000000000000000000000000000000000000000000000000000000000028030080000000000000000000000000000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[15,14,12],0x3147,0x8c1948b0000000000000000000000000000000000000000000000000000000000000000a00c0200000000000000000000000000000000000000000000000000000000000000000000000000000000,50⟩,
  ⟨[15,14,13],0x6,0x0,51⟩,
  ⟨[15,14,14],0x6,0x0,52⟩,
  ⟨[15,15,6],0xc51c9,0x401002000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[15,15,7],0xc51c9,0x4010040000000000000000000000000000000000000000000000000000000000000008a0100200800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[15,15,8],0xc51c9,0x8901004000000000000000000000000000000000000000000000000000000000000000880100400800000000000000000000000000000000000000000000000000000000000087008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[15,15,9],0x4188,0x2180402802000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,56⟩,
  ⟨[15,15,10],0x4188,0x2148419004000000000000000000000000000000000000000000000000000000000000028030000000000000000000000000000000000000000000000000000000000000000000000000000000000000,57⟩,
  ⟨[15,15,11],0x3147,0x83208040000000000000000000000000000000000000000000000000000000000000000a00c0000000000000000000000000000000000000000000000000000000000000000000000000000000000,58⟩,
  ⟨[15,15,12],0x6,0x0,59⟩,
  ⟨[15,15,13],0x6,0x0,60⟩,
  ⟨[15,15,14],0x6,0xc000000000000,61⟩,
  ⟨[15,15,15],0x5,0x0,62⟩]
def gateData19 : Array RowGate := #[
  ⟨[16,10,9],0x10620a,0x100a00802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000002803000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[16,10,10],0xc51c9,0x4010020000000000000000000000000000000000000000000000000000000000000000a0080200000000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[16,11,8],0x10620a,0x280a00800000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000002802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[16,11,9],0xc51c9,0x4028020000000000000000000000000000000000000000000000000000000000000000a0080200000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[16,11,10],0xc51c9,0x8101004000000000000000000000000000000000000000000000000000000000000000040280200800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[16,11,11],0x4188,0x100400802000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[16,12,8],0xc51c9,0x4008020000000000000000000000000000000000000000000000000000000000000000a0080000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[16,12,9],0xc51c9,0x8001004000000000000000000000000000000000000000000000000000000000000000040280200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[16,12,10],0x4188,0x100a00800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[16,12,11],0x7,0x0,36⟩,
  ⟨[16,12,12],0x7,0x0,37⟩,
  ⟨[16,13,7],0xc51c9,0x400802000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[16,13,8],0xc51c9,0x401002000000000000000000000000000000000000000000000000000000000000000040280200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[16,13,9],0x4188,0x100a00800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[16,13,10],0x7,0x0,41⟩,
  ⟨[16,13,11],0x7,0x0,42⟩]
def gateData20 : Array RowGate := #[
  ⟨[16,13,12],0x6,0x0,43⟩,
  ⟨[16,13,13],0x6,0x0,44⟩,
  ⟨[16,14,7],0xc51c9,0x4010020000000000000000000000000000000000000000000000000000000000000007f0100200800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[16,14,8],0x4188,0x100a00800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[16,14,9],0x7,0x0,47⟩,
  ⟨[16,14,10],0x7,0x0,48⟩,
  ⟨[16,14,11],0x6,0x0,49⟩,
  ⟨[16,14,12],0x6,0x0,50⟩,
  ⟨[16,14,13],0x6,0x0,51⟩,
  ⟨[16,14,14],0x6,0x0,52⟩,
  ⟨[16,15,6],0xc51c9,0x7e010020000000000000000000000000000000000000000000000000000000000000007d0100200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[16,15,7],0x4188,0x100400802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[16,15,8],0x7,0x0,55⟩,
  ⟨[16,15,9],0x7,0x0,56⟩,
  ⟨[16,15,10],0x6,0x0,57⟩,
  ⟨[16,15,11],0x6,0x0,58⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,15,12],0x6,0x0,59⟩,
  ⟨[16,15,13],0x6,0x0,60⟩,
  ⟨[16,15,14],0x5,0x0,61⟩,
  ⟨[16,15,15],0x5,0x0,62⟩,
  ⟨[16,16,6],0x4188,0x1f00401002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,63⟩,
  ⟨[16,16,7],0x7,0x0,64⟩,
  ⟨[16,16,8],0x7,0x0,65⟩,
  ⟨[16,16,9],0x6,0x0,66⟩,
  ⟨[16,16,10],0x6,0x0,67⟩,
  ⟨[16,16,11],0x6,0x0,68⟩,
  ⟨[16,16,12],0x6,0x0,69⟩,
  ⟨[16,16,13],0x5,0x0,70⟩,
  ⟨[16,16,14],0x5,0x0,71⟩,
  ⟨[16,16,15],0x5,0x0,72⟩,
  ⟨[16,16,16],0x5,0x30000000000,73⟩,
  ⟨[17,10,9],0x8,0x0,27⟩]
def gateData22 : Array RowGate := #[
  ⟨[17,10,10],0x7,0x0,28⟩,
  ⟨[17,11,8],0x8,0x0,29⟩,
  ⟨[17,11,9],0x7,0x0,30⟩,
  ⟨[17,11,10],0x7,0x0,31⟩,
  ⟨[17,11,11],0x7,0x0,32⟩,
  ⟨[17,12,8],0x7,0x0,33⟩,
  ⟨[17,12,9],0x7,0x0,34⟩,
  ⟨[17,12,10],0x7,0x0,35⟩,
  ⟨[17,12,11],0x7,0x0,36⟩,
  ⟨[17,12,12],0x6,0x0,37⟩,
  ⟨[17,13,7],0x7,0x0,38⟩,
  ⟨[17,13,8],0x7,0x0,39⟩,
  ⟨[17,13,9],0x7,0x0,40⟩,
  ⟨[17,13,10],0x7,0x0,41⟩,
  ⟨[17,13,11],0x6,0x0,42⟩,
  ⟨[17,13,12],0x6,0x0,43⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,13,13],0x6,0x0,44⟩,
  ⟨[17,14,7],0x7,0x0,45⟩,
  ⟨[17,14,8],0x7,0x0,46⟩,
  ⟨[17,14,9],0x7,0x0,47⟩,
  ⟨[17,14,10],0x6,0x0,48⟩,
  ⟨[17,14,11],0x6,0x0,49⟩,
  ⟨[17,14,12],0x6,0x0,50⟩,
  ⟨[17,14,13],0x6,0x0,51⟩,
  ⟨[17,14,14],0x5,0x0,52⟩,
  ⟨[17,15,6],0x7,0x0,53⟩,
  ⟨[17,15,7],0x7,0x0,54⟩,
  ⟨[17,15,8],0x7,0x0,55⟩,
  ⟨[17,15,9],0x6,0x0,56⟩,
  ⟨[17,15,10],0x6,0x0,57⟩,
  ⟨[17,15,11],0x6,0x0,58⟩,
  ⟨[17,15,12],0x6,0x0,59⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,15,13],0x5,0x0,60⟩,
  ⟨[17,15,14],0x5,0x0,61⟩,
  ⟨[17,15,15],0x5,0x0,62⟩,
  ⟨[17,16,6],0x7,0x0,63⟩,
  ⟨[17,16,7],0x7,0x0,64⟩,
  ⟨[17,16,8],0x6,0x0,65⟩,
  ⟨[17,16,9],0x6,0x0,66⟩,
  ⟨[17,16,10],0x6,0x0,67⟩,
  ⟨[17,16,11],0x6,0x0,68⟩,
  ⟨[17,16,12],0x5,0x0,69⟩,
  ⟨[17,16,13],0x5,0x0,70⟩,
  ⟨[17,16,14],0x5,0x0,71⟩,
  ⟨[17,16,15],0x5,0x0,72⟩,
  ⟨[17,16,16],0x4,0x0,73⟩,
  ⟨[17,17,6],0x7,0x0,74⟩,
  ⟨[17,17,7],0x6,0x0,75⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,17,8],0x6,0x0,76⟩,
  ⟨[17,17,9],0x6,0x0,77⟩,
  ⟨[17,17,10],0x6,0x0,78⟩,
  ⟨[17,17,11],0x5,0x0,79⟩,
  ⟨[17,17,12],0x5,0x0,80⟩,
  ⟨[17,17,13],0x5,0x0,81⟩,
  ⟨[17,17,14],0x5,0x0,82⟩,
  ⟨[17,17,15],0x4,0x0,83⟩,
  ⟨[17,17,16],0x4,0x0,84⟩,
  ⟨[17,17,17],0x4,0xc0000000,85⟩,
  ⟨[18,10,9],0x7,0x0,27⟩,
  ⟨[18,10,10],0x7,0x0,28⟩,
  ⟨[18,11,8],0x7,0x0,29⟩,
  ⟨[18,11,9],0x7,0x0,30⟩,
  ⟨[18,11,10],0x7,0x0,31⟩,
  ⟨[18,11,11],0x7,0x0,32⟩]
def gateData26 : Array RowGate := #[
  ⟨[18,12,8],0x7,0x0,33⟩,
  ⟨[18,12,9],0x7,0x0,34⟩,
  ⟨[18,12,10],0x7,0x0,35⟩,
  ⟨[18,12,11],0x6,0x0,36⟩,
  ⟨[18,12,12],0x6,0x0,37⟩,
  ⟨[18,13,7],0x7,0x0,38⟩,
  ⟨[18,13,8],0x7,0x0,39⟩,
  ⟨[18,13,9],0x7,0x0,40⟩,
  ⟨[18,13,10],0x6,0x0,41⟩,
  ⟨[18,13,11],0x6,0x0,42⟩,
  ⟨[18,13,12],0x6,0x0,43⟩,
  ⟨[18,13,13],0x6,0x0,44⟩,
  ⟨[18,14,7],0x7,0x0,45⟩,
  ⟨[18,14,8],0x7,0x0,46⟩,
  ⟨[18,14,9],0x6,0x0,47⟩,
  ⟨[18,14,10],0x6,0x0,48⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,14,11],0x6,0x0,49⟩,
  ⟨[18,14,12],0x6,0x0,50⟩,
  ⟨[18,14,13],0x5,0x0,51⟩,
  ⟨[18,14,14],0x5,0x0,52⟩,
  ⟨[18,15,6],0x7,0x0,53⟩,
  ⟨[18,15,7],0x7,0x0,54⟩,
  ⟨[18,15,8],0x6,0x0,55⟩,
  ⟨[18,15,9],0x6,0x0,56⟩,
  ⟨[18,15,10],0x6,0x0,57⟩,
  ⟨[18,15,11],0x6,0x0,58⟩,
  ⟨[18,15,12],0x5,0x0,59⟩,
  ⟨[18,15,13],0x5,0x0,60⟩,
  ⟨[18,15,14],0x5,0x0,61⟩,
  ⟨[18,15,15],0x5,0x30000000000,62⟩,
  ⟨[18,16,6],0x7,0x0,63⟩,
  ⟨[18,16,7],0x6,0x0,64⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,16,8],0x6,0x0,65⟩,
  ⟨[18,16,9],0x6,0x0,66⟩,
  ⟨[18,16,10],0x6,0x0,67⟩,
  ⟨[18,16,11],0x5,0x0,68⟩,
  ⟨[18,16,12],0x5,0x0,69⟩,
  ⟨[18,16,13],0x5,0x0,70⟩,
  ⟨[18,16,14],0x5,0x30000000000,71⟩,
  ⟨[18,16,15],0x4,0x0,72⟩,
  ⟨[18,16,16],0x4,0x0,73⟩,
  ⟨[18,17,6],0x6,0x0,74⟩,
  ⟨[18,17,7],0x6,0x0,75⟩,
  ⟨[18,17,8],0x6,0x0,76⟩,
  ⟨[18,17,9],0x6,0x0,77⟩,
  ⟨[18,17,10],0x5,0x0,78⟩,
  ⟨[18,17,11],0x5,0x0,79⟩,
  ⟨[18,17,12],0x5,0x0,80⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,17,13],0x5,0x30000000000,81⟩,
  ⟨[18,17,14],0x4,0x0,82⟩,
  ⟨[18,17,15],0x4,0x0,83⟩,
  ⟨[18,18,5],0x6,0x0,86⟩,
  ⟨[18,18,6],0x6,0x0,87⟩,
  ⟨[18,18,7],0x6,0x0,88⟩,
  ⟨[18,18,8],0x6,0x0,89⟩,
  ⟨[18,18,9],0x5,0x0,90⟩,
  ⟨[18,18,10],0x5,0x0,91⟩,
  ⟨[18,18,11],0x5,0x0,92⟩,
  ⟨[18,18,12],0x5,0x0,93⟩,
  ⟨[18,18,13],0x4,0x0,94⟩,
  ⟨[18,18,14],0x4,0x0,95⟩,
  ⟨[19,10,9],0x7,0x0,27⟩,
  ⟨[19,10,10],0x7,0x0,28⟩,
  ⟨[19,11,8],0x7,0x0,29⟩]
def gateData30 : Array RowGate := #[
  ⟨[19,11,9],0x7,0x0,30⟩,
  ⟨[19,11,10],0x7,0x0,31⟩,
  ⟨[19,11,11],0x6,0x0,32⟩,
  ⟨[19,12,8],0x7,0x0,33⟩,
  ⟨[19,12,9],0x7,0x0,34⟩,
  ⟨[19,12,10],0x6,0x0,35⟩,
  ⟨[19,12,11],0x6,0x0,36⟩,
  ⟨[19,12,12],0x6,0x0,37⟩,
  ⟨[19,13,7],0x7,0x0,38⟩,
  ⟨[19,13,8],0x7,0x0,39⟩,
  ⟨[19,13,9],0x6,0x0,40⟩,
  ⟨[19,13,10],0x6,0x0,41⟩,
  ⟨[19,13,11],0x6,0x0,42⟩,
  ⟨[19,13,12],0x6,0x0,43⟩,
  ⟨[19,13,13],0x5,0x0,44⟩,
  ⟨[19,14,7],0x7,0x0,45⟩]
def gateData31 : Array RowGate := #[
  ⟨[19,14,8],0x6,0x0,46⟩,
  ⟨[19,14,9],0x6,0x0,47⟩,
  ⟨[19,14,10],0x6,0x0,48⟩,
  ⟨[19,14,11],0x6,0x0,49⟩,
  ⟨[19,14,12],0x5,0x0,50⟩,
  ⟨[19,14,13],0x5,0x0,51⟩,
  ⟨[19,14,14],0x5,0x0,52⟩,
  ⟨[19,15,6],0x7,0x0,53⟩,
  ⟨[19,15,7],0x6,0x0,54⟩,
  ⟨[19,15,8],0x6,0x0,55⟩,
  ⟨[19,15,9],0x6,0x0,56⟩,
  ⟨[19,15,10],0x6,0x0,57⟩,
  ⟨[19,15,11],0x5,0x0,58⟩,
  ⟨[19,15,12],0x5,0x0,59⟩,
  ⟨[19,15,13],0x5,0x0,60⟩,
  ⟨[19,15,14],0x5,0x0,61⟩]
def gateData32 : Array RowGate := #[
  ⟨[19,16,6],0x6,0x0,63⟩,
  ⟨[19,16,7],0x6,0x0,64⟩,
  ⟨[19,16,8],0x6,0x0,65⟩,
  ⟨[19,16,9],0x6,0x0,66⟩,
  ⟨[19,16,10],0x5,0x0,67⟩,
  ⟨[19,16,11],0x5,0x0,68⟩,
  ⟨[19,16,12],0x5,0x0,69⟩,
  ⟨[19,16,13],0x5,0x0,70⟩,
  ⟨[19,17,6],0x6,0x0,74⟩,
  ⟨[19,17,7],0x6,0x0,75⟩,
  ⟨[19,17,8],0x6,0x0,76⟩,
  ⟨[19,17,9],0x5,0x0,77⟩,
  ⟨[19,17,10],0x5,0x0,78⟩,
  ⟨[19,17,11],0x5,0x0,79⟩,
  ⟨[19,17,12],0x5,0x0,80⟩,
  ⟨[19,18,5],0x6,0x0,86⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,18,6],0x6,0x0,87⟩,
  ⟨[19,18,7],0x6,0x0,88⟩,
  ⟨[19,18,8],0x5,0x0,89⟩,
  ⟨[19,18,9],0x5,0x0,90⟩,
  ⟨[19,18,10],0x5,0x0,91⟩,
  ⟨[19,18,11],0x5,0x0,92⟩,
  ⟨[19,19,5],0x6,0x0,100⟩,
  ⟨[19,19,6],0x6,0x0,101⟩,
  ⟨[19,19,7],0x5,0x0,102⟩,
  ⟨[19,19,8],0x5,0x0,103⟩,
  ⟨[19,19,9],0x5,0x0,104⟩,
  ⟨[19,19,10],0x5,0x0,105⟩,
  ⟨[20,10,9],0x7,0x0,27⟩,
  ⟨[20,10,10],0x7,0x0,28⟩,
  ⟨[20,11,8],0x7,0x0,29⟩,
  ⟨[20,11,9],0x7,0x0,30⟩]
def gateData34 : Array RowGate := #[
  ⟨[20,11,10],0x6,0x0,31⟩,
  ⟨[20,11,11],0x6,0x0,32⟩,
  ⟨[20,12,8],0x7,0x0,33⟩,
  ⟨[20,12,9],0x6,0x0,34⟩,
  ⟨[20,12,10],0x6,0x0,35⟩,
  ⟨[20,12,11],0x6,0x0,36⟩,
  ⟨[20,12,12],0x6,0x0,37⟩,
  ⟨[20,13,7],0x7,0x0,38⟩,
  ⟨[20,13,8],0x6,0x0,39⟩,
  ⟨[20,13,9],0x6,0x0,40⟩,
  ⟨[20,13,10],0x6,0x0,41⟩,
  ⟨[20,13,11],0x6,0x0,42⟩,
  ⟨[20,13,12],0x5,0x0,43⟩,
  ⟨[20,13,13],0x5,0x0,44⟩,
  ⟨[20,14,7],0x6,0x0,45⟩,
  ⟨[20,14,8],0x6,0x0,46⟩]
def gateData35 : Array RowGate := #[
  ⟨[20,14,9],0x6,0x0,47⟩,
  ⟨[20,14,10],0x6,0x0,48⟩,
  ⟨[20,14,11],0x5,0x0,49⟩,
  ⟨[20,14,12],0x5,0x0,50⟩,
  ⟨[20,15,6],0x6,0x0,53⟩,
  ⟨[20,15,7],0x6,0x0,54⟩,
  ⟨[20,15,8],0x6,0x0,55⟩,
  ⟨[20,15,9],0x6,0x0,56⟩,
  ⟨[20,15,10],0x5,0x0,57⟩,
  ⟨[20,15,11],0x5,0x0,58⟩,
  ⟨[20,16,6],0x6,0x0,63⟩,
  ⟨[20,16,7],0x6,0x0,64⟩,
  ⟨[20,16,8],0x6,0x0,65⟩,
  ⟨[20,16,9],0x5,0x0,66⟩,
  ⟨[20,16,10],0x5,0x0,67⟩,
  ⟨[20,17,6],0x6,0x0,74⟩]
def gateData36 : Array RowGate := #[
  ⟨[20,17,7],0x6,0x0,75⟩,
  ⟨[20,17,8],0x5,0x0,76⟩,
  ⟨[20,17,9],0x5,0x0,77⟩,
  ⟨[20,18,5],0x6,0x0,86⟩,
  ⟨[20,18,6],0x6,0x0,87⟩,
  ⟨[20,18,7],0x5,0x0,88⟩,
  ⟨[20,18,8],0x5,0x0,89⟩,
  ⟨[20,19,5],0x6,0x0,100⟩,
  ⟨[20,19,6],0x5,0x0,101⟩,
  ⟨[20,19,7],0x5,0x0,102⟩,
  ⟨[20,20,5],0x5,0x0,115⟩,
  ⟨[20,20,6],0x5,0x0,116⟩,
  ⟨[21,10,9],0x7,0x0,27⟩,
  ⟨[21,10,10],0x6,0x0,28⟩,
  ⟨[21,11,8],0x7,0x0,29⟩,
  ⟨[21,11,9],0x6,0x0,30⟩]
def gateData37 : Array RowGate := #[
  ⟨[21,11,10],0x6,0x0,31⟩,
  ⟨[21,11,11],0x6,0x0,32⟩,
  ⟨[21,12,8],0x6,0x0,33⟩,
  ⟨[21,12,9],0x6,0x0,34⟩,
  ⟨[21,12,10],0x6,0x0,35⟩,
  ⟨[21,12,11],0x6,0x0,36⟩,
  ⟨[21,13,7],0x6,0x0,38⟩,
  ⟨[21,13,8],0x6,0x0,39⟩,
  ⟨[21,13,9],0x6,0x0,40⟩,
  ⟨[21,13,10],0x6,0x0,41⟩,
  ⟨[21,14,7],0x6,0x0,45⟩,
  ⟨[21,14,8],0x6,0x0,46⟩,
  ⟨[21,14,9],0x6,0x0,47⟩,
  ⟨[21,15,6],0x6,0x0,53⟩,
  ⟨[21,15,7],0x6,0x0,54⟩,
  ⟨[21,15,8],0x6,0x0,55⟩]
def gateData38 : Array RowGate := #[
  ⟨[21,16,6],0x6,0x0,63⟩,
  ⟨[21,16,7],0x6,0x0,64⟩,
  ⟨[21,17,6],0x6,0x0,74⟩,
  ⟨[21,18,5],0x6,0x0,86⟩,
  ⟨[22,10,9],0x6,0x0,27⟩,
  ⟨[22,10,10],0x6,0x0,28⟩,
  ⟨[22,11,8],0x6,0x0,29⟩,
  ⟨[22,11,9],0x6,0x0,30⟩,
  ⟨[22,12,8],0x6,0x0,33⟩,
  ⟨[22,13,7],0x6,0x0,38⟩,
  ⟨[10,10,10,9],0x441ca,0xe00000000000000000000000000000000000000000000000000000000000000000060180380e00000000000000000000000000000000000000000000000000000000004b12c180601806018000000000000000000000000000000000000000000000000000400100401004010040100401,205⟩,
  ⟨[10,10,10,10],0x31c9,0x180600e00000000000000000000000000000000000000000000000000000000004b12c180601806018000000000000000000000000000000000000000000000000000001000401004010040100401,206⟩,
  ⟨[11,10,10,9],0x4188,0x780e0380e000000000000000000000000000000000000000000000000000000000000078180600e0380e000000000000000000000000000000000000000000000000000000000401004010040100401,205⟩,
  ⟨[11,10,10,10],0x3188,0x1e0380e00000000000000000000000000000000000000000000000000000000000007818060180380e000000000000000000000000000000000000000000000000000000000401004010040100401,206⟩,
  ⟨[11,11,10,9],0x3188,0xe0380e00000000000000000000000000000000000000000000000000000000000007818060180380e000000000000000000000000000000000000000000000000000000000401004010040100401,207⟩,
  ⟨[11,11,10,10],0x3188,0x1e0380e00000000000000000000000000000000000000000000000000000000000016c1e060180600e000000000000000000000000000000000000000000000000000000000401004010040100401,208⟩]
def gateData39 : Array RowGate := #[
  ⟨[11,11,11,8],0x4188,0x780e0380e00000000000000000000000000000000000000000000000000000000000007818060180380e000000000000000000000000000000000000000000000000000000000401004010040100401,209⟩,
  ⟨[11,11,11,9],0x3188,0x1e0380e00000000000000000000000000000000000000000000000000000000000016c1e060180600e000000000000000000000000000000000000000000000000000000000401004010040100401,210⟩,
  ⟨[11,11,11,10],0x2107,0x780e000000000000000000000000000000000000000000000000000000000000000000601806018000000000000000000000000000000000000000000000000000000000001004010040100401,211⟩,
  ⟨[11,11,11,11],0x2107,0x780e0000000000000000000000000000000000000000000000000000000000000000012c1806018000000000000000000000000000000000000000000000000000000000010004010040100401,212⟩,
  ⟨[12,10,10,9],0x3148,0x5706c1b0000000000000000000000000000000000000000000000000000000000000000e0380e0380e000000000000000000000000000000000000000000000000000000000401004010040100401,205⟩,
  ⟨[12,10,10,10],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000380e0380e000000000000000000000000000000000000000000000000000000000001004010040100401,206⟩,
  ⟨[12,11,10,9],0x3147,0xe06c1b0000000000000000000000000000000000000000000000000000000000000001e0380e0380e000000000000000000000000000000000000000000000000000000000001004010040100401,207⟩,
  ⟨[12,11,10,10],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000380e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,208⟩,
  ⟨[12,11,11,8],0x3147,0xe06c1b0000000000000000000000000000000000000000000000000000000000000001e0380e0380e000000000000000000000000000000000000000000000000000000000001004010040100401,209⟩,
  ⟨[12,11,11,9],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000380e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,210⟩,
  ⟨[12,11,11,10],0x2107,0x780e000000000000000000000000000000000000000000000000000000000000000000600e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,211⟩,
  ⟨[12,11,11,11],0x2106,0x780e00000000000000000000000000000000000000000000000000000000000000000078180380e000000000000000000000000000000000000000000000000000000000000040010040100401,212⟩,
  ⟨[12,12,10,9],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000380e0380e000000000000000000000000000000000000000000000000000000000001004010040100401,213⟩,
  ⟨[12,12,10,10],0x2107,0x780e000000000000000000000000000000000000000000000000000000000000000000600e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,214⟩,
  ⟨[12,12,11,8],0x3147,0x7b0381b000000000000000000000000000000000000000000000000000000000000000180380e0380e000000000000000000000000000000000000000000000000000000000001004010040100401,215⟩,
  ⟨[12,12,11,9],0x2107,0x380e000000000000000000000000000000000000000000000000000000000000000000600e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,216⟩]
def gateData40 : Array RowGate := #[
  ⟨[12,12,11,10],0x2106,0x780e00000000000000000000000000000000000000000000000000000000000000000078180380e000000000000000000000000000000000000000000000000000000000000040010040100401,217⟩,
  ⟨[12,12,11,11],0x1107,0xe00000000000000000000000000000000000000000000000000000000000000000078180600e000000000000000000000000000000000000000000000000000000000010004010040100401,218⟩,
  ⟨[12,12,12,8],0x3147,0x1e0380e0000000000000000000000000000000000000000000000000000000000000001e0600e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,219⟩,
  ⟨[12,12,12,9],0x2106,0x780e00000000000000000000000000000000000000000000000000000000000000000060180380e000000000000000000000000000000000000000000000000000000000000040010040100401,220⟩,
  ⟨[12,12,12,10],0x1107,0xe0000000000000000000000000000000000000000000000000000000000000000016c180600e000000000000000000000000000000000000000000000000000000000010004010040100401,221⟩,
  ⟨[12,12,12,11],0xc6,0x1806018000000000000000000000000000000000000000000000000000000000000040010040100401,222⟩,
  ⟨[12,12,12,12],0xc5,0x4b06018000000000000000000000000000000000000000000000000000000000000000100040100401,223⟩,
  ⟨[13,10,10,9],0x1107,0x44000000000000000000000000000000000000000000000000000000000000000000380e06c1b000000000000000000000000000000000000000000000000000000000001004010040100401,205⟩,
  ⟨[13,10,10,10],0x1107,0x44000000000000000000000000000000000000000000000000000000000000000000380e0381b000000000000000000000000000000000000000000000000000000000001004010040100401,206⟩,
  ⟨[13,11,10,9],0x1107,0x44000000000000000000000000000000000000000000000000000000000000000000380e0381b000000000000000000000000000000000000000000000000000000000001004010040100401,207⟩,
  ⟨[13,11,10,10],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000380e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,208⟩,
  ⟨[13,11,11,8],0x1107,0x44000000000000000000000000000000000000000000000000000000000000000000380e0381b000000000000000000000000000000000000000000000000000000000001004010040100401,209⟩,
  ⟨[13,11,11,9],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000380e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,210⟩,
  ⟨[13,11,11,10],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000780e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,211⟩,
  ⟨[13,11,11,11],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000780e0380e000000000000000000000000000000000000000000000000000000000010040010040100401,212⟩,
  ⟨[13,12,10,9],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000380e0380e000000000000000000000000000000000000000000000000000000000001004010040100401,213⟩]
def gateData41 : Array RowGate := #[
  ⟨[13,12,10,10],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000780e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,214⟩,
  ⟨[13,12,11,8],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000380e0380e000000000000000000000000000000000000000000000000000000000001004010040100401,215⟩,
  ⟨[13,12,11,9],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000780e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,216⟩,
  ⟨[13,12,11,10],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000780e0380e00000000000000000000000000000000000000000000000000000000007a040010040100401,217⟩,
  ⟨[13,12,11,11],0xc5,0x1e0380e000000000000000000000000000000000000000000000000000000000000000010040100401,218⟩,
  ⟨[13,12,12,8],0x2106,0x15c1b000000000000000000000000000000000000000000000000000000000000000000380e0380e000000000000000000000000000000000000000000000000000000000000004010040100401,219⟩,
  ⟨[13,12,12,9],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000780e0380e000000000000000000000000000000000000000000000000000000000010040010040100401,220⟩,
  ⟨[13,12,12,10],0xc5,0x1e0380e000000000000000000000000000000000000000000000000000000000000000010040100401,221⟩,
  ⟨[13,12,12,11],0x5,0x100040100401,222⟩,
  ⟨[13,12,12,12],0x4,0x40100401,223⟩,
  ⟨[13,13,10,9],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000780e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,224⟩,
  ⟨[13,13,10,10],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000780e0380e000000000000000000000000000000000000000000000000000000000010040010040100401,225⟩,
  ⟨[13,13,11,8],0x2106,0x15c1b000000000000000000000000000000000000000000000000000000000000000000380e0380e000000000000000000000000000000000000000000000000000000000000004010040100401,226⟩,
  ⟨[13,13,11,9],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000780e0380e000000000000000000000000000000000000000000000000000000000010040010040100401,227⟩,
  ⟨[13,13,11,10],0xc5,0x1e0380e000000000000000000000000000000000000000000000000000000000000000010040100401,228⟩,
  ⟨[13,13,11,11],0x5,0x100040100401,229⟩]
def gateData42 : Array RowGate := #[
  ⟨[13,13,12,8],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000780e0380e000000000000000000000000000000000000000000000000000000000010040010040100401,230⟩,
  ⟨[13,13,12,9],0xc5,0xe0380e000000000000000000000000000000000000000000000000000000000000000010040100401,231⟩,
  ⟨[13,13,12,10],0x5,0x100040100401,232⟩,
  ⟨[13,13,12,11],0x4,0x40100401,233⟩,
  ⟨[13,13,12,12],0x4,0x40100401,234⟩,
  ⟨[13,13,13,7],0x1107,0x1b000000000000000000000000000000000000000000000000000000000000000000780e0380e000000000000000000000000000000000000000000000000000000000010004010040100401,235⟩,
  ⟨[13,13,13,8],0xc5,0xe0380e000000000000000000000000000000000000000000000000000000000000000010040100401,236⟩,
  ⟨[13,13,13,9],0x5,0x10040100401,237⟩,
  ⟨[13,13,13,10],0x4,0x40100401,238⟩,
  ⟨[13,13,13,11],0x4,0x40100401,239⟩,
  ⟨[13,13,13,12],0x4,0x40100401,240⟩,
  ⟨[13,13,13,13],0x4,0x400100401,241⟩,
  ⟨[14,10,10,9],0x1107,0x440000000000000000000000000000000000000000000000000000000000000000006c1b06c1b000000000000000000000000000000000000000000000000000000000010004010040100401,205⟩,
  ⟨[14,10,10,10],0x1107,0x440000000000000000000000000000000000000000000000000000000000000000015c1b06c1b000000000000000000000000000000000000000000000000000000000001004010040100401,206⟩,
  ⟨[14,11,10,9],0x1107,0x440000000000000000000000000000000000000000000000000000000000000000006c1b06c1b000000000000000000000000000000000000000000000000000000000001004010040100401,207⟩,
  ⟨[14,11,10,10],0x5,0x10040100401,208⟩]
def gateData43 : Array RowGate := #[
  ⟨[14,11,11,8],0x1107,0x440000000000000000000000000000000000000000000000000000000000000000006c1b06c1b000000000000000000000000000000000000000000000000000000000001004010040100401,209⟩,
  ⟨[14,11,11,9],0x5,0x10040100401,210⟩,
  ⟨[14,11,11,10],0x5,0x10040100401,211⟩,
  ⟨[14,11,11,11],0x5,0x10040100401,212⟩,
  ⟨[14,12,10,9],0x5,0x10040100401,213⟩,
  ⟨[14,12,10,10],0x5,0x10040100401,214⟩,
  ⟨[14,12,11,8],0x5,0x10040100401,215⟩,
  ⟨[14,12,11,9],0x5,0x10040100401,216⟩,
  ⟨[14,12,11,10],0x5,0x10040100401,217⟩,
  ⟨[14,12,11,11],0x5,0x10040100401,218⟩,
  ⟨[14,12,12,8],0x5,0x10040100401,219⟩,
  ⟨[14,12,12,9],0x5,0x10040100401,220⟩,
  ⟨[14,12,12,10],0x5,0x10040100401,221⟩,
  ⟨[14,12,12,11],0x4,0x40100401,222⟩,
  ⟨[14,12,12,12],0x4,0x40100401,223⟩,
  ⟨[14,13,10,9],0x5,0x10040100401,224⟩]
def gateData44 : Array RowGate := #[
  ⟨[14,13,10,10],0x5,0x10040100401,225⟩,
  ⟨[14,13,11,8],0x5,0x10040100401,226⟩,
  ⟨[14,13,11,9],0x5,0x10040100401,227⟩,
  ⟨[14,13,11,10],0x5,0x10040100401,228⟩,
  ⟨[14,13,11,11],0x4,0x40100401,229⟩,
  ⟨[14,13,12,8],0x5,0x10040100401,230⟩,
  ⟨[14,13,12,9],0x5,0x10040100401,231⟩,
  ⟨[14,13,12,10],0x4,0x40100401,232⟩,
  ⟨[14,13,12,11],0x4,0x40100401,233⟩,
  ⟨[14,13,12,12],0x4,0x40100401,234⟩,
  ⟨[14,13,13,7],0x5,0x10040100401,235⟩,
  ⟨[14,13,13,8],0x5,0x10040100401,236⟩,
  ⟨[14,13,13,9],0x4,0x40100401,237⟩,
  ⟨[14,13,13,10],0x4,0x40100401,238⟩,
  ⟨[14,13,13,11],0x4,0x40100401,239⟩,
  ⟨[14,13,13,12],0x4,0x400100401,240⟩]
def gateData45 : Array RowGate := #[
  ⟨[14,13,13,13],0x4,0x400100401,241⟩,
  ⟨[14,14,10,9],0x5,0x10040100401,242⟩,
  ⟨[14,14,10,10],0x5,0x10040100401,243⟩,
  ⟨[14,14,11,8],0x5,0x10040100401,244⟩,
  ⟨[14,14,11,9],0x5,0x10040100401,245⟩,
  ⟨[14,14,11,10],0x4,0x40100401,246⟩,
  ⟨[14,14,11,11],0x4,0x40100401,247⟩,
  ⟨[14,14,12,8],0x5,0x10040100401,248⟩,
  ⟨[14,14,12,9],0x4,0x40100401,249⟩,
  ⟨[14,14,12,10],0x4,0x40100401,250⟩,
  ⟨[14,14,12,11],0x4,0x40100401,251⟩,
  ⟨[14,14,12,12],0x4,0x400100401,252⟩,
  ⟨[14,14,13,7],0x5,0x10040100401,253⟩,
  ⟨[14,14,13,8],0x4,0x40100401,254⟩,
  ⟨[14,14,13,9],0x4,0x40100401,255⟩,
  ⟨[14,14,13,10],0x4,0x40100401,256⟩]
def gateData46 : Array RowGate := #[
  ⟨[14,14,13,11],0x4,0x400100401,257⟩,
  ⟨[14,14,13,12],0x4,0x40100401,258⟩,
  ⟨[14,14,13,13],0x3,0x100401,259⟩,
  ⟨[14,14,14,7],0x4,0x40100401,260⟩,
  ⟨[14,14,14,8],0x4,0x40100401,261⟩,
  ⟨[14,14,14,9],0x4,0x40100401,262⟩,
  ⟨[14,14,14,10],0x4,0x400100401,263⟩,
  ⟨[14,14,14,11],0x4,0x40100401,264⟩,
  ⟨[14,14,14,12],0x3,0x100401,265⟩,
  ⟨[14,14,14,13],0x3,0x100401,266⟩,
  ⟨[14,14,14,14],0x3,0x100401,267⟩,
  ⟨[15,10,10,9],0x6,0x4010040100401,205⟩,
  ⟨[15,10,10,10],0x5,0x10040100401,206⟩,
  ⟨[15,11,10,9],0x5,0x10040100401,207⟩,
  ⟨[15,11,10,10],0x5,0x10040100401,208⟩,
  ⟨[15,11,11,8],0x5,0x10040100401,209⟩]
def gateData47 : Array RowGate := #[
  ⟨[15,11,11,9],0x5,0x10040100401,210⟩,
  ⟨[15,11,11,10],0x5,0x10040100401,211⟩,
  ⟨[15,11,11,11],0x5,0x10040100401,212⟩,
  ⟨[15,12,10,9],0x5,0x10040100401,213⟩,
  ⟨[15,12,10,10],0x5,0x10040100401,214⟩,
  ⟨[15,12,11,8],0x5,0x10040100401,215⟩,
  ⟨[15,12,11,9],0x5,0x10040100401,216⟩,
  ⟨[15,12,11,10],0x5,0x10040100401,217⟩,
  ⟨[15,12,11,11],0x4,0x40100401,218⟩,
  ⟨[15,12,12,8],0x5,0x10040100401,219⟩,
  ⟨[15,12,12,9],0x5,0x10040100401,220⟩,
  ⟨[15,12,12,10],0x4,0x40100401,221⟩,
  ⟨[15,12,12,11],0x4,0x40100401,222⟩,
  ⟨[15,12,12,12],0x4,0x40100401,223⟩,
  ⟨[15,13,10,9],0x5,0x10040100401,224⟩,
  ⟨[15,13,10,10],0x5,0x10040100401,225⟩]
def gateData48 : Array RowGate := #[
  ⟨[15,13,11,8],0x5,0x10040100401,226⟩,
  ⟨[15,13,11,9],0x5,0x10040100401,227⟩,
  ⟨[15,13,11,10],0x4,0x40100401,228⟩,
  ⟨[15,13,11,11],0x4,0x40100401,229⟩,
  ⟨[15,13,12,8],0x5,0x10040100401,230⟩,
  ⟨[15,13,12,9],0x4,0x40100401,231⟩,
  ⟨[15,13,12,10],0x4,0x40100401,232⟩,
  ⟨[15,13,12,11],0x4,0x40100401,233⟩,
  ⟨[15,13,12,12],0x4,0x40100401,234⟩,
  ⟨[15,13,13,7],0x5,0x10040100401,235⟩,
  ⟨[15,13,13,8],0x4,0x40100401,236⟩,
  ⟨[15,13,13,9],0x4,0x40100401,237⟩,
  ⟨[15,13,13,10],0x4,0x40100401,238⟩,
  ⟨[15,13,13,11],0x4,0x40100401,239⟩,
  ⟨[15,13,13,12],0x4,0x400100401,240⟩,
  ⟨[15,13,13,13],0x3,0x100401,241⟩]
def gateData49 : Array RowGate := #[
  ⟨[15,14,10,9],0x5,0x10040100401,242⟩,
  ⟨[15,14,10,10],0x4,0x40100401,243⟩,
  ⟨[15,14,11,8],0x5,0x10040100401,244⟩,
  ⟨[15,14,11,9],0x4,0x40100401,245⟩,
  ⟨[15,14,11,10],0x4,0x40100401,246⟩,
  ⟨[15,14,11,11],0x4,0x40100401,247⟩,
  ⟨[15,14,12,8],0x4,0x40100401,248⟩,
  ⟨[15,14,12,9],0x4,0x40100401,249⟩,
  ⟨[15,14,12,10],0x4,0x40100401,250⟩,
  ⟨[15,14,12,11],0x4,0x40100401,251⟩,
  ⟨[15,14,12,12],0x4,0x400100401,252⟩,
  ⟨[15,14,13,7],0x4,0x40100401,253⟩,
  ⟨[15,14,13,8],0x4,0x40100401,254⟩,
  ⟨[15,14,13,9],0x4,0x40100401,255⟩,
  ⟨[15,14,13,10],0x4,0x40100401,256⟩,
  ⟨[15,14,13,11],0x4,0x400100401,257⟩]
def gateData50 : Array RowGate := #[
  ⟨[15,14,13,12],0x3,0x100401,258⟩,
  ⟨[15,14,13,13],0x3,0x100401,259⟩,
  ⟨[15,14,14,7],0x4,0x40100401,260⟩,
  ⟨[15,14,14,8],0x4,0x40100401,261⟩,
  ⟨[15,14,14,9],0x4,0x40100401,262⟩,
  ⟨[15,14,14,10],0x4,0x400100401,263⟩,
  ⟨[15,14,14,11],0x3,0x100401,264⟩,
  ⟨[15,14,14,12],0x3,0x100401,265⟩,
  ⟨[15,14,14,13],0x3,0x100401,266⟩,
  ⟨[15,15,10,9],0x4,0x40100401,268⟩,
  ⟨[15,15,10,10],0x4,0x40100401,269⟩,
  ⟨[15,15,11,8],0x4,0x40100401,270⟩,
  ⟨[15,15,11,9],0x4,0x40100401,271⟩,
  ⟨[15,15,11,10],0x4,0x40100401,272⟩,
  ⟨[15,15,11,11],0x4,0x40100401,273⟩,
  ⟨[15,15,12,8],0x4,0x40100401,274⟩]
def gateData51 : Array RowGate := #[
  ⟨[15,15,12,9],0x4,0x40100401,275⟩,
  ⟨[15,15,12,10],0x4,0x40100401,276⟩,
  ⟨[15,15,12,11],0x4,0x40100401,277⟩,
  ⟨[15,15,12,12],0x3,0x100401,278⟩,
  ⟨[15,15,13,7],0x4,0x40100401,279⟩,
  ⟨[15,15,13,8],0x4,0x40100401,280⟩,
  ⟨[15,15,13,9],0x4,0x40100401,281⟩,
  ⟨[15,15,13,10],0x4,0x400100401,282⟩,
  ⟨[15,15,13,11],0x3,0x100401,283⟩,
  ⟨[15,15,13,12],0x3,0x1000401,284⟩,
  ⟨[15,15,13,13],0x3,0x100401,285⟩,
  ⟨[15,15,14,7],0x4,0x40100401,286⟩,
  ⟨[15,15,14,8],0x4,0x40100401,287⟩,
  ⟨[15,15,14,9],0x4,0x40100401,288⟩,
  ⟨[15,15,14,10],0x3,0x100401,289⟩,
  ⟨[15,15,14,11],0x3,0x100401,290⟩]
def gateData52 : Array RowGate := #[
  ⟨[15,15,14,12],0x3,0x100401,291⟩,
  ⟨[15,15,15,6],0x4,0x40100401,294⟩,
  ⟨[15,15,15,7],0x4,0x40100401,295⟩,
  ⟨[15,15,15,8],0x4,0x40100401,296⟩,
  ⟨[15,15,15,9],0x3,0x100401,297⟩,
  ⟨[15,15,15,10],0x3,0x100401,298⟩,
  ⟨[15,15,15,11],0x3,0x100401,299⟩,
  ⟨[16,10,10,9],0x5,0x10040100401,205⟩,
  ⟨[16,10,10,10],0x5,0x10040100401,206⟩,
  ⟨[16,11,10,9],0x5,0x10040100401,207⟩,
  ⟨[16,11,10,10],0x5,0x10040100401,208⟩,
  ⟨[16,11,11,8],0x5,0x10040100401,209⟩,
  ⟨[16,11,11,9],0x5,0x10040100401,210⟩,
  ⟨[16,11,11,10],0x5,0x10040100401,211⟩,
  ⟨[16,11,11,11],0x4,0x40100401,212⟩,
  ⟨[16,12,10,9],0x5,0x10040100401,213⟩]
def gateData53 : Array RowGate := #[
  ⟨[16,12,10,10],0x5,0x10040100401,214⟩,
  ⟨[16,12,11,8],0x5,0x10040100401,215⟩,
  ⟨[16,12,11,9],0x5,0x10040100401,216⟩,
  ⟨[16,12,11,10],0x4,0x40100401,217⟩,
  ⟨[16,12,11,11],0x4,0x40100401,218⟩,
  ⟨[16,12,12,8],0x5,0x10040100401,219⟩,
  ⟨[16,12,12,9],0x4,0x40100401,220⟩,
  ⟨[16,12,12,10],0x4,0x40100401,221⟩,
  ⟨[16,12,12,11],0x4,0x40100401,222⟩,
  ⟨[16,12,12,12],0x4,0x40100401,223⟩,
  ⟨[16,13,10,9],0x5,0x10040100401,224⟩,
  ⟨[16,13,10,10],0x4,0x40100401,225⟩,
  ⟨[16,13,11,8],0x5,0x10040100401,226⟩,
  ⟨[16,13,11,9],0x4,0x40100401,227⟩,
  ⟨[16,13,11,10],0x4,0x40100401,228⟩,
  ⟨[16,13,11,11],0x4,0x40100401,229⟩]
def gateData54 : Array RowGate := #[
  ⟨[16,13,12,8],0x4,0x40100401,230⟩,
  ⟨[16,13,12,9],0x4,0x40100401,231⟩,
  ⟨[16,13,12,10],0x4,0x40100401,232⟩,
  ⟨[16,13,12,11],0x4,0x40100401,233⟩,
  ⟨[16,13,12,12],0x4,0x40100401,234⟩,
  ⟨[16,13,13,7],0x4,0x40100401,235⟩,
  ⟨[16,13,13,8],0x4,0x40100401,236⟩,
  ⟨[16,13,13,9],0x4,0x40100401,237⟩,
  ⟨[16,13,13,10],0x4,0x40100401,238⟩,
  ⟨[16,13,13,11],0x4,0x40100401,239⟩,
  ⟨[16,13,13,12],0x3,0x100401,240⟩,
  ⟨[16,14,10,9],0x4,0x40100401,242⟩,
  ⟨[16,14,10,10],0x4,0x40100401,243⟩,
  ⟨[16,14,11,8],0x4,0x40100401,244⟩,
  ⟨[16,14,11,9],0x4,0x40100401,245⟩,
  ⟨[16,14,11,10],0x4,0x40100401,246⟩]
def gateData55 : Array RowGate := #[
  ⟨[16,14,11,11],0x4,0x40100401,247⟩,
  ⟨[16,14,12,8],0x4,0x40100401,248⟩,
  ⟨[16,14,12,9],0x4,0x40100401,249⟩,
  ⟨[16,14,12,10],0x4,0x40100401,250⟩,
  ⟨[16,14,12,11],0x4,0x40100401,251⟩,
  ⟨[16,14,12,12],0x3,0x100401,252⟩,
  ⟨[16,14,13,7],0x4,0x40100401,253⟩,
  ⟨[16,14,13,8],0x4,0x40100401,254⟩,
  ⟨[16,14,13,9],0x4,0x40100401,255⟩,
  ⟨[16,14,13,10],0x4,0x40100401,256⟩,
  ⟨[16,14,13,11],0x3,0x100401,257⟩,
  ⟨[16,14,14,7],0x4,0x40100401,260⟩,
  ⟨[16,14,14,8],0x4,0x40100401,261⟩,
  ⟨[16,14,14,9],0x4,0x40100401,262⟩,
  ⟨[16,14,14,10],0x3,0x100401,263⟩,
  ⟨[16,15,10,9],0x4,0x40100401,268⟩]
def gateData56 : Array RowGate := #[
  ⟨[16,15,10,10],0x4,0x40100401,269⟩,
  ⟨[16,15,11,8],0x4,0x40100401,270⟩,
  ⟨[16,15,11,9],0x4,0x40100401,271⟩,
  ⟨[16,15,11,10],0x4,0x40100401,272⟩,
  ⟨[16,15,11,11],0x4,0x40100401,273⟩,
  ⟨[16,15,12,8],0x4,0x40100401,274⟩,
  ⟨[16,15,12,9],0x4,0x40100401,275⟩,
  ⟨[16,15,12,10],0x4,0x40100401,276⟩,
  ⟨[16,15,12,11],0x3,0x100401,277⟩,
  ⟨[16,15,13,7],0x4,0x40100401,279⟩,
  ⟨[16,15,13,8],0x4,0x40100401,280⟩,
  ⟨[16,15,13,9],0x4,0x40100401,281⟩,
  ⟨[16,15,13,10],0x3,0x100401,282⟩,
  ⟨[16,15,14,7],0x4,0x40100401,286⟩,
  ⟨[16,15,14,8],0x4,0x40100401,287⟩,
  ⟨[16,15,14,9],0x3,0x100401,288⟩]
def gateData57 : Array RowGate := #[
  ⟨[16,15,15,6],0x4,0x40100401,294⟩,
  ⟨[16,15,15,7],0x4,0x40100401,295⟩,
  ⟨[16,15,15,8],0x3,0x100401,296⟩,
  ⟨[16,16,10,9],0x4,0x40100401,304⟩,
  ⟨[16,16,10,10],0x4,0x40100401,305⟩,
  ⟨[16,16,11,8],0x4,0x40100401,306⟩,
  ⟨[16,16,11,9],0x4,0x40100401,307⟩,
  ⟨[16,16,11,10],0x4,0x40100401,308⟩,
  ⟨[16,16,11,11],0x3,0x100401,309⟩,
  ⟨[16,16,12,8],0x4,0x40100401,310⟩,
  ⟨[16,16,12,9],0x4,0x40100401,311⟩,
  ⟨[16,16,12,10],0x3,0x100401,312⟩,
  ⟨[16,16,13,7],0x4,0x40100401,315⟩,
  ⟨[16,16,13,8],0x4,0x40100401,316⟩,
  ⟨[16,16,13,9],0x3,0x100401,317⟩,
  ⟨[16,16,14,7],0x4,0x40100401,322⟩]
def gateData58 : Array RowGate := #[
  ⟨[16,16,14,8],0x3,0x100401,323⟩,
  ⟨[16,16,15,6],0x4,0x40100401,330⟩,
  ⟨[16,16,15,7],0x3,0x100401,331⟩,
  ⟨[16,16,16,6],0x3,0x100401,340⟩,
  ⟨[17,10,10,9],0x5,0x10040100401,205⟩,
  ⟨[17,10,10,10],0x5,0x10040100401,206⟩,
  ⟨[17,11,10,9],0x5,0x10040100401,207⟩,
  ⟨[17,11,10,10],0x5,0x10040100401,208⟩,
  ⟨[17,11,11,8],0x5,0x10040100401,209⟩,
  ⟨[17,11,11,9],0x5,0x10040100401,210⟩,
  ⟨[17,11,11,10],0x4,0x40100401,211⟩,
  ⟨[17,11,11,11],0x4,0x40100401,212⟩,
  ⟨[17,12,10,9],0x5,0x10040100401,213⟩,
  ⟨[17,12,10,10],0x4,0x40100401,214⟩,
  ⟨[17,12,11,8],0x5,0x10040100401,215⟩,
  ⟨[17,12,11,9],0x4,0x40100401,216⟩]
def gateData59 : Array RowGate := #[
  ⟨[17,12,11,10],0x4,0x40100401,217⟩,
  ⟨[17,12,11,11],0x4,0x40100401,218⟩,
  ⟨[17,12,12,8],0x4,0x40100401,219⟩,
  ⟨[17,12,12,9],0x4,0x40100401,220⟩,
  ⟨[17,12,12,10],0x4,0x40100401,221⟩,
  ⟨[17,12,12,11],0x4,0x40100401,222⟩,
  ⟨[17,13,10,9],0x4,0x40100401,224⟩,
  ⟨[17,13,10,10],0x4,0x40100401,225⟩,
  ⟨[17,13,11,8],0x4,0x40100401,226⟩,
  ⟨[17,13,11,9],0x4,0x40100401,227⟩,
  ⟨[17,13,11,10],0x4,0x40100401,228⟩,
  ⟨[17,13,11,11],0x4,0x40100401,229⟩,
  ⟨[17,13,12,8],0x4,0x40100401,230⟩,
  ⟨[17,13,12,9],0x4,0x40100401,231⟩,
  ⟨[17,13,12,10],0x4,0x40100401,232⟩,
  ⟨[17,13,13,7],0x4,0x40100401,235⟩]
def gateData60 : Array RowGate := #[
  ⟨[17,13,13,8],0x4,0x40100401,236⟩,
  ⟨[17,13,13,9],0x4,0x40100401,237⟩,
  ⟨[17,14,10,9],0x4,0x40100401,242⟩,
  ⟨[17,14,10,10],0x4,0x40100401,243⟩,
  ⟨[17,14,11,8],0x4,0x40100401,244⟩,
  ⟨[17,14,11,9],0x4,0x40100401,245⟩,
  ⟨[17,14,11,10],0x4,0x40100401,246⟩,
  ⟨[17,14,12,8],0x4,0x40100401,248⟩,
  ⟨[17,14,12,9],0x4,0x40100401,249⟩,
  ⟨[17,14,13,7],0x4,0x40100401,253⟩,
  ⟨[17,14,13,8],0x4,0x40100401,254⟩,
  ⟨[17,14,14,7],0x4,0x40100401,260⟩,
  ⟨[17,15,10,9],0x4,0x40100401,268⟩,
  ⟨[17,15,10,10],0x4,0x40100401,269⟩,
  ⟨[17,15,11,8],0x4,0x40100401,270⟩,
  ⟨[17,15,11,9],0x4,0x40100401,271⟩]
def gateData61 : Array RowGate := #[
  ⟨[17,15,12,8],0x4,0x40100401,274⟩,
  ⟨[17,15,13,7],0x4,0x40100401,279⟩,
  ⟨[17,16,10,9],0x4,0x40100401,304⟩,
  ⟨[17,16,11,8],0x4,0x40100401,306⟩,
  ⟨[18,10,10,9],0x5,0x10040100401,205⟩,
  ⟨[18,10,10,10],0x5,0x10040100401,206⟩,
  ⟨[18,11,10,9],0x5,0x10040100401,207⟩,
  ⟨[18,11,10,10],0x4,0x40100401,208⟩,
  ⟨[18,11,11,8],0x5,0x10040100401,209⟩,
  ⟨[18,11,11,9],0x4,0x40100401,210⟩,
  ⟨[18,11,11,10],0x4,0x40100401,211⟩,
  ⟨[18,12,10,9],0x4,0x40100401,213⟩,
  ⟨[18,12,10,10],0x4,0x40100401,214⟩,
  ⟨[18,12,11,8],0x4,0x40100401,215⟩,
  ⟨[18,12,11,9],0x4,0x40100401,216⟩,
  ⟨[18,12,12,8],0x4,0x40100401,219⟩]
def gateData62 : Array RowGate := #[
  ⟨[18,13,10,9],0x4,0x40100401,224⟩,
  ⟨[18,13,11,8],0x4,0x40100401,226⟩,
  ⟨[19,10,10,9],0x5,0x10040100401,205⟩,
  ⟨[10,10,10,10,9],0xc6,0x430d435000000000000000000000000000000000000000000000000000000000000040100040100401,618⟩,
  ⟨[10,10,10,10,10],0xc5,0x7910c35000000000000000000000000000000000000000000000000000000000000000100400100401,619⟩,
  ⟨[11,10,10,10,9],0xc5,0x430d435000000000000000000000000000000000000000000000000000000000000000100400100401,618⟩,
  ⟨[11,10,10,10,10],0x84,0x10c35000000000000000000000000000000000000000000000000000000000000000000400100401,619⟩,
  ⟨[11,11,10,10,9],0x84,0xd435000000000000000000000000000000000000000000000000000000000000000000400100401,620⟩,
  ⟨[11,11,10,10,10],0x84,0x10c35000000000000000000000000000000000000000000000000000000000000000000400100401,621⟩,
  ⟨[11,11,11,10,9],0x84,0x10c35000000000000000000000000000000000000000000000000000000000000000000400100401,622⟩,
  ⟨[11,11,11,10,10],0x84,0x10c35000000000000000000000000000000000000000000000000000000000000000000400100401,623⟩,
  ⟨[11,11,11,11,8],0x84,0xd435000000000000000000000000000000000000000000000000000000000000000000400100401,624⟩,
  ⟨[11,11,11,11,9],0x84,0x10c35000000000000000000000000000000000000000000000000000000000000000000400100401,625⟩,
  ⟨[11,11,11,11,10],0x3,0x100401,626⟩,
  ⟨[11,11,11,11,11],0x3,0x100401,627⟩,
  ⟨[12,10,10,10,9],0x4,0x400100401,618⟩]
def gateData63 : Array RowGate := #[
  ⟨[12,10,10,10,10],0x4,0x400100401,619⟩,
  ⟨[12,11,10,10,9],0x4,0x400100401,620⟩,
  ⟨[12,11,10,10,10],0x4,0x400100401,621⟩,
  ⟨[12,11,11,10,9],0x4,0x400100401,622⟩,
  ⟨[12,11,11,10,10],0x3,0x100401,623⟩,
  ⟨[12,11,11,11,8],0x4,0x400100401,624⟩,
  ⟨[12,11,11,11,9],0x3,0x100401,625⟩,
  ⟨[12,11,11,11,10],0x3,0x1000401,626⟩,
  ⟨[12,11,11,11,11],0x3,0x100401,627⟩,
  ⟨[12,12,10,10,9],0x4,0x400100401,628⟩,
  ⟨[12,12,10,10,10],0x3,0x1000401,629⟩,
  ⟨[12,12,11,10,9],0x3,0x100401,630⟩,
  ⟨[12,12,11,10,10],0x3,0x1000401,631⟩,
  ⟨[12,12,11,11,8],0x3,0x100401,632⟩,
  ⟨[12,12,11,11,9],0x3,0x1000401,633⟩,
  ⟨[12,12,11,11,10],0x3,0x100401,634⟩]
def gateData64 : Array RowGate := #[
  ⟨[12,12,11,11,11],0x3,0x100401,635⟩,
  ⟨[12,12,12,10,9],0x3,0x1000401,636⟩,
  ⟨[12,12,12,10,10],0x3,0x100401,637⟩,
  ⟨[12,12,12,11,8],0x3,0x100401,638⟩,
  ⟨[12,12,12,11,9],0x3,0x100401,639⟩,
  ⟨[12,12,12,11,10],0x3,0x100401,640⟩,
  ⟨[12,12,12,11,11],0x3,0x1000401,641⟩,
  ⟨[12,12,12,12,8],0x3,0x100401,642⟩,
  ⟨[12,12,12,12,9],0x3,0x100401,643⟩,
  ⟨[12,12,12,12,10],0x3,0x1000401,644⟩,
  ⟨[12,12,12,12,11],0x3,0x1000401,645⟩,
  ⟨[12,12,12,12,12],0x2,0x401,646⟩,
  ⟨[13,10,10,10,9],0x4,0x400100401,618⟩,
  ⟨[13,10,10,10,10],0x4,0x400100401,619⟩,
  ⟨[13,11,10,10,9],0x4,0x400100401,620⟩,
  ⟨[13,11,10,10,10],0x3,0x100401,621⟩]
def gateData65 : Array RowGate := #[
  ⟨[13,11,11,10,9],0x3,0x100401,622⟩,
  ⟨[13,11,11,10,10],0x3,0x100401,623⟩,
  ⟨[13,11,11,11,8],0x3,0x100401,624⟩,
  ⟨[13,11,11,11,9],0x3,0x100401,625⟩,
  ⟨[13,11,11,11,10],0x3,0x1000401,626⟩,
  ⟨[13,11,11,11,11],0x3,0x1000401,627⟩,
  ⟨[13,12,10,10,9],0x3,0x100401,628⟩,
  ⟨[13,12,10,10,10],0x3,0x1000401,629⟩,
  ⟨[13,12,11,10,9],0x3,0x100401,630⟩,
  ⟨[13,12,11,10,10],0x3,0x1000401,631⟩,
  ⟨[13,12,11,11,8],0x3,0x100401,632⟩,
  ⟨[13,12,11,11,9],0x3,0x1000401,633⟩,
  ⟨[13,12,11,11,10],0x3,0x1000401,634⟩,
  ⟨[13,12,11,11,11],0x3,0x100401,635⟩,
  ⟨[13,12,12,10,9],0x3,0x1000401,636⟩,
  ⟨[13,12,12,10,10],0x3,0x1000401,637⟩]
def gateData66 : Array RowGate := #[
  ⟨[13,12,12,11,8],0x3,0x100401,638⟩,
  ⟨[13,12,12,11,9],0x3,0x1000401,639⟩,
  ⟨[13,12,12,11,10],0x3,0x100401,640⟩,
  ⟨[13,12,12,11,11],0x3,0x1000401,641⟩,
  ⟨[13,12,12,12,8],0x3,0x100401,642⟩,
  ⟨[13,12,12,12,9],0x3,0x100401,643⟩,
  ⟨[13,12,12,12,10],0x3,0x1000401,644⟩,
  ⟨[13,12,12,12,11],0x2,0x401,645⟩,
  ⟨[13,13,10,10,9],0x3,0x1000401,647⟩,
  ⟨[13,13,10,10,10],0x3,0x1000401,648⟩,
  ⟨[13,13,11,10,9],0x3,0x1000401,649⟩,
  ⟨[13,13,11,10,10],0x3,0x1000401,650⟩,
  ⟨[13,13,11,11,8],0x3,0x1000401,651⟩,
  ⟨[13,13,11,11,9],0x3,0x1000401,652⟩,
  ⟨[13,13,11,11,10],0x3,0x1000401,653⟩,
  ⟨[13,13,11,11,11],0x3,0x1000401,654⟩]
def gateData67 : Array RowGate := #[
  ⟨[13,13,12,10,9],0x3,0x1000401,655⟩,
  ⟨[13,13,12,10,10],0x3,0x1000401,656⟩,
  ⟨[13,13,12,11,8],0x3,0x1000401,657⟩,
  ⟨[13,13,12,11,9],0x3,0x1000401,658⟩,
  ⟨[13,13,12,11,10],0x3,0x1000401,659⟩,
  ⟨[13,13,12,11,11],0x2,0x401,660⟩,
  ⟨[13,13,12,12,8],0x3,0x100401,661⟩,
  ⟨[13,13,12,12,9],0x3,0x1000401,662⟩,
  ⟨[13,13,12,12,10],0x2,0x401,663⟩,
  ⟨[13,13,13,10,9],0x3,0x1000401,666⟩,
  ⟨[13,13,13,10,10],0x3,0x1000401,667⟩,
  ⟨[13,13,13,11,8],0x3,0x100401,668⟩,
  ⟨[13,13,13,11,9],0x3,0x1000401,669⟩,
  ⟨[13,13,13,11,10],0x2,0x401,670⟩,
  ⟨[13,13,13,12,8],0x3,0x1000401,672⟩,
  ⟨[13,13,13,12,9],0x2,0x401,673⟩]
def gateData68 : Array RowGate := #[
  ⟨[13,13,13,13,7],0x3,0x1000401,677⟩,
  ⟨[13,13,13,13,8],0x2,0x401,678⟩,
  ⟨[14,10,10,10,9],0x4,0x400100401,618⟩,
  ⟨[14,10,10,10,10],0x3,0x100401,619⟩,
  ⟨[14,11,10,10,9],0x3,0x100401,620⟩,
  ⟨[14,11,10,10,10],0x3,0x100401,621⟩,
  ⟨[14,11,11,10,9],0x3,0x100401,622⟩,
  ⟨[14,11,11,10,10],0x3,0x100401,623⟩,
  ⟨[14,11,11,11,8],0x3,0x100401,624⟩,
  ⟨[14,11,11,11,9],0x3,0x100401,625⟩,
  ⟨[14,11,11,11,10],0x3,0x1000401,626⟩,
  ⟨[14,11,11,11,11],0x3,0x1000401,627⟩,
  ⟨[14,12,10,10,9],0x3,0x100401,628⟩,
  ⟨[14,12,10,10,10],0x3,0x1000401,629⟩,
  ⟨[14,12,11,10,9],0x3,0x100401,630⟩,
  ⟨[14,12,11,10,10],0x3,0x1000401,631⟩]
def gateData69 : Array RowGate := #[
  ⟨[14,12,11,11,8],0x3,0x100401,632⟩,
  ⟨[14,12,11,11,9],0x3,0x1000401,633⟩,
  ⟨[14,12,11,11,10],0x3,0x1000401,634⟩,
  ⟨[14,12,12,10,9],0x3,0x1000401,636⟩,
  ⟨[14,12,12,10,10],0x3,0x1000401,637⟩,
  ⟨[14,12,12,11,8],0x3,0x100401,638⟩,
  ⟨[14,12,12,11,9],0x3,0x1000401,639⟩,
  ⟨[14,12,12,12,8],0x3,0x100401,642⟩,
  ⟨[14,13,10,10,9],0x3,0x1000401,647⟩,
  ⟨[14,13,10,10,10],0x3,0x1000401,648⟩,
  ⟨[14,13,11,10,9],0x3,0x1000401,649⟩,
  ⟨[14,13,11,10,10],0x3,0x1000401,650⟩,
  ⟨[14,13,11,11,8],0x3,0x1000401,651⟩,
  ⟨[14,13,11,11,9],0x3,0x1000401,652⟩,
  ⟨[14,13,12,10,9],0x3,0x1000401,655⟩,
  ⟨[14,13,12,11,8],0x3,0x1000401,657⟩]
def gateData70 : Array RowGate := #[
  ⟨[14,14,10,10,9],0x3,0x1000401,684⟩,
  ⟨[14,14,10,10,10],0x3,0x1000401,685⟩,
  ⟨[14,14,11,10,9],0x3,0x1000401,686⟩,
  ⟨[14,14,11,11,8],0x3,0x1000401,688⟩,
  ⟨[15,10,10,10,9],0x3,0x100401,618⟩,
  ⟨[15,10,10,10,10],0x3,0x1000401,619⟩,
  ⟨[15,11,10,10,9],0x3,0x100401,620⟩,
  ⟨[15,11,10,10,10],0x3,0x100401,621⟩,
  ⟨[15,11,11,10,9],0x3,0x100401,622⟩,
  ⟨[15,11,11,11,8],0x3,0x100401,624⟩,
  ⟨[15,12,10,10,9],0x3,0x100401,628⟩,
  ⟨[10,10,10,10,10,9],0x3,0x1000401,995⟩,
  ⟨[10,10,10,10,10,10],0x2,0x401,996⟩,
  ⟨[11,10,10,10,10,9],0x2,0x401,995⟩,
  ⟨[11,10,10,10,10,10],0x2,0x401,996⟩,
  ⟨[11,11,10,10,10,9],0x2,0x401,997⟩]
def gateData71 : Array RowGate := #[
  ⟨[11,11,10,10,10,10],0x2,0x401,998⟩,
  ⟨[11,11,11,10,10,9],0x2,0x401,999⟩,
  ⟨[11,11,11,10,10,10],0x2,0x401,1000⟩,
  ⟨[11,11,11,11,10,9],0x2,0x401,1001⟩,
  ⟨[11,11,11,11,10,10],0x2,0x401,1002⟩,
  ⟨[11,11,11,11,11,8],0x2,0x401,1003⟩,
  ⟨[11,11,11,11,11,9],0x2,0x401,1004⟩,
  ⟨[12,10,10,10,10,9],0x2,0x401,995⟩,
  ⟨[12,10,10,10,10,10],0x2,0x401,996⟩,
  ⟨[12,11,10,10,10,9],0x2,0x401,997⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 1146
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [148,148,148,148,148,148,148,148,148,2,165,165,165,165,165,165,165,2,179,179,179,179,179,179,2,190,190,190,190,2,198,198,198,2,203,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [467,467,467,467,467,86,527,527,527,527,86,579,579,86,611,86,86,86,86,86,86,86,86,86,86,86,3,534,534,534,100,583,583,100,100,100,100,100,100,100,100,100,100,100,100,3,586,115,115,115,115,115,115,115,115,115,115,115,3,131,131,131,131,131,131,131,131,131,131,3,149,149,149,149,149,149,149,149,3,166,166,166,166,166,166,166,3,180,180,180,180,180,3,191,191,191,191,3,199,199,3,204,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [833,833,833,294,912,912,294,294,294,294,294,294,294,294,294,294,53,929,330,330,330,330,330,330,330,330,330,53,377,377,377,377,377,377,377,377,53,436,436,436,436,436,436,53,503,503,503,503,503,53,564,564,564,53,605,605,53,53,53,53,53,53,53,53,53,53,53,53,4,931,340,340,340,340,340,340,340,340,340,63,387,387,387,387,387,387,387,63,446,446,446,446,446,446,63,512,512,512,512,63,570,570,570,63,608,63,63,63,63,63,63,63,63,63,63,63,63,4,398,398,398,398,398,398,398,74,457,457,457,457,457,74,520,520,520,520,74,575,575,74,610,74,74,74,74,74,74,74,74,74,74,74,4,468,468,468,468,468,87,528,528,528,87,580,580,87,87,87,87,87,87,87,87,87,87,87,87,4,535,535,535,101,584,101,101,101,101,101,101,101,101,101,101,101,4,587,116,116,116,116,116,116,116,116,116,116,116,4,132,132,132,132,132,132,132,132,132,4,150,150,150,150,150,150,150,150,4,167,167,167,167,167,167,4,181,181,181,181,181,4,192,192,192,4,200,200,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [1088,677,677,677,677,677,677,677,677,235,714,714,714,714,714,714,235,777,777,777,777,777,235,869,869,869,235,959,959,235,235,235,235,235,235,235,235,235,235,38,732,732,732,732,732,732,253,795,795,795,795,253,886,886,886,253,969,253,253,253,253,253,253,253,253,253,253,38,820,820,820,820,279,905,905,279,977,279,279,279,279,279,279,279,279,279,38,924,924,315,315,315,315,315,315,315,315,315,315,38,362,362,362,362,362,362,362,362,38,421,421,421,421,421,421,421,38,488,488,488,488,488,38,551,551,551,551,38,598,598,38,617,38,38,38,38,38,38,38,38,38,38,38,38,5,739,739,739,739,739,260,802,802,802,802,260,891,891,260,971,260,260,260,260,260,260,260,260,260,45,827,827,827,286,909,909,286,286,286,286,286,286,286,286,286,286,45,927,322,322,322,322,322,322,322,322,322,45,369,369,369,369,369,369,369,369,45,428,428,428,428,428,428,45,495,495,495,495,495,45,558,558,558,45,602,602,45,45,45,45,45,45,45,45,45,45,45,45,5,834,834,834,295,913,295,295,295,295,295,295,295,295,295,54,930,331,331,331,331,331,331,331,331,331,54,378,378,378,378,378,378,378,54,437,437,437,437,437,437,54,504,504,504,504,54,565,565,565,54,606,54,54,54,54,54,54,54,54,54,54,54,54,5,341,341,341,341,341,341,341,341,64,388,388,388,388,388,388,388,64,447,447,447,447,447,64,513,513,513,513,64,571,571,64,609,64,64,64,64,64,64,64,64,64,64,64,5,399,399,399,399,399,399,75,458,458,458,458,458,75,521,521,521,75,576,576,75,75,75,75,75,75,75,75,75,75,75,75,5,469,469,469,469,88,529,529,529,88,581,88,88,88,88,88,88,88,88,88,88,88,5,536,536,102,585,102,102,102,102,102,102,102,102,102,102,102,5,117,117,117,117,117,117,117,117,117,117,5,133,133,133,133,133,133,133,133,133,5,151,151,151,151,151,151,151,5,168,168,168,168,168,168,5,182,182,182,182,5,193,193,193,5,201,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [1141,1003,1003,1003,1003,1003,1003,1003,624,1013,1013,1013,1013,1013,624,1042,1042,1042,1042,624,1096,1096,624,1129,624,624,624,624,624,624,624,624,209,1021,1021,1021,1021,1021,632,1050,1050,1050,632,1104,1104,632,632,632,632,632,632,632,632,632,209,1068,1068,1068,651,1116,651,651,651,651,651,651,651,651,209,1123,688,688,688,688,688,688,688,688,209,751,751,751,751,751,751,209,843,843,843,843,843,209,936,936,936,209,984,984,209,209,209,209,209,209,209,209,209,209,209,29,1027,1027,1027,1027,638,1056,1056,1056,638,1109,638,638,638,638,638,638,638,638,215,1074,1074,657,1119,657,657,657,657,657,657,657,657,215,694,694,694,694,694,694,694,215,757,757,757,757,757,757,215,849,849,849,849,215,942,942,942,215,989,215,215,215,215,215,215,215,215,215,215,29,1083,1083,668,668,668,668,668,668,668,668,226,705,705,705,705,705,705,705,226,768,768,768,768,768,226,860,860,860,860,226,952,952,226,993,226,226,226,226,226,226,226,226,226,226,29,723,723,723,723,723,723,244,786,786,786,786,786,244,877,877,877,244,964,964,244,244,244,244,244,244,244,244,244,244,29,811,811,811,811,270,897,897,897,270,974,270,270,270,270,270,270,270,270,270,270,29,917,917,306,979,306,306,306,306,306,306,306,306,306,29,353,353,353,353,353,353,353,353,353,29,412,412,412,412,412,412,412,29,479,479,479,479,479,479,29,542,542,542,542,29,590,590,590,29,614,29,29,29,29,29,29,29,29,29,29,29,29,6,1031,1031,1031,1031,642,1060,1060,642,1111,642,642,642,642,642,642,642,642,219,1078,1078,661,661,661,661,661,661,661,661,219,698,698,698,698,698,698,698,219,761,761,761,761,761,219,853,853,853,853,219,946,946,219,991,219,219,219,219,219,219,219,219,219,219,33,1086,672,672,672,672,672,672,672,672,230,709,709,709,709,709,709,230,772,772,772,772,772,230,864,864,864,230,956,956,230,230,230,230,230,230,230,230,230,230,33,727,727,727,727,727,727,248,790,790,790,790,248,881,881,881,248,967,248,248,248,248,248,248,248,248,248,248,33,815,815,815,815,274,901,901,274,976,274,274,274,274,274,274,274,274,274,33,921,921,310,310,310,310,310,310,310,310,310,310,33,357,357,357,357,357,357,357,357,33,416,416,416,416,416,416,416,33,483,483,483,483,483,33,546,546,546,546,33,594,594,33,616,33,33,33,33,33,33,33,33,33,33,33,33,6,1089,678,678,678,678,678,678,678,236,715,715,715,715,715,715,236,778,778,778,778,236,870,870,870,236,960,236,236,236,236,236,236,236,236,236,236,39,733,733,733,733,733,254,796,796,796,796,254,887,887,254,970,254,254,254,254,254,254,254,254,254,39,821,821,821,280,906,906,280,280,280,280,280,280,280,280,280,280,39,925,316,316,316,316,316,316,316,316,316,39,363,363,363,363,363,363,363,363,39,422,422,422,422,422,422,39,489,489,489,489,489,39,552,552,552,39,599,599,39,39,39,39,39,39,39,39,39,39,39,39,6,740,740,740,740,740,261,803,803,803,261,892,892,261,261,261,261,261,261,261,261,261,261,46,828,828,828,287,910,287,287,287,287,287,287,287,287,287,46,928,323,323,323,323,323,323,323,323,323,46,370,370,370,370,370,370,370,46,429,429,429,429,429,429,46,496,496,496,496,46,559,559,559,46,603,46,46,46,46,46,46,46,46,46,46,46,46,6,835,835,296,914,296,296,296,296,296,296,296,296,296,55,332,332,332,332,332,332,332,332,55,379,379,379,379,379,379,379,55,438,438,438,438,438,55,505,505,505,505,55,566,566,55,607,55,55,55,55,55,55,55,55,55,55,55,6,342,342,342,342,342,342,342,342,65,389,389,389,389,389,389,65,448,448,448,448,448,65,514,514,514,65,572,572,65,65,65,65,65,65,65,65,65,65,65,65,6,400,400,400,400,400,400,76,459,459,459,459,76,522,522,522,76,577,76,76,76,76,76,76,76,76,76,76,76,6,470,470,470,470,89,530,530,89,582,89,89,89,89,89,89,89,89,89,89,89,6,537,537,103,103,103,103,103,103,103,103,103,103,103,6,118,118,118,118,118,118,118,118,118,118,6,134,134,134,134,134,134,134,134,6,152,152,152,152,152,152,152,6,169,169,169,169,169,6,183,183,183,183,6,194,194,6,202,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [1131,1131,1131,1131,995,1133,1133,1133,995,1143,995,995,995,995,995,995,995,618,1135,1135,997,1145,997,997,997,997,997,997,997,618,1007,1007,1007,1007,1007,1007,618,1036,1036,1036,1036,1036,618,1090,1090,1090,618,1124,1124,618,618,618,618,618,618,618,618,618,205,1137,1137,999,999,999,999,999,999,999,620,1009,1009,1009,1009,1009,1009,620,1038,1038,1038,1038,620,1092,1092,1092,620,1126,620,620,620,620,620,620,620,620,620,205,1017,1017,1017,1017,1017,628,1046,1046,1046,1046,628,1100,1100,628,1130,628,628,628,628,628,628,628,628,205,1064,1064,1064,647,1112,1112,647,647,647,647,647,647,647,647,647,205,1120,684,684,684,684,684,684,684,684,205,747,747,747,747,747,747,747,205,839,839,839,839,839,205,932,932,932,932,205,980,980,205,994,205,205,205,205,205,205,205,205,205,205,27,1139,1001,1001,1001,1001,1001,1001,1001,622,1011,1011,1011,1011,1011,622,1040,1040,1040,1040,622,1094,1094,622,1128,622,622,622,622,622,622,622,622,207,1019,1019,1019,1019,1019,630,1048,1048,1048,630,1102,1102,630,630,630,630,630,630,630,630,630,207,1066,1066,1066,649,1114,649,649,649,649,649,649,649,649,207,1122,686,686,686,686,686,686,686,686,207,749,749,749,749,749,749,207,841,841,841,841,841,207,934,934,934,207,982,982,207,207,207,207,207,207,207,207,207,207,207,27,1025,1025,1025,1025,636,1054,1054,1054,636,1107,636,636,636,636,636,636,636,636,213,1072,1072,655,1118,655,655,655,655,655,655,655,655,213,692,692,692,692,692,692,692,213,755,755,755,755,755,755,213,847,847,847,847,213,940,940,940,213,987,213,213,213,213,213,213,213,213,213,213,27,1081,1081,666,666,666,666,666,666,666,666,224,703,703,703,703,703,703,703,224,766,766,766,766,766,224,858,858,858,858,224,950,950,224,992,224,224,224,224,224,224,224,224,224,224,27,721,721,721,721,721,721,242,784,784,784,784,784,242,875,875,875,242,962,962,242,242,242,242,242,242,242,242,242,242,27,809,809,809,809,268,895,895,895,268,972,268,268,268,268,268,268,268,268,268,268,27,915,915,304,978,304,304,304,304,304,304,304,304,304,27,351,351,351,351,351,351,351,351,351,27,410,410,410,410,410,410,410,27,477,477,477,477,477,477,27,540,540,540,540,27,588,588,588,27,612,27,27,27,27,27,27,27,27,27,27,27,27,7,1142,1004,1004,1004,1004,1004,1004,625,1014,1014,1014,1014,1014,625,1043,1043,1043,625,1097,1097,625,625,625,625,625,625,625,625,625,210,1022,1022,1022,1022,633,1051,1051,1051,633,1105,633,633,633,633,633,633,633,633,210,1069,1069,652,1117,652,652,652,652,652,652,652,652,210,689,689,689,689,689,689,689,210,752,752,752,752,752,752,210,844,844,844,844,210,937,937,937,210,985,210,210,210,210,210,210,210,210,210,210,30,1028,1028,1028,1028,639,1057,1057,639,1110,639,639,639,639,639,639,639,639,216,1075,1075,658,658,658,658,658,658,658,658,216,695,695,695,695,695,695,695,216,758,758,758,758,758,216,850,850,850,850,216,943,943,216,990,216,216,216,216,216,216,216,216,216,216,30,1084,669,669,669,669,669,669,669,669,227,706,706,706,706,706,706,227,769,769,769,769,769,227,861,861,861,227,953,953,227,227,227,227,227,227,227,227,227,227,30,724,724,724,724,724,724,245,787,787,787,787,245,878,878,878,245,965,245,245,245,245,245,245,245,245,245,245,30,812,812,812,812,271,898,898,271,975,271,271,271,271,271,271,271,271,271,30,918,918,307,307,307,307,307,307,307,307,307,307,30,354,354,354,354,354,354,354,354,30,413,413,413,413,413,413,413,30,480,480,480,480,480,30,543,543,543,543,30,591,591,30,615,30,30,30,30,30,30,30,30,30,30,30,30,7,1032,1032,1032,643,1061,1061,643,643,643,643,643,643,643,643,220,1079,662,662,662,662,662,662,662,662,220,699,699,699,699,699,699,220,762,762,762,762,762,220,854,854,854,220,947,947,220,220,220,220,220,220,220,220,220,220,34,1087,673,673,673,673,673,673,673,231,710,710,710,710,710,710,231,773,773,773,773,231,865,865,865,231,957,231,231,231,231,231,231,231,231,231,231,34,728,728,728,728,728,249,791,791,791,791,249,882,882,249,968,249,249,249,249,249,249,249,249,249,34,816,816,816,275,902,902,275,275,275,275,275,275,275,275,275,275,34,922,311,311,311,311,311,311,311,311,311,34,358,358,358,358,358,358,358,358,34,417,417,417,417,417,417,34,484,484,484,484,484,34,547,547,547,34,595,595,34,34,34,34,34,34,34,34,34,34,34,34,7,679,679,679,679,679,679,679,237,716,716,716,716,716,237,779,779,779,779,237,871,871,237,961,237,237,237,237,237,237,237,237,237,40,734,734,734,734,734,255,797,797,797,255,888,888,255,255,255,255,255,255,255,255,255,255,40,822,822,822,281,907,281,281,281,281,281,281,281,281,281,40,926,317,317,317,317,317,317,317,317,317,40,364,364,364,364,364,364,364,40,423,423,423,423,423,423,40,490,490,490,490,40,553,553,553,40,600,40,40,40,40,40,40,40,40,40,40,40,40,7,741,741,741,741,262,804,804,804,262,893,262,262,262,262,262,262,262,262,262,47,829,829,288,911,288,288,288,288,288,288,288,288,288,47,324,324,324,324,324,324,324,324,47,371,371,371,371,371,371,371,47,430,430,430,430,430,47,497,497,497,497,47,560,560,47,604,47,47,47,47,47,47,47,47,47,47,47,7,836,836,297,297,297,297,297,297,297,297,297,56,333,333,333,333,333,333,333,333,56,380,380,380,380,380,380,56,439,439,439,439,439,56,506,506,506,56,567,567,56,56,56,56,56,56,56,56,56,56,56,56,7,343,343,343,343,343,343,343,66,390,390,390,390,390,390,66,449,449,449,449,66,515,515,515,66,573,66,66,66,66,66,66,66,66,66,66,66,7,401,401,401,401,401,77,460,460,460,460,77,523,523,77,578,77,77,77,77,77,77,77,77,77,77,77,7,471,471,471,90,531,531,90,90,90,90,90,90,90,90,90,90,90,7,538,104,104,104,104,104,104,104,104,104,104,104,7,119,119,119,119,119,119,119,119,119,7,135,135,135,135,135,135,135,135,7,153,153,153,153,153,153,7,170,170,170,170,170,7,184,184,184,7,195,195,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [1132,1132,1132,1132,996,1134,1134,996,1144,996,996,996,996,996,996,996,619,1136,1136,998,998,998,998,998,998,998,619,1008,1008,1008,1008,1008,1008,619,1037,1037,1037,1037,619,1091,1091,1091,619,1125,619,619,619,619,619,619,619,619,619,206,1138,1000,1000,1000,1000,1000,1000,1000,621,1010,1010,1010,1010,1010,621,1039,1039,1039,1039,621,1093,1093,621,1127,621,621,621,621,621,621,621,621,206,1018,1018,1018,1018,1018,629,1047,1047,1047,629,1101,1101,629,629,629,629,629,629,629,629,629,206,1065,1065,1065,648,1113,648,648,648,648,648,648,648,648,206,1121,685,685,685,685,685,685,685,685,206,748,748,748,748,748,748,206,840,840,840,840,840,206,933,933,933,206,981,981,206,206,206,206,206,206,206,206,206,206,206,28,1140,1002,1002,1002,1002,1002,1002,623,1012,1012,1012,1012,1012,623,1041,1041,1041,623,1095,1095,623,623,623,623,623,623,623,623,623,208,1020,1020,1020,1020,631,1049,1049,1049,631,1103,631,631,631,631,631,631,631,631,208,1067,1067,650,1115,650,650,650,650,650,650,650,650,208,687,687,687,687,687,687,687,208,750,750,750,750,750,750,208,842,842,842,842,208,935,935,935,208,983,208,208,208,208,208,208,208,208,208,208,28,1026,1026,1026,1026,637,1055,1055,637,1108,637,637,637,637,637,637,637,637,214,1073,1073,656,656,656,656,656,656,656,656,214,693,693,693,693,693,693,693,214,756,756,756,756,756,214,848,848,848,848,214,941,941,214,988,214,214,214,214,214,214,214,214,214,214,28,1082,667,667,667,667,667,667,667,667,225,704,704,704,704,704,704,225,767,767,767,767,767,225,859,859,859,225,951,951,225,225,225,225,225,225,225,225,225,225,28,722,722,722,722,722,722,243,785,785,785,785,243,876,876,876,243,963,243,243,243,243,243,243,243,243,243,243,28,810,810,810,810,269,896,896,269,973,269,269,269,269,269,269,269,269,269,28,916,916,305,305,305,305,305,305,305,305,305,305,28,352,352,352,352,352,352,352,352,28,411,411,411,411,411,411,411,28,478,478,478,478,478,28,541,541,541,541,28,589,589,28,613,28,28,28,28,28,28,28,28,28,28,28,28,8,1005,1005,1005,1005,1005,1005,626,1015,1015,1015,1015,626,1044,1044,1044,626,1098,626,626,626,626,626,626,626,626,211,1023,1023,1023,1023,634,1052,1052,634,1106,634,634,634,634,634,634,634,634,211,1070,1070,653,653,653,653,653,653,653,653,211,690,690,690,690,690,690,690,211,753,753,753,753,753,211,845,845,845,845,211,938,938,211,986,211,211,211,211,211,211,211,211,211,211,31,1029,1029,1029,640,1058,1058,640,640,640,640,640,640,640,640,217,1076,659,659,659,659,659,659,659,659,217,696,696,696,696,696,696,217,759,759,759,759,759,217,851,851,851,217,944,944,217,217,217,217,217,217,217,217,217,217,31,1085,670,670,670,670,670,670,670,228,707,707,707,707,707,707,228,770,770,770,770,228,862,862,862,228,954,228,228,228,228,228,228,228,228,228,228,31,725,725,725,725,725,246,788,788,788,788,246,879,879,246,966,246,246,246,246,246,246,246,246,246,31,813,813,813,272,899,899,272,272,272,272,272,272,272,272,272,272,31,919,308,308,308,308,308,308,308,308,308,31,355,355,355,355,355,355,355,355,31,414,414,414,414,414,414,31,481,481,481,481,481,31,544,544,544,31,592,592,31,31,31,31,31,31,31,31,31,31,31,31,8,1033,1033,1033,644,1062,644,644,644,644,644,644,644,644,221,1080,663,663,663,663,663,663,663,221,700,700,700,700,700,700,221,763,763,763,763,221,855,855,855,221,948,221,221,221,221,221,221,221,221,221,221,35,674,674,674,674,674,674,674,232,711,711,711,711,711,232,774,774,774,774,232,866,866,232,958,232,232,232,232,232,232,232,232,232,35,729,729,729,729,729,250,792,792,792,250,883,883,250,250,250,250,250,250,250,250,250,250,35,817,817,817,276,903,276,276,276,276,276,276,276,276,276,35,923,312,312,312,312,312,312,312,312,312,35,359,359,359,359,359,359,359,35,418,418,418,418,418,418,35,485,485,485,485,35,548,548,548,35,596,35,35,35,35,35,35,35,35,35,35,35,35,8,680,680,680,680,680,680,238,717,717,717,717,717,238,780,780,780,238,872,872,238,238,238,238,238,238,238,238,238,238,41,735,735,735,735,256,798,798,798,256,889,256,256,256,256,256,256,256,256,256,41,823,823,282,908,282,282,282,282,282,282,282,282,282,41,318,318,318,318,318,318,318,318,41,365,365,365,365,365,365,365,41,424,424,424,424,424,41,491,491,491,491,41,554,554,41,601,41,41,41,41,41,41,41,41,41,41,41,8,742,742,742,742,263,805,805,263,894,263,263,263,263,263,263,263,263,263,48,830,830,289,289,289,289,289,289,289,289,289,48,325,325,325,325,325,325,325,325,48,372,372,372,372,372,372,48,431,431,431,431,431,48,498,498,498,48,561,561,48,48,48,48,48,48,48,48,48,48,48,48,8,837,298,298,298,298,298,298,298,298,298,57,334,334,334,334,334,334,334,57,381,381,381,381,381,381,57,440,440,440,440,57,507,507,507,57,568,57,57,57,57,57,57,57,57,57,57,57,8,344,344,344,344,344,344,344,67,391,391,391,391,391,67,450,450,450,450,67,516,516,67,574,67,67,67,67,67,67,67,67,67,67,67,8,402,402,402,402,402,78,461,461,461,78,524,524,78,78,78,78,78,78,78,78,78,78,78,8,472,472,472,91,532,91,91,91,91,91,91,91,91,91,91,91,8,539,105,105,105,105,105,105,105,105,105,105,8,120,120,120,120,120,120,120,120,120,8,136,136,136,136,136,136,136,8,154,154,154,154,154,154,8,171,171,171,171,8,185,185,185,8,196,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [1006,1006,1006,1006,1006,627,1016,1016,1016,1016,627,1045,1045,627,1099,627,627,627,627,627,627,627,627,212,1024,1024,1024,635,1053,1053,635,635,635,635,635,635,635,635,212,1071,654,654,654,654,654,654,654,654,212,691,691,691,691,691,691,212,754,754,754,754,754,212,846,846,846,212,939,939,212,212,212,212,212,212,212,212,212,212,32,1030,1030,1030,641,1059,641,641,641,641,641,641,641,641,218,1077,660,660,660,660,660,660,660,218,697,697,697,697,697,697,218,760,760,760,760,218,852,852,852,218,945,218,218,218,218,218,218,218,218,218,218,32,671,671,671,671,671,671,671,229,708,708,708,708,708,229,771,771,771,771,229,863,863,229,955,229,229,229,229,229,229,229,229,229,32,726,726,726,726,726,247,789,789,789,247,880,880,247,247,247,247,247,247,247,247,247,247,32,814,814,814,273,900,273,273,273,273,273,273,273,273,273,32,920,309,309,309,309,309,309,309,309,309,32,356,356,356,356,356,356,356,32,415,415,415,415,415,415,32,482,482,482,482,32,545,545,545,32,593,32,32,32,32,32,32,32,32,32,32,32,32,9,1034,1034,645,1063,645,645,645,645,645,645,645,222,664,664,664,664,664,664,664,222,701,701,701,701,701,222,764,764,764,764,222,856,856,222,949,222,222,222,222,222,222,222,222,222,36,675,675,675,675,675,675,233,712,712,712,712,712,233,775,775,775,233,867,867,233,233,233,233,233,233,233,233,233,233,36,730,730,730,730,251,793,793,793,251,884,251,251,251,251,251,251,251,251,251,36,818,818,277,904,277,277,277,277,277,277,277,277,277,36,313,313,313,313,313,313,313,313,36,360,360,360,360,360,360,360,36,419,419,419,419,419,36,486,486,486,486,36,549,549,36,597,36,36,36,36,36,36,36,36,36,36,36,9,681,681,681,681,681,681,239,718,718,718,718,239,781,781,781,239,873,239,239,239,239,239,239,239,239,239,42,736,736,736,736,257,799,799,257,890,257,257,257,257,257,257,257,257,257,42,824,824,283,283,283,283,283,283,283,283,283,42,319,319,319,319,319,319,319,319,42,366,366,366,366,366,366,42,425,425,425,425,425,42,492,492,492,42,555,555,42,42,42,42,42,42,42,42,42,42,42,42,9,743,743,743,264,806,806,264,264,264,264,264,264,264,264,264,49,831,290,290,290,290,290,290,290,290,290,49,326,326,326,326,326,326,326,49,373,373,373,373,373,373,49,432,432,432,432,49,499,499,499,49,562,49,49,49,49,49,49,49,49,49,49,49,9,838,299,299,299,299,299,299,299,299,58,335,335,335,335,335,335,335,58,382,382,382,382,382,58,441,441,441,441,58,508,508,58,569,58,58,58,58,58,58,58,58,58,58,58,9,345,345,345,345,345,345,68,392,392,392,392,392,68,451,451,451,68,517,517,68,68,68,68,68,68,68,68,68,68,68,9,403,403,403,403,79,462,462,462,79,525,79,79,79,79,79,79,79,79,79,79,79,9,473,473,92,533,92,92,92,92,92,92,92,92,92,92,9,106,106,106,106,106,106,106,106,106,106,9,121,121,121,121,121,121,121,121,9,137,137,137,137,137,137,137,9,155,155,155,155,155,9,172,172,172,172,9,186,186,9,197,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [1035,1035,646,646,646,646,646,646,646,646,223,665,665,665,665,665,665,223,702,702,702,702,702,223,765,765,765,223,857,857,223,223,223,223,223,223,223,223,223,223,37,676,676,676,676,676,676,234,713,713,713,713,234,776,776,776,234,868,234,234,234,234,234,234,234,234,234,37,731,731,731,731,252,794,794,252,885,252,252,252,252,252,252,252,252,252,37,819,819,278,278,278,278,278,278,278,278,278,37,314,314,314,314,314,314,314,314,37,361,361,361,361,361,361,37,420,420,420,420,420,37,487,487,487,37,550,550,37,37,37,37,37,37,37,37,37,37,37,37,10,682,682,682,682,682,240,719,719,719,719,240,782,782,240,874,240,240,240,240,240,240,240,240,240,43,737,737,737,258,800,800,258,258,258,258,258,258,258,258,258,43,825,284,284,284,284,284,284,284,284,284,43,320,320,320,320,320,320,320,43,367,367,367,367,367,367,43,426,426,426,426,43,493,493,493,43,556,43,43,43,43,43,43,43,43,43,43,43,10,744,744,744,265,807,265,265,265,265,265,265,265,265,265,50,832,291,291,291,291,291,291,291,291,50,327,327,327,327,327,327,327,50,374,374,374,374,374,50,433,433,433,433,50,500,500,50,563,50,50,50,50,50,50,50,50,50,50,50,10,300,300,300,300,300,300,300,300,59,336,336,336,336,336,336,59,383,383,383,383,383,59,442,442,442,59,509,509,59,59,59,59,59,59,59,59,59,59,59,10,346,346,346,346,346,346,69,393,393,393,393,69,452,452,452,69,518,69,69,69,69,69,69,69,69,69,69,69,10,404,404,404,404,80,463,463,80,526,80,80,80,80,80,80,80,80,80,80,10,474,474,93,93,93,93,93,93,93,93,93,93,93,10,107,107,107,107,107,107,107,107,107,10,122,122,122,122,122,122,122,122,10,138,138,138,138,138,138,10,156,156,156,156,156,10,173,173,173,10,187,187,10,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [683,683,683,683,683,241,720,720,720,241,783,783,241,241,241,241,241,241,241,241,241,44,738,738,738,259,801,259,259,259,259,259,259,259,259,259,44,826,285,285,285,285,285,285,285,285,44,321,321,321,321,321,321,321,44,368,368,368,368,368,44,427,427,427,427,44,494,494,44,557,44,44,44,44,44,44,44,44,44,44,44,11,745,745,266,808,266,266,266,266,266,266,266,266,51,292,292,292,292,292,292,292,292,51,328,328,328,328,328,328,51,375,375,375,375,375,51,434,434,434,51,501,501,51,51,51,51,51,51,51,51,51,51,51,11,301,301,301,301,301,301,301,60,337,337,337,337,337,337,60,384,384,384,384,60,443,443,443,60,510,60,60,60,60,60,60,60,60,60,60,60,11,347,347,347,347,347,70,394,394,394,394,70,453,453,70,519,70,70,70,70,70,70,70,70,70,70,11,405,405,405,81,464,464,81,81,81,81,81,81,81,81,81,81,81,11,475,94,94,94,94,94,94,94,94,94,94,11,108,108,108,108,108,108,108,108,108,11,123,123,123,123,123,123,123,11,139,139,139,139,139,139,11,157,157,157,157,11,174,174,174,11,188,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [746,746,267,267,267,267,267,267,267,267,267,52,293,293,293,293,293,293,293,52,329,329,329,329,329,329,52,376,376,376,376,52,435,435,435,52,502,52,52,52,52,52,52,52,52,52,52,52,12,302,302,302,302,302,302,302,61,338,338,338,338,338,61,385,385,385,385,61,444,444,61,511,61,61,61,61,61,61,61,61,61,61,12,348,348,348,348,348,71,395,395,395,71,454,454,71,71,71,71,71,71,71,71,71,71,71,12,406,406,406,82,465,82,82,82,82,82,82,82,82,82,82,12,476,95,95,95,95,95,95,95,95,95,95,12,109,109,109,109,109,109,109,109,12,124,124,124,124,124,124,124,12,140,140,140,140,140,12,158,158,158,158,12,175,175,12,189,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [303,303,303,303,303,303,62,339,339,339,339,339,62,386,386,386,62,445,445,62,62,62,62,62,62,62,62,62,62,62,13,349,349,349,349,72,396,396,396,72,455,72,72,72,72,72,72,72,72,72,72,13,407,407,83,466,83,83,83,83,83,83,83,83,83,83,13,96,96,96,96,96,96,96,96,96,13,110,110,110,110,110,110,110,110,13,125,125,125,125,125,125,13,141,141,141,141,141,13,159,159,159,13,176,176,13,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [350,350,350,350,73,397,397,73,456,73,73,73,73,73,73,73,73,73,73,14,408,408,84,84,84,84,84,84,84,84,84,84,14,97,97,97,97,97,97,97,97,97,14,111,111,111,111,111,111,111,14,126,126,126,126,126,126,14,142,142,142,142,14,160,160,160,14,177,14,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [409,85,85,85,85,85,85,85,85,85,85,15,98,98,98,98,98,98,98,98,15,112,112,112,112,112,112,112,15,127,127,127,127,127,15,143,143,143,143,15,161,161,15,178,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [99,99,99,99,99,99,99,99,16,113,113,113,113,113,113,16,128,128,128,128,128,16,144,144,144,16,162,162,16,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [114,114,114,114,114,114,17,129,129,129,129,17,145,145,145,17,163,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [130,130,130,130,18,146,146,18,164,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [147,147,19,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [20,20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,23,0]
  | 26 => [24,24,24,24,24,0]
  | 27 => [25,25,25,0]
  | 28 => [26,26,0]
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
  | 43 => [0]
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
  | 84 => []
  | 85 => []
  | 86 => [0]
  | _ => []


end ToroidalSide86Irreducible
end

section
namespace ToroidalSide86Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 8).all (fun j=> if 8*b+j < gateCount then gateOK gateData coeffId (8*b+j) else true)


end ToroidalSide86Irreducible
end

section
namespace ToroidalSide86Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
end ToroidalSide86Irreducible
end

section
namespace ToroidalSide86Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel
end ToroidalSide86Irreducible
end

section
namespace ToroidalSide86Irreducible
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
end ToroidalSide86Irreducible
end

section
namespace ToroidalSide86Irreducible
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
end ToroidalSide86Irreducible
end

section
namespace ToroidalSide86Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock89 : gateBlock 89=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock90 : gateBlock 90=true := by decide +kernel
end ToroidalSide86Irreducible
end

section
namespace ToroidalSide86Irreducible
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
end ToroidalSide86Irreducible
end

section
namespace ToroidalSide86Irreducible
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

private theorem gateBlocks_27_36 (b : ℕ) (low : 27 ≤ b) (high : b < 36) : gateBlock b=true := by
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

private theorem gateBlocks_18_36 (b : ℕ) (low : 18 ≤ b) (high : b < 36) : gateBlock b=true := by
  by_cases bound : b < 27
  · exact gateBlocks_18_27 b low bound
  · exact gateBlocks_27_36 b (by omega) high

private theorem gateBlocks_0_36 (b : ℕ) (low : 0 ≤ b) (high : b < 36) : gateBlock b=true := by
  by_cases bound : b < 18
  · exact gateBlocks_0_18 b low bound
  · exact gateBlocks_18_36 b (by omega) high

private theorem gateBlocks_36_45 (b : ℕ) (low : 36 ≤ b) (high : b < 45) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock36
  · exact gateBlock37
  · exact gateBlock38
  · exact gateBlock39
  · exact gateBlock40
  · exact gateBlock41
  · exact gateBlock42
  · exact gateBlock43
  · exact gateBlock44

private theorem gateBlocks_45_54 (b : ℕ) (low : 45 ≤ b) (high : b < 54) : gateBlock b=true := by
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

private theorem gateBlocks_36_54 (b : ℕ) (low : 36 ≤ b) (high : b < 54) : gateBlock b=true := by
  by_cases bound : b < 45
  · exact gateBlocks_36_45 b low bound
  · exact gateBlocks_45_54 b (by omega) high

private theorem gateBlocks_54_63 (b : ℕ) (low : 54 ≤ b) (high : b < 63) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock54
  · exact gateBlock55
  · exact gateBlock56
  · exact gateBlock57
  · exact gateBlock58
  · exact gateBlock59
  · exact gateBlock60
  · exact gateBlock61
  · exact gateBlock62

private theorem gateBlocks_63_72 (b : ℕ) (low : 63 ≤ b) (high : b < 72) : gateBlock b=true := by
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

private theorem gateBlocks_54_72 (b : ℕ) (low : 54 ≤ b) (high : b < 72) : gateBlock b=true := by
  by_cases bound : b < 63
  · exact gateBlocks_54_63 b low bound
  · exact gateBlocks_63_72 b (by omega) high

private theorem gateBlocks_36_72 (b : ℕ) (low : 36 ≤ b) (high : b < 72) : gateBlock b=true := by
  by_cases bound : b < 54
  · exact gateBlocks_36_54 b low bound
  · exact gateBlocks_54_72 b (by omega) high

private theorem gateBlocks_0_72 (b : ℕ) (low : 0 ≤ b) (high : b < 72) : gateBlock b=true := by
  by_cases bound : b < 36
  · exact gateBlocks_0_36 b low bound
  · exact gateBlocks_36_72 b (by omega) high

private theorem gateBlocks_72_81 (b : ℕ) (low : 72 ≤ b) (high : b < 81) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock72
  · exact gateBlock73
  · exact gateBlock74
  · exact gateBlock75
  · exact gateBlock76
  · exact gateBlock77
  · exact gateBlock78
  · exact gateBlock79
  · exact gateBlock80

private theorem gateBlocks_81_90 (b : ℕ) (low : 81 ≤ b) (high : b < 90) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock81
  · exact gateBlock82
  · exact gateBlock83
  · exact gateBlock84
  · exact gateBlock85
  · exact gateBlock86
  · exact gateBlock87
  · exact gateBlock88
  · exact gateBlock89

private theorem gateBlocks_72_90 (b : ℕ) (low : 72 ≤ b) (high : b < 90) : gateBlock b=true := by
  by_cases bound : b < 81
  · exact gateBlocks_72_81 b low bound
  · exact gateBlocks_81_90 b (by omega) high

private theorem gateBlocks_90_99 (b : ℕ) (low : 90 ≤ b) (high : b < 99) : gateBlock b=true := by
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

private theorem gateBlocks_99_108 (b : ℕ) (low : 99 ≤ b) (high : b < 108) : gateBlock b=true := by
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

private theorem gateBlocks_90_108 (b : ℕ) (low : 90 ≤ b) (high : b < 108) : gateBlock b=true := by
  by_cases bound : b < 99
  · exact gateBlocks_90_99 b low bound
  · exact gateBlocks_99_108 b (by omega) high

private theorem gateBlocks_72_108 (b : ℕ) (low : 72 ≤ b) (high : b < 108) : gateBlock b=true := by
  by_cases bound : b < 90
  · exact gateBlocks_72_90 b low bound
  · exact gateBlocks_90_108 b (by omega) high

private theorem gateBlocks_108_117 (b : ℕ) (low : 108 ≤ b) (high : b < 117) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock108
  · exact gateBlock109
  · exact gateBlock110
  · exact gateBlock111
  · exact gateBlock112
  · exact gateBlock113
  · exact gateBlock114
  · exact gateBlock115
  · exact gateBlock116

private theorem gateBlocks_117_126 (b : ℕ) (low : 117 ≤ b) (high : b < 126) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock117
  · exact gateBlock118
  · exact gateBlock119
  · exact gateBlock120
  · exact gateBlock121
  · exact gateBlock122
  · exact gateBlock123
  · exact gateBlock124
  · exact gateBlock125

private theorem gateBlocks_108_126 (b : ℕ) (low : 108 ≤ b) (high : b < 126) : gateBlock b=true := by
  by_cases bound : b < 117
  · exact gateBlocks_108_117 b low bound
  · exact gateBlocks_117_126 b (by omega) high

private theorem gateBlocks_126_135 (b : ℕ) (low : 126 ≤ b) (high : b < 135) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock126
  · exact gateBlock127
  · exact gateBlock128
  · exact gateBlock129
  · exact gateBlock130
  · exact gateBlock131
  · exact gateBlock132
  · exact gateBlock133
  · exact gateBlock134

private theorem gateBlocks_135_144 (b : ℕ) (low : 135 ≤ b) (high : b < 144) : gateBlock b=true := by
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

private theorem gateBlocks_126_144 (b : ℕ) (low : 126 ≤ b) (high : b < 144) : gateBlock b=true := by
  by_cases bound : b < 135
  · exact gateBlocks_126_135 b low bound
  · exact gateBlocks_135_144 b (by omega) high

private theorem gateBlocks_108_144 (b : ℕ) (low : 108 ≤ b) (high : b < 144) : gateBlock b=true := by
  by_cases bound : b < 126
  · exact gateBlocks_108_126 b low bound
  · exact gateBlocks_126_144 b (by omega) high

private theorem gateBlocks_72_144 (b : ℕ) (low : 72 ≤ b) (high : b < 144) : gateBlock b=true := by
  by_cases bound : b < 108
  · exact gateBlocks_72_108 b low bound
  · exact gateBlocks_108_144 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 144) : gateBlock b=true := by
  by_cases bound : b < 72
  · exact gateBlocks_0_72 b low bound
  · exact gateBlocks_72_144 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 1146:=hi
  have group:=gateBlocks (i/8) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%8) (List.mem_range.mpr (by omega))
  rw [show 8*(i/8)+i%8=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide86Irreducible
end

section
namespace ToroidalSide86Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 86 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 43 2 0 86

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 86 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 86 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=86) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 86 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 43 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide86Irreducible
end

section
namespace ToroidalSide86Irreducible
open ToroidalSide86Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 86)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=86 ∧ b*a/86 < width (gateData id).cap 0 0)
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
  (enum 42 b b (86-b)).map (b::·)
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

private theorem byFirst_23_33 (b : ℕ) (low : 23 ≤ b) (high : b < 33) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_33_44 (b : ℕ) (low : 33 ≤ b) (high : b < 44) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first43

private theorem byFirst_23_44 (b : ℕ) (low : 23 ≤ b) (high : b < 44) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 33
  · exact byFirst_23_33 b low bound
  · exact byFirst_33_44 b (by omega) high

private theorem byFirst_2_44 (b : ℕ) (low : 2 ≤ b) (high : b < 44) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 23
  · exact byFirst_2_23 b low bound
  · exact byFirst_23_44 b (by omega) high

private theorem byFirst_44_54 (b : ℕ) (low : 44 ≤ b) (high : b < 54) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first44
  · exact first45
  · exact first46
  · exact first47
  · exact first48
  · exact first49
  · exact first50
  · exact first51
  · exact first52
  · exact first53

private theorem byFirst_54_65 (b : ℕ) (low : 54 ≤ b) (high : b < 65) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first64

private theorem byFirst_44_65 (b : ℕ) (low : 44 ≤ b) (high : b < 65) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 54
  · exact byFirst_44_54 b low bound
  · exact byFirst_54_65 b (by omega) high

private theorem byFirst_65_76 (b : ℕ) (low : 65 ≤ b) (high : b < 76) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first65
  · exact first66
  · exact first67
  · exact first68
  · exact first69
  · exact first70
  · exact first71
  · exact first72
  · exact first73
  · exact first74
  · exact first75

private theorem byFirst_76_87 (b : ℕ) (low : 76 ≤ b) (high : b < 87) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first76
  · exact first77
  · exact first78
  · exact first79
  · exact first80
  · exact first81
  · exact first82
  · exact first83
  · exact first84
  · exact first85
  · exact first86

private theorem byFirst_65_87 (b : ℕ) (low : 65 ≤ b) (high : b < 87) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 76
  · exact byFirst_65_76 b low bound
  · exact byFirst_76_87 b (by omega) high

private theorem byFirst_44_87 (b : ℕ) (low : 44 ≤ b) (high : b < 87) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 65
  · exact byFirst_44_65 b low bound
  · exact byFirst_65_87 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 87) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 44
  · exact byFirst_2_44 b low bound
  · exact byFirst_44_87 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [86,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  unfold rootOK at h
  generalize s.reverse = w at h ⊢
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 86 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=86 ∧
      b*a/86 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide86Irreducible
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
namespace ToroidalSide86Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 86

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

end ToroidalSide86Strong
end

section
namespace ToroidalSide86Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 86 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [86,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[86,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [86,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide86Strong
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
namespace ToroidalSide86Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide86Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→86 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 86 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [86,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=86)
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
  change c.sum=86 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 86 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=86)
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

end ToroidalSide86Irreducible
end

section
namespace ToroidalSide86Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide86Strong
theorem shape86 (A : K→Finset K) (mass : (∑i,(A i).card)=86)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide86Irreducible
end
end ToroidalR8Vertical86

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  ToroidalR8Vertical86.ToroidalSide86Irreducible.shape86
