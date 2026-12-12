import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 81 by 81 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Nine columns of size nine admit a disjoint pair of translates by counting differences.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical81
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
namespace ToroidalSide81Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (81*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 81+15 ∧ 3*(3*t+4*q) ≤ 81+8 ∧ 3*p+2*(3*t+4*q) ≤ 81+1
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

end ToroidalSide81Strong
end

section
namespace ToroidalSide81Irreducible
open ToroidalSide81Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 64 then 1 else if word < 1152921504606846976 then 10 else 70

def width (word t q : ℕ) : ℕ :=
  if t < 10 ∧ t+10*q < spanCells word then (word >>> (6*(t+10*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=81-r-2*p-3*t-4*q
  [81-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=81-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 81 ∧ (q=0 ∨ bound < 81*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 81*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 81*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((81*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(81*(e:ℤ)-a*x)+(b:ℤ)*(81*f-a*y)+(c:ℤ)*(81*g-a*p)+(d:ℤ)*(81*k-a*t)+(u:ℤ)*(81*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=81-(a+rest.sum)-2*p-3*t-4*q
  let x:=81-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 81 ∧ (q=0 ∨ bound < 81*u) := of_decide_eq_true ok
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
  have sc : 81*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((81*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 81*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 81*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [81-a,a,0,0,0]) : Wins (a::rest) [81,0,0,0,0] := by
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
  change Wins rest [81-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=81)
    (later : ∀ f : ℕ, f ≤ b*a/81 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [81,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 81-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 81*f ≤ b*a := by
    change score 4 b [81-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((81*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [81-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [81-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [81] [81,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,81,0,0,0] = true)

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
end ToroidalSide81Irreducible

end

section
namespace ToroidalSide81Irreducible
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,1,2,0),(1,2,1,0),(1,1,1,9),(1,1,1,10),(1,1,1,5),(1,2,3,0),(1,1,1,8),(1,1,1,11),(1,1,1,7),(1,1,1,6),(1,2,2,0),(1,1,1,12),(1,1,1,13),(1,1,6,0),(1,1,1,4),(1,2,0,0),(1,1,1,14),(1,2,1,9),(1,2,1,11),(1,1,7,0),(1,2,1,10),(1,2,1,8),(1,2,1,7),(1,2,1,6),(1,2,1,5),(1,2,1,12),(1,1,1,15),(1,1,1,16),(1,1,2,9),(1,3,2,0),(1,2,2,10),(1,2,1,13),(1,1,1,17),(1,1,2,11),(1,1,1,18),(1,2,2,8),(1,1,5,0),(1,1,2,8),(1,1,2,10),(1,2,2,9),(1,3,2,8),(1,2,3,10),(1,1,2,7),(1,1,1,19),(1,2,6,0),(1,3,2,10),(1,1,2,6),(1,2,2,11),(1,1,2,12),(1,3,2,9),(1,1,8,0),(1,2,1,14),(1,2,3,9),(1,2,1,4),(1,3,2,5),(1,1,2,5),(1,2,7,0),(1,2,3,11),(1,2,3,8),(1,3,2,12),(1,3,2,15),(1,3,2,11),(1,3,2,6),(1,2,3,12),(1,1,1,22),(1,3,2,13),(1,3,2,7),(1,2,1,15),(1,1,1,23),(1,1,1,20),(1,1,2,13),(1,2,3,13),(1,2,2,7),(1,3,3,9),(1,3,3,6),(1,3,0,0),(1,2,5,0),(1,2,2,12),(1,2,2,14),(1,1,1,21),(1,2,2,6),(1,1,0,4),(1,2,3,5),(1,1,4,0),(1,3,5,0),(2,3,0,0),(1,2,3,14),(1,2,1,16),(1,3,2,17),(1,1,1,29),(1,3,2,14),(1,1,0,8),(1,3,3,12),(1,2,3,7),(1,2,3,6),(1,2,4,0),(1,1,9,0),(3,4,18,0),(3,4,15,0),(2,3,10,0),(232,180,667,0),(250,303,985,0),(275,355,1077,0),(162,1,648,0),(296,435,1161,0),(257,289,1028,0),(192,268,776,0),(253,271,678,0),(288,405,786,0),(60,1,378,0),(217,149,826,0),(221,288,804,0),(426,569,1504,0),(90,187,433,0),(216,282,906,0),(503,827,1638,0),(54,1,216,0),(123,222,476,0),(111,201,393,0),(243,243,648,0),(92,98,344,0),(43,78,159,0),(21,27,79,0),(189,243,540,0),(18,27,54,0),(134,142,394,0),(36,54,96,0),(138,184,385,0),(147,166,352,0),(188,235,1,0),(217,359,793,0),(258,316,1,0),(263,391,782,0),(344,449,851,0),(199,1,439,0),(432,510,981,0),(320,436,814,0),(391,493,857,0),(188,241,482,0),(792,1016,1542,0),(36,45,1,0),(60,66,1,0),(648,810,1,0),(520,625,2060,0),(214,435,1136,0),(460,608,1365,0),(219,239,670,0),(399,495,1,0),(134,169,432,0),(67,67,200,0),(122,168,1,0),(63,81,1,0),(180,234,126,0),(88,176,99,0),(13068,17424,66,148501),(13596,19404,3828,150481),(606,660,1914,0),(298,423,909,0),(402,387,1191,0),(162,216,1,0),(109,163,273,0),(193,321,1,0),(849,1159,1675,0),(883,1306,2108,0),(424,636,1034,0),(18693,25862,67,183849),(558,816,384,0),(486,648,810,0),(31423,44890,67,317983),(14606,22646,67,153833),(11236,16854,53,142465),(1484,1643,4611,19293),(16549,22244,67,169779),(41607,58625,10653,418349),(51054,69144,84018,523405),(8268,11978,53,105365),(147,186,189,0),(328,478,304,0),(10117,16549,67,110685),(42076,58491,17755,426791),(29011,52595,40535,305789),(14045,16854,53,178081),(541,656,355,0),(1061,1577,1003,0),(11792,17420,67,127569),(1,1,0,10),(14874,21038,6901,152895),(18961,31356,17554,199795),(8586,11554,53,111301),(7844,10123,14893,101655),(3922,53,6148,50457),(6324,9656,22848,60113),(567,729,1,0),(1140,1710,2638,0),(253,413,666,0),(23120,32368,68,213045),(395,438,1,0),(192,232,498,0),(243,324,405,0),(32368,46240,68,302329),(486,567,1,0),(650,850,1400,0),(334,468,492,0),(32368,41616,68,300561),(53720,77656,41480,502113),(13600,20400,30600,132601),(15125,24200,55,175176),(7810,6875,23760,90091),(901,1181,1242,0),(468,675,738,0),(16184,20808,68,151165),(58344,82280,31416,544545),(23936,34544,33456,226305),(37604,54128,61676,357137),(16005,23375,55,184471),(4895,8140,14795,58631),(1396,1751,1558,0),(1045,1230,1006,0),(928,1261,1099,0),(1290,2310,1680,0),(12240,18224,68,120225),(1,1,0,9),(48892,68272,39168,461449),(64260,93908,59296,602889),(45424,78608,70448,445537),(18292,33388,30124,178569),(18150,24200,55,210211),(17270,22880,33165,200916),(135,162,1,0),(136,176,192,0),(96,126,252,0),(41,61,122,0),(40,59,99,0),(7935,11109,69,66517),(4416,6348,14697,38365),(4071,6210,14352,37261),(127,161,179,0),(226,298,483,0),(64,96,156,0),(5727,7245,69,47197),(111,131,1,0),(67,85,103,0),(268,343,494,0),(3174,4761,6348,27877),(99,123,129,0),(87,113,162,0),(253,396,491,0),(104,154,181,0),(11109,14283,69,94393),(15801,22425,12006,134965),(3174,4761,6348,28153),(4968,7452,9591,43885),(6555,9729,12903,57961),(324,423,534,0),(51,81,99,0),(11109,14283,69,94945),(9315,11868,10143,78661),(11592,17388,16698,101569),(17319,27531,29394,153733),(4047,6384,57,42637),(300,390,278,0),(128,197,165,0),(9591,11316,69,81697),(11109,14283,69,95497),(14283,19044,14283,122545),(6348,9936,6279,55753),(10143,16146,15594,90253),(10074,17664,16767,90529),(7038,14076,11523,62653),(5130,6270,57,52441),(567,729,1215,0),(129,181,326,0),(529,904,1314,0),(722,1083,1778,0),(2660,3920,70,20791),(162,189,1,0),(488,644,638,0),(24500,34300,70,190191),(332,350,1,0),(405,486,810,0),(649,851,1054,0),(214,259,394,0),(29400,34300,70,220991),(37660,56140,20580,295681),(24500,34300,49000,195581),(173,214,322,0),(262,337,562,0),(1097,1389,2068,0),(11340,19460,70,97791),(12950,17430,9450,100101),(16992,23718,59,155761),(109,132,147,0),(279,407,558,0),(682,959,1244,0),(21300,27548,71,147681),(12922,22436,30246,97981),(5183,71,7881,36211),(283,411,566,0),(692,984,1303,0),(9159,11857,71,63901),(19525,22720,22010,131351),(45,54,90,0),(36,45,72,0),(59,76,118,0),(47,79,79,0),(5184,6984,10368,33553),(1656,2304,3024,10729),(63,117,1,0),(149,263,1,0),(767,1103,1067,0),(2121,4967,1236,0),(32,37,1,0),(232,547,108,0),(606,673,1,0),(899,1286,1470,0),(2103,5433,1281,0),(797,1010,153,0),(305,508,79,0),(349,522,285,0),(149,187,148,0),(2379,3609,1547,0),(1435,3401,1067,0),(565,2145,392,0),(38025,63375,65,539761),(27105,41405,65,372321),(4095,7085,585,56161),(1,2,2,15),(1,1,1,26),(249,309,306,0),(719,1087,397,0),(409,959,195,0),(209,457,141,0),(403,1127,356,0),(13068,20328,66,169621),(4884,6798,66,60721),(8712,14586,5148,111541),(13266,25080,11154,171271),(17160,39996,11220,222091),(7062,20526,4422,90091),(1,2,2,13),(3696,66,7986,47851),(499,613,152,0),(765,1120,377,0),(2188,3437,1220,0),(611,1920,625,0),(573,1410,470,0),(467,1697,793,0),(278,1477,527,0),(20971,33969,67,256075),(28676,35443,67,317983),(18894,28341,2747,215741),(33835,62243,16281,399589),(23785,77385,20435,295471),(25527,68273,16616,303913),(39999,130784,43416,478381),(1857,2325,899,0),(810,1171,607,0),(891,1542,594,0),(687,1759,559,0),(1701,6237,2673,0),(41616,55488,68,440233),(15504,17272,68,152933),(41616,46240,68,403105),(36992,48484,28560,378353),(20128,25908,3740,199785),(48892,78404,36176,518909),(124848,235824,97104,1347217),(40052,113016,36992,457913),(27744,67048,18496,303213),(3654,12054,42,72151),(1,1,1,24),(657,807,523,0),(589,617,234,0),(503,711,272,0),(348,450,234,0),(82,247,57,0),(108,243,90,0),(187,959,411,0),(469,1505,645,0),(81,405,135,0),(2829,4140,1449,27325),(5520,6693,1104,49129),(13869,19596,10971,130549),(13041,16767,8418,117301),(20493,34983,11592,196237),(27186,91149,22149,281245),(6141,23046,11523,65965),(6279,69,12903,63757),(1140,1767,57,13453),(1,3,2,18),(225,945,2475,4561),(1,1,1,28),(1104,1494,714,0),(486,567,486,0),(456,744,342,0),(1503,5010,1884,0),(1547,4641,1917,0),(243,1215,405,0),(541,2426,820,0),(243,1,810,0),(51310,66780,35490,427351),(98490,114660,49980,776161),(123060,187040,76860,1045661),(45430,83930,33880,398091),(55300,152600,60340,523601),(7980,27440,13720,78541),(21420,126560,42840,211751),(10266,12744,59,101245),(27848,34810,59,271283),(26727,41241,31624,277124),(32273,114283,57171,371306),(1,3,2,16),(1776,6384,3552,25389),(1,3,3,14),(3552,48,12192,48621),(2405,8991,37,44826),(382,468,309,0),(286,413,257,0),(1281,3269,1422,0),(178,692,227,0),(198,859,273,0),(35287,40683,20377,254181),(93436,123114,50552,685861),(35855,60634,22152,276191),(104796,268167,81934,874721),(11289,32518,16259,95851),(17253,51759,26554,151231),(4047,20803,7597,35501),(11712,12749,61,98211),(19154,22814,61,162261),(29829,40016,26352,262301),(16714,22997,26535,148231),(7320,22082,7137,71981),(2684,13847,8113,30551),(3927,11526,3927,45951),(17748,70686,24531,209131),(1271,4756,2542,18901),(2542,9266,9266,36941),(3813,41,18901,56611),(144,162,108,0),(147,327,147,0),(10,57,14,0),(55,216,96,0),(21,80,26,0),(25,221,75,0),(12960,14112,6624,80353),(5328,7632,3672,35353),(8640,15840,6336,59761),(2016,5904,2952,15985),(4824,22968,9720,40177),(3591,4473,4032,26839),(5796,7812,5733,43723),(2961,5166,2961,23563),(2079,5229,3339,18271),(1764,6615,5796,17371),(2331,9072,6615,22933),(1260,9702,5670,14167),(810,2808,1080,8020),(2538,9504,3078,26065),(216,1836,918,2809),(702,54,2484,7336),(675,2025,675,7966),(360,2250,360,4663),(540,45,2160,6373),(810,2565,4140,10288),(108,432,36,1621),(108,576,576,1648),(108,36,864,1675),(705,930,588,0),(543,855,362,0),(187,783,261,0),(175,759,253,0),(167,518,171,0),(335,1233,411,0),(147,1299,433,0),(46574,55845,31755,259881),(45114,70299,28251,262801),(10585,26207,14235,71833),(22776,114537,38033,164105),(10074,41245,16279,72417),(2993,73,13213,26345),(24505,27560,28990,153401),(49725,70980,58175,329161),(3055,9620,4810,23921),(4160,20995,29445,47369),(4810,31915,18265,46801),(7182,8721,57,51985),(9975,15105,5985,75241),(2337,13965,8151,23257),(2109,13509,7809,22801),(6099,69939,23313,63841),(2940,13181,7791,30601),(6860,26117,14063,69809),(2009,49,6321,18841),(2058,6811,10241,21585),(441,8967,4361,8233),(539,49,2989,5913),(2706,7585,15129,30201),(4920,22017,18491,58737),(1353,41,7749,15433),(1394,8733,10537,18057),(165,1221,33,2393),(825,33,12177,12153),(688,817,611,0),(354,570,309,0),(173,684,228,0),(87,262,110,0),(57,187,75,0),(53,558,186,0),(138,1056,375,0),(72372,86580,43068,341881),(7696,50690,21312,56463),(15614,57646,32708,101529),(33078,111962,45806,200985),(148,74,592,1093),(2886,33744,16872,27973),(36448,43550,48039,198388),(12261,19966,17554,72227),(14807,35175,28140,97084),(15410,79864,43684,109789),(5695,33835,17286,44087),(15678,96748,48374,129445),(134,67,2412,2395),(737,24656,24656,23920),(18360,22140,2340,107941),(13380,15660,13380,78121),(9720,21780,7620,64681),(240,8040,4020,5041),(5100,32880,16440,45361),(1560,9480,4740,14281),(7440,67500,22500,60061),(6180,64980,21660,58801),(10441,14257,53,71233),(1378,10335,8957,14470),(11289,51410,36782,99058),(2067,53,8586,17095),(848,13038,5671,9647),(598,46,2622,5167),(4002,18400,22586,37689),(736,5658,5658,8373),(230,46,2944,2920),(1248,6318,39,12573),(2223,12051,39,24046),(1248,39,12870,12839),(195,3978,3978,3004),(109,283,92,0),(57,357,119,0),(51,345,115,0),(15,111,37,0),(10875,10875,5250,42601),(13800,13650,8925,53851),(15750,15750,10125,61201),(4125,10425,5100,20401),(75,2925,2025,1801),(975,8925,4950,7951),(10350,13248,8832,46093),(2415,11040,3864,13387),(3105,14835,6831,19045),(2829,12420,7038,18079),(621,69,6417,6391),(483,6831,6417,6349),(345,7383,7383,7039),(1,1,0,5),(3339,4284,3339,16255),(1890,6867,3906,11845),(1764,7623,3150,11719),(2961,21357,7119,18397),(2583,20601,6867,18019),(315,5733,1323,3529),(4788,5358,57,24853),(2280,3420,627,12427),(2565,10944,6441,16759),(1197,4902,3534,8209),(741,5358,2337,6271),(855,57,2736,5383),(741,6441,3591,5701),(627,6213,3420,5587),(765,51,2550,5011),(1377,3162,7293,9703),(663,3162,3162,4999),(612,2499,2601,4591),(561,51,4743,4711),(459,5151,4845,4693),(585,2160,45,4243),(180,720,45,1369),(495,1980,45,3895),(450,1890,45,3721),(585,45,4365,4327),(495,4815,4815,4321),(405,4635,4635,4231),(183,948,316,0),(56,369,151,0),(153,726,242,0),(138,759,276,0),(65,321,107,0),(3876,29032,14516,21281),(1748,14136,7068,10641),(3116,27512,13756,21281),(2556,71,16756,16721),(2201,21016,21016,18816),(10428,59598,19866,49171),(9438,57618,19206,48181),(8448,55638,18546,47191),(122,7137,1464,1526),(2501,17751,10126,15251),(2296,56,13216,13176),(224,3976,2632,1961),(65,435,145,0),(183,795,265,0),(171,609,203,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x28c00000000020b34f0000000092cd3d100000028c39049400024b34f4535570092cd3d14d55d928c39049459869c,0x0,0⟩,
  ⟨[3],0x13,0x0,0⟩,
  ⟨[4],0x10620a30e412516,0x98e6298400000000000000000000000000000000000000000000000000000000000c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x8418800000000314724b00000010620a3500000851c92ce45300418828c3d251618828c3904d55d9,0x9825f0000000000000000000000000000000000000000000000000000000000001304c1306000000000000000000000000000000000000000000000000000000000681a0681a01806000000000000000000000000000000000000000000000000000641906419018060180b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025e974540000000000000000000000000000000000000000000000000000000000400e0380e439000000000000000000000000000000000000000000000000000001a0681a06839018060000000000000000000000000000000000000000000000001a0681a0681a0180601806000000000000000000000000000000000000000000006018060180601806018060180600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009725b9683900000000000000000000000000000000000000000000000000000000e0380e0380e439000000000000000000000000000000000000000000000000000681a0681a06806018060000000000000000000000000000000000000000000000401014c530681a0180601806000000000000000000000000000000000000001004010018060180601806018060180600000000000000000000000000000004010040100180601806018060180601806018060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000966580000000000000000000000000000000000000000000000000000000000380e03815010000000000000000000000000000000000000000000000000000001a0681a0681a018060000000000000000000000000000000000000000000000001004010040100e406018060000000000000000000000000000000000000000000100401004010018060180601806000000000000000000000000000000000000401004010040100180601806018060180600000000000000000000000000001004010040100401001806018060180601806018060000000000000000000000010040100401004010018060180601806018060180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095e569545400000000000000000000000000000000000000000000000000000000dc370dc370e410000000000000000000000000000000000000000000000000000dc370dc370dc100401000000000000000000000000000000000000000000000004010040100401004010018060000000000000000000000000000000000000000040100401004010040100180601806000000000000000000000000000000000100401004010040100401001806018060180600000000000000000000000000401004010040100401004010018060180601806018060000000000000000000004010040100401004010040100180601806018060180601806000000000000000040100401004010040100401001806018060180601806018060180600000000000000000000000000000000000000000000000000000009525394a51940020000000000000000000000000000000000000000000000000000c0300c0300c030000000000000000000000000000000000000000000000000000c0300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0xc60000000000841c900000000314828d00000010624c3900000c524b34f4530031c92ce41251510828c3d14d55d9,0x24f93a4d00000000000000000000000000000000000000000000000000000009324b92a490280a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009224700000000000000000000000000000000000000000000000000000000000091a4591243000000000000000000000000000000000000000000000000000002a110441105f0280a0000000000000000000000000000000000000000000000001806018060180280a0280a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002429064000000000000000000000000000000000000000000000000000000000023f8fa3d148300000000000000000000000000000000000000000000000000006419064190643002c0b0000000000000000000000000000000000000000000008f018060180601802c0b02c0a00000000000000000000000000000000000000068ec1806018060180600b02c0a0280a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ea398e03000000000000000000000000000000000000000000000000000000008de36100400c0300000000000000000000000000000000000000000000000001906419064190643002c0b00000000000000000000000000000000000000008d41906419064190641902c0b02c0b00000000000000000000000000000000000018060180601a34064190640b02c0b02c0b00000000000000000000000000000001806018060180b02c0b02c0b02c0b02c0b02c0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002338ca310000000000000000000000000000000000000000000000000000000002308be2e130300000000000000000000000000000000000000000000000001a0681a0681a0681a0180600000000000000000000000000000000000000000022d0641906419064190640602c0b00000000000000000000000000000000000000060180601806018060180602c0b02c0b000000000000000000000000000000000060180601806018060180602c0b02c0b02c0b0000000000000000000000000000060180601806018060180602c0b02c0b02c0b02c0b00000000000000000000000060180601806018060180602c0b02c0b02c0b02c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c8ac60000000000000000000000000000000000000000000000000000022a1004010040148060000000000000000000000000000000000000000000000001a0681a0681a068300180600000000000000000000000000000000000000000001a0681a0681a0681a0180601806000000000000000000000000000000000008a40601806018060180601806018060180b0000000000000000000000000000008a00601806018060180601806018060180b02c0b000000000000000000000000089c0601806018060180601806018060180b02c0b02c0b0000000000000000000014c0601806018060180601806018060180b02c0b02c0b02c0b0000000000000000000601806018060180601806018060180b02c0b02c0b02c0b02c0b00000000000000000000000000000000000000000000000000000000000089a25890020000000000000000000000000000000000000000000000000088c1f07c1f07c1f0080000000000000000000000000000000000000000000000000c0300c0300c0300c000000000000000000000000000000000000000000000000000000c0300c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x8400000000004314700000000210620b0000000c520a34f0000841ca30e4120021482cd3d14d50c728c390494598,0x88a210000000000000000000000000000000000000000000000000000000000008821f01004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021e0000000000000000000000000000000000000000000000000000000000000021d8721b00000000000000000000000000000000000000000000000000000000004b12c4b02008000000000000000000000000000000000000000000000000000002f0cc330200801004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086a19000000000000000000000000000000000000000000000000000000000000862170f03c00000000000000000000000000000000000000000000000000000000cc2a0a825020080000000000000000000000000000000000000000000000000005c1705c17020080200800000000000000000000000000000000000000000021605c1705c1705c0802008020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002158503c00000000000000000000000000000000000000000000000000000000021384a110b02c000000000000000000000000000000000000000000000000008402a0a82a0a82c0280a0000000000000000000000000000000000000000000000601806018060180280a0280a000000000000000000000000000000000000020f8381705c1705c1705c0a0280a028080000000000000000000000000000000000b02c0b02c1705c1705c170280a028080200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008360c00000000000000000000000000000000000000000000000000000000000082e0a8242c0000000000000000000000000000000000000000000000000000208110441105f0b02c00000000000000000000000000000000000000000000081c1806018060180600b02c0a00000000000000000000000000000000000000008181806018060180601802c0a0280a0000000000000000000000000000000000002c0b02c0b02c0b02c0b02c0a0280a0280a00000000000000000000000000000002c0b02c0b02c0b02c0b02c0a0280a0280a0280a000000000000000000000000002c0b02c0b02c0b02c0b02c0a0280a0280a0280a0280a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008160400000000000000000000000000000000000000000000000000000000020380a01148300000000000000000000000000000000000000000000000000006419064190643002c0b0000000000000000000000000000000000000000002000641906419064190c00b02c0b00000000000000000000000000000000000000060180606419064190640b02c0b02c0b000000000000000000000000000000000060180602c0b02c0b02c0b02c0b02c0b02c0a0000000000000000000000000000060180602c0b02c0b02c0b02c0b02c0b02c0a0280a00000000000000000000000060180602c0b02c0b02c0b02c0b02c0b02c0a0280a0280a000000000000000000060180602c0b02c0b02c0b02c0b02c0b02c0a0280a0280a0280a000000000000000000000000000000000000000000000000000000000000001ff7f80200000000000000000000000000000000000000000000000000001fd7f1fb07c1f008000000000000000000000000000000000000000000000007e80300c0300c0300c020000000000000000000000000000000000000000000007e40300c0300c0300c030000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x430000000000021060000000010c51c90000000841882cd0000031882ce41200110728c39049408624b390494558,0x1f8000000000000000000000000000000000000000000000000000000000000001f70340d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d9f50000000000000000000000000000000000000000000000000000000000007d1f30140500000000000000000000000000000000000000000000000000000000f43d01405024090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f2000000000000000000000000000000000000000000000000000000000000001f17c1ef0000000000000000000000000000000000000000000000000000000001ee7b42b01004000000000000000000000000000000000000000000000000000003f0bc2f010040100400000000000000000000000000000000000000000000000016058160580401004014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b0360000000000000000000000000000000000000000000000000000000000007adea0d83600000000000000000000000000000000000000000000000000000000cc330cc2702008000000000000000000000000000000000000000000000000000bc2f0cc3302008020040000000000000000000000000000000000000000001e904c1304c1304c08020040100400000000000000000000000000000000000001e804c1304c1304c13020040100401004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e77982700000000000000000000000000000000000000000000000000000007942a0a82a09c2700000000000000000000000000000000000000000000000000094250942509427028080000000000000000000000000000000000000000001e405c1705c1705c1702808020080000000000000000000000000000000000002de305c1705c1705c1705c08020080200800000000000000000000000000000002c0a0280a0280a0280a02827020080200802008000000000000000000000000002c0a0280a0280a0280a0280802008020080200802004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e2000000000000000000000000000000000000000000000000000000000000785e00f02c00000000000000000000000000000000000000000000000000001df0a82a0a84a0b02c0000000000000000000000000000000000000000000007781806018060180b00a0280a00000000000000000000000000000000000000007741806018060180602c0280a0280a0000000000000000000000000000000000002c0b02c0b02c18060180280a0280a0280a00000000000000000000000000000002c0b02c0b02c0a0280a0280a0280a0280a02008000000000000000000000000002c0b02c0b02c0a0280a0280a0280a0280a02008020080000000000000000000002c0b02c0b02c0a0280a0280a0280a0280a0200802008020080000000000000000000000000000000000000000000000000000000000000000077007000000000000000000000000000000000000000000000000000000076dda765d8008000000000000000000000000000000000000000000000000000300c0300c0300c02000000000000000000000000000000000000000000000001d700c0300c0300c03000000000000000000000000000000000000000000000001d600c0300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x20000000000010c500000000008418800000004314724b00000210728c3d10000c624b34f45308520a34f453557,0x7422000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5000000000000000000000000000000000000000000000000000000000000001d40380e0000000000000000000000000000000000000000000000000000000001d30380e0381200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000749d10000000000000000000000000000000000000000000000000000000000007405e02409000000000000000000000000000000000000000000000000000000073c3d02409024090000000000000000000000000000000000000000000000000010c4310c09024090340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce000000000000000000000000000000000000000000000000000000000000001cd0ec3b0000000000000000000000000000000000000000000000000000000001cc72c2001005000000000000000000000000000000000000000000000000000003f0fc3f010050140500000000000000000000000000000000000000000000000016058160580501405014050000000000000000000000000000000000000000000140501405014014050140501409000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007282b000000000000000000000000000000000000000000000000000000000000725c80781e00000000000000000000000000000000000000000000000000001c70bc2f0bc1e020040000000000000000000000000000000000000000000007181304c1304c13020040100400000000000000000000000000000000000000007141304c1304c1304c0401004010040000000000000000000000000000000000a7101304c1304c1304c1301004010040100400000000000000000000000000000a020080200802008020160100401004010040140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c312c270000000000000000000000000000000000000000000000000000000708330cc2509c27000000000000000000000000000000000000000000000001c105c1705c1705c27020080000000000000000000000000000000000000000001c005c1705c1705c27020080200800000000000000000000000000000000000001bf05c1705c1705c1709c0802008020080000000000000000000000000000000000a0280a0280a0281304c0802008020080200400000000000000000000000000000a0280a0280a028080200802008020080200401004000000000000000000000000a0280a0280a02808020080200802008020040100401004000000000000000000000000000000000000000000000000000000000000000006f8070000000000000000000000000000000000000000000000000000000001bd6f1bb03002000000000000000000000000000000000000000000000000006e81f07c1f07c020000000000000000000000000000000000000000000000000000c0300c0300c03008000000000000000000000000000000000000000000001b900c0300c0300c0300c00000000000000000000000000000000000000000000000000000000300c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x100000000000008400000000004314700000000210620a0000010c620a3500000851ca30f4530441c930e412516,0x4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000741d0000000000000000000000000000000000000000000000000000000000000741d0882200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8000000000000000000000000000000000000000000000000000000000000001b70380e0000000000000000000000000000000000000000000000000000000001b60380e0380e000000000000000000000000000000000000000000000000000003e0f80e0380e048120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178410000000000000000000000000000000000000000000000000000000000006d4410240900000000000000000000000000000000000000000000000000000006d03d02409024090000000000000000000000000000000000000000000000000010c4310c09024090240d00000000000000000000000000000000000000000000006c1b06c1b024090240d0340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b000000000000000000000000000000000000000000000000000000000000001b30802800000000000000000000000000000000000000000000000000000006c83f0fc28010050000000000000000000000000000000000000000000000000008020080200100501405000000000000000000000000000000000000000000000058160581605805014050140500000000000000000000000000000000000001b16c0140501405014014050140501409000000000000000000000000000000021af6b81405014050140140501405014090240900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b41e0000000000000000000000000000000000000000000000000000000001ac6ac2b0781e00000000000000000000000000000000000000000000000000001aa0bc2f0a41e020040000000000000000000000000000000000000000000006a41304c1304c13020040100400000000000000000000000000000000000000006a01304c1304c130780401004010040000000000000000000000000000000000a69c1304c1304c1304c1e01004010040100400000000000000000000000000000a0200802008020080205d01004010040100401405000000000000000000000000a0200802008020080200401004010040100401405014050000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000699a50300200000000000000000000000000000000000000000000000000001a407c1f07c02000020000000000000000000000000000000000000000000000000300c0300c030080000000000000000000000000000000000000000000000068c0300c0300c0300c020000000000000000000000000000000000000000000006880300c0300c0300c030000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x430000000000021060000000010c51c90000000841892ce0000841892ce4120441892ce412516,0x5100000000000000000000000000000000000000000000000000000000000000051144420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000701c0000000000000000000000000000000000000000000000000000000000000701c0741d00000000000000000000000000000000000000000000000000000006841c0741d074220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00000000000000000000000000000000000000000000000000000000000000019f0340d00000000000000000000000000000000000000000000000000000000019e0340d0380e000000000000000000000000000000000000000000000000000003e0f80d0380e0380e0000000000000000000000000000000000000000000000019d0f83e0380e0380e0481200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010441000000000000000000000000000000000000000000000000000000000000670310140900000000000000000000000000000000000000000000000000000000f43d0140902409000000000000000000000000000000000000000000000000140501405009024090240900000000000000000000000000000000000000000019b06c1b06c1b02409024090340d000000000000000000000000000000000006699906c1b06c1b02409024090340d0340d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006602800000000000000000000000000000000000000000000000000000000000065c2f0a02800000000000000000000000000000000000000000000000000000006583f0802801004000000000000000000000000000000000000000000000001950581605816010040100500000000000000000000000000000000000000000019405816058160580401005014050000000000000000000000000000000000064d920581605816058280100501405014050000000000000000000000000000000200817414050140501401005014050140501409000000000000000000000000002008010040100401004010050140501405014090240900000000000000000000000000000000000000000000000000000000000000000001910000000000000000000000000000000000000000000000000000000000006418f01c0200000000000000000000000000000000000000000000000000000006398d07c0c008020000000000000000000000000000000000000000000000000300c0300c03008000000000000000000000000000000000000000000000000018c00c0300c0300c0200000000000000000000000000000000000000000000062d8a00c0300c0300c03000000000000000000000000000000000000000000000000000000300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0x20000000000010c500000000008418800000004314724c00004314828d3d100314828d3d14d5,0x6245b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000240b42d0000000000000000000000000000000000000000000000000000000000240b42d0b4470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004812000000000000000000000000000000000000000000000000000000000000048120481c0000000000000000000000000000000000000000000000000000000620120481c0701c0000000000000000000000000000000000000000000000000061c5a0481c0701c0701d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049000000000000000000000000000000000000000000000000000000000000000490240d00000000000000000000000000000000000000000000000000000000005c0240d0340d000000000000000000000000000000000000000000000000000005c1240d0340d0340e00000000000000000000000000000000000000000000000021084210340d0340e0380e000000000000000000000000000000000000000061821084210340d0340e0380e0380e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001850000000000000000000000000000000000000000000000000000000000000018408c2300000000000000000000000000000000000000000000000000000000018310423014050000000000000000000000000000000000000000000000000005816058160140501405000000000000000000000000000000000000000000000608140501405005014050240900000000000000000000000000000000000001816001405014050280140502409024090000000000000000000000000000000017f5f8140501405014014050240902409024090000000000000000000000000000040100406c1b06c1b06c050240902409024090340d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d01c0200000000000000000000000000000000000000000000000000000000017c5ec0c00802000000000000000000000000000000000000000000000000005e97907c1f008020000000000000000000000000000000000000000000000000000c0300c0300c02000000000000000000000000000000000000000000000001785dc0300c0300c03008000000000000000000000000000000000000000000001765d40300c0300c0300c0000000000000000000000000000000000000000000000000000000000040100c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0x400000000000314700000000210620a00000210724b39000210728c3904d5,0x108461197400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0742200000000000000000000000000000000000000000000000000000000001d0742208822000000000000000000000000000000000000000000000000000017307422088220902400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380e0000000000000000000000000000000000000000000000000000000000000380e0380e00000000000000000000000000000000000000000000000000000000f80e0380e0481200000000000000000000000000000000000000000000000000140500380e0481204812000000000000000000000000000000000000000000000114450380e04812048120481c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c320000000000000000000000000000000000000000000000000000000000000f4230240900000000000000000000000000000000000000000000000000001725c44f02409024090000000000000000000000000000000000000000000000017006c1b06c09024090240d00000000000000000000000000000000000000000016f06c1b06c1b024090240d0340d000000000000000000000000000000000005b96d06c1b06c1b024090240d0340d0340d0000000000000000000000000000005b16b5a82108421084090240d0340d0340d0380e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c020000000000000000000000000000000000000000000000000000000000005a40c00802000000000000000000000000000000000000000000000000000016807c1f00c020000000000000000000000000000000000000000000000000059c0300c0300c02000000000000000000000000000000000000000000000000005980300c0300c03008000000000000000000000000000000000000000000000005940300c0300c0300c00000000000000000000000000000000000000000000000000010040300c0300c030000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0x10000000000011060000000010c51c900000210620a30e00210724b34f454,0x5b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000902d0b44700000000000000000000000000000000000000000000000000000000902d0b44711c47000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000120481c0000000000000000000000000000000000000000000000000000000000120481c0701c000000000000000000000000000000000000000000000000000005a0481c0701c0701d000000000000000000000000000000000000000000000000590481c0701c0701d0741d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c32000000000000000000000000000000000000000000000000000000000000590320240d000000000000000000000000000000000000000000000000000000058d620240d0340d0000000000000000000000000000000000000000000000000006c1b06c0d0340d0340d00000000000000000000000000000000000000000000058421084210340d0340d0380e000000000000000000000000000000000000000058021084210340d0340d0380e0380e0000000000000000000000000000000000057d5e0d4350d40d0340d0380e0380e03812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000574020000000000000000000000000000000000000000000000000000000000005700700802000000000000000000000000000000000000000000000000000015b5681f03002000000000000000000000000000000000000000000000000000000300c0300c03000000000000000000000000000000000000000000000000000015900c0300c03008000000000000000000000000000000000000000000000000015800c0300c0300c020000000000000000000000000000000000000000000000015700c0300c0300c0300000000000000000000000000000000000000000000000000000000000100c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0x840000000000841880000010c51c92cd0010c620a30e454,0x108420000000000000000000000000000000000000000000000000000000000001084211846000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000741d0000000000000000000000000000000000000000000000000000000000000741d0741d00000000000000000000000000000000000000000000000000000000741d0741d08822000000000000000000000000000000000000000000000000000741d0741d08822088240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000156000000000000000000000000000000000000000000000000000000000000001550340d0000000000000000000000000000000000000000000000000000000001540340d0380e00000000000000000000000000000000000000000000000000001531400d0380e0380e000000000000000000000000000000000000000000000001520d4350380e0380e038120000000000000000000000000000000000000000001510d4350380e0380e0381204812000000000000000000000000000000000000015053c451140e0380e03812048120481c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000001f0080200000000000000000000000000000000000000000000000000000005381f0300200000000000000000000000000000000000000000000000000000005354c07c03000000000000000000000000000000000000000000000000000000000c0300c03008000000000000000000000000000000000000000000000000000052c0300c0300c02000000000000000000000000000000000000000000000000005280300c0300c03000000000000000000000000000000000000000000000000000040300c0300c0300c0000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000,0⟩,
  ⟨[16],0x100000000000314700000000314728c0010c51c930f3d1,0x149000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022088240000000000000000000000000000000000000000000000000000000000220882409024000000000000000000000000000000000000000000000000000002208824090240b42d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0381200000000000000000000000000000000000000000000000000000000000e0381204812000000000000000000000000000000000000000000000000000014803812048120481c00000000000000000000000000000000000000000000051c4503812048120481c0701c00000000000000000000000000000000000000005194516412048120481c0701c0701d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000001f008020000000000000000000000000000000000000000000000000000000001440300200000000000000000000000000000000000000000000000000000000014307c0300000000000000000000000000000000000000000000000000000000000300c0300c00000000000000000000000000000000000000000000000000005080300c0300c02000000000000000000000000000000000000000000000001415013f00c0300c03000000000000000000000000000000000000000000000000000013e00c0300c0300c00000000000000000000000000000000000000000000000000000000300c0300c030000000000000000000000000,0⟩,
  ⟨[17],0x418828c390,0x7c020000000000000000000000000000000000000000000000000000000000004f40c00000000000000000000000000000000000000000000000000000000000000c0300c00000000000000000000000000000000000000000000000000000000000c0300c02000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000004f00300c0300c00000000000000000000000000000000000000000000000000004ec0300c0300c030000000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x314724b34f,0x20000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000013a00c0000000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000300c0300c00000000000000000000000000000000000000000000000000000013900c0300c030000000000000000000000000,0⟩,
  ⟨[19],0x14724b34f,0xc0000000000000000000000000000000000000000000000000000000000000013800c0000000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000013700c0300c00000000000000000000000000000000000000000000000000000013600c0300c030000000000000000000000000,0⟩,
  ⟨[20],0x10620a30e,0x300000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000004d40300c030000000000000000000000000,0⟩,
  ⟨[21],0xc,0xc030000000000000000000000000,0⟩,
  ⟨[22],0xb,0x30000000000000000000000000,0⟩,
  ⟨[23],0xb,0x30000000000000000000000000,0⟩,
  ⟨[24],0xb,0x30000000000000000000000000,0⟩,
  ⟨[25],0xa,0x0,0⟩,
  ⟨[26],0xa,0x0,0⟩,
  ⟨[27],0xa,0x0,0⟩,
  ⟨[9,9],0x430000000000c51c90000000c51c92ce0000851c930e412,0x400000000000000000000000000000000000000000000000000000000000000004010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c0280800000000000000000000000000000000000000000000000000000000003c0280802008000000000000000000000000000000000000000000000000000003c028080200802008000000000000000000000000000000000000000000000000170280802008020080200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a0b00a00000000000000000000000000000000000000000000000000000000004a1280a0280a00000000000000000000000000000000000000000000000000001340940a0280a0280a00000000000000000000000000000000000000000000000133094180280a0280a0280a00000000000000000000000000000000000000000000b05c0a0280a0280a0280a020080000000000000000000000000000000000002c0b0280a0280a0280a0280a02008020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000001320300000000000000000000000000000000000000000000000000000000000000c0300300000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000004c40c0080000000000000000000000000000000000000000000000000000000004c0000000000000000000000000000000000000000000000000000000000000004bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,9],0x20000000000841880000000841882cd0000841892cd3d2,0x1405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8080000000000000000000000000000000000000000000000000000000000000d8080100400000000000000000000000000000000000000000000000000000000d80801004010040000000000000000000000000000000000000000000000000004c080100401004010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000940a0000000000000000000000000000000000000000000000000000000000000940a0280800000000000000000000000000000000000000000000000000000000940a0280802008000000000000000000000000000000000000000000000000000942502808020080200800000000000000000000000000000000000000000012e05c0a02808020080200802008000000000000000000000000000000000000012d0280a0280802008020080200801004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000012c0300000800000000000000000000000000000000000000000000000000000012b0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,10],0x100000000000214800000004314828c00004318828c3d0,0x50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200400000000000000000000000000000000000000000000000000000000003602004010040000000000000000000000000000000000000000000000000004c130200401004010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a000000000000000000000000000000000000000000000000000000000000000250280a0000000000000000000000000000000000000000000000000000000000250280a02008000000000000000000000000000000000000000000000000004a4250280a020080200800000000000000000000000000000000000000000000005c170280a02008020080200800000000000000000000000000000000000000004a00a0280a020080200802008020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000049c0c0000000000000000000000000000000000000000000000000000000000004980c00000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,8],0x20000000000441890000000841882cc0000841c92ce390,0x340d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000800401405000000000000000000000000000000000000000000000000000000008004014050140500000000000000000000000000000000000000000000000124050040140501405014090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4080000000000000000000000000000000000000000000000000000000000000a4080200800000000000000000000000000000000000000000000000000000000a4080200801004000000000000000000000000000000000000000000000000000a41302008010040100400000000000000000000000000000000000000000012304c130200801004010040100400000000000000000000000000000000000000004880802008010040100401004010050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000c0300c00000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000001210300300000000000000000000000000000000000000000000000000000004811f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[11,9],0x4314800000004314828c00004318828d3d2,0x2b0000000000000000000000000000000000000000000000000000000000000002b0100500000000000000000000000000000000000000000000000000000000002b010050140500000000000000000000000000000000000000000000000000058160100501405014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000000000000002902008000000000000000000000000000000000000000000000000000000000029020080200400000000000000000000000000000000000000000000000000478290200802004010040000000000000000000000000000000000000000000004741304c0802004010040100400000000000000000000000000000000000000004701302008020040100401004010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000011b46800000000000000000000000000000000000000000000000000000000000119000000000000000000000000000000000000000000000000000000000000001180000000000000000000000000000000000000000,7⟩,
  ⟨[11,10],0x110700000000210624c00000214724b391,0x40000000000000000000000000000000000000000000000000000000000000780401405000000000000000000000000000000000000000000000000000001605804014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a40800000000000000000000000000000000000000000000000000000000000009c080200800000000000000000000000000000000000000000000000000000000a40802008010040000000000000000000000000000000000000000000000001304c08020080100401004000000000000000000000000000000000000000045c1304c0802008010040100401004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c03000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000458020000000000000000000000000000000000000000000000000000000000004540000000000000000000000000000000000000,8⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,11],0x850000000010c620b00000110724c390,0x10050000000000000000000000000000000000000000000000000000000000160100501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036000000000000000000000000000000000000000000000000000000000000000270200800000000000000000000000000000000000000000000000000000000d8270200802004000000000000000000000000000000000000000000000000000a42702008020040100400000000000000000000000000000000000000000011404c0802008020040100401004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000113030020000000000000000000000000000000000000000000000000000000001120300200000000000000000000000000000000000000000000000000000004440c0080200000000000000000000000000000000000000000000000000000004400c0080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,7],0x430000000000841880000000c51c92cd0000841892cc390,0x5800000000000000000000000000000000000000000000000000000000000000035048120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c230000000000000000000000000000000000000000000000000000000000000c4230240900000000000000000000000000000000000000000000000000000000502302409024090000000000000000000000000000000000000000000000000043c1b02409024090340d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010e0800400000000000000000000000000000000000000000000000000000000010d0800401004000000000000000000000000000000000000000000000000000010c0800401004010050000000000000000000000000000000000000000000000010b0581601004010050140500000000000000000000000000000000000000000010a0581601004010050140501405000000000000000000000000000000000000010942014010040100501405014050140900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000030030000000000000000000000000000000000000000000000000000000001070300300000000000000000000000000000000000000000000000000000000010600c0300c00000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[12,8],0x100000000000314800000004318828c0000431892cc3cf,0x1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003108c0900000000000000000000000000000000000000000000000000000000003108c0902409000000000000000000000000000000000000000000000000004141b02409024090240d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000000001e0100400000000000000000000000000000000000000000000000000000004102001004010040000000000000000000000000000000000000000000000000040c2001004010040140500000000000000000000000000000000000000000000040816058040100401405014050000000000000000000000000000000000000000404160580401004014050140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000001000300c00c0000000000000000000000000000000000000000000000000000000ff0300c00c0000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[12,9],0x210700000004314724b00004314828c34f,0xec230000000000000000000000000000000000000000000000000000000000000ec230240900000000000000000000000000000000000000000000000000000140500902409024090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000000fe078040000000000000000000000000000000000000000000000000000000000fd078040100400000000000000000000000000000000000000000000000000000fc080040100401005000000000000000000000000000000000000000000000000fb058040100401005014050000000000000000000000000000000000000000000fa0581601004010050140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000f90000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000003e00c0300000000000000000000000000000000000000000000000000000000003dc0c0000200000000000000000000000000000000000000000000000000000003d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,10],0xc600000000210620a00000210624b350,0x3b08c09000000000000000000000000000000000000000000000000000000005005024090240900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a41e0000000000000000000000000000000000000000000000000000000000003d41e0100400000000000000000000000000000000000000000000000000000000ac1e010040100400000000000000000000000000000000000000000000000000058160100401004014050000000000000000000000000000000000000000000000581601004010040140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000f4030000000000000000000000000000000000000000000000000000000000000f3000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000003c80000000000000000000000000000000000000,8⟩,
  ⟨[12,11],0x440000000000c51ca0000010c624b34f,0x230000000000000000000000000000000000000000000000000000000000000500902409000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000290780400000000000000000000000000000000000000000000000000000000002b078040100400000000000000000000000000000000000000000000000000000200780401004010050000000000000000000000000000000000000000000003c4160100401004010050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000001c020000000000000000000000000000000000000000000000000000000000f001c0c0000000000000000000000000000000000000000000000000000000000ef0080c0000000000000000000000000000000000000000000000000000000000ee0080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,12],0x20000000000441c90000000c520a30f,0x5009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000000000003b41e0100400000000000000000000000000000000000000000000000000000ec0ac1e0100401004000000000000000000000000000000000000000000000000eb058040100401004014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea008000000000000000000000000000000000000000000000000000000000000070080000000000000000000000000000000000000000000000000000000003a4070080000000000000000000000000000000000000000000000000000000003a00203000000000000000000000000000000000000000000000000000000000039c020000000000000000000000000000000000000000000000000000000000e600000000000000000000000000000000000,10⟩,
  ⟨[13,7],0x200000000004314700000008418828c0000431482cd34f,0x701d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032000000000000000000000000000000000000000000000000000000000000000320c80d0000000000000000000000000000000000000000000000000000000000e50340d0340e00000000000000000000000000000000000000000000000000000e40340d0340e0380e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000038c0401405000000000000000000000000000000000000000000000000000000038804014050140500000000000000000000000000000000000000000000000000384140140501405014090000000000000000000000000000000000000000000003801437c050140501409024090000000000000000000000000000000000000000378140500501405014090240902409000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000374030000000000000000000000000000000000000000000000000000000000dc00c0300c0000000000000000000000000000000000000000000000000000000db36803000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[13,8],0x214700000004314724b00004314728c34f,0x13c320000000000000000000000000000000000000000000000000000000000d9124320340d00000000000000000000000000000000000000000000000000000d80840d0340d0380e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000020010050000000000000000000000000000000000000000000000000000000000d7010050140500000000000000000000000000000000000000000000000000000d6010050140501405000000000000000000000000000000000000000000000000d5050050140501405024090000000000000000000000000000000000000000000d405014014050140502409024090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c03000000000000000000000000000000000000000000000000000000000034c0c00c0000000000000000000000000000000000000000000000000000000003480300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,9],0xc600000000210620a00000210624b350,0xd10c80d0000000000000000000000000000000000000000000000000000000340210340d0340e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0040000000000000000000000000000000000000000000000000000000000000800401405000000000000000000000000000000000000000000000000000000033c040140501405000000000000000000000000000000000000000000000000003380401405014050140900000000000000000000000000000000000000000000033414014050140501409024090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000000cc00c000000000000000000000000000000000000000000000000000000000000cb0000000000000000000000000000000000000000000000000000000000003280000000000000000000000000000000000000,7⟩,
  ⟨[13,10],0x850000000010c520a00000110620b34f,0x1043200000000000000000000000000000000000000000000000000000000001b06c0d0340d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000020010050000000000000000000000000000000000000000000000000000000000200100501405000000000000000000000000000000000000000000000000000581601005014050140500000000000000000000000000000000000000000000032414010050140501405024090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000030020000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000c800c030000000000000000000000000000000000000000000000000000000000c700c000000000000000000000000000000000000000000000000000000000000c600000000000000000000000000000000000,8⟩,
  ⟨[13,11],0x30000000000841890000000c520a30e,0x1b0340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000008004014050000000000000000000000000000000000000000000000000000000078040140501405000000000000000000000000000000000000000000000000c5010040140501405014090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40080000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000030c0c0080000000000000000000000000000000000000000000000000000000000300c0080000000000000000000000000000000000000000000000000000000000300200000000000000000000000000000000000000000000000000000000000030800000000000000000000000000000000,9⟩,
  ⟨[13,12],0x10000000000431880000000851c92ce,0xd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000002b0100500000000000000000000000000000000000000000000000000000000ac1e0100501405000000000000000000000000000000000000000000000000000580401005014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0200000000000000000000000000000000000000000000000000000000000700802000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000070300200000000000000000000000000000000000000000000000000000000000c00800000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,10⟩,
  ⟨[13,13],0x114700000008418828c,0x40000000000000000000000000000000000000000000000000000000000c10780401405000000000000000000000000000000000000000000000000000001601004014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0700000000000000000000000000000000000000000000000000000000000001c0200800000000000000000000000000000000000000000000000000000000001c0200800000000000000000000000000000000000000000000000000000000001c020080000000000000000000000000000000000000000000000000000000000300200000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,11⟩,
  ⟨[14,6],0x200000000004314700000004314828b0000431482cd34f,0x902400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000480380e0000000000000000000000000000000000000000000000000000000000bf0380e0481200000000000000000000000000000000000000000000000000000be0380e048120481c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000005024090000000000000000000000000000000000000000000000000000000000050240902409000000000000000000000000000000000000000000000000002f41b02409024090240d0000000000000000000000000000000000000000000002f01b2ec09024090240d0340d0000000000000000000000000000000000000000000ba06c09024090240d0340d0340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000c030080000000000000000000000000000000000000000000000000000000b900c0300c0000000000000000000000000000000000000000000000000000000b800c03004030000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[14,7],0x210600000004314724b00004314728c34f,0x1200e0000000000000000000000000000000000000000000000000000000000001200e0381200000000000000000000000000000000000000000000000000000002dc0e03812048120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002300000000000000000000000000000000000000000000000000000000000000031014090000000000000000000000000000000000000000000000000000000000b601409024090000000000000000000000000000000000000000000000000000014014090240902409000000000000000000000000000000000000000000000000b506c0902409024090340d0000000000000000000000000000000000000000000b406c1b02409024090340d0340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000002cc0300c0000000000000000000000000000000000000000000000000000000002c80300c010000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,8],0xc600000000210620a00000210620b30e,0x580380e00000000000000000000000000000000000000000000000000000002c4350380e04812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c050000000000000000000000000000000000000000000000000000000000000c4050240900000000000000000000000000000000000000000000000000000002c0050240902409000000000000000000000000000000000000000000000000002bc0502409024090240d0000000000000000000000000000000000000000000002b81b02409024090240d0340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300300000000000000000000000000000000000000000000000000000000000c00c030000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[14,9],0x850000000010c51c90000010c51ca2cd,0x2b4480000000000000000000000000000000000000000000000000000000000ac0380e03812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023000000000000000000000000000000000000000000000000000000000000000230140900000000000000000000000000000000000000000000000000000000003101409024090000000000000000000000000000000000000000000000000000014014090240902409000000000000000000000000000000000000000000000000ab0140902409024090340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000030000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[14,10],0x40000000000841c90000010c51ca30d,0x84210380e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c050000000000000000000000000000000000000000000000000000000000000c4050240900000000000000000000000000000000000000000000000000000140a0050240902409000000000000000000000000000000000000000000000000aa06c0502409024090240d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000002a4030000000000000000000000000000000000000000000000000000000000002a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,11],0x200000000004418900000008520a30e,0x840e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230000000000000000000000000000000000000000000000000000000000000ec310140900000000000000000000000000000000000000000000000000000000c4280140902409000000000000000000000000000000000000000000000000a7050050140902409024090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000c008000000000000000000000000000000000000000000000000000000000298070080000000000000000000000000000000000000000000000000000000002940c00c0000000000000000000000000000000000000000000000000000000002900200000000000000000000000000000000000000000000000000000000000028c00000000000000000000000000000000,9⟩,
  ⟨[14,12],0x8418828c,0x2880200000000000000000000000000000000000000000000000000000000000001c0200000000000000000000000000000000000000000000000000000000000001c0200000000000000000000000000000000000000000000000000000000000001c0200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[14,13],0x314728d,0x7008000000000000000000000000000000000000000000000000000000000000070080000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000001c020000000000000000000000000000000000000000000000000000000000a100c000000000000000000000000000,11⟩,
  ⟨[14,14],0x314724b,0xa001c0200000000000000000000000000000000000000000000000000000000009f01c0200000000000000000000000000000000000000000000000000000000009e00802000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,6],0xc600000004310624a00004418724c34f,0x1c0701c00000000000000000000000000000000000000000000000000000000481c0701c0741d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000001402409000000000000000000000000000000000000000000000000000000000000024090340d0000000000000000000000000000000000000000000000000000000024090340d0340d0000000000000000000000000000000000000000000000009d084090340d0340d0380e000000000000000000000000000000000000000000000270090340d0340d0380e0380e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000026c030000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000002680300c0300000000000000000000000000000000000000000000000000000000000c0000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[15,7],0x10620a30e,0xc0000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0xc51c92cd,0x3000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0xc51c92cd,0x20000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000030080000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0x8418828c,0x800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0x418828c,0x802000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000300200000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,12],0x314728d,0x2008000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000003003000000000000000000000000000000000000000000000000000000000099000000000000000000000000000000,10⟩,
  ⟨[15,13],0x314724b,0x700802000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000070080200000000000000000000000000000000000000000000000000000000000c008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[15,14],0x10624c,0x1c0200800000000000000000000000000000000000000000000000000000000001c02008000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000260000000000000000000000000000,12⟩]
def gateData4 : Array RowGate := #[
  ⟨[15,15],0x10620b,0x25c0700802000000000000000000000000000000000000000000000000000000025807008020000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,13⟩,
  ⟨[16,6],0x10620a30e,0xc0000000000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000300300c00000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000,4⟩,
  ⟨[16,7],0xc51c92cd,0x3000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,5⟩,
  ⟨[16,8],0xc51c92cd,0xc0000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,6⟩,
  ⟨[16,9],0x418828c,0xc0000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[16,10],0x418828c,0x8000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0x418828c,0x300200000000000000000000000000000000000000000000000000000000000001c020000000000000000000000000000000000000000000000000000000000000300200000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0x314724b,0x700800000000000000000000000000000000000000000000000000000000000007008000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[16,13],0x10624c,0x1c0200000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000007008000000000000000000000000000000000000000000000000000000000254030000000000000000000000000,11⟩,
  ⟨[16,14],0x10620a,0x2500700800000000000000000000000000000000000000000000000000000000024c02008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[16,15],0x451ca,0x20000000000000000000000000000000000000000000000000000000000070080200000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000c0000000000000000000000,13⟩,
  ⟨[16,16],0x451ca,0x700000000000000000000000000000000000000000000000000000000009201c0200800000000000000000000000000000000000000000000000000000009101c0200000000000000000000000000000000000000000000000000000000000000000000000000000000,14⟩,
  ⟨[17,5],0x10620a30e,0x80000000000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000,3⟩,
  ⟨[17,6],0xc51c92cd,0x3000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,4⟩,
  ⟨[17,7],0x418828c,0xc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[17,8],0x418828c,0xc0000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,6⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,9],0x418828c,0x8000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000300200000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,7⟩,
  ⟨[17,10],0x418828c,0x8020000000000000000000000000000000000000000000000000000000000000300200000000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000c03000000000000000000000000000000000000000000000000000000000000240030000000000000000000000000,8⟩,
  ⟨[17,11],0x314724b,0x2008000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,9⟩,
  ⟨[17,12],0x10620a,0x802000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000,10⟩,
  ⟨[17,13],0x10620a,0x1c0200800000000000000000000000000000000000000000000000000000000001c02008000000000000000000000000000000000000000000000000000000000030020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[17,14],0x8,0x0,12⟩,
  ⟨[17,15],0x8,0x0,13⟩,
  ⟨[17,16],0x8,0x0,14⟩,
  ⟨[17,17],0x7,0x0,15⟩,
  ⟨[18,5],0x51c92cd,0x2000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000,3⟩,
  ⟨[18,6],0x418828c,0xc0000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000,4⟩,
  ⟨[18,7],0x418828c,0xc0000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000,5⟩,
  ⟨[18,8],0x418828c,0xc0000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000,6⟩,
  ⟨[18,9],0x418828c,0x80000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300300000000000000000000000000000000000000000000000000000000000023c000000000000000000000000000,7⟩,
  ⟨[18,10],0x9,0x0,8⟩,
  ⟨[18,11],0x9,0x0,9⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,12],0x9,0x0,10⟩,
  ⟨[18,13],0x8,0x0,11⟩,
  ⟨[18,14],0x8,0x0,12⟩,
  ⟨[18,15],0x8,0x0,13⟩,
  ⟨[18,16],0x7,0x0,14⟩,
  ⟨[18,17],0x7,0x0,15⟩,
  ⟨[18,18],0x7,0x0,16⟩,
  ⟨[19,5],0x418828c,0xc0000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000,3⟩,
  ⟨[19,6],0xa,0x0,4⟩,
  ⟨[19,7],0xa,0x0,5⟩,
  ⟨[19,8],0xa,0x0,6⟩,
  ⟨[19,9],0x9,0x0,7⟩,
  ⟨[19,10],0x9,0x0,8⟩,
  ⟨[19,11],0x9,0x0,9⟩,
  ⟨[19,12],0x8,0x0,10⟩,
  ⟨[19,13],0x8,0x0,11⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,14],0x8,0x0,12⟩,
  ⟨[19,15],0x7,0x0,13⟩,
  ⟨[19,16],0x7,0x0,14⟩,
  ⟨[19,17],0x7,0x0,15⟩,
  ⟨[19,18],0x6,0x0,16⟩,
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
  ⟨[20,14],0x7,0x0,12⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,15],0x7,0x0,13⟩,
  ⟨[20,16],0x7,0x0,14⟩,
  ⟨[20,17],0x6,0x0,15⟩,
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
  ⟨[21,13],0x7,0x0,11⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,14],0x7,0x0,12⟩,
  ⟨[21,15],0x7,0x0,13⟩,
  ⟨[21,16],0x6,0x0,14⟩,
  ⟨[21,17],0x6,0x0,15⟩,
  ⟨[21,18],0x6,0x0,16⟩,
  ⟨[22,4],0xa,0x0,2⟩,
  ⟨[22,5],0xa,0x0,3⟩,
  ⟨[22,6],0x9,0x0,4⟩,
  ⟨[22,7],0x9,0x0,5⟩,
  ⟨[22,8],0x9,0x0,6⟩,
  ⟨[22,9],0x8,0x0,7⟩,
  ⟨[22,10],0x8,0x0,8⟩,
  ⟨[22,11],0x8,0x0,9⟩,
  ⟨[22,12],0x7,0x0,10⟩,
  ⟨[22,13],0x7,0x0,11⟩,
  ⟨[22,14],0x7,0x0,12⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,15],0x6,0x0,13⟩,
  ⟨[23,4],0xa,0x0,2⟩,
  ⟨[23,5],0x9,0x0,3⟩,
  ⟨[23,6],0x9,0x0,4⟩,
  ⟨[23,7],0x9,0x0,5⟩,
  ⟨[23,8],0x8,0x0,6⟩,
  ⟨[23,9],0x8,0x0,7⟩,
  ⟨[23,10],0x8,0x0,8⟩,
  ⟨[23,11],0x7,0x0,9⟩,
  ⟨[23,12],0x7,0x0,10⟩,
  ⟨[24,4],0x9,0x0,2⟩,
  ⟨[24,5],0x9,0x0,3⟩,
  ⟨[24,6],0x9,0x0,4⟩,
  ⟨[24,7],0x8,0x0,5⟩,
  ⟨[24,8],0x8,0x0,6⟩,
  ⟨[24,9],0x8,0x0,7⟩]
def gateData11 : Array RowGate := #[
  ⟨[25,4],0x9,0x0,2⟩,
  ⟨[25,5],0x9,0x0,3⟩,
  ⟨[25,6],0x8,0x0,4⟩,
  ⟨[9,9,9],0x841892ce,0x300200000000000000000000000000000000000000000000000000000000000003002008020000000000000000000000000000000000000000000000000000000030020080200800000000000000000000000000000000000000000000000000020300000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000023800000000000000000000000000000000,26⟩,
  ⟨[10,9,9],0x8418828c,0x30020000000000000000000000000000000000000000000000000000000000002340200802000000000000000000000000000000000000000000000000000000001c0200802008000000000000000000000000000000000000000000000000000001c0200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,26⟩,
  ⟨[10,10,9],0x4314828d,0x200000000000000000000000000000000000000000000000000000000000000002008020000000000000000000000000000000000000000000000000000000000020080200802000000000000000000000000000000000000000000000000002300200800000000000000000000000000000000000000000000000000000000022c0200000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,27⟩,
  ⟨[10,10,10],0x214724c,0x1c0200000000000000000000000000000000000000000000000000000000008a0300200802000000000000000000000000000000000000000000000000000008900802008000000000000000000000000000000000000000000000000000000007008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[11,9,9],0x4314828d,0x880000000000000000000000000000000000000000000000000000000000000008701c0200000000000000000000000000000000000000000000000000000000000701c0200802000000000000000000000000000000000000000000000000002180200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000085000000000000000000000000000000,26⟩,
  ⟨[11,10,9],0x314724b,0x701c0700000000000000000000000000000000000000000000000000000000000201c0700802000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[11,10,10],0x210624b,0x1c0700000000000000000000000000000000000000000000000000000000000001c0701c02000000000000000000000000000000000000000000000000000000000802008000000000000000000000000000000000000000000000000000000007008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[11,11,8],0x4314824b,0x70000000000000000000000000000000000000000000000000000000000000000701c0700000000000000000000000000000000000000000000000000000000000201c07008020000000000000000000000000000000000000000000000000001c0200802000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[11,11,9],0x210724c,0x1c070000000000000000000000000000000000000000000000000000000000000080701c0700000000000000000000000000000000000000000000000000000070080200000000000000000000000000000000000000000000000000000000000700800000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,30⟩,
  ⟨[11,11,10],0x10c520b,0x70000000000000000000000000000000000000000000000000000000000000000701c07000000000000000000000000000000000000000000000000000000000002008020000000000000000000000000000000000000000000000000000000030020000000000000000000000000000000000000000000000000000000000030000000000000000000000000,31⟩,
  ⟨[11,11,11],0xc520b,0x8401c0700000000000000000000000000000000000000000000000000000000000701c02008000000000000000000000000000000000000000000000000000001c0c00800000000000000000000000000000000000000000000000000000008300c0000000000000000000000,32⟩,
  ⟨[12,9,9],0x314724b,0x8201c0200000000000000000000000000000000000000000000000000000000000701c020080200000000000000000000000000000000000000000000000000000070080200000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,26⟩,
  ⟨[12,10,9],0x210620a,0x1c0700000000000000000000000000000000000000000000000000000000000001c0700802000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩]
def gateData12 : Array RowGate := #[
  ⟨[12,10,10],0x110620a,0x70000000000000000000000000000000000000000000000000000000000002040701c0200000000000000000000000000000000000000000000000000000000300c00802000000000000000000000000000000000000000000000000000000001c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[12,11,8],0x210620a,0x1c0700000000000000000000000000000000000000000000000000000000000001c0700802000000000000000000000000000000000000000000000000000000000802008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[12,11,9],0x110620a,0x70000000000000000000000000000000000000000000000000000000000002000701c0700000000000000000000000000000000000000000000000000000000300200800000000000000000000000000000000000000000000000000000000001c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[12,11,10],0xc520a,0x7f01c0700000000000000000000000000000000000000000000000000000000000c030020000000000000000000000000000000000000000000000000000000030030080000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[12,11,11],0x84189,0x1c0700000000000000000000000000000000000000000000000000000000000001c0c00800000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[12,12,7],0x210620a,0x1c0200000000000000000000000000000000000000000000000000000000000001c0200802000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[12,12,8],0x210620a,0x1c0700000000000000000000000000000000000000000000000000000000000001c0701c0200000000000000000000000000000000000000000000000000000000300200800000000000000000000000000000000000000000000000000000000001c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[12,12,9],0x1106209,0x70000000000000000000000000000000000000000000000000000000000001f80701c0700000000000000000000000000000000000000000000000000000001f40c008020000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[12,12,10],0xc51c9,0x701c070000000000000000000000000000000000000000000000000000000000070300c0080000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[12,12,11],0x84189,0x1f00700000000000000000000000000000000000000000000000000000000000001c070300200000000000000000000000000000000000000000000000000000000080300000000000000000000000000000000000000000000000000000000000300000000000000000000,37⟩,
  ⟨[12,12,12],0x4189,0x1ec7a01c07000000000000000000000000000000000000000000000000000000001c0c00c00000000000000000000000000000000000000000000000000000000300000000000000000000,38⟩,
  ⟨[13,9,9],0x210620a,0x1e40700000000000000000000000000000000000000000000000000000000000001c0700802000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,26⟩,
  ⟨[13,10,9],0x210620a,0x1c0700000000000000000000000000000000000000000000000000000000000001c0701c02000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[13,10,10],0xc51c9,0x701c0700000000000000000000000000000000000000000000000000000000000c008020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[13,11,8],0x210620a,0x1c0700000000000000000000000000000000000000000000000000000000000001c0701c02000000000000000000000000000000000000000000000000000000000802008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[13,11,9],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩]
def gateData13 : Array RowGate := #[
  ⟨[13,11,10],0x84189,0x1c07000000000000000000000000000000000000000000000000000000000000030020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000300000000000000000000,31⟩,
  ⟨[13,11,11],0x84189,0x1e00700000000000000000000000000000000000000000000000000000000000001c070080000000000000000000000000000000000000000000000000000000000300200000000000000000000000000000000000000000000000000000000000300c00000000000000000,32⟩,
  ⟨[13,12,7],0x210620a,0x1c0700000000000000000000000000000000000000000000000000000000000001c0700802000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[13,12,8],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[13,12,9],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[13,12,10],0x84189,0x1c0700000000000000000000000000000000000000000000000000000000000001c0c0080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000300000000000000000000,36⟩,
  ⟨[13,12,11],0x84188,0x1dc760000000000000000000000000000000000000000000000000000000000001d40703002000000000000000000000000000000000000000000000000000000001c0300000000000000000000000000000000000000000000000000000000000000c00000000000000000,37⟩,
  ⟨[13,12,12],0x3147,0x741cc0700000000000000000000000000000000000000000000000000000000000c00c00000000000000000000000000000000000000000000000000000000000003000000000000000,38⟩,
  ⟨[13,13,7],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[13,13,8],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[13,13,9],0x84189,0x1c0700000000000000000000000000000000000000000000000000000000000001c0c0080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000300000000000000000000,41⟩,
  ⟨[13,13,10],0x4189,0x1c0c00800000000000000000000000000000000000000000000000000000000001c0200000000000000000000000000000000000000000000000000000000000000c00000000000000000,42⟩,
  ⟨[13,13,11],0x3147,0x7201c0200000000000000000000000000000000000000000000000000000000000c00800000000000000000000000000000000000000000000000000000000000003000000000000000,43⟩,
  ⟨[13,13,12],0x3147,0x711c00700000000000000000000000000000000000000000000000000000000000703002000000000000000000000000000000000000000000000000000000000000000000000000000,44⟩,
  ⟨[13,13,13],0x1107,0x6f00000000000000000000000000000000000000000000000000000000000001c0c000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[14,9,9],0xc51c9,0x700802000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,26⟩]
def gateData14 : Array RowGate := #[
  ⟨[14,10,9],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[14,10,10],0xc51c9,0x6e01c0700000000000000000000000000000000000000000000000000000000000c030020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[14,11,8],0xc51c9,0x701c0200000000000000000000000000000000000000000000000000000000000c008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[14,11,9],0xc51c9,0x6d01c0700000000000000000000000000000000000000000000000000000000000c008020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[14,11,10],0x4189,0x300c0080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000300000000000000000000,31⟩,
  ⟨[14,11,11],0x4188,0x1c070300200000000000000000000000000000000000000000000000000000000300200000000000000000000000000000000000000000000000000000000000000c00000000000000000,32⟩,
  ⟨[14,12,7],0xc51c9,0x700802000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[14,12,8],0xc51c9,0x701c0700000000000000000000000000000000000000000000000000000000000c030020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[14,12,9],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007030020080000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[14,12,10],0x4188,0x1c0c0080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[14,12,11],0x3147,0x701c0200000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[14,12,12],0x3147,0x6c1ac0700000000000000000000000000000000000000000000000000000000000703000000000000000000000000000000000000000000000000000000000000003000000000000000,38⟩,
  ⟨[14,13,7],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[14,13,8],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007030020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[14,13,9],0x4188,0x1c0c0080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[14,13,10],0x3147,0x70300000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩]
def gateData15 : Array RowGate := #[
  ⟨[14,13,11],0x3147,0x6a01c0700000000000000000000000000000000000000000000000000000000000700800000000000000000000000000000000000000000000000000000000000003000000000000000,43⟩,
  ⟨[14,13,12],0x1107,0x6900000000000000000000000000000000000000000000000000000000000001c02000000000000000000000000000000000000000000000000000000000003000000000000000,44⟩,
  ⟨[14,13,13],0x6,0x0,45⟩,
  ⟨[14,14,6],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[14,14,7],0xc51c9,0x701c0700000000000000000000000000000000000000000000000000000000000701c020080000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[14,14,8],0x4188,0x1c0c0080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[14,14,9],0x3147,0x70300000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[14,14,10],0x3147,0x701c0200000000000000000000000000000000000000000000000000000000000700800000000000000000000000000000000000000000000000000000000000000000000000000000,50⟩,
  ⟨[14,14,11],0x3147,0x6819c0700000000000000000000000000000000000000000000000000000000000700c00000000000000000000000000000000000000000000000000000000000003000000000000000,51⟩,
  ⟨[14,14,12],0x6,0x0,52⟩,
  ⟨[14,14,13],0x5,0x0,53⟩,
  ⟨[14,14,14],0x5,0x0,54⟩,
  ⟨[15,9,9],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,26⟩,
  ⟨[15,10,9],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[15,10,10],0x4188,0x30020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[15,11,8],0xc51c9,0x701c0700000000000000000000000000000000000000000000000000000000000c008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩]
def gateData16 : Array RowGate := #[
  ⟨[15,11,9],0x4188,0x8020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[15,11,10],0x4188,0x300c00800000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000c00000000000000000,31⟩,
  ⟨[15,11,11],0x6,0x0,32⟩,
  ⟨[15,12,7],0xc51c9,0x700802000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[15,12,8],0x4188,0x30020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[15,12,9],0x4188,0x30020080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[15,12,10],0x6,0x0,36⟩,
  ⟨[15,12,11],0x6,0x0,37⟩,
  ⟨[15,12,12],0x6,0x0,38⟩,
  ⟨[15,13,7],0x4188,0x8020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[15,13,8],0x4188,0x30020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[15,13,9],0x6,0x0,41⟩,
  ⟨[15,13,10],0x6,0x0,42⟩,
  ⟨[15,13,11],0x6,0x0,43⟩,
  ⟨[15,13,12],0x6,0x0,44⟩,
  ⟨[15,13,13],0x5,0x0,45⟩]
def gateData17 : Array RowGate := #[
  ⟨[15,14,6],0x4188,0x8020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[15,14,7],0x4188,0x1c020080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[15,14,8],0x6,0x0,48⟩,
  ⟨[15,14,9],0x6,0x0,49⟩,
  ⟨[15,14,10],0x6,0x0,50⟩,
  ⟨[15,14,11],0x6,0x0,51⟩,
  ⟨[15,14,12],0x5,0x0,52⟩,
  ⟨[15,14,13],0x5,0x0,53⟩,
  ⟨[15,14,14],0x5,0x0,54⟩,
  ⟨[15,15,6],0x4188,0x1c0c0080000000000000000000000000000000000000000000000000000000001980200000000000000000000000000000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[15,15,7],0x6,0x0,56⟩,
  ⟨[15,15,8],0x6,0x0,57⟩,
  ⟨[15,15,9],0x6,0x0,58⟩,
  ⟨[15,15,10],0x6,0x0,59⟩,
  ⟨[15,15,11],0x5,0x0,60⟩,
  ⟨[15,15,12],0x5,0x0,61⟩]
def gateData18 : Array RowGate := #[
  ⟨[15,15,13],0x5,0x0,62⟩,
  ⟨[15,15,14],0x5,0x30000000000,63⟩,
  ⟨[15,15,15],0x5,0x30000000000,64⟩,
  ⟨[16,9,9],0x7,0x0,26⟩,
  ⟨[16,10,9],0x7,0x0,27⟩,
  ⟨[16,10,10],0x7,0x0,28⟩,
  ⟨[16,11,8],0x7,0x0,29⟩,
  ⟨[16,11,9],0x7,0x0,30⟩,
  ⟨[16,11,10],0x6,0x0,31⟩,
  ⟨[16,11,11],0x6,0x0,32⟩,
  ⟨[16,12,7],0x7,0x0,33⟩,
  ⟨[16,12,8],0x7,0x0,34⟩,
  ⟨[16,12,9],0x6,0x0,35⟩,
  ⟨[16,12,10],0x6,0x0,36⟩,
  ⟨[16,12,11],0x6,0x0,37⟩,
  ⟨[16,12,12],0x6,0x0,38⟩]
def gateData19 : Array RowGate := #[
  ⟨[16,13,7],0x7,0x0,39⟩,
  ⟨[16,13,8],0x6,0x0,40⟩,
  ⟨[16,13,9],0x6,0x0,41⟩,
  ⟨[16,13,10],0x6,0x0,42⟩,
  ⟨[16,13,11],0x6,0x0,43⟩,
  ⟨[16,13,12],0x5,0x0,44⟩,
  ⟨[16,13,13],0x5,0x0,45⟩,
  ⟨[16,14,6],0x7,0x0,46⟩,
  ⟨[16,14,7],0x6,0x0,47⟩,
  ⟨[16,14,8],0x6,0x0,48⟩,
  ⟨[16,14,9],0x6,0x0,49⟩,
  ⟨[16,14,10],0x6,0x0,50⟩,
  ⟨[16,14,11],0x5,0x0,51⟩,
  ⟨[16,14,12],0x5,0x0,52⟩,
  ⟨[16,14,13],0x5,0x0,53⟩,
  ⟨[16,14,14],0x5,0x0,54⟩]
def gateData20 : Array RowGate := #[
  ⟨[16,15,6],0x6,0x0,55⟩,
  ⟨[16,15,7],0x6,0x0,56⟩,
  ⟨[16,15,8],0x6,0x0,57⟩,
  ⟨[16,15,9],0x6,0x0,58⟩,
  ⟨[16,15,10],0x5,0x0,59⟩,
  ⟨[16,15,11],0x5,0x0,60⟩,
  ⟨[16,15,12],0x5,0x0,61⟩,
  ⟨[16,15,13],0x5,0x0,62⟩,
  ⟨[16,15,14],0x5,0x30000000000,63⟩,
  ⟨[16,15,15],0x4,0x0,64⟩,
  ⟨[16,16,6],0x6,0x0,65⟩,
  ⟨[16,16,7],0x6,0x0,66⟩,
  ⟨[16,16,8],0x6,0x0,67⟩,
  ⟨[16,16,9],0x5,0x0,68⟩,
  ⟨[16,16,10],0x5,0x0,69⟩,
  ⟨[16,16,11],0x5,0x0,70⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,16,12],0x5,0x0,71⟩,
  ⟨[16,16,13],0x5,0x30000000000,72⟩,
  ⟨[16,16,14],0x4,0x0,73⟩,
  ⟨[16,16,15],0x4,0xc0000000,74⟩,
  ⟨[16,16,16],0x4,0xc0000000,75⟩,
  ⟨[17,9,9],0x7,0x0,26⟩,
  ⟨[17,10,9],0x7,0x0,27⟩,
  ⟨[17,10,10],0x6,0x0,28⟩,
  ⟨[17,11,8],0x7,0x0,29⟩,
  ⟨[17,11,9],0x6,0x0,30⟩,
  ⟨[17,11,10],0x6,0x0,31⟩,
  ⟨[17,11,11],0x6,0x0,32⟩,
  ⟨[17,12,7],0x7,0x0,33⟩,
  ⟨[17,12,8],0x6,0x0,34⟩,
  ⟨[17,12,9],0x6,0x0,35⟩,
  ⟨[17,12,10],0x6,0x0,36⟩]
def gateData22 : Array RowGate := #[
  ⟨[17,12,11],0x6,0x0,37⟩,
  ⟨[17,12,12],0x5,0x0,38⟩,
  ⟨[17,13,7],0x6,0x0,39⟩,
  ⟨[17,13,8],0x6,0x0,40⟩,
  ⟨[17,13,9],0x6,0x0,41⟩,
  ⟨[17,13,10],0x6,0x0,42⟩,
  ⟨[17,13,11],0x5,0x0,43⟩,
  ⟨[17,13,12],0x5,0x0,44⟩,
  ⟨[17,13,13],0x5,0x0,45⟩,
  ⟨[17,14,6],0x6,0x0,46⟩,
  ⟨[17,14,7],0x6,0x0,47⟩,
  ⟨[17,14,8],0x6,0x0,48⟩,
  ⟨[17,14,9],0x6,0x0,49⟩,
  ⟨[17,14,10],0x5,0x0,50⟩,
  ⟨[17,14,11],0x5,0x0,51⟩,
  ⟨[17,14,12],0x5,0x0,52⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,14,13],0x5,0x0,53⟩,
  ⟨[17,14,14],0x5,0x0,54⟩,
  ⟨[17,15,6],0x6,0x0,55⟩,
  ⟨[17,15,7],0x6,0x0,56⟩,
  ⟨[17,15,8],0x6,0x0,57⟩,
  ⟨[17,15,9],0x5,0x0,58⟩,
  ⟨[17,15,10],0x5,0x0,59⟩,
  ⟨[17,15,11],0x5,0x0,60⟩,
  ⟨[17,15,12],0x5,0x0,61⟩,
  ⟨[17,15,13],0x5,0x0,62⟩,
  ⟨[17,15,14],0x4,0x0,63⟩,
  ⟨[17,15,15],0x4,0x0,64⟩,
  ⟨[17,16,6],0x6,0x0,65⟩,
  ⟨[17,16,7],0x6,0x0,66⟩,
  ⟨[17,16,8],0x5,0x0,67⟩,
  ⟨[17,16,9],0x5,0x0,68⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,16,10],0x5,0x0,69⟩,
  ⟨[17,16,11],0x5,0x0,70⟩,
  ⟨[17,16,12],0x5,0x0,71⟩,
  ⟨[17,16,13],0x4,0x0,72⟩,
  ⟨[17,16,14],0x4,0x0,73⟩,
  ⟨[17,17,5],0x6,0x0,76⟩,
  ⟨[17,17,6],0x6,0x0,77⟩,
  ⟨[17,17,7],0x5,0x0,78⟩,
  ⟨[17,17,8],0x5,0x0,79⟩,
  ⟨[17,17,9],0x5,0x0,80⟩,
  ⟨[17,17,10],0x5,0x0,81⟩,
  ⟨[17,17,11],0x5,0x0,82⟩,
  ⟨[17,17,12],0x4,0x0,83⟩,
  ⟨[17,17,13],0x4,0x0,84⟩,
  ⟨[18,9,9],0x7,0x0,26⟩,
  ⟨[18,10,9],0x6,0x0,27⟩]
def gateData25 : Array RowGate := #[
  ⟨[18,10,10],0x6,0x0,28⟩,
  ⟨[18,11,8],0x6,0x0,29⟩,
  ⟨[18,11,9],0x6,0x0,30⟩,
  ⟨[18,11,10],0x6,0x0,31⟩,
  ⟨[18,11,11],0x6,0x0,32⟩,
  ⟨[18,12,7],0x6,0x0,33⟩,
  ⟨[18,12,8],0x6,0x0,34⟩,
  ⟨[18,12,9],0x6,0x0,35⟩,
  ⟨[18,12,10],0x6,0x0,36⟩,
  ⟨[18,12,11],0x5,0x0,37⟩,
  ⟨[18,12,12],0x5,0x0,38⟩,
  ⟨[18,13,7],0x6,0x0,39⟩,
  ⟨[18,13,8],0x6,0x0,40⟩,
  ⟨[18,13,9],0x6,0x0,41⟩,
  ⟨[18,13,10],0x5,0x0,42⟩,
  ⟨[18,13,11],0x5,0x0,43⟩]
def gateData26 : Array RowGate := #[
  ⟨[18,13,12],0x5,0x0,44⟩,
  ⟨[18,13,13],0x5,0x0,45⟩,
  ⟨[18,14,6],0x6,0x0,46⟩,
  ⟨[18,14,7],0x6,0x0,47⟩,
  ⟨[18,14,8],0x6,0x0,48⟩,
  ⟨[18,14,9],0x5,0x0,49⟩,
  ⟨[18,14,10],0x5,0x0,50⟩,
  ⟨[18,14,11],0x5,0x0,51⟩,
  ⟨[18,14,12],0x5,0x0,52⟩,
  ⟨[18,14,13],0x5,0x30000000000,53⟩,
  ⟨[18,15,6],0x6,0x0,55⟩,
  ⟨[18,15,7],0x6,0x0,56⟩,
  ⟨[18,15,8],0x5,0x0,57⟩,
  ⟨[18,15,9],0x5,0x0,58⟩,
  ⟨[18,15,10],0x5,0x0,59⟩,
  ⟨[18,15,11],0x5,0x0,60⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,15,12],0x5,0x30000000000,61⟩,
  ⟨[18,16,6],0x6,0x0,65⟩,
  ⟨[18,16,7],0x5,0x0,66⟩,
  ⟨[18,16,8],0x5,0x0,67⟩,
  ⟨[18,16,9],0x5,0x0,68⟩,
  ⟨[18,16,10],0x5,0x0,69⟩,
  ⟨[18,16,11],0x5,0x0,70⟩,
  ⟨[18,17,5],0x6,0x0,76⟩,
  ⟨[18,17,6],0x5,0x0,77⟩,
  ⟨[18,17,7],0x5,0x0,78⟩,
  ⟨[18,17,8],0x5,0x0,79⟩,
  ⟨[18,17,9],0x5,0x0,80⟩,
  ⟨[18,17,10],0x5,0x0,81⟩,
  ⟨[18,18,5],0x5,0x0,89⟩,
  ⟨[18,18,6],0x5,0x0,90⟩,
  ⟨[18,18,7],0x5,0x0,91⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,18,8],0x5,0x0,92⟩,
  ⟨[18,18,9],0x5,0x0,93⟩,
  ⟨[19,9,9],0x6,0x0,26⟩,
  ⟨[19,10,9],0x6,0x0,27⟩,
  ⟨[19,10,10],0x6,0x0,28⟩,
  ⟨[19,11,8],0x6,0x0,29⟩,
  ⟨[19,11,9],0x6,0x0,30⟩,
  ⟨[19,11,10],0x6,0x0,31⟩,
  ⟨[19,11,11],0x5,0x0,32⟩,
  ⟨[19,12,7],0x6,0x0,33⟩,
  ⟨[19,12,8],0x6,0x0,34⟩,
  ⟨[19,12,9],0x6,0x0,35⟩,
  ⟨[19,12,10],0x5,0x0,36⟩,
  ⟨[19,12,11],0x5,0x0,37⟩,
  ⟨[19,12,12],0x5,0x0,38⟩,
  ⟨[19,13,7],0x6,0x0,39⟩]
def gateData29 : Array RowGate := #[
  ⟨[19,13,8],0x6,0x0,40⟩,
  ⟨[19,13,9],0x5,0x0,41⟩,
  ⟨[19,13,10],0x5,0x0,42⟩,
  ⟨[19,13,11],0x5,0x0,43⟩,
  ⟨[19,14,6],0x6,0x0,46⟩,
  ⟨[19,14,7],0x6,0x0,47⟩,
  ⟨[19,14,8],0x5,0x0,48⟩,
  ⟨[19,14,9],0x5,0x0,49⟩,
  ⟨[19,14,10],0x5,0x0,50⟩,
  ⟨[19,15,6],0x6,0x0,55⟩,
  ⟨[19,15,7],0x5,0x0,56⟩,
  ⟨[19,15,8],0x5,0x0,57⟩,
  ⟨[19,15,9],0x5,0x0,58⟩,
  ⟨[19,16,6],0x5,0x0,65⟩,
  ⟨[19,16,7],0x5,0x0,66⟩,
  ⟨[19,16,8],0x5,0x0,67⟩]
def gateData30 : Array RowGate := #[
  ⟨[19,17,5],0x5,0x0,76⟩,
  ⟨[19,17,6],0x5,0x0,77⟩,
  ⟨[19,17,7],0x5,0x0,78⟩,
  ⟨[19,18,5],0x5,0x0,89⟩,
  ⟨[19,18,6],0x5,0x0,90⟩,
  ⟨[19,19,5],0x5,0x0,103⟩,
  ⟨[20,9,9],0x6,0x0,26⟩,
  ⟨[20,10,9],0x6,0x0,27⟩,
  ⟨[20,10,10],0x6,0x0,28⟩,
  ⟨[20,11,8],0x6,0x0,29⟩,
  ⟨[20,11,9],0x6,0x0,30⟩,
  ⟨[20,11,10],0x5,0x0,31⟩,
  ⟨[20,12,7],0x6,0x0,33⟩,
  ⟨[20,12,8],0x6,0x0,34⟩,
  ⟨[20,12,9],0x5,0x0,35⟩,
  ⟨[20,13,7],0x6,0x0,39⟩]
def gateData31 : Array RowGate := #[
  ⟨[20,13,8],0x5,0x0,40⟩,
  ⟨[20,14,6],0x6,0x0,46⟩,
  ⟨[20,14,7],0x5,0x0,47⟩,
  ⟨[20,15,6],0x5,0x0,55⟩,
  ⟨[21,9,9],0x6,0x0,26⟩,
  ⟨[9,9,9,9],0x41c9,0xb80f03c0f0000000000000000000000000000000000000000000000000000065098260980f03c0f0000000000000000000000000000000000000000000000001100401004010040100401,179⟩,
  ⟨[10,9,9,9],0x3188,0xf0541500000000000000000000000000000000000000000000000000000000b80f03c0f03c0f0000000000000000000000000000000000000000000000000000401004010040100401,179⟩,
  ⟨[10,10,9,9],0x3188,0xf03c1500000000000000000000000000000000000000000000000000000000980f03c0f03c0f0000000000000000000000000000000000000000000000000000401004010040100401,180⟩,
  ⟨[10,10,10,9],0x3147,0x2e03c0f00000000000000000000000000000000000000000000000000000000002603c0f03c0f0000000000000000000000000000000000000000000000000000001004010040100401,181⟩,
  ⟨[10,10,10,10],0x2147,0x3c0f0000000000000000000000000000000000000000000000000000000000640980f03c0f0000000000000000000000000000000000000000000000000000011004010040100401,182⟩,
  ⟨[11,9,9,9],0x3148,0x3a0541500000000000000000000000000000000000000000000000000000000000f03c0f054150000000000000000000000000000000000000000000000000000401004010040100401,179⟩,
  ⟨[11,10,9,9],0x2107,0x541500000000000000000000000000000000000000000000000000000000000003c0f03c150000000000000000000000000000000000000000000000000000001004010040100401,180⟩,
  ⟨[11,10,10,9],0x2107,0xe81500000000000000000000000000000000000000000000000000000000000003c0f03c0f0000000000000000000000000000000000000000000000000000001004010040100401,181⟩,
  ⟨[11,10,10,10],0x1107,0x150000000000000000000000000000000000000000000000000000000000000b80f03c0f0000000000000000000000000000000000000000000000000000011004010040100401,182⟩,
  ⟨[11,11,9,9],0x2107,0xe81500000000000000000000000000000000000000000000000000000000000003c0f03c0f0000000000000000000000000000000000000000000000000000001004010040100401,183⟩,
  ⟨[11,11,10,9],0x1107,0x1500000000000000000000000000000000000000000000000000000000000003c0f03c0f0000000000000000000000000000000000000000000000000000001004010040100401,184⟩]
def gateData32 : Array RowGate := #[
  ⟨[11,11,10,10],0x107,0xb80f03c0f0000000000000000000000000000000000000000000000000000057004010040100401,185⟩,
  ⟨[11,11,11,8],0x2107,0xe81500000000000000000000000000000000000000000000000000000000000003c0f03c0f0000000000000000000000000000000000000000000000000000001004010040100401,186⟩,
  ⟨[11,11,11,9],0x1107,0x150000000000000000000000000000000000000000000000000000000000000b80f03c0f0000000000000000000000000000000000000000000000000000011004010040100401,187⟩,
  ⟨[11,11,11,10],0xc6,0x2e03c0f0000000000000000000000000000000000000000000000000000000044010040100401,188⟩,
  ⟨[11,11,11,11],0xc6,0x2e03c0f0000000000000000000000000000000000000000000000000000000044110040100401,189⟩,
  ⟨[12,9,9,9],0x1107,0x3400000000000000000000000000000000000000000000000000000000000005415054150000000000000000000000000000000000000000000000000000001004010040100401,179⟩,
  ⟨[12,10,9,9],0x1107,0x3400000000000000000000000000000000000000000000000000000000000005415054150000000000000000000000000000000000000000000000000000001004010040100401,180⟩,
  ⟨[12,10,10,9],0x1107,0x3400000000000000000000000000000000000000000000000000000000000003c15054150000000000000000000000000000000000000000000000000000011004010040100401,181⟩,
  ⟨[12,10,10,10],0x1107,0x1500000000000000000000000000000000000000000000000000000000000018c0f054150000000000000000000000000000000000000000000000000000011044010040100401,182⟩,
  ⟨[12,11,9,9],0x1107,0x3400000000000000000000000000000000000000000000000000000000000003c15054150000000000000000000000000000000000000000000000000000011004010040100401,183⟩,
  ⟨[12,11,10,9],0x1107,0x1500000000000000000000000000000000000000000000000000000000000003c0f054150000000000000000000000000000000000000000000000000000001044010040100401,184⟩,
  ⟨[12,11,10,10],0xc6,0xf03c150000000000000000000000000000000000000000000000000000000004010040100401,185⟩,
  ⟨[12,11,11,8],0x2106,0xe81500000000000000000000000000000000000000000000000000000000000003c0f054150000000000000000000000000000000000000000000000000000000004010040100401,186⟩,
  ⟨[12,11,11,9],0xc6,0xf03c150000000000000000000000000000000000000000000000000000000004010040100401,187⟩,
  ⟨[12,11,11,10],0xc5,0x2e03c0f0000000000000000000000000000000000000000000000000000000000010040100401,188⟩,
  ⟨[12,11,11,11],0xc5,0x2e03c0f0000000000000000000000000000000000000000000000000000000000110040100401,189⟩]
def gateData33 : Array RowGate := #[
  ⟨[12,12,9,9],0x1107,0x1500000000000000000000000000000000000000000000000000000000000003c0f054150000000000000000000000000000000000000000000000000000001044010040100401,190⟩,
  ⟨[12,12,10,9],0xc6,0xf03c150000000000000000000000000000000000000000000000000000000004010040100401,191⟩,
  ⟨[12,12,10,10],0xc5,0xf03c0f0000000000000000000000000000000000000000000000000000000000010040100401,192⟩,
  ⟨[12,12,11,8],0xc6,0xf03c150000000000000000000000000000000000000000000000000000000004010040100401,193⟩,
  ⟨[12,12,11,9],0xc5,0xf03c0f0000000000000000000000000000000000000000000000000000000000010040100401,194⟩,
  ⟨[12,12,11,10],0xc5,0x2e03c0f0000000000000000000000000000000000000000000000000000000000110040100401,195⟩,
  ⟨[12,12,11,11],0x4,0x40100401,196⟩,
  ⟨[12,12,12,7],0xc6,0xf03c150000000000000000000000000000000000000000000000000000000004010040100401,197⟩,
  ⟨[12,12,12,8],0xc5,0xf03c0f0000000000000000000000000000000000000000000000000000000000010040100401,198⟩,
  ⟨[12,12,12,9],0xc5,0xf03c0f0000000000000000000000000000000000000000000000000000000000010040100401,199⟩,
  ⟨[12,12,12,10],0x4,0x40100401,200⟩,
  ⟨[12,12,12,11],0x4,0x40100401,201⟩,
  ⟨[12,12,12,12],0x4,0x440100401,202⟩,
  ⟨[13,9,9,9],0x1107,0x62000000000000000000000000000000000000000000000000000000000000054150d0340000000000000000000000000000000000000000000000000000001004010040100401,179⟩,
  ⟨[13,10,9,9],0x107,0x5415054340000000000000000000000000000000000000000000000000000001004010040100401,180⟩,
  ⟨[13,10,10,9],0x1107,0x340000000000000000000000000000000000000000000000000000000000000e815054150000000000000000000000000000000000000000000000000000011004010040100401,181⟩]
def gateData34 : Array RowGate := #[
  ⟨[13,10,10,10],0x5,0x10040100401,182⟩,
  ⟨[13,11,9,9],0x1107,0x340000000000000000000000000000000000000000000000000000000000000e815054150000000000000000000000000000000000000000000000000000011004010040100401,183⟩,
  ⟨[13,11,10,9],0x5,0x10040100401,184⟩,
  ⟨[13,11,10,10],0x5,0x10040100401,185⟩,
  ⟨[13,11,11,8],0x5,0x10040100401,186⟩,
  ⟨[13,11,11,9],0x5,0x10040100401,187⟩,
  ⟨[13,11,11,10],0x5,0x110040100401,188⟩,
  ⟨[13,11,11,11],0x4,0x40100401,189⟩,
  ⟨[13,12,9,9],0x5,0x10040100401,190⟩,
  ⟨[13,12,10,9],0x5,0x10040100401,191⟩,
  ⟨[13,12,10,10],0x5,0x110040100401,192⟩,
  ⟨[13,12,11,8],0x5,0x10040100401,193⟩,
  ⟨[13,12,11,9],0x5,0x110040100401,194⟩,
  ⟨[13,12,11,10],0x4,0x40100401,195⟩,
  ⟨[13,12,11,11],0x4,0x40100401,196⟩,
  ⟨[13,12,12,7],0x5,0x10040100401,197⟩]
def gateData35 : Array RowGate := #[
  ⟨[13,12,12,8],0x5,0x10040100401,198⟩,
  ⟨[13,12,12,9],0x4,0x40100401,199⟩,
  ⟨[13,12,12,10],0x4,0x40100401,200⟩,
  ⟨[13,12,12,11],0x4,0x40100401,201⟩,
  ⟨[13,12,12,12],0x4,0x440100401,202⟩,
  ⟨[13,13,9,9],0x5,0x10040100401,203⟩,
  ⟨[13,13,10,9],0x5,0x10040100401,204⟩,
  ⟨[13,13,10,10],0x4,0x40100401,205⟩,
  ⟨[13,13,11,8],0x5,0x10040100401,206⟩,
  ⟨[13,13,11,9],0x4,0x40100401,207⟩,
  ⟨[13,13,11,10],0x4,0x40100401,208⟩,
  ⟨[13,13,11,11],0x4,0x40100401,209⟩,
  ⟨[13,13,12,7],0x5,0x10040100401,210⟩,
  ⟨[13,13,12,8],0x4,0x40100401,211⟩,
  ⟨[13,13,12,9],0x4,0x40100401,212⟩,
  ⟨[13,13,12,10],0x4,0x40100401,213⟩]
def gateData36 : Array RowGate := #[
  ⟨[13,13,12,11],0x4,0x40100401,214⟩,
  ⟨[13,13,12,12],0x3,0x100401,215⟩,
  ⟨[13,13,13,7],0x4,0x40100401,216⟩,
  ⟨[13,13,13,8],0x4,0x40100401,217⟩,
  ⟨[13,13,13,9],0x4,0x40100401,218⟩,
  ⟨[13,13,13,10],0x4,0x440100401,219⟩,
  ⟨[13,13,13,11],0x3,0x100401,220⟩,
  ⟨[13,13,13,12],0x3,0x100401,221⟩,
  ⟨[13,13,13,13],0x3,0x1100401,222⟩,
  ⟨[14,9,9,9],0x5,0x10040100401,179⟩,
  ⟨[14,10,9,9],0x5,0x10040100401,180⟩,
  ⟨[14,10,10,9],0x5,0x10040100401,181⟩,
  ⟨[14,10,10,10],0x5,0x10040100401,182⟩,
  ⟨[14,11,9,9],0x5,0x10040100401,183⟩,
  ⟨[14,11,10,9],0x5,0x10040100401,184⟩,
  ⟨[14,11,10,10],0x5,0x10040100401,185⟩]
def gateData37 : Array RowGate := #[
  ⟨[14,11,11,8],0x5,0x10040100401,186⟩,
  ⟨[14,11,11,9],0x5,0x10040100401,187⟩,
  ⟨[14,11,11,10],0x4,0x40100401,188⟩,
  ⟨[14,11,11,11],0x4,0x40100401,189⟩,
  ⟨[14,12,9,9],0x5,0x10040100401,190⟩,
  ⟨[14,12,10,9],0x5,0x10040100401,191⟩,
  ⟨[14,12,10,10],0x4,0x40100401,192⟩,
  ⟨[14,12,11,8],0x5,0x10040100401,193⟩,
  ⟨[14,12,11,9],0x4,0x40100401,194⟩,
  ⟨[14,12,11,10],0x4,0x40100401,195⟩,
  ⟨[14,12,11,11],0x4,0x440100401,196⟩,
  ⟨[14,12,12,7],0x5,0x10040100401,197⟩,
  ⟨[14,12,12,8],0x4,0x40100401,198⟩,
  ⟨[14,12,12,9],0x4,0x40100401,199⟩,
  ⟨[14,12,12,10],0x4,0x40100401,200⟩,
  ⟨[14,12,12,11],0x4,0x440100401,201⟩]
def gateData38 : Array RowGate := #[
  ⟨[14,12,12,12],0x3,0x100401,202⟩,
  ⟨[14,13,9,9],0x5,0x10040100401,203⟩,
  ⟨[14,13,10,9],0x4,0x40100401,204⟩,
  ⟨[14,13,10,10],0x4,0x40100401,205⟩,
  ⟨[14,13,11,8],0x4,0x40100401,206⟩,
  ⟨[14,13,11,9],0x4,0x40100401,207⟩,
  ⟨[14,13,11,10],0x4,0x440100401,208⟩,
  ⟨[14,13,11,11],0x4,0x440100401,209⟩,
  ⟨[14,13,12,7],0x4,0x40100401,210⟩,
  ⟨[14,13,12,8],0x4,0x40100401,211⟩,
  ⟨[14,13,12,9],0x4,0x40100401,212⟩,
  ⟨[14,13,12,10],0x4,0x440100401,213⟩,
  ⟨[14,13,12,11],0x3,0x100401,214⟩,
  ⟨[14,13,12,12],0x3,0x100401,215⟩,
  ⟨[14,13,13,7],0x4,0x40100401,216⟩,
  ⟨[14,13,13,8],0x4,0x40100401,217⟩]
def gateData39 : Array RowGate := #[
  ⟨[14,13,13,9],0x4,0x440100401,218⟩,
  ⟨[14,13,13,10],0x3,0x100401,219⟩,
  ⟨[14,13,13,11],0x3,0x100401,220⟩,
  ⟨[14,13,13,12],0x3,0x100401,221⟩,
  ⟨[14,13,13,13],0x3,0x1100401,222⟩,
  ⟨[14,14,9,9],0x4,0x40100401,223⟩,
  ⟨[14,14,10,9],0x4,0x40100401,224⟩,
  ⟨[14,14,10,10],0x4,0x40100401,225⟩,
  ⟨[14,14,11,8],0x4,0x40100401,226⟩,
  ⟨[14,14,11,9],0x4,0x40100401,227⟩,
  ⟨[14,14,11,10],0x4,0x440100401,228⟩,
  ⟨[14,14,11,11],0x3,0x100401,229⟩,
  ⟨[14,14,12,7],0x4,0x40100401,230⟩,
  ⟨[14,14,12,8],0x4,0x40100401,231⟩,
  ⟨[14,14,12,9],0x4,0x40100401,232⟩,
  ⟨[14,14,12,10],0x3,0x100401,233⟩]
def gateData40 : Array RowGate := #[
  ⟨[14,14,12,11],0x3,0x100401,234⟩,
  ⟨[14,14,12,12],0x3,0x100401,235⟩,
  ⟨[14,14,13,7],0x4,0x40100401,236⟩,
  ⟨[14,14,13,8],0x4,0x40100401,237⟩,
  ⟨[14,14,13,9],0x3,0x100401,238⟩,
  ⟨[14,14,13,10],0x3,0x100401,239⟩,
  ⟨[14,14,13,11],0x3,0x100401,240⟩,
  ⟨[14,14,13,12],0x3,0x1100401,241⟩,
  ⟨[14,14,14,6],0x4,0x40100401,243⟩,
  ⟨[14,14,14,7],0x4,0x40100401,244⟩,
  ⟨[14,14,14,8],0x3,0x100401,245⟩,
  ⟨[14,14,14,9],0x3,0x100401,246⟩,
  ⟨[14,14,14,10],0x3,0x100401,247⟩,
  ⟨[14,14,14,11],0x3,0x100401,248⟩,
  ⟨[15,9,9,9],0x5,0x10040100401,179⟩,
  ⟨[15,10,9,9],0x5,0x10040100401,180⟩]
def gateData41 : Array RowGate := #[
  ⟨[15,10,10,9],0x5,0x10040100401,181⟩,
  ⟨[15,10,10,10],0x5,0x10040100401,182⟩,
  ⟨[15,11,9,9],0x5,0x10040100401,183⟩,
  ⟨[15,11,10,9],0x5,0x10040100401,184⟩,
  ⟨[15,11,10,10],0x4,0x40100401,185⟩,
  ⟨[15,11,11,8],0x5,0x10040100401,186⟩,
  ⟨[15,11,11,9],0x4,0x40100401,187⟩,
  ⟨[15,11,11,10],0x4,0x40100401,188⟩,
  ⟨[15,11,11,11],0x4,0x40100401,189⟩,
  ⟨[15,12,9,9],0x5,0x10040100401,190⟩,
  ⟨[15,12,10,9],0x4,0x40100401,191⟩,
  ⟨[15,12,10,10],0x4,0x40100401,192⟩,
  ⟨[15,12,11,8],0x4,0x40100401,193⟩,
  ⟨[15,12,11,9],0x4,0x40100401,194⟩,
  ⟨[15,12,11,10],0x4,0x40100401,195⟩,
  ⟨[15,12,11,11],0x4,0x440100401,196⟩]
def gateData42 : Array RowGate := #[
  ⟨[15,12,12,7],0x4,0x40100401,197⟩,
  ⟨[15,12,12,8],0x4,0x40100401,198⟩,
  ⟨[15,12,12,9],0x4,0x40100401,199⟩,
  ⟨[15,12,12,10],0x4,0x40100401,200⟩,
  ⟨[15,12,12,11],0x3,0x100401,201⟩,
  ⟨[15,12,12,12],0x3,0x100401,202⟩,
  ⟨[15,13,9,9],0x4,0x40100401,203⟩,
  ⟨[15,13,10,9],0x4,0x40100401,204⟩,
  ⟨[15,13,10,10],0x4,0x40100401,205⟩,
  ⟨[15,13,11,8],0x4,0x40100401,206⟩,
  ⟨[15,13,11,9],0x4,0x40100401,207⟩,
  ⟨[15,13,11,10],0x4,0x440100401,208⟩,
  ⟨[15,13,11,11],0x3,0x100401,209⟩,
  ⟨[15,13,12,7],0x4,0x40100401,210⟩,
  ⟨[15,13,12,8],0x4,0x40100401,211⟩,
  ⟨[15,13,12,9],0x4,0x40100401,212⟩]
def gateData43 : Array RowGate := #[
  ⟨[15,13,12,10],0x3,0x100401,213⟩,
  ⟨[15,13,12,11],0x3,0x100401,214⟩,
  ⟨[15,13,13,7],0x4,0x40100401,216⟩,
  ⟨[15,13,13,8],0x4,0x40100401,217⟩,
  ⟨[15,13,13,9],0x3,0x100401,218⟩,
  ⟨[15,13,13,10],0x3,0x100401,219⟩,
  ⟨[15,14,9,9],0x4,0x40100401,223⟩,
  ⟨[15,14,10,9],0x4,0x40100401,224⟩,
  ⟨[15,14,10,10],0x4,0x40100401,225⟩,
  ⟨[15,14,11,8],0x4,0x40100401,226⟩,
  ⟨[15,14,11,9],0x4,0x40100401,227⟩,
  ⟨[15,14,11,10],0x3,0x100401,228⟩,
  ⟨[15,14,11,11],0x3,0x100401,229⟩,
  ⟨[15,14,12,7],0x4,0x40100401,230⟩,
  ⟨[15,14,12,8],0x4,0x40100401,231⟩,
  ⟨[15,14,12,9],0x3,0x100401,232⟩]
def gateData44 : Array RowGate := #[
  ⟨[15,14,12,10],0x3,0x100401,233⟩,
  ⟨[15,14,13,7],0x4,0x40100401,236⟩,
  ⟨[15,14,13,8],0x3,0x100401,237⟩,
  ⟨[15,14,13,9],0x3,0x100401,238⟩,
  ⟨[15,14,14,6],0x4,0x40100401,243⟩,
  ⟨[15,14,14,7],0x3,0x100401,244⟩,
  ⟨[15,14,14,8],0x3,0x100401,245⟩,
  ⟨[15,15,9,9],0x4,0x40100401,252⟩,
  ⟨[15,15,10,9],0x4,0x40100401,253⟩,
  ⟨[15,15,10,10],0x3,0x100401,254⟩,
  ⟨[15,15,11,8],0x4,0x40100401,255⟩,
  ⟨[15,15,11,9],0x3,0x100401,256⟩,
  ⟨[15,15,11,10],0x3,0x100401,257⟩,
  ⟨[15,15,12,7],0x4,0x40100401,259⟩,
  ⟨[15,15,12,8],0x3,0x100401,260⟩,
  ⟨[15,15,12,9],0x3,0x100401,261⟩]
def gateData45 : Array RowGate := #[
  ⟨[15,15,13,7],0x3,0x100401,265⟩,
  ⟨[15,15,13,8],0x3,0x100401,266⟩,
  ⟨[15,15,14,6],0x3,0x100401,272⟩,
  ⟨[15,15,14,7],0x3,0x100401,273⟩,
  ⟨[15,15,15,6],0x3,0x100401,281⟩,
  ⟨[16,9,9,9],0x5,0x10040100401,179⟩,
  ⟨[16,10,9,9],0x5,0x10040100401,180⟩,
  ⟨[16,10,10,9],0x5,0x10040100401,181⟩,
  ⟨[16,10,10,10],0x4,0x40100401,182⟩,
  ⟨[16,11,9,9],0x5,0x10040100401,183⟩,
  ⟨[16,11,10,9],0x4,0x40100401,184⟩,
  ⟨[16,11,10,10],0x4,0x40100401,185⟩,
  ⟨[16,11,11,8],0x4,0x40100401,186⟩,
  ⟨[16,11,11,9],0x4,0x40100401,187⟩,
  ⟨[16,11,11,10],0x4,0x40100401,188⟩,
  ⟨[16,11,11,11],0x4,0x40100401,189⟩]
def gateData46 : Array RowGate := #[
  ⟨[16,12,9,9],0x4,0x40100401,190⟩,
  ⟨[16,12,10,9],0x4,0x40100401,191⟩,
  ⟨[16,12,10,10],0x4,0x40100401,192⟩,
  ⟨[16,12,11,8],0x4,0x40100401,193⟩,
  ⟨[16,12,11,9],0x4,0x40100401,194⟩,
  ⟨[16,12,11,10],0x4,0x40100401,195⟩,
  ⟨[16,12,12,7],0x4,0x40100401,197⟩,
  ⟨[16,12,12,8],0x4,0x40100401,198⟩,
  ⟨[16,12,12,9],0x4,0x40100401,199⟩,
  ⟨[16,13,9,9],0x4,0x40100401,203⟩,
  ⟨[16,13,10,9],0x4,0x40100401,204⟩,
  ⟨[16,13,10,10],0x4,0x40100401,205⟩,
  ⟨[16,13,11,8],0x4,0x40100401,206⟩,
  ⟨[16,13,11,9],0x4,0x40100401,207⟩,
  ⟨[16,13,12,7],0x4,0x40100401,210⟩,
  ⟨[16,13,12,8],0x4,0x40100401,211⟩]
def gateData47 : Array RowGate := #[
  ⟨[16,13,13,7],0x4,0x40100401,216⟩,
  ⟨[16,14,9,9],0x4,0x40100401,223⟩,
  ⟨[16,14,10,9],0x4,0x40100401,224⟩,
  ⟨[16,14,11,8],0x4,0x40100401,226⟩,
  ⟨[16,14,12,7],0x4,0x40100401,230⟩,
  ⟨[16,15,9,9],0x4,0x40100401,252⟩,
  ⟨[17,9,9,9],0x5,0x10040100401,179⟩,
  ⟨[17,10,9,9],0x5,0x10040100401,180⟩,
  ⟨[17,10,10,9],0x4,0x40100401,181⟩,
  ⟨[17,10,10,10],0x4,0x40100401,182⟩,
  ⟨[17,11,9,9],0x4,0x40100401,183⟩,
  ⟨[17,11,10,9],0x4,0x40100401,184⟩,
  ⟨[17,11,11,8],0x4,0x40100401,186⟩,
  ⟨[17,12,9,9],0x4,0x40100401,190⟩,
  ⟨[18,9,9,9],0x5,0x10040100401,179⟩,
  ⟨[9,9,9,9,9],0xc6,0x5609826000000000000000000000000000000000000000000000000000000015c110440100401,501⟩]
def gateData48 : Array RowGate := #[
  ⟨[10,9,9,9,9],0xc5,0x56098260000000000000000000000000000000000000000000000000000000000110440100401,501⟩,
  ⟨[10,10,9,9,9],0x84,0x138260000000000000000000000000000000000000000000000000000000000000440100401,502⟩,
  ⟨[10,10,10,9,9],0x84,0x138260000000000000000000000000000000000000000000000000000000000000440100401,503⟩,
  ⟨[10,10,10,10,9],0x84,0x154260000000000000000000000000000000000000000000000000000000000000440100401,504⟩,
  ⟨[10,10,10,10,10],0x84,0x184550000000000000000000000000000000000000000000000000000000000000440100401,505⟩,
  ⟨[11,9,9,9,9],0x84,0x98260000000000000000000000000000000000000000000000000000000000000440100401,501⟩,
  ⟨[11,10,9,9,9],0x84,0x138260000000000000000000000000000000000000000000000000000000000000440100401,502⟩,
  ⟨[11,10,10,9,9],0x4,0x440100401,503⟩,
  ⟨[11,10,10,10,9],0x3,0x100401,504⟩,
  ⟨[11,10,10,10,10],0x3,0x100401,505⟩,
  ⟨[11,11,9,9,9],0x4,0x440100401,506⟩,
  ⟨[11,11,10,9,9],0x3,0x100401,507⟩,
  ⟨[11,11,10,10,9],0x3,0x100401,508⟩,
  ⟨[11,11,10,10,10],0x3,0x1100401,509⟩,
  ⟨[11,11,11,9,9],0x3,0x100401,510⟩,
  ⟨[11,11,11,10,9],0x3,0x1100401,511⟩]
def gateData49 : Array RowGate := #[
  ⟨[11,11,11,10,10],0x3,0x1100401,512⟩,
  ⟨[11,11,11,11,8],0x3,0x100401,513⟩,
  ⟨[11,11,11,11,9],0x3,0x1100401,514⟩,
  ⟨[11,11,11,11,10],0x3,0x1100401,515⟩,
  ⟨[11,11,11,11,11],0x3,0x1100401,516⟩,
  ⟨[12,9,9,9,9],0x4,0x440100401,501⟩,
  ⟨[12,10,9,9,9],0x4,0x440100401,502⟩,
  ⟨[12,10,10,9,9],0x3,0x100401,503⟩,
  ⟨[12,10,10,10,9],0x3,0x100401,504⟩,
  ⟨[12,10,10,10,10],0x3,0x1100401,505⟩,
  ⟨[12,11,9,9,9],0x3,0x100401,506⟩,
  ⟨[12,11,10,9,9],0x3,0x1100401,507⟩,
  ⟨[12,11,10,10,9],0x3,0x1100401,508⟩,
  ⟨[12,11,10,10,10],0x3,0x1100401,509⟩,
  ⟨[12,11,11,9,9],0x3,0x1100401,510⟩,
  ⟨[12,11,11,10,9],0x3,0x1100401,511⟩]
def gateData50 : Array RowGate := #[
  ⟨[12,11,11,10,10],0x3,0x4d00401,512⟩,
  ⟨[12,11,11,11,8],0x3,0x100401,513⟩,
  ⟨[12,11,11,11,9],0x3,0x1100401,514⟩,
  ⟨[12,11,11,11,10],0x3,0x1100401,515⟩,
  ⟨[12,11,11,11,11],0x2,0x401,516⟩,
  ⟨[12,12,9,9,9],0x3,0x1100401,517⟩,
  ⟨[12,12,10,9,9],0x3,0x1100401,518⟩,
  ⟨[12,12,10,10,9],0x3,0x1100401,519⟩,
  ⟨[12,12,10,10,10],0x3,0x1100401,520⟩,
  ⟨[12,12,11,9,9],0x3,0x1100401,521⟩,
  ⟨[12,12,11,10,9],0x3,0x1100401,522⟩,
  ⟨[12,12,11,10,10],0x3,0x1100401,523⟩,
  ⟨[12,12,11,11,8],0x3,0x100401,524⟩,
  ⟨[12,12,11,11,9],0x3,0x1100401,525⟩,
  ⟨[12,12,11,11,10],0x2,0x401,526⟩,
  ⟨[12,12,11,11,11],0x2,0x401,527⟩]
def gateData51 : Array RowGate := #[
  ⟨[12,12,12,9,9],0x3,0x1100401,528⟩,
  ⟨[12,12,12,10,9],0x3,0x1100401,529⟩,
  ⟨[12,12,12,10,10],0x2,0x401,530⟩,
  ⟨[12,12,12,11,8],0x3,0x1100401,531⟩,
  ⟨[12,12,12,11,9],0x2,0x401,532⟩,
  ⟨[12,12,12,11,10],0x2,0x401,533⟩,
  ⟨[12,12,12,12,7],0x3,0x1100401,535⟩,
  ⟨[12,12,12,12,8],0x2,0x401,536⟩,
  ⟨[12,12,12,12,9],0x2,0x401,537⟩,
  ⟨[13,9,9,9,9],0x4,0x440100401,501⟩,
  ⟨[13,10,9,9,9],0x3,0x100401,502⟩,
  ⟨[13,10,10,9,9],0x3,0x100401,503⟩,
  ⟨[13,10,10,10,9],0x3,0x100401,504⟩,
  ⟨[13,10,10,10,10],0x3,0x1100401,505⟩,
  ⟨[13,11,9,9,9],0x3,0x100401,506⟩,
  ⟨[13,11,10,9,9],0x3,0x1100401,507⟩]
def gateData52 : Array RowGate := #[
  ⟨[13,11,10,10,9],0x3,0x1100401,508⟩,
  ⟨[13,11,10,10,10],0x3,0x1100401,509⟩,
  ⟨[13,11,11,9,9],0x3,0x1100401,510⟩,
  ⟨[13,11,11,10,9],0x3,0x1100401,511⟩,
  ⟨[13,11,11,10,10],0x3,0x4d00401,512⟩,
  ⟨[13,11,11,11,8],0x3,0x1100401,513⟩,
  ⟨[13,11,11,11,9],0x3,0x1100401,514⟩,
  ⟨[13,12,9,9,9],0x3,0x1100401,517⟩,
  ⟨[13,12,10,9,9],0x3,0x1100401,518⟩,
  ⟨[13,12,10,10,9],0x3,0x1100401,519⟩,
  ⟨[13,12,10,10,10],0x3,0x1100401,520⟩,
  ⟨[13,12,11,9,9],0x3,0x1100401,521⟩,
  ⟨[13,12,11,10,9],0x3,0x1100401,522⟩,
  ⟨[13,12,11,11,8],0x3,0x100401,524⟩,
  ⟨[13,12,12,9,9],0x3,0x1100401,528⟩,
  ⟨[13,13,9,9,9],0x3,0x1100401,541⟩]
def gateData53 : Array RowGate := #[
  ⟨[13,13,10,9,9],0x3,0x4d00401,542⟩,
  ⟨[13,13,10,10,9],0x3,0x1100401,543⟩,
  ⟨[13,13,11,9,9],0x3,0x1100401,545⟩,
  ⟨[14,9,9,9,9],0x3,0x100401,501⟩,
  ⟨[14,10,9,9,9],0x3,0x100401,502⟩,
  ⟨[14,10,10,9,9],0x3,0x100401,503⟩,
  ⟨[14,10,10,10,9],0x3,0x100401,504⟩,
  ⟨[14,11,9,9,9],0x3,0x100401,506⟩,
  ⟨[14,11,10,9,9],0x3,0x1100401,507⟩,
  ⟨[14,12,9,9,9],0x3,0x1100401,517⟩,
  ⟨[15,9,9,9,9],0x3,0x100401,501⟩,
  ⟨[9,9,9,9,9,9],0x3,0x1100401,767⟩,
  ⟨[10,9,9,9,9,9],0x3,0x1100401,767⟩,
  ⟨[10,10,9,9,9,9],0x2,0x401,768⟩,
  ⟨[10,10,10,9,9,9],0x2,0x401,769⟩,
  ⟨[10,10,10,10,9,9],0x2,0x401,770⟩]
def gateData54 : Array RowGate := #[
  ⟨[10,10,10,10,10,9],0x2,0x401,771⟩,
  ⟨[10,10,10,10,10,10],0x2,0x401,772⟩,
  ⟨[11,9,9,9,9,9],0x2,0x401,767⟩,
  ⟨[11,10,9,9,9,9],0x2,0x401,768⟩,
  ⟨[11,10,10,9,9,9],0x2,0x401,769⟩,
  ⟨[11,10,10,10,9,9],0x2,0x401,770⟩,
  ⟨[11,11,9,9,9,9],0x2,0x401,773⟩,
  ⟨[11,11,10,9,9,9],0x2,0x401,774⟩,
  ⟨[12,9,9,9,9,9],0x2,0x401,767⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 873
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [134,134,134,134,134,134,134,134,2,149,149,149,149,149,149,2,161,161,161,161,161,2,170,170,170,2,176,176,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [389,389,389,389,389,76,439,439,439,76,480,480,76,76,76,76,76,76,76,76,76,76,76,3,445,445,445,89,483,89,89,89,89,89,89,89,89,89,89,89,3,485,103,103,103,103,103,103,103,103,103,103,3,118,118,118,118,118,118,118,118,118,3,135,135,135,135,135,135,135,3,150,150,150,150,150,150,3,162,162,162,162,3,171,171,171,3,177,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [648,648,648,243,708,708,243,243,243,243,243,243,243,243,243,46,722,272,272,272,272,272,272,272,272,272,46,311,311,311,311,311,311,311,46,361,361,361,361,361,361,46,418,418,418,418,46,468,468,468,46,497,46,46,46,46,46,46,46,46,46,46,46,4,724,281,281,281,281,281,281,281,281,55,320,320,320,320,320,320,320,55,370,370,370,370,370,55,426,426,426,426,55,473,473,55,499,55,55,55,55,55,55,55,55,55,55,55,4,330,330,330,330,330,330,65,380,380,380,380,380,65,433,433,433,65,477,477,65,65,65,65,65,65,65,65,65,65,65,4,390,390,390,390,77,440,440,440,77,481,77,77,77,77,77,77,77,77,77,77,77,4,446,446,90,484,90,90,90,90,90,90,90,90,90,90,4,104,104,104,104,104,104,104,104,104,104,4,119,119,119,119,119,119,119,119,4,136,136,136,136,136,136,136,4,151,151,151,151,151,4,163,163,163,163,4,172,172,4,178,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [822,822,535,535,535,535,535,535,535,535,197,559,559,559,559,559,559,197,603,603,603,603,603,197,672,672,672,197,742,742,197,197,197,197,197,197,197,197,197,197,33,572,572,572,572,572,572,210,616,616,616,616,210,685,685,685,210,750,210,210,210,210,210,210,210,210,210,33,636,636,636,636,230,701,701,230,756,230,230,230,230,230,230,230,230,230,33,717,717,259,259,259,259,259,259,259,259,259,33,298,298,298,298,298,298,298,298,33,348,348,348,348,348,348,33,405,405,405,405,405,33,457,457,457,33,492,492,33,33,33,33,33,33,33,33,33,33,33,33,5,578,578,578,578,578,216,622,622,622,622,216,690,690,216,752,216,216,216,216,216,216,216,216,216,39,642,642,642,236,705,705,236,236,236,236,236,236,236,236,236,39,720,265,265,265,265,265,265,265,265,265,39,304,304,304,304,304,304,304,39,354,354,354,354,354,354,39,411,411,411,411,39,463,463,463,39,495,39,39,39,39,39,39,39,39,39,39,39,5,649,649,649,244,709,244,244,244,244,244,244,244,244,244,47,723,273,273,273,273,273,273,273,273,47,312,312,312,312,312,312,312,47,362,362,362,362,362,47,419,419,419,419,47,469,469,47,498,47,47,47,47,47,47,47,47,47,47,47,5,282,282,282,282,282,282,282,282,56,321,321,321,321,321,321,56,371,371,371,371,371,56,427,427,427,56,474,474,56,56,56,56,56,56,56,56,56,56,56,5,331,331,331,331,331,331,66,381,381,381,381,66,434,434,434,66,478,66,66,66,66,66,66,66,66,66,66,66,5,391,391,391,391,78,441,441,78,482,78,78,78,78,78,78,78,78,78,78,5,447,447,91,91,91,91,91,91,91,91,91,91,91,5,105,105,105,105,105,105,105,105,105,5,120,120,120,120,120,120,120,120,5,137,137,137,137,137,137,5,152,152,152,152,152,5,164,164,164,5,173,173,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [785,785,785,785,513,801,801,801,513,837,513,513,513,513,513,513,513,513,186,812,812,524,845,524,524,524,524,524,524,524,186,548,548,548,548,548,548,548,186,592,592,592,592,592,186,661,661,661,661,186,732,732,186,764,186,186,186,186,186,186,186,186,186,29,819,819,531,531,531,531,531,531,531,531,193,555,555,555,555,555,555,193,599,599,599,599,599,193,668,668,668,193,739,739,193,193,193,193,193,193,193,193,193,193,29,568,568,568,568,568,568,206,612,612,612,612,206,681,681,681,206,748,206,206,206,206,206,206,206,206,206,29,632,632,632,632,226,697,697,226,755,226,226,226,226,226,226,226,226,226,29,714,714,255,255,255,255,255,255,255,255,255,29,294,294,294,294,294,294,294,294,29,344,344,344,344,344,344,29,401,401,401,401,401,29,453,453,453,29,489,489,29,29,29,29,29,29,29,29,29,29,29,29,6,823,536,536,536,536,536,536,536,198,560,560,560,560,560,560,198,604,604,604,604,198,673,673,673,198,743,198,198,198,198,198,198,198,198,198,34,573,573,573,573,573,211,617,617,617,617,211,686,686,211,751,211,211,211,211,211,211,211,211,211,34,637,637,637,231,702,702,231,231,231,231,231,231,231,231,231,34,718,260,260,260,260,260,260,260,260,260,34,299,299,299,299,299,299,299,34,349,349,349,349,349,349,34,406,406,406,406,34,458,458,458,34,493,34,34,34,34,34,34,34,34,34,34,34,6,579,579,579,579,579,217,623,623,623,217,691,691,217,217,217,217,217,217,217,217,217,40,643,643,643,237,706,237,237,237,237,237,237,237,237,237,40,721,266,266,266,266,266,266,266,266,40,305,305,305,305,305,305,305,40,355,355,355,355,355,40,412,412,412,412,40,464,464,40,496,40,40,40,40,40,40,40,40,40,40,40,6,650,650,245,710,245,245,245,245,245,245,245,245,48,274,274,274,274,274,274,274,274,48,313,313,313,313,313,313,48,363,363,363,363,363,48,420,420,420,48,470,470,48,48,48,48,48,48,48,48,48,48,48,6,283,283,283,283,283,283,283,57,322,322,322,322,322,322,57,372,372,372,372,57,428,428,428,57,475,57,57,57,57,57,57,57,57,57,57,57,6,332,332,332,332,332,67,382,382,382,382,67,435,435,67,479,67,67,67,67,67,67,67,67,67,67,6,392,392,392,79,442,442,79,79,79,79,79,79,79,79,79,79,79,6,448,92,92,92,92,92,92,92,92,92,92,6,106,106,106,106,106,106,106,106,106,6,121,121,121,121,121,121,121,6,138,138,138,138,138,138,6,153,153,153,153,6,165,165,165,6,174,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [0,859,859,859,859,859,767,860,860,860,860,767,866,866,767,872,767,767,767,767,767,767,767,501,861,861,861,768,867,867,768,768,768,768,768,768,768,501,870,773,773,773,773,773,773,773,501,789,789,789,789,789,501,825,825,825,825,501,851,851,501,858,501,501,501,501,501,501,501,501,179,862,862,862,769,868,769,769,769,769,769,769,769,502,871,774,774,774,774,774,774,502,790,790,790,790,790,502,826,826,826,502,852,852,502,502,502,502,502,502,502,502,502,179,778,778,778,778,778,778,506,794,794,794,794,506,830,830,830,506,855,506,506,506,506,506,506,506,506,179,805,805,805,805,517,839,839,517,857,517,517,517,517,517,517,517,517,179,847,847,541,541,541,541,541,541,541,541,179,585,585,585,585,585,585,585,179,654,654,654,654,654,179,725,725,725,725,179,758,758,179,766,179,179,179,179,179,179,179,179,179,179,26,863,863,770,869,770,770,770,770,770,770,503,775,775,775,775,775,775,503,791,791,791,791,503,827,827,827,503,853,503,503,503,503,503,503,503,503,180,779,779,779,779,779,507,795,795,795,795,507,831,831,507,856,507,507,507,507,507,507,507,507,180,806,806,806,518,840,840,518,518,518,518,518,518,518,518,180,848,542,542,542,542,542,542,542,542,180,586,586,586,586,586,586,180,655,655,655,655,655,180,726,726,726,180,759,759,180,180,180,180,180,180,180,180,180,180,26,782,782,782,782,782,510,798,798,798,510,834,834,510,510,510,510,510,510,510,510,183,809,809,809,521,843,521,521,521,521,521,521,521,521,183,850,545,545,545,545,545,545,545,183,589,589,589,589,589,589,183,658,658,658,658,183,729,729,729,183,762,183,183,183,183,183,183,183,183,183,183,26,816,816,528,846,528,528,528,528,528,528,528,190,552,552,552,552,552,552,552,190,596,596,596,596,596,190,665,665,665,665,190,736,736,190,765,190,190,190,190,190,190,190,190,190,26,565,565,565,565,565,565,203,609,609,609,609,609,203,678,678,678,203,745,745,203,203,203,203,203,203,203,203,203,203,26,629,629,629,629,223,694,694,694,223,753,223,223,223,223,223,223,223,223,223,26,711,711,252,757,252,252,252,252,252,252,252,252,252,26,291,291,291,291,291,291,291,291,26,341,341,341,341,341,341,341,26,398,398,398,398,398,26,450,450,450,450,26,486,486,26,500,26,26,26,26,26,26,26,26,26,26,26,7,864,864,771,771,771,771,771,771,771,504,776,776,776,776,776,504,792,792,792,792,504,828,828,504,854,504,504,504,504,504,504,504,504,181,780,780,780,780,780,508,796,796,796,508,832,832,508,508,508,508,508,508,508,508,181,807,807,807,519,841,519,519,519,519,519,519,519,519,181,849,543,543,543,543,543,543,543,181,587,587,587,587,587,587,181,656,656,656,656,181,727,727,727,181,760,181,181,181,181,181,181,181,181,181,181,27,783,783,783,783,511,799,799,799,511,835,511,511,511,511,511,511,511,511,184,810,810,522,844,522,522,522,522,522,522,522,184,546,546,546,546,546,546,546,184,590,590,590,590,590,184,659,659,659,659,184,730,730,184,763,184,184,184,184,184,184,184,184,184,27,817,817,529,529,529,529,529,529,529,529,191,553,553,553,553,553,553,191,597,597,597,597,597,191,666,666,666,191,737,737,191,191,191,191,191,191,191,191,191,191,27,566,566,566,566,566,566,204,610,610,610,610,204,679,679,679,204,746,204,204,204,204,204,204,204,204,204,27,630,630,630,630,224,695,695,224,754,224,224,224,224,224,224,224,224,224,27,712,712,253,253,253,253,253,253,253,253,253,27,292,292,292,292,292,292,292,292,27,342,342,342,342,342,342,27,399,399,399,399,399,27,451,451,451,27,487,487,27,27,27,27,27,27,27,27,27,27,27,27,7,786,786,786,786,514,802,802,514,838,514,514,514,514,514,514,514,187,813,813,525,525,525,525,525,525,525,525,187,549,549,549,549,549,549,187,593,593,593,593,593,187,662,662,662,187,733,733,187,187,187,187,187,187,187,187,187,187,30,820,532,532,532,532,532,532,532,194,556,556,556,556,556,556,194,600,600,600,600,194,669,669,669,194,740,194,194,194,194,194,194,194,194,194,30,569,569,569,569,569,207,613,613,613,613,207,682,682,207,749,207,207,207,207,207,207,207,207,207,30,633,633,633,227,698,698,227,227,227,227,227,227,227,227,227,30,715,256,256,256,256,256,256,256,256,256,30,295,295,295,295,295,295,295,30,345,345,345,345,345,345,30,402,402,402,402,30,454,454,454,30,490,30,30,30,30,30,30,30,30,30,30,30,7,824,537,537,537,537,537,537,537,199,561,561,561,561,561,199,605,605,605,605,199,674,674,199,744,199,199,199,199,199,199,199,199,199,35,574,574,574,574,574,212,618,618,618,212,687,687,212,212,212,212,212,212,212,212,212,35,638,638,638,232,703,232,232,232,232,232,232,232,232,232,35,719,261,261,261,261,261,261,261,261,35,300,300,300,300,300,300,300,35,350,350,350,350,350,35,407,407,407,407,35,459,459,35,494,35,35,35,35,35,35,35,35,35,35,35,7,580,580,580,580,218,624,624,624,218,692,218,218,218,218,218,218,218,218,218,41,644,644,238,707,238,238,238,238,238,238,238,238,41,267,267,267,267,267,267,267,267,41,306,306,306,306,306,306,41,356,356,356,356,356,41,413,413,413,41,465,465,41,41,41,41,41,41,41,41,41,41,41,7,651,651,246,246,246,246,246,246,246,246,246,49,275,275,275,275,275,275,275,49,314,314,314,314,314,314,49,364,364,364,364,49,421,421,421,49,471,49,49,49,49,49,49,49,49,49,49,49,7,284,284,284,284,284,284,284,58,323,323,323,323,323,58,373,373,373,373,58,429,429,58,476,58,58,58,58,58,58,58,58,58,58,7,333,333,333,333,333,68,383,383,383,68,436,436,68,68,68,68,68,68,68,68,68,68,68,7,393,393,393,80,443,80,80,80,80,80,80,80,80,80,80,7,449,93,93,93,93,93,93,93,93,93,93,7,107,107,107,107,107,107,107,107,7,122,122,122,122,122,122,122,7,139,139,139,139,139,7,154,154,154,154,7,166,166,7,175,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [865,772,772,772,772,772,772,505,777,777,777,777,777,505,793,793,793,505,829,829,505,505,505,505,505,505,505,505,182,781,781,781,781,509,797,797,797,509,833,509,509,509,509,509,509,509,509,182,808,808,520,842,520,520,520,520,520,520,520,182,544,544,544,544,544,544,544,182,588,588,588,588,588,182,657,657,657,657,182,728,728,182,761,182,182,182,182,182,182,182,182,182,28,784,784,784,784,512,800,800,512,836,512,512,512,512,512,512,512,185,811,811,523,523,523,523,523,523,523,523,185,547,547,547,547,547,547,185,591,591,591,591,591,185,660,660,660,185,731,731,185,185,185,185,185,185,185,185,185,185,28,818,530,530,530,530,530,530,530,192,554,554,554,554,554,554,192,598,598,598,598,192,667,667,667,192,738,192,192,192,192,192,192,192,192,192,28,567,567,567,567,567,205,611,611,611,611,205,680,680,205,747,205,205,205,205,205,205,205,205,205,28,631,631,631,225,696,696,225,225,225,225,225,225,225,225,225,28,713,254,254,254,254,254,254,254,254,254,28,293,293,293,293,293,293,293,28,343,343,343,343,343,343,28,400,400,400,400,28,452,452,452,28,488,28,28,28,28,28,28,28,28,28,28,28,8,787,787,787,515,803,803,515,515,515,515,515,515,515,515,188,814,526,526,526,526,526,526,526,188,550,550,550,550,550,550,188,594,594,594,594,188,663,663,663,188,734,188,188,188,188,188,188,188,188,188,31,821,533,533,533,533,533,533,533,195,557,557,557,557,557,195,601,601,601,601,195,670,670,195,741,195,195,195,195,195,195,195,195,195,31,570,570,570,570,570,208,614,614,614,208,683,683,208,208,208,208,208,208,208,208,208,31,634,634,634,228,699,228,228,228,228,228,228,228,228,228,31,716,257,257,257,257,257,257,257,257,31,296,296,296,296,296,296,296,31,346,346,346,346,346,31,403,403,403,403,31,455,455,31,491,31,31,31,31,31,31,31,31,31,31,31,8,538,538,538,538,538,538,200,562,562,562,562,562,200,606,606,606,200,675,675,200,200,200,200,200,200,200,200,200,36,575,575,575,575,213,619,619,619,213,688,213,213,213,213,213,213,213,213,213,36,639,639,233,704,233,233,233,233,233,233,233,233,36,262,262,262,262,262,262,262,262,36,301,301,301,301,301,301,36,351,351,351,351,351,36,408,408,408,36,460,460,36,36,36,36,36,36,36,36,36,36,36,8,581,581,581,581,219,625,625,219,693,219,219,219,219,219,219,219,219,42,645,645,239,239,239,239,239,239,239,239,239,42,268,268,268,268,268,268,268,42,307,307,307,307,307,307,42,357,357,357,357,42,414,414,414,42,466,42,42,42,42,42,42,42,42,42,42,42,8,652,247,247,247,247,247,247,247,247,50,276,276,276,276,276,276,276,50,315,315,315,315,315,50,365,365,365,365,50,422,422,50,472,50,50,50,50,50,50,50,50,50,50,8,285,285,285,285,285,285,59,324,324,324,324,324,59,374,374,374,59,430,430,59,59,59,59,59,59,59,59,59,59,59,8,334,334,334,334,69,384,384,384,69,437,69,69,69,69,69,69,69,69,69,69,8,394,394,81,444,81,81,81,81,81,81,81,81,81,81,8,94,94,94,94,94,94,94,94,94,8,108,108,108,108,108,108,108,108,8,123,123,123,123,123,123,8,140,140,140,140,140,8,155,155,155,8,167,167,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [788,788,788,516,804,516,516,516,516,516,516,516,189,815,527,527,527,527,527,527,527,189,551,551,551,551,551,189,595,595,595,595,189,664,664,189,735,189,189,189,189,189,189,189,189,189,32,534,534,534,534,534,534,196,558,558,558,558,558,196,602,602,602,196,671,671,196,196,196,196,196,196,196,196,196,32,571,571,571,571,209,615,615,615,209,684,209,209,209,209,209,209,209,209,209,32,635,635,229,700,229,229,229,229,229,229,229,229,32,258,258,258,258,258,258,258,258,32,297,297,297,297,297,297,32,347,347,347,347,347,32,404,404,404,32,456,456,32,32,32,32,32,32,32,32,32,32,32,9,539,539,539,539,539,539,201,563,563,563,563,201,607,607,607,201,676,201,201,201,201,201,201,201,201,201,37,576,576,576,576,214,620,620,214,689,214,214,214,214,214,214,214,214,37,640,640,234,234,234,234,234,234,234,234,234,37,263,263,263,263,263,263,263,37,302,302,302,302,302,302,37,352,352,352,352,37,409,409,409,37,461,37,37,37,37,37,37,37,37,37,37,37,9,582,582,582,220,626,626,220,220,220,220,220,220,220,220,220,43,646,240,240,240,240,240,240,240,240,43,269,269,269,269,269,269,269,43,308,308,308,308,308,43,358,358,358,358,43,415,415,43,467,43,43,43,43,43,43,43,43,43,43,9,653,248,248,248,248,248,248,248,248,51,277,277,277,277,277,277,51,316,316,316,316,316,51,366,366,366,51,423,423,51,51,51,51,51,51,51,51,51,51,51,9,286,286,286,286,286,286,60,325,325,325,325,60,375,375,375,60,431,60,60,60,60,60,60,60,60,60,60,9,335,335,335,335,70,385,385,70,438,70,70,70,70,70,70,70,70,70,70,9,395,395,82,82,82,82,82,82,82,82,82,82,9,95,95,95,95,95,95,95,95,95,9,109,109,109,109,109,109,109,9,124,124,124,124,124,124,9,141,141,141,141,9,156,156,156,9,168,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [540,540,540,540,540,202,564,564,564,564,202,608,608,202,677,202,202,202,202,202,202,202,202,38,577,577,577,215,621,621,215,215,215,215,215,215,215,215,215,38,641,235,235,235,235,235,235,235,235,38,264,264,264,264,264,264,264,38,303,303,303,303,303,38,353,353,353,353,38,410,410,38,462,38,38,38,38,38,38,38,38,38,38,10,583,583,583,221,627,221,221,221,221,221,221,221,221,44,647,241,241,241,241,241,241,241,241,44,270,270,270,270,270,270,44,309,309,309,309,309,44,359,359,359,44,416,416,44,44,44,44,44,44,44,44,44,44,44,10,249,249,249,249,249,249,249,52,278,278,278,278,278,278,52,317,317,317,317,52,367,367,367,52,424,52,52,52,52,52,52,52,52,52,52,10,287,287,287,287,287,61,326,326,326,326,61,376,376,61,432,61,61,61,61,61,61,61,61,61,61,10,336,336,336,71,386,386,71,71,71,71,71,71,71,71,71,71,10,396,83,83,83,83,83,83,83,83,83,83,10,96,96,96,96,96,96,96,96,10,110,110,110,110,110,110,110,10,125,125,125,125,125,10,142,142,142,142,10,157,157,10,169,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [584,584,222,628,222,222,222,222,222,222,222,222,45,242,242,242,242,242,242,242,45,271,271,271,271,271,271,45,310,310,310,310,45,360,360,360,45,417,45,45,45,45,45,45,45,45,45,45,11,250,250,250,250,250,250,250,53,279,279,279,279,279,53,318,318,318,318,53,368,368,53,425,53,53,53,53,53,53,53,53,53,53,11,288,288,288,288,288,62,327,327,327,62,377,377,62,62,62,62,62,62,62,62,62,62,11,337,337,337,72,387,72,72,72,72,72,72,72,72,72,72,11,397,84,84,84,84,84,84,84,84,84,11,97,97,97,97,97,97,97,97,11,111,111,111,111,111,111,11,126,126,126,126,126,11,143,143,143,11,158,158,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [251,251,251,251,251,251,54,280,280,280,280,280,54,319,319,319,54,369,369,54,54,54,54,54,54,54,54,54,54,12,289,289,289,289,63,328,328,328,63,378,63,63,63,63,63,63,63,63,63,63,12,338,338,73,388,73,73,73,73,73,73,73,73,73,12,85,85,85,85,85,85,85,85,85,12,98,98,98,98,98,98,98,12,112,112,112,112,112,112,12,127,127,127,127,12,144,144,144,12,159,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [290,290,290,290,64,329,329,64,379,64,64,64,64,64,64,64,64,64,13,339,339,74,74,74,74,74,74,74,74,74,74,13,86,86,86,86,86,86,86,86,13,99,99,99,99,99,99,99,13,113,113,113,113,113,13,128,128,128,128,13,145,145,13,160,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [340,75,75,75,75,75,75,75,75,75,14,87,87,87,87,87,87,87,87,14,100,100,100,100,100,100,14,114,114,114,114,114,14,129,129,129,14,146,146,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [88,88,88,88,88,88,88,15,101,101,101,101,101,101,15,115,115,115,115,15,130,130,130,15,147,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [102,102,102,102,102,16,116,116,116,116,16,131,131,16,148,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [117,117,117,17,132,132,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [133,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [20,20,20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,0]
  | 25 => [23,23,23,23,0]
  | 26 => [24,24,0]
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
  | 80 => []
  | 81 => [0]
  | _ => []


end ToroidalSide81Irreducible
end

section
namespace ToroidalSide81Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide81Irreducible
end

section
namespace ToroidalSide81Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
end ToroidalSide81Irreducible
end

section
namespace ToroidalSide81Irreducible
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
end ToroidalSide81Irreducible
end

section
namespace ToroidalSide81Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock54 : gateBlock 54=true := by decide +kernel
end ToroidalSide81Irreducible
end

section
namespace ToroidalSide81Irreducible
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

private theorem gateBlocks_27_41 (b : ℕ) (low : 27 ≤ b) (high : b < 41) : gateBlock b=true := by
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
  · exact gateBlock40

private theorem gateBlocks_41_55 (b : ℕ) (low : 41 ≤ b) (high : b < 55) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock54

private theorem gateBlocks_27_55 (b : ℕ) (low : 27 ≤ b) (high : b < 55) : gateBlock b=true := by
  by_cases bound : b < 41
  · exact gateBlocks_27_41 b low bound
  · exact gateBlocks_41_55 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 55) : gateBlock b=true := by
  by_cases bound : b < 27
  · exact gateBlocks_0_27 b low bound
  · exact gateBlocks_27_55 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 873:=hi
  have group:=gateBlocks (i/16) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide81Irreducible
end

section
namespace ToroidalSide81Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 81 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 40 2 0 81

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 81 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 81 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=81) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 81 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 40 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide81Irreducible
end

section
namespace ToroidalSide81Irreducible
open ToroidalSide81Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 81)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=81 ∧ b*a/81 < width (gateData id).cap 0 0)
  | [],_ => false

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  if s=[9,9,9,9,9,9,9,9,9] then true else canStart s.reverse id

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
  (enum 39 b b (81-b)).map (b::·)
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

private theorem byFirst_72_82 (b : ℕ) (low : 72 ≤ b) (high : b < 82) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_62_82 (b : ℕ) (low : 62 ≤ b) (high : b < 82) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 72
  · exact byFirst_62_72 b low bound
  · exact byFirst_72_82 b (by omega) high

private theorem byFirst_42_82 (b : ℕ) (low : 42 ≤ b) (high : b < 82) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 62
  · exact byFirst_42_62 b low bound
  · exact byFirst_62_82 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 82) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 42
  · exact byFirst_2_42 b low bound
  · exact byFirst_42_82 b (by omega) high

private theorem launch (s : List ℕ) (mem : s∈profiles) : ∃id,rootOK s id=true := by
  unfold profiles at mem
  rw [enum, if_neg (by decide)] at mem
  obtain ⟨b,hb,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨less,ok⟩ := List.mem_filter.mp hb
  have lo : 2 ≤ b := (of_decide_eq_true ok).1
  exact cover_mem (initial b) (origins b) (byFirst b lo (List.mem_range.mp less)) s here

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) (ne : s ≠ [9,9,9,9,9,9,9,9,9]) :
    ∃w,w.Perm s ∧ Wins w [81,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  rw [rootOK, if_neg ne] at h
  generalize s.reverse = w at h ⊢
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 81 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=81 ∧
      b*a/81 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide81Irreducible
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
namespace ToroidalSide81Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 81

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

end ToroidalSide81Strong
end

section
namespace ToroidalSide81Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 81 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [81,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[81,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [81,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide81Strong
end

section
namespace Tor81
open Finset

abbrev K := Fin 81

private def full (A : Finset K) : Finset K :=
  A.biUnion (fun a => A.image (fun b => a-b))

def dif (A : Finset K) : Finset K := (full A).erase 0

private theorem mem_full (A : Finset K) (d : K) :
    d ∈ full A ↔ ∃ a ∈ A, ∃ b ∈ A, a-b=d := by
  simp only [full, mem_biUnion, mem_image]

theorem mem_dif (A : Finset K) (d : K) :
    d ∈ dif A ↔ d ≠ 0 ∧ ∃ a ∈ A, ∃ b ∈ A, a-b=d := by
  rw [dif, mem_erase, mem_full]

private theorem zero_full (A : Finset K) (size : A.card=9) : (0 : K) ∈ full A := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
  exact (mem_full A 0).mpr ⟨a,ha,a,ha,sub_self a⟩

private def diffAt (A : Finset K) (b : K) := A.image (fun x => x-b)

private theorem diffAt_card (A : Finset K) (b : K) : (diffAt A b).card=A.card := by
  unfold diffAt
  apply card_image_iff.mpr
  intro x _ y _ eq
  change x-b = y-b at eq
  calc
    x = (x-b)+b := (sub_add_cancel _ _).symm
    _ = (y-b)+b := by rw [eq]
    _ = y := sub_add_cancel _ _

private theorem diffAt_sub (A : Finset K) (b : K) (hb : b ∈ A) : diffAt A b ⊆ full A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_full A _).mpr ⟨y,hy,b,hb,rfl⟩

theorem low (A : Finset K) (size : A.card=9) : 8 ≤ (dif A).card := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
  have many := card_le_card (diffAt_sub A a ha)
  rw [diffAt_card, size] at many
  have cnt := card_erase_add_one (zero_full A size)
  unfold dif
  omega

private theorem overlap (A : Finset K) (size : A.card=9) (cap : (full A).card ≤ 10)
    (d : K) (hd : d ∈ full A) : 8 ≤ (A.filter (fun z => z+d ∈ A)).card := by
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_full A d).mp hd
  have limit := (card_le_card (union_subset (diffAt_sub A a ha) (diffAt_sub A b hb))).trans cap
  have count := card_union_add_card_inter (diffAt A a) (diffAt A b)
  rw [diffAt_card, diffAt_card, size] at count
  let P := A.filter (fun z => z+(a-b) ∈ A)
  have inside : diffAt A a ∩ diffAt A b ⊆ diffAt P b := by
    intro w hw
    obtain ⟨left,right⟩ := mem_inter.mp hw
    obtain ⟨x,hx,ex⟩ := mem_image.mp left
    obtain ⟨y,hy,ey⟩ := mem_image.mp right
    have eq : y+(a-b)=x := calc
      _ = (y-b)+a := by abel
      _ = (x-a)+a := by rw [ey,ex]
      _ = x := sub_add_cancel _ _
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,eq.symm ▸ hx⟩,ey⟩
  have bound := card_le_card inside
  rw [diffAt_card] at bound
  change 8 ≤ P.card
  omega

set_option maxHeartbeats 0 in
private theorem to27 : ∀ d : K, d ≠ 0 → ∃ m : Fin 55, m.val • d = (27 : K) := by
  decide +kernel

theorem small (A : Finset K) (size : A.card=9) (cap : (dif A).card ≤ 9) :
    (27 : K) ∈ dif A := by
  have hz := zero_full A size
  have bound : (full A).card ≤ 10 := by
    unfold dif at cap
    have := card_erase_add_one hz
    omega
  have closed (d e : K) (hd : d ∈ full A) (he : e ∈ full A) : d-e ∈ full A := by
    let P := A.filter (fun z => z+d ∈ A)
    let Q := A.filter (fun z => z+e ∈ A)
    have cp : 8 ≤ P.card := overlap A size bound d hd
    have cq : 8 ≤ Q.card := overlap A size bound e he
    have inc : P ∪ Q ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
    have lim := card_le_card inc
    have cnt := card_union_add_card_inter P Q
    obtain ⟨z,hz'⟩ := card_pos.mp (by omega : 0 < (P ∩ Q).card)
    obtain ⟨left,right⟩ := mem_inter.mp hz'
    exact (mem_full A _).mpr ⟨z+d,(mem_filter.mp left).2,z+e,(mem_filter.mp right).2,by abel⟩
  have many := low A size
  obtain ⟨d,hd⟩ := card_pos.mp (by omega : 0 < (dif A).card)
  obtain ⟨nz,mem⟩ := mem_erase.mp hd
  have mult (m : ℕ) : m • d ∈ full A := by
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      simpa only [zero_sub,sub_neg_eq_add,succ_nsmul] using closed _ _ ih (closed _ _ hz mem)
  obtain ⟨m,eq⟩ := to27 d nz
  exact mem_erase.mpr ⟨by decide,eq ▸ mult m.val⟩

end Tor81

namespace Tor81
open Finset

theorem meet (A : K → Finset K) (I : Finset K) (num : I.card = 9)
    (size : ∀ i ∈ I, (A i).card = 9) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ ∃ d : K, d ∈ dif (A i) ∧ d ∈ dif (A j) := by
  classical
  by_contra no
  have apart : (↑I : Set K).PairwiseDisjoint (fun i => dif (A i)) := by
    intro i hi j hj ne
    exact disjoint_left.mpr (fun d hd he => no ⟨i,hi,j,hj,ne,d,hd,he⟩)
  have cap : (∑ i ∈ I, (dif (A i)).card) ≤ 81 := by
    rw [← card_biUnion apart]
    exact (card_le_univ _).trans (by simp [K])
  obtain ⟨i,hi,least⟩ := I.exists_min_image (fun j => (dif (A j)).card)
    (card_pos.mp (by omega : 0 < I.card))
  have rest : 80 ≤ ∑ j ∈ I.erase i, (dif (A j)).card := by
    calc
      80 = ∑ _j ∈ I.erase i, (10 : ℕ) := by
        rw [sum_const, card_erase_of_mem hi, num, nsmul_eq_mul]
        decide
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        by_contra! lt
        have cj : (dif (A j)).card ≤ 9 := by omega
        have ci : (dif (A i)).card ≤ 9 := (least j mem).trans cj
        exact no ⟨i,hi,j,mem,ne.symm,27,small _ (size i hi) ci,small _ (size j mem) cj⟩
  have first := low (A i) (size i hi)
  have split := I.sum_erase_add (fun j => (dif (A j)).card) hi
  omega

end Tor81

namespace Tor81

open Finset

theorem gap (A B : Finset K) (a : A.card = 9) (b : B.card = 9) (d : K)
    (da : d ∈ dif A) (db : d ∈ dif B) : ∃ z : K, ∀ y ∈ A, y-z ∉ B := by
  obtain ⟨nonzero,a₁,h₁,a₂,h₂,eA⟩ := (mem_dif A d).mp da
  obtain ⟨_,b₁,h₃,b₂,h₄,eB⟩ := (mem_dif B d).mp db
  have same : a₁-b₁ = a₂-b₂ := calc
    _ = (a₁-a₂)+(a₂-b₁) := by abel
    _ = (b₁-b₂)+(a₂-b₁) := by rw [eA,eB]
    _ = _ := by abel
  let f (p : K × K) := p.1-p.2
  have no : ¬ Set.InjOn f (A ×ˢ B : Finset (K × K)) := by
    intro inj
    have clash := inj (x₁:=(a₁,b₁)) (x₂:=(a₂,b₂)) (mem_product.mpr ⟨h₁,h₃⟩)
      (mem_product.mpr ⟨h₂,h₄⟩) same
    have first : a₁=a₂ := congrArg Prod.fst clash
    exact nonzero (by simpa [first] using eA.symm)
  have le := card_image_le (s:=A ×ˢ B) (f:=f)
  have strict := lt_of_le_of_ne le (fun eq => no (card_image_iff.mp eq))
  rw [card_product,a,b] at strict
  have small : ((A ×ˢ B).image f).card < (univ : Finset K).card := by
    rw [card_univ,Fintype.card_fin]
    exact strict
  obtain ⟨z,_,free⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨z,?_⟩
  intro y hy hit
  exact free (mem_image.mpr ⟨(y,y-z),mem_product.mpr ⟨hy,hit⟩,
    by change y-(y-z)=z; abel⟩)

end Tor81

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
    (free:∃z:K,hits (A i) (A j) z=0) :
    ∃B:K→Finset K, (∑k,(B k).card)=(∑k,(A k).card) ∧
      (univ.filter (fun k=>(B k).Nonempty)).card < (univ.filter (fun k=>(A k).Nonempty)).card ∧
      (∀k,(B k).Nonempty→2 ≤ (A i).card→(∀u,(A u).Nonempty→2 ≤ (A u).card)→2 ≤ (B k).card) ∧
      ∀v:K→K,∃w:K→K,load A w=load B v := by
  classical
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
      (∀i j,i≠j→(A i).Nonempty→(A j).Nonempty→∀z:K,hits (A i) (A j) z ≠ 0)→
      ∃v:K→K,G (load A v)) (A:K→Finset K) (mass:(∑i,(A i).card)=Fintype.card K)
    (two:∀i,(A i).Nonempty→2 ≤ (A i).card) : ∃v:K→K,G (load A v) := by
  classical
  let size (X:K→Finset K):=(univ.filter (fun k=>(X k).Nonempty)).card
  generalize e:size A=s
  induction s using Nat.strong_induction_on generalizing A with
  | h s ih =>
    by_cases stop:∀i j,i≠j→(A i).Nonempty→(A j).Nonempty→∀z:K,hits (A i) (A j) z ≠ 0
    · exact irreducible A mass two stop
    · push Not at stop
      obtain ⟨i,j,ij,hi,hj,z,zero⟩:=stop
      obtain ⟨B,sz,less,lower,lift⟩:=merge_pair A i j ij hi hj ⟨z,zero⟩
      have smaller:size B < s:=e ▸ less
      obtain ⟨v,hv⟩:=ih (size B) smaller B (sz.trans mass) (fun k h=> lower k h (two i hi) two) rfl
      obtain ⟨w,eq⟩:=lift v
      exact ⟨w,by rwa [eq]⟩
end ToroidalSide50Merge
end

section
namespace ToroidalSide81Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide81Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→81 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 81 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,s ≠ [9,9,9,9,9,9,9,9,9] → ∃w,w.Perm s ∧ Wins w [81,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=81)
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
  change c.sum=81 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 81 ≤ x*y) := by
    rw [eq]
    apply sizes_pairwise _ _ (p.nodup_iff.mpr C.nodup_toList)
    intro i hi j hj ne
    have h : (∑ _z:K, 1) ≤ ∑ z:K,hits (B i) (B j) z :=
      sum_le_sum (fun z _ => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (separated i j ne (on i hi) (on j hj) z)))
    rw [sum_hits] at h
    simpa [f,K] using h
  have mem := listed s (order.sum_eq.trans data.1) (fun x h=> data.2 _ (order.mem_iff.mp h)) sorted large
  have diff : s ≠ [9,9,9,9,9,9,9,9,9] := by
    intro same
    have num : C.card = 9 := by
      have eqLen := order.length_eq
      rw [same] at eqLen
      simpa only [c,List.length_map,length_toList,List.length_cons,List.length_nil] using eqLen.symm
    have count : ∀ i∈C, (B i).card=9 := by
      intro i hi
      have hc : f i ∈ c := List.mem_map_of_mem (mem_toList.mpr hi)
      have hs := order.mem_iff.mpr hc
      rw [same] at hs
      simpa [f] using hs
    obtain ⟨i,hi,j,hj,ne,d,di,dj⟩ := Tor81.meet B C num count
    obtain ⟨z,free⟩ := Tor81.gap (B i) (B j) (count i hi) (count j hj) d di dj
    apply separated i j ne (mem_filter.mp hi).2 (mem_filter.mp hj).2 z
    unfold hits
    rw [card_eq_zero]
    ext y
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun pair => free y pair.1 pair.2
  obtain ⟨w,ord,win⟩:=winner s mem diff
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=81)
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

end ToroidalSide81Irreducible
end

section
namespace ToroidalSide81Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide81Strong
theorem shape81 (A : K→Finset K) (mass : (∑i,(A i).card)=81)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide81Irreducible
end
end ToroidalR8Vertical81

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  ToroidalR8Vertical81.ToroidalSide81Irreducible.shape81
