import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 87 by 87 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical87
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
namespace ToroidalSide87Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (87*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 87+15 ∧ 3*(3*t+4*q) ≤ 87+8 ∧ 3*p+2*(3*t+4*q) ≤ 87+1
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

end ToroidalSide87Strong
end

section
namespace ToroidalSide87Irreducible
open ToroidalSide87Strong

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
  let y:=87-r-2*p-3*t-4*q
  [87-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=87-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 87 ∧ (q=0 ∨ bound < 87*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 87*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 87*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((87*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(87*(e:ℤ)-a*x)+(b:ℤ)*(87*f-a*y)+(c:ℤ)*(87*g-a*p)+(d:ℤ)*(87*k-a*t)+(u:ℤ)*(87*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=87-(a+rest.sum)-2*p-3*t-4*q
  let x:=87-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 87 ∧ (q=0 ∨ bound < 87*u) := of_decide_eq_true ok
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
  have sc : 87*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((87*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 87*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 87*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [87-a,a,0,0,0]) : Wins (a::rest) [87,0,0,0,0] := by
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
  change Wins rest [87-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=87)
    (later : ∀ f : ℕ, f ≤ b*a/87 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [87,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 87-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 87*f ≤ b*a := by
    change score 4 b [87-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((87*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [87-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [87-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [87] [87,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,87,0,0,0] = true)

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
end ToroidalSide87Irreducible

end

section
namespace ToroidalSide87Irreducible
set_option maxRecDepth 16000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,1,2,0),(1,2,1,0),(1,2,3,0),(1,1,1,10),(1,1,1,9),(1,1,1,11),(1,1,1,5),(1,2,2,0),(1,1,1,8),(1,1,1,12),(1,1,1,6),(1,2,0,0),(1,1,1,7),(1,1,1,13),(1,1,7,0),(1,1,1,14),(1,1,1,4),(1,1,1,15),(1,2,1,9),(1,2,1,11),(1,2,1,10),(1,1,8,0),(1,2,1,12),(1,1,6,0),(1,1,1,16),(1,2,1,8),(1,2,1,7),(1,2,1,13),(1,1,1,17),(1,2,1,6),(1,3,2,0),(1,2,1,5),(1,2,7,0),(1,1,2,9),(1,1,1,18),(1,1,2,12),(1,1,1,19),(1,2,1,14),(1,2,2,10),(1,1,2,11),(1,1,2,10),(1,2,2,9),(1,3,2,8),(1,2,2,6),(1,2,2,8),(1,1,2,8),(1,1,2,7),(1,1,5,0),(1,2,1,15),(1,2,2,11),(1,2,3,12),(1,1,1,20),(1,2,3,10),(1,1,2,6),(1,3,2,5),(1,3,2,10),(1,1,1,21),(1,1,2,13),(1,2,2,12),(1,2,3,11),(1,3,2,12),(1,1,9,0),(1,3,2,7),(1,2,3,9),(1,3,2,14),(1,3,2,11),(1,3,2,9),(1,1,2,5),(1,2,2,5),(1,3,2,6),(1,2,6,0),(1,2,5,0),(1,1,1,24),(1,3,2,17),(1,3,2,15),(1,2,3,13),(1,2,2,14),(1,2,1,16),(1,2,2,7),(1,3,3,6),(1,2,3,15),(1,1,1,25),(1,3,2,13),(1,2,1,4),(2,3,12,0),(1,1,1,22),(1,1,2,14),(1,2,2,13),(1,3,3,12),(1,3,3,9),(1,3,0,0),(1,2,8,0),(1,1,1,23),(1,3,2,19),(1,2,3,8),(293,161,904,0),(1,2,3,14),(1,1,1,27),(1,1,1,26),(1,1,1,32),(1,3,3,0),(1,1,0,6),(1,2,3,5),(1,2,3,6),(2,3,0,0),(316,474,938,0),(275,376,1192,0),(146,219,509,0),(174,1,870,0),(60,82,1,0),(116,145,1,0),(753,927,1869,0),(522,696,1,0),(1,1,2,15),(1,2,2,15),(9028,9028,26492,88505),(522,609,1044,0),(1,1,1,28),(1,1,1,31),(1,3,2,18),(1,3,2,16),(1,2,3,7),(1,3,3,8),(1,1,0,4),(2,5,10,0),(1,1,10,0),(1,2,9,0),(584,269,2147,0),(371,387,1303,0),(107,215,458,0),(167,132,663,0),(656,696,1988,0),(677,681,2059,0),(656,684,1996,0),(636,636,1953,0),(419,534,1344,0),(561,759,1584,0),(261,1,957,0),(608,719,1853,0),(671,889,2096,0),(624,747,1898,0),(26,1,102,0),(78,72,348,0),(130,194,518,0),(183,152,701,0),(195,259,777,0),(105,87,363,0),(190,242,691,0),(195,197,801,0),(18,1,84,0),(71,114,326,0),(56,48,217,0),(212,291,675,0),(124,116,403,0),(176,233,703,0),(347,358,1056,0),(29,58,116,0),(26,1,176,0),(31,12,130,0),(55,36,200,0),(147,156,484,0),(67,65,228,0),(159,220,636,0),(106,159,350,0),(116,232,406,0),(105,213,450,0),(80,1,354,0),(188,376,945,0),(146,287,725,0),(87,1,435,0),(174,200,857,0),(198,300,834,0),(254,358,958,0),(66,127,264,0),(598,713,2217,0),(219,369,830,0),(557,695,1721,0),(168,273,617,0),(475,634,1456,0),(159,195,507,0),(101,106,457,0),(96,190,384,0),(553,442,2101,0),(272,350,1104,0),(466,689,1777,0),(98,92,296,0),(545,778,1872,0),(109,104,328,0),(217,260,859,0),(320,480,1023,0),(221,338,819,0),(396,478,1097,0),(51,76,153,0),(393,568,1316,0),(102,152,306,0),(76,246,445,0),(117,267,642,0),(185,347,717,0),(435,609,1,0),(409,571,1547,0),(383,237,1386,0),(570,701,2280,0),(174,1,696,0),(222,189,866,0),(1079,1268,3620,0),(239,398,876,0),(189,238,616,0),(518,444,1295,0),(261,1,696,0),(657,772,2628,0),(100,150,423,0),(150,300,647,0),(235,463,940,0),(100,166,445,0),(58,116,203,0),(737,1025,2110,0),(348,435,1,0),(737,1025,2023,0),(285,387,753,0),(217,294,665,0),(87,116,1,0),(632,860,1558,0),(913,1259,2518,0),(396,594,1074,0),(15,26,1,0),(133,202,444,0),(263,285,911,0),(12,23,51,0),(84,130,277,0),(44,66,172,0),(75,96,1,0),(162,231,491,0),(14,21,58,0),(92,136,319,0),(141,191,448,0),(44,1,140,0),(145,203,1,0),(54,72,173,0),(72,97,202,0),(145,203,435,0),(66,99,187,0),(226,316,694,0),(113,147,255,0),(37,56,103,0),(145,203,377,0),(349,615,1180,0),(240,308,1,0),(485,672,1334,0),(399,543,1218,0),(128,135,384,0),(245,377,889,0),(521,710,1563,0),(93,129,294,0),(560,749,1404,0),(310,514,975,0),(465,667,1281,0),(482,632,1288,0),(38,59,122,0),(196,242,1,0),(78,119,197,0),(139,183,344,0),(104,150,1,0),(273,334,729,0),(827,969,1,0),(336,561,1,0),(387,500,1286,0),(234,228,703,0),(319,356,904,0),(190,238,553,0),(484,842,3004,0),(781,1042,3566,0),(635,786,2271,0),(486,733,1766,0),(261,290,870,0),(1237,1638,4174,0),(246,369,974,0),(607,1028,2007,0),(378,735,1353,0),(421,543,1230,0),(521,699,1,0),(372,660,1338,0),(359,416,1312,0),(498,553,1594,0),(774,917,2553,0),(401,555,1297,0),(232,232,696,0),(171,204,1,0),(736,1124,319,0),(45369,60492,71,545281),(35997,47499,71,426001),(29749,45724,37701,365793),(35287,48067,31169,414641),(27335,42813,26838,326033),(45227,65533,59072,531649),(32305,41038,48422,377153),(9159,11218,14768,107921),(11000,13750,55,167201),(8800,10010,16170,133761),(1279,1757,527,0),(465,651,434,0),(383,565,380,0),(309,556,355,0),(30885,42245,71,380561),(35997,43310,71,423729),(55451,78242,97341,680465),(406,580,1421,0),(196,261,671,0),(171,235,528,0),(63,59,185,0),(233,277,427,0),(254,358,574,0),(216,306,537,0),(31,1,73,0),(1728,2376,72,18361),(94,109,223,0),(44,67,113,0),(429,622,946,0),(46,76,113,0),(4032,5760,72,43561),(178,217,127,0),(326,400,542,0),(413,540,726,0),(163,257,299,0),(12096,17280,72,133201),(6048,8640,72,65881),(14040,22464,30888,159121),(10368,17280,24192,118801),(2166,2166,6498,30211),(318,360,313,0),(306,388,428,0),(15552,20736,72,171721),(13824,17280,72,148321),(13104,17856,15552,142201),(5415,8664,57,75526),(249,277,282,0),(247,335,342,0),(6912,9504,72,77401),(25920,36360,20160,286201),(10224,14760,4104,111601),(14184,21312,14112,155161),(5643,8436,57,78661),(5700,8550,11457,79516),(466,560,259,0),(120,148,161,0),(520,713,383,0),(260,352,284,0),(491,771,569,0),(15552,20736,72,173881),(27288,37728,25632,303481),(18792,25920,6480,204121),(9792,18792,13608,113761),(3762,4275,57,51301),(7581,10830,57,105736),(449,524,300,0),(676,856,420,0),(164,1,212,0),(11952,13248,72,129961),(7776,9504,72,85321),(23616,32472,20880,263881),(15408,23328,14976,173521),(7581,9747,57,105736),(8607,10545,8322,117991),(243,387,1,0),(480,640,1435,0),(177,273,549,0),(421,577,1520,0),(192,304,701,0),(14235,20440,48618,145125),(255,399,1,0),(466,699,1473,0),(653,991,2075,0),(15987,21316,73,155345),(20002,25258,68766,202357),(417,478,1,0),(344,465,559,0),(696,957,1827,0),(7446,10366,73,73585),(953,1296,2075,0),(240,359,560,0),(29127,37522,73,288205),(16717,26426,51830,179873),(619,970,754,0),(483,655,997,0),(178,272,357,0),(37303,53290,73,381207),(27667,43070,73657,295359),(3304,5074,59,41301),(4307,6785,12921,55343),(857,1154,1583,0),(42632,53290,73,429241),(16206,20075,73,160455),(46428,67671,33069,475231),(42632,58619,69277,437417),(17405,27848,59,221369),(26937,38690,73,283095),(32923,42997,12045,329085),(34821,54750,66065,370987),(13334,20532,59,170157),(17405,27848,34810,223021),(1783,2321,1573,0),(640,996,786,0),(42632,53290,73,433329),(57086,78329,22557,581519),(118114,163958,88695,1191653),(43873,69131,65043,461945),(49786,87454,66576,519177),(1395,45,5850,23955),(518,606,1,0),(337,465,1058,0),(613,1042,2023,0),(470,705,1561,0),(792,1275,2479,0),(296,426,888,0),(483,802,1449,0),(12728,21016,74,121213),(27084,35964,74,242425),(24494,33078,92500,231843),(21090,26566,71558,205869),(366,385,1,0),(681,832,1590,0),(472,632,1090,0),(592,757,1567,0),(888,1332,2287,0),(792,1259,2376,0),(122,201,287,0),(16724,25456,74,157769),(957,1218,1827,0),(1306,1743,2489,0),(470,705,1032,0),(855,1396,2111,0),(38332,54760,74,358827),(48988,77108,122470,477153),(718,819,1032,0),(936,1138,1707,0),(1398,1815,2630,0),(38332,54760,74,361713),(38036,55648,52836,357865),(600,674,1029,0),(1645,2121,2857,0),(1288,1827,2093,0),(43808,54760,74,405965),(61864,84508,72372,581049),(87024,121064,136012,823473),(50024,76442,94054,485811),(29970,43586,59940,291487),(18605,29768,61,214904),(455,630,959,0),(714,852,1404,0),(938,1282,1437,0),(902,1297,1557,0),(1575,2763,2799,0),(18056,21312,74,165465),(67340,95460,33300,634921),(38036,55648,35224,357865),(58090,89762,92574,561809),(19314,34706,32190,189515),(25752,43660,41440,246273),(7076,11224,61,82473),(336,48,1344,5006),(1252,1485,1398,0),(1445,1821,1445,0),(783,957,870,0),(2264,3232,2584,0),(1344,2438,1928,0),(1350,2346,1885,0),(43808,54760,74,409813),(72816,95460,59940,681097),(92500,125652,95016,865801),(45288,67932,59052,432901),(67266,121582,97680,659933),(27454,49580,49580,272247),(27380,43808,43808,260703),(29768,44652,61,345749),(26047,44652,52094,310857),(11163,18605,22326,131639),(119,141,1,0),(135,189,339,0),(47,67,134,0),(11250,15000,75,94201),(121,143,1,0),(66,96,129,0),(71,99,166,0),(11250,15000,75,94801),(3975,6450,8175,35401),(10875,17400,27225,97801),(305,355,493,0),(179,224,334,0),(235,337,509,0),(6150,8850,75,53401),(9750,16125,19500,87301),(202,229,341,0),(252,324,425,0),(153,211,287,0),(3675,5550,75,33001),(21000,29100,22500,181201),(15000,20625,24375,130201),(9225,14475,15600,81901),(6615,10584,63,69049),(106,111,229,0),(124,154,173,0),(482,642,804,0),(4650,6450,75,41401),(3975,5850,75,35701),(18900,25275,20025,162601),(11700,17550,11625,102001),(16575,26550,27675,149101),(1125,75,1875,9901),(522,609,1,0),(651,769,1389,0),(513,659,1172,0),(987,1494,2490,0),(545,872,1458,0),(27968,36024,76,212345),(36252,51376,78280,285077),(533,607,1044,0),(1237,1511,2561,0),(34656,46208,76,267521),(36252,51376,63156,285077),(303,355,563,0),(733,1140,1408,0),(480,602,968,0),(34656,40432,76,261669),(24700,28196,56620,188937),(34656,46208,57760,272537),(39748,55708,71668,317681),(4212,6048,54,45739),(325,380,650,0),(567,798,836,0),(532,666,1064,0),(855,1265,1540,0),(17328,20216,76,131253),(35796,45372,25612,274209),(28880,40432,34656,227393),(11552,17328,17328,91125),(8964,13176,54,97417),(1119,1281,2059,0),(237,323,474,0),(643,1047,1286,0),(17787,23716,77,125511),(2002,2618,77,13861),(15246,25872,36883,117041),(27181,47278,64834,209441),(819,1081,1404,0),(556,826,1022,0),(357,535,713,0),(23177,27643,77,158621),(26565,31878,27874,180951),(20174,29106,28798,146301),(717,853,1,0),(1285,3173,997,0),(805,951,1,0),(965,1298,846,0),(3402,8213,2790,0),(813,2826,632,0),(896,2264,510,0),(887,1030,1756,0),(725,1020,342,0),(2454,3534,1302,0),(2008,6003,1575,0),(1,2,1,17),(49000,78400,70,733041),(18550,26950,70,267751),(73780,130620,58660,1101941),(1,2,2,16),(34300,71050,17150,512891),(60830,144760,37730,903211),(27020,49840,51030,399841),(858,1078,419,0),(944,1086,1261,0),(1984,2772,952,0),(1197,1860,1191,0),(540,993,477,0),(1800,4691,1424,0),(32021,51191,71,448721),(18389,24211,71,240833),(21655,28613,71,280593),(22436,36139,31311,308993),(52398,100181,23146,721361),(28542,66811,43736,415777),(45369,100820,30246,629345),(32731,90383,25418,456673),(18531,71,47783,269233),(13419,13206,31311,187441),(1,3,2,21),(423,480,328,0),(993,1340,487,0),(832,987,400,0),(661,1069,503,0),(437,603,290,0),(422,1111,256,0),(728,1728,516,0),(119,539,204,0),(19,1,50,0),(5040,9504,72,69841),(1584,2016,72,19081),(7776,9792,72,92161),(27936,41904,27936,349201),(8352,14688,10368,108001),(44784,122976,29376,581761),(14688,36288,11232,189361),(35136,112392,29664,453961),(4968,7776,12816,67321),(1,3,2,20),(2341,2853,963,0),(948,1015,682,0),(1299,1909,723,0),(558,707,454,0),(3148,5180,1942,0),(247,680,431,0),(89,379,155,0),(168,655,276,0),(33799,48326,73,395515),(1971,2336,73,21463),(34821,39712,73,368943),(56502,74898,48910,629553),(63218,79570,59495,685763),(77015,123078,38398,879943),(34675,64605,18834,401647),(74679,196808,78329,931043),(56356,127750,41902,668389),(117238,373030,101251,1417515),(50881,140598,46866,609113),(41391,66576,103879,518155),(1,2,3,16),(531,59,1711,8331),(1395,4275,45,29709),(1949,2204,1231,0),(1041,1298,724,0),(2024,2907,1334,0),(744,1330,688,0),(1890,4669,2676,0),(1147,4235,1793,0),(187,1311,437,0),(64084,83324,68820,656085),(86358,99974,63788,835979),(48100,72224,33892,502165),(112776,149184,82806,1122655),(100344,163540,84064,1054353),(59348,198172,34336,673401),(19166,49136,16058,210679),(84138,278980,168276,1004329),(49950,118178,116328,576239),(10080,30000,10080,179791),(1,3,3,18),(672,48,3168,12533),(509,665,540,0),(686,746,420,0),(488,616,315,0),(117,364,175,0),(119,268,154,0),(230,889,479,0),(290,1015,435,0),(121,849,241,0),(12150,16125,6075,111301),(16275,19575,9075,143101),(27900,41625,26625,264601),(15975,30000,11100,155101),(50625,129375,52500,522601),(36150,85350,26100,359401),(18975,57900,35025,207301),(9225,42450,17250,100801),(2646,3969,63,30493),(5859,9828,4347,68293),(126,756,1134,2569),(3723,12444,8109,59629),(1224,3315,4947,19657),(663,51,2652,10453),(663,663,2601,10249),(1053,3705,39,22069),(234,663,2535,5053),(1053,39,7839,23437),(2311,2817,1420,0),(390,453,390,0),(922,1423,634,0),(1974,4083,2538,0),(1131,2276,1289,0),(870,3045,1305,0),(920,2821,1139,0),(315,1671,557,0),(168,903,419,0),(112632,145920,77672,922945),(53580,65968,37164,427197),(70072,113848,52896,601085),(91428,250952,152380,896193),(50236,204136,80484,482373),(12805,15925,65,124411),(33800,42250,65,324611),(30810,44460,3120,304591),(17355,25090,19435,173031),(21580,45565,17030,227371),(39455,106600,35620,426141),(41925,177450,112060,518376),(1,3,3,14),(23166,85590,37206,314271),(2322,54,7776,30933),(4644,9288,15498,61821),(1566,9396,7182,24993),(1242,54,4212,16688),(6880,23220,23220,115941),(11438,44978,29111,202500),(387,516,7611,9043),(1376,43,8084,24157),(4128,4128,23693,70984),(224,1440,32,5677),(672,32,8832,17623),(835,939,699,0),(495,687,386,0),(504,959,548,0),(933,1628,933,0),(730,1982,884,0),(177,804,357,0),(180,890,370,0),(83314,97405,58212,598291),(84469,121506,47355,626011),(115808,208978,70532,891661),(48741,117425,75768,422731),(4928,22946,43582,76301),(25949,96019,39039,227921),(8316,59675,20020,79311),(13936,14941,67,114571),(31959,41205,4020,271351),(31423,40401,31423,267331),(24254,36381,22512,213061),(20636,48508,16482,192961),(3149,15343,18023,42881),(8777,37989,29815,105191),(3015,20100,7839,34171),(8777,67,32227,96551),(12654,61218,49077,171001),(4617,32433,14877,57621),(1,3,3,15),(6486,23077,23077,92171),(7755,33417,12784,111431),(5217,47,24487,73351),(5217,5217,24017,71941),(5076,27777,46107,93091),(4747,47,23077,69131),(1998,9102,37,36301),(1813,8732,37,34831),(999,6327,2997,18901),(333,37,3182,6311),(999,999,9287,18521),(459,27,13527,13511),(472,533,307,0),(295,707,288,0),(177,791,337,0),(173,745,298,0),(234,1052,409,0),(7,1,37,0),(12168,14040,6552,75817),(23244,34164,18876,154909),(1794,7254,2574,14743),(8346,27690,11232,66457),(5616,39936,17160,51553),(2964,19890,6630,26443),(1,1,0,7),(4761,6900,4347,36433),(13593,21390,13593,105157),(3450,7452,2829,28153),(5520,18285,11247,50716),(345,2760,2070,5176),(2829,19734,6762,28153),(10281,55545,22218,100810),(1104,69,3450,10207),(897,12282,4692,11386),(6840,8400,60,57421),(2160,3240,1800,18901),(420,5760,2640,7201),(1560,6600,4560,17461),(5040,21540,17880,53686),(3180,21720,10860,37081),(660,60,4380,8695),(714,51,2754,8137),(714,714,2703,7984),(1020,2856,10098,15175),(561,3264,3264,8110),(663,51,2601,7687),(816,5559,9894,14878),(924,3192,42,12637),(1722,6090,42,24238),(798,2940,42,11647),(462,2142,462,6328),(420,2058,420,6085),(462,42,3318,6571),(462,924,3318,6571),(42,966,966,1261),(798,42,6216,12376),(33,231,33,622),(264,33,5082,5059),(264,264,4983,4960),(912,1046,694,0),(166,975,319,0),(348,1421,493,0),(341,1379,475,0),(360,1473,537,0),(47,1,197,0),(39,503,271,0),(137697,173247,92667,769777),(28203,82950,34286,194657),(5688,28203,38947,62633),(7110,44635,28203,65729),(553,79,30415,30409),(43594,58575,43594,280593),(12922,23075,12922,88609),(8165,20945,12993,62481),(18957,91945,30459,145977),(17537,90241,32589,145409),(16117,87401,31737,142569),(9443,93507,28471,84065),(7739,93507,31169,85769),(15498,18648,1701,107353),(15183,17955,15183,104833),(23121,35217,14742,168841),(8379,29169,28161,79129),(1575,7245,12915,20161),(945,7623,2961,9577),(2583,16191,9387,27217),(2457,63,12411,24745),(1953,29169,15561,27217),(2585,55,7975,23785),(7755,7755,23375,69985),(1980,8635,23815,27305),(2145,10065,10065,23761),(5995,29315,29315,69961),(7315,55,22495,67353),(7700,50435,43615,87593),(7260,59895,34485,87121),(5499,19223,5499,57553),(5123,18471,5123,55305),(4747,17719,4747,53057),(1833,47,10011,19945),(611,1833,3431,6785),(1457,11421,11421,19929),(1269,9823,10669,18801),(329,47,1927,3785),(423,8037,3807,6769),(3627,15327,39,45889),(3315,14703,39,44025),(1209,39,16263,16233),(1209,1209,15951,15921),(897,8853,16809,15913),(897,39,15327,15305),(549,680,566,0),(379,620,308,0),(261,891,503,0),(315,1137,396,0),(480,1581,655,0),(52,1,176,0),(15,223,71,0),(38,444,241,0),(56480,78480,46960,281121),(57200,134400,57200,322561),(20400,105120,42640,128297),(4160,30720,15360,33601),(22720,114560,63200,165761),(4000,20640,6880,27441),(1360,80,27520,27504),(800,32720,32720,31921),(61904,67671,55261,319887),(13578,21754,16352,78695),(54969,114391,67525,336239),(21024,87965,28178,133883),(39493,149285,59714,259078),(803,27667,7373,18397),(34383,137021,50224,239660),(18542,63437,25258,125707),(10877,91104,30368,80228),(9344,81833,28835,77162),(7811,84972,28324,77162),(6600,7920,7854,38347),(19536,45144,33858,134905),(13266,62700,31350,98869),(12342,60852,30426,97021),(11418,59004,29502,95173),(594,66,2376,4663),(1254,19800,9900,14785),(2046,25608,12804,23563),(2301,2773,59,14869),(23246,34810,18113,156528),(3422,17051,25252,34308),(8260,53808,27140,72689),(6490,49265,26786,65668),(1416,59,20296,20273),(1003,22892,22892,21890),(260,52,1144,2199),(2340,4680,9880,19671),(1976,11804,11804,19657),(1196,8112,10504,13833),(1612,11076,11076,18929),(4316,52,18616,37150),(3588,40352,18980,36765),(2860,39624,19812,36765),(2565,7920,45,23647),(4815,15165,45,45389),(2250,7290,45,21771),(1710,45,16740,16703),(1710,1710,16425,16388),(2790,16605,34605,31816),(2475,16830,33660,31186),(1395,45,15795,15765),(45,2340,1800,1261),(44,126,48,0),(17,137,77,0),(15,117,54,0),(13,129,71,0),(12717,12717,6156,49897),(14742,14742,9639,57835),(18468,18468,11907,71929),(18144,18144,11583,70147),(16524,18225,10854,64963),(2835,13689,5913,17011),(3564,15471,5346,20251),(729,81,8181,8155),(567,9963,9963,9397),(405,9639,9639,9235),(4650,6300,4650,21301),(22125,35175,22125,104251),(825,10125,3375,6001),(3675,26325,7725,22651),(3225,26325,8775,23101),(2775,25425,8475,22651),(10626,12282,7107,48715),(2139,9246,4623,14215),(2622,7728,3933,15319),(69,69,276,451),(1035,8211,3933,7177),(897,8487,4692,7591),(759,8211,4485,7453),(882,3717,6741,7207),(3906,19152,10710,25957),(3591,18396,9828,25075),(1638,10332,6300,13357),(693,63,6363,6331),(189,3339,3339,2773),(441,7119,7119,6679),(1140,1767,57,6727),(969,57,3192,6283),(969,969,3135,6169),(285,2052,2052,2395),(114,1425,1026,1255),(741,3762,3762,6043),(228,1881,1539,2395),(627,3534,3534,5815),(228,57,798,1501),(399,4104,2451,3307),(57,1026,570,685),(285,3876,2223,3307),(255,51,1887,1843),(765,765,5457,5413),(663,3366,6069,5407),(51,510,1224,613),(561,3162,5763,5203),(255,1326,2958,2449),(663,51,5253,5215),(561,5865,5865,5305),(57,399,171,0),(13,172,112,0),(47,379,166,0),(21,191,127,0),(3034,82,20992,20956),(2624,26814,26814,24191),(13937,76692,25564,62756),(12782,66836,24409,60446),(11627,72072,24024,60446),(10472,58443,22099,55826),(3744,28368,14184,20881),(3384,22464,11232,19081),(3024,20016,10008,18001),(938,67,5762,5721),(2479,20904,20904,18426),(2144,18827,19899,17756),(2046,17608,6758,11471),(5518,38068,19034,32551),(4898,36828,18414,31931),(2964,57,15732,15681),(2964,2964,15447,15396),(5358,16302,35283,29926),(5073,17214,34428,29356),(4788,14421,32433,27646),(2679,57,14877,14831),(1197,10089,8892,7696),(2109,16929,16929,14821),(21,175,119,0),(59,303,181,0),(55,263,115,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0xa30e00000000000b34f44000000024b34f45300000028c3904945800002cd3d14d55d90092cd3d14d55d96ca30e41251661a71e,0x0,0⟩,
  ⟨[3],0x15,0x0,0⟩,
  ⟨[4],0x418828c390494598,0xf6bd9f600200000000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x31470000000000041882800000000c51c92ce00000010620a30f48000014724b3504d500218828c39151660520a30e41255765b,0x3d7f5bd5000000000000000000000000000000000000000000000000000000000000003d4f4fd2f47d000000000000000000000000000000000000000000000000000000000001f07c1f07c080300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3fcef346900000000000000000000000000000000000000000000000000000000000014451144511a4690000000000000000000000000000000000000000000000000000000084210842108408020080000000000000000000000000000000000000000000000000007c1f07c1f07c1f020080200c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ccf2fca000000000000000000000000000000000000000000000000000000000000000380e0381a04500000000000000000000000000000000000000000000000000000000004611846118461144500000000000000000000000000000000000000000000000000000210842108421114080200800000000000000000000000000000000000000000000000008020080200802008020080200800000000000000000000000000000000000000000480802008020080200802008020080200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f27c8f1c680000000000000000000000000000000000000000000000000000000000000e0380e03811445000000000000000000000000000000000000000000000000000000011846118461184511445000000000000000000000000000000000000000000000000000481204821084210200802008000000000000000000000000000000000000000000000048120480802008020080200802008000000000000000000000000000000000000001204812048080200802008020080200802008000000000000000000000000000000048120481204808020080200802008020080200802008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c6f17c4f0c450000000000000000000000000000000000000000000000000000000000380e0380e038048080000000000000000000000000000000000000000000000000000021084210842108408020080000000000000000000000000000000000000000000000001204812048120487d02008020080000000000000000000000000000000000000000000120481204812048080200802008020080000000000000000000000000000000000004812048120481204808020080200802008020080000000000000000000000000000120481204812048120480802008020080200802008020080000000000000000000000012048120481204812048080200802008020080200802008020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0bc10000000000000000000000000000000000000000000000000000000000000e0380e0381a012000000000000000000000000000000000000000000000000000000015455154551545504812000000000000000000000000000000000000000000000000000481204812048120481204808000000000000000000000000000000000000000000000048120481204812048120480802008000000000000000000000000000000000000000004812048120481204812048080200802008000000000000000000000000000000000120481204812048120481204808020080200802008000000000000000000000000004812048120481204812048120480802008020080200802008000000000000000000000481204812048120481204812048080200802008020080200802008000000000000000048120481204812048120481204808020080200802008020080200802008000000000000000000000000000000000000000000000000000000000000003c0effbeef404000000000000000000000000000000000000000000000000000000000c0300c0300c03008000000000000000000000000000000000000000000000000000000c0300c0300c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x21880000000000041c93000000000c520a34f00000010724c3904800001482cd3d14d500318930e4125165c420a30f45355765b,0xef3bb000000000000000000000000000000000000000000000000000000000000eebb9ee3b7edbb500000000000000000000000000000000000000000000000000000000b02c0b02c0b00e0380e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed3b3ecbb10000000000000000000000000000000000000000000000000000000003b0ebfaeeb7aceafaa000000000000000000000000000000000000000000000000000002c0b040100401000e0380e000000000000000000000000000000000000000000000ea41c0701c0701c0701c0380e0380e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a8e9fa6000000000000000000000000000000000000000000000000000000000000003a5e93a3e883700000000000000000000000000000000000000000000000000000000b42d0b42d0b42d0dc370000000000000000000000000000000000000000000000000007c1f07c1f07c1f07c0c0300c0000000000000000000000000000000000000000000080201c0701c0701c070370300c0300e00000000000000000000000000000000000000080200c0300c0300c0300c0300c0300e0380e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e87a0e7f9e00000000000000000000000000000000000000000000000000000000039de704711c470b437000000000000000000000000000000000000000000000000000002d0b42d0b42d0b4370dc37000000000000000000000000000000000000000000000e6c1f07c1f07c1f07c1f0dc0c0300c000000000000000000000000000000000000000002008020080200807c1f07c0c0300c0300c000000000000000000000000000000000000200802008020080300c0300c0300c0300c0300c0000000000000000000000000000000200802008020080300c0300c0300c0300c0300c0300e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039ae6798e5c37000000000000000000000000000000000000000000000000000000011c4711c4711c470dc08000000000000000000000000000000000000000000000003960b42d0b42d0b42d0b4080203700000000000000000000000000000000000000000039507c1f07c1f07c1f07c1f0200c0300c0000000000000000000000000000000000000008020080200802008020080200c0300c0300c00000000000000000000000000000000008020080200802008020080200c0300c0300c0300c000000000000000000000000000008020080200802008020080200c0300c0300c0300c0300c0000000000000000000000008020080200802008020080200c0300c0300c0300c0300c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000394e4f92000000000000000000000000000000000000000000000000000000000000e47901445114437000000000000000000000000000000000000000000000000000002108421084210842102008000000000000000000000000000000000000000000000e3c2108421084210842108408020080000000000000000000000000000000000000000e380802008020080200802008020080200800000000000000000000000000000000000e34080200802008020080200802008020080300c000000000000000000000000000000e30080200802008020080200802008020080300c0300c0000000000000000000000000e2c080200802008020080200802008020080300c0300c0300c000000000000000000001f4080200802008020080200802008020080300c0300c0300c0300c000000000000000000080200802008020080200802008020080300c0300c0300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000e2b89e20040000000000000000000000000000000000000000000000000000000e1c200802008020008000000000000000000000000000000000000000000000000000000c0300c0300c0300c02000000000000000000000000000000000000000000000000000000000c0300c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x21060000000000031472800000000841882cd0000000c520a34f44000010724c3d14d50021482cd3d14d55c31ca30e41251661a,0xe1b8500000000000000000000000000000000000000000000000000000000000000000e1383e0b81000000000000000000000000000000000000000000000000000000000000e037fdf80601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037ddf37b0000000000000000000000000000000000000000000000000000000000000037ade778ddf76000000000000000000000000000000000000000000000000000000000044110441100a0280a000000000000000000000000000000000000000000000000000e4390e444110440280a028060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd77400000000000000000000000000000000000000000000000000000000000000000dcf72dc46000000000000000000000000000000000000000000000000000000000000016c5b1f07c1806000000000000000000000000000000000000000000000000000000000b82e0b82e0b80e0280a0000000000000000000000000000000000000000000000037006c1b06c1b06c1b0280a0280a00000000000000000000000000000000000000000036f06c1b06c1b06c1b0280a0280a0280a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036edb76c0000000000000000000000000000000000000000000000000000000000000036bdab69180300000000000000000000000000000000000000000000000000000000da02c0b02c0b0500c030000000000000000000000000000000000000000000000000000701c0701c0701c0c00e0380e0000000000000000000000000000000000000000003670701c0701c0701c070300380e0380e000000000000000000000000000000000000000c0300c0300c19c1b06c1b0380e0380e0380a0000000000000000000000000000000000c0300c0300c0380e0380e0380e0380e0380a0280a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9b65d907b000000000000000000000000000000000000000000000000000000000363d8b61d835f0c030000000000000000000000000000000000000000000000000000035e0b02c10040100300c030000000000000000000000000000000000000000000000d741c0701c0701c0701c0300c0380e0000000000000000000000000000000000000008d701c0701c0701c0701c0700c0380e0380e000000000000000000000000000000000080300c0300c0300c0300c0300c0380e0380e0380e0000000000000000000000000000080300c0300c0300c0300c0300c0380e0380e0380e0380e00000000000000000000000080300c0300c0300c0300c0300c0380e0380e0380e0380e0380e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6f5a00000000000000000000000000000000000000000000000000000000000000359d6357d58370000000000000000000000000000000000000000000000000000000d5440100401007b0dc0c0000000000000000000000000000000000000000000000035407c1f07c1f07c1f07c0c0300c000000000000000000000000000000000000000000008020080201f07c1f07c370300c0300c0000000000000000000000000000000000000008020080200c0300c0300c0300c0300c0300c00000000000000000000000000000000008020080200c0300c0300c0300c0300c0300c0380e000000000000000000000000000008020080200c0300c0300c0300c0300c0300c0380e0380e0000000000000000000000008020080200c0300c0300c0300c0300c0300c0380e0380e0380e00000000000000000008020080200c0300c0300c0300c0300c0300c0380e0380e0380e0380e0000000000000000000000000000000000000000000000000000000000000000000353d4b51000000000000000000000000000000000000000000000000000000000350d3f4e080200240000000000000000000000000000000000000000000000000000d340300c0300c0300c0200000000000000000000000000000000000000000000000000d300300c0300c0300c03008000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x10c500000000000210620000000000314724b0000000841892ce4000000c520b3504940010c724c3904945821892ce41251661a,0x34b000000000000000000000000000000000000000000000000000000000000000000034ad274800000000000000000000000000000000000000000000000000000000000000347d180702c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d174400000000000000000000000000000000000000000000000000000000000000000d0f42d0740000000000000000000000000000000000000000000000000000000000000cff3ecf4050140500000000000000000000000000000000000000000000000000000000f83e10c430140501407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033ccef3a00000000000000000000000000000000000000000000000000000000000000339ce337cdb350000000000000000000000000000000000000000000000000000000000390e4390e406018060000000000000000000000000000000000000000000000000000014050140501401806018060000000000000000000000000000000000000000000000001605816058160180601806014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd33300000000000000000000000000000000000000000000000000000000000000000ccb3116c2f000000000000000000000000000000000000000000000000000000000000cc32f16c410bc41000000000000000000000000000000000000000000000000000001b06c1b06c1b06c0a0280a0000000000000000000000000000000000000000000000032e05014050140502f0280a028060000000000000000000000000000000000000000cb72c0501405014050140280a0280601806000000000000000000000000000000000000380e0380e05014050140500a028060180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032bca84100000000000000000000000000000000000000000000000000000000000000329ca3270b82f0000000000000000000000000000000000000000000000000000000c98441102c0b02f0bc2f0000000000000000000000000000000000000000000000032506c1b06c1b06c1b0bc0e0380a00000000000000000000000000000000000000000032406c1b06c1b06c1b06c0e0380a0280a000000000000000000000000000000000000300c19c6706c1b06c1b06c1b0380a0280a0280a0000000000000000000000000000000300c0380e0380e0380e0380e0380a0280a0280a0280a00000000000000000000000000300c0380e0380e0380e0380e0380a0280a0280a0280a028060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003230000000000000000000000000000000000000000000000000000000000000000000322c84300000000000000000000000000000000000000000000000000000000003200b02c0b02c0c03000000000000000000000000000000000000000000000000000000501405014050140300c030000000000000000000000000000000000000000000000c7c1c0701c0701c0701c0380e0380e00000000000000000000000000000000000000000300c0300c0300c0701c0c00e0380e0380e000000000000000000000000000000000000300c0300c0300c0380e0380e0380e0380e0380e0000000000000000000000000000000300c0300c0300c0380e0380e0380e0380e0380e0280a00000000000000000000000000300c0300c0300c0380e0380e0380e0380e0380e0280a0280a000000000000000000000300c0300c0300c0380e0380e0380e0380e0380e0280a0280a0280a0000000000000000000000000000000000000000000000000000000000000000000000c7b1d000000000000000000000000000000000000000000000000000000000000c731bc6b1901002000000000000000000000000000000000000000000000000000000300c0300c0300c03000000000000000000000000000000000000000000000000000000300c0300c0300c03008000000000000000000000000000000000000000000000000031800c0300c0300c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x840000000000010c51c000000000210620a00000004314724c38000008418930e4530000c620b34f45354114828d3d14d55d9,0xc5f1600000000000000000000000000000000000000000000000000000000000000000c541304c130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003140000000000000000000000000000000000000000000000000000000000000000000313c4b1100000000000000000000000000000000000000000000000000000000000000310c3c0b02c0f00000000000000000000000000000000000000000000000000000000030ec370c02c0f03c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2f0a00000000000000000000000000000000000000000000000000000000000000000c2708c1f060000000000000000000000000000000000000000000000000000000000001685a1680501c0700000000000000000000000000000000000000000000000000000001503e0f83d01c0701c0700000000000000000000000000000000000000000000000000054150541501c0701c0701c070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003050000000000000000000000000000000000000000000000000000000000000000000304c0c3600000000000000000000000000000000000000000000000000000000000000302c04360d83600000000000000000000000000000000000000000000000000000000004310c430a00601805000000000000000000000000000000000000000000000000000001605816058160180501405000000000000000000000000000000000000000000000c001605816058160180501405014050000000000000000000000000000000000000000bfc160581605816058050140501405014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bfafd00000000000000000000000000000000000000000000000000000000000000000bf2fb0d823000000000000000000000000000000000000000000000000000000000000beaf91102b08c2300000000000000000000000000000000000000000000000000002f80e4390e43908c0a02806000000000000000000000000000000000000000000000bdc1405014050140502302806018060000000000000000000000000000000000000000bd8140501405014050140280601806018060000000000000000000000000000000000e03af50501405014050140500601806018060180600000000000000000000000000000e0380a0280a0280a0280a028160180601806018060140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f4bcc2f000000000000000000000000000000000000000000000000000000000000bcaf116c2c0bc2f00000000000000000000000000000000000000000000000000000000b82e0b82e0b82f0bc2f000000000000000000000000000000000000000000000002f006c1b06c1b06c1b0bc0a0280a0000000000000000000000000000000000000000002ef06c1b06c1b06c1b06c0a0280a0280a000000000000000000000000000000000000000e0380e0380e0380e06c2f0280a0280a0280a0000000000000000000000000000000000e0380e0380e0380e0280a0280a0280a0280a0280600000000000000000000000000000e0380e0380e0380e0280a0280a0280a0280a0280601806000000000000000000000000e0380e0380e0380e0280a0280a0280a0280a0280601806018060000000000000000000000000000000000000000000000000000000000000000000000002ee000000000000000000000000000000000000000000000000000000000000002edbb2eb198020000000000000000000000000000000000000000000000000000000ba8200802008009008000000000000000000000000000000000000000000000000000000c0300c0300c0300c00000000000000000000000000000000000000000000000002e900c0300c0300c0300c0200000000000000000000000000000000000000000000000000000000000300c0300c03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x430000000000000841800000000010c51c900000000210620a30000004314828d3d20000841ca30f45354010728c390494598,0x2e800000000000000000000000000000000000000000000000000000000000000000000260d4350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9ee600000000000000000000000000000000000000000000000000000000000000000b941304c13000000000000000000000000000000000000000000000000000000000000b92e304c130681a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e200000000000000000000000000000000000000000000000000000000000000000002e1b82df000000000000000000000000000000000000000000000000000000000000002deb740b02c0f0000000000000000000000000000000000000000000000000000000002dc1084202c0f03c0f000000000000000000000000000000000000000000000000000004c1304c02c0f03c0f03c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6c3400000000000000000000000000000000000000000000000000000000000000000b685a0d0340000000000000000000000000000000000000000000000000000000000000f83e0d00701c070000000000000000000000000000000000000000000000000000000150540f83c01c0701c0700000000000000000000000000000000000000000000000000060180601801c0701c0701c0b00000000000000000000000000000000000000000000006018060180600701c0701c0b02c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d900000000000000000000000000000000000000000000000000000000000000000002d80f42a000000000000000000000000000000000000000000000000000000000000002d7b58280a82a0000000000000000000000000000000000000000000000000000000b544310c430a006018050000000000000000000000000000000000000000000000000005816058160582a01805014050000000000000000000000000000000000000000002d405816058160581601805014050140500000000000000000000000000000000000002d3b48150541505415054050140501405014070000000000000000000000000000000280ab441505415054150541501405014050140701c070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b403600000000000000000000000000000000000000000000000000000000000000000b3ece08c230000000000000000000000000000000000000000000000000000000002cd0e4390e42308c2300000000000000000000000000000000000000000000000000b3014050140501408c0a01806000000000000000000000000000000000000000000000b2c1405014050140500a0180601806000000000000000000000000000000000000000eb28140501405014050140180601806018060000000000000000000000000000000000e0280a0280a0280a0280a08c0601806018060180600000000000000000000000000000e0280a0280a0280a0280a0180601806018060180601405000000000000000000000000e0280a0280a0280a0280a01806018060180601806014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b26c8198020000000000000000000000000000000000000000000000000000000002c708020080090080200000000000000000000000000000000000000000000000000b1ac508020080200240200802000000000000000000000000000000000000000000000b100300c0300c0300c0200000000000000000000000000000000000000000000000000b0c0300c0300c0300c03008000000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x20000000000000431400000000000841880000000010c51c92c000000210724b3900000431892ce4125000c624b390494598,0x18c770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c2000000000000000000000000000000000000000000000000000000000000000000002409826000000000000000000000000000000000000000000000000000000000000002c109826098350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b02bf00000000000000000000000000000000000000000000000000000000000000000af81104c13000000000000000000000000000000000000000000000000000000000000af6bc04c1304c1300000000000000000000000000000000000000000000000000000001e44b04c1304c130681a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bb00000000000000000000000000000000000000000000000000000000000000000002baae6b8000000000000000000000000000000000000000000000000000000000000002b7ad80b02c0b0000000000000000000000000000000000000000000000000000000000421086202c0b03c0f000000000000000000000000000000000000000000000000000004c1304c02c0b03c0f03c0f0000000000000000000000000000000000000000000000002709c2709c0b03c0f03c0f03c1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001683400000000000000000000000000000000000000000000000000000000000000000ad4340d0340000000000000000000000000000000000000000000000000000000002b40f83e0cc050140700000000000000000000000000000000000000000000000000002b3150540f8150140701c070000000000000000000000000000000000000000000000001505415054150140701c0701c070000000000000000000000000000000000000000acab106018060180600701c0701c0702c0b00000000000000000000000000000000000ac2af06018060180601801c0701c0702c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d00000000000000000000000000000000000000000000000000000000000000000002ae0a02a000000000000000000000000000000000000000000000000000000000000ab4430e42a0a82a000000000000000000000000000000000000000000000000000001405014050140a80601806000000000000000000000000000000000000000000000002ac05816058160582a01806014050000000000000000000000000000000000000000aaeaa058160581605816018060140501405000000000000000000000000000000000000280a028160581605816058060140501405014050000000000000000000000000000000280a028060180601806018060140501405014050140700000000000000000000000000280a028060180601806018060140501405014050140701c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a9aa002000000000000000000000000000000000000000000000000000000000000a9ea6080040080200000000000000000000000000000000000000000000000000002a5a9020080200240200802000000000000000000000000000000000000000000000002a300c0300c0300c0300000000000000000000000000000000000000000000000000a8aa100c0300c0300c0300800000000000000000000000000000000000000000000000000000000300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0x21000000000000431470000000000841882800000010c51c930e00000314828c3d14c008520a34f453557,0x1284a000000000000000000000000000000000000000000000000000000000000000001284a14c530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000000000000000000000000000000000000000000001e0781e0000000000000000000000000000000000000000000000000000000000000029f0781e0902400000000000000000000000000000000000000000000000000000000029e0781e09024090260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a769c00000000000000000000000000000000000000000000000000000000000000000a6c0f04411000000000000000000000000000000000000000000000000000000000000a687a0441104411000000000000000000000000000000000000000000000000000000012c4b044110441104c130000000000000000000000000000000000000000000000000012c4b12c110441104c1304c1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d000000000000000000000000000000000000000000000000000000000000000000004d1344d000000000000000000000000000000000000000000000000000000000000002991340702c0b0000000000000000000000000000000000000000000000000000000000421085902c0b02c0b00000000000000000000000000000000000000000000000000000421084202c0b02c0b02c0f000000000000000000000000000000000000000000000a601d0741d0740b02c0b02c0f03c0f0000000000000000000000000000000000000000a5c1d0741d0741d02c0b02c0f03c0f03c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002960d0290000000000000000000000000000000000000000000000000000000000000029510c330a4290000000000000000000000000000000000000000000000000000000a52930f83e0a4050140500000000000000000000000000000000000000000000000000a481505415054290140501407000000000000000000000000000000000000000000000a44150541505415014050140701c070000000000000000000000000000000000000290a3c150541505415054050140701c0701c07000000000000000000000000000000000060180601818060180602a0140701c0701c0701c0b000000000000000000000000000006018060180501405014050140701c0701c0701c0b02c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a38020000000000000000000000000000000000000000000000000000000000000028da3020008020000000000000000000000000000000000000000000000000000000a2e8a0802002402008020000000000000000000000000000000000000000000000000000c0300c0300c03008000000000000000000000000000000000000000000000000028900c0300c0300c030080000000000000000000000000000000000000000000000000288a1c0300c0300c0300c0200000000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0xc000000000000210600000000004314724000000008418828c00000210724b3904800841ca30e453557,0x781946500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d43a000000000000000000000000000000000000000000000000000000000000000000d43a0e83a0000000000000000000000000000000000000000000000000000000000000d43a0e83a15c57000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000286000000000000000000000000000000000000000000000000000000000000000000001304c1a0000000000000000000000000000000000000000000000000000000000000028504c1a0681a00000000000000000000000000000000000000000000000000000000028404c1a0681a0681e000000000000000000000000000000000000000000000000000005f17c1a0681a0681e0781e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014852000000000000000000000000000000000000000000000000000000000000000001480b03c0f0000000000000000000000000000000000000000000000000000000000001304e03c0f03c0f00000000000000000000000000000000000000000000000000000001e84c03c0f03c0f044110000000000000000000000000000000000000000000000000009c2709c0f03c0f04411044110000000000000000000000000000000000000000000000c8320c83203c0f0441104411044130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0c2500000000000000000000000000000000000000000000000000000000000000000a083c09425000000000000000000000000000000000000000000000000000000000281a00540a40701c070000000000000000000000000000000000000000000000000000015054150542901c0701c070000000000000000000000000000000000000000000000027f060180601801c0701c0702c0b00000000000000000000000000000000000000009fa7d06018060180600701c0702c0b02c0b000000000000000000000000000000000009f27b06018060180601801c0702c0b02c0b02c0b00000000000000000000000000000001405014050741d0741d01c0702c0b02c0b02c0b03c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e802000000000000000000000000000000000000000000000000000000000000000009e46600802000000000000000000000000000000000000000000000000000000000278080200100200802000000000000000000000000000000000000000000000000009dc0300c0300c0300800000000000000000000000000000000000000000000000000009d80300c0300c0300c00000000000000000000000000000000000000000000000000009d40300c0300c0300c02000000000000000000000000000000000000000000000000000027400c0300c0300c03008000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0x4500000000000110620000000004314724b0000010c620a30f4800441892ce412516,0x530000000000000000000000000000000000000000000000000000000000000004a14c531906400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000078240902400000000000000000000000000000000000000000000000000000000000007824090240982600000000000000000000000000000000000000000000000000000009cc2409024098260982600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027200000000000000000000000000000000000000000000000000000000000000000000110441100000000000000000000000000000000000000000000000000000000000000271044110441300000000000000000000000000000000000000000000000000000000004b044110441304c13000000000000000000000000000000000000000000000000000007912c110441304c1304c130000000000000000000000000000000000000000000000004f13c4f0441304c1304c130681a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250000000000000000000000000000000000000000000000000000000000000000000270094620000000000000000000000000000000000000000000000000000000000009be6e1640702c0b00000000000000000000000000000000000000000000000000000009b66c1082502c0b02c0b000000000000000000000000000000000000000000000000009ac1d0741d02c0b02c0b02c0f0000000000000000000000000000000000000000000009a81d0741d0740b02c0b02c0f03c0f00000000000000000000000000000000000002699a01d0741d0741d02c0b02c0f03c0f03c0f0000000000000000000000000000000166799a6509c2709c2702c0b02c0f03c0f03c0f04411000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000009926300802000000000000000000000000000000000000000000000000000000000000988200100200802000000000000000000000000000000000000000000000000000000300c0300c0300800000000000000000000000000000000000000000000000000000026100c0300c0300c02000000000000000000000000000000000000000000000000009825f00c0300c0300c030000000000000000000000000000000000000000000000000097a5d00c0300c0300c0300800000000000000000000000000000000000000000000000000000000000c0300c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0x20000000000000851c000000000210620a0000000851c92cd40004314828d3d14d6,0x1e06500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d43a000000000000000000000000000000000000000000000000000000000000000350d43a0e83a0000000000000000000000000000000000000000000000000000000000350d43a0e83a15c57000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c130000000000000000000000000000000000000000000000000000000000000000004c130681a00000000000000000000000000000000000000000000000000000000000004c130681a0681a000000000000000000000000000000000000000000000000000000017c130681a0681a0781e000000000000000000000000000000000000000000000000009705f0681a0681a0781e0781e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096c520000000000000000000000000000000000000000000000000000000000000025a1380b02c0f0000000000000000000000000000000000000000000000000000000002599604e02c0f03c0f000000000000000000000000000000000000000000000000000001d0741d02c0f03c0f03c0f0000000000000000000000000000000000000000000000025709c2709c0f03c0f03c0f0441100000000000000000000000000000000000000000025609c2709c2703c0f03c0f0441104411000000000000000000000000000000000009565494c320c83203c0f03c0f04411044110441300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025200000000000000000000000000000000000000000000000000000000000000000002510080200000000000000000000000000000000000000000000000000000000000000020080020080200000000000000000000000000000000000000000000000000000009424f0800900800000000000000000000000000000000000000000000000000000000000c0300c0300c02000000000000000000000000000000000000000000000000000024e9340300c0300c03000000000000000000000000000000000000000000000000000024c92c0300c0300c0300800000000000000000000000000000000000000000000000000009280300c0300c0300c020000000000000000000000000000000000000000000000000000000000000000100c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[16],0x31400000000010c51c900000008418828c3c000210728c390495,0x5e1784a0000000000000000000000000000000000000000000000000000000000000005e1784a1285300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000000000001e0781e0000000000000000000000000000000000000000000000000000000000000001e0781e0782400000000000000000000000000000000000000000000000000000000001e0781e078240902400000000000000000000000000000000000000000000000000002490781e078240902409826000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092247000000000000000000000000000000000000000000000000000000000000000001380f03c0f0000000000000000000000000000000000000000000000000000000000009187403c0f0441100000000000000000000000000000000000000000000000000000009164403c0f04411044110000000000000000000000000000000000000000000000000090c320c80f044110441104413000000000000000000000000000000000000000000000908320c83204411044110441304c1300000000000000000000000000000000000002419023f13c4f04411044110441304c1304c1a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240200000000000000000000000000000000000000000000000000000000000000000080020080200000000000000000000000000000000000000000000000000000000023e080090080000000000000000000000000000000000000000000000000000000008f40300c0300c0200000000000000000000000000000000000000000000000000000008f00300c0300c0300000000000000000000000000000000000000000000000000000008ec0300c0300c0300c00000000000000000000000000000000000000000000000000008ea3900c0300c0300c0200000000000000000000000000000000000000000000000000000000000100c0300c03000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,0⟩,
  ⟨[17],0x10000000000000418800000000314724b34000210620a34f495,0x1906318c7700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090240982600000000000000000000000000000000000000000000000000000000000009024098260983500000000000000000000000000000000000000000000000000000000902409826098350d435000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001104411000000000000000000000000000000000000000000000000000000000000002380441104413000000000000000000000000000000000000000000000000000000000237044110441304c1300000000000000000000000000000000000000000000000000002368d4110441304c1304c1a0000000000000000000000000000000000000000000000023413c4f0441304c1304c1a0681a0000000000000000000000000000000000000000002338ca310441304c1304c1a0681a0681e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080020000000000000000000000000000000000000000000000000000000000000000008002008020000000000000000000000000000000000000000000000000000000000008c0040080000000000000000000000000000000000000000000000000000000000000000c0300c0200000000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000000022f00c0300c0300c00000000000000000000000000000000000000000000000000000022e00c0300c0300c0200000000000000000000000000000000000000000000000000000018b40300c0300c030000000000000000000000000000000000000000000000000000000000000000000c0300c000000000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0xc51c92cd3d1,0x90080200000000000000000000000000000000000000000000000000000000000000020008000000000000000000000000000000000000000000000000000000000000000022c024020000000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000000000300c0300c0000000000000000000000000000000000000000000000000000000000000300c0300c0300000000000000000000000000000000000000000000000000000000000300c0300c0300000000000000000000000000000000000000000000000000000000000000c0300c0300c000000000000000000000000000,0⟩,
  ⟨[19],0x51c92cd3d1,0x22b008000000000000000000000000000000000000000000000000000000000000000022a024020000000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000000000300c0300c0000000000000000000000000000000000000000000000000000000000000300c0300c0300000000000000000000000000000000000000000000000000000000022900c0300c0300000000000000000000000000000000000000000000000000000000022800c0300c0300c000000000000000000000000000,0⟩,
  ⟨[20],0x418828c390,0x24000000000000000000000000000000000000000000000000000000000000000000089c020000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000000000000c0300c030000000000000000000000000000000000000000000000000000000000008980300c0300c000000000000000000000000000,0⟩,
  ⟨[21],0x14724b34f,0x20000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000000000300c0300c000000000000000000000000000,0⟩,
  ⟨[22],0xd,0x300c000000000000000000000000000,0⟩,
  ⟨[23],0xc,0xc000000000000000000000000000,0⟩,
  ⟨[24],0xc,0xc000000000000000000000000000,0⟩,
  ⟨[25],0xc,0xc000000000000000000000000000,0⟩,
  ⟨[26],0xb,0x0,0⟩,
  ⟨[27],0xb,0x0,0⟩,
  ⟨[28],0xb,0x0,0⟩,
  ⟨[29],0xa,0x0,0⟩,
  ⟨[10,9],0x314000000000110620b00000004418828d3c00010c624b34f494,0x280140500000000000000000000000000000000000000000000000000000000000000016014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000001040a028060000000000000000000000000000000000000000000000000000000000000ac0a028060180600000000000000000000000000000000000000000000000000000000ac0a028060180601806000000000000000000000000000000000000000000000000140500a0280601806018060180600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f000000000000000000000000000000000000000000000000000000000000000000b80e0380a0000000000000000000000000000000000000000000000000000000000000b80e0380a0280a00000000000000000000000000000000000000000000000000000000b82e0380a0280a0280a000000000000000000000000000000000000000000000000008940e0380a0280a0280a0280a0000000000000000000000000000000000000000002240c00e0380a0280a0280a0280a0280600000000000000000000000000000000000002230380e0380a0280a0280a0280a028060180600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002409000000000000000000000000000000000000000000000000000000000000002220240900c000000000000000000000000000000000000000000000000000000000002210240000c00000000000000000000000000000000000000000000000000000000000220024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,10],0x10c00000000000851ca00000000314828c3c00000c520a30f453,0x500000000000000000000000000000000000000000000000000000000000000000000050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280a000000000000000000000000000000000000000000000000000000000000000410280a018060000000000000000000000000000000000000000000000000000000000410280a018060180600000000000000000000000000000000000000000000000000050140280a018060180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e0380e0000000000000000000000000000000000000000000000000000000000000002e0380e0280a000000000000000000000000000000000000000000000000000000087c2e0380e0280a0280a000000000000000000000000000000000000000000000000008782e0380e0280a0280a0280a00000000000000000000000000000000000000000000006c1b0380e0280a0280a0280a0280a000000000000000000000000000000000000021d8700e0380e0280a0280a0280a0280a01806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000086c09024000000000000000000000000000000000000000000000000000000000000008680900003000000000000000000000000000000000000000000000000000000000000864090000000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,8],0x318000000000210620a0000000841882cd3c000210724b390493,0x2901c0b0000000000000000000000000000000000000000000000000000000000008601801c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a006000000000000000000000000000000000000000000000000000000000000000000a006018050000000000000000000000000000000000000000000000000000000000000a0060180501405000000000000000000000000000000000000000000000000000000005806018050140501405000000000000000000000000000000000000000000000000000541501805014050140501407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085c23000000000000000000000000000000000000000000000000000000000000000000ac0a0280a0000000000000000000000000000000000000000000000000000000000000ac2b0280a0280600000000000000000000000000000000000000000000000000000000ac2b0280a028060180600000000000000000000000000000000000000000000000216050140280a028060180601806000000000000000000000000000000000000000000215050140280a0280601806018060180600000000000000000000000000000000000002140280a0280a0280601806018060180601405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000240300000000000000000000000000000000000000000000000000000000000000009024090000000000000000000000000000000000000000000000000000000000000000902409000000000000000000000000000000000000000000000000000000000000002130240900000000000000000000000000000000000000000000000000000000000084a110000000000000000000000000000000000000000000000000000000000000000084002000000000000000000000000000000000000000000000000000000000000000001d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[11,9],0x11000000000000c51ca00000000314828c3800010c620a34f453,0x70000000000000000000000000000000000000000000000000000000000000000083c0702c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003601806000000000000000000000000000000000000000000000000000000000000000280180601405000000000000000000000000000000000000000000000000000000000028018060140501405000000000000000000000000000000000000000000000000000581601806014050140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b0280a0000000000000000000000000000000000000000000000000000000000000002b0280a0280a00000000000000000000000000000000000000000000000000000008382b0280a0280a01806000000000000000000000000000000000000000000000000008342b0500a0280a0180601806000000000000000000000000000000000000000000000830140280a0280a018060180601806000000000000000000000000000000000000000082c0a0280a0280a0180601806018060180500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000002409000000000000000000000000000000000000000000000000000000000000000000240902400000000000000000000000000000000000000000000000000000000000000024090240000000000000000000000000000000000000000000000000000000000020a824020000000000000000000000000000000000000000000000000000000000000020800800000000000000000000000000000000000000000000000000000000000000000760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,10],0x8000000000004418900000000210724c3800000851c930e412,0x1c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000d806018050000000000000000000000000000000000000000000000000000000000000d806018050140500000000000000000000000000000000000000000000000000000160580601805014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac0a000000000000000000000000000000000000000000000000000000000000000000ac0a0280a0000000000000000000000000000000000000000000000000000000000410ac0a0280a0280600000000000000000000000000000000000000000000000000000410ac0a0280a028060180600000000000000000000000000000000000000000000081c140500a0280a0280601806018060000000000000000000000000000000000000000818140500a0280a02806018060180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000090240000000000000000000000000000000000000000000000000000000000000000009024000000000000000000000000000000000000000000000000000000000000000000902409000000000000000000000000000000000000000000000000000000000000814090080000000000000000000000000000000000000000000000000000000000000081002000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,11],0x400000000000031470000000010c620b3400000441892ce413,0x7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002301806000000000000000000000000000000000000000000000000000000000000000360180601405000000000000000000000000000000000000000000000000000000000016018060140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023000000000000000000000000000000000000000000000000000000000000000000002f0280a0000000000000000000000000000000000000000000000000000000000001042b0280a0280a00000000000000000000000000000000000000000000000000000001042b0280a0280a01806000000000000000000000000000000000000000000000002030ac140280a0280a0180601806000000000000000000000000000000000000000000202050140280a0280a01806018060180600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000024090000000000000000000000000000000000000000000000000000000000000000002409000000000000000000000000000000000000000000000000000000000000002010240900000000000000000000000000000000000000000000000000000000000000200024020000000000000000000000000000000000000000000000000000000000007fc09008000000000000000000000000000000000000000000000000000000000000007f802000000000000000000000000000000000000000000000000000000000000000007f4000000000000000000000000000000000000000000,9⟩,
  ⟨[12,8],0x21000000000010c51c900000004314828c3800010c620b34f453,0x1343b000000000000000000000000000000000000000000000000000000000000000000740f03c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029000000000000000000000000000000000000000000000000000000000000000000003301407000000000000000000000000000000000000000000000000000000000000000330140701c070000000000000000000000000000000000000000000000000000000000150140701c0701c0700000000000000000000000000000000000000000000000000000180140701c0701c0702c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc00000000000000000000000000000000000000000000000000000000000000000000230180600000000000000000000000000000000000000000000000000000000000000028018060180600000000000000000000000000000000000000000000000000000007ec280a0060180601805000000000000000000000000000000000000000000000000007e816058060180601805014050000000000000000000000000000000000000000000007e416058060180601805014050140500000000000000000000000000000000000000007e1f70540601806018050140501405014070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000009008020000000000000000000000000000000000000000000000000000000000000240900c000000000000000000000000000000000000000000000000000000000000000240900c000000000000000000000000000000000000000000000000000000000001f602409024000000000000000000000000000000000000000000000000000000000001f50000300c000000000000000000000000000000000000000000000000000000000001f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[12,9],0x8000000000004418900000000210724b3400000851ca30e413,0x3c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000cc0501c070000000000000000000000000000000000000000000000000000000000000cc0501c0701c0700000000000000000000000000000000000000000000000000001f30600501c0701c0701c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c060000000000000000000000000000000000000000000000000000000000000000008c06018060000000000000000000000000000000000000000000000000000000001f20a006018060180600000000000000000000000000000000000000000000000000001f10a006018060180601405000000000000000000000000000000000000000000000001f005816018060180601405014050000000000000000000000000000000000000000001ef058060180601806014050140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000090080000000000000000000000000000000000000000000000000000000000000000009024000000000000000000000000000000000000000000000000000000000000007b809024090000000000000000000000000000000000000000000000000000000000007b409024030000000000000000000000000000000000000000000000000000000000007b000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,10],0x314800000000210620a3400000841892cd412,0x3d014070000000000000000000000000000000000000000000000000000000000000003d0140701c070000000000000000000000000000000000000000000000000000000054150140701c0701c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac23000000000000000000000000000000000000000000000000000000000000000007ac23018060000000000000000000000000000000000000000000000000000000000000d828018060180600000000000000000000000000000000000000000000000000000000d8280180601806018050000000000000000000000000000000000000000000000000005816018060180601805014050000000000000000000000000000000000000000001ea05816018060180601805014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100200000000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000002402000000000000000000000000000000000000000000000000000000000000001e902409000000000000000000000000000000000000000000000000000000000000001e802409024000000000000000000000000000000000000000000000000000000000001e7000020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[12,11],0x11060000000010c520a3000000431882cd3d2,0x5000000000000000000000000000000000000000000000000000000000000000000a80501c070000000000000000000000000000000000000000000000000000000000000540501c0701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023000000000000000000000000000000000000000000000000000000000000000000002b08c060000000000000000000000000000000000000000000000000000000000000003608c06018060000000000000000000000000000000000000000000000000000000798360a0060180601806000000000000000000000000000000000000000000000000007942805806018060180601405000000000000000000000000000000000000000000000790160580601806018060140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000900800000000000000000000000000000000000000000000000000000000000000010090080000000000000000000000000000000000000000000000000000000000000001009008000000000000000000000000000000000000000000000000000000000001e301009024000000000000000000000000000000000000000000000000000000000001e2024000080000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000784000000000000000000000000000000000000000000,9⟩,
  ⟨[12,12],0x840000000000431882c000000214728c391,0x1407000000000000000000000000000000000000000000000000000000000000000000140701c070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230000000000000000000000000000000000000000000000000000000000000000000023018060000000000000000000000000000000000000000000000000000000000000d823018060180600000000000000000000000000000000000000000000000000000000d823018060180601805000000000000000000000000000000000000000000000001e005816018060180601805014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000400802000000000000000000000000000000000000000000000000000000000000000040100200000000000000000000000000000000000000000000000000000000000077c0402402000000000000000000000000000000000000000000000000000000000000778040240200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000001dd0000000000000000000000000000000000000000,10⟩,
  ⟨[13,7],0x210000000000110620a00000008418828c38000210620a34f453,0x14813000000000000000000000000000000000000000000000000000000000000000000c81304c13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000000000f03c0940b000000000000000000000000000000000000000000000000000000000000770590940b02c0b000000000000000000000000000000000000000000000000000000076c590940b02c0b02c0f000000000000000000000000000000000000000000000000007681d0740b02c0b02c0f03c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007642900000000000000000000000000000000000000000000000000000000000000000760060140500000000000000000000000000000000000000000000000000000000000075c160140501405000000000000000000000000000000000000000000000000000000075833014050140501407000000000000000000000000000000000000000000000000007541505405014050140701c07000000000000000000000000000000000000000000000750150542a014050140701c0701c07000000000000000000000000000000000000000074c0606005014050140701c0701c0701c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240200000000000000000000000000000000000000000000000000000000000000000024020080200000000000000000000000000000000000000000000000000000000000074809000000000000000000000000000000000000000000000000000000000000000007440300c000000000000000000000000000000000000000000000000000000000000007400300c000000000000000000000000000000000000000000000000000000000001cf73803000000000000000000000000000000000000000000000000000000000000001cd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[13,8],0x10c000000000008418900000000314724b3400010c620a30f412,0x1cc000000000000000000000000000000000000000000000000000000000000000000003204c13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009425000000000000000000000000000000000000000000000000000000000000000000f02502c0b0000000000000000000000000000000000000000000000000000000000000602502c0b02c0b00000000000000000000000000000000000000000000000000001cb0741d02c0b02c0b03c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca01805000000000000000000000000000000000000000000000000000000000000001c901805014050000000000000000000000000000000000000000000000000000000001c80cc05014050140500000000000000000000000000000000000000000000000000001c705415014050140501c07000000000000000000000000000000000000000000000001c605415014050140501c0701c070000000000000000000000000000000000000000001c505415014050140501c0701c0701c070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000009008020000000000000000000000000000000000000000000000000000000000000240902400000000000000000000000000000000000000000000000000000000000000710090240000000000000000000000000000000000000000000000000000000000000070c09024000000000000000000000000000000000000000000000000000000000000007080300c000000000000000000000000000000000000000000000000000000000001c170000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,9],0x4000000000000314800000000210620a3000000851c92cd390,0x13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c0940b0000000000000000000000000000000000000000000000000000000000000003c0940b02c0b00000000000000000000000000000000000000000000000000000006fc1d0740b02c0b02c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a006000000000000000000000000000000000000000000000000000000000000000006f806014050000000000000000000000000000000000000000000000000000000000006f406014050140500000000000000000000000000000000000000000000000000000006f006014050140501407000000000000000000000000000000000000000000000000006ec1501405014050140701c070000000000000000000000000000000000000000000006e80605405014050140701c0701c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000009024000000000000000000000000000000000000000000000000000000000000000000902400000000000000000000000000000000000000000000000000000000000000001b902409000000000000000000000000000000000000000000000000000000000000001b802403000000000000000000000000000000000000000000000000000000000000001b7008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[13,10],0x21070000000010c51ca30000004418828d3d1,0xd025000000000000000000000000000000000000000000000000000000000000000000d02502c0b0000000000000000000000000000000000000000000000000000000000180600b02c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000000000000000000000000000000000000000000028018050000000000000000000000000000000000000000000000000000000000000003d018050140500000000000000000000000000000000000000000000000000000000003d018050140501405000000000000000000000000000000000000000000000000006d81501805014050140501c070000000000000000000000000000000000000000000006d41501805014050140501c0701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000240900000000000000000000000000000000000000000000000000000000000000000024090000000000000000000000000000000000000000000000000000000000000000002409000000000000000000000000000000000000000000000000000000000000000006d009024000000000000000000000000000000000000000000000000000000000001b300c02000000000000000000000000000000000000000000000000000000000000001b200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[13,11],0xc50000000000841c82c000000314828c390,0x340940b0000000000000000000000000000000000000000000000000000000000000000702c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a806000000000000000000000000000000000000000000000000000000000000000000a006014050000000000000000000000000000000000000000000000000000000001b10f406014050140500000000000000000000000000000000000000000000000000000000cc06014050140501407000000000000000000000000000000000000000000000001b00540601405014050140701c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090080000000000000000000000000000000000000000000000000000000000000000009024000000000000000000000000000000000000000000000000000000000000006bc09024000000000000000000000000000000000000000000000000000000000000006b809024000000000000000000000000000000000000000000000000000000000000006b409008000000000000000000000000000000000000000000000000000000000000006b002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[13,12],0x4300000000000314728000000210724b390,0x25000000000000000000000000000000000000000000000000000000000000000000001802c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007501805000000000000000000000000000000000000000000000000000000000000000280180501405000000000000000000000000000000000000000000000000000000000023018050140501405000000000000000000000000000000000000000000000000006ac1501805014050140501c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a8020000000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000001a901002000000000000000000000000000000000000000000000000000000000000001a802402000000000000000000000000000000000000000000000000000000000000001a702402000000000000000000000000000000000000000000000000000000000000699a5008000000000000000000000000000000000000000000000000000000000000006900000000000000000000000000000000000000,10⟩,
  ⟨[13,13],0x210728000000110620b350,0x1d4060000000000000000000000000000000000000000000000000000000000000000068c06014050000000000000000000000000000000000000000000000000000000001a208c06014050140500000000000000000000000000000000000000000000000000685a0018060140501405014070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000067c04008000000000000000000000000000000000000000000000000000000000000006780200800000000000000000000000000000000000000000000000000000000000000674020080000000000000000000000000000000000000000000000000000000000019c66c020080000000000000000000000000000000000000000000000000000000000019a024020000000000000000000000000000000000000000000000000000000000000019900000000000000000000000000000000000,11⟩,
  ⟨[14,7],0x10c000000000008418800000004314724b3400010c51ca30e3d1,0x198000000000000000000000000000000000000000000000000000000000000000000001e0781e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec0f000000000000000000000000000000000000000000000000000000000000000001383b03c0f0000000000000000000000000000000000000000000000000000000000001380f03c0f04411000000000000000000000000000000000000000000000000000000009c0f03c0f0441104411000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029000000000000000000000000000000000000000000000000000000000000000000003301405000000000000000000000000000000000000000000000000000000000000001970140501c070000000000000000000000000000000000000000000000000000000001960140501c0701c0700000000000000000000000000000000000000000000000000001950600501c0701c0701c0b000000000000000000000000000000000000000000000001940601801c0701c0701c0b02c0b0000000000000000000000000000000000000000001930600501c0701c0701c0b02c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000090080200000000000000000000000000000000000000000000000000000000000000009008000000000000000000000000000000000000000000000000000000000000000000900c000000000000000000000000000000000000000000000000000000000000006480900c030000000000000000000000000000000000000000000000000000000000006440300c030000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[14,8],0x8000000000004318800000000210620a3000000851c92cd390,0x781e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b000000000000000000000000000000000000000000000000000000000000000000003b0ec0f0000000000000000000000000000000000000000000000000000000000006404e03c0f03c11000000000000000000000000000000000000000000000000000000063c2703c0f03c110441100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc05000000000000000000000000000000000000000000000000000000000000000000cc0501407000000000000000000000000000000000000000000000000000000000000638050140701c070000000000000000000000000000000000000000000000000000000054150140701c0701c0700000000000000000000000000000000000000000000000000634180140701c0701c0702c0b000000000000000000000000000000000000000000000630180140701c0701c0702c0b02c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000902400000000000000000000000000000000000000000000000000000000000000000090240300000000000000000000000000000000000000000000000000000000000000009024090000000000000000000000000000000000000000000000000000000000000000900c030000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,9],0x21070000000010c51c93000000441882cc3d1,0x1643b000000000000000000000000000000000000000000000000000000000000000001883b03c0f00000000000000000000000000000000000000000000000000000000018b09c0f03c0f04411000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029000000000000000000000000000000000000000000000000000000000000000000003301405000000000000000000000000000000000000000000000000000000000000000330140501c0700000000000000000000000000000000000000000000000000000000018a0140501c0701c0700000000000000000000000000000000000000000000000000001890140501c0701c0701c0b000000000000000000000000000000000000000000000621870600501c0701c0701c0b02c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000240200000000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000002409000000000000000000000000000000000000000000000000000000000000001860240900c000000000000000000000000000000000000000000000000000000000000000240300c0000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[14,10],0xc60000000000841c92c000000314828c390,0x1850ec0f0000000000000000000000000000000000000000000000000000000000006102703c0f03c1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a405000000000000000000000000000000000000000000000000000000000000000000cc05014070000000000000000000000000000000000000000000000000000000001830cc050140701c070000000000000000000000000000000000000000000000000000015054050140701c0701c0700000000000000000000000000000000000000000000000182060050140701c0701c0702c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009008000000000000000000000000000000000000000000000000000000000000000000900800000000000000000000000000000000000000000000000000000000000000604090080000000000000000000000000000000000000000000000000000000000000060009024000000000000000000000000000000000000000000000000000000000000005fc0300c0300000000000000000000000000000000000000000000000000000000000000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,11],0x8400000000004318828000000214728c350,0x1343b000000000000000000000000000000000000000000000000000000000000000000740f03c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000290000000000000000000000000000000000000000000000000000000000000000000029014050000000000000000000000000000000000000000000000000000000000005f82a0140501c0700000000000000000000000000000000000000000000000000000000cc150140501c0701c07000000000000000000000000000000000000000000000000005f4180140501c0701c0701c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000040240200000000000000000000000000000000000000000000000000000000000000004024020000000000000000000000000000000000000000000000000000000000005f004024020000000000000000000000000000000000000000000000000000000000005ec090240300000000000000000000000000000000000000000000000000000000000000002000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[14,12],0x200000000000214728000000110620b350,0x3c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f4050000000000000000000000000000000000000000000000000000000000000003d0a8050140700000000000000000000000000000000000000000000000000000000003d0a8050140701c07000000000000000000000000000000000000000000000000005e815014050140701c0701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000100200800000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000001009008000000000000000000000000000000000000000000000000000000000001790100900800000000000000000000000000000000000000000000000000000000000178008000000000000000000000000000000000000000000000000000000000000005dc0000000000000000000000000000000000000,10⟩,
  ⟨[14,13],0x10c62400000010c520a30f,0x3d000000000000000000000000000000000000000000000000000000000000000000002a014050000000000000000000000000000000000000000000000000000000000005d82a0140501c070000000000000000000000000000000000000000000000000000175054050140501c0701c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000000005d004008020000000000000000000000000000000000000000000000000000000000005cc0400802000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000017200000000000000000000000000000000000,11⟩,
  ⟨[14,14],0x852000000000841ca30e,0xa805000000000000000000000000000000000000000000000000000000000000001710a80501407000000000000000000000000000000000000000000000000000000005415014050140701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000100200800000000000000000000000000000000000000000000000000000000000170010020080000000000000000000000000000000000000000000000000000000005bd6e010020080000000000000000000000000000000000000000000000000000000005b402008000000000000000000000000000000000000000000000000000000000000005b000000000000000000000000000000000,12⟩,
  ⟨[15,6],0xc000000000008418800000004314724b3400010c51c930e3d1,0x2609835000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c110000000000000000000000000000000000000000000000000000000000000000016011044130000000000000000000000000000000000000000000000000000000000005ac110441304c1300000000000000000000000000000000000000000000000000000005a8110441304c130681a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000000000001501c070000000000000000000000000000000000000000000000000000000000000001801c0702c0b00000000000000000000000000000000000000000000000000000000001801c0702c0b02c0b00000000000000000000000000000000000000000000000000001690740702c0b02c0b02c0f000000000000000000000000000000000000000000000001680741d02c0b02c0b02c0f03c0f0000000000000000000000000000000000000000001675981d02c0b02c0b02c0f03c0f03c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016500000000000000000000000000000000000000000000000000000000000000000000020080200000000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000000000000000000000000000000000000000000300c020000000000000000000000000000000000000000000000000000000000005900300c0300800000000000000000000000000000000000000000000000000000000058c030000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[15,7],0x8000000000004314800000000210620b3000000841c92ce390,0x9826000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073000000000000000000000000000000000000000000000000000000000000000000005804411000000000000000000000000000000000000000000000000000000000000000740441104c130000000000000000000000000000000000000000000000000000000589610441104c1304c1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009407000000000000000000000000000000000000000000000000000000000000000000f00701c0b0000000000000000000000000000000000000000000000000000000000005800701c0b02c0b00000000000000000000000000000000000000000000000000000000600701c0b02c0b02c0b0000000000000000000000000000000000000000000000015f5781d01c0b02c0b02c0b03c0f0000000000000000000000000000000000000000000005741d01c0b02c0b02c0b03c0f03c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000015c00c000000000000000000000000000000000000000000000000000000000000000015b00c030000000000000000000000000000000000000000000000000000000000000015a00c030000000000000000000000000000000000000000000000000000000000005655800c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0x21470000000010c520a2c00000841882cd390,0x160730000000000000000000000000000000000000000000000000000000000000015716011044130000000000000000000000000000000000000000000000000000000001560c8110441304c13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000000000003c01c070000000000000000000000000000000000000000000000000000000000000003c01c0702c0b00000000000000000000000000000000000000000000000000000005541801c0702c0b02c0b00000000000000000000000000000000000000000000000000551530740702c0b02c0b02c0f000000000000000000000000000000000000000000000001520740702c0b02c0b02c0f03c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000000000000000000000024090000000000000000000000000000000000000000000000000000000000000000002409000000000000000000000000000000000000000000000000000000000000001510240300000000000000000000000000000000000000000000000000000000000000150024030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0xc60000000000841892c000004314724c38f,0x520441100000000000000000000000000000000000000000000000000000000000053c320441104c13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009407000000000000000000000000000000000000000000000000000000000000000000f00701c0b0000000000000000000000000000000000000000000000000000000000000a40701c0b02c0b000000000000000000000000000000000000000000000000000014e0600701c0b02c0b02c0b0000000000000000000000000000000000000000000000014d5300701c0b02c0b02c0b03c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000900c0000000000000000000000000000000000000000000000000000000000000052c0900c0000000000000000000000000000000000000000000000000000000000000052800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0x840000000000441882c000000214724b34e,0x52458000000000000000000000000000000000000000000000000000000000000000000c81104413000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000000005202501c0700000000000000000000000000000000000000000000000000000000000051c2901c0702c0b00000000000000000000000000000000000000000000000000000000601801c0702c0b02c0b000000000000000000000000000000000000000000000001465141d01c0702c0b02c0b02c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000902400000000000000000000000000000000000000000000000000000000000000001440240000000000000000000000000000000000000000000000000000000000000000143024000000000000000000000000000000000000000000000000000000000000000014200c0300000000000000000000000000000000000000000000000000000000000000141008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0x300000000000314728000000210724b34e,0x2704411000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002909407000000000000000000000000000000000000000000000000000000000000000340a40701c0b00000000000000000000000000000000000000000000000000000000003c0a40701c0b02c0b00000000000000000000000000000000000000000000000000500180600701c0b02c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240200000000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000013f024090000000000000000000000000000000000000000000000000000000000000013e010020000000000000000000000000000000000000000000000000000000000000013d024030000000000000000000000000000000000000000000000000000000000000013c024020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,12],0x10000000000011062400000010c520a30d,0x11000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034000000000000000000000000000000000000000000000000000000000000000000d02901c070000000000000000000000000000000000000000000000000000000000000d02901c0702c0b000000000000000000000000000000000000000000000000000013b0600701c0702c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a00000000000000000000000000000000000000000000000000000000000000000000040080000000000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000004e409008000000000000000000000000000000000000000000000000000000000000004e004008000000000000000000000000000000000000000000000000000000000000004dc090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[15,13],0x841882ce,0x1002000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000040080000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,11⟩,
  ⟨[15,14],0x8418828c,0x4d804000000000000000000000000000000000000000000000000000000000000000004d402008000000000000000000000000000000000000000000000000000000000000004d002008000000000000000000000000000000000000000000000000000000000000004cc020080000000000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,15],0x314728d,0x400802000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000000000100900800000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,13⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,6],0x4000000000000210600000000210620a30000008520a30d390,0x5700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000681a000000000000000000000000000000000000000000000000000000000000000000681a0681e0000000000000000000000000000000000000000000000000000000000000681a0681e0781e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0b000000000000000000000000000000000000000000000000000000000000000000600b02c0b0000000000000000000000000000000000000000000000000000000000000740b02c0b03c0f00000000000000000000000000000000000000000000000000000000740b02c0b03c0f03c0f000000000000000000000000000000000000000000000000004c82702c0b03c0f03c0f044110000000000000000000000000000000000000000000004c53002c0b03c0f03c0f044110441100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000004bc0300c020000000000000000000000000000000000000000000000000000000000004b80300c030000000000000000000000000000000000000000000000000000000000004b40300c030080000000000000000000000000000000000000000000000000000000000012c00c0300c0000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[16,7],0x10600000000210620a30000004314724c34f,0x4ac1a0681a0000000000000000000000000000000000000000000000000000000000004a81a0681a0781e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a43b000000000000000000000000000000000000000000000000000000000000000004a03b02c0b00000000000000000000000000000000000000000000000000000000000049c2502c0b02c0f00000000000000000000000000000000000000000000000000000004981d02c0b02c0f03c0f000000000000000000000000000000000000000000000000004952402c0b02c0f03c0f03c1100000000000000000000000000000000000000000000048d2209c0b02c0f03c0f03c11044110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000004840300c0000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[16,8],0x210620a30e,0x8000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[16,9],0x210620a30e,0x8000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000000024030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[16,10],0x10620a30e,0x2402000000000000000000000000000000000000000000000000000000000000000000240200000000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0xc51c92cd,0x2008000000000000000000000000000000000000000000000000000000000000000000900800000000000000000000000000000000000000000000000000000000000000000090080000000000000000000000000000000000000000000000000000000000000000009008000000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0xc51c92cd,0x400802000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000000000000402402000000000000000000000000000000000000000000000000000000000000000090000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[16,13],0x8418828c,0x1002000000000000000000000000000000000000000000000000000000000000000000100200800000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000001002008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[16,14],0x314728d,0x400802000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000000000240200000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000,12⟩,
  ⟨[16,15],0x314724c,0x11f010020000000000000000000000000000000000000000000000000000000000000011e010020080000000000000000000000000000000000000000000000000000000000011d01002008000000000000000000000000000000000000000000000000000000000000040080000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,13⟩,
  ⟨[16,16],0x10624c,0x470040080200000000000000000000000000000000000000000000000000000000000046c040080200000000000000000000000000000000000000000000000000000000011a00800000000000000000000000000000000000000000000000000000000000000464030000000000000000000000000,14⟩,
  ⟨[17,6],0x314724b34f,0x200000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000300c0200000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[17,7],0x210620a30e,0xc000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[17,8],0x10620a30e,0x24000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[17,9],0x10620a30e,0x80000000000000000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000240300000000000000000000000000000000000000000000000000000000000000000024030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[17,10],0xc51c92cd,0x2000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,11],0xc51c92cd,0x9008000000000000000000000000000000000000000000000000000000000000000000900800000000000000000000000000000000000000000000000000000000000000000090080000000000000000000000000000000000000000000000000000000000000000009008000000000000000000000000000000000000000000000000000000000000000000900c0000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,9⟩,
  ⟨[17,12],0x418828c,0x802000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,10⟩,
  ⟨[17,13],0x418828c,0x460020080000000000000000000000000000000000000000000000000000000000000045c020080000000000000000000000000000000000000000000000000000000000000045802008000000000000000000000000000000000000000000000000000000000000000240200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[17,14],0x314724c,0x400802000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000000000000300800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[17,15],0x14724c,0x115010020080000000000000000000000000000000000000000000000000000000000011401002008000000000000000000000000000000000000000000000000000000000000040240200000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,13⟩,
  ⟨[17,16],0x10620a,0x44c0400802000000000000000000000000000000000000000000000000000000000000448040080200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,14⟩,
  ⟨[17,17],0x8520b,0x100200000000000000000000000000000000000000000000000000000000000000111010020080000000000000000000000000000000000000000000000000000000004410f000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,15⟩,
  ⟨[18,5],0x314724b34f,0x20000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000000000000000000000000000000000000000000300c020000000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[18,6],0x10620a30e,0x8000000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[18,7],0x10620a30e,0xc000000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000,5⟩,
  ⟨[18,8],0x10620a30e,0x24000000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000000024030000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,6⟩,
  ⟨[18,9],0xc51c92cd,0x3000000000000000000000000000000000000000000000000000000000000000000000900c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,7⟩,
  ⟨[18,10],0x418828c,0xc0000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,8⟩,
  ⟨[18,11],0x418828c,0x800000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[18,12],0x418828c,0x10020000000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000100200000000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,10⟩,
  ⟨[18,13],0x14724c,0x4008000000000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,11⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,14],0x14724b,0x10e010020000000000000000000000000000000000000000000000000000000000000010d008020000000000000000000000000000000000000000000000000000000000000000300800000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,12⟩,
  ⟨[18,15],0x10620a,0x430040080000000000000000000000000000000000000000000000000000000000000042c020080000000000000000000000000000000000000000000000000000000000000002402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13⟩,
  ⟨[18,16],0x9,0x0,14⟩,
  ⟨[18,17],0x8,0x0,15⟩,
  ⟨[18,18],0x8,0x0,16⟩,
  ⟨[19,5],0x10620a30e,0xc000000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000c03000000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000,3⟩,
  ⟨[19,6],0x10620a30e,0xc000000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000002403000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,4⟩,
  ⟨[19,7],0x10620a30e,0xc000000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000042800000000000000000000000000000000,5⟩,
  ⟨[19,8],0x51c92cd,0x3000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,6⟩,
  ⟨[19,9],0x418828c,0xc000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,7⟩,
  ⟨[19,10],0x418828c,0x800000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000,8⟩,
  ⟨[19,11],0x418828c,0x8020000000000000000000000000000000000000000000000000000000000000000002402000000000000000000000000000000000000000000000000000000000000000000240200000000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000,9⟩,
  ⟨[19,12],0xa,0x0,10⟩,
  ⟨[19,13],0x9,0x0,11⟩,
  ⟨[19,14],0x9,0x0,12⟩,
  ⟨[19,15],0x9,0x0,13⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,16],0x8,0x0,14⟩,
  ⟨[19,17],0x8,0x0,15⟩,
  ⟨[19,18],0x8,0x0,16⟩,
  ⟨[19,19],0x7,0x0,17⟩,
  ⟨[20,5],0x10620a30e,0xc000000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000c03000000000000000000000000000000000000000000000000000000000000000004240300c000000000000000000000000000,3⟩,
  ⟨[20,6],0x51c92cd,0x20000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000,4⟩,
  ⟨[20,7],0x51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000,5⟩,
  ⟨[20,8],0xb,0x0,6⟩,
  ⟨[20,9],0xa,0x0,7⟩,
  ⟨[20,10],0xa,0x0,8⟩,
  ⟨[20,11],0xa,0x0,9⟩,
  ⟨[20,12],0x9,0x0,10⟩,
  ⟨[20,13],0x9,0x0,11⟩,
  ⟨[20,14],0x9,0x0,12⟩,
  ⟨[20,15],0x8,0x0,13⟩,
  ⟨[20,16],0x8,0x0,14⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,17],0x8,0x0,15⟩,
  ⟨[20,18],0x7,0x0,16⟩,
  ⟨[20,19],0x7,0x0,17⟩,
  ⟨[20,20],0x7,0x0,18⟩,
  ⟨[21,5],0xb,0x0,3⟩,
  ⟨[21,6],0xb,0x0,4⟩,
  ⟨[21,7],0xb,0x0,5⟩,
  ⟨[21,8],0xa,0x0,6⟩,
  ⟨[21,9],0xa,0x0,7⟩,
  ⟨[21,10],0xa,0x0,8⟩,
  ⟨[21,11],0x9,0x0,9⟩,
  ⟨[21,12],0x9,0x0,10⟩,
  ⟨[21,13],0x9,0x0,11⟩,
  ⟨[21,14],0x8,0x0,12⟩,
  ⟨[21,15],0x8,0x0,13⟩,
  ⟨[21,16],0x8,0x0,14⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,17],0x7,0x0,15⟩,
  ⟨[21,18],0x7,0x0,16⟩,
  ⟨[21,19],0x7,0x0,17⟩,
  ⟨[21,20],0x7,0x0,18⟩,
  ⟨[21,21],0x6,0x0,19⟩,
  ⟨[22,4],0xb,0x0,2⟩,
  ⟨[22,5],0xb,0x0,3⟩,
  ⟨[22,6],0xb,0x0,4⟩,
  ⟨[22,7],0xa,0x0,5⟩,
  ⟨[22,8],0xa,0x0,6⟩,
  ⟨[22,9],0xa,0x0,7⟩,
  ⟨[22,10],0x9,0x0,8⟩,
  ⟨[22,11],0x9,0x0,9⟩,
  ⟨[22,12],0x9,0x0,10⟩,
  ⟨[22,13],0x8,0x0,11⟩,
  ⟨[22,14],0x8,0x0,12⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,15],0x8,0x0,13⟩,
  ⟨[22,16],0x7,0x0,14⟩,
  ⟨[22,17],0x7,0x0,15⟩,
  ⟨[22,18],0x7,0x0,16⟩,
  ⟨[22,19],0x7,0x0,17⟩,
  ⟨[22,20],0x6,0x0,18⟩,
  ⟨[22,21],0x6,0x0,19⟩,
  ⟨[23,4],0xb,0x0,2⟩,
  ⟨[23,5],0xb,0x0,3⟩,
  ⟨[23,6],0xa,0x0,4⟩,
  ⟨[23,7],0xa,0x0,5⟩,
  ⟨[23,8],0xa,0x0,6⟩,
  ⟨[23,9],0x9,0x0,7⟩,
  ⟨[23,10],0x9,0x0,8⟩,
  ⟨[23,11],0x9,0x0,9⟩,
  ⟨[23,12],0x8,0x0,10⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,13],0x8,0x0,11⟩,
  ⟨[23,14],0x8,0x0,12⟩,
  ⟨[23,15],0x7,0x0,13⟩,
  ⟨[23,16],0x7,0x0,14⟩,
  ⟨[23,17],0x7,0x0,15⟩,
  ⟨[23,18],0x7,0x0,16⟩,
  ⟨[24,4],0xb,0x0,2⟩,
  ⟨[24,5],0xa,0x0,3⟩,
  ⟨[24,6],0xa,0x0,4⟩,
  ⟨[24,7],0xa,0x0,5⟩,
  ⟨[24,8],0x9,0x0,6⟩,
  ⟨[24,9],0x9,0x0,7⟩,
  ⟨[24,10],0x9,0x0,8⟩,
  ⟨[24,11],0x8,0x0,9⟩,
  ⟨[24,12],0x8,0x0,10⟩,
  ⟨[24,13],0x8,0x0,11⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,14],0x7,0x0,12⟩,
  ⟨[24,15],0x7,0x0,13⟩,
  ⟨[25,4],0xa,0x0,2⟩,
  ⟨[25,5],0xa,0x0,3⟩,
  ⟨[25,6],0xa,0x0,4⟩,
  ⟨[25,7],0x9,0x0,5⟩,
  ⟨[25,8],0x9,0x0,6⟩,
  ⟨[25,9],0x9,0x0,7⟩,
  ⟨[25,10],0x8,0x0,8⟩,
  ⟨[25,11],0x8,0x0,9⟩,
  ⟨[25,12],0x8,0x0,10⟩,
  ⟨[26,4],0xa,0x0,2⟩,
  ⟨[26,5],0xa,0x0,3⟩,
  ⟨[26,6],0x9,0x0,4⟩,
  ⟨[26,7],0x9,0x0,5⟩,
  ⟨[26,8],0x9,0x0,6⟩]
def gateData13 : Array RowGate := #[
  ⟨[26,9],0x8,0x0,7⟩,
  ⟨[27,4],0xa,0x0,2⟩,
  ⟨[27,5],0x9,0x0,3⟩,
  ⟨[27,6],0x9,0x0,4⟩,
  ⟨[10,10,9],0xc51ca30f,0x400804000000000000000000000000000000000000000000000000000000000000000040080200802000000000000000000000000000000000000000000000000000000000004008020080200000000000000000000000000000000000000000000000000000004200900800000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000010700000000000000000000000000000000000,28⟩,
  ⟨[10,10,10],0x841c930e,0x1002000000000000000000000000000000000000000000000000000000000000000000100200802000000000000000000000000000000000000000000000000000000000106010020080200800000000000000000000000000000000000000000000000000000000400802008000000000000000000000000000000000000000000000000000000000414090080000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000,29⟩,
  ⟨[11,10,9],0x841c930e,0x1004000000000000000000000000000000000000000000000000000000000000000000100200802000000000000000000000000000000000000000000000000000000000103010020080200000000000000000000000000000000000000000000000000000000000902400008000000000000000000000000000000000000000000000000000000000408020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[11,10,10],0x441892cd,0x400000000000000000000000000000000000000000000000000000000000000000404040100200000000000000000000000000000000000000000000000000000000000040004010020080200000000000000000000000000000000000000000000000000000ff00809008020000000000000000000000000000000000000000000000000000000000090080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[11,11,8],0x851ca30e,0x1004000000000000000000000000000000000000000000000000000000000000000fe0100200802000000000000000000000000000000000000000000000000000000000004008020080200000000000000000000000000000000000000000000000000000003f402008000000000000000000000000000000000000000000000000000000000000003f0020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[11,11,9],0x841892cc,0x3ec04000000000000000000000000000000000000000000000000000000000000000003e8040100200000000000000000000000000000000000000000000000000000000000001004008020080000000000000000000000000000000000000000000000000000000f900802000020000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[11,11,10],0x4318828d,0x40000000000000000000000000000000000000000000000000000000000000000000004010040000000000000000000000000000000000000000000000000000000000000100401004008020000000000000000000000000000000000000000000000000000000010020080200800000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000f8000000000000000000000000000000,32⟩,
  ⟨[11,11,11],0x314828d,0x40100400000000000000000000000000000000000000000000000000000000000000004010040100200000000000000000000000000000000000000000000000000000003dc0400802008000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000,33⟩,
  ⟨[12,10,9],0x8418928c,0x100400000000000000000000000000000000000000000000000000000000000000000010020240200000000000000000000000000000000000000000000000000000000000001002008020000000000000000000000000000000000000000000000000000000000f602402008000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[12,10,10],0x4314828d,0x400000000000000000000000000000000000000000000000000000000000000000000040100400000000000000000000000000000000000000000000000000000000000000004010020080200000000000000000000000000000000000000000000000000000000100900802000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,29⟩,
  ⟨[12,11,8],0x8418928c,0x1004000000000000000000000000000000000000000000000000000000000000000000100202402000000000000000000000000000000000000000000000000000000000000008020080200000000000000000000000000000000000000000000000000000000000400802000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[12,11,9],0x4314828d,0x4000000000000000000000000000000000000000000000000000000000000000000000401004000000000000000000000000000000000000000000000000000000000000000040080200800000000000000000000000000000000000000000000000000000000001002008020000000000000000000000000000000000000000000000000000000000000100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩]
def gateData14 : Array RowGate := #[
  ⟨[12,11,10],0x214828c,0x100400000000000000000000000000000000000000000000000000000000000000004010040080200000000000000000000000000000000000000000000000000000003d404008020080000000000000000000000000000000000000000000000000000000003d00900800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[12,11,11],0x210728c,0x10040000000000000000000000000000000000000000000000000000000000000000001004010020000000000000000000000000000000000000000000000000000000000f3010020080000000000000000000000000000000000000000000000000000000003c8040240200000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,33⟩,
  ⟨[12,12,8],0x4418828d,0x4000000000000000000000000000000000000000000000000000000000000000000100400802000000000000000000000000000000000000000000000000000000000000010040080200800000000000000000000000000000000000000000000000000000000001002008000000000000000000000000000000000000000000000000000000000000000100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[12,12,9],0x314828d,0x40100400000000000000000000000000000000000000000000000000000000000000004010040080200000000000000000000000000000000000000000000000000000003c404008020080000000000000000000000000000000000000000000000000000000003c00400800000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000,35⟩,
  ⟨[12,12,10],0x210724c,0x10040000000000000000000000000000000000000000000000000000000000000000001004010040000000000000000000000000000000000000000000000000000000000ef0100200800000000000000000000000000000000000000000000000000000000000004008000000000000000000000000000000000000000000000000000000000000003b8000000000000000000000000000,36⟩,
  ⟨[12,12,11],0x110724c,0xed000000000000000000000000000000000000000000000000000000000000000003b004010040000000000000000000000000000000000000000000000000000000000eb3a804024020000000000000000000000000000000000000000000000000000000000e9010020000000000000000000000000000000000000000000000000000000000003a0000000000000000000000000000,37⟩,
  ⟨[12,12,12],0xc520b,0xe739804000000000000000000000000000000000000000000000000000000000000000e53900400802000000000000000000000000000000000000000000000000000000038c0900c020000000000000000000000000000000000000000000000000000000000e20000000000000000000000000,38⟩,
  ⟨[13,10,9],0x4314828d,0x4000000000000000000000000000000000000000000000000000000000000000000000402402000000000000000000000000000000000000000000000000000000000000000040080200800000000000000000000000000000000000000000000000000000000002409008020000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000072000000000000000000000000000000,28⟩,
  ⟨[13,10,10],0x314828d,0xe101004000000000000000000000000000000000000000000000000000000000000000e00100400802000000000000000000000000000000000000000000000000000000037c090240200800000000000000000000000000000000000000000000000000000000002402000000000000000000000000000000000000000000000000000000000000000de1c8000000000000000000000000000,29⟩,
  ⟨[13,11,8],0x4418828d,0x4000000000000000000000000000000000000000000000000000000000000000003740402402000000000000000000000000000000000000000000000000000000000000010090080200800000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[13,11,9],0x314828d,0xdc01004000000000000000000000000000000000000000000000000000000000000000040100900802000000000000000000000000000000000000000000000000000000036c02024020000000000000000000000000000000000000000000000000000000000001c4020000000000000000000000000000000000000000000000000000000000000006f000000000000000000000000000000,31⟩,
  ⟨[13,11,10],0x214724c,0x1004000000000000000000000000000000000000000000000000000000000000000040100401002000000000000000000000000000000000000000000000000000000000004008090080000000000000000000000000000000000000000000000000000000000000900800000000000000000000000000000000000000000000000000000000000000368000000000000000000000000000,32⟩,
  ⟨[13,11,11],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000100401004000000000000000000000000000000000000000000000000000000000000010020240000000000000000000000000000000000000000000000000000000000000002402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[13,12,8],0x314828d,0x401002000000000000000000000000000000000000000000000000000000000000000040100200802000000000000000000000000000000000000000000000000000000036402008000000000000000000000000000000000000000000000000000000000000001c40200000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000,34⟩,
  ⟨[13,12,9],0x214724c,0x100400000000000000000000000000000000000000000000000000000000000000004010040100200000000000000000000000000000000000000000000000000000000000400809008000000000000000000000000000000000000000000000000000000000000040080000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,35⟩,
  ⟨[13,12,10],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000100401004000000000000000000000000000000000000000000000000000000000000010020240000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩]
def gateData15 : Array RowGate := #[
  ⟨[13,12,11],0x10620a,0x360040100400000000000000000000000000000000000000000000000000000000000035c0401009000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000,37⟩,
  ⟨[13,12,12],0xc51c9,0xd635404000000000000000000000000000000000000000000000000000000000000000d434c0401002000000000000000000000000000000000000000000000000000000000004024020000000000000000000000000000000000000000000000000000000000000000300000000000000000000,38⟩,
  ⟨[13,13,7],0x4314828d,0xd200000000000000000000000000000000000000000000000000000000000000000000d10100200000000000000000000000000000000000000000000000000000000000000004010020080200000000000000000000000000000000000000000000000000000000080200800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000006f000000000000000000000000000000,39⟩,
  ⟨[13,13,8],0x4314824c,0x4000000000000000000000000000000000000000000000000000000000000000000000401004000000000000000000000000000000000000000000000000000000000000000040100400802000000000000000000000000000000000000000000000000000000034004008020000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[13,13,9],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000100401004000000000000000000000000000000000000000000000000000000000000010020240000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[13,13,10],0xc51ca,0x401004000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[13,13,11],0xc51c9,0xcf01004000000000000000000000000000000000000000000000000000000000000000ce0100400800000000000000000000000000000000000000000000000000000000000004008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[13,13,12],0x841ca,0x334cc0000000000000000000000000000000000000000000000000000000000000000032cca010040000000000000000000000000000000000000000000000000000000000c9010090000000000000000000000000000000000000000000000000000000000003200300000000000000000000,44⟩,
  ⟨[13,13,13],0x4189,0x31cc63146e000000000000000000000000000000000000000000000000000000000000010030080000000000000000000000000000000000000000000000000000000000000000c00000000000000000,45⟩,
  ⟨[14,10,9],0x314724b,0x401004000000000000000000000000000000000000000000000000000000000000000040080200800000000000000000000000000000000000000000000000000000000000009008020000000000000000000000000000000000000000000000000000000000000000900800000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,28⟩,
  ⟨[14,10,10],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000100400802000000000000000000000000000000000000000000000000000000000000024020080000000000000000000000000000000000000000000000000000000000000000c02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[14,11,8],0x314724b,0x401004000000000000000000000000000000000000000000000000000000000000000040080200800000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[14,11,9],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000100400802000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[14,11,10],0x10620b,0x100401002000000000000000000000000000000000000000000000000000000000000010090080000000000000000000000000000000000000000000000000000000000000002402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[14,11,11],0x10620a,0x310040100400000000000000000000000000000000000000000000000000000000000030c040240200000000000000000000000000000000000000000000000000000000000001003008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[14,12,8],0x210620a,0x1002000000000000000000000000000000000000000000000000000000000000000000100200802000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩]
def gateData16 : Array RowGate := #[
  ⟨[14,12,9],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000100401002000000000000000000000000000000000000000000000000000000000000010090080000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[14,12,10],0x10620a,0x3080401004000000000000000000000000000000000000000000000000000000000000304090240200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[14,12,11],0xc51c9,0xc001004000000000000000000000000000000000000000000000000000000000000000bf0100900800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[14,12,12],0x441ca,0x4000000000000000000000000000000000000000000000000000000000000000002f804010020000000000000000000000000000000000000000000000000000000000040240300800000000000000000000000000000000000000000000000000000000000c0300000000000000000000,38⟩,
  ⟨[14,13,7],0x210620a,0x1002000000000000000000000000000000000000000000000000000000000000000000100200802000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[14,13,8],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000100400802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[14,13,9],0x10620a,0x2f404010040000000000000000000000000000000000000000000000000000000000002f0090240200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[14,13,10],0xc51c9,0xbb01004000000000000000000000000000000000000000000000000000000000000000040240200800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[14,13,11],0xc51c9,0x6d01004000000000000000000000000000000000000000000000000000000000000000ba0100400802000000000000000000000000000000000000000000000000000000000004008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[14,13,12],0x4189,0x2e4b801004000000000000000000000000000000000000000000000000000000000000010090000000000000000000000000000000000000000000000000000000000000000300000000000000000000,44⟩,
  ⟨[14,13,13],0x4189,0x2dc6c2d86e000000000000000000000000000000000000000000000000000000000000010090080000000000000000000000000000000000000000000000000000000000000300c00000000000000000,45⟩,
  ⟨[14,14,7],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000100400802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[14,14,8],0x10620a,0x2d404010020000000000000000000000000000000000000000000000000000000000002d0090080200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[14,14,9],0xc51c9,0xb301004000000000000000000000000000000000000000000000000000000000000000b20240200800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[14,14,10],0xc51c9,0x6d01004000000000000000000000000000000000000000000000000000000000000000040100900800000000000000000000000000000000000000000000000000000000000004008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[14,14,11],0x84189,0x2c404000000000000000000000000000000000000000000000000000000000000000002c00401002000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000300000000000000000000,50⟩]
def gateData17 : Array RowGate := #[
  ⟨[14,14,12],0x4189,0x2bc6c2b804000000000000000000000000000000000000000000000000000000000000010090080000000000000000000000000000000000000000000000000000000000000300c00000000000000000,51⟩,
  ⟨[14,14,13],0x3148,0xad2b0ab000000000000000000000000000000000000000000000000000000000000000040240200000000000000000000000000000000000000000000000000000000000000c00000000000000000,52⟩,
  ⟨[14,14,14],0x3147,0xaa2a4a8000000000000000000000000000000000000000000000000000000000000000a70100300000000000000000000000000000000000000000000000000000000000000003000000000000000,53⟩,
  ⟨[15,10,9],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000100900802000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[15,10,10],0x10620a,0x100401002000000000000000000000000000000000000000000000000000000000000024020080000000000000000000000000000000000000000000000000000000000000000c02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[15,11,8],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000000240900800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[15,11,9],0x10620a,0x100402402000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[15,11,10],0x10620a,0x1004010040000000000000000000000000000000000000000000000000000000000000100900800000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000,32⟩,
  ⟨[15,11,11],0xc51c9,0x401004000000000000000000000000000000000000000000000000000000000000000040100200000000000000000000000000000000000000000000000000000000000000009008000000000000000000000000000000000000000000000000000000000000000000300000000000000000000,33⟩,
  ⟨[15,12,8],0x10620a,0x100400802000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[15,12,9],0x10620a,0x1004010040000000000000000000000000000000000000000000000000000000000000100900800000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000,35⟩,
  ⟨[15,12,10],0xc51c9,0x401004000000000000000000000000000000000000000000000000000000000000000040240200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[15,12,11],0xc51c9,0xa601004000000000000000000000000000000000000000000000000000000000000000a50100400800000000000000000000000000000000000000000000000000000000000004008000000000000000000000000000000000000000000000000000000000000000000300000000000000000000,37⟩,
  ⟨[15,12,12],0x4189,0x290a301002000000000000000000000000000000000000000000000000000000000000010030080000000000000000000000000000000000000000000000000000000000000300c00000000000000000,38⟩,
  ⟨[15,13,7],0x10620a,0x100400802000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[15,13,8],0x10620a,0x100401002000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩]
def gateData18 : Array RowGate := #[
  ⟨[15,13,9],0xc51c9,0x401004000000000000000000000000000000000000000000000000000000000000000040240200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[15,13,10],0x441ca,0x4000000000000000000000000000000000000000000000000000000000000000000100200800000000000000000000000000000000000000000000000000000000000004008000000000000000000000000000000000000000000000000000000000000000000300000000000000000000,42⟩,
  ⟨[15,13,11],0x4189,0x2880400802000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000c00000000000000000,43⟩,
  ⟨[15,13,12],0x2148,0x28404000000000000000000000000000000000000000000000000000000000000000090080000000000000000000000000000000000000000000000000000000000000000000000000000000000,44⟩,
  ⟨[15,13,13],0x2148,0x2809f0000000000000000000000000000000000000000000000000000000000000000900c0200000000000000000000000000000000000000000000000000000000000000c00000000000000000,45⟩,
  ⟨[15,14,7],0x10620a,0x100401002000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[15,14,8],0xc51c9,0x401004000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[15,14,9],0xc51c9,0x9e010040000000000000000000000000000000000000000000000000000000000000009d0100200800000000000000000000000000000000000000000000000000000000000004008000000000000000000000000000000000000000000000000000000000000000000300000000000000000000,48⟩,
  ⟨[15,14,10],0x4189,0x100900800000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000c00000000000000000,49⟩,
  ⟨[15,14,11],0x4188,0x2709b01002000000000000000000000000000000000000000000000000000000000000268090080000000000000000000000000000000000000000000000000000000000000000000000000000000000,50⟩,
  ⟨[15,14,12],0x2148,0x264040000000000000000000000000000000000000000000000000000000000000000900c0000000000000000000000000000000000000000000000000000000000000000c00000000000000000,51⟩,
  ⟨[15,14,13],0x2148,0x26097000000000000000000000000000000000000000000000000000000000000000040240300000000000000000000000000000000000000000000000000000000000000c00000000000000000,52⟩,
  ⟨[15,14,14],0x6,0x0,53⟩,
  ⟨[15,15,6],0x10620a,0x100401002000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[15,15,7],0xc51c9,0x401004000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[15,15,8],0xc51c9,0x401004000000000000000000000000000000000000000000000000000000000000000040100200000000000000000000000000000000000000000000000000000000000000096008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,56⟩]
def gateData19 : Array RowGate := #[
  ⟨[15,15,9],0x4189,0x100900800000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,57⟩,
  ⟨[15,15,10],0x4188,0x2549401002000000000000000000000000000000000000000000000000000000000000024030000000000000000000000000000000000000000000000000000000000000000000000000000000000000,58⟩,
  ⟨[15,15,11],0x4188,0x24c9201004000000000000000000000000000000000000000000000000000000000000010090080000000000000000000000000000000000000000000000000000000000000000000000000000000000,59⟩,
  ⟨[15,15,12],0x3147,0x912408f000000000000000000000000000000000000000000000000000000000000000040240200000000000000000000000000000000000000000000000000000000000000000000000000000000,60⟩,
  ⟨[15,15,13],0x6,0x0,61⟩,
  ⟨[15,15,14],0x6,0x0,62⟩,
  ⟨[15,15,15],0x6,0xc000000000000,63⟩,
  ⟨[16,10,9],0x10620a,0x100400802000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000002402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[16,10,10],0xc51ca,0x401002000000000000000000000000000000000000000000000000000000000000000090080000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[16,11,8],0x10620a,0x100900800000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[16,11,9],0x10620a,0x100402402000000000000000000000000000000000000000000000000000000000000010090080000000000000000000000000000000000000000000000000000000000000000809000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[16,11,10],0xc51c9,0x8e01004000000000000000000000000000000000000000000000000000000000000000090240200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[16,11,11],0xc51c9,0x6b184040000000000000000000000000000000000000000000000000000000000000008d0100200800000000000000000000000000000000000000000000000000000000000009008000000000000000000000000000000000000000000000000000000000000000000300000000000000000000,33⟩,
  ⟨[16,12,8],0x10620a,0x100400802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[16,12,9],0xc51c9,0x8c01004000000000000000000000000000000000000000000000000000000000000000090240200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[16,12,10],0xc51c9,0x6b1848b0000000000000000000000000000000000000000000000000000000000000008a0240200800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩]
def gateData20 : Array RowGate := #[
  ⟨[16,12,11],0x4188,0x100400802000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[16,12,12],0x7,0x0,38⟩,
  ⟨[16,13,7],0x10620a,0x100400802000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[16,13,8],0xc51c9,0x401002000000000000000000000000000000000000000000000000000000000000000090080200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[16,13,9],0xc51c9,0x8918404000000000000000000000000000000000000000000000000000000000000000880240200800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[16,13,10],0x4188,0x100900800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[16,13,11],0x7,0x0,43⟩,
  ⟨[16,13,12],0x7,0x0,44⟩,
  ⟨[16,13,13],0x6,0x0,45⟩,
  ⟨[16,14,7],0xc51c9,0x401002000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[16,14,8],0xc51c9,0x8701004000000000000000000000000000000000000000000000000000000000000000860240200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[16,14,9],0x4188,0x100900800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[16,14,10],0x7,0x0,49⟩,
  ⟨[16,14,11],0x7,0x0,50⟩,
  ⟨[16,14,12],0x6,0x0,51⟩,
  ⟨[16,14,13],0x6,0x0,52⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,14,14],0x6,0x0,53⟩,
  ⟨[16,15,6],0xc51c9,0x401002000000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[16,15,7],0xc51c9,0x8501004000000000000000000000000000000000000000000000000000000000000000040240200800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[16,15,8],0x4188,0x100900000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,56⟩,
  ⟨[16,15,9],0x7,0x0,57⟩,
  ⟨[16,15,10],0x7,0x0,58⟩,
  ⟨[16,15,11],0x6,0x0,59⟩,
  ⟨[16,15,12],0x6,0x0,60⟩,
  ⟨[16,15,13],0x6,0x0,61⟩,
  ⟨[16,15,14],0x6,0x0,62⟩,
  ⟨[16,15,15],0x5,0x0,63⟩,
  ⟨[16,16,6],0xc51c9,0x8420c04000000000000000000000000000000000000000000000000000000000000000822040400802000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,64⟩,
  ⟨[16,16,7],0x4188,0x100400802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,65⟩,
  ⟨[16,16,8],0x7,0x0,66⟩,
  ⟨[16,16,9],0x7,0x0,67⟩,
  ⟨[16,16,10],0x6,0x0,68⟩]
def gateData22 : Array RowGate := #[
  ⟨[16,16,11],0x6,0x0,69⟩,
  ⟨[16,16,12],0x6,0x0,70⟩,
  ⟨[16,16,13],0x6,0x0,71⟩,
  ⟨[16,16,14],0x5,0x0,72⟩,
  ⟨[16,16,15],0x5,0x0,73⟩,
  ⟨[16,16,16],0x5,0x30000000000,74⟩,
  ⟨[17,10,9],0x10620a,0x1004008020000000000000000000000000000000000000000000000000000000000000240200000000000000000000000000000000000000000000000000000000000000000024020000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000,28⟩,
  ⟨[17,10,10],0x8,0x0,29⟩,
  ⟨[17,11,8],0x10620a,0x100900800000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[17,11,9],0x8,0x0,31⟩,
  ⟨[17,11,10],0x7,0x0,32⟩,
  ⟨[17,11,11],0x7,0x0,33⟩,
  ⟨[17,12,8],0x8,0x0,34⟩,
  ⟨[17,12,9],0x7,0x0,35⟩,
  ⟨[17,12,10],0x7,0x0,36⟩,
  ⟨[17,12,11],0x7,0x0,37⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,12,12],0x7,0x0,38⟩,
  ⟨[17,13,7],0x8,0x0,39⟩,
  ⟨[17,13,8],0x7,0x0,40⟩,
  ⟨[17,13,9],0x7,0x0,41⟩,
  ⟨[17,13,10],0x7,0x0,42⟩,
  ⟨[17,13,11],0x7,0x0,43⟩,
  ⟨[17,13,12],0x6,0x0,44⟩,
  ⟨[17,13,13],0x6,0x0,45⟩,
  ⟨[17,14,7],0x7,0x0,46⟩,
  ⟨[17,14,8],0x7,0x0,47⟩,
  ⟨[17,14,9],0x7,0x0,48⟩,
  ⟨[17,14,10],0x7,0x0,49⟩,
  ⟨[17,14,11],0x6,0x0,50⟩,
  ⟨[17,14,12],0x6,0x0,51⟩,
  ⟨[17,14,13],0x6,0x0,52⟩,
  ⟨[17,14,14],0x6,0xc000000000000,53⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,15,6],0x7,0x0,54⟩,
  ⟨[17,15,7],0x7,0x0,55⟩,
  ⟨[17,15,8],0x7,0x0,56⟩,
  ⟨[17,15,9],0x7,0x0,57⟩,
  ⟨[17,15,10],0x6,0x0,58⟩,
  ⟨[17,15,11],0x6,0x0,59⟩,
  ⟨[17,15,12],0x6,0x0,60⟩,
  ⟨[17,15,13],0x6,0xc000000000000,61⟩,
  ⟨[17,15,14],0x5,0x0,62⟩,
  ⟨[17,15,15],0x5,0x30000000000,63⟩,
  ⟨[17,16,6],0x7,0x0,64⟩,
  ⟨[17,16,7],0x7,0x0,65⟩,
  ⟨[17,16,8],0x7,0x0,66⟩,
  ⟨[17,16,9],0x6,0x0,67⟩,
  ⟨[17,16,10],0x6,0x0,68⟩,
  ⟨[17,16,11],0x6,0x0,69⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,16,12],0x6,0x0,70⟩,
  ⟨[17,16,13],0x5,0x0,71⟩,
  ⟨[17,16,14],0x5,0x30000000000,72⟩,
  ⟨[17,16,15],0x5,0x0,73⟩,
  ⟨[17,16,16],0x5,0x30000000000,74⟩,
  ⟨[17,17,6],0x7,0x0,75⟩,
  ⟨[17,17,7],0x7,0x0,76⟩,
  ⟨[17,17,8],0x6,0x0,77⟩,
  ⟨[17,17,9],0x6,0x0,78⟩,
  ⟨[17,17,10],0x6,0x0,79⟩,
  ⟨[17,17,11],0x6,0x0,80⟩,
  ⟨[17,17,12],0x5,0x0,81⟩,
  ⟨[17,17,13],0x5,0x0,82⟩,
  ⟨[17,17,14],0x5,0x0,83⟩,
  ⟨[17,17,15],0x5,0x30000000000,84⟩,
  ⟨[17,17,16],0x4,0x0,85⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,17,17],0x4,0xc0000000,86⟩,
  ⟨[18,10,9],0x8,0x0,28⟩,
  ⟨[18,10,10],0x7,0x0,29⟩,
  ⟨[18,11,8],0x8,0x0,30⟩,
  ⟨[18,11,9],0x7,0x0,31⟩,
  ⟨[18,11,10],0x7,0x0,32⟩,
  ⟨[18,11,11],0x7,0x0,33⟩,
  ⟨[18,12,8],0x7,0x0,34⟩,
  ⟨[18,12,9],0x7,0x0,35⟩,
  ⟨[18,12,10],0x7,0x0,36⟩,
  ⟨[18,12,11],0x7,0x0,37⟩,
  ⟨[18,12,12],0x6,0x0,38⟩,
  ⟨[18,13,7],0x7,0x0,39⟩,
  ⟨[18,13,8],0x7,0x0,40⟩,
  ⟨[18,13,9],0x7,0x0,41⟩,
  ⟨[18,13,10],0x7,0x0,42⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,13,11],0x6,0x0,43⟩,
  ⟨[18,13,12],0x6,0x0,44⟩,
  ⟨[18,13,13],0x6,0x0,45⟩,
  ⟨[18,14,7],0x7,0x0,46⟩,
  ⟨[18,14,8],0x7,0x0,47⟩,
  ⟨[18,14,9],0x7,0x0,48⟩,
  ⟨[18,14,10],0x6,0x0,49⟩,
  ⟨[18,14,11],0x6,0x0,50⟩,
  ⟨[18,14,12],0x6,0x0,51⟩,
  ⟨[18,14,13],0x6,0x0,52⟩,
  ⟨[18,14,14],0x5,0x0,53⟩,
  ⟨[18,15,6],0x7,0x0,54⟩,
  ⟨[18,15,7],0x7,0x0,55⟩,
  ⟨[18,15,8],0x7,0x0,56⟩,
  ⟨[18,15,9],0x6,0x0,57⟩,
  ⟨[18,15,10],0x6,0x0,58⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,15,11],0x6,0x0,59⟩,
  ⟨[18,15,12],0x6,0x0,60⟩,
  ⟨[18,15,13],0x5,0x0,61⟩,
  ⟨[18,15,14],0x5,0x0,62⟩,
  ⟨[18,15,15],0x5,0x30000000000,63⟩,
  ⟨[18,16,6],0x7,0x0,64⟩,
  ⟨[18,16,7],0x7,0x0,65⟩,
  ⟨[18,16,8],0x6,0x0,66⟩,
  ⟨[18,16,9],0x6,0x0,67⟩,
  ⟨[18,16,10],0x6,0x0,68⟩,
  ⟨[18,16,11],0x6,0x0,69⟩,
  ⟨[18,16,12],0x5,0x0,70⟩,
  ⟨[18,16,13],0x5,0x0,71⟩,
  ⟨[18,16,14],0x5,0x30000000000,72⟩,
  ⟨[18,16,15],0x5,0x30000000000,73⟩,
  ⟨[18,16,16],0x4,0xc0000000,74⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,17,6],0x7,0x0,75⟩,
  ⟨[18,17,7],0x6,0x0,76⟩,
  ⟨[18,17,8],0x6,0x0,77⟩,
  ⟨[18,17,9],0x6,0x0,78⟩,
  ⟨[18,17,10],0x6,0x0,79⟩,
  ⟨[18,17,11],0x5,0x0,80⟩,
  ⟨[18,17,12],0x5,0x0,81⟩,
  ⟨[18,17,13],0x5,0x0,82⟩,
  ⟨[18,17,14],0x5,0x30000000000,83⟩,
  ⟨[18,17,15],0x4,0x0,84⟩,
  ⟨[18,17,16],0x4,0x0,85⟩,
  ⟨[18,18,5],0x7,0x0,87⟩,
  ⟨[18,18,6],0x6,0x0,88⟩,
  ⟨[18,18,7],0x6,0x0,89⟩,
  ⟨[18,18,8],0x6,0x0,90⟩,
  ⟨[18,18,9],0x6,0x0,91⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,18,10],0x5,0x0,92⟩,
  ⟨[18,18,11],0x5,0x0,93⟩,
  ⟨[18,18,12],0x5,0x0,94⟩,
  ⟨[18,18,13],0x5,0x30000000000,95⟩,
  ⟨[18,18,14],0x4,0x0,96⟩,
  ⟨[18,18,15],0x4,0x0,97⟩,
  ⟨[19,10,9],0x7,0x0,28⟩,
  ⟨[19,10,10],0x7,0x0,29⟩,
  ⟨[19,11,8],0x7,0x0,30⟩,
  ⟨[19,11,9],0x7,0x0,31⟩,
  ⟨[19,11,10],0x7,0x0,32⟩,
  ⟨[19,11,11],0x7,0x0,33⟩,
  ⟨[19,12,8],0x7,0x0,34⟩,
  ⟨[19,12,9],0x7,0x0,35⟩,
  ⟨[19,12,10],0x7,0x0,36⟩,
  ⟨[19,12,11],0x6,0x0,37⟩]
def gateData31 : Array RowGate := #[
  ⟨[19,12,12],0x6,0x0,38⟩,
  ⟨[19,13,7],0x7,0x0,39⟩,
  ⟨[19,13,8],0x7,0x0,40⟩,
  ⟨[19,13,9],0x7,0x0,41⟩,
  ⟨[19,13,10],0x6,0x0,42⟩,
  ⟨[19,13,11],0x6,0x0,43⟩,
  ⟨[19,13,12],0x6,0x0,44⟩,
  ⟨[19,13,13],0x6,0x0,45⟩,
  ⟨[19,14,7],0x7,0x0,46⟩,
  ⟨[19,14,8],0x7,0x0,47⟩,
  ⟨[19,14,9],0x6,0x0,48⟩,
  ⟨[19,14,10],0x6,0x0,49⟩,
  ⟨[19,14,11],0x6,0x0,50⟩,
  ⟨[19,14,12],0x6,0x0,51⟩,
  ⟨[19,14,13],0x5,0x0,52⟩,
  ⟨[19,14,14],0x5,0x0,53⟩]
def gateData32 : Array RowGate := #[
  ⟨[19,15,6],0x7,0x0,54⟩,
  ⟨[19,15,7],0x7,0x0,55⟩,
  ⟨[19,15,8],0x6,0x0,56⟩,
  ⟨[19,15,9],0x6,0x0,57⟩,
  ⟨[19,15,10],0x6,0x0,58⟩,
  ⟨[19,15,11],0x6,0x0,59⟩,
  ⟨[19,15,12],0x5,0x0,60⟩,
  ⟨[19,15,13],0x5,0x0,61⟩,
  ⟨[19,15,14],0x5,0x0,62⟩,
  ⟨[19,15,15],0x5,0x30000000000,63⟩,
  ⟨[19,16,6],0x7,0x0,64⟩,
  ⟨[19,16,7],0x6,0x0,65⟩,
  ⟨[19,16,8],0x6,0x0,66⟩,
  ⟨[19,16,9],0x6,0x0,67⟩,
  ⟨[19,16,10],0x6,0x0,68⟩,
  ⟨[19,16,11],0x5,0x0,69⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,16,12],0x5,0x0,70⟩,
  ⟨[19,16,13],0x5,0x0,71⟩,
  ⟨[19,16,14],0x5,0x30000000000,72⟩,
  ⟨[19,17,6],0x6,0x0,75⟩,
  ⟨[19,17,7],0x6,0x0,76⟩,
  ⟨[19,17,8],0x6,0x0,77⟩,
  ⟨[19,17,9],0x6,0x0,78⟩,
  ⟨[19,17,10],0x5,0x0,79⟩,
  ⟨[19,17,11],0x5,0x0,80⟩,
  ⟨[19,17,12],0x5,0x0,81⟩,
  ⟨[19,17,13],0x5,0x0,82⟩,
  ⟨[19,18,5],0x6,0x0,87⟩,
  ⟨[19,18,6],0x6,0x0,88⟩,
  ⟨[19,18,7],0x6,0x0,89⟩,
  ⟨[19,18,8],0x6,0x0,90⟩,
  ⟨[19,18,9],0x5,0x0,91⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,18,10],0x5,0x0,92⟩,
  ⟨[19,18,11],0x5,0x0,93⟩,
  ⟨[19,18,12],0x5,0x0,94⟩,
  ⟨[19,19,5],0x6,0x0,101⟩,
  ⟨[19,19,6],0x6,0x0,102⟩,
  ⟨[19,19,7],0x6,0x0,103⟩,
  ⟨[19,19,8],0x5,0x0,104⟩,
  ⟨[19,19,9],0x5,0x0,105⟩,
  ⟨[19,19,10],0x5,0x0,106⟩,
  ⟨[19,19,11],0x5,0x0,107⟩,
  ⟨[20,10,9],0x7,0x0,28⟩,
  ⟨[20,10,10],0x7,0x0,29⟩,
  ⟨[20,11,8],0x7,0x0,30⟩,
  ⟨[20,11,9],0x7,0x0,31⟩,
  ⟨[20,11,10],0x7,0x0,32⟩,
  ⟨[20,11,11],0x6,0x0,33⟩]
def gateData35 : Array RowGate := #[
  ⟨[20,12,8],0x7,0x0,34⟩,
  ⟨[20,12,9],0x7,0x0,35⟩,
  ⟨[20,12,10],0x6,0x0,36⟩,
  ⟨[20,12,11],0x6,0x0,37⟩,
  ⟨[20,12,12],0x6,0x0,38⟩,
  ⟨[20,13,7],0x7,0x0,39⟩,
  ⟨[20,13,8],0x7,0x0,40⟩,
  ⟨[20,13,9],0x6,0x0,41⟩,
  ⟨[20,13,10],0x6,0x0,42⟩,
  ⟨[20,13,11],0x6,0x0,43⟩,
  ⟨[20,13,12],0x6,0x0,44⟩,
  ⟨[20,13,13],0x5,0x0,45⟩,
  ⟨[20,14,7],0x7,0x0,46⟩,
  ⟨[20,14,8],0x6,0x0,47⟩,
  ⟨[20,14,9],0x6,0x0,48⟩,
  ⟨[20,14,10],0x6,0x0,49⟩]
def gateData36 : Array RowGate := #[
  ⟨[20,14,11],0x6,0x0,50⟩,
  ⟨[20,14,12],0x5,0x0,51⟩,
  ⟨[20,14,13],0x5,0x0,52⟩,
  ⟨[20,15,6],0x7,0x0,54⟩,
  ⟨[20,15,7],0x6,0x0,55⟩,
  ⟨[20,15,8],0x6,0x0,56⟩,
  ⟨[20,15,9],0x6,0x0,57⟩,
  ⟨[20,15,10],0x6,0x0,58⟩,
  ⟨[20,15,11],0x5,0x0,59⟩,
  ⟨[20,15,12],0x5,0x0,60⟩,
  ⟨[20,16,6],0x6,0x0,64⟩,
  ⟨[20,16,7],0x6,0x0,65⟩,
  ⟨[20,16,8],0x6,0x0,66⟩,
  ⟨[20,16,9],0x6,0x0,67⟩,
  ⟨[20,16,10],0x5,0x0,68⟩,
  ⟨[20,16,11],0x5,0x0,69⟩]
def gateData37 : Array RowGate := #[
  ⟨[20,17,6],0x6,0x0,75⟩,
  ⟨[20,17,7],0x6,0x0,76⟩,
  ⟨[20,17,8],0x6,0x0,77⟩,
  ⟨[20,17,9],0x5,0x0,78⟩,
  ⟨[20,17,10],0x5,0x0,79⟩,
  ⟨[20,18,5],0x6,0x0,87⟩,
  ⟨[20,18,6],0x6,0x0,88⟩,
  ⟨[20,18,7],0x6,0x0,89⟩,
  ⟨[20,18,8],0x5,0x0,90⟩,
  ⟨[20,18,9],0x5,0x0,91⟩,
  ⟨[20,19,5],0x6,0x0,101⟩,
  ⟨[20,19,6],0x6,0x0,102⟩,
  ⟨[20,19,7],0x5,0x0,103⟩,
  ⟨[20,19,8],0x5,0x0,104⟩,
  ⟨[20,20,5],0x6,0x0,116⟩,
  ⟨[20,20,6],0x5,0x0,117⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,20,7],0x5,0x0,118⟩,
  ⟨[21,10,9],0x7,0x0,28⟩,
  ⟨[21,10,10],0x7,0x0,29⟩,
  ⟨[21,11,8],0x7,0x0,30⟩,
  ⟨[21,11,9],0x7,0x0,31⟩,
  ⟨[21,11,10],0x6,0x0,32⟩,
  ⟨[21,11,11],0x6,0x0,33⟩,
  ⟨[21,12,8],0x7,0x0,34⟩,
  ⟨[21,12,9],0x6,0x0,35⟩,
  ⟨[21,12,10],0x6,0x0,36⟩,
  ⟨[21,12,11],0x6,0x0,37⟩,
  ⟨[21,12,12],0x6,0x0,38⟩,
  ⟨[21,13,7],0x7,0x0,39⟩,
  ⟨[21,13,8],0x6,0x0,40⟩,
  ⟨[21,13,9],0x6,0x0,41⟩,
  ⟨[21,13,10],0x6,0x0,42⟩]
def gateData39 : Array RowGate := #[
  ⟨[21,13,11],0x6,0x0,43⟩,
  ⟨[21,14,7],0x6,0x0,46⟩,
  ⟨[21,14,8],0x6,0x0,47⟩,
  ⟨[21,14,9],0x6,0x0,48⟩,
  ⟨[21,14,10],0x6,0x0,49⟩,
  ⟨[21,15,6],0x6,0x0,54⟩,
  ⟨[21,15,7],0x6,0x0,55⟩,
  ⟨[21,15,8],0x6,0x0,56⟩,
  ⟨[21,15,9],0x6,0x0,57⟩,
  ⟨[21,16,6],0x6,0x0,64⟩,
  ⟨[21,16,7],0x6,0x0,65⟩,
  ⟨[21,16,8],0x6,0x0,66⟩,
  ⟨[21,17,6],0x6,0x0,75⟩,
  ⟨[21,17,7],0x6,0x0,76⟩,
  ⟨[21,18,5],0x6,0x0,87⟩,
  ⟨[21,18,6],0x6,0x0,88⟩]
def gateData40 : Array RowGate := #[
  ⟨[21,19,5],0x6,0x0,101⟩,
  ⟨[22,10,9],0x7,0x0,28⟩,
  ⟨[22,10,10],0x6,0x0,29⟩,
  ⟨[22,11,8],0x7,0x0,30⟩,
  ⟨[22,11,9],0x6,0x0,31⟩,
  ⟨[22,11,10],0x6,0x0,32⟩,
  ⟨[22,12,8],0x6,0x0,34⟩,
  ⟨[22,12,9],0x6,0x0,35⟩,
  ⟨[22,13,7],0x6,0x0,39⟩,
  ⟨[22,13,8],0x6,0x0,40⟩,
  ⟨[22,14,7],0x6,0x0,46⟩,
  ⟨[22,15,6],0x6,0x0,54⟩,
  ⟨[10,10,10,9],0x441ca,0x10000000000000000000000000000000000000000000000000000000000000000000641904010000000000000000000000000000000000000000000000000000000000048120190641906419000000000000000000000000000000000000000000000000000340100401004010040100401,212⟩,
  ⟨[10,10,10,10],0x441ca,0x10000000000000000000000000000000000000000000000000000000000000000001581906410000000000000000000000000000000000000000000000000000000000048120190641906419000000000000000000000000000000000000000000000000001a80d00401004010040100401,213⟩,
  ⟨[11,10,10,9],0x41c9,0x881004010000000000000000000000000000000000000000000000000000000000056088190641004010000000000000000000000000000000000000000000000000000000100401004010040100401,212⟩,
  ⟨[11,10,10,10],0x3188,0x2204010000000000000000000000000000000000000000000000000000000000000088190641904010000000000000000000000000000000000000000000000000000000000401004010040100401,213⟩]
def gateData41 : Array RowGate := #[
  ⟨[11,11,10,9],0x3188,0x2204010000000000000000000000000000000000000000000000000000000000000088190641904010000000000000000000000000000000000000000000000000000000000401004010040100401,214⟩,
  ⟨[11,11,10,10],0x3188,0x2204010000000000000000000000000000000000000000000000000000000000000158220641906410000000000000000000000000000000000000000000000000000000000401004010040100401,215⟩,
  ⟨[11,11,11,8],0x4188,0x881004010000000000000000000000000000000000000000000000000000000000000088190641904010000000000000000000000000000000000000000000000000000000000401004010040100401,216⟩,
  ⟨[11,11,11,9],0x3188,0x2204010000000000000000000000000000000000000000000000000000000000000158190641906410000000000000000000000000000000000000000000000000000000000401004010040100401,217⟩,
  ⟨[11,11,11,10],0x2148,0x4010000000000000000000000000000000000000000000000000000000000000000480641906419000000000000000000000000000000000000000000000000000000003401004010040100401,218⟩,
  ⟨[11,11,11,11],0x2107,0x8810000000000000000000000000000000000000000000000000000000000000000000641906419000000000000000000000000000000000000000000000000000000000001004010040100401,219⟩,
  ⟨[12,10,10,9],0x3148,0x5d05c17000000000000000000000000000000000000000000000000000000000000000100401004010000000000000000000000000000000000000000000000000000000000401004010040100401,212⟩,
  ⟨[12,10,10,10],0x2148,0x5c17000000000000000000000000000000000000000000000000000000000000000220401004010000000000000000000000000000000000000000000000000000000003401004010040100401,213⟩,
  ⟨[12,11,10,9],0x2148,0x5c17000000000000000000000000000000000000000000000000000000000000000220401004010000000000000000000000000000000000000000000000000000000003401004010040100401,214⟩,
  ⟨[12,11,10,10],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000040100401000000000000000000000000000000000000000000000000000000000000d004010040100401,215⟩,
  ⟨[12,11,11,8],0x3148,0x5d05c17000000000000000000000000000000000000000000000000000000000000000220401004010000000000000000000000000000000000000000000000000000000003401004010040100401,216⟩,
  ⟨[12,11,11,9],0x1107,0x17000000000000000000000000000000000000000000000000000000000000000000401004010000000000000000000000000000000000000000000000000000000000001004010040100401,217⟩,
  ⟨[12,11,11,10],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000064100401000000000000000000000000000000000000000000000000000000000000d004010040100401,218⟩,
  ⟨[12,11,11,11],0x2107,0x8810000000000000000000000000000000000000000000000000000000000000000000641904010000000000000000000000000000000000000000000000000000000000001034010040100401,219⟩,
  ⟨[12,12,10,9],0x1107,0x17000000000000000000000000000000000000000000000000000000000000000000401004010000000000000000000000000000000000000000000000000000000000001004010040100401,220⟩,
  ⟨[12,12,10,10],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000064100401000000000000000000000000000000000000000000000000000000000000d004010040100401,221⟩]
def gateData42 : Array RowGate := #[
  ⟨[12,12,11,8],0x1107,0x17000000000000000000000000000000000000000000000000000000000000000000401004010000000000000000000000000000000000000000000000000000000000001004010040100401,222⟩,
  ⟨[12,12,11,9],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000064100401000000000000000000000000000000000000000000000000000000000000d004010040100401,223⟩,
  ⟨[12,12,11,10],0x2107,0x881000000000000000000000000000000000000000000000000000000000000000000088190401000000000000000000000000000000000000000000000000000000000000d034010040100401,224⟩,
  ⟨[12,12,11,11],0x1107,0x1000000000000000000000000000000000000000000000000000000000000000000088190641000000000000000000000000000000000000000000000000000000000000d004010040100401,225⟩,
  ⟨[12,12,12,8],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000064100401000000000000000000000000000000000000000000000000000000000000d004010040100401,226⟩,
  ⟨[12,12,12,9],0x2107,0x8810000000000000000000000000000000000000000000000000000000000000000000641904010000000000000000000000000000000000000000000000000000000000001034010040100401,227⟩,
  ⟨[12,12,12,10],0x1107,0x1000000000000000000000000000000000000000000000000000000000000000000158190641000000000000000000000000000000000000000000000000000000000000d004010040100401,228⟩,
  ⟨[12,12,12,11],0x1107,0x1000000000000000000000000000000000000000000000000000000000000000000120190641900000000000000000000000000000000000000000000000000000000000d034010040100401,229⟩,
  ⟨[12,12,12,12],0xc6,0x48064190000000000000000000000000000000000000000000000000000000000000340d0040100401,230⟩,
  ⟨[13,10,10,9],0x2148,0x2003f000000000000000000000000000000000000000000000000000000000000000100401705c17000000000000000000000000000000000000000000000000000000000401004010040100401,212⟩,
  ⟨[13,10,10,10],0x1107,0x3f000000000000000000000000000000000000000000000000000000000000000000401005c17000000000000000000000000000000000000000000000000000000000001004010040100401,213⟩,
  ⟨[13,11,10,9],0x1107,0x3f000000000000000000000000000000000000000000000000000000000000000000401005c17000000000000000000000000000000000000000000000000000000000001004010040100401,214⟩,
  ⟨[13,11,10,10],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000040100401700000000000000000000000000000000000000000000000000000000000d004010040100401,215⟩,
  ⟨[13,11,11,8],0x1107,0x3f000000000000000000000000000000000000000000000000000000000000000000401005c17000000000000000000000000000000000000000000000000000000000001004010040100401,216⟩,
  ⟨[13,11,11,9],0x1107,0x17000000000000000000000000000000000000000000000000000000000000000000401004017000000000000000000000000000000000000000000000000000000000001004010040100401,217⟩,
  ⟨[13,11,11,10],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000088100401000000000000000000000000000000000000000000000000000000000000d004010040100401,218⟩]
def gateData43 : Array RowGate := #[
  ⟨[13,11,11,11],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000088100401000000000000000000000000000000000000000000000000000000000000d034010040100401,219⟩,
  ⟨[13,12,10,9],0x1107,0x17000000000000000000000000000000000000000000000000000000000000000000401004017000000000000000000000000000000000000000000000000000000000001004010040100401,220⟩,
  ⟨[13,12,10,10],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000088100401000000000000000000000000000000000000000000000000000000000000d004010040100401,221⟩,
  ⟨[13,12,11,8],0x1107,0x17000000000000000000000000000000000000000000000000000000000000000000401004017000000000000000000000000000000000000000000000000000000000001004010040100401,222⟩,
  ⟨[13,12,11,9],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000088100401000000000000000000000000000000000000000000000000000000000000d004010040100401,223⟩,
  ⟨[13,12,11,10],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000088100401000000000000000000000000000000000000000000000000000000000006a034010040100401,224⟩,
  ⟨[13,12,11,11],0xc7,0x220401000000000000000000000000000000000000000000000000000000000000d034010040100401,225⟩,
  ⟨[13,12,12,8],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000040100401000000000000000000000000000000000000000000000000000000000000d004010040100401,226⟩,
  ⟨[13,12,12,9],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000088100401000000000000000000000000000000000000000000000000000000000000d034010040100401,227⟩,
  ⟨[13,12,12,10],0xc7,0x220401000000000000000000000000000000000000000000000000000000000000d034010040100401,228⟩,
  ⟨[13,12,12,11],0xc5,0x19040100000000000000000000000000000000000000000000000000000000000000000d0040100401,229⟩,
  ⟨[13,12,12,12],0x5,0xd0040100401,230⟩,
  ⟨[13,13,10,9],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000088100401000000000000000000000000000000000000000000000000000000000000d004010040100401,231⟩,
  ⟨[13,13,10,10],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000088100401000000000000000000000000000000000000000000000000000000000000d034010040100401,232⟩,
  ⟨[13,13,11,8],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000040100401000000000000000000000000000000000000000000000000000000000000d004010040100401,233⟩,
  ⟨[13,13,11,9],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000088100401000000000000000000000000000000000000000000000000000000000000d034010040100401,234⟩]
def gateData44 : Array RowGate := #[
  ⟨[13,13,11,10],0xc7,0x100401000000000000000000000000000000000000000000000000000000000000d034010040100401,235⟩,
  ⟨[13,13,11,11],0xc5,0x1904010000000000000000000000000000000000000000000000000000000000000000010040100401,236⟩,
  ⟨[13,13,12,8],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000088100401000000000000000000000000000000000000000000000000000000000000d034010040100401,237⟩,
  ⟨[13,13,12,9],0xc7,0x100401000000000000000000000000000000000000000000000000000000000000d034010040100401,238⟩,
  ⟨[13,13,12,10],0xc5,0x1904010000000000000000000000000000000000000000000000000000000000000000010040100401,239⟩,
  ⟨[13,13,12,11],0x5,0xd0040100401,240⟩,
  ⟨[13,13,12,12],0x4,0x40100401,241⟩,
  ⟨[13,13,13,7],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000088100401000000000000000000000000000000000000000000000000000000000000d004010040100401,242⟩,
  ⟨[13,13,13,8],0x1107,0x1700000000000000000000000000000000000000000000000000000000000000000064100401000000000000000000000000000000000000000000000000000000000000d004010040100401,243⟩,
  ⟨[13,13,13,9],0xc5,0x1904010000000000000000000000000000000000000000000000000000000000000000010040100401,244⟩,
  ⟨[13,13,13,10],0x5,0xd0040100401,245⟩,
  ⟨[13,13,13,11],0x4,0x40100401,246⟩,
  ⟨[13,13,13,12],0x4,0x40100401,247⟩,
  ⟨[13,13,13,13],0x4,0x340100401,248⟩,
  ⟨[14,10,10,9],0x1107,0x7f0000000000000000000000000000000000000000000000000000000000000000005c1705c1700000000000000000000000000000000000000000000000000000000000d004010040100401,212⟩,
  ⟨[14,10,10,10],0x1107,0x3f000000000000000000000000000000000000000000000000000000000000000001741705c17000000000000000000000000000000000000000000000000000000000001004010040100401,213⟩]
def gateData45 : Array RowGate := #[
  ⟨[14,11,10,9],0x1107,0x3f000000000000000000000000000000000000000000000000000000000000000001741705c17000000000000000000000000000000000000000000000000000000000001004010040100401,214⟩,
  ⟨[14,11,10,10],0x1107,0x3f000000000000000000000000000000000000000000000000000000000000000000401705c1700000000000000000000000000000000000000000000000000000000000d004010040100401,215⟩,
  ⟨[14,11,11,8],0x1107,0x3f0000000000000000000000000000000000000000000000000000000000000000005c1705c17000000000000000000000000000000000000000000000000000000000001004010040100401,216⟩,
  ⟨[14,11,11,9],0x1107,0x3f000000000000000000000000000000000000000000000000000000000000000000401705c17000000000000000000000000000000000000000000000000000000000001004010040100401,217⟩,
  ⟨[14,11,11,10],0x5,0x10040100401,218⟩,
  ⟨[14,11,11,11],0x5,0x10040100401,219⟩,
  ⟨[14,12,10,9],0x1107,0x3f000000000000000000000000000000000000000000000000000000000000000000401705c17000000000000000000000000000000000000000000000000000000000001004010040100401,220⟩,
  ⟨[14,12,10,10],0x5,0x10040100401,221⟩,
  ⟨[14,12,11,8],0x1107,0x3f000000000000000000000000000000000000000000000000000000000000000000401705c17000000000000000000000000000000000000000000000000000000000001004010040100401,222⟩,
  ⟨[14,12,11,9],0x5,0x10040100401,223⟩,
  ⟨[14,12,11,10],0x5,0x10040100401,224⟩,
  ⟨[14,12,11,11],0x5,0x10040100401,225⟩,
  ⟨[14,12,12,8],0x5,0x10040100401,226⟩,
  ⟨[14,12,12,9],0x5,0x10040100401,227⟩,
  ⟨[14,12,12,10],0x5,0x10040100401,228⟩,
  ⟨[14,12,12,11],0x5,0xd0040100401,229⟩]
def gateData46 : Array RowGate := #[
  ⟨[14,12,12,12],0x4,0x40100401,230⟩,
  ⟨[14,13,10,9],0x5,0x10040100401,231⟩,
  ⟨[14,13,10,10],0x5,0x10040100401,232⟩,
  ⟨[14,13,11,8],0x5,0x10040100401,233⟩,
  ⟨[14,13,11,9],0x5,0x10040100401,234⟩,
  ⟨[14,13,11,10],0x5,0x10040100401,235⟩,
  ⟨[14,13,11,11],0x5,0x10040100401,236⟩,
  ⟨[14,13,12,8],0x5,0x10040100401,237⟩,
  ⟨[14,13,12,9],0x5,0x10040100401,238⟩,
  ⟨[14,13,12,10],0x5,0x10040100401,239⟩,
  ⟨[14,13,12,11],0x4,0x40100401,240⟩,
  ⟨[14,13,12,12],0x4,0x40100401,241⟩,
  ⟨[14,13,13,7],0x5,0x10040100401,242⟩,
  ⟨[14,13,13,8],0x5,0x10040100401,243⟩,
  ⟨[14,13,13,9],0x5,0x10040100401,244⟩,
  ⟨[14,13,13,10],0x4,0x40100401,245⟩]
def gateData47 : Array RowGate := #[
  ⟨[14,13,13,11],0x4,0x40100401,246⟩,
  ⟨[14,13,13,12],0x4,0x340100401,247⟩,
  ⟨[14,13,13,13],0x4,0x340100401,248⟩,
  ⟨[14,14,10,9],0x5,0x10040100401,249⟩,
  ⟨[14,14,10,10],0x5,0x10040100401,250⟩,
  ⟨[14,14,11,8],0x5,0x10040100401,251⟩,
  ⟨[14,14,11,9],0x5,0x10040100401,252⟩,
  ⟨[14,14,11,10],0x5,0xd0040100401,253⟩,
  ⟨[14,14,11,11],0x4,0x40100401,254⟩,
  ⟨[14,14,12,8],0x5,0x10040100401,255⟩,
  ⟨[14,14,12,9],0x5,0x10040100401,256⟩,
  ⟨[14,14,12,10],0x4,0x40100401,257⟩,
  ⟨[14,14,12,11],0x4,0x40100401,258⟩,
  ⟨[14,14,12,12],0x4,0x340100401,259⟩,
  ⟨[14,14,13,7],0x5,0x10040100401,260⟩,
  ⟨[14,14,13,8],0x5,0x10040100401,261⟩]
def gateData48 : Array RowGate := #[
  ⟨[14,14,13,9],0x4,0x40100401,262⟩,
  ⟨[14,14,13,10],0x4,0x40100401,263⟩,
  ⟨[14,14,13,11],0x4,0x40100401,264⟩,
  ⟨[14,14,13,12],0x4,0x340100401,265⟩,
  ⟨[14,14,13,13],0x4,0x340100401,266⟩,
  ⟨[14,14,14,7],0x5,0x10040100401,267⟩,
  ⟨[14,14,14,8],0x4,0x40100401,268⟩,
  ⟨[14,14,14,9],0x4,0x40100401,269⟩,
  ⟨[14,14,14,10],0x4,0x40100401,270⟩,
  ⟨[14,14,14,11],0x4,0x40100401,271⟩,
  ⟨[14,14,14,12],0x4,0x340100401,272⟩,
  ⟨[14,14,14,13],0x3,0x100401,273⟩,
  ⟨[14,14,14,14],0x3,0x100401,274⟩,
  ⟨[15,10,10,9],0x6,0x4010040100401,212⟩,
  ⟨[15,10,10,10],0x6,0x4010040100401,213⟩,
  ⟨[15,11,10,9],0x6,0x4010040100401,214⟩]
def gateData49 : Array RowGate := #[
  ⟨[15,11,10,10],0x5,0x10040100401,215⟩,
  ⟨[15,11,11,8],0x6,0x4010040100401,216⟩,
  ⟨[15,11,11,9],0x5,0x10040100401,217⟩,
  ⟨[15,11,11,10],0x5,0x10040100401,218⟩,
  ⟨[15,11,11,11],0x5,0x10040100401,219⟩,
  ⟨[15,12,10,9],0x5,0x10040100401,220⟩,
  ⟨[15,12,10,10],0x5,0x10040100401,221⟩,
  ⟨[15,12,11,8],0x5,0x10040100401,222⟩,
  ⟨[15,12,11,9],0x5,0x10040100401,223⟩,
  ⟨[15,12,11,10],0x5,0xd0040100401,224⟩,
  ⟨[15,12,11,11],0x5,0x10040100401,225⟩,
  ⟨[15,12,12,8],0x5,0x10040100401,226⟩,
  ⟨[15,12,12,9],0x5,0x10040100401,227⟩,
  ⟨[15,12,12,10],0x5,0x10040100401,228⟩,
  ⟨[15,12,12,11],0x4,0x40100401,229⟩,
  ⟨[15,12,12,12],0x4,0x40100401,230⟩]
def gateData50 : Array RowGate := #[
  ⟨[15,13,10,9],0x5,0x10040100401,231⟩,
  ⟨[15,13,10,10],0x5,0x10040100401,232⟩,
  ⟨[15,13,11,8],0x5,0x10040100401,233⟩,
  ⟨[15,13,11,9],0x5,0x10040100401,234⟩,
  ⟨[15,13,11,10],0x5,0x10040100401,235⟩,
  ⟨[15,13,11,11],0x4,0x40100401,236⟩,
  ⟨[15,13,12,8],0x5,0x10040100401,237⟩,
  ⟨[15,13,12,9],0x5,0x10040100401,238⟩,
  ⟨[15,13,12,10],0x4,0x40100401,239⟩,
  ⟨[15,13,12,11],0x4,0x40100401,240⟩,
  ⟨[15,13,12,12],0x4,0x40100401,241⟩,
  ⟨[15,13,13,7],0x5,0x10040100401,242⟩,
  ⟨[15,13,13,8],0x5,0x10040100401,243⟩,
  ⟨[15,13,13,9],0x4,0x40100401,244⟩,
  ⟨[15,13,13,10],0x4,0x40100401,245⟩,
  ⟨[15,13,13,11],0x4,0x40100401,246⟩]
def gateData51 : Array RowGate := #[
  ⟨[15,13,13,12],0x4,0x340100401,247⟩,
  ⟨[15,13,13,13],0x4,0x340100401,248⟩,
  ⟨[15,14,10,9],0x5,0x10040100401,249⟩,
  ⟨[15,14,10,10],0x5,0x10040100401,250⟩,
  ⟨[15,14,11,8],0x5,0x10040100401,251⟩,
  ⟨[15,14,11,9],0x5,0x10040100401,252⟩,
  ⟨[15,14,11,10],0x4,0x40100401,253⟩,
  ⟨[15,14,11,11],0x4,0x40100401,254⟩,
  ⟨[15,14,12,8],0x5,0x10040100401,255⟩,
  ⟨[15,14,12,9],0x4,0x40100401,256⟩,
  ⟨[15,14,12,10],0x4,0x40100401,257⟩,
  ⟨[15,14,12,11],0x4,0x40100401,258⟩,
  ⟨[15,14,12,12],0x4,0x340100401,259⟩,
  ⟨[15,14,13,7],0x5,0x10040100401,260⟩,
  ⟨[15,14,13,8],0x4,0x40100401,261⟩,
  ⟨[15,14,13,9],0x4,0x40100401,262⟩]
def gateData52 : Array RowGate := #[
  ⟨[15,14,13,10],0x4,0x40100401,263⟩,
  ⟨[15,14,13,11],0x4,0x40100401,264⟩,
  ⟨[15,14,13,12],0x4,0x340100401,265⟩,
  ⟨[15,14,13,13],0x3,0x100401,266⟩,
  ⟨[15,14,14,7],0x4,0x40100401,267⟩,
  ⟨[15,14,14,8],0x4,0x40100401,268⟩,
  ⟨[15,14,14,9],0x4,0x40100401,269⟩,
  ⟨[15,14,14,10],0x4,0x40100401,270⟩,
  ⟨[15,14,14,11],0x4,0x340100401,271⟩,
  ⟨[15,14,14,12],0x3,0x100401,272⟩,
  ⟨[15,14,14,13],0x3,0xd00401,273⟩,
  ⟨[15,14,14,14],0x3,0x100401,274⟩,
  ⟨[15,15,10,9],0x5,0x10040100401,275⟩,
  ⟨[15,15,10,10],0x4,0x40100401,276⟩,
  ⟨[15,15,11,8],0x5,0x10040100401,277⟩,
  ⟨[15,15,11,9],0x4,0x40100401,278⟩]
def gateData53 : Array RowGate := #[
  ⟨[15,15,11,10],0x4,0x40100401,279⟩,
  ⟨[15,15,11,11],0x4,0x40100401,280⟩,
  ⟨[15,15,12,8],0x4,0x40100401,281⟩,
  ⟨[15,15,12,9],0x4,0x40100401,282⟩,
  ⟨[15,15,12,10],0x4,0x40100401,283⟩,
  ⟨[15,15,12,11],0x4,0x40100401,284⟩,
  ⟨[15,15,12,12],0x4,0x340100401,285⟩,
  ⟨[15,15,13,7],0x4,0x40100401,286⟩,
  ⟨[15,15,13,8],0x4,0x40100401,287⟩,
  ⟨[15,15,13,9],0x4,0x40100401,288⟩,
  ⟨[15,15,13,10],0x4,0x340100401,289⟩,
  ⟨[15,15,13,11],0x4,0x340100401,290⟩,
  ⟨[15,15,13,12],0x3,0xd00401,291⟩,
  ⟨[15,15,13,13],0x3,0xd00401,292⟩,
  ⟨[15,15,14,7],0x4,0x40100401,293⟩,
  ⟨[15,15,14,8],0x4,0x40100401,294⟩]
def gateData54 : Array RowGate := #[
  ⟨[15,15,14,9],0x4,0x40100401,295⟩,
  ⟨[15,15,14,10],0x4,0x340100401,296⟩,
  ⟨[15,15,14,11],0x3,0x100401,297⟩,
  ⟨[15,15,14,12],0x3,0xd00401,298⟩,
  ⟨[15,15,14,13],0x3,0xd00401,299⟩,
  ⟨[15,15,15,6],0x4,0x40100401,301⟩,
  ⟨[15,15,15,7],0x4,0x40100401,302⟩,
  ⟨[15,15,15,8],0x4,0x40100401,303⟩,
  ⟨[15,15,15,9],0x4,0x340100401,304⟩,
  ⟨[15,15,15,10],0x3,0x100401,305⟩,
  ⟨[15,15,15,11],0x3,0x100401,306⟩,
  ⟨[15,15,15,12],0x3,0x100401,307⟩,
  ⟨[16,10,10,9],0x6,0x4010040100401,212⟩,
  ⟨[16,10,10,10],0x5,0x10040100401,213⟩,
  ⟨[16,11,10,9],0x5,0x10040100401,214⟩,
  ⟨[16,11,10,10],0x5,0x10040100401,215⟩]
def gateData55 : Array RowGate := #[
  ⟨[16,11,11,8],0x5,0x10040100401,216⟩,
  ⟨[16,11,11,9],0x5,0x10040100401,217⟩,
  ⟨[16,11,11,10],0x5,0x10040100401,218⟩,
  ⟨[16,11,11,11],0x5,0x10040100401,219⟩,
  ⟨[16,12,10,9],0x5,0x10040100401,220⟩,
  ⟨[16,12,10,10],0x5,0x10040100401,221⟩,
  ⟨[16,12,11,8],0x5,0x10040100401,222⟩,
  ⟨[16,12,11,9],0x5,0x10040100401,223⟩,
  ⟨[16,12,11,10],0x5,0xd0040100401,224⟩,
  ⟨[16,12,11,11],0x4,0x40100401,225⟩,
  ⟨[16,12,12,8],0x5,0x10040100401,226⟩,
  ⟨[16,12,12,9],0x5,0x10040100401,227⟩,
  ⟨[16,12,12,10],0x4,0x40100401,228⟩,
  ⟨[16,12,12,11],0x4,0x40100401,229⟩,
  ⟨[16,12,12,12],0x4,0x40100401,230⟩,
  ⟨[16,13,10,9],0x5,0x10040100401,231⟩]
def gateData56 : Array RowGate := #[
  ⟨[16,13,10,10],0x5,0x10040100401,232⟩,
  ⟨[16,13,11,8],0x5,0x10040100401,233⟩,
  ⟨[16,13,11,9],0x5,0x10040100401,234⟩,
  ⟨[16,13,11,10],0x4,0x40100401,235⟩,
  ⟨[16,13,11,11],0x4,0x40100401,236⟩,
  ⟨[16,13,12,8],0x5,0x10040100401,237⟩,
  ⟨[16,13,12,9],0x4,0x40100401,238⟩,
  ⟨[16,13,12,10],0x4,0x40100401,239⟩,
  ⟨[16,13,12,11],0x4,0x40100401,240⟩,
  ⟨[16,13,12,12],0x4,0x40100401,241⟩,
  ⟨[16,13,13,7],0x5,0x10040100401,242⟩,
  ⟨[16,13,13,8],0x4,0x40100401,243⟩,
  ⟨[16,13,13,9],0x4,0x40100401,244⟩,
  ⟨[16,13,13,10],0x4,0x40100401,245⟩,
  ⟨[16,13,13,11],0x4,0x40100401,246⟩,
  ⟨[16,13,13,12],0x4,0x340100401,247⟩]
def gateData57 : Array RowGate := #[
  ⟨[16,13,13,13],0x3,0x100401,248⟩,
  ⟨[16,14,10,9],0x5,0x10040100401,249⟩,
  ⟨[16,14,10,10],0x4,0x40100401,250⟩,
  ⟨[16,14,11,8],0x5,0x10040100401,251⟩,
  ⟨[16,14,11,9],0x4,0x40100401,252⟩,
  ⟨[16,14,11,10],0x4,0x40100401,253⟩,
  ⟨[16,14,11,11],0x4,0x40100401,254⟩,
  ⟨[16,14,12,8],0x4,0x40100401,255⟩,
  ⟨[16,14,12,9],0x4,0x40100401,256⟩,
  ⟨[16,14,12,10],0x4,0x40100401,257⟩,
  ⟨[16,14,12,11],0x4,0x40100401,258⟩,
  ⟨[16,14,12,12],0x4,0x340100401,259⟩,
  ⟨[16,14,13,7],0x4,0x40100401,260⟩,
  ⟨[16,14,13,8],0x4,0x40100401,261⟩,
  ⟨[16,14,13,9],0x4,0x40100401,262⟩,
  ⟨[16,14,13,10],0x4,0x40100401,263⟩]
def gateData58 : Array RowGate := #[
  ⟨[16,14,13,11],0x4,0x40100401,264⟩,
  ⟨[16,14,13,12],0x3,0x100401,265⟩,
  ⟨[16,14,14,7],0x4,0x40100401,267⟩,
  ⟨[16,14,14,8],0x4,0x40100401,268⟩,
  ⟨[16,14,14,9],0x4,0x40100401,269⟩,
  ⟨[16,14,14,10],0x4,0x40100401,270⟩,
  ⟨[16,14,14,11],0x3,0x100401,271⟩,
  ⟨[16,15,10,9],0x4,0x40100401,275⟩,
  ⟨[16,15,10,10],0x4,0x40100401,276⟩,
  ⟨[16,15,11,8],0x4,0x40100401,277⟩,
  ⟨[16,15,11,9],0x4,0x40100401,278⟩,
  ⟨[16,15,11,10],0x4,0x40100401,279⟩,
  ⟨[16,15,11,11],0x4,0x40100401,280⟩,
  ⟨[16,15,12,8],0x4,0x40100401,281⟩,
  ⟨[16,15,12,9],0x4,0x40100401,282⟩,
  ⟨[16,15,12,10],0x4,0x40100401,283⟩]
def gateData59 : Array RowGate := #[
  ⟨[16,15,12,11],0x4,0x40100401,284⟩,
  ⟨[16,15,12,12],0x3,0x100401,285⟩,
  ⟨[16,15,13,7],0x4,0x40100401,286⟩,
  ⟨[16,15,13,8],0x4,0x40100401,287⟩,
  ⟨[16,15,13,9],0x4,0x40100401,288⟩,
  ⟨[16,15,13,10],0x4,0x340100401,289⟩,
  ⟨[16,15,13,11],0x3,0x100401,290⟩,
  ⟨[16,15,14,7],0x4,0x40100401,293⟩,
  ⟨[16,15,14,8],0x4,0x40100401,294⟩,
  ⟨[16,15,14,9],0x4,0x40100401,295⟩,
  ⟨[16,15,14,10],0x3,0x100401,296⟩,
  ⟨[16,15,15,6],0x4,0x40100401,301⟩,
  ⟨[16,15,15,7],0x4,0x40100401,302⟩,
  ⟨[16,15,15,8],0x4,0x40100401,303⟩,
  ⟨[16,15,15,9],0x3,0x100401,304⟩,
  ⟨[16,16,10,9],0x4,0x40100401,311⟩]
def gateData60 : Array RowGate := #[
  ⟨[16,16,10,10],0x4,0x40100401,312⟩,
  ⟨[16,16,11,8],0x4,0x40100401,313⟩,
  ⟨[16,16,11,9],0x4,0x40100401,314⟩,
  ⟨[16,16,11,10],0x4,0x40100401,315⟩,
  ⟨[16,16,11,11],0x4,0x40100401,316⟩,
  ⟨[16,16,12,8],0x4,0x40100401,317⟩,
  ⟨[16,16,12,9],0x4,0x40100401,318⟩,
  ⟨[16,16,12,10],0x4,0x40100401,319⟩,
  ⟨[16,16,12,11],0x3,0x100401,320⟩,
  ⟨[16,16,13,7],0x4,0x40100401,322⟩,
  ⟨[16,16,13,8],0x4,0x40100401,323⟩,
  ⟨[16,16,13,9],0x4,0x40100401,324⟩,
  ⟨[16,16,13,10],0x3,0x100401,325⟩,
  ⟨[16,16,14,7],0x4,0x40100401,329⟩,
  ⟨[16,16,14,8],0x4,0x40100401,330⟩,
  ⟨[16,16,14,9],0x3,0x100401,331⟩]
def gateData61 : Array RowGate := #[
  ⟨[16,16,15,6],0x4,0x40100401,337⟩,
  ⟨[16,16,15,7],0x4,0x40100401,338⟩,
  ⟨[16,16,15,8],0x3,0x100401,339⟩,
  ⟨[16,16,16,6],0x4,0x40100401,347⟩,
  ⟨[16,16,16,7],0x3,0x100401,348⟩,
  ⟨[17,10,10,9],0x5,0x10040100401,212⟩,
  ⟨[17,10,10,10],0x5,0x10040100401,213⟩,
  ⟨[17,11,10,9],0x5,0x10040100401,214⟩,
  ⟨[17,11,10,10],0x5,0x10040100401,215⟩,
  ⟨[17,11,11,8],0x5,0x10040100401,216⟩,
  ⟨[17,11,11,9],0x5,0x10040100401,217⟩,
  ⟨[17,11,11,10],0x5,0x10040100401,218⟩,
  ⟨[17,11,11,11],0x4,0x40100401,219⟩,
  ⟨[17,12,10,9],0x5,0x10040100401,220⟩,
  ⟨[17,12,10,10],0x5,0x10040100401,221⟩,
  ⟨[17,12,11,8],0x5,0x10040100401,222⟩]
def gateData62 : Array RowGate := #[
  ⟨[17,12,11,9],0x5,0x10040100401,223⟩,
  ⟨[17,12,11,10],0x4,0x40100401,224⟩,
  ⟨[17,12,11,11],0x4,0x40100401,225⟩,
  ⟨[17,12,12,8],0x5,0x10040100401,226⟩,
  ⟨[17,12,12,9],0x4,0x40100401,227⟩,
  ⟨[17,12,12,10],0x4,0x40100401,228⟩,
  ⟨[17,12,12,11],0x4,0x40100401,229⟩,
  ⟨[17,12,12,12],0x4,0x340100401,230⟩,
  ⟨[17,13,10,9],0x5,0x10040100401,231⟩,
  ⟨[17,13,10,10],0x4,0x40100401,232⟩,
  ⟨[17,13,11,8],0x5,0x10040100401,233⟩,
  ⟨[17,13,11,9],0x4,0x40100401,234⟩,
  ⟨[17,13,11,10],0x4,0x40100401,235⟩,
  ⟨[17,13,11,11],0x4,0x40100401,236⟩,
  ⟨[17,13,12,8],0x4,0x40100401,237⟩,
  ⟨[17,13,12,9],0x4,0x40100401,238⟩]
def gateData63 : Array RowGate := #[
  ⟨[17,13,12,10],0x4,0x40100401,239⟩,
  ⟨[17,13,12,11],0x4,0x40100401,240⟩,
  ⟨[17,13,13,7],0x4,0x40100401,242⟩,
  ⟨[17,13,13,8],0x4,0x40100401,243⟩,
  ⟨[17,13,13,9],0x4,0x40100401,244⟩,
  ⟨[17,13,13,10],0x4,0x340100401,245⟩,
  ⟨[17,14,10,9],0x4,0x40100401,249⟩,
  ⟨[17,14,10,10],0x4,0x40100401,250⟩,
  ⟨[17,14,11,8],0x4,0x40100401,251⟩,
  ⟨[17,14,11,9],0x4,0x40100401,252⟩,
  ⟨[17,14,11,10],0x4,0x40100401,253⟩,
  ⟨[17,14,11,11],0x4,0x40100401,254⟩,
  ⟨[17,14,12,8],0x4,0x40100401,255⟩,
  ⟨[17,14,12,9],0x4,0x40100401,256⟩,
  ⟨[17,14,12,10],0x4,0x40100401,257⟩,
  ⟨[17,14,13,7],0x4,0x40100401,260⟩]
def gateData64 : Array RowGate := #[
  ⟨[17,14,13,8],0x4,0x40100401,261⟩,
  ⟨[17,14,13,9],0x4,0x40100401,262⟩,
  ⟨[17,14,14,7],0x4,0x40100401,267⟩,
  ⟨[17,14,14,8],0x4,0x40100401,268⟩,
  ⟨[17,15,10,9],0x4,0x40100401,275⟩,
  ⟨[17,15,10,10],0x4,0x40100401,276⟩,
  ⟨[17,15,11,8],0x4,0x40100401,277⟩,
  ⟨[17,15,11,9],0x4,0x40100401,278⟩,
  ⟨[17,15,11,10],0x4,0x40100401,279⟩,
  ⟨[17,15,12,8],0x4,0x40100401,281⟩,
  ⟨[17,15,12,9],0x4,0x40100401,282⟩,
  ⟨[17,15,13,7],0x4,0x40100401,286⟩,
  ⟨[17,15,13,8],0x4,0x40100401,287⟩,
  ⟨[17,15,14,7],0x4,0x40100401,293⟩,
  ⟨[17,15,15,6],0x4,0x40100401,301⟩,
  ⟨[17,16,10,9],0x4,0x40100401,311⟩]
def gateData65 : Array RowGate := #[
  ⟨[17,16,10,10],0x4,0x340100401,312⟩,
  ⟨[17,16,11,8],0x4,0x40100401,313⟩,
  ⟨[17,16,11,9],0x4,0x40100401,314⟩,
  ⟨[17,16,12,8],0x4,0x40100401,317⟩,
  ⟨[17,16,13,7],0x4,0x40100401,322⟩,
  ⟨[17,17,10,9],0x4,0x40100401,358⟩,
  ⟨[17,17,11,8],0x4,0x40100401,360⟩,
  ⟨[18,10,10,9],0x5,0x10040100401,212⟩,
  ⟨[18,10,10,10],0x5,0x10040100401,213⟩,
  ⟨[18,11,10,9],0x5,0x10040100401,214⟩,
  ⟨[18,11,10,10],0x5,0x10040100401,215⟩,
  ⟨[18,11,11,8],0x5,0x10040100401,216⟩,
  ⟨[18,11,11,9],0x5,0x10040100401,217⟩,
  ⟨[18,11,11,10],0x4,0x40100401,218⟩,
  ⟨[18,11,11,11],0x4,0x40100401,219⟩,
  ⟨[18,12,10,9],0x5,0x10040100401,220⟩]
def gateData66 : Array RowGate := #[
  ⟨[18,12,10,10],0x4,0x40100401,221⟩,
  ⟨[18,12,11,8],0x5,0x10040100401,222⟩,
  ⟨[18,12,11,9],0x4,0x40100401,223⟩,
  ⟨[18,12,11,10],0x4,0x40100401,224⟩,
  ⟨[18,12,12,8],0x4,0x40100401,226⟩,
  ⟨[18,12,12,9],0x4,0x40100401,227⟩,
  ⟨[18,13,10,9],0x4,0x40100401,231⟩,
  ⟨[18,13,10,10],0x4,0x40100401,232⟩,
  ⟨[18,13,11,8],0x4,0x40100401,233⟩,
  ⟨[18,13,11,9],0x4,0x40100401,234⟩,
  ⟨[18,13,12,8],0x4,0x40100401,237⟩,
  ⟨[18,13,13,7],0x4,0x40100401,242⟩,
  ⟨[18,14,10,9],0x4,0x40100401,249⟩,
  ⟨[18,14,11,8],0x4,0x40100401,251⟩,
  ⟨[19,10,10,9],0x5,0x10040100401,212⟩,
  ⟨[19,10,10,10],0x5,0x10040100401,213⟩]
def gateData67 : Array RowGate := #[
  ⟨[19,11,10,9],0x5,0x10040100401,214⟩,
  ⟨[19,11,11,8],0x5,0x10040100401,216⟩,
  ⟨[10,10,10,10,9],0xc6,0x490c4310000000000000000000000000000000000000000000000000000000000000340d0340100401,652⟩,
  ⟨[10,10,10,10,10],0xc6,0x490c4310000000000000000000000000000000000000000000000000000000000000340d0040100401,653⟩,
  ⟨[11,10,10,10,9],0xc5,0x490c4310000000000000000000000000000000000000000000000000000000000000000d0340100401,652⟩,
  ⟨[11,10,10,10,10],0xc5,0x490c4310000000000000000000000000000000000000000000000000000000000000000d0340100401,653⟩,
  ⟨[11,11,10,10,9],0xc5,0x7e0c4310000000000000000000000000000000000000000000000000000000000000000d0340100401,654⟩,
  ⟨[11,11,10,10,10],0x84,0x12431000000000000000000000000000000000000000000000000000000000000000000340100401,655⟩,
  ⟨[11,11,11,10,9],0x84,0x12431000000000000000000000000000000000000000000000000000000000000000000340100401,656⟩,
  ⟨[11,11,11,10,10],0x84,0x12431000000000000000000000000000000000000000000000000000000000000000000340100401,657⟩,
  ⟨[11,11,11,11,8],0x84,0xc431000000000000000000000000000000000000000000000000000000000000000000340100401,658⟩,
  ⟨[11,11,11,11,9],0x84,0x12431000000000000000000000000000000000000000000000000000000000000000000340100401,659⟩,
  ⟨[11,11,11,11,10],0x44,0x31000000000000000000000000000000000000000000000000000000000000000000340100401,660⟩,
  ⟨[11,11,11,11,11],0x3,0x100401,661⟩,
  ⟨[12,10,10,10,9],0x85,0x120190000000000000000000000000000000000000000000000000000000000000000d0340100401,652⟩,
  ⟨[12,10,10,10,10],0x4,0x340100401,653⟩]
def gateData68 : Array RowGate := #[
  ⟨[12,11,10,10,9],0x4,0x340100401,654⟩,
  ⟨[12,11,10,10,10],0x4,0x340100401,655⟩,
  ⟨[12,11,11,10,9],0x4,0x340100401,656⟩,
  ⟨[12,11,11,10,10],0x4,0x340100401,657⟩,
  ⟨[12,11,11,11,8],0x4,0x340100401,658⟩,
  ⟨[12,11,11,11,9],0x4,0x340100401,659⟩,
  ⟨[12,11,11,11,10],0x3,0xd00401,660⟩,
  ⟨[12,11,11,11,11],0x3,0xd00401,661⟩,
  ⟨[12,12,10,10,9],0x4,0x340100401,662⟩,
  ⟨[12,12,10,10,10],0x4,0x340d00401,663⟩,
  ⟨[12,12,11,10,9],0x4,0x340d00401,664⟩,
  ⟨[12,12,11,10,10],0x3,0xd00401,665⟩,
  ⟨[12,12,11,11,8],0x4,0x340100401,666⟩,
  ⟨[12,12,11,11,9],0x3,0xd00401,667⟩,
  ⟨[12,12,11,11,10],0x3,0xd00401,668⟩,
  ⟨[12,12,11,11,11],0x3,0x100401,669⟩]
def gateData69 : Array RowGate := #[
  ⟨[12,12,12,10,9],0x3,0xd00401,670⟩,
  ⟨[12,12,12,10,10],0x3,0xd00401,671⟩,
  ⟨[12,12,12,11,8],0x3,0xd00401,672⟩,
  ⟨[12,12,12,11,9],0x3,0xd00401,673⟩,
  ⟨[12,12,12,11,10],0x3,0x100401,674⟩,
  ⟨[12,12,12,11,11],0x3,0xd00401,675⟩,
  ⟨[12,12,12,12,8],0x3,0xd00401,676⟩,
  ⟨[12,12,12,12,9],0x3,0x100401,677⟩,
  ⟨[12,12,12,12,10],0x3,0xd00401,678⟩,
  ⟨[12,12,12,12,11],0x3,0xd00401,679⟩,
  ⟨[12,12,12,12,12],0x3,0xd00401,680⟩,
  ⟨[13,10,10,10,9],0x4,0x340100401,652⟩,
  ⟨[13,10,10,10,10],0x4,0x340100401,653⟩,
  ⟨[13,11,10,10,9],0x4,0x340100401,654⟩,
  ⟨[13,11,10,10,10],0x4,0x340100401,655⟩,
  ⟨[13,11,11,10,9],0x4,0x340100401,656⟩]
def gateData70 : Array RowGate := #[
  ⟨[13,11,11,10,10],0x3,0x100401,657⟩,
  ⟨[13,11,11,11,8],0x4,0x340100401,658⟩,
  ⟨[13,11,11,11,9],0x3,0x100401,659⟩,
  ⟨[13,11,11,11,10],0x3,0xd00401,660⟩,
  ⟨[13,11,11,11,11],0x3,0xd00401,661⟩,
  ⟨[13,12,10,10,9],0x4,0x340100401,662⟩,
  ⟨[13,12,10,10,10],0x3,0xd00401,663⟩,
  ⟨[13,12,11,10,9],0x3,0xd00401,664⟩,
  ⟨[13,12,11,10,10],0x3,0xd00401,665⟩,
  ⟨[13,12,11,11,8],0x3,0x100401,666⟩,
  ⟨[13,12,11,11,9],0x3,0xd00401,667⟩,
  ⟨[13,12,11,11,10],0x3,0xd00401,668⟩,
  ⟨[13,12,11,11,11],0x3,0xd00401,669⟩,
  ⟨[13,12,12,10,9],0x3,0xd00401,670⟩,
  ⟨[13,12,12,10,10],0x3,0xd00401,671⟩,
  ⟨[13,12,12,11,8],0x3,0xd00401,672⟩]
def gateData71 : Array RowGate := #[
  ⟨[13,12,12,11,9],0x3,0xd00401,673⟩,
  ⟨[13,12,12,11,10],0x3,0xd00401,674⟩,
  ⟨[13,12,12,11,11],0x3,0xd00401,675⟩,
  ⟨[13,12,12,12,8],0x3,0xd00401,676⟩,
  ⟨[13,12,12,12,9],0x3,0xd00401,677⟩,
  ⟨[13,12,12,12,10],0x3,0xd00401,678⟩,
  ⟨[13,12,12,12,11],0x3,0xd00401,679⟩,
  ⟨[13,12,12,12,12],0x2,0x401,680⟩,
  ⟨[13,13,10,10,9],0x3,0xd00401,681⟩,
  ⟨[13,13,10,10,10],0x3,0xd00401,682⟩,
  ⟨[13,13,11,10,9],0x3,0xd00401,683⟩,
  ⟨[13,13,11,10,10],0x3,0xd00401,684⟩,
  ⟨[13,13,11,11,8],0x3,0xd00401,685⟩,
  ⟨[13,13,11,11,9],0x3,0xd00401,686⟩,
  ⟨[13,13,11,11,10],0x3,0xd00401,687⟩,
  ⟨[13,13,11,11,11],0x3,0xd00401,688⟩]
def gateData72 : Array RowGate := #[
  ⟨[13,13,12,10,9],0x3,0xd00401,689⟩,
  ⟨[13,13,12,10,10],0x3,0xd00401,690⟩,
  ⟨[13,13,12,11,8],0x3,0xd00401,691⟩,
  ⟨[13,13,12,11,9],0x3,0xd00401,692⟩,
  ⟨[13,13,12,11,10],0x3,0xd00401,693⟩,
  ⟨[13,13,12,11,11],0x3,0x5c00401,694⟩,
  ⟨[13,13,12,12,8],0x3,0xd00401,695⟩,
  ⟨[13,13,12,12,9],0x3,0xd00401,696⟩,
  ⟨[13,13,12,12,10],0x3,0x5c00401,697⟩,
  ⟨[13,13,12,12,11],0x2,0x401,698⟩,
  ⟨[13,13,13,10,9],0x3,0xd00401,700⟩,
  ⟨[13,13,13,10,10],0x3,0xd00401,701⟩,
  ⟨[13,13,13,11,8],0x3,0xd00401,702⟩,
  ⟨[13,13,13,11,9],0x3,0xd00401,703⟩,
  ⟨[13,13,13,11,10],0x3,0x5c00401,704⟩,
  ⟨[13,13,13,11,11],0x2,0x401,705⟩]
def gateData73 : Array RowGate := #[
  ⟨[13,13,13,12,8],0x3,0xd00401,706⟩,
  ⟨[13,13,13,12,9],0x3,0x5c00401,707⟩,
  ⟨[13,13,13,12,10],0x2,0x401,708⟩,
  ⟨[13,13,13,13,7],0x3,0xd00401,711⟩,
  ⟨[13,13,13,13,8],0x3,0xd00401,712⟩,
  ⟨[13,13,13,13,9],0x2,0x401,713⟩,
  ⟨[14,10,10,10,9],0x4,0x340100401,652⟩,
  ⟨[14,10,10,10,10],0x4,0x340100401,653⟩,
  ⟨[14,11,10,10,9],0x4,0x340100401,654⟩,
  ⟨[14,11,10,10,10],0x3,0x100401,655⟩,
  ⟨[14,11,11,10,9],0x3,0x100401,656⟩,
  ⟨[14,11,11,10,10],0x3,0x100401,657⟩,
  ⟨[14,11,11,11,8],0x3,0x100401,658⟩,
  ⟨[14,11,11,11,9],0x3,0x100401,659⟩,
  ⟨[14,11,11,11,10],0x3,0xd00401,660⟩,
  ⟨[14,11,11,11,11],0x3,0xd00401,661⟩]
def gateData74 : Array RowGate := #[
  ⟨[14,12,10,10,9],0x3,0x100401,662⟩,
  ⟨[14,12,10,10,10],0x3,0xd00401,663⟩,
  ⟨[14,12,11,10,9],0x3,0xd00401,664⟩,
  ⟨[14,12,11,10,10],0x3,0xd00401,665⟩,
  ⟨[14,12,11,11,8],0x3,0x100401,666⟩,
  ⟨[14,12,11,11,9],0x3,0xd00401,667⟩,
  ⟨[14,12,11,11,10],0x3,0xd00401,668⟩,
  ⟨[14,12,11,11,11],0x3,0xd00401,669⟩,
  ⟨[14,12,12,10,9],0x3,0xd00401,670⟩,
  ⟨[14,12,12,10,10],0x3,0xd00401,671⟩,
  ⟨[14,12,12,11,8],0x3,0xd00401,672⟩,
  ⟨[14,12,12,11,9],0x3,0xd00401,673⟩,
  ⟨[14,12,12,11,10],0x3,0xd00401,674⟩,
  ⟨[14,12,12,12,8],0x3,0xd00401,676⟩,
  ⟨[14,12,12,12,9],0x3,0xd00401,677⟩,
  ⟨[14,13,10,10,9],0x3,0xd00401,681⟩]
def gateData75 : Array RowGate := #[
  ⟨[14,13,10,10,10],0x3,0xd00401,682⟩,
  ⟨[14,13,11,10,9],0x3,0xd00401,683⟩,
  ⟨[14,13,11,10,10],0x3,0xd00401,684⟩,
  ⟨[14,13,11,11,8],0x3,0xd00401,685⟩,
  ⟨[14,13,11,11,9],0x3,0xd00401,686⟩,
  ⟨[14,13,11,11,10],0x3,0xd00401,687⟩,
  ⟨[14,13,12,10,9],0x3,0xd00401,689⟩,
  ⟨[14,13,12,10,10],0x3,0xd00401,690⟩,
  ⟨[14,13,12,11,8],0x3,0xd00401,691⟩,
  ⟨[14,13,12,11,9],0x3,0xd00401,692⟩,
  ⟨[14,13,12,12,8],0x3,0xd00401,695⟩,
  ⟨[14,13,13,10,9],0x3,0xd00401,700⟩,
  ⟨[14,13,13,11,8],0x3,0xd00401,702⟩,
  ⟨[14,14,10,10,9],0x3,0xd00401,718⟩,
  ⟨[14,14,10,10,10],0x3,0xd00401,719⟩,
  ⟨[14,14,11,10,9],0x3,0xd00401,720⟩]
def gateData76 : Array RowGate := #[
  ⟨[14,14,11,10,10],0x3,0xd00401,721⟩,
  ⟨[14,14,11,11,8],0x3,0xd00401,722⟩,
  ⟨[14,14,11,11,9],0x3,0xd00401,723⟩,
  ⟨[14,14,12,10,9],0x3,0xd00401,726⟩,
  ⟨[14,14,12,11,8],0x3,0xd00401,728⟩,
  ⟨[15,10,10,10,9],0x4,0x340100401,652⟩,
  ⟨[15,10,10,10,10],0x3,0x100401,653⟩,
  ⟨[15,11,10,10,9],0x3,0x100401,654⟩,
  ⟨[15,11,10,10,10],0x3,0xd00401,655⟩,
  ⟨[15,11,11,10,9],0x3,0xd00401,656⟩,
  ⟨[15,11,11,10,10],0x3,0x100401,657⟩,
  ⟨[15,11,11,11,8],0x3,0x100401,658⟩,
  ⟨[15,11,11,11,9],0x3,0x100401,659⟩,
  ⟨[15,12,10,10,9],0x3,0xd00401,662⟩,
  ⟨[15,12,10,10,10],0x3,0xd00401,663⟩,
  ⟨[15,12,11,10,9],0x3,0xd00401,664⟩]
def gateData77 : Array RowGate := #[
  ⟨[15,12,11,11,8],0x3,0x100401,666⟩,
  ⟨[15,13,10,10,9],0x3,0xd00401,681⟩,
  ⟨[16,10,10,10,9],0x3,0x100401,652⟩,
  ⟨[10,10,10,10,10,9],0x3,0xd00401,1074⟩,
  ⟨[10,10,10,10,10,10],0x3,0xd00401,1075⟩,
  ⟨[11,10,10,10,10,9],0x3,0xd00401,1074⟩,
  ⟨[11,10,10,10,10,10],0x2,0x401,1075⟩,
  ⟨[11,11,10,10,10,9],0x2,0x401,1076⟩,
  ⟨[11,11,10,10,10,10],0x2,0x401,1077⟩,
  ⟨[11,11,11,10,10,9],0x2,0x401,1078⟩,
  ⟨[11,11,11,10,10,10],0x2,0x401,1079⟩,
  ⟨[11,11,11,11,10,9],0x2,0x401,1080⟩,
  ⟨[11,11,11,11,10,10],0x2,0x401,1081⟩,
  ⟨[11,11,11,11,11,8],0x2,0x401,1082⟩,
  ⟨[11,11,11,11,11,9],0x2,0x401,1083⟩,
  ⟨[11,11,11,11,11,10],0x2,0x3401,1084⟩]
def gateData78 : Array RowGate := #[
  ⟨[12,10,10,10,10,9],0x2,0x401,1074⟩,
  ⟨[12,10,10,10,10,10],0x2,0x401,1075⟩,
  ⟨[12,11,10,10,10,9],0x2,0x401,1076⟩,
  ⟨[12,11,10,10,10,10],0x2,0x401,1077⟩,
  ⟨[12,11,11,10,10,9],0x2,0x401,1078⟩,
  ⟨[12,12,10,10,10,9],0x2,0x3401,1086⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 1254
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [149,149,149,149,149,149,149,149,149,2,167,167,167,167,167,167,167,167,2,182,182,182,182,182,182,2,194,194,194,194,194,2,203,203,203,2,209,209,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [475,475,475,475,475,475,87,539,539,539,539,87,597,597,597,87,638,87,87,87,87,87,87,87,87,87,87,87,87,3,547,547,547,547,101,602,602,101,640,101,101,101,101,101,101,101,101,101,101,101,3,606,606,116,116,116,116,116,116,116,116,116,116,116,116,3,132,132,132,132,132,132,132,132,132,132,3,150,150,150,150,150,150,150,150,150,3,168,168,168,168,168,168,168,3,183,183,183,183,183,183,3,195,195,195,195,3,204,204,204,3,210,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [869,869,869,869,301,955,955,301,1038,301,301,301,301,301,301,301,301,301,54,976,976,337,337,337,337,337,337,337,337,337,337,54,384,384,384,384,384,384,384,384,54,443,443,443,443,443,443,443,54,512,512,512,512,512,54,579,579,579,579,54,629,629,54,651,54,54,54,54,54,54,54,54,54,54,54,54,4,979,347,347,347,347,347,347,347,347,347,64,394,394,394,394,394,394,394,394,64,453,453,453,453,453,453,64,522,522,522,522,522,64,586,586,586,64,633,633,64,64,64,64,64,64,64,64,64,64,64,64,4,405,405,405,405,405,405,405,75,464,464,464,464,464,464,75,531,531,531,531,75,592,592,592,75,636,75,75,75,75,75,75,75,75,75,75,75,75,4,476,476,476,476,476,88,540,540,540,540,88,598,598,88,639,88,88,88,88,88,88,88,88,88,88,88,4,548,548,548,102,603,603,102,102,102,102,102,102,102,102,102,102,102,102,4,607,117,117,117,117,117,117,117,117,117,117,117,4,133,133,133,133,133,133,133,133,133,133,4,151,151,151,151,151,151,151,151,4,169,169,169,169,169,169,169,4,184,184,184,184,184,4,196,196,196,196,4,205,205,4,211,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [1171,1171,711,711,711,711,711,711,711,711,242,748,748,748,748,748,748,748,242,811,811,811,811,811,242,906,906,906,906,242,1010,1010,242,1067,242,242,242,242,242,242,242,242,242,242,39,766,766,766,766,766,766,260,829,829,829,829,829,260,924,924,924,260,1023,1023,260,260,260,260,260,260,260,260,260,260,39,855,855,855,855,286,946,946,946,286,1035,286,286,286,286,286,286,286,286,286,286,39,969,969,322,1044,322,322,322,322,322,322,322,322,322,39,369,369,369,369,369,369,369,369,369,39,428,428,428,428,428,428,428,39,497,497,497,497,497,497,39,565,565,565,565,39,620,620,620,39,648,39,39,39,39,39,39,39,39,39,39,39,39,5,773,773,773,773,773,773,267,836,836,836,836,267,930,930,930,267,1026,267,267,267,267,267,267,267,267,267,267,46,862,862,862,862,293,951,951,293,1037,293,293,293,293,293,293,293,293,293,46,973,973,329,329,329,329,329,329,329,329,329,329,46,376,376,376,376,376,376,376,376,46,435,435,435,435,435,435,435,46,504,504,504,504,504,46,572,572,572,572,46,625,625,46,650,46,46,46,46,46,46,46,46,46,46,46,46,5,870,870,870,302,956,956,302,302,302,302,302,302,302,302,302,302,55,977,338,338,338,338,338,338,338,338,338,55,385,385,385,385,385,385,385,385,55,444,444,444,444,444,444,55,513,513,513,513,513,55,580,580,580,55,630,630,55,55,55,55,55,55,55,55,55,55,55,55,5,980,348,348,348,348,348,348,348,348,348,65,395,395,395,395,395,395,395,65,454,454,454,454,454,454,65,523,523,523,523,65,587,587,587,65,634,65,65,65,65,65,65,65,65,65,65,65,65,5,406,406,406,406,406,406,406,76,465,465,465,465,465,76,532,532,532,532,76,593,593,76,637,76,76,76,76,76,76,76,76,76,76,76,5,477,477,477,477,477,89,541,541,541,89,599,599,89,89,89,89,89,89,89,89,89,89,89,89,5,549,549,549,103,604,103,103,103,103,103,103,103,103,103,103,103,5,608,118,118,118,118,118,118,118,118,118,118,118,5,134,134,134,134,134,134,134,134,134,5,152,152,152,152,152,152,152,152,5,170,170,170,170,170,170,5,185,185,185,185,185,5,197,197,197,5,206,206,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [1245,1245,1082,1082,1082,1082,1082,1082,1082,658,1092,1092,1092,1092,1092,1092,658,1121,1121,1121,1121,658,1180,1180,1180,658,1227,658,658,658,658,658,658,658,658,658,216,1100,1100,1100,1100,1100,666,1129,1129,1129,1129,666,1188,1188,666,1232,666,666,666,666,666,666,666,666,216,1148,1148,1148,685,1203,1203,685,685,685,685,685,685,685,685,685,216,1217,722,722,722,722,722,722,722,722,216,785,785,785,785,785,785,785,216,880,880,880,880,880,216,985,985,985,985,216,1051,1051,216,1073,216,216,216,216,216,216,216,216,216,216,30,1106,1106,1106,1106,1106,672,1135,1135,1135,672,1194,1194,672,672,672,672,672,672,672,672,672,222,1154,1154,1154,691,1208,691,691,691,691,691,691,691,691,222,1220,728,728,728,728,728,728,728,728,222,791,791,791,791,791,791,222,886,886,886,886,886,222,991,991,991,222,1057,1057,222,222,222,222,222,222,222,222,222,222,222,30,1164,1164,702,1212,702,702,702,702,702,702,702,702,233,739,739,739,739,739,739,739,233,802,802,802,802,802,802,233,897,897,897,897,233,1002,1002,1002,233,1064,233,233,233,233,233,233,233,233,233,233,30,757,757,757,757,757,757,757,251,820,820,820,820,820,251,915,915,915,915,251,1016,1016,251,1069,251,251,251,251,251,251,251,251,251,251,30,846,846,846,846,846,277,937,937,937,277,1030,1030,277,277,277,277,277,277,277,277,277,277,30,961,961,961,313,1041,313,313,313,313,313,313,313,313,313,313,30,1046,360,360,360,360,360,360,360,360,360,30,419,419,419,419,419,419,419,419,30,488,488,488,488,488,488,30,556,556,556,556,556,30,611,611,611,30,643,643,30,30,30,30,30,30,30,30,30,30,30,30,30,6,1110,1110,1110,1110,676,1139,1139,1139,676,1197,676,676,676,676,676,676,676,676,226,1158,1158,695,1210,695,695,695,695,695,695,695,695,226,732,732,732,732,732,732,732,226,795,795,795,795,795,795,226,890,890,890,890,226,995,995,995,226,1060,226,226,226,226,226,226,226,226,226,226,34,1168,1168,706,706,706,706,706,706,706,706,237,743,743,743,743,743,743,743,237,806,806,806,806,806,237,901,901,901,901,237,1006,1006,237,1066,237,237,237,237,237,237,237,237,237,237,34,761,761,761,761,761,761,255,824,824,824,824,824,255,919,919,919,255,1020,1020,255,255,255,255,255,255,255,255,255,255,34,850,850,850,850,281,941,941,941,281,1033,281,281,281,281,281,281,281,281,281,281,34,965,965,317,1043,317,317,317,317,317,317,317,317,317,34,364,364,364,364,364,364,364,364,364,34,423,423,423,423,423,423,423,34,492,492,492,492,492,492,34,560,560,560,560,34,615,615,615,34,646,34,34,34,34,34,34,34,34,34,34,34,34,6,1172,712,712,712,712,712,712,712,712,243,749,749,749,749,749,749,243,812,812,812,812,812,243,907,907,907,243,1011,1011,243,243,243,243,243,243,243,243,243,243,40,767,767,767,767,767,767,261,830,830,830,830,261,925,925,925,261,1024,261,261,261,261,261,261,261,261,261,261,40,856,856,856,856,287,947,947,287,1036,287,287,287,287,287,287,287,287,287,40,970,970,323,323,323,323,323,323,323,323,323,323,40,370,370,370,370,370,370,370,370,40,429,429,429,429,429,429,429,40,498,498,498,498,498,40,566,566,566,566,40,621,621,40,649,40,40,40,40,40,40,40,40,40,40,40,40,6,774,774,774,774,774,268,837,837,837,837,268,931,931,268,1027,268,268,268,268,268,268,268,268,268,47,863,863,863,294,952,952,294,294,294,294,294,294,294,294,294,294,47,974,330,330,330,330,330,330,330,330,330,47,377,377,377,377,377,377,377,377,47,436,436,436,436,436,436,47,505,505,505,505,505,47,573,573,573,47,626,626,47,47,47,47,47,47,47,47,47,47,47,47,6,871,871,871,303,957,303,303,303,303,303,303,303,303,303,56,978,339,339,339,339,339,339,339,339,339,56,386,386,386,386,386,386,386,56,445,445,445,445,445,445,56,514,514,514,514,56,581,581,581,56,631,56,56,56,56,56,56,56,56,56,56,56,56,6,349,349,349,349,349,349,349,349,66,396,396,396,396,396,396,396,66,455,455,455,455,455,66,524,524,524,524,66,588,588,66,635,66,66,66,66,66,66,66,66,66,66,66,6,407,407,407,407,407,407,77,466,466,466,466,466,77,533,533,533,77,594,594,77,77,77,77,77,77,77,77,77,77,77,77,6,478,478,478,478,90,542,542,542,90,600,90,90,90,90,90,90,90,90,90,90,90,6,550,550,104,605,104,104,104,104,104,104,104,104,104,104,104,6,119,119,119,119,119,119,119,119,119,119,6,135,135,135,135,135,135,135,135,135,6,153,153,153,153,153,153,153,6,171,171,171,171,171,171,6,186,186,186,186,6,198,198,198,6,207,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [1235,1235,1235,1235,1235,1074,1237,1237,1237,1074,1248,1248,1074,1074,1074,1074,1074,1074,1074,1074,652,1239,1239,1239,1076,1250,1076,1076,1076,1076,1076,1076,1076,652,1253,1086,1086,1086,1086,1086,1086,1086,652,1115,1115,1115,1115,1115,652,1174,1174,1174,1174,652,1221,1221,652,1234,652,652,652,652,652,652,652,652,652,212,1241,1241,1078,1252,1078,1078,1078,1078,1078,1078,1078,654,1088,1088,1088,1088,1088,1088,654,1117,1117,1117,1117,1117,654,1176,1176,1176,654,1223,1223,654,654,654,654,654,654,654,654,654,212,1096,1096,1096,1096,1096,1096,662,1125,1125,1125,1125,662,1184,1184,1184,662,1229,662,662,662,662,662,662,662,662,662,212,1144,1144,1144,1144,681,1199,1199,681,1233,681,681,681,681,681,681,681,681,212,1213,1213,718,718,718,718,718,718,718,718,718,212,781,781,781,781,781,781,781,212,876,876,876,876,876,876,212,981,981,981,981,212,1047,1047,1047,212,1070,212,212,212,212,212,212,212,212,212,212,212,28,1243,1243,1080,1080,1080,1080,1080,1080,1080,656,1090,1090,1090,1090,1090,1090,656,1119,1119,1119,1119,656,1178,1178,1178,656,1225,656,656,656,656,656,656,656,656,656,214,1098,1098,1098,1098,1098,664,1127,1127,1127,1127,664,1186,1186,664,1231,664,664,664,664,664,664,664,664,214,1146,1146,1146,683,1201,1201,683,683,683,683,683,683,683,683,683,214,1215,720,720,720,720,720,720,720,720,214,783,783,783,783,783,783,783,214,878,878,878,878,878,214,983,983,983,983,214,1049,1049,214,1072,214,214,214,214,214,214,214,214,214,214,28,1104,1104,1104,1104,1104,670,1133,1133,1133,670,1192,1192,670,670,670,670,670,670,670,670,670,220,1152,1152,1152,689,1206,689,689,689,689,689,689,689,689,220,1219,726,726,726,726,726,726,726,726,220,789,789,789,789,789,789,220,884,884,884,884,884,220,989,989,989,220,1055,1055,220,220,220,220,220,220,220,220,220,220,220,28,1162,1162,700,1211,700,700,700,700,700,700,700,700,231,737,737,737,737,737,737,737,231,800,800,800,800,800,800,231,895,895,895,895,231,1000,1000,1000,231,1062,231,231,231,231,231,231,231,231,231,231,28,755,755,755,755,755,755,755,249,818,818,818,818,818,249,913,913,913,913,249,1014,1014,249,1068,249,249,249,249,249,249,249,249,249,249,28,844,844,844,844,844,275,935,935,935,275,1028,1028,275,275,275,275,275,275,275,275,275,275,28,959,959,959,311,1039,311,311,311,311,311,311,311,311,311,311,28,1045,358,358,358,358,358,358,358,358,358,28,417,417,417,417,417,417,417,417,28,486,486,486,486,486,486,28,554,554,554,554,554,28,609,609,609,28,641,641,28,28,28,28,28,28,28,28,28,28,28,28,28,7,1246,1083,1083,1083,1083,1083,1083,1083,659,1093,1093,1093,1093,1093,659,1122,1122,1122,1122,659,1181,1181,659,1228,659,659,659,659,659,659,659,659,217,1101,1101,1101,1101,1101,667,1130,1130,1130,667,1189,1189,667,667,667,667,667,667,667,667,667,217,1149,1149,1149,686,1204,686,686,686,686,686,686,686,686,217,1218,723,723,723,723,723,723,723,723,217,786,786,786,786,786,786,217,881,881,881,881,881,217,986,986,986,217,1052,1052,217,217,217,217,217,217,217,217,217,217,217,31,1107,1107,1107,1107,673,1136,1136,1136,673,1195,673,673,673,673,673,673,673,673,223,1155,1155,692,1209,692,692,692,692,692,692,692,692,223,729,729,729,729,729,729,729,223,792,792,792,792,792,792,223,887,887,887,887,223,992,992,992,223,1058,223,223,223,223,223,223,223,223,223,223,31,1165,1165,703,703,703,703,703,703,703,703,234,740,740,740,740,740,740,740,234,803,803,803,803,803,234,898,898,898,898,234,1003,1003,234,1065,234,234,234,234,234,234,234,234,234,234,31,758,758,758,758,758,758,252,821,821,821,821,821,252,916,916,916,252,1017,1017,252,252,252,252,252,252,252,252,252,252,31,847,847,847,847,278,938,938,938,278,1031,278,278,278,278,278,278,278,278,278,278,31,962,962,314,1042,314,314,314,314,314,314,314,314,314,31,361,361,361,361,361,361,361,361,361,31,420,420,420,420,420,420,420,31,489,489,489,489,489,489,31,557,557,557,557,31,612,612,612,31,644,31,31,31,31,31,31,31,31,31,31,31,31,7,1111,1111,1111,1111,677,1140,1140,677,1198,677,677,677,677,677,677,677,677,227,1159,1159,696,696,696,696,696,696,696,696,227,733,733,733,733,733,733,733,227,796,796,796,796,796,227,891,891,891,891,227,996,996,227,1061,227,227,227,227,227,227,227,227,227,227,35,1169,707,707,707,707,707,707,707,707,238,744,744,744,744,744,744,238,807,807,807,807,807,238,902,902,902,238,1007,1007,238,238,238,238,238,238,238,238,238,238,35,762,762,762,762,762,762,256,825,825,825,825,256,920,920,920,256,1021,256,256,256,256,256,256,256,256,256,256,35,851,851,851,851,282,942,942,282,1034,282,282,282,282,282,282,282,282,282,35,966,966,318,318,318,318,318,318,318,318,318,318,35,365,365,365,365,365,365,365,365,35,424,424,424,424,424,424,424,35,493,493,493,493,493,35,561,561,561,561,35,616,616,35,647,35,35,35,35,35,35,35,35,35,35,35,35,7,1173,713,713,713,713,713,713,713,244,750,750,750,750,750,750,244,813,813,813,813,244,908,908,908,244,1012,244,244,244,244,244,244,244,244,244,244,41,768,768,768,768,768,262,831,831,831,831,262,926,926,262,1025,262,262,262,262,262,262,262,262,262,41,857,857,857,288,948,948,288,288,288,288,288,288,288,288,288,288,41,971,324,324,324,324,324,324,324,324,324,41,371,371,371,371,371,371,371,371,41,430,430,430,430,430,430,41,499,499,499,499,499,41,567,567,567,41,622,622,41,41,41,41,41,41,41,41,41,41,41,41,7,775,775,775,775,775,269,838,838,838,269,932,932,269,269,269,269,269,269,269,269,269,269,48,864,864,864,295,953,295,295,295,295,295,295,295,295,295,48,975,331,331,331,331,331,331,331,331,331,48,378,378,378,378,378,378,378,48,437,437,437,437,437,437,48,506,506,506,506,48,574,574,574,48,627,48,48,48,48,48,48,48,48,48,48,48,48,7,872,872,304,958,304,304,304,304,304,304,304,304,304,57,340,340,340,340,340,340,340,340,57,387,387,387,387,387,387,387,57,446,446,446,446,446,57,515,515,515,515,57,582,582,57,632,57,57,57,57,57,57,57,57,57,57,57,7,350,350,350,350,350,350,350,350,67,397,397,397,397,397,397,67,456,456,456,456,456,67,525,525,525,67,589,589,67,67,67,67,67,67,67,67,67,67,67,67,7,408,408,408,408,408,408,78,467,467,467,467,78,534,534,534,78,595,78,78,78,78,78,78,78,78,78,78,78,7,479,479,479,479,91,543,543,91,601,91,91,91,91,91,91,91,91,91,91,91,7,551,551,105,105,105,105,105,105,105,105,105,105,105,7,120,120,120,120,120,120,120,120,120,120,7,136,136,136,136,136,136,136,136,7,154,154,154,154,154,154,154,7,172,172,172,172,172,7,187,187,187,187,7,199,199,7,208,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [1236,1236,1236,1236,1075,1238,1238,1238,1075,1249,1075,1075,1075,1075,1075,1075,1075,653,1240,1240,1077,1251,1077,1077,1077,1077,1077,1077,1077,653,1087,1087,1087,1087,1087,1087,653,1116,1116,1116,1116,1116,653,1175,1175,1175,653,1222,1222,653,653,653,653,653,653,653,653,653,213,1242,1242,1079,1079,1079,1079,1079,1079,1079,655,1089,1089,1089,1089,1089,1089,655,1118,1118,1118,1118,655,1177,1177,1177,655,1224,655,655,655,655,655,655,655,655,655,213,1097,1097,1097,1097,1097,663,1126,1126,1126,1126,663,1185,1185,663,1230,663,663,663,663,663,663,663,663,213,1145,1145,1145,682,1200,1200,682,682,682,682,682,682,682,682,682,213,1214,719,719,719,719,719,719,719,719,213,782,782,782,782,782,782,782,213,877,877,877,877,877,213,982,982,982,982,213,1048,1048,213,1071,213,213,213,213,213,213,213,213,213,213,29,1244,1081,1081,1081,1081,1081,1081,1081,657,1091,1091,1091,1091,1091,657,1120,1120,1120,1120,657,1179,1179,657,1226,657,657,657,657,657,657,657,657,215,1099,1099,1099,1099,1099,665,1128,1128,1128,665,1187,1187,665,665,665,665,665,665,665,665,665,215,1147,1147,1147,684,1202,684,684,684,684,684,684,684,684,215,1216,721,721,721,721,721,721,721,721,215,784,784,784,784,784,784,215,879,879,879,879,879,215,984,984,984,215,1050,1050,215,215,215,215,215,215,215,215,215,215,215,29,1105,1105,1105,1105,671,1134,1134,1134,671,1193,671,671,671,671,671,671,671,671,221,1153,1153,690,1207,690,690,690,690,690,690,690,690,221,727,727,727,727,727,727,727,221,790,790,790,790,790,790,221,885,885,885,885,221,990,990,990,221,1056,221,221,221,221,221,221,221,221,221,221,29,1163,1163,701,701,701,701,701,701,701,701,232,738,738,738,738,738,738,738,232,801,801,801,801,801,232,896,896,896,896,232,1001,1001,232,1063,232,232,232,232,232,232,232,232,232,232,29,756,756,756,756,756,756,250,819,819,819,819,819,250,914,914,914,250,1015,1015,250,250,250,250,250,250,250,250,250,250,29,845,845,845,845,276,936,936,936,276,1029,276,276,276,276,276,276,276,276,276,276,29,960,960,312,1040,312,312,312,312,312,312,312,312,312,29,359,359,359,359,359,359,359,359,359,29,418,418,418,418,418,418,418,29,487,487,487,487,487,487,29,555,555,555,555,29,610,610,610,29,642,29,29,29,29,29,29,29,29,29,29,29,29,8,1247,1084,1084,1084,1084,1084,1084,660,1094,1094,1094,1094,1094,660,1123,1123,1123,660,1182,1182,660,660,660,660,660,660,660,660,660,218,1102,1102,1102,1102,668,1131,1131,1131,668,1190,668,668,668,668,668,668,668,668,218,1150,1150,687,1205,687,687,687,687,687,687,687,687,218,724,724,724,724,724,724,724,218,787,787,787,787,787,787,218,882,882,882,882,218,987,987,987,218,1053,218,218,218,218,218,218,218,218,218,218,32,1108,1108,1108,1108,674,1137,1137,674,1196,674,674,674,674,674,674,674,674,224,1156,1156,693,693,693,693,693,693,693,693,224,730,730,730,730,730,730,730,224,793,793,793,793,793,224,888,888,888,888,224,993,993,224,1059,224,224,224,224,224,224,224,224,224,224,32,1166,704,704,704,704,704,704,704,704,235,741,741,741,741,741,741,235,804,804,804,804,804,235,899,899,899,235,1004,1004,235,235,235,235,235,235,235,235,235,235,32,759,759,759,759,759,759,253,822,822,822,822,253,917,917,917,253,1018,253,253,253,253,253,253,253,253,253,253,32,848,848,848,848,279,939,939,279,1032,279,279,279,279,279,279,279,279,279,32,963,963,315,315,315,315,315,315,315,315,315,315,32,362,362,362,362,362,362,362,362,32,421,421,421,421,421,421,421,32,490,490,490,490,490,32,558,558,558,558,32,613,613,32,645,32,32,32,32,32,32,32,32,32,32,32,32,8,1112,1112,1112,678,1141,1141,678,678,678,678,678,678,678,678,228,1160,697,697,697,697,697,697,697,697,228,734,734,734,734,734,734,228,797,797,797,797,797,228,892,892,892,228,997,997,228,228,228,228,228,228,228,228,228,228,36,1170,708,708,708,708,708,708,708,239,745,745,745,745,745,745,239,808,808,808,808,239,903,903,903,239,1008,239,239,239,239,239,239,239,239,239,239,36,763,763,763,763,763,257,826,826,826,826,257,921,921,257,1022,257,257,257,257,257,257,257,257,257,36,852,852,852,283,943,943,283,283,283,283,283,283,283,283,283,283,36,967,319,319,319,319,319,319,319,319,319,36,366,366,366,366,366,366,366,366,36,425,425,425,425,425,425,36,494,494,494,494,494,36,562,562,562,36,617,617,36,36,36,36,36,36,36,36,36,36,36,36,8,714,714,714,714,714,714,714,245,751,751,751,751,751,245,814,814,814,814,245,909,909,245,1013,245,245,245,245,245,245,245,245,245,42,769,769,769,769,769,263,832,832,832,263,927,927,263,263,263,263,263,263,263,263,263,263,42,858,858,858,289,949,289,289,289,289,289,289,289,289,289,42,972,325,325,325,325,325,325,325,325,325,42,372,372,372,372,372,372,372,42,431,431,431,431,431,431,42,500,500,500,500,42,568,568,568,42,623,42,42,42,42,42,42,42,42,42,42,42,42,8,776,776,776,776,270,839,839,839,270,933,270,270,270,270,270,270,270,270,270,49,865,865,296,954,296,296,296,296,296,296,296,296,296,49,332,332,332,332,332,332,332,332,49,379,379,379,379,379,379,379,49,438,438,438,438,438,49,507,507,507,507,49,575,575,49,628,49,49,49,49,49,49,49,49,49,49,49,8,873,873,305,305,305,305,305,305,305,305,305,58,341,341,341,341,341,341,341,341,58,388,388,388,388,388,388,58,447,447,447,447,447,58,516,516,516,58,583,583,58,58,58,58,58,58,58,58,58,58,58,58,8,351,351,351,351,351,351,351,68,398,398,398,398,398,398,68,457,457,457,457,68,526,526,526,68,590,68,68,68,68,68,68,68,68,68,68,68,8,409,409,409,409,409,79,468,468,468,468,79,535,535,79,596,79,79,79,79,79,79,79,79,79,79,79,8,480,480,480,92,544,544,92,92,92,92,92,92,92,92,92,92,92,8,552,106,106,106,106,106,106,106,106,106,106,106,8,121,121,121,121,121,121,121,121,121,8,137,137,137,137,137,137,137,137,8,155,155,155,155,155,155,8,173,173,173,173,173,8,188,188,188,8,200,200,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [1085,1085,1085,1085,1085,1085,661,1095,1095,1095,1095,661,1124,1124,1124,661,1183,661,661,661,661,661,661,661,661,219,1103,1103,1103,1103,669,1132,1132,669,1191,669,669,669,669,669,669,669,669,219,1151,1151,688,688,688,688,688,688,688,688,219,725,725,725,725,725,725,725,219,788,788,788,788,788,219,883,883,883,883,219,988,988,219,1054,219,219,219,219,219,219,219,219,219,219,33,1109,1109,1109,675,1138,1138,675,675,675,675,675,675,675,675,225,1157,694,694,694,694,694,694,694,694,225,731,731,731,731,731,731,225,794,794,794,794,794,225,889,889,889,225,994,994,225,225,225,225,225,225,225,225,225,225,33,1167,705,705,705,705,705,705,705,236,742,742,742,742,742,742,236,805,805,805,805,236,900,900,900,236,1005,236,236,236,236,236,236,236,236,236,236,33,760,760,760,760,760,254,823,823,823,823,254,918,918,254,1019,254,254,254,254,254,254,254,254,254,33,849,849,849,280,940,940,280,280,280,280,280,280,280,280,280,280,33,964,316,316,316,316,316,316,316,316,316,33,363,363,363,363,363,363,363,363,33,422,422,422,422,422,422,33,491,491,491,491,491,33,559,559,559,33,614,614,33,33,33,33,33,33,33,33,33,33,33,33,9,1113,1113,1113,679,1142,679,679,679,679,679,679,679,679,229,1161,698,698,698,698,698,698,698,229,735,735,735,735,735,735,229,798,798,798,798,229,893,893,893,229,998,229,229,229,229,229,229,229,229,229,229,37,709,709,709,709,709,709,709,240,746,746,746,746,746,240,809,809,809,809,240,904,904,240,1009,240,240,240,240,240,240,240,240,240,37,764,764,764,764,764,258,827,827,827,258,922,922,258,258,258,258,258,258,258,258,258,258,37,853,853,853,284,944,284,284,284,284,284,284,284,284,284,37,968,320,320,320,320,320,320,320,320,320,37,367,367,367,367,367,367,367,37,426,426,426,426,426,426,37,495,495,495,495,37,563,563,563,37,618,37,37,37,37,37,37,37,37,37,37,37,37,9,715,715,715,715,715,715,246,752,752,752,752,752,246,815,815,815,246,910,910,246,246,246,246,246,246,246,246,246,246,43,770,770,770,770,264,833,833,833,264,928,264,264,264,264,264,264,264,264,264,43,859,859,290,950,290,290,290,290,290,290,290,290,290,43,326,326,326,326,326,326,326,326,43,373,373,373,373,373,373,373,43,432,432,432,432,432,43,501,501,501,501,43,569,569,43,624,43,43,43,43,43,43,43,43,43,43,43,9,777,777,777,777,271,840,840,271,934,271,271,271,271,271,271,271,271,271,50,866,866,297,297,297,297,297,297,297,297,297,50,333,333,333,333,333,333,333,333,50,380,380,380,380,380,380,50,439,439,439,439,439,50,508,508,508,50,576,576,50,50,50,50,50,50,50,50,50,50,50,50,9,874,306,306,306,306,306,306,306,306,306,59,342,342,342,342,342,342,342,59,389,389,389,389,389,389,59,448,448,448,448,59,517,517,517,59,584,59,59,59,59,59,59,59,59,59,59,59,9,352,352,352,352,352,352,352,69,399,399,399,399,399,69,458,458,458,458,69,527,527,69,591,69,69,69,69,69,69,69,69,69,69,69,9,410,410,410,410,410,80,469,469,469,80,536,536,80,80,80,80,80,80,80,80,80,80,80,9,481,481,481,93,545,93,93,93,93,93,93,93,93,93,93,93,9,553,107,107,107,107,107,107,107,107,107,107,9,122,122,122,122,122,122,122,122,122,9,138,138,138,138,138,138,138,9,156,156,156,156,156,156,9,174,174,174,174,9,189,189,189,9,201,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [1114,1114,680,1143,680,680,680,680,680,680,680,230,699,699,699,699,699,699,699,230,736,736,736,736,736,230,799,799,799,799,230,894,894,230,999,230,230,230,230,230,230,230,230,230,38,710,710,710,710,710,710,241,747,747,747,747,747,241,810,810,810,241,905,905,241,241,241,241,241,241,241,241,241,241,38,765,765,765,765,259,828,828,828,259,923,259,259,259,259,259,259,259,259,259,38,854,854,285,945,285,285,285,285,285,285,285,285,285,38,321,321,321,321,321,321,321,321,38,368,368,368,368,368,368,368,38,427,427,427,427,427,38,496,496,496,496,38,564,564,38,619,38,38,38,38,38,38,38,38,38,38,38,10,716,716,716,716,716,716,247,753,753,753,753,247,816,816,816,247,911,247,247,247,247,247,247,247,247,247,44,771,771,771,771,265,834,834,265,929,265,265,265,265,265,265,265,265,265,44,860,860,291,291,291,291,291,291,291,291,291,44,327,327,327,327,327,327,327,327,44,374,374,374,374,374,374,44,433,433,433,433,433,44,502,502,502,44,570,570,44,44,44,44,44,44,44,44,44,44,44,44,10,778,778,778,272,841,841,272,272,272,272,272,272,272,272,272,51,867,298,298,298,298,298,298,298,298,298,51,334,334,334,334,334,334,334,51,381,381,381,381,381,381,51,440,440,440,440,51,509,509,509,51,577,51,51,51,51,51,51,51,51,51,51,51,10,875,307,307,307,307,307,307,307,307,60,343,343,343,343,343,343,343,60,390,390,390,390,390,60,449,449,449,449,60,518,518,60,585,60,60,60,60,60,60,60,60,60,60,60,10,353,353,353,353,353,353,70,400,400,400,400,400,70,459,459,459,70,528,528,70,70,70,70,70,70,70,70,70,70,70,10,411,411,411,411,81,470,470,470,81,537,81,81,81,81,81,81,81,81,81,81,81,10,482,482,94,546,94,94,94,94,94,94,94,94,94,94,10,108,108,108,108,108,108,108,108,108,108,10,123,123,123,123,123,123,123,123,10,139,139,139,139,139,139,139,10,157,157,157,157,157,10,175,175,175,175,10,190,190,10,202,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [717,717,717,717,717,248,754,754,754,754,248,817,817,248,912,248,248,248,248,248,248,248,248,248,45,772,772,772,266,835,835,266,266,266,266,266,266,266,266,266,45,861,292,292,292,292,292,292,292,292,292,45,328,328,328,328,328,328,328,45,375,375,375,375,375,375,45,434,434,434,434,45,503,503,503,45,571,45,45,45,45,45,45,45,45,45,45,45,11,779,779,779,273,842,273,273,273,273,273,273,273,273,273,52,868,299,299,299,299,299,299,299,299,52,335,335,335,335,335,335,335,52,382,382,382,382,382,52,441,441,441,441,52,510,510,52,578,52,52,52,52,52,52,52,52,52,52,52,11,308,308,308,308,308,308,308,308,61,344,344,344,344,344,344,61,391,391,391,391,391,61,450,450,450,61,519,519,61,61,61,61,61,61,61,61,61,61,61,11,354,354,354,354,354,354,71,401,401,401,401,71,460,460,460,71,529,71,71,71,71,71,71,71,71,71,71,71,11,412,412,412,412,82,471,471,82,538,82,82,82,82,82,82,82,82,82,82,11,483,483,95,95,95,95,95,95,95,95,95,95,95,11,109,109,109,109,109,109,109,109,109,11,124,124,124,124,124,124,124,124,11,140,140,140,140,140,140,11,158,158,158,158,158,11,176,176,176,11,191,191,11,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [780,780,274,843,274,274,274,274,274,274,274,274,53,300,300,300,300,300,300,300,300,53,336,336,336,336,336,336,53,383,383,383,383,383,53,442,442,442,53,511,511,53,53,53,53,53,53,53,53,53,53,53,12,309,309,309,309,309,309,309,62,345,345,345,345,345,345,62,392,392,392,392,62,451,451,451,62,520,62,62,62,62,62,62,62,62,62,62,62,12,355,355,355,355,355,72,402,402,402,402,72,461,461,72,530,72,72,72,72,72,72,72,72,72,72,12,413,413,413,83,472,472,83,83,83,83,83,83,83,83,83,83,83,12,484,96,96,96,96,96,96,96,96,96,96,12,110,110,110,110,110,110,110,110,110,12,125,125,125,125,125,125,125,12,141,141,141,141,141,141,12,159,159,159,159,12,177,177,177,12,192,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [310,310,310,310,310,310,310,63,346,346,346,346,346,63,393,393,393,393,63,452,452,63,521,63,63,63,63,63,63,63,63,63,63,13,356,356,356,356,356,73,403,403,403,73,462,462,73,73,73,73,73,73,73,73,73,73,73,13,414,414,414,84,473,84,84,84,84,84,84,84,84,84,84,13,485,97,97,97,97,97,97,97,97,97,97,13,111,111,111,111,111,111,111,111,13,126,126,126,126,126,126,126,13,142,142,142,142,142,13,160,160,160,160,13,178,178,13,193,13,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [357,357,357,357,74,404,404,404,74,463,74,74,74,74,74,74,74,74,74,74,14,415,415,85,474,85,85,85,85,85,85,85,85,85,85,14,98,98,98,98,98,98,98,98,98,14,112,112,112,112,112,112,112,112,14,127,127,127,127,127,127,14,143,143,143,143,143,14,161,161,161,14,179,179,14,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [416,416,86,86,86,86,86,86,86,86,86,86,15,99,99,99,99,99,99,99,99,99,15,113,113,113,113,113,113,113,15,128,128,128,128,128,128,15,144,144,144,144,15,162,162,162,15,180,15,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [100,100,100,100,100,100,100,100,16,114,114,114,114,114,114,114,16,129,129,129,129,129,16,145,145,145,145,16,163,163,16,181,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [115,115,115,115,115,115,17,130,130,130,130,130,17,146,146,146,17,164,164,17,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [131,131,131,131,18,147,147,147,18,165,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [148,148,19,166,19,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [20,20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,23,23,0]
  | 26 => [24,24,24,24,24,0]
  | 27 => [25,25,25,25,0]
  | 28 => [26,26,0]
  | 29 => [27,0]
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
  | 86 => []
  | 87 => [0]
  | _ => []


end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 4).all (fun j=> if 4*b+j < gateCount then gateOK gateData coeffId (4*b+j) else true)


end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel
end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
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
end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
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
end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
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
end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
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
end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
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
end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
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
end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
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
end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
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

private theorem gateBlocks_39_48 (b : ℕ) (low : 39 ≤ b) (high : b < 48) : gateBlock b=true := by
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

private theorem gateBlocks_48_58 (b : ℕ) (low : 48 ≤ b) (high : b < 58) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_39_58 (b : ℕ) (low : 39 ≤ b) (high : b < 58) : gateBlock b=true := by
  by_cases bound : b < 48
  · exact gateBlocks_39_48 b low bound
  · exact gateBlocks_48_58 b (by omega) high

private theorem gateBlocks_58_68 (b : ℕ) (low : 58 ≤ b) (high : b < 68) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock58
  · exact gateBlock59
  · exact gateBlock60
  · exact gateBlock61
  · exact gateBlock62
  · exact gateBlock63
  · exact gateBlock64
  · exact gateBlock65
  · exact gateBlock66
  · exact gateBlock67

private theorem gateBlocks_68_78 (b : ℕ) (low : 68 ≤ b) (high : b < 78) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_58_78 (b : ℕ) (low : 58 ≤ b) (high : b < 78) : gateBlock b=true := by
  by_cases bound : b < 68
  · exact gateBlocks_58_68 b low bound
  · exact gateBlocks_68_78 b (by omega) high

private theorem gateBlocks_39_78 (b : ℕ) (low : 39 ≤ b) (high : b < 78) : gateBlock b=true := by
  by_cases bound : b < 58
  · exact gateBlocks_39_58 b low bound
  · exact gateBlocks_58_78 b (by omega) high

private theorem gateBlocks_0_78 (b : ℕ) (low : 0 ≤ b) (high : b < 78) : gateBlock b=true := by
  by_cases bound : b < 39
  · exact gateBlocks_0_39 b low bound
  · exact gateBlocks_39_78 b (by omega) high

private theorem gateBlocks_78_87 (b : ℕ) (low : 78 ≤ b) (high : b < 87) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock78
  · exact gateBlock79
  · exact gateBlock80
  · exact gateBlock81
  · exact gateBlock82
  · exact gateBlock83
  · exact gateBlock84
  · exact gateBlock85
  · exact gateBlock86

private theorem gateBlocks_87_97 (b : ℕ) (low : 87 ≤ b) (high : b < 97) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock87
  · exact gateBlock88
  · exact gateBlock89
  · exact gateBlock90
  · exact gateBlock91
  · exact gateBlock92
  · exact gateBlock93
  · exact gateBlock94
  · exact gateBlock95
  · exact gateBlock96

private theorem gateBlocks_78_97 (b : ℕ) (low : 78 ≤ b) (high : b < 97) : gateBlock b=true := by
  by_cases bound : b < 87
  · exact gateBlocks_78_87 b low bound
  · exact gateBlocks_87_97 b (by omega) high

private theorem gateBlocks_97_107 (b : ℕ) (low : 97 ≤ b) (high : b < 107) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_107_117 (b : ℕ) (low : 107 ≤ b) (high : b < 117) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_97_117 (b : ℕ) (low : 97 ≤ b) (high : b < 117) : gateBlock b=true := by
  by_cases bound : b < 107
  · exact gateBlocks_97_107 b low bound
  · exact gateBlocks_107_117 b (by omega) high

private theorem gateBlocks_78_117 (b : ℕ) (low : 78 ≤ b) (high : b < 117) : gateBlock b=true := by
  by_cases bound : b < 97
  · exact gateBlocks_78_97 b low bound
  · exact gateBlocks_97_117 b (by omega) high

private theorem gateBlocks_117_127 (b : ℕ) (low : 117 ≤ b) (high : b < 127) : gateBlock b=true := by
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
  · exact gateBlock126

private theorem gateBlocks_127_137 (b : ℕ) (low : 127 ≤ b) (high : b < 137) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_117_137 (b : ℕ) (low : 117 ≤ b) (high : b < 137) : gateBlock b=true := by
  by_cases bound : b < 127
  · exact gateBlocks_117_127 b low bound
  · exact gateBlocks_127_137 b (by omega) high

private theorem gateBlocks_137_147 (b : ℕ) (low : 137 ≤ b) (high : b < 147) : gateBlock b=true := by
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

private theorem gateBlocks_147_157 (b : ℕ) (low : 147 ≤ b) (high : b < 157) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock147
  · exact gateBlock148
  · exact gateBlock149
  · exact gateBlock150
  · exact gateBlock151
  · exact gateBlock152
  · exact gateBlock153
  · exact gateBlock154
  · exact gateBlock155
  · exact gateBlock156

private theorem gateBlocks_137_157 (b : ℕ) (low : 137 ≤ b) (high : b < 157) : gateBlock b=true := by
  by_cases bound : b < 147
  · exact gateBlocks_137_147 b low bound
  · exact gateBlocks_147_157 b (by omega) high

private theorem gateBlocks_117_157 (b : ℕ) (low : 117 ≤ b) (high : b < 157) : gateBlock b=true := by
  by_cases bound : b < 137
  · exact gateBlocks_117_137 b low bound
  · exact gateBlocks_137_157 b (by omega) high

private theorem gateBlocks_78_157 (b : ℕ) (low : 78 ≤ b) (high : b < 157) : gateBlock b=true := by
  by_cases bound : b < 117
  · exact gateBlocks_78_117 b low bound
  · exact gateBlocks_117_157 b (by omega) high

private theorem gateBlocks_0_157 (b : ℕ) (low : 0 ≤ b) (high : b < 157) : gateBlock b=true := by
  by_cases bound : b < 78
  · exact gateBlocks_0_78 b low bound
  · exact gateBlocks_78_157 b (by omega) high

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

private theorem gateBlocks_166_176 (b : ℕ) (low : 166 ≤ b) (high : b < 176) : gateBlock b=true := by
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
  · exact gateBlock175

private theorem gateBlocks_157_176 (b : ℕ) (low : 157 ≤ b) (high : b < 176) : gateBlock b=true := by
  by_cases bound : b < 166
  · exact gateBlocks_157_166 b low bound
  · exact gateBlocks_166_176 b (by omega) high

private theorem gateBlocks_176_186 (b : ℕ) (low : 176 ≤ b) (high : b < 186) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock176
  · exact gateBlock177
  · exact gateBlock178
  · exact gateBlock179
  · exact gateBlock180
  · exact gateBlock181
  · exact gateBlock182
  · exact gateBlock183
  · exact gateBlock184
  · exact gateBlock185

private theorem gateBlocks_186_196 (b : ℕ) (low : 186 ≤ b) (high : b < 196) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_176_196 (b : ℕ) (low : 176 ≤ b) (high : b < 196) : gateBlock b=true := by
  by_cases bound : b < 186
  · exact gateBlocks_176_186 b low bound
  · exact gateBlocks_186_196 b (by omega) high

private theorem gateBlocks_157_196 (b : ℕ) (low : 157 ≤ b) (high : b < 196) : gateBlock b=true := by
  by_cases bound : b < 176
  · exact gateBlocks_157_176 b low bound
  · exact gateBlocks_176_196 b (by omega) high

private theorem gateBlocks_196_205 (b : ℕ) (low : 196 ≤ b) (high : b < 205) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock196
  · exact gateBlock197
  · exact gateBlock198
  · exact gateBlock199
  · exact gateBlock200
  · exact gateBlock201
  · exact gateBlock202
  · exact gateBlock203
  · exact gateBlock204

private theorem gateBlocks_205_215 (b : ℕ) (low : 205 ≤ b) (high : b < 215) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock205
  · exact gateBlock206
  · exact gateBlock207
  · exact gateBlock208
  · exact gateBlock209
  · exact gateBlock210
  · exact gateBlock211
  · exact gateBlock212
  · exact gateBlock213
  · exact gateBlock214

private theorem gateBlocks_196_215 (b : ℕ) (low : 196 ≤ b) (high : b < 215) : gateBlock b=true := by
  by_cases bound : b < 205
  · exact gateBlocks_196_205 b low bound
  · exact gateBlocks_205_215 b (by omega) high

private theorem gateBlocks_215_225 (b : ℕ) (low : 215 ≤ b) (high : b < 225) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_225_235 (b : ℕ) (low : 225 ≤ b) (high : b < 235) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock225
  · exact gateBlock226
  · exact gateBlock227
  · exact gateBlock228
  · exact gateBlock229
  · exact gateBlock230
  · exact gateBlock231
  · exact gateBlock232
  · exact gateBlock233
  · exact gateBlock234

private theorem gateBlocks_215_235 (b : ℕ) (low : 215 ≤ b) (high : b < 235) : gateBlock b=true := by
  by_cases bound : b < 225
  · exact gateBlocks_215_225 b low bound
  · exact gateBlocks_225_235 b (by omega) high

private theorem gateBlocks_196_235 (b : ℕ) (low : 196 ≤ b) (high : b < 235) : gateBlock b=true := by
  by_cases bound : b < 215
  · exact gateBlocks_196_215 b low bound
  · exact gateBlocks_215_235 b (by omega) high

private theorem gateBlocks_157_235 (b : ℕ) (low : 157 ≤ b) (high : b < 235) : gateBlock b=true := by
  by_cases bound : b < 196
  · exact gateBlocks_157_196 b low bound
  · exact gateBlocks_196_235 b (by omega) high

private theorem gateBlocks_235_244 (b : ℕ) (low : 235 ≤ b) (high : b < 244) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock235
  · exact gateBlock236
  · exact gateBlock237
  · exact gateBlock238
  · exact gateBlock239
  · exact gateBlock240
  · exact gateBlock241
  · exact gateBlock242
  · exact gateBlock243

private theorem gateBlocks_244_254 (b : ℕ) (low : 244 ≤ b) (high : b < 254) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock244
  · exact gateBlock245
  · exact gateBlock246
  · exact gateBlock247
  · exact gateBlock248
  · exact gateBlock249
  · exact gateBlock250
  · exact gateBlock251
  · exact gateBlock252
  · exact gateBlock253

private theorem gateBlocks_235_254 (b : ℕ) (low : 235 ≤ b) (high : b < 254) : gateBlock b=true := by
  by_cases bound : b < 244
  · exact gateBlocks_235_244 b low bound
  · exact gateBlocks_244_254 b (by omega) high

private theorem gateBlocks_254_264 (b : ℕ) (low : 254 ≤ b) (high : b < 264) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock254
  · exact gateBlock255
  · exact gateBlock256
  · exact gateBlock257
  · exact gateBlock258
  · exact gateBlock259
  · exact gateBlock260
  · exact gateBlock261
  · exact gateBlock262
  · exact gateBlock263

private theorem gateBlocks_264_274 (b : ℕ) (low : 264 ≤ b) (high : b < 274) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock264
  · exact gateBlock265
  · exact gateBlock266
  · exact gateBlock267
  · exact gateBlock268
  · exact gateBlock269
  · exact gateBlock270
  · exact gateBlock271
  · exact gateBlock272
  · exact gateBlock273

private theorem gateBlocks_254_274 (b : ℕ) (low : 254 ≤ b) (high : b < 274) : gateBlock b=true := by
  by_cases bound : b < 264
  · exact gateBlocks_254_264 b low bound
  · exact gateBlocks_264_274 b (by omega) high

private theorem gateBlocks_235_274 (b : ℕ) (low : 235 ≤ b) (high : b < 274) : gateBlock b=true := by
  by_cases bound : b < 254
  · exact gateBlocks_235_254 b low bound
  · exact gateBlocks_254_274 b (by omega) high

private theorem gateBlocks_274_284 (b : ℕ) (low : 274 ≤ b) (high : b < 284) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock274
  · exact gateBlock275
  · exact gateBlock276
  · exact gateBlock277
  · exact gateBlock278
  · exact gateBlock279
  · exact gateBlock280
  · exact gateBlock281
  · exact gateBlock282
  · exact gateBlock283

private theorem gateBlocks_284_294 (b : ℕ) (low : 284 ≤ b) (high : b < 294) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock284
  · exact gateBlock285
  · exact gateBlock286
  · exact gateBlock287
  · exact gateBlock288
  · exact gateBlock289
  · exact gateBlock290
  · exact gateBlock291
  · exact gateBlock292
  · exact gateBlock293

private theorem gateBlocks_274_294 (b : ℕ) (low : 274 ≤ b) (high : b < 294) : gateBlock b=true := by
  by_cases bound : b < 284
  · exact gateBlocks_274_284 b low bound
  · exact gateBlocks_284_294 b (by omega) high

private theorem gateBlocks_294_304 (b : ℕ) (low : 294 ≤ b) (high : b < 304) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock294
  · exact gateBlock295
  · exact gateBlock296
  · exact gateBlock297
  · exact gateBlock298
  · exact gateBlock299
  · exact gateBlock300
  · exact gateBlock301
  · exact gateBlock302
  · exact gateBlock303

private theorem gateBlocks_304_314 (b : ℕ) (low : 304 ≤ b) (high : b < 314) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock304
  · exact gateBlock305
  · exact gateBlock306
  · exact gateBlock307
  · exact gateBlock308
  · exact gateBlock309
  · exact gateBlock310
  · exact gateBlock311
  · exact gateBlock312
  · exact gateBlock313

private theorem gateBlocks_294_314 (b : ℕ) (low : 294 ≤ b) (high : b < 314) : gateBlock b=true := by
  by_cases bound : b < 304
  · exact gateBlocks_294_304 b low bound
  · exact gateBlocks_304_314 b (by omega) high

private theorem gateBlocks_274_314 (b : ℕ) (low : 274 ≤ b) (high : b < 314) : gateBlock b=true := by
  by_cases bound : b < 294
  · exact gateBlocks_274_294 b low bound
  · exact gateBlocks_294_314 b (by omega) high

private theorem gateBlocks_235_314 (b : ℕ) (low : 235 ≤ b) (high : b < 314) : gateBlock b=true := by
  by_cases bound : b < 274
  · exact gateBlocks_235_274 b low bound
  · exact gateBlocks_274_314 b (by omega) high

private theorem gateBlocks_157_314 (b : ℕ) (low : 157 ≤ b) (high : b < 314) : gateBlock b=true := by
  by_cases bound : b < 235
  · exact gateBlocks_157_235 b low bound
  · exact gateBlocks_235_314 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 314) : gateBlock b=true := by
  by_cases bound : b < 157
  · exact gateBlocks_0_157 b low bound
  · exact gateBlocks_157_314 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 1254:=hi
  have group:=gateBlocks (i/4) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%4) (List.mem_range.mpr (by omega))
  rw [show 4*(i/4)+i%4=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 87 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 43 2 0 87

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 87 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 87 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=87) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 87 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 43 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
open ToroidalSide87Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 87)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=87 ∧ b*a/87 < width (gateData id).cap 0 0)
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
  (enum 42 b b (87-b)).map (b::·)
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

private theorem byFirst_23_34 (b : ℕ) (low : 23 ≤ b) (high : b < 34) : cover (initial b) (origins b) = true := by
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
  · exact first33

private theorem byFirst_34_45 (b : ℕ) (low : 34 ≤ b) (high : b < 45) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first44

private theorem byFirst_23_45 (b : ℕ) (low : 23 ≤ b) (high : b < 45) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 34
  · exact byFirst_23_34 b low bound
  · exact byFirst_34_45 b (by omega) high

private theorem byFirst_2_45 (b : ℕ) (low : 2 ≤ b) (high : b < 45) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 23
  · exact byFirst_2_23 b low bound
  · exact byFirst_23_45 b (by omega) high

private theorem byFirst_45_55 (b : ℕ) (low : 45 ≤ b) (high : b < 55) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first45
  · exact first46
  · exact first47
  · exact first48
  · exact first49
  · exact first50
  · exact first51
  · exact first52
  · exact first53
  · exact first54

private theorem byFirst_55_66 (b : ℕ) (low : 55 ≤ b) (high : b < 66) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first65

private theorem byFirst_45_66 (b : ℕ) (low : 45 ≤ b) (high : b < 66) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 55
  · exact byFirst_45_55 b low bound
  · exact byFirst_55_66 b (by omega) high

private theorem byFirst_66_77 (b : ℕ) (low : 66 ≤ b) (high : b < 77) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first76

private theorem byFirst_77_88 (b : ℕ) (low : 77 ≤ b) (high : b < 88) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first87

private theorem byFirst_66_88 (b : ℕ) (low : 66 ≤ b) (high : b < 88) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 77
  · exact byFirst_66_77 b low bound
  · exact byFirst_77_88 b (by omega) high

private theorem byFirst_45_88 (b : ℕ) (low : 45 ≤ b) (high : b < 88) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 66
  · exact byFirst_45_66 b low bound
  · exact byFirst_66_88 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 88) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 45
  · exact byFirst_2_45 b low bound
  · exact byFirst_45_88 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [87,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  unfold rootOK at h
  generalize s.reverse = w at h ⊢
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 87 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=87 ∧
      b*a/87 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide87Irreducible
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
namespace ToroidalSide87Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 87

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

end ToroidalSide87Strong
end

section
namespace ToroidalSide87Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 87 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [87,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[87,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [87,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide87Strong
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
namespace ToroidalSide87Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide87Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→87 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 87 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [87,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=87)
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
  change c.sum=87 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 87 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=87)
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

end ToroidalSide87Irreducible
end

section
namespace ToroidalSide87Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide87Strong
theorem shape87 (A : K→Finset K) (mass : (∑i,(A i).card)=87)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide87Irreducible
end
end ToroidalR8Vertical87

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  ToroidalR8Vertical87.ToroidalSide87Irreducible.shape87
