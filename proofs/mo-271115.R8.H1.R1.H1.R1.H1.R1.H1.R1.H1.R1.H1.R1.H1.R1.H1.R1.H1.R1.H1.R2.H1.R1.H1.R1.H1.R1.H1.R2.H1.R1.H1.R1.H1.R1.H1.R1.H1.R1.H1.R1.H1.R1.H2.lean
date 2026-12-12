import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 85 by 85 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical85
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
namespace ToroidalSide85Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (85*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 85+15 ∧ 3*(3*t+4*q) ≤ 85+8 ∧ 3*p+2*(3*t+4*q) ≤ 85+1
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

end ToroidalSide85Strong
end

section
namespace ToroidalSide85Irreducible
open ToroidalSide85Strong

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
  let y:=85-r-2*p-3*t-4*q
  [85-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=85-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 85 ∧ (q=0 ∨ bound < 85*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 85*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 85*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((85*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(85*(e:ℤ)-a*x)+(b:ℤ)*(85*f-a*y)+(c:ℤ)*(85*g-a*p)+(d:ℤ)*(85*k-a*t)+(u:ℤ)*(85*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=85-(a+rest.sum)-2*p-3*t-4*q
  let x:=85-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 85 ∧ (q=0 ∨ bound < 85*u) := of_decide_eq_true ok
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
  have sc : 85*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((85*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 85*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 85*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [85-a,a,0,0,0]) : Wins (a::rest) [85,0,0,0,0] := by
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
  change Wins rest [85-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=85)
    (later : ∀ f : ℕ, f ≤ b*a/85 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [85,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 85-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 85*f ≤ b*a := by
    change score 4 b [85-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((85*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [85-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [85-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [85] [85,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,85,0,0,0] = true)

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
end ToroidalSide85Irreducible

end

section
namespace ToroidalSide85Irreducible
set_option maxRecDepth 16000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,1,2,0),(1,2,1,0),(1,2,3,0),(1,1,1,10),(1,1,1,9),(1,1,1,5),(1,1,1,11),(1,1,1,8),(1,1,1,6),(1,1,1,7),(1,1,1,12),(1,2,2,0),(1,2,0,0),(1,1,1,13),(1,1,7,0),(1,1,1,4),(1,1,1,14),(1,1,1,15),(1,2,1,9),(1,1,6,0),(1,2,1,10),(1,2,1,11),(1,2,1,12),(1,2,1,8),(1,1,2,10),(1,1,1,16),(1,2,1,7),(1,2,1,6),(1,2,1,13),(1,1,2,9),(1,1,2,11),(1,2,1,5),(1,1,1,17),(1,1,8,0),(1,2,3,10),(1,2,2,10),(1,1,2,8),(1,1,2,7),(1,1,1,18),(1,2,2,11),(1,3,2,0),(1,2,3,9),(1,1,2,12),(1,2,1,14),(1,2,2,8),(1,1,1,19),(1,2,7,0),(1,2,2,9),(1,2,2,6),(1,3,2,8),(1,1,2,6),(1,2,2,12),(1,1,1,20),(1,2,3,12),(1,2,3,11),(1,3,2,10),(1,1,1,21),(1,3,2,5),(1,2,1,15),(1,3,2,12),(1,3,2,7),(1,1,5,0),(1,1,2,5),(1,2,6,0),(1,3,2,9),(1,3,2,6),(1,2,2,5),(1,1,1,22),(1,3,2,11),(1,2,2,7),(1,2,5,0),(2,3,12,0),(1,2,1,16),(1,3,2,14),(1,3,3,6),(1,2,2,13),(1,1,2,13),(1,3,2,15),(1,3,3,9),(1,2,1,4),(1,2,3,13),(1,2,2,14),(1,1,1,25),(1,3,2,17),(1,3,2,13),(1,2,3,8),(2,3,0,0),(1,1,2,14),(1,2,3,14),(1,3,3,12),(1,1,0,6),(1,2,3,5),(1,2,3,6),(1,3,0,0),(1,2,8,0),(1,1,9,0),(303,171,966,0),(409,522,1312,0),(127,149,636,0),(234,324,936,0),(291,276,1006,0),(170,170,510,0),(340,510,1,0),(70,1,199,0),(182,245,546,0),(2125,3400,2550,0),(1,1,1,29),(1,1,1,24),(1,2,3,15),(1,1,1,27),(1,3,3,0),(1,2,3,7),(1,3,3,8),(738,689,2226,0),(640,680,1940,0),(754,693,2201,0),(600,571,1771,0),(640,753,1948,0),(264,376,710,0),(279,437,758,0),(117,1,519,0),(422,514,1280,0),(600,587,1787,0),(38,34,134,0),(46,74,161,0),(134,162,457,0),(41,70,159,0),(18,31,70,0),(39,41,122,0),(18,30,59,0),(67,63,235,0),(25,22,89,0),(81,90,307,0),(65,36,250,0),(90,89,359,0),(29,39,119,0),(66,71,259,0),(67,66,258,0),(90,90,279,0),(32,52,1,0),(135,157,331,0),(99,1,506,0),(85,1,425,0),(177,251,811,0),(163,290,679,0),(149,1,537,0),(326,411,1201,0),(301,398,1171,0),(248,293,873,0),(170,255,595,0),(78,1,349,0),(262,291,1039,0),(149,131,587,0),(276,420,1085,0),(61,80,1,0),(262,365,993,0),(55,82,232,0),(668,875,1775,0),(244,428,994,0),(149,149,521,0),(303,310,899,0),(31,1,230,0),(124,321,586,0),(218,304,872,0),(161,228,784,0),(362,339,1379,0),(402,554,1538,0),(186,274,618,0),(108,138,1,0),(231,316,905,0),(353,443,1439,0),(144,1,508,0),(157,297,628,0),(374,421,1198,0),(170,340,595,0),(86,118,1,0),(542,820,1362,0),(464,473,1209,0),(510,680,1,0),(177,231,1,0),(541,861,1320,0),(372,496,1108,0),(186,327,496,0),(331,351,1340,0),(121,191,433,0),(67,92,254,0),(955,901,2768,0),(532,546,1603,0),(352,471,950,0),(206,276,515,0),(186,260,515,0),(765,935,1615,0),(200,267,483,0),(143,202,366,0),(188,279,645,0),(134,1,436,0),(619,801,1215,0),(376,498,1039,0),(162,217,484,0),(311,469,617,0),(139,215,354,0),(206,257,516,0),(145,221,366,0),(79,106,187,0),(291,452,390,0),(194,249,485,0),(149,206,355,0),(156,240,538,0),(57,78,204,0),(425,510,680,0),(219,260,1,0),(740,980,1720,0),(221,398,526,0),(340,340,850,0),(134,175,1,0),(340,510,765,0),(431,672,1103,0),(406,590,1072,0),(204,408,510,0),(30,33,1,0),(33,47,55,0),(60,73,150,0),(38,47,1,0),(27,41,55,0),(23,32,53,0),(163,191,1,0),(679,775,1,0),(1040,1352,1493,0),(11,26,68,0),(15,39,74,0),(31,47,145,0),(30,36,1,0),(20,22,81,0),(41,53,164,0),(9,20,41,0),(19,27,1,0),(68,78,223,0),(53,70,157,0),(15,23,51,0),(12,22,1,0),(43,57,109,0),(46,73,131,0),(27,35,81,0),(584,635,1931,0),(544,537,1894,0),(325,403,1105,0),(358,547,1690,0),(239,270,958,0),(145,298,591,0),(122,182,365,0),(275,385,1365,0),(100,206,357,0),(287,404,931,0),(707,1010,2779,0),(228,298,743,0),(277,477,942,0),(50,80,229,0),(124,201,479,0),(95,115,1,0),(140,225,490,0),(207,266,601,0),(39,83,127,0),(44,45,132,0),(151,206,116,0),(105,158,280,0),(5040,6160,70,52921),(3430,4900,70,36961),(140,179,130,0),(378,519,565,0),(175,220,246,0),(249,353,468,0),(1400,2100,70,15751),(7840,9800,70,83161),(1120,1540,2520,12811),(2420,3630,55,33661),(218,259,132,0),(92,106,84,0),(231,329,290,0),(201,290,355,0),(213,282,304,0),(75,140,117,0),(165,283,247,0),(3220,4130,70,35071),(7840,10780,70,85891),(10010,13860,5390,108571),(2800,4340,3500,31081),(1265,1815,55,17656),(385,455,280,0),(238,344,294,0),(294,366,276,0),(349,499,354,0),(133,249,167,0),(2940,3920,70,32551),(9450,12320,12180,103321),(9660,13440,17920,108571),(15330,21700,19460,167161),(3025,3630,55,42076),(166,194,128,0),(358,468,338,0),(83,158,134,0),(560,770,70,6301),(12180,15680,15820,133561),(5250,7490,7000,58591),(2310,3850,4410,27091),(6930,10920,8960,76441),(3135,3630,55,43561),(117,167,1,0),(172,211,1,0),(468,624,883,0),(682,858,2145,0),(146,263,489,0),(226,350,764,0),(19170,19312,81579,193831),(17111,22507,73485,173951),(10082,10082,40328,107353),(241,381,1,0),(753,969,1467,0),(38,63,169,0),(495,693,1769,0),(426,639,1373,0),(398,611,1303,0),(21229,28968,71,204765),(14129,16472,52469,143137),(17182,25773,79094,179915),(14129,14058,58220,151089),(302,395,177,0),(680,935,1785,0),(607,856,1712,0),(6816,8946,71,65605),(23430,31027,91519,239555),(81,93,1,0),(454,657,339,0),(680,935,1445,0),(849,1287,1963,0),(18673,24779,71,183891),(15123,20164,71,147113),(54528,77177,141006,553659),(15620,17253,50268,168981),(415,630,510,0),(1180,1518,2277,0),(241,417,524,0),(728,1199,1668,0),(18389,29252,71,191843),(6498,6498,19494,82993),(362,554,404,0),(659,925,1125,0),(281,415,506,0),(121,1,287,0),(40328,50410,71,401577),(7100,9301,71,70575),(27690,41251,57013,289255),(31737,41606,82289,331997),(9230,16117,23572,101389),(13053,20292,57,165985),(925,1327,788,0),(1002,1457,1439,0),(510,510,850,0),(25631,37062,71,267387),(64610,92300,41180,656041),(21371,34506,29607,223651),(78526,126593,131634,822039),(16245,22743,57,205087),(18696,28044,36651,238603),(1211,1556,1000,0),(1306,1922,1232,0),(66,129,91,0),(16245,19494,57,204289),(17043,22458,13965,213865),(9747,57,12996,122095),(311,479,1,0),(634,841,2672,0),(370,518,1479,0),(297,630,1183,0),(510,789,1729,0),(333,555,1192,0),(301,435,903,0),(25920,36288,72,232129),(18864,28296,82296,183457),(15120,21816,73008,146017),(15552,25920,72576,160993),(504,548,1,0),(273,332,607,0),(941,1383,2381,0),(634,1037,1661,0),(288,418,864,0),(9072,16992,72,89857),(11808,15552,72,104833),(32544,41904,130176,309817),(18072,26568,78624,175033),(12960,20736,51840,131977),(10368,10368,41472,108577),(300,383,1,0),(637,833,1156,0),(411,531,600,0),(448,562,910,0),(674,1011,1456,0),(577,894,1333,0),(342,631,823,0),(31104,41472,72,282673),(31104,41472,72,278929),(48744,70344,151056,463321),(10368,15552,34560,105769),(704,823,834,0),(1020,1190,1785,0),(923,1113,1770,0),(170,1,425,0),(36288,51840,72,338833),(352,444,625,0),(1439,1834,2088,0),(510,595,850,0),(1781,2336,2815,0),(1577,2493,2640,0),(41472,51840,72,380017),(31104,36288,72,275185),(56592,77904,113616,535393),(17405,27848,59,201722),(887,1111,1460,0),(565,727,642,0),(1320,1650,1795,0),(975,1452,1326,0),(1275,2295,2125,0),(3456,4320,72,31825),(57528,79992,52344,538201),(28728,44208,41976,276121),(24192,37800,40176,233065),(9432,16416,18864,93601),(14868,22184,59,171809),(14160,22243,28320,164906),(991,1150,1206,0),(1014,1241,922,0),(934,1095,1153,0),(1884,2512,2003,0),(980,1657,1167,0),(14868,20060,59,171809),(19116,26432,29264,220897),(185,225,250,0),(215,307,525,0),(341,471,942,0),(3358,5694,73,29785),(43581,59933,166002,382813),(9344,9344,36135,88477),(245,295,1,0),(192,291,363,0),(843,1112,1874,0),(25550,31682,73,208489),(6716,10293,24163,63949),(522,715,660,0),(201,260,378,0),(24966,31098,73,204985),(609,689,813,0),(329,446,540,0),(1025,1389,1852,0),(852,1361,1701,0),(54020,75555,96725,468661),(38033,52633,90009,336385),(18605,29768,61,194713),(2257,3904,6222,24157),(489,735,603,0),(184,269,271,0),(337,529,556,0),(91,145,155,0),(77,1,126,0),(13286,18542,73,117385),(32704,45114,31682,280321),(15841,23944,22849,139285),(26047,37210,61,268645),(7625,13359,16348,81985),(422,468,1,0),(540,634,704,0),(252,301,581,0),(1011,1233,2359,0),(850,1360,2125,0),(505,912,1234,0),(108,1,287,0),(26344,33596,74,196989),(433,483,791,0),(123,153,265,0),(879,1300,1899,0),(516,923,1245,0),(170,340,425,0),(32856,43808,74,250713),(697,849,1001,0),(592,1029,1196,0),(1615,1955,2720,0),(197,394,486,0),(32856,38332,74,245015),(16872,23310,34262,133497),(30784,48766,79254,263737),(510,595,510,0),(791,1034,931,0),(1645,2229,2187,0),(756,903,1162,0),(1417,1859,2168,0),(7844,10286,74,61051),(12358,15910,28194,96867),(17010,25830,63,159391),(188,256,274,0),(37,46,128,0),(176,264,399,0),(3375,4500,75,23551),(2700,3600,75,18601),(6075,7875,15300,42751),(4950,7725,14850,37651),(2175,3600,6450,17251),(283,352,485,0),(255,357,476,0),(80,120,158,0),(4425,5325,75,30001),(5625,6750,12375,38701),(8250,11325,15600,59551),(6150,9975,15750,47851),(739,929,1,0),(654,881,80,0),(187,255,1,0),(610,848,1,0),(945,1323,706,0),(800,928,1,0),(47,52,98,0),(9,12,35,0),(76,109,41,0),(78,96,62,0),(167,253,91,0),(122,218,78,0),(108,337,61,0),(1,2,1,17),(2040,2992,68,29649),(680,1020,68,9861),(1,2,2,16),(1,1,1,28),(884,1144,435,0),(696,942,1031,0),(688,987,376,0),(1824,2970,1458,0),(2570,4990,1673,0),(1437,3617,1163,0),(1369,3463,941,0),(451,1265,759,0),(30429,48783,69,425041),(23805,33327,69,315745),(69897,110124,82455,948337),(29946,55131,30705,414001),(50508,113781,50508,708769),(17319,37467,17664,241777),(1,2,2,15),(15525,40296,14835,215281),(17595,69,45471,255025),(12627,12006,29463,175537),(130,185,105,0),(168,189,53,0),(324,412,340,0),(163,207,131,0),(134,150,87,0),(295,422,171,0),(240,411,160,0),(353,944,216,0),(454,1082,368,0),(9800,13720,70,122221),(4900,6370,70,59011),(6860,7840,70,78121),(5460,8120,7140,68041),(6230,10430,8470,79381),(19110,47880,19530,248221),(4270,10220,4270,55231),(2870,2380,7490,38431),(1,3,2,20),(1,1,1,33),(1,1,1,32),(1663,2096,513,0),(1404,1644,981,0),(305,537,207,0),(1130,1499,703,0),(2176,3688,1338,0),(271,781,502,0),(171,655,309,0),(425,1,935,0),(32163,46150,71,374739),(25205,30246,71,273351),(33157,38056,71,348895),(71781,95140,53179,792219),(38411,48280,53463,416487),(32589,49558,37133,372751),(26128,47286,25631,305159),(61131,139515,80017,746495),(15833,34719,16401,188861),(137172,416699,122049,1639107),(39263,63332,98619,490043),(2241,2866,1450,0),(1776,2370,1386,0),(1146,1325,764,0),(2320,3440,1418,0),(2576,4823,1848,0),(2198,5495,3091,0),(473,2321,792,0),(1380,4884,2016,0),(89064,107496,98568,884521),(53424,60192,57744,511057),(48600,65664,56376,496081),(76104,97056,78048,750673),(57456,90720,87696,615889),(80568,234432,53496,885457),(79272,262080,158544,943489),(19368,22248,52272,227449),(1,3,2,19),(1,1,1,23),(1232,1526,686,0),(387,429,277,0),(1594,2071,797,0),(563,906,425,0),(245,869,350,0),(273,644,353,0),(640,2311,889,0),(329,1855,641,0),(40296,50370,30222,362665),(12848,14892,11972,112129),(41464,58546,61247,395077),(23068,40807,22995,223381),(170601,414202,175930,1730977),(13505,30368,13578,134905),(26207,79570,49567,286453),(15841,72270,30514,173449),(5429,7808,61,62221),(14335,23973,10309,167629),(1,3,2,16),(1813,49,7252,28861),(1,1,1,26),(3868,5044,1777,0),(1347,1525,902,0),(672,1074,593,0),(2380,5355,3060,0),(665,1318,757,0),(960,3210,1260,0),(315,1682,552,0),(68746,86136,90798,572243),(93462,107596,98938,738299),(33226,51134,35668,284901),(86358,236504,143930,843305),(16354,68524,26270,157103),(58386,243016,97310,582825),(23562,29169,63,230770),(15876,19845,63,153847),(28917,41706,2772,287596),(16317,23310,16632,162856),(52920,111888,36162,553015),(46053,124803,38934,489952),(1,3,3,14),(4264,52,14352,57245),(2132,8528,7488,29789),(1,3,2,18),(6150,21238,21238,106041),(3690,41,22140,66331),(192,192,127,0),(526,607,281,0),(137,138,90,0),(319,450,238,0),(169,302,170,0),(121,211,122,0),(142,376,172,0),(64,356,135,0),(5625,7575,6450,42301),(3825,6600,3825,29851),(9225,22125,14400,79651),(2550,10050,10500,28121),(6075,23775,10125,54601),(2100,15375,5250,20251),(2925,3380,65,24831),(2015,2860,65,18071),(6435,8385,3640,55641),(2145,2665,3835,18461),(2600,3965,2275,23011),(6500,16185,4290,60581),(8775,34125,20475,93601),(1,3,3,15),(1170,4275,4275,16971),(945,45,4545,13531),(315,945,1575,4621),(350,1680,35,6621),(175,35,1750,3451),(921,1022,562,0),(1792,2681,1531,0),(234,580,265,0),(309,1253,566,0),(684,3076,1175,0),(14364,16872,12160,90973),(38304,54492,44232,258553),(16036,52668,20748,123805),(21052,69236,28576,166897),(15732,112024,47956,144397),(7296,48792,16264,64981),(1,1,0,7),(12931,16080,3484,92863),(33768,52193,27470,258085),(18961,40535,11658,151354),(3082,18961,7370,33769),(15812,89981,32830,148339),(3082,67,9514,28405),(8758,10614,58,74125),(5684,8294,232,49069),(4640,28072,16414,56377),(13920,59914,49648,149338),(1960,49,7546,22519),(1960,1960,7399,22078),(2744,7889,27832,41923),(1813,49,7105,21205),(1240,4360,40,17317),(200,760,40,2926),(1240,5800,1240,17308),(1240,40,9040,18019),(1240,2480,9040,18019),(682,31,13702,13681),(796,944,614,0),(364,1677,553,0),(310,1241,413,0),(458,1939,637,0),(45,1,189,0),(37961,44968,43967,216217),(27027,79618,33110,186033),(5236,26411,36421,58585),(6622,41811,26411,61601),(385,77,28413,28409),(89355,116817,45885,558625),(13869,24840,12420,94393),(18630,47955,28773,140761),(17733,87009,31257,138553),(5451,28083,10143,45265),(15870,62997,25185,125857),(8763,90459,30153,81697),(9333,11285,1159,65393),(11651,13481,2013,79545),(17202,26718,10858,126881),(7747,27145,26169,73689),(2623,15555,9089,25865),(2257,61,11529,22985),(7155,53,22101,66169),(1431,7155,4717,14017),(7844,27507,41605,83977),(5883,22313,22313,61057),(6731,53,20829,62361),(6996,46587,40333,81017),(1665,6165,4995,18385),(4635,16965,4635,50793),(4275,16245,4275,48641),(1665,45,9225,18377),(1665,1665,9045,18017),(1305,10485,10485,18361),(495,45,2925,5785),(3219,13949,37,41761),(2923,13357,37,39993),(1073,37,14837,14809),(1073,1073,14541,14513),(508,635,512,0),(236,418,246,0),(537,1715,686,0),(702,2361,902,0),(25,1,85,0),(43,457,207,0),(53898,125580,53898,301393),(19188,98592,39936,120177),(11700,62400,31200,81901),(21216,120432,60216,159433),(7098,36504,12168,48595),(1170,78,25740,25726),(624,30654,30654,30031),(86265,91519,52043,438355),(45795,67521,31311,250489),(54315,112535,67521,330506),(9869,53534,17466,67593),(36991,139515,55806,242040),(17253,77390,25205,120275),(34648,114665,45866,227130),(10153,85200,28400,75048),(8662,76396,26909,72066),(56384,70400,28352,325249),(25600,38336,19136,153217),(5952,13632,10240,40769),(12352,58496,29248,92289),(11456,56704,28352,90497),(2752,64,10816,21547),(2304,27008,11968,22401),(8037,8664,57,50275),(4617,6840,4959,31123),(4104,20919,25992,39530),(2337,19323,12198,23941),(1254,57,18810,18789),(2150,50,9150,18215),(2150,4300,9150,18215),(150,3200,3200,2801),(3250,21100,21100,35701),(1450,10200,10200,17501),(3950,50,17200,34322),(3250,37900,18950,34651),(387,1247,43,3634),(4343,13889,43,41567),(2021,6665,43,19902),(516,43,5160,5125),(1548,1548,15093,15058),(2494,15222,31691,29198),(731,5332,12126,9934),(1247,43,14491,14463),(460,1226,491,0),(49,397,223,0),(43,385,214,0),(7821,37999,16195,46927),(1975,79,22831,22807),(1501,28045,28045,26545),(1027,27097,27097,26071),(23725,29419,22046,105997),(24017,39201,24017,113881),(3869,28397,12045,24529),(3431,27521,11461,24091),(2993,26645,10877,23653),(27470,32428,18291,127435),(6164,17554,8777,34975),(67,67,268,439),(2881,24589,13735,21709),(2479,23785,13132,21307),(2318,3477,18239,18691),(5368,24034,17934,36601),(2989,16043,8296,21229),(4514,22326,16592,34405),(1891,61,17629,17599),(1525,19093,17873,17569),(4675,6875,55,27391),(2695,55,8800,17503),(2695,2695,8635,17173),(2365,11110,11110,17491),(2200,10615,9515,16831),(2035,10450,10450,16831),(1870,9955,9020,16171),(1265,55,4180,8269),(275,5500,3850,3301),(935,9845,6325,8911),(385,7150,4345,5611),(2107,49,15337,15295),(2107,2107,15043,15001),(1813,9310,16807,14995),(833,5635,9604,7939),(1519,8722,15925,14407),(1813,49,14455,14419),(1519,16219,16219,14701),(11,77,33,0),(10,60,27,0),(9,57,30,0),(80,80,640,606),(480,4560,4240,4081),(80,2000,2000,1601),(1,1,0,4),(375,4500,750,1876),(2400,12525,4575,11326),(2175,13500,4500,11326),(350,3640,1820,2241),(630,4060,1820,3431),(520,65,3250,3211),(455,3900,3900,3446),(1140,7320,3660,6181),(1020,7080,3540,6061),(550,55,2970,2921),(550,550,2915,2866),(990,3025,6545,5556),(935,3190,6380,5446),(495,55,2805,2761),(55,880,660,441),(61,301,181,0),(57,293,175,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x92cd00000000000a30e40000000024b34f45300000024b34f45354000028c3904945980092cd3d14d55d96c92cd3d14d55d96dd,0x0,0⟩,
  ⟨[3],0x14,0x0,0⟩,
  ⟨[4],0x314724b34f453557,0x360d7c0200000000000000000000000000000000000000000000000000000000000000c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x21060000000000031472400000000841882ce0000000c51c930f44000010620a35049400314724b3914d55c41c92cd3d251661a,0xd7b5d0000000000000000000000000000000000000000000000000000000000000035cd6f5ad640000000000000000000000000000000000000000000000000000000000741d074070280a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000358d5c5e0000000000000000000000000000000000000000000000000000000000001304c1305e178000000000000000000000000000000000000000000000000000000021084210840701c07000000000000000000000000000000000000000000000000000741d0741d0740701c07028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000356d54000000000000000000000000000000000000000000000000000000000000000ec3b174400000000000000000000000000000000000000000000000000000000000441104411040100000000000000000000000000000000000000000000000000000008421084211000701c0700000000000000000000000000000000000000000000001c0701c0701c0701c0701c0701c00000000000000000000000000000000000000440701c0701c0701c0701c0701c0701c070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d53531740000000000000000000000000000000000000000000000000000000000003b0ec3b1004000000000000000000000000000000000000000000000000000000001104411044100401000000000000000000000000000000000000000000000000000011044210842101c0701c070000000000000000000000000000000000000000000110441101c0701c0701c0701c0701c0000000000000000000000000000000000011044110440701c0701c0701c0701c0701c07000000000000000000000000000000044110441101c0701c0701c0701c0701c0701c0701c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000352d47501000000000000000000000000000000000000000000000000000000000000ec3b0ec3b044070000000000000000000000000000000000000000000000000000021084210842101c0701c0000000000000000000000000000000000000000000000004411044110474f01c0701c07000000000000000000000000000000000000000004411044110441101c0701c0701c0701c000000000000000000000000000000000441104411044110440701c0701c0701c0701c0700000000000000000000000000001104411044110441101c0701c0701c0701c0701c0701c00000000000000000000000441104411044110440701c0701c0701c0701c0701c0701c070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034ed374c0000000000000000000000000000000000000000000000000000000000000ec3b0ec5d044000000000000000000000000000000000000000000000000000000051144511445104411000000000000000000000000000000000000000000000000000441104411044110441101c000000000000000000000000000000000000000000000110441104411044110440701c0700000000000000000000000000000000000000110441104411044110441101c0701c0701c00000000000000000000000000000011044110441104411044110440701c0701c0701c070000000000000000000000000044110441104411044110441101c0701c0701c0701c0701c0000000000000000000011044110441104411044110440701c0701c0701c0701c0701c07000000000000000044110441104411044110441101c0701c0701c0701c0701c0701c0701c00000000000000000000000000000000000000000000000000000000000000d2f4ad2404000000000000000000000000000000000000000000000000000000000c0300c0300c02000000000000000000000000000000000000000000000000000000300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x21470000000000041882c00000000851ca30e0000000c620b34f44000010728c39049400314830e4125166031c92ce41251661a,0xd2347000000000000000000000000000000000000000000000000000000000000d1b45d1343d080000000000000000000000000000000000000000000000000000000330cc330cc0b02c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0740cff3e00000000000000000000000000000000000000000000000000000000033dcf33bceb39ce000000000000000000000000000000000000000000000000000000cc3e0f83e0f80b02c0b000000000000000000000000000000000000000000000cdc1c0701c0701c0700b02c0b02c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000336cd400000000000000000000000000000000000000000000000000000000000334ccf32cc43400000000000000000000000000000000000000000000000000000000c8320c8320c8340d0000000000000000000000000000000000000000000000000741d0741d0741d0740a0280a0000000000000000000000000000000000000000000070701c0701c0701c0d00a0280a02c000000000000000000000000000000000000001c0a0280a0280a0280a0280a0280b02c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc32fcb8000000000000000000000000000000000000000000000000000000000cb44310c430c83400000000000000000000000000000000000000000000000000000320c8320c8320d0340d00000000000000000000000000000000000000000000032c0741d0741d0741d0d00a0280a000000000000000000000000000000000000000001c0701c0701c1d0741d0280a0280a028000000000000000000000000000000000000701c0701c070280a0280a0280a0280a0280a00000000000000000000000000000001c0701c0701c0a0280a0280a0280a0280a0280a02c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032bcab290d000000000000000000000000000000000000000000000000000000004310c4310c430d007000000000000000000000000000000000000000000000003280c8320c8320c83201c070d0000000000000000000000000000000000000000000c9c1d0741d0741d0741d01c0a0280a000000000000000000000000000000000000000701c0701c0701c0701c070280a0280a0280000000000000000000000000000000001c0701c0701c0701c0701c0a0280a0280a0280a00000000000000000000000000000701c0701c0701c0701c070280a0280a0280a0280a028000000000000000000000001c0701c0701c0701c0701c0a0280a0280a0280a0280a0280a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326c9724000000000000000000000000000000000000000000000000000000000000c8c4c1304c0d0000000000000000000000000000000000000000000000000000008421084210842101c070000000000000000000000000000000000000000000110842108421084210842101c0701c00000000000000000000000000000000000000440701c0701c0701c0701c0701c0701c070000000000000000000000000000000001101c0701c0701c0701c0701c0701c0701c0a0280000000000000000000000000000440701c0701c0701c0701c0701c0701c070280a0280a000000000000000000000001101c0701c0701c0701c0701c0701c0701c0a0280a0280a028000000000000000000440701c0701c0701c0701c0701c0701c070280a0280a0280a0280a00000000000001101c0701c0701c0701c0701c0701c0701c0a0280a0280a0280a0280a0280000000000000000000000000000000000000000000000000000000000000000322c84040000000000000000000000000000000000000000000000000000000c802a0a82a0a802000000000000000000000000000000000000000000000000000000300c0300c0300c02000000000000000000000000000000000000000000000000000000000c0300c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x11060000000000021472400000000431882cd0000000841ca30e4000000c620b34f45300214828d3d04d55c21892cd3d14d55d9,0x31f0000000000000000000000000000000000000000000000000000000000000031ec771cc6c000000000000000000000000000000000000000000000000000000000c6b19c60060180600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5f16000000000000000000000000000000000000000000000000000000000000c5714c4f12c44000000000000000000000000000000000000000000000000000000042108421080902409000000000000000000000000000000000000000000000000000e439108421080902409018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40000000000000000000000000000000000000000000000000000000000000000030fc3857000000000000000000000000000000000000000000000000000000000050140721c85715c00000000000000000000000000000000000000000000000000000b82e0b82e0b80b02409000000000000000000000000000000000000000000000c34190641906419064090240902400000000000000000000000000000000000000030c06419064190641902409024090240900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030bc2800000000000000000000000000000000000000000000000000000000000000c270815c270000000000000000000000000000000000000000000000000000000c1c330cc3311c2709c00000000000000000000000000000000000000000000000c181c0701c0701c09c0b02c0b0000000000000000000000000000000000000000003050701c0701c0701c09c0b02c0b02c00000000000000000000000000000000000000280a0280a170190641902c0b02c0b02c090000000000000000000000000000000000a0280a0280b02c0b02c0b02c0b02c0b02409024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c13031c4000000000000000000000000000000000000000000000000000000000c0b01c02ff09c2700000000000000000000000000000000000000000000000000002fe0cc3e0f83e09c2709c000000000000000000000000000000000000000000002fd0701c0701c0701c0280a02c0b0000000000000000000000000000000000000000bf01c0701c0701c0701c0280b02c0b02c000000000000000000000000000000000000a0280a0280a0280a0280a02c0b02c0b02c0b0000000000000000000000000000000280a0280a0280a0280a0280b02c0b02c0b02c0b02c00000000000000000000000000a0280a0280a0280a0280a02c0b02c0b02c0b02c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000beefa000000000000000000000000000000000000000000000000000000000000be6f8bdef60d00000000000000000000000000000000000000000000000000000bd43e0f83e0f8710d00a0000000000000000000000000000000000000000000000001d0741d0741d0741d0280a02800000000000000000000000000000000000000000701c0701c1d0741d074340280a0280a0000000000000000000000000000000000001c0701c070280a0280a0280a0280a0280a0280000000000000000000000000000000001c0701c0a0280a0280a0280a0280a0280a02c0b000000000000000000000000001c0701c070280a0280a0280a0280a0280a0280b02c0b02c000000000000000000000701c0701c0a0280a0280a0280a0280a0280a02c0b02c0b02c0b00000000000000001c0701c070280a0280a0280a0280a0280a0280b02c0b02c0b02c0b02c0000000000000000000000000000000000000000000000000000000000000000000bd2f30000000000000000000000000000000000000000000000000000000002f2bc42a0a80d00000000000000000000000000000000000000000000000000002f000c0300c0300c0200000000000000000000000000000000000000000000000000bbc0300c0300c0300c020000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x850000000000010c620000000000210724b00000004314828d3c00000851ca30f4530010c724c39049458114828d3d14d55d9,0x2eebb4000000000000000000000000000000000000000000000000000000000002ecbac0c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ea00000000000000000000000000000000000000000000000000000000000000000ba6e8b9c000000000000000000000000000000000000000000000000000000000b9ae5b900501405000000000000000000000000000000000000000000000000000003d0f43d11805014050200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8ee2000000000000000000000000000000000000000000000000000000000000002e1b82dfb780000000000000000000000000000000000000000000000000000000390e4390e406018060000000000000000000000000000000000000000000000000005014050140500601806018000000000000000000000000000000000000000000000160581605816018060180601405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7400000000000000000000000000000000000000000000000000000000000000002dc14026000000000000000000000000000000000000000000000000000000000000b6c500ac260ac000000000000000000000000000000000000000000000000000006419064190640902409000000000000000000000000000000000000000000000002da050140501409809024090180000000000000000000000000000000000000002d9b601405014050140240902406018060000000000000000000000000000000000002c0b02c140501405014024090180601806018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d70ac000000000000000000000000000000000000000000000000000000000002d6b56d40b8260000000000000000000000000000000000000000000000000000000b4c420cc330982609800000000000000000000000000000000000000000000000b481906419064190980b02c090000000000000000000000000000000000000000002d106419064190641902c0b02409024000000000000000000000000000000000000a1705c06419064190641902c0902409024090000000000000000000000000000000280b02c0b02c0b02c0b02c0b02409024090240902400000000000000000000000000a02c0b02c0b02c0b02c0b02c090240902409024090240600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d000000000000000000000000000000000000000000000000000000000000000000b3ece09c0000000000000000000000000000000000000000000000000000002cd0cc330cc3309c270000000000000000000000000000000000000000000000000011c4711c4711c4709c2709c000000000000000000000000000000000000000000b301c0701c0701c0701c02c0b02c0b000000000000000000000000000000000000000a0280a0280a0281c0702702c0b02c0b02c000000000000000000000000000000000280a0280a0280a02c0b02c0b02c0b02c0b02c0b00000000000000000000000000000a0280a0280a0280b02c0b02c0b02c0b02c0b02c0902400000000000000000000000280a0280a0280a02c0b02c0b02c0b02c0b02c0b02409024090000000000000000000a0280a0280a0280b02c0b02c0b02c0b02c0b02c0902409024090240000000000000000000000000000000000000000000000000000000000000000000002cb000000000000000000000000000000000000000000000000000000000000b2ac9b2004008000000000000000000000000000000000000000000000000000000c0300c0300c03000000000000000000000000000000000000000000000000000000300c0300c0300c0200000000000000000000000000000000000000000000000000b1c0300c0300c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x430000000000000841800000000010c51ca00000000210620b3400000431482cd4120000c620b34f45354010728c390494598,0xb18000000000000000000000000000000000000000000000000000000000000000001304c1b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c5b1000000000000000000000000000000000000000000000000000000000000000b0c0c0300f0000000000000000000000000000000000000000000000000000000002c2b040c03c0f03c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c000000000000000000000000000000000000000000000000000000000000000000afebeaf40000000000000000000000000000000000000000000000000000000000005b16c050200800000000000000000000000000000000000000000000000000000000f43d0f4080200802000000000000000000000000000000000000000000000000060180601802008020080200c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af024000000000000000000000000000000000000000000000000000000000000002bb090240900000000000000000000000000000000000000000000000000000000001184609406018050000000000000000000000000000000000000000000000000000016058160580601405014000000000000000000000000000000000000000000002ba05816058160180501405014050000000000000000000000000000000000000000ae416058160581601405014050140501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae000000000000000000000000000000000000000000000000000000000000000002b70901f000000000000000000000000000000000000000000000000000000000000ad8420c41f07c0000000000000000000000000000000000000000000000000000ad4390e43907c0902406000000000000000000000000000000000000000000000ad014050140501407c09018060180000000000000000000000000000000000000002b30501405014050140240601806018060000000000000000000000000000000000b02eb205014050140501401806018060180601800000000000000000000000000002c0b0240902409024090241601806018060180601405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac6b0098000000000000000000000000000000000000000000000000000000000abeae1403309826000000000000000000000000000000000000000000000000000002e0b82e0b82e09826098000000000000000000000000000000000000000000002ad06419064190641902c09024090000000000000000000000000000000000000000ab0190641906419064190240902409024000000000000000000000000000000000000b02c0b02c0b02c0b02c2602409024090240900000000000000000000000000000002c0b02c0b02c0b02c0b0240902409024090240901800000000000000000000000000b02c0b02c0b02c0b02c0902409024090240902406018060000000000000000000002c0b02c0b02c0b02c0b024090240902409024090180601806018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002abaa8700080000000000000000000000000000000000000000000000000000002a90a82a0a80d00800000000000000000000000000000000000000000000000002a800c0300c0300c0200000000000000000000000000000000000000000000000000a9c0300c0300c0300c0200000000000000000000000000000000000000000000000000000000000300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x20000000000000431400000000000841880000000010c51c92c000000210724c3910000841ca30f4535400c624b390453557,0xe83a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a98000000000000000000000000000000000000000000000000000000000000000001304c1b000000000000000000000000000000000000000000000000000000000000a941306c1b06c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a4a8c00000000000000000000000000000000000000000000000000000000000000a880c03c0f0000000000000000000000000000000000000000000000000000000002a112c0f03c0f03c000000000000000000000000000000000000000000000000000013c4f03c0f03c0f03c120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000370000000000000000000000000000000000000000000000000000000000000000016c370dc0000000000000000000000000000000000000000000000000000000000003d0dc08020080000000000000000000000000000000000000000000000000000000158560d4080200802000000000000000000000000000000000000000000000000000180601802008020080200c000000000000000000000000000000000000000000000060180601802008020080300c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e01a000000000000000000000000000000000000000000000000000000000000002a00941a06800000000000000000000000000000000000000000000000000000029f1184609406018050000000000000000000000000000000000000000000000000005816058160680601405014000000000000000000000000000000000000000000a78160581605816018050140501405000000000000000000000000000000000000029da701705c1705c1701405014050140502000000000000000000000000000000009a6e9a05c1705c1705c17014050140501408020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029909000000000000000000000000000000000000000000000000000000000000000a629707c1f0000000000000000000000000000000000000000000000000000000a58390e43907c1f07c00000000000000000000000000000000000000000000000a5414050140501407c09018060000000000000000000000000000000000000000002940501405014050140240601806018000000000000000000000000000000000000b02c1405014050140501401806018060180600000000000000000000000000000002c0b0240902409024090241f01806018060180601800000000000000000000000000b02c0902409024090240901806018060180601806014050000000000000000000002c0b02409024090240902406018060180601806018050140501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4c70008000000000000000000000000000000000000000000000000000000000a482a0a80d0080000000000000000000000000000000000000000000000000000a46900a82a0a80d000020080000000000000000000000000000000000000000000028f00c0300c0300c020000000000000000000000000000000000000000000000028ea340300c0300c0300c02000000000000000000000000000000000000000000000a300000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x10000000000000021000000000000431470000000000841882800000010c620a34f0000441892ce41250008520a34f453557,0x6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc360000000000000000000000000000000000000000000000000000000000000002f0d8360d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2c000000000000000000000000000000000000000000000000000000000000000001204c13000000000000000000000000000000000000000000000000000000000000a281304c1306c00000000000000000000000000000000000000000000000000000028904c1304c1b06c1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000288a1c00000000000000000000000000000000000000000000000000000000000000a180c0300c00000000000000000000000000000000000000000000000000000000004b1680c0300f03c000000000000000000000000000000000000000000000000000013c4f0300c03c0f03c0f0000000000000000000000000000000000000000000000002d0b42d0300f03c0f03c0f04800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037000000000000000000000000000000000000000000000000000000000000000000dc370dc000000000000000000000000000000000000000000000000000000000a143d0a4050140800000000000000000000000000000000000000000000000000002841583d05c05020080200000000000000000000000000000000000000000000000005c1705c170140802008020080000000000000000000000000000000000000000a0e82060180601802008020080200c0300000000000000000000000000000000000281a0018060180601802008020080300c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000009fe7e0941a00000000000000000000000000000000000000000000000000000000027d118390681a0680000000000000000000000000000000000000000000000000014050140501406806018060000000000000000000000000000000000000000000009f0160581605816068060180501400000000000000000000000000000000000009ee7a058160581605816018060140501405000000000000000000000000000000000090240905816058160581601805014050140501400000000000000000000000000002409024060180601806018060140501405014050140800000000000000000000000090240901806018060180601805014050140501405020080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000279008000000000000000000000000000000000000000000000000000000000002780a8040080200000000000000000000000000000000000000000000000000002779d82a0a80d00802008000000000000000000000000000000000000000000000009d40300c0300c03000000000000000000000000000000000000000000000000009d27300c0300c0300c02000000000000000000000000000000000000000000000000000000000c0300c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0xc00000000000021060000000000431472400000000841882cd00000314828c3d14c00841ca30e412516,0x150549c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008828000000000000000000000000000000000000000000000000000000000000000220a0280a0000000000000000000000000000000000000000000000000000000000088280a0280bc2f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c4000000000000000000000000000000000000000000000000000000000000000000f048120000000000000000000000000000000000000000000000000000000000009c01204812048000000000000000000000000000000000000000000000000000000055048120481204c130000000000000000000000000000000000000000000000000015455048120481304c1304c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005214800000000000000000000000000000000000000000000000000000000000000148080300c00000000000000000000000000000000000000000000000000000000004b1340c0300c030000000000000000000000000000000000000000000000000000012c4b0300c0300c0300f0000000000000000000000000000000000000000000009bc1e0781e0300c0300c03c0f03c00000000000000000000000000000000000000026e0781e0781e0300c0300f03c0f03c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d0dc200000000000000000000000000000000000000000000000000000000000009b0460a42008000000000000000000000000000000000000000000000000000009ae6a0f43d08005014050000000000000000000000000000000000000000000000026905c1705c1708005014050200000000000000000000000000000000000000000009a01705c1705c170140501408020080000000000000000000000000000000000099e6605c1705c1705c17014050200802008020000000000000000000000000000000060180601818060180601a0140802008020080200c000000000000000000000000001806018060140501405014050200802008020080300c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000265008000000000000000000000000000000000000000000000000000000000000009902a00802000000000000000000000000000000000000000000000000000000098e620a80d00802008000000000000000000000000000000000000000000000009840300c0300c03008000000000000000000000000000000000000000000000000026000c0300c0300c020000000000000000000000000000000000000000000000000097e5e00c0300c0300c0200000000000000000000000000000000000000000000000000000000000000c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0xc500000000000210620000000004314724b00000210624b3904800441892ce412516,0xe83a1140000000000000000000000000000000000000000000000000000000000003a0e8451165d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c1b0000000000000000000000000000000000000000000000000000000000000001306c1b06c00000000000000000000000000000000000000000000000000000000004c1b06c1b08822000000000000000000000000000000000000000000000000000025c06c1b06c22088220880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8000000000000000000000000000000000000000000000000000000000000000000c03c0f00000000000000000000000000000000000000000000000000000000000014c0f03c0f03c00000000000000000000000000000000000000000000000000000004f03c0f03c0f04812000000000000000000000000000000000000000000000000000b42d03c0f03c12048120480000000000000000000000000000000000000000000003c0f03c03c0f04812048120481300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096c2c0000000000000000000000000000000000000000000000000000000000000025a0d42c0b00000000000000000000000000000000000000000000000000000000009645608008020080000000000000000000000000000000000000000000000000005c1705c17080080200802000000000000000000000000000000000000000000000258060180601802008020080300c0000000000000000000000000000000000000257958180601806018020080200c0300c0300000000000000000000000000000000095654060180601806018020080300c0300c0300c00000000000000000000000000000501405014050781e078080200c0300c0300c0300f03c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000094e52008020000000000000000000000000000000000000000000000000000000002510a80d00802008000000000000000000000000000000000000000000000000025000c0300c03008000000000000000000000000000000000000000000000000000093c0300c0300c030000000000000000000000000000000000000000000000000093a4d00c0300c0300c02000000000000000000000000000000000000000000000000000024c00c0300c0300c020000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0x20000000000000851c000000000210620a0000010c520a30f48004314828d3d14d5,0x1bc6f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280a0000000000000000000000000000000000000000000000000000000000000280a0280bc2f00000000000000000000000000000000000000000000000000000000a0280a02f0bc2f0d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004812000000000000000000000000000000000000000000000000000000000000000120481204c000000000000000000000000000000000000000000000000000000000048120481304c1300000000000000000000000000000000000000000000000000000550481204c1304c1304c000000000000000000000000000000000000000000000001284a0481304c1304c1306c1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0000000000000000000000000000000000000000000000000000000000000000092c2c1680000000000000000000000000000000000000000000000000000000000024a134080300c00000000000000000000000000000000000000000000000000002499204b0b00c0300c0300000000000000000000000000000000000000000000000091c1e0781e0300c0300c0300f0000000000000000000000000000000000000000002460781e0781e0300c0300c03c0f03c00000000000000000000000000000000002459101e0781e0781e0300c0300f03c0f03c0f00000000000000000000000000000590e429042d0b42d0b40c0300c03c0f03c0f03c120480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000023f008020000000000000000000000000000000000000000000000000000000000008f80400802008000000000000000000000000000000000000000000000000000000c0300c0300800000000000000000000000000000000000000000000000000000023d00c0300c03008000000000000000000000000000000000000000000000000023c8ec0300c0300c03000000000000000000000000000000000000000000000000008ea3900c0300c0300c0200000000000000000000000000000000000000000000000000000000000300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0x20000000000000841800000000021061c90000000841c92cd40000210728c3d1495,0x8e237000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360e8000000000000000000000000000000000000000000000000000000000000000d83a0e8450000000000000000000000000000000000000000000000000000000000360e83a11445114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c130000000000000000000000000000000000000000000000000000000000000001304c1b06c00000000000000000000000000000000000000000000000000000000004c1306c1b06c1b000000000000000000000000000000000000000000000000000000004c1b06c1b06c22088000000000000000000000000000000000000000000000000023606c1b06c1b08822088220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002351b80000000000000000000000000000000000000000000000000000000000000014c0c0300f00000000000000000000000000000000000000000000000000000008d23314c0c03c0f03c000000000000000000000000000000000000000000000000001e0781e0300f03c0f03c0f0000000000000000000000000000000000000000000008c82d0b42d03c0f03c0f03c120480000000000000000000000000000000000000002310b42d0b42d03c0f03c0f0481204812000000000000000000000000000000002308be2e0f03c0f00f03c0f03c12048120481204c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000002a0080200800000000000000000000000000000000000000000000000000000022d8b00d00800000000000000000000000000000000000000000000000000000022b00c0300c0300800000000000000000000000000000000000000000000000000008a80300c0300c03000000000000000000000000000000000000000000000000008a62889c0300c0300c020000000000000000000000000000000000000000000000000089a2500c0300c0300c020000000000000000000000000000000000000000000000000000000000000000100c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[16],0x10000000000008418800000008418828c38000210724b34f454,0x6d1b4541500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022088000000000000000000000000000000000000000000000000000000000000000882208828000000000000000000000000000000000000000000000000000000000022088220a0280a0000000000000000000000000000000000000000000000000000008822088280a0280bc2f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022488c0000000000000000000000000000000000000000000000000000000000000014c0f03c0f0000000000000000000000000000000000000000000000000000000002228840f03c0f04800000000000000000000000000000000000000000000000000008821f03c0f03c12048120000000000000000000000000000000000000000000000021e0f03c03c0f048120481204c0000000000000000000000000000000000000000008743c0f03c03c12048120481304c13000000000000000000000000000000000000021c86c4a1280f048120481204c1304c1306c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000021a008020080000000000000000000000000000000000000000000000000000002198600d00800000000000000000000000000000000000000000000000000000000085c0300c0300800000000000000000000000000000000000000000000000000000021600c0300c0300000000000000000000000000000000000000000000000000000008540300c0300c03000000000000000000000000000000000000000000000000000021484c0300c0300c0200000000000000000000000000000000000000000000000000000000000100c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[17],0x8000000000000114700000000010620a3400010c51ca30f494,0x2121b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0000000000000000000000000000000000000000000000000000000000000bc2f0bc360d800000000000000000000000000000000000000000000000000000002f0bc2f0d8360d83a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120481204c000000000000000000000000000000000000000000000000000000000048120481304c1300000000000000000000000000000000000000000000000000002110481204c1304c1306c000000000000000000000000000000000000000000000001284a0481304c1304c1b06c1b00000000000000000000000000000000000000008420f8381204c1304c1306c1b06c1b088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000008020080000000000000000000000000000000000000000000000000000000000020d0080000000000000000000000000000000000000000000000000000000000000000c030080000000000000000000000000000000000000000000000000000000008300300c0300000000000000000000000000000000000000000000000000000000020b00c0300c03000000000000000000000000000000000000000000000000000020a8240300c0300c02000000000000000000000000000000000000000000000000000060881c0300c0300c0000000000000000000000000000000000000000000000000000000000000000c0300c000000000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x8418828c390,0x200800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000000000300c0300c0000000000000000000000000000000000000000000000000000000008180300c0300c000000000000000000000000000,0⟩,
  ⟨[19],0x418828c390,0x8000000000000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000000020500c0300c0000000000000000000000000000000000000000000000000000000008100300c0300c000000000000000000000000000,0⟩,
  ⟨[20],0x14724b34f,0x800000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000000020300c0300c000000000000000000000000000,0⟩,
  ⟨[21],0x14724b34f,0x800000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000008080300c0000000000000000000000000000000000000000000000000000000000020100c0300c000000000000000000000000000,0⟩,
  ⟨[22],0xc,0xc000000000000000000000000000,0⟩,
  ⟨[23],0xc,0xc000000000000000000000000000,0⟩,
  ⟨[24],0xb,0x0,0⟩,
  ⟨[25],0xb,0x0,0⟩,
  ⟨[26],0xb,0x0,0⟩,
  ⟨[27],0xa,0x0,0⟩,
  ⟨[28],0xa,0x0,0⟩,
  ⟨[10,9],0x21000000000000c520a00000000318828d3c00010c520a30f453,0x58050000000000000000000000000000000000000000000000000000000000000001601405014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac09018000000000000000000000000000000000000000000000000000000000000310240601806000000000000000000000000000000000000000000000000000002b0c4090180601806018000000000000000000000000000000000000000000000000501402406018060180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e02c0b0000000000000000000000000000000000000000000000000000000002000b80b02c0902400000000000000000000000000000000000000000000000000000b82e02c0b0240902409000000000000000000000000000000000000000000000001ff09c0b02c0902409024090240000000000000000000000000000000000000001fe09c2702c0b02409024090240902406000000000000000000000000000000000007f40b02c0b02c0902409024090240901806018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000001fc0340d0000000000000000000000000000000000000000000000000000000000007ec0d00c030000000000000000000000000000000000000000000000000000000001fa03402000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,10],0x8000000000004418900000000214728c3c00000851ca2ce412,0x50140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000ac090180600000000000000000000000000000000000000000000000000000000002b024060180601800000000000000000000000000000000000000000000000000140500901806018060180600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b80b0000000000000000000000000000000000000000000000000000000000007e42e02c0b02400000000000000000000000000000000000000000000000000000002b0b80b02c0902409000000000000000000000000000000000000000000000001f80ac2702c0b02409024090240000000000000000000000000000000000000000007dc1909c0b02c09024090240902409000000000000000000000000000000000007d9f502c0b02c0b02409024090240902406018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000d034020000000000000000000000000000000000000000000000000000000000000100d0080000000000000000000000000000000000000000000000000000000007d0040340d0000000000000000000000000000000000000000000000000000000000007cc0d008000000000000000000000000000000000000000000000000000000000009f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,8],0x21000000000010c620a00000004418828d3c00010c620a34f453,0x200c000000000000000000000000000000000000000000000000000000000000000080300c03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000094060140000000000000000000000000000000000000000000000000000000000942501805014050000000000000000000000000000000000000000000000000000025058060140501405014000000000000000000000000000000000000000000000007c4170180501405014050140800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000000000000000000000000000000000000c41f024090000000000000000000000000000000000000000000000000000000000310c4090240901800000000000000000000000000000000000000000000000000000c43102409024060180600000000000000000000000000000000000000000000000031050090240901806018060180000000000000000000000000000000000000001f0050140240902406018060180601806000000000000000000000000000000000007bc0902409024090180601806018060180501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000003400000000000000000000000000000000000000000000000000000000000000034030000000000000000000000000000000000000000000000000000000000000000d034030000000000000000000000000000000000000000000000000000000000007b80d00c0000000000000000000000000000000000000000000000000000000007b5ec000000000000000000000000000000000000000000000000000000000000001eb000000000000000000000000000000000000000000000000000000000000000007a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[11,9],0x10800000000000841c900000000214724c3800000c51c930e412,0x8000000000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024018000000000000000000000000000000000000000000000000000000000000000940601405000000000000000000000000000000000000000000000000000000009025018050140501400000000000000000000000000000000000000000000000000160580601405014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4090000000000000000000000000000000000000000000000000000000000007a43102409024000000000000000000000000000000000000000000000000000000031098090240901806000000000000000000000000000000000000000000000000000c4310240902406018060180000000000000000000000000000000000000000007a014098090240901806018060180600000000000000000000000000000000000001e7024090240902406018060180601806014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000798020000000000000000000000000000000000000000000000000000000000000000d034000000000000000000000000000000000000000000000000000000000000000340d0000000000000000000000000000000000000000000000000000000000000000d034030000000000000000000000000000000000000000000000000000000001e57900200000000000000000000000000000000000000000000000000000000000078c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[11,10],0x314800000000210724b3800000841c92cd3d1,0x2401805000000000000000000000000000000000000000000000000000000000000090060140501400000000000000000000000000000000000000000000000000000581601805014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac1f0000000000000000000000000000000000000000000000000000000000000002b0c40902400000000000000000000000000000000000000000000000000000002b0ac260240902406000000000000000000000000000000000000000000000000000ac2b09809024090180601800000000000000000000000000000000000000000000031050260240902406018060180600000000000000000000000000000000000001e2050140240902409018060180601806018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e100800000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000007800d034000000000000000000000000000000000000000000000000000000000001df0340d0000000000000000000000000000000000000000000000000000000000007780d008000000000000000000000000000000000000000000000000000000000001dd0080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,11],0x11060000000010c51ca34000004318828d3d2,0x60000000000000000000000000000000000000000000000000000000000000001f0180501400000000000000000000000000000000000000000000000000000000005806014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b000000000000000000000000000000000000000000000000000000000000000000ac1f0240000000000000000000000000000000000000000000000000000000000002b098090240900000000000000000000000000000000000000000000000000000000ac260240902406018000000000000000000000000000000000000000000000000ac310980902409018060180600000000000000000000000000000000000000007701402409024090240601806018060180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076c000000000000000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000001da034020000000000000000000000000000000000000000000000000000000000007640d008000000000000000000000000000000000000000000000000000000000001d8034020000000000000000000000000000000000000000000000000000000001d70340200000000000000000000000000000000000000000000000000000000000075800000000000000000000000000000000000000000000000000000000000000001d50000000000000000000000000000000000000000,9⟩,
  ⟨[12,8],0x10c00000000000851c900000000314728c3800010c520a30e412,0x4e000000000000000000000000000000000000000000000000000000000000000000780f03c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005020000000000000000000000000000000000000000000000000000000000000290a40802008000000000000000000000000000000000000000000000000000000075017080080200802000000000000000000000000000000000000000000000000001d30600802008020080300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f068060000000000000000000000000000000000000000000000000000000000000941f01806018000000000000000000000000000000000000000000000000000000025094060180601805000000000000000000000000000000000000000000000001d209416018060180601405014000000000000000000000000000000000000000000744160580601806018050140501405000000000000000000000000000000000000000974017018060180601405014050140502000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf00000000000000000000000000000000000000000000000000000000000000000738020080000000000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000001cd034030000000000000000000000000000000000000000000000000000000000007300d034030000000000000000000000000000000000000000000000000000000001cb0000300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[12,9],0x4000000000000318800000000210624b3400000841c92cd411,0x3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029080080000000000000000000000000000000000000000000000000000000001ca0a4200200802000000000000000000000000000000000000000000000000000007241806008020080200c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000901a0000000000000000000000000000000000000000000000000000000000000002407c060180000000000000000000000000000000000000000000000000000000000941f0180601806000000000000000000000000000000000000000000000000007202507c060180601805014000000000000000000000000000000000000000000001c7058160180601806014050140500000000000000000000000000000000000000000241601806018060180501405014050140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000007180d008000000000000000000000000000000000000000000000000000000000001c5034030000000000000000000000000000000000000000000000000000000000007100d034030000000000000000000000000000000000000000000000000000000001c30000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,10],0x21070000000010c51ca34000004318828c3d1,0xe020000000000000000000000000000000000000000000000000000000000000000380800802000000000000000000000000000000000000000000000000000000001705c08020080200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000000000000000000000000901f0180000000000000000000000000000000000000000000000000000000000002407c060180600000000000000000000000000000000000000000000000000000000901f0180601806014000000000000000000000000000000000000000000000000941607c06018060180501405000000000000000000000000000000000000000070816058060180601806014050140501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000004034020000000000000000000000000000000000000000000000000000000000000100d008000000000000000000000000000000000000000000000000000000000001c10340d0000000000000000000000000000000000000000000000000000000000007000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[12,11],0xc50000000000851c930000000314728c391,0xe020020000000000000000000000000000000000000000000000000000000000000050200802008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f07c000000000000000000000000000000000000000000000000000000000001bf0901f0180600000000000000000000000000000000000000000000000000000000902407c060180601800000000000000000000000000000000000000000000000000240941f0180601806014050000000000000000000000000000000000000000001be024160180601806018050140501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d008020000000000000000000000000000000000000000000000000000000000000100200800000000000000000000000000000000000000000000000000000000000004034020000000000000000000000000000000000000000000000000000000001bd0100d0080000000000000000000000000000000000000000000000000000000006f00d00002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb0000000000000000000000000000000000000000,9⟩,
  ⟨[12,12],0x430000000000031482c000000210624b390,0x80000000000000000000000000000000000000000000000000000000000000000001702008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ba07c060000000000000000000000000000000000000000000000000000000000000901f0180601800000000000000000000000000000000000000000000000000006e42407c0601806018050000000000000000000000000000000000000000000006e00905806018060180601405014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000400802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000006dc04008020000000000000000000000000000000000000000000000000000000001b6010020080000000000000000000000000000000000000000000000000000001b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,7],0x10c000000000008418800000004314724b3400000c51ca30e3d0,0x130000000000000000000000000000000000000000000000000000000000000000004c1304c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c030000000000000000000000000000000000000000000000000000000000000000600c0300c0000000000000000000000000000000000000000000000000000000001b40300c0300c03c00000000000000000000000000000000000000000000000000006cc0c0300c0300f03c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068000000000000000000000000000000000000000000000000000000000000000001a014050000000000000000000000000000000000000000000000000000000000000a41a01405014000000000000000000000000000000000000000000000000000000016068050140501405000000000000000000000000000000000000000000000000000a4170140501405014080200000000000000000000000000000000000000000000002905c1a01405014050200802008000000000000000000000000000000000000000001818014050140501408020080200803000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003402008000000000000000000000000000000000000000000000000000000000001b2000000000000000000000000000000000000000000000000000000000000000001ac030000000000000000000000000000000000000000000000000000000000006c40300c000000000000000000000000000000000000000000000000000000000001b06bc030000000000000000000000000000000000000000000000000000000000006b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[13,8],0x8000000000004418800000000314724b3400000841c92ce390,0x1304c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000d42c0300c0000000000000000000000000000000000000000000000000000000001ad0600c0300c03000000000000000000000000000000000000000000000000000006b01e0300c0300c03c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025068050000000000000000000000000000000000000000000000000000000000006ac1a068050140000000000000000000000000000000000000000000000000000001aa0a41a0140501405000000000000000000000000000000000000000000000000006a42905c050140501405020000000000000000000000000000000000000000000001a805c1701405014050140802008000000000000000000000000000000000000000069c1705c0501405014050200802008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000006980d000000000000000000000000000000000000000000000000000000000000001a5034030000000000000000000000000000000000000000000000000000000000006900300c00000000000000000000000000000000000000000000000000000000068da20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,9],0x21070000000010c51ca34000004418828d3d1,0xd40c000000000000000000000000000000000000000000000000000000000000000350b00c0300000000000000000000000000000000000000000000000000000001a10780c0300c0300f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a000000000000000000000000000000000000000000000000000000000000000000941a01400000000000000000000000000000000000000000000000000000000000029068050140500000000000000000000000000000000000000000000000000000000a41a0140501405014000000000000000000000000000000000000000000000006801706805014050140502008000000000000000000000000000000000000000067d9e01817014050140501408020080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000000d034000000000000000000000000000000000000000000000000000000000000006740d0000000000000000000000000000000000000000000000000000000000000019c0340300000000000000000000000000000000000000000000000000000000019b6680200000000000000000000000000000000000000000000000000000000000066400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[13,10],0x10c600000000008418930000004314724c390,0x37000000000000000000000000000000000000000000000000000000000000000000dc2c030000000000000000000000000000000000000000000000000000000000060180300c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a068000000000000000000000000000000000000000000000000000000000000000941a014050000000000000000000000000000000000000000000000000000000000380680501405014000000000000000000000000000000000000000000000000002905c1a01405014050140800000000000000000000000000000000000000000019805c06014050140501405020080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065c000000000000000000000000000000000000000000000000000000000000000000d00800000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000000d034000000000000000000000000000000000000000000000000000000000000006580d0000000000000000000000000000000000000000000000000000000000006540300800000000000000000000000000000000000000000000000000000000000194000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[13,11],0x8400000000004418930000000214724b390,0x370b0000000000000000000000000000000000000000000000000000000000000000600c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000680000000000000000000000000000000000000000000000000000000000000064c1a068050000000000000000000000000000000000000000000000000000000000380941a0140501400000000000000000000000000000000000000000000000001920e01606805014050140500000000000000000000000000000000000000000019164017018050140501405014080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000063c0d0080000000000000000000000000000000000000000000000000000000000018e034020000000000000000000000000000000000000000000000000000000000006340d0080000000000000000000000000000000000000000000000000000000000018c0340200000000000000000000000000000000000000000000000000000000018b628000000000000000000000000000000000000000000000000000000000000006240000000000000000000000000000000000000,9⟩,
  ⟨[13,12],0x20000000000021482c00000010c620a350,0x300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006201a00000000000000000000000000000000000000000000000000000000000061c25068050140000000000000000000000000000000000000000000000000000619850941a01405014050000000000000000000000000000000000000000000006118305c06014050140501405020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000608020080000000000000000000000000000000000000000000000000000000000018100802000000000000000000000000000000000000000000000000000000000000600020080000000000000000000000000000000000000000000000000000000005fc030000000000000000000000000000000000000000000000000000000000000017e00000000000000000000000000000000000,10⟩,
  ⟨[13,13],0x11072800000000c520a30f,0x240000000000000000000000000000000000000000000000000000000000000017d0901a01400000000000000000000000000000000000000000000000000000017c5ec2406805014050000000000000000000000000000000000000000000000017a0580601805014050140501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e40400800000000000000000000000000000000000000000000000000000000000178008020000000000000000000000000000000000000000000000000000000001775d8020080000000000000000000000000000000000000000000000000000000005d5740080200000000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000000005cc00000000000000000000000000000000,11⟩,
  ⟨[14,7],0x8000000000004314700000000210620a3000000851c92cd390,0x2208800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c8000000000000000000000000000000000000000000000000000000000000000004e03c0f0000000000000000000000000000000000000000000000000000000000005c40f03c1204800000000000000000000000000000000000000000000000000000017003c0f0481204812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001405000000000000000000000000000000000000000000000000000000000000000200140802000000000000000000000000000000000000000000000000000000000005c0502008020080000000000000000000000000000000000000000000000000000035014080200802008030000000000000000000000000000000000000000000000000d41802008020080200c0300c0000000000000000000000000000000000000000000180140802008020080300c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000016f00c000000000000000000000000000000000000000000000000000000000000001ac030000000000000000000000000000000000000000000000000000000000000016e00c030000000000000000000000000000000000000000000000000000000000005b40300c0000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[14,8],0x214700000000210620a3000000841882cd390,0x1380f0000000000000000000000000000000000000000000000000000000000005b04e03c0f04800000000000000000000000000000000000000000000000000000016b0b40f03c120481200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a40500000000000000000000000000000000000000000000000000000000000000029080050200000000000000000000000000000000000000000000000000000000005a8200140802008000000000000000000000000000000000000000000000000000016905c050200802008020000000000000000000000000000000000000000000000005a0180140802008020080300c0000000000000000000000000000000000000000001670600502008020080200c0300c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016600800000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000000000340d0000000000000000000000000000000000000000000000000000000000005940d00c030000000000000000000000000000000000000000000000000000000001640000300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[14,9],0xc60000000000c51c930000004314828c34f,0x1680f03c00000000000000000000000000000000000000000000000000000000058c2d03c0f048120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058820014000000000000000000000000000000000000000000000000000000000000290a40502008000000000000000000000000000000000000000000000000000000058435014080200802000000000000000000000000000000000000000000000000001600680502008020080200c00000000000000000000000000000000000000000015f578180140802008020080300c03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000574000000000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000005700d0080000000000000000000000000000000000000000000000000000000000015b0340d0000000000000000000000000000000000000000000000000000000000005680300c03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,10],0x840000000000441882c000000214724b350,0x159138000000000000000000000000000000000000000000000000000000000000000b40f03c120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000dc20014080000000000000000000000000000000000000000000000000000000000370a40502008020000000000000000000000000000000000000000000000000000005c1a014080200802008000000000000000000000000000000000000000000000560180140502008020080200c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000055c0200800000000000000000000000000000000000000000000000000000000000156034020000000000000000000000000000000000000000000000000000000000005540d0080000000000000000000000000000000000000000000000000000000000015400c03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,11],0x30000000000031482c000000210624b350,0x1e03c0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000153080050000000000000000000000000000000000000000000000000000000000000dc200140802000000000000000000000000000000000000000000000000000005482906805020080200800000000000000000000000000000000000000000000054550060050140802008020080300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000000000100200800000000000000000000000000000000000000000000000000000000053c040340200000000000000000000000000000000000000000000000000000000014e0340d008000000000000000000000000000000000000000000000000000000000534000000000000000000000000000000000000000000000000000000000000005300000000000000000000000000000000000000,9⟩,
  ⟨[14,12],0x10000000000011072800000010c520a30d,0xf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000000380a40502000000000000000000000000000000000000000000000000000000014b0e01a01408020080000000000000000000000000000000000000000000000014a05c0501405020080200802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000100200800000000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000001490100200800000000000000000000000000000000000000000000000000000000052004008020000000000000000000000000000000000000000000000000000000001470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[14,13],0xc62400000000851ca30e,0x518380140000000000000000000000000000000000000000000000000000000005154406805020080000000000000000000000000000000000000000000000000050c170140501408020080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040080000000000000000000000000000000000000000000000000000000000014201002008000000000000000000000000000000000000000000000000000000000504040080200000000000000000000000000000000000000000000000000000005013f0100200800000000000000000000000000000000000000000000000000000013e008000000000000000000000000000000000000000000000000000000000000004f400000000000000000000000000000000,11⟩,
  ⟨[14,14],0x852000000000041882ce,0x13c0e00000000000000000000000000000000000000000000000000000000000013b4e81a01408000000000000000000000000000000000000000000000000000001705c050140502008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e40400802000000000000000000000000000000000000000000000000000000000138010020080000000000000000000000000000000000000000000000000000000004dc040080200000000000000000000000000000000000000000000000000000004d8020000000000000000000000000000000000000000000000000000000000004d534000000000000000000000000000000,12⟩,
  ⟨[15,6],0x8000000000004314700000004314724b3400000851c92cd390,0x360d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480000000000000000000000000000000000000000000000000000000000000000012048130000000000000000000000000000000000000000000000000000000000001641204c1304c0000000000000000000000000000000000000000000000000000001330481304c1306c1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000035020080000000000000000000000000000000000000000000000000000000000004c80802008030000000000000000000000000000000000000000000000000000000131060080200c0300c000000000000000000000000000000000000000000000000004c04d020080300c0300c03c0000000000000000000000000000000000000000000012f1341e0200c0300c0300f03c0f00000000000000000000000000000000000000004b81e078080300c0300c03c0f03c0f03c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000012d0080000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000004b00300c0200000000000000000000000000000000000000000000000000000000012b00c0000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[15,7],0x210600000000210620a3000000841882cc390,0x4812000000000000000000000000000000000000000000000000000000000000000120481304c0000000000000000000000000000000000000000000000000000000004a81204c1304c1b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d40800000000000000000000000000000000000000000000000000000000000000035020080200000000000000000000000000000000000000000000000000000000004a42c020080300c0000000000000000000000000000000000000000000000000000128080080200c0300c0300000000000000000000000000000000000000000000000049c4d020080300c0300c03c0f000000000000000000000000000000000000000000126078080200c0300c0300f03c0f03c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000049400000000000000000000000000000000000000000000000000000000000000001240000000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000048d2200c000000000000000000000000000000000000000000000000000000000000004840300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0xc60000000010c51c93000000441882cc3cf,0x1641204c000000000000000000000000000000000000000000000000000000000480120481304c1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c000000000000000000000000000000000000000000000000000000000000000000d408020000000000000000000000000000000000000000000000000000000000000200b0080200c000000000000000000000000000000000000000000000000000000047c20020080300c030000000000000000000000000000000000000000000000000011e078080200c0300c0300f00000000000000000000000000000000000000000011d4701e020080300c0300c03c0f03c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000011b034000000000000000000000000000000000000000000000000000000000000004680d0000000000000000000000000000000000000000000000000000000000004651800c0300000000000000000000000000000000000000000000000000000000000045c0300c00000000000000000000000000000000000000000000000000000000045915000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0x850000000000841882c000000210624c34e,0x59048000000000000000000000000000000000000000000000000000000000001140481204c1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001130b0000000000000000000000000000000000000000000000000000000000000000d42c02008000000000000000000000000000000000000000000000000000000000035080080200c030000000000000000000000000000000000000000000000000000006020020080300c0300c00000000000000000000000000000000000000000000044911020080200c0300c0300f03c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000034000000000000000000000000000000000000000000000000000000000000004400d00000000000000000000000000000000000000000000000000000000000043d0e00c03000000000000000000000000000000000000000000000000000000000000434000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0x30000000000031482c00000010c620a30d,0x1204813000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200b008000000000000000000000000000000000000000000000000000000000000148200200803000000000000000000000000000000000000000000000000000000d418080080200c0300c0000000000000000000000000000000000000000000004310b07808020080300c0300c03c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000010a0340000000000000000000000000000000000000000000000000000000000000000c03000000000000000000000000000000000000000000000000000000000000001090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0xc51c92cd,0x34020000000000000000000000000000000000000000000000000000000000000000d00800000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,12],0x8418828c,0x400800000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[15,13],0x8418828c,0x1080100000000000000000000000000000000000000000000000000000000000000041c040080000000000000000000000000000000000000000000000000000000000010600802000000000000000000000000000000000000000000000000000000000000414020080000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[15,14],0x314728d,0x40100200000000000000000000000000000000000000000000000000000000000001002008000000000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000300800000000000000000000000000000000000000000000000000000000000104000000000000000000000000000000,12⟩,
  ⟨[15,15],0x314724b,0x40080200000000000000000000000000000000000000000000000000000000000040c04008020000000000000000000000000000000000000000000000000000000001020100200800000000000000000000000000000000000000000000000000000000003402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13⟩,
  ⟨[16,6],0x314724b34f,0x800000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,7],0x210620a30e,0x30000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[16,8],0x10620a30e,0x20000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[16,9],0xc51c92cd,0x80000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000040300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[16,10],0xc51c92cd,0x80200000000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0x8418828c,0x200800000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0x418828c,0x10020080000000000000000000000000000000000000000000000000000000000000400802000000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[16,13],0x418828c,0x4040400802000000000000000000000000000000000000000000000000000000000100010020080000000000000000000000000000000000000000000000000000000003fc040080200000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[16,14],0x314724b,0xfe010020000000000000000000000000000000000000000000000000000000000003f404008020000000000000000000000000000000000000000000000000000000000fc0100200800000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[16,15],0x314724b,0xfb010020000000000000000000000000000000000000000000000000000000000003e8f9010020080000000000000000000000000000000000000000000000000000000f83dc0400802000000000000000000000000000000000000000000000000000000003402000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,13⟩,
  ⟨[16,16],0x10620b,0xf6010040080000000000000000000000000000000000000000000000000000000003d40401002008000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,14⟩,
  ⟨[17,5],0x314724b34f,0x800000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000300c020000000000000000000000000000000000000000000000000000000000000000100c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[17,6],0x10620a30e,0x30000000000000000000000000000000000000000000000000000000000000000000c02000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[17,7],0x10620a30e,0x30000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[17,8],0xc51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[17,9],0xc51c92cd,0x800000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000003400000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[17,10],0x418828c,0x8000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,11],0x418828c,0x3402000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000003402000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,9⟩,
  ⟨[17,12],0x418828c,0x3d004008000000000000000000000000000000000000000000000000000000000000f3008020000000000000000000000000000000000000000000000000000000000003c80200800000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000003c4000000000000000000000000000,10⟩,
  ⟨[17,13],0x314724b,0xf0010020000000000000000000000000000000000000000000000000000000000003bc02008000000000000000000000000000000000000000000000000000000000000ee0080200000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,11⟩,
  ⟨[17,14],0x10624c,0x4008020000000000000000000000000000000000000000000000000000000000000100200800000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000003b4000000000000000000000000000,12⟩,
  ⟨[17,15],0x10620a,0xec010020080000000000000000000000000000000000000000000000000000000003ac040080200000000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13⟩,
  ⟨[17,16],0x8520b,0x4008000000000000000000000000000000000000000000000000000000000000ea01002008000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000e90000000000000000000000000,14⟩,
  ⟨[17,17],0x451ca,0x10000000000000000000000000000000000000000000000000000000000000e839c040080200000000000000000000000000000000000000000000000000000003980400800000000000000000000000000000000000000000000000000000000000c0000000000000000000000,15⟩,
  ⟨[18,5],0x10620a30e,0x30000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[18,6],0x10620a30e,0x30000000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000100c0000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000,4⟩,
  ⟨[18,7],0xc51c92cd,0x3000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,5⟩,
  ⟨[18,8],0x51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,6⟩,
  ⟨[18,9],0x418828c,0x300000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,7⟩,
  ⟨[18,10],0x418828c,0x800000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[18,11],0x418828c,0x1002000000000000000000000000000000000000000000000000000000000000000040080000000000000000000000000000000000000000000000000000000000000003402000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,9⟩,
  ⟨[18,12],0x314724b,0x40080000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[18,13],0x10620a,0x4008000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,14],0x9,0x0,12⟩,
  ⟨[18,15],0x8,0x0,13⟩,
  ⟨[18,16],0x8,0x0,14⟩,
  ⟨[18,17],0x8,0x0,15⟩,
  ⟨[18,18],0x8,0x0,16⟩,
  ⟨[19,5],0x10620a30e,0x30000000000000000000000000000000000000000000000000000000000000000000c02000000000000000000000000000000000000000000000000000000000000000e500c000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,3⟩,
  ⟨[19,6],0x51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[19,7],0x51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000e4000000000000000000000000000000,5⟩,
  ⟨[19,8],0x418828c,0x30000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,6⟩,
  ⟨[19,9],0x418828c,0x800000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000,7⟩,
  ⟨[19,10],0xa,0x0,8⟩,
  ⟨[19,11],0x9,0x0,9⟩,
  ⟨[19,12],0x9,0x0,10⟩,
  ⟨[19,13],0x9,0x0,11⟩,
  ⟨[19,14],0x8,0x0,12⟩,
  ⟨[19,15],0x8,0x0,13⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,16],0x8,0x0,14⟩,
  ⟨[19,17],0x8,0x0,15⟩,
  ⟨[19,18],0x7,0x0,16⟩,
  ⟨[19,19],0x7,0x0,17⟩,
  ⟨[20,5],0x51c92cd,0x20000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000e300c000000000000000000000000000,3⟩,
  ⟨[20,6],0xb,0x0,4⟩,
  ⟨[20,7],0xa,0x0,5⟩,
  ⟨[20,8],0xa,0x0,6⟩,
  ⟨[20,9],0xa,0x0,7⟩,
  ⟨[20,10],0x9,0x0,8⟩,
  ⟨[20,11],0x9,0x0,9⟩,
  ⟨[20,12],0x9,0x0,10⟩,
  ⟨[20,13],0x8,0x0,11⟩,
  ⟨[20,14],0x8,0x0,12⟩,
  ⟨[20,15],0x8,0x0,13⟩,
  ⟨[20,16],0x8,0x0,14⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,17],0x7,0x0,15⟩,
  ⟨[20,18],0x7,0x0,16⟩,
  ⟨[20,19],0x7,0x0,17⟩,
  ⟨[20,20],0x6,0x0,18⟩,
  ⟨[21,5],0xb,0x0,3⟩,
  ⟨[21,6],0xa,0x0,4⟩,
  ⟨[21,7],0xa,0x0,5⟩,
  ⟨[21,8],0xa,0x0,6⟩,
  ⟨[21,9],0x9,0x0,7⟩,
  ⟨[21,10],0x9,0x0,8⟩,
  ⟨[21,11],0x9,0x0,9⟩,
  ⟨[21,12],0x8,0x0,10⟩,
  ⟨[21,13],0x8,0x0,11⟩,
  ⟨[21,14],0x8,0x0,12⟩,
  ⟨[21,15],0x8,0x0,13⟩,
  ⟨[21,16],0x7,0x0,14⟩]
def gateData9 : Array RowGate := #[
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
  ⟨[22,11],0x8,0x0,9⟩,
  ⟨[22,12],0x8,0x0,10⟩,
  ⟨[22,13],0x8,0x0,11⟩,
  ⟨[22,14],0x8,0x0,12⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,15],0x7,0x0,13⟩,
  ⟨[22,16],0x7,0x0,14⟩,
  ⟨[22,17],0x7,0x0,15⟩,
  ⟨[22,18],0x6,0x0,16⟩,
  ⟨[22,19],0x6,0x0,17⟩,
  ⟨[23,4],0xa,0x0,2⟩,
  ⟨[23,5],0xa,0x0,3⟩,
  ⟨[23,6],0xa,0x0,4⟩,
  ⟨[23,7],0x9,0x0,5⟩,
  ⟨[23,8],0x9,0x0,6⟩,
  ⟨[23,9],0x9,0x0,7⟩,
  ⟨[23,10],0x8,0x0,8⟩,
  ⟨[23,11],0x8,0x0,9⟩,
  ⟨[23,12],0x8,0x0,10⟩,
  ⟨[23,13],0x8,0x0,11⟩,
  ⟨[23,14],0x7,0x0,12⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,15],0x7,0x0,13⟩,
  ⟨[23,16],0x7,0x0,14⟩,
  ⟨[24,4],0xa,0x0,2⟩,
  ⟨[24,5],0xa,0x0,3⟩,
  ⟨[24,6],0x9,0x0,4⟩,
  ⟨[24,7],0x9,0x0,5⟩,
  ⟨[24,8],0x9,0x0,6⟩,
  ⟨[24,9],0x8,0x0,7⟩,
  ⟨[24,10],0x8,0x0,8⟩,
  ⟨[24,11],0x8,0x0,9⟩,
  ⟨[24,12],0x8,0x0,10⟩,
  ⟨[24,13],0x7,0x0,11⟩,
  ⟨[25,4],0xa,0x0,2⟩,
  ⟨[25,5],0x9,0x0,3⟩,
  ⟨[25,6],0x9,0x0,4⟩,
  ⟨[25,7],0x9,0x0,5⟩]
def gateData12 : Array RowGate := #[
  ⟨[25,8],0x8,0x0,6⟩,
  ⟨[25,9],0x8,0x0,7⟩,
  ⟨[25,10],0x8,0x0,8⟩,
  ⟨[26,4],0x9,0x0,2⟩,
  ⟨[26,5],0x9,0x0,3⟩,
  ⟨[26,6],0x9,0x0,4⟩,
  ⟨[26,7],0x8,0x0,5⟩,
  ⟨[27,4],0x9,0x0,2⟩,
  ⟨[10,10,9],0x841c930e,0x401000000000000000000000000000000000000000000000000000000000000000010020080200000000000000000000000000000000000000000000000000000003880200802008000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000000e10340000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000,27⟩,
  ⟨[10,10,10],0x441882cd,0x100000000000000000000000000000000000000000000000000000000000000001004008040000000000000000000000000000000000000000000000000000000000df008020080200800000000000000000000000000000000000000000000000000000100200802000000000000000000000000000000000000000000000000000000037802000000000000000000000000000000000000000000000000000000000000000dd000000000000000000000000000000,28⟩,
  ⟨[11,10,9],0x841892cc,0xdc0100000000000000000000000000000000000000000000000000000000000000036c04008020000000000000000000000000000000000000000000000000000000000da010020080200000000000000000000000000000000000000000000000000000d9008020000200000000000000000000000000000000000000000000000000000000340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[11,10,10],0x4314828d,0x10000000000000000000000000000000000000000000000000000000000000000000401004000000000000000000000000000000000000000000000000000000000000010040100200800000000000000000000000000000000000000000000000000000100200802008000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000d8000000000000000000000000000000,28⟩,
  ⟨[11,11,8],0x841892cc,0xd7010000000000000000000000000000000000000000000000000000000000000003580400802000000000000000000000000000000000000000000000000000000000004010020080200000000000000000000000000000000000000000000000000000d5008020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[11,11,9],0x4318828d,0x10000000000000000000000000000000000000000000000000000000000000000000401002000000000000000000000000000000000000000000000000000000000004010040100200800000000000000000000000000000000000000000000000000000080200800000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000d4000000000000000000000000000000,30⟩,
  ⟨[11,11,10],0x314728c,0x4010040000000000000000000000000000000000000000000000000000000000000100401004010000000000000000000000000000000000000000000000000000000004008020080000000000000000000000000000000000000000000000000000000d300800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[11,11,11],0x210724c,0x3480400000000000000000000000000000000000000000000000000000000000000004010040100000000000000000000000000000000000000000000000000000000d1010020340200000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,32⟩]
def gateData13 : Array RowGate := #[
  ⟨[12,10,9],0x4318828d,0x100000000000000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000000d001002008020000000000000000000000000000000000000000000000000000000010020080200000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,27⟩,
  ⟨[12,10,10],0x314728c,0x40100400000000000000000000000000000000000000000000000000000000000033c0401002008000000000000000000000000000000000000000000000000000000004008020080000000000000000000000000000000000000000000000000000000ce00c02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[12,11,8],0x4418928c,0x10000000000000000000000000000000000000000000000000000000000000003340400802000000000000000000000000000000000000000000000000000000000004010020080200000000000000000000000000000000000000000000000000000cc010020080000000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[12,11,9],0x314828c,0xcb010020000000000000000000000000000000000000000000000000000000000000100401002008000000000000000000000000000000000000000000000000000032804008020000000000000000000000000000000000000000000000000000000000c900802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[12,11,10],0x214724c,0x100400000000000000000000000000000000000000000000000000000000000032004010040100000000000000000000000000000000000000000000000000000000c70100200800000000000000000000000000000000000000000000000000000000031802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[12,11,11],0x110620b,0xc50000000000000000000000000000000000000000000000000000000000000006a010040100000000000000000000000000000000000000000000000000000000003100403402000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[12,12,8],0x4318828d,0x100000000000000000000000000000000000000000000000000000000000000000004010020000000000000000000000000000000000000000000000000000000000c30100400802008000000000000000000000000000000000000000000000000000030802008020000000000000000000000000000000000000000000000000000000000c100800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[12,12,9],0x214724c,0x100400000000000000000000000000000000000000000000000000000000000030004010040080000000000000000000000000000000000000000000000000000000bf0100200800000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[12,12,10],0x110620b,0x40000000000000000000000000000000000000000000000000000000000000006a010040100000000000000000000000000000000000000000000000000000000002f80d00802000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[12,12,11],0xc520a,0x2f404010000000000000000000000000000000000000000000000000000000000000bc0100d00800000000000000000000000000000000000000000000000000000000200c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[12,12,12],0x8520a,0xbb010000000000000000000000000000000000000000000000000000000000000ba2e4040100200000000000000000000000000000000000000000000000000000040340300c00000000000000000000000000000000000000000000000000000000000c0000000000000000000000,37⟩,
  ⟨[13,10,9],0x4314828d,0x1a400000000000000000000000000000000000000000000000000000000000000000b8010020000000000000000000000000000000000000000000000000000000000002dc040080200800000000000000000000000000000000000000000000000000002d8020340200000000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000000b52d0000000000000000000000000000,27⟩,
  ⟨[13,10,10],0x210624a,0x100400000000000000000000000000000000000000000000000000000000000000004010040080000000000000000000000000000000000000000000000000000000000080d00800000000000000000000000000000000000000000000000000000000000c02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[13,11,8],0x4314828d,0x1a400000000000000000000000000000000000000000000000000000000000000000b301002000000000000000000000000000000000000000000000000000000000000010040080200800000000000000000000000000000000000000000000000000002c8020080000000000000000000000000000000000000000000000000000000000000d000000000000000000000000000000000000000000000000000000000000000b1000000000000000000000000000000,29⟩,
  ⟨[13,11,9],0x214724a,0x100400000000000000000000000000000000000000000000000000000000000001004010040080000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[13,11,10],0x210620a,0x100400000000000000000000000000000000000000000000000000000000000000004010040100000000000000000000000000000000000000000000000000000000000100203400000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩]
def gateData14 : Array RowGate := #[
  ⟨[13,11,11],0xc51ca,0x1004010000000000000000000000000000000000000000000000000000000000000040100d0000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000,32⟩,
  ⟨[13,12,8],0x214724a,0x100400000000000000000000000000000000000000000000000000000000000001004010020080000000000000000000000000000000000000000000000000000000020080200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[13,12,9],0x210620a,0x100400000000000000000000000000000000000000000000000000000000000000004010040100000000000000000000000000000000000000000000000000000000000100203400000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[13,12,10],0xc51ca,0x100401000000000000000000000000000000000000000000000000000000000000004008020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000,35⟩,
  ⟨[13,12,11],0xc51c9,0x2c004010000000000000000000000000000000000000000000000000000000000000af01004008000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[13,12,12],0x841ca,0xae2b4000000000000000000000000000000000000000000000000000000000000002b0ab0100400000000000000000000000000000000000000000000000000000000100d00c0000000000000000000000000000000000000000000000000000000001a00300000000000000000000,37⟩,
  ⟨[13,13,7],0x214724a,0x100400000000000000000000000000000000000000000000000000000000000001004010020080000000000000000000000000000000000000000000000000000000040080200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[13,13,8],0x210620a,0x100400000000000000000000000000000000000000000000000000000000000000004010040080000000000000000000000000000000000000000000000000000000000080200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[13,13,9],0xc51ca,0x10040100000000000000000000000000000000000000000000000000000000000000400802000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[13,13,10],0x441ca,0x100000000000000000000000000000000000000000000000000000000000000001002008000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000002a80000000000000000000000,41⟩,
  ⟨[13,13,11],0x841ca,0xa9010000000000000000000000000000000000000000000000000000000000000002a004008020000000000000000000000000000000000000000000000000000000034030080000000000000000000000000000000000000000000000000000000000000300000000000000000000,42⟩,
  ⟨[13,13,12],0x3189,0xa72980400000000000000000000000000000000000000000000000000000000000300c0200000000000000000000000000000000000000000000000000000000000300c00000000000000000,43⟩,
  ⟨[13,13,13],0x3189,0xa5290a300000000000000000000000000000000000000000000000000000000000d00c0300000000000000000000000000000000000000000000000000000000006800003000000000000000,44⟩,
  ⟨[14,10,9],0x210620a,0x100200000000000000000000000000000000000000000000000000000000000000004008020080000000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[14,10,10],0x210620a,0x1004000000000000000000000000000000000000000000000000000000000000000a2010040080000000000000000000000000000000000000000000000000000000000100d00800000000000000000000000000000000000000000000000000000000000003008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[14,11,8],0x210620a,0x100200000000000000000000000000000000000000000000000000000000000000004008020080000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩]
def gateData15 : Array RowGate := #[
  ⟨[14,11,9],0x10620b,0x401004008000000000000000000000000000000000000000000000000000000000010020080000000000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[14,11,10],0xc51c9,0x10040100000000000000000000000000000000000000000000000000000000000000d03402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[14,11,11],0xc51c9,0x28404010000000000000000000000000000000000000000000000000000000000000a00100d008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[14,12,8],0x210620a,0x100400000000000000000000000000000000000000000000000000000000000000004010020080000000000000000000000000000000000000000000000000000000000100200800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[14,12,9],0xc51c9,0x10040100000000000000000000000000000000000000000000000000000000000000d03402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[14,12,10],0xc51c9,0x19c040100000000000000000000000000000000000000000000000000000000000009f03402008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[14,12,11],0x441ca,0x1000000000000000000000000000000000000000000000000000000000000000010040080200000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000c0000000000000000000000,36⟩,
  ⟨[14,12,12],0x4189,0x2789d0100400000000000000000000000000000000000000000000000000000000000d00c0000000000000000000000000000000000000000000000000000000000000300000000000000000000,37⟩,
  ⟨[14,13,7],0x210620a,0x100400000000000000000000000000000000000000000000000000000000000000004010020080000000000000000000000000000000000000000000000000000000000100200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[14,13,8],0xc51c9,0x10040080000000000000000000000000000000000000000000000000000000000000d00800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[14,13,9],0xc51c9,0x19c040100000000000000000000000000000000000000000000000000000000000000403402008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[14,13,10],0x441ca,0x10000000000000000000000000000000000000000000000000000000000000000100d008000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000002700000000000000000000000,41⟩,
  ⟨[14,13,11],0x84189,0x660100000000000000000000000000000000000000000000000000000000000000026c04010020000000000000000000000000000000000000000000000000000000000030080000000000000000000000000000000000000000000000000000000000000300000000000000000000,42⟩,
  ⟨[14,13,12],0x3189,0x9a2640400000000000000000000000000000000000000000000000000000000000d00c0200000000000000000000000000000000000000000000000000000000000300c00000000000000000,43⟩,
  ⟨[14,13,13],0x3147,0x65190980000000000000000000000000000000000000000000000000000000000000340300000000000000000000000000000000000000000000000000000000000000003000000000000000,44⟩,
  ⟨[14,14,7],0xc51c9,0x10040080000000000000000000000000000000000000000000000000000000000000400802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩]
def gateData16 : Array RowGate := #[
  ⟨[14,14,8],0xc51c9,0x10040100000000000000000000000000000000000000000000000000000000000000403402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[14,14,9],0xc51c9,0x25c04010000000000000000000000000000000000000000000000000000000000000040100d008000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[14,14,10],0x84189,0x6601000000000000000000000000000000000000000000000000000000000000000258040100200000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000000000300000000000000000000,48⟩,
  ⟨[14,14,11],0x4189,0x254940100400000000000000000000000000000000000000000000000000000000000d00c0000000000000000000000000000000000000000000000000000000000000300000000000000000000,49⟩,
  ⟨[14,14,12],0x3147,0x65190930000000000000000000000000000000000000000000000000000000000000340300000000000000000000000000000000000000000000000000000000000000000000000000000000,50⟩,
  ⟨[14,14,13],0x3147,0x92244900000000000000000000000000000000000000000000000000000000000000100300800000000000000000000000000000000000000000000000000000000000003000000000000000,51⟩,
  ⟨[14,14,14],0x1107,0x8f0000000000000000000000000000000000000000000000000000000000000000d00c0000000000000000000000000000000000000000000000000000000000000300c000000000000,52⟩,
  ⟨[15,10,9],0x10620a,0x8e010020080000000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[15,10,10],0xc51c9,0x10040100000000000000000000000000000000000000000000000000000000000000d00800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[15,11,8],0x10620a,0x4010020080000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[15,11,9],0xc51c9,0x10040100000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[15,11,10],0xc51c9,0x10040100000000000000000000000000000000000000000000000000000000000000403402000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[15,11,11],0x441ca,0x1000000000000000000000000000000000000000000000000000000000000000010040080000000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000c0300000000000000000000,32⟩,
  ⟨[15,12,8],0xc51c9,0x10040080000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[15,12,9],0xc51c9,0x10040100000000000000000000000000000000000000000000000000000000000000403402000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[15,12,10],0x441ca,0x100000000000000000000000000000000000000000000000000000000000000001002008000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000002340300000000000000000000,35⟩]
def gateData17 : Array RowGate := #[
  ⟨[15,12,11],0x4189,0x23004008020000000000000000000000000000000000000000000000000000000000030080000000000000000000000000000000000000000000000000000000000000000c00000000000000000,36⟩,
  ⟨[15,12,12],0x2148,0x22c0400000000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[15,13,7],0xc51c9,0x10040080000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[15,13,8],0xc51c9,0x10040100000000000000000000000000000000000000000000000000000000000000400800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[15,13,9],0x441ca,0x100000000000000000000000000000000000000000000000000000000000000001002008000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000000300000000000000000000,40⟩,
  ⟨[15,13,10],0x4189,0x100d008000000000000000000000000000000000000000000000000000000000000030080000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[15,13,11],0x4188,0x228890100200000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[15,13,12],0x3147,0x8821c0400000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[15,13,13],0x6,0x0,44⟩,
  ⟨[15,14,7],0xc51c9,0x10040100000000000000000000000000000000000000000000000000000000000000400802000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[15,14,8],0xc51c9,0x10040100000000000000000000000000000000000000000000000000000000000000401002000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[15,14,9],0x4189,0x100d008000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[15,14,10],0x4188,0x218850100200000000000000000000000000000000000000000000000000000000000d00c0000000000000000000000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[15,14,11],0x3147,0x840100400000000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[15,14,12],0x6,0x0,50⟩,
  ⟨[15,14,13],0x6,0x0,51⟩]
def gateData18 : Array RowGate := #[
  ⟨[15,14,14],0x6,0xc000000000000,52⟩,
  ⟨[15,15,6],0xc51c9,0x10040100000000000000000000000000000000000000000000000000000000000000400802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[15,15,7],0xc51c9,0x20c040100000000000000000000000000000000000000000000000000000000000008201002008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[15,15,8],0xc51c9,0x204800100000000000000000000000000000000000000000000000000000000000007f0100d008000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[15,15,9],0x4188,0x1f8040340200000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000000000000000000000000000000,56⟩,
  ⟨[15,15,10],0x3147,0x7d0100400000000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000,57⟩,
  ⟨[15,15,11],0x6,0x0,58⟩,
  ⟨[15,15,12],0x6,0x0,59⟩,
  ⟨[15,15,13],0x6,0x0,60⟩,
  ⟨[15,15,14],0x5,0x0,61⟩,
  ⟨[15,15,15],0x5,0x0,62⟩,
  ⟨[16,10,9],0xc51c9,0x10020080000000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[16,10,10],0xc51c9,0x1f0040100000000000000000000000000000000000000000000000000000000000000d03402000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[16,11,8],0xc51c9,0x10020080000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[16,11,9],0xc51c9,0x1ec040100000000000000000000000000000000000000000000000000000000000000d00802000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[16,11,10],0xc51c9,0x18c621e80000000000000000000000000000000000000000000000000000000000007903402008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩]
def gateData19 : Array RowGate := #[
  ⟨[16,11,11],0x7,0x0,32⟩,
  ⟨[16,12,8],0xc51c9,0x10040080000000000000000000000000000000000000000000000000000000000000d00800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[16,12,9],0xc51c9,0x18c620100000000000000000000000000000000000000000000000000000000000007803402000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[16,12,10],0x7,0x0,35⟩,
  ⟨[16,12,11],0x7,0x0,36⟩,
  ⟨[16,12,12],0x6,0x0,37⟩,
  ⟨[16,13,7],0xc51c9,0x10040080000000000000000000000000000000000000000000000000000000000000400802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[16,13,8],0xc51c9,0x1dc040100000000000000000000000000000000000000000000000000000000000000403400000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[16,13,9],0x7,0x0,40⟩,
  ⟨[16,13,10],0x7,0x0,41⟩,
  ⟨[16,13,11],0x6,0x0,42⟩,
  ⟨[16,13,12],0x6,0x0,43⟩,
  ⟨[16,13,13],0x6,0x0,44⟩,
  ⟨[16,14,7],0xc51c9,0x1d8040100000000000000000000000000000000000000000000000000000000000007501002008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[16,14,8],0x7,0x0,46⟩,
  ⟨[16,14,9],0x7,0x0,47⟩]
def gateData20 : Array RowGate := #[
  ⟨[16,14,10],0x6,0x0,48⟩,
  ⟨[16,14,11],0x6,0x0,49⟩,
  ⟨[16,14,12],0x6,0x0,50⟩,
  ⟨[16,14,13],0x6,0x0,51⟩,
  ⟨[16,14,14],0x5,0x0,52⟩,
  ⟨[16,15,6],0xc51c9,0x1d0040100000000000000000000000000000000000000000000000000000000000007301002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[16,15,7],0x7,0x0,54⟩,
  ⟨[16,15,8],0x7,0x0,55⟩,
  ⟨[16,15,9],0x6,0x0,56⟩,
  ⟨[16,15,10],0x6,0x0,57⟩,
  ⟨[16,15,11],0x6,0x0,58⟩,
  ⟨[16,15,12],0x6,0x0,59⟩,
  ⟨[16,15,13],0x5,0x0,60⟩,
  ⟨[16,15,14],0x5,0x0,61⟩,
  ⟨[16,15,15],0x5,0x0,62⟩,
  ⟨[16,16,6],0x7,0x0,63⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,16,7],0x7,0x0,64⟩,
  ⟨[16,16,8],0x6,0x0,65⟩,
  ⟨[16,16,9],0x6,0x0,66⟩,
  ⟨[16,16,10],0x6,0x0,67⟩,
  ⟨[16,16,11],0x6,0x0,68⟩,
  ⟨[16,16,12],0x5,0x0,69⟩,
  ⟨[16,16,13],0x5,0x0,70⟩,
  ⟨[16,16,14],0x5,0x0,71⟩,
  ⟨[16,16,15],0x5,0x0,72⟩,
  ⟨[16,16,16],0x5,0x30000000000,73⟩,
  ⟨[17,10,9],0x8,0x0,27⟩,
  ⟨[17,10,10],0x7,0x0,28⟩,
  ⟨[17,11,8],0x8,0x0,29⟩,
  ⟨[17,11,9],0x7,0x0,30⟩,
  ⟨[17,11,10],0x7,0x0,31⟩,
  ⟨[17,11,11],0x7,0x0,32⟩]
def gateData22 : Array RowGate := #[
  ⟨[17,12,8],0x7,0x0,33⟩,
  ⟨[17,12,9],0x7,0x0,34⟩,
  ⟨[17,12,10],0x7,0x0,35⟩,
  ⟨[17,12,11],0x6,0x0,36⟩,
  ⟨[17,12,12],0x6,0x0,37⟩,
  ⟨[17,13,7],0x7,0x0,38⟩,
  ⟨[17,13,8],0x7,0x0,39⟩,
  ⟨[17,13,9],0x7,0x0,40⟩,
  ⟨[17,13,10],0x6,0x0,41⟩,
  ⟨[17,13,11],0x6,0x0,42⟩,
  ⟨[17,13,12],0x6,0x0,43⟩,
  ⟨[17,13,13],0x6,0x0,44⟩,
  ⟨[17,14,7],0x7,0x0,45⟩,
  ⟨[17,14,8],0x7,0x0,46⟩,
  ⟨[17,14,9],0x6,0x0,47⟩,
  ⟨[17,14,10],0x6,0x0,48⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,14,11],0x6,0x0,49⟩,
  ⟨[17,14,12],0x6,0x0,50⟩,
  ⟨[17,14,13],0x5,0x0,51⟩,
  ⟨[17,14,14],0x5,0x0,52⟩,
  ⟨[17,15,6],0x7,0x0,53⟩,
  ⟨[17,15,7],0x7,0x0,54⟩,
  ⟨[17,15,8],0x6,0x0,55⟩,
  ⟨[17,15,9],0x6,0x0,56⟩,
  ⟨[17,15,10],0x6,0x0,57⟩,
  ⟨[17,15,11],0x6,0x0,58⟩,
  ⟨[17,15,12],0x5,0x0,59⟩,
  ⟨[17,15,13],0x5,0x0,60⟩,
  ⟨[17,15,14],0x5,0x30000000000,61⟩,
  ⟨[17,15,15],0x5,0x0,62⟩,
  ⟨[17,16,6],0x7,0x0,63⟩,
  ⟨[17,16,7],0x6,0x0,64⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,16,8],0x6,0x0,65⟩,
  ⟨[17,16,9],0x6,0x0,66⟩,
  ⟨[17,16,10],0x6,0x0,67⟩,
  ⟨[17,16,11],0x5,0x0,68⟩,
  ⟨[17,16,12],0x5,0x0,69⟩,
  ⟨[17,16,13],0x5,0x0,70⟩,
  ⟨[17,16,14],0x5,0x0,71⟩,
  ⟨[17,16,15],0x5,0x0,72⟩,
  ⟨[17,16,16],0x4,0x0,73⟩,
  ⟨[17,17,5],0x7,0x0,74⟩,
  ⟨[17,17,6],0x6,0x0,75⟩,
  ⟨[17,17,7],0x6,0x0,76⟩,
  ⟨[17,17,8],0x6,0x0,77⟩,
  ⟨[17,17,9],0x6,0x0,78⟩,
  ⟨[17,17,10],0x5,0x0,79⟩,
  ⟨[17,17,11],0x5,0x0,80⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,17,12],0x5,0x0,81⟩,
  ⟨[17,17,13],0x5,0x0,82⟩,
  ⟨[17,17,14],0x5,0x30000000000,83⟩,
  ⟨[17,17,15],0x4,0x0,84⟩,
  ⟨[17,17,16],0x4,0xc0000000,85⟩,
  ⟨[17,17,17],0x4,0xc0000000,86⟩,
  ⟨[18,10,9],0x7,0x0,27⟩,
  ⟨[18,10,10],0x7,0x0,28⟩,
  ⟨[18,11,8],0x7,0x0,29⟩,
  ⟨[18,11,9],0x7,0x0,30⟩,
  ⟨[18,11,10],0x7,0x0,31⟩,
  ⟨[18,11,11],0x6,0x0,32⟩,
  ⟨[18,12,8],0x7,0x0,33⟩,
  ⟨[18,12,9],0x7,0x0,34⟩,
  ⟨[18,12,10],0x6,0x0,35⟩,
  ⟨[18,12,11],0x6,0x0,36⟩]
def gateData26 : Array RowGate := #[
  ⟨[18,12,12],0x6,0x0,37⟩,
  ⟨[18,13,7],0x7,0x0,38⟩,
  ⟨[18,13,8],0x7,0x0,39⟩,
  ⟨[18,13,9],0x6,0x0,40⟩,
  ⟨[18,13,10],0x6,0x0,41⟩,
  ⟨[18,13,11],0x6,0x0,42⟩,
  ⟨[18,13,12],0x6,0x0,43⟩,
  ⟨[18,13,13],0x5,0x0,44⟩,
  ⟨[18,14,7],0x7,0x0,45⟩,
  ⟨[18,14,8],0x6,0x0,46⟩,
  ⟨[18,14,9],0x6,0x0,47⟩,
  ⟨[18,14,10],0x6,0x0,48⟩,
  ⟨[18,14,11],0x6,0x0,49⟩,
  ⟨[18,14,12],0x5,0x0,50⟩,
  ⟨[18,14,13],0x5,0x0,51⟩,
  ⟨[18,14,14],0x5,0x0,52⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,15,6],0x7,0x0,53⟩,
  ⟨[18,15,7],0x6,0x0,54⟩,
  ⟨[18,15,8],0x6,0x0,55⟩,
  ⟨[18,15,9],0x6,0x0,56⟩,
  ⟨[18,15,10],0x6,0x0,57⟩,
  ⟨[18,15,11],0x5,0x0,58⟩,
  ⟨[18,15,12],0x5,0x0,59⟩,
  ⟨[18,15,13],0x5,0x0,60⟩,
  ⟨[18,15,14],0x5,0x30000000000,61⟩,
  ⟨[18,15,15],0x5,0x0,62⟩,
  ⟨[18,16,6],0x6,0x0,63⟩,
  ⟨[18,16,7],0x6,0x0,64⟩,
  ⟨[18,16,8],0x6,0x0,65⟩,
  ⟨[18,16,9],0x6,0x0,66⟩,
  ⟨[18,16,10],0x5,0x0,67⟩,
  ⟨[18,16,11],0x5,0x0,68⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,16,12],0x5,0x0,69⟩,
  ⟨[18,16,13],0x5,0x0,70⟩,
  ⟨[18,16,14],0x5,0x0,71⟩,
  ⟨[18,16,15],0x4,0x0,72⟩,
  ⟨[18,17,5],0x6,0x0,74⟩,
  ⟨[18,17,6],0x6,0x0,75⟩,
  ⟨[18,17,7],0x6,0x0,76⟩,
  ⟨[18,17,8],0x6,0x0,77⟩,
  ⟨[18,17,9],0x5,0x0,78⟩,
  ⟨[18,17,10],0x5,0x0,79⟩,
  ⟨[18,17,11],0x5,0x0,80⟩,
  ⟨[18,17,12],0x5,0x0,81⟩,
  ⟨[18,17,13],0x5,0x0,82⟩,
  ⟨[18,17,14],0x4,0x0,83⟩,
  ⟨[18,18,5],0x6,0x0,87⟩,
  ⟨[18,18,6],0x6,0x0,88⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,18,7],0x6,0x0,89⟩,
  ⟨[18,18,8],0x5,0x0,90⟩,
  ⟨[18,18,9],0x5,0x0,91⟩,
  ⟨[18,18,10],0x5,0x0,92⟩,
  ⟨[18,18,11],0x5,0x0,93⟩,
  ⟨[18,18,12],0x5,0x0,94⟩,
  ⟨[18,18,13],0x4,0x0,95⟩,
  ⟨[19,10,9],0x7,0x0,27⟩,
  ⟨[19,10,10],0x7,0x0,28⟩,
  ⟨[19,11,8],0x7,0x0,29⟩,
  ⟨[19,11,9],0x7,0x0,30⟩,
  ⟨[19,11,10],0x6,0x0,31⟩,
  ⟨[19,11,11],0x6,0x0,32⟩,
  ⟨[19,12,8],0x7,0x0,33⟩,
  ⟨[19,12,9],0x6,0x0,34⟩,
  ⟨[19,12,10],0x6,0x0,35⟩]
def gateData30 : Array RowGate := #[
  ⟨[19,12,11],0x6,0x0,36⟩,
  ⟨[19,12,12],0x6,0x0,37⟩,
  ⟨[19,13,7],0x7,0x0,38⟩,
  ⟨[19,13,8],0x6,0x0,39⟩,
  ⟨[19,13,9],0x6,0x0,40⟩,
  ⟨[19,13,10],0x6,0x0,41⟩,
  ⟨[19,13,11],0x6,0x0,42⟩,
  ⟨[19,13,12],0x5,0x0,43⟩,
  ⟨[19,13,13],0x5,0x0,44⟩,
  ⟨[19,14,7],0x6,0x0,45⟩,
  ⟨[19,14,8],0x6,0x0,46⟩,
  ⟨[19,14,9],0x6,0x0,47⟩,
  ⟨[19,14,10],0x6,0x0,48⟩,
  ⟨[19,14,11],0x5,0x0,49⟩,
  ⟨[19,14,12],0x5,0x0,50⟩,
  ⟨[19,14,13],0x5,0x0,51⟩]
def gateData31 : Array RowGate := #[
  ⟨[19,14,14],0x5,0x0,52⟩,
  ⟨[19,15,6],0x6,0x0,53⟩,
  ⟨[19,15,7],0x6,0x0,54⟩,
  ⟨[19,15,8],0x6,0x0,55⟩,
  ⟨[19,15,9],0x6,0x0,56⟩,
  ⟨[19,15,10],0x5,0x0,57⟩,
  ⟨[19,15,11],0x5,0x0,58⟩,
  ⟨[19,15,12],0x5,0x0,59⟩,
  ⟨[19,15,13],0x5,0x0,60⟩,
  ⟨[19,16,6],0x6,0x0,63⟩,
  ⟨[19,16,7],0x6,0x0,64⟩,
  ⟨[19,16,8],0x6,0x0,65⟩,
  ⟨[19,16,9],0x5,0x0,66⟩,
  ⟨[19,16,10],0x5,0x0,67⟩,
  ⟨[19,16,11],0x5,0x0,68⟩,
  ⟨[19,16,12],0x5,0x0,69⟩]
def gateData32 : Array RowGate := #[
  ⟨[19,17,5],0x6,0x0,74⟩,
  ⟨[19,17,6],0x6,0x0,75⟩,
  ⟨[19,17,7],0x6,0x0,76⟩,
  ⟨[19,17,8],0x5,0x0,77⟩,
  ⟨[19,17,9],0x5,0x0,78⟩,
  ⟨[19,17,10],0x5,0x0,79⟩,
  ⟨[19,17,11],0x5,0x0,80⟩,
  ⟨[19,18,5],0x6,0x0,87⟩,
  ⟨[19,18,6],0x6,0x0,88⟩,
  ⟨[19,18,7],0x5,0x0,89⟩,
  ⟨[19,18,8],0x5,0x0,90⟩,
  ⟨[19,18,9],0x5,0x0,91⟩,
  ⟨[19,18,10],0x5,0x0,92⟩,
  ⟨[19,19,5],0x6,0x0,101⟩,
  ⟨[19,19,6],0x5,0x0,102⟩,
  ⟨[19,19,7],0x5,0x0,103⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,19,8],0x5,0x0,104⟩,
  ⟨[19,19,9],0x5,0x0,105⟩,
  ⟨[20,10,9],0x7,0x0,27⟩,
  ⟨[20,10,10],0x6,0x0,28⟩,
  ⟨[20,11,8],0x7,0x0,29⟩,
  ⟨[20,11,9],0x6,0x0,30⟩,
  ⟨[20,11,10],0x6,0x0,31⟩,
  ⟨[20,11,11],0x6,0x0,32⟩,
  ⟨[20,12,8],0x6,0x0,33⟩,
  ⟨[20,12,9],0x6,0x0,34⟩,
  ⟨[20,12,10],0x6,0x0,35⟩,
  ⟨[20,12,11],0x6,0x0,36⟩,
  ⟨[20,12,12],0x5,0x0,37⟩,
  ⟨[20,13,7],0x6,0x0,38⟩,
  ⟨[20,13,8],0x6,0x0,39⟩,
  ⟨[20,13,9],0x6,0x0,40⟩]
def gateData34 : Array RowGate := #[
  ⟨[20,13,10],0x6,0x0,41⟩,
  ⟨[20,13,11],0x5,0x0,42⟩,
  ⟨[20,13,12],0x5,0x0,43⟩,
  ⟨[20,14,7],0x6,0x0,45⟩,
  ⟨[20,14,8],0x6,0x0,46⟩,
  ⟨[20,14,9],0x6,0x0,47⟩,
  ⟨[20,14,10],0x5,0x0,48⟩,
  ⟨[20,14,11],0x5,0x0,49⟩,
  ⟨[20,15,6],0x6,0x0,53⟩,
  ⟨[20,15,7],0x6,0x0,54⟩,
  ⟨[20,15,8],0x6,0x0,55⟩,
  ⟨[20,15,9],0x5,0x0,56⟩,
  ⟨[20,15,10],0x5,0x0,57⟩,
  ⟨[20,16,6],0x6,0x0,63⟩,
  ⟨[20,16,7],0x6,0x0,64⟩,
  ⟨[20,16,8],0x5,0x0,65⟩]
def gateData35 : Array RowGate := #[
  ⟨[20,16,9],0x5,0x0,66⟩,
  ⟨[20,17,5],0x6,0x0,74⟩,
  ⟨[20,17,6],0x6,0x0,75⟩,
  ⟨[20,17,7],0x5,0x0,76⟩,
  ⟨[20,17,8],0x5,0x0,77⟩,
  ⟨[20,18,5],0x6,0x0,87⟩,
  ⟨[20,18,6],0x5,0x0,88⟩,
  ⟨[20,18,7],0x5,0x0,89⟩,
  ⟨[20,19,5],0x5,0x0,101⟩,
  ⟨[20,19,6],0x5,0x0,102⟩,
  ⟨[20,20,5],0x5,0x0,116⟩,
  ⟨[21,10,9],0x6,0x0,27⟩,
  ⟨[21,10,10],0x6,0x0,28⟩,
  ⟨[21,11,8],0x6,0x0,29⟩,
  ⟨[21,11,9],0x6,0x0,30⟩,
  ⟨[21,11,10],0x6,0x0,31⟩]
def gateData36 : Array RowGate := #[
  ⟨[21,11,11],0x6,0x0,32⟩,
  ⟨[21,12,8],0x6,0x0,33⟩,
  ⟨[21,12,9],0x6,0x0,34⟩,
  ⟨[21,12,10],0x6,0x0,35⟩,
  ⟨[21,13,7],0x6,0x0,38⟩,
  ⟨[21,13,8],0x6,0x0,39⟩,
  ⟨[21,13,9],0x6,0x0,40⟩,
  ⟨[21,14,7],0x6,0x0,45⟩,
  ⟨[21,14,8],0x6,0x0,46⟩,
  ⟨[21,15,6],0x6,0x0,53⟩,
  ⟨[21,15,7],0x6,0x0,54⟩,
  ⟨[21,16,6],0x6,0x0,63⟩,
  ⟨[21,17,5],0x6,0x0,74⟩,
  ⟨[22,10,9],0x6,0x0,27⟩,
  ⟨[22,11,8],0x6,0x0,29⟩,
  ⟨[10,10,10,9],0x441c9,0x400000000000000000000000000000000000000000000000000000000000000012415040100000000000000000000000000000000000000000000000000000000104410541505415054000000000000000000000000000000000000000000000000000e00401004010040100401,200⟩]
def gateData37 : Array RowGate := #[
  ⟨[10,10,10,10],0x3188,0x15054100000000000000000000000000000000000000000000000000000000000411041505415054000000000000000000000000000000000000000000000000000000401004010040100401,201⟩,
  ⟨[11,10,10,9],0x3188,0x30040100000000000000000000000000000000000000000000000000000000000300541505410040000000000000000000000000000000000000000000000000000000401004010040100401,200⟩,
  ⟨[11,10,10,10],0x2148,0x40100000000000000000000000000000000000000000000000000000000000000c01505415040000000000000000000000000000000000000000000000000000000401004010040100401,201⟩,
  ⟨[11,11,10,9],0x3188,0x30040100000000000000000000000000000000000000000000000000000000000490541505415040000000000000000000000000000000000000000000000000000000401004010040100401,202⟩,
  ⟨[11,11,10,10],0x2148,0xc0100000000000000000000000000000000000000000000000000000000000001041505415054000000000000000000000000000000000000000000000000000003801004010040100401,203⟩,
  ⟨[11,11,11,8],0x3188,0x30040100000000000000000000000000000000000000000000000000000000000490541505415040000000000000000000000000000000000000000000000000000000401004010040100401,204⟩,
  ⟨[11,11,11,9],0x2148,0x40100000000000000000000000000000000000000000000000000000000000001041505415054000000000000000000000000000000000000000000000000000003801004010040100401,205⟩,
  ⟨[11,11,11,10],0x1107,0x100000000000000000000000000000000000000000000000000000000000000001505415054000000000000000000000000000000000000000000000000000000001004010040100401,206⟩,
  ⟨[11,11,11,11],0x1107,0x10000000000000000000000000000000000000000000000000000000000000000410541505400000000000000000000000000000000000000000000000000000000e004010040100401,207⟩,
  ⟨[12,10,10,9],0x2148,0x8c230000000000000000000000000000000000000000000000000000000000000c01004010040000000000000000000000000000000000000000000000000000003801004010040100401,200⟩,
  ⟨[12,10,10,10],0x1107,0x23000000000000000000000000000000000000000000000000000000000000000100401004000000000000000000000000000000000000000000000000000000000e004010040100401,201⟩,
  ⟨[12,11,10,9],0x1107,0x230000000000000000000000000000000000000000000000000000000000000001004010040000000000000000000000000000000000000000000000000000000001004010040100401,202⟩,
  ⟨[12,11,10,10],0x1107,0x23000000000000000000000000000000000000000000000000000000000000000150401004000000000000000000000000000000000000000000000000000000000e004010040100401,203⟩,
  ⟨[12,11,11,8],0x1107,0x230000000000000000000000000000000000000000000000000000000000000001004010040000000000000000000000000000000000000000000000000000000001004010040100401,204⟩,
  ⟨[12,11,11,9],0x2107,0x4023000000000000000000000000000000000000000000000000000000000000000150401004000000000000000000000000000000000000000000000000000000000e004010040100401,205⟩,
  ⟨[12,11,11,10],0x1107,0x100000000000000000000000000000000000000000000000000000000000000001505410040000000000000000000000000000000000000000000000000000000001038010040100401,206⟩]
def gateData38 : Array RowGate := #[
  ⟨[12,11,11,11],0x1107,0x10000000000000000000000000000000000000000000000000000000000000000490541504000000000000000000000000000000000000000000000000000000000e004010040100401,207⟩,
  ⟨[12,12,10,9],0x2107,0x4023000000000000000000000000000000000000000000000000000000000000000150401004000000000000000000000000000000000000000000000000000000000e004010040100401,208⟩,
  ⟨[12,12,10,10],0x1107,0x100000000000000000000000000000000000000000000000000000000000000001505410040000000000000000000000000000000000000000000000000000000001038010040100401,209⟩,
  ⟨[12,12,11,8],0x2107,0x4023000000000000000000000000000000000000000000000000000000000000000150401004000000000000000000000000000000000000000000000000000000000e004010040100401,210⟩,
  ⟨[12,12,11,9],0x2106,0xc0100000000000000000000000000000000000000000000000000000000000000001505410040000000000000000000000000000000000000000000000000000000000038010040100401,211⟩,
  ⟨[12,12,11,10],0x1107,0x10000000000000000000000000000000000000000000000000000000000000000490541504000000000000000000000000000000000000000000000000000000000e004010040100401,212⟩,
  ⟨[12,12,11,11],0xc6,0x5415054000000000000000000000000000000000000000000000000000000000038010040100401,213⟩,
  ⟨[12,12,12,8],0x2106,0x40100000000000000000000000000000000000000000000000000000000000000001505410040000000000000000000000000000000000000000000000000000000000004010040100401,214⟩,
  ⟨[12,12,12,9],0x1107,0x10000000000000000000000000000000000000000000000000000000000000000490541504000000000000000000000000000000000000000000000000000000000e004010040100401,215⟩,
  ⟨[12,12,12,10],0xc6,0x5415054000000000000000000000000000000000000000000000000000000000038010040100401,216⟩,
  ⟨[12,12,12,11],0xc5,0x104150540000000000000000000000000000000000000000000000000000000000000e0040100401,217⟩,
  ⟨[12,12,12,12],0xc5,0x104150540000000000000000000000000000000000000000000000000000000000000e0040100401,218⟩,
  ⟨[13,10,10,9],0x1107,0x61000000000000000000000000000000000000000000000000000000000000000100402308c000000000000000000000000000000000000000000000000000000001004010040100401,200⟩,
  ⟨[13,10,10,10],0x1107,0x23000000000000000000000000000000000000000000000000000000000000000100401008c00000000000000000000000000000000000000000000000000000000e004010040100401,201⟩,
  ⟨[13,11,10,9],0x1107,0x23000000000000000000000000000000000000000000000000000000000000000100401008c000000000000000000000000000000000000000000000000000000001004010040100401,202⟩,
  ⟨[13,11,10,10],0x1107,0x23000000000000000000000000000000000000000000000000000000000000000300401004000000000000000000000000000000000000000000000000000000000e004010040100401,203⟩]
def gateData39 : Array RowGate := #[
  ⟨[13,11,11,8],0x1107,0x23000000000000000000000000000000000000000000000000000000000000000100401008c000000000000000000000000000000000000000000000000000000001004010040100401,204⟩,
  ⟨[13,11,11,9],0x1107,0x23000000000000000000000000000000000000000000000000000000000000000300401004000000000000000000000000000000000000000000000000000000000e004010040100401,205⟩,
  ⟨[13,11,11,10],0xc7,0x4010040000000000000000000000000000000000000000000000000000000058038010040100401,206⟩,
  ⟨[13,11,11,11],0xc5,0xc010040000000000000000000000000000000000000000000000000000000000000010040100401,207⟩,
  ⟨[13,12,10,9],0x1107,0x23000000000000000000000000000000000000000000000000000000000000000300401004000000000000000000000000000000000000000000000000000000000e004010040100401,208⟩,
  ⟨[13,12,10,10],0xc7,0x4010040000000000000000000000000000000000000000000000000000000058038010040100401,209⟩,
  ⟨[13,12,11,8],0x2106,0x180230000000000000000000000000000000000000000000000000000000000000001004010040000000000000000000000000000000000000000000000000000000000004010040100401,210⟩,
  ⟨[13,12,11,9],0x1107,0x230000000000000000000000000000000000000000000000000000000000000003004010040000000000000000000000000000000000000000000000000000000058038010040100401,211⟩,
  ⟨[13,12,11,10],0xc5,0x4010040000000000000000000000000000000000000000000000000000000000000010040100401,212⟩,
  ⟨[13,12,11,11],0x5,0xe0040100401,213⟩,
  ⟨[13,12,12,8],0x1107,0x23000000000000000000000000000000000000000000000000000000000000000300401004000000000000000000000000000000000000000000000000000000000e004010040100401,214⟩,
  ⟨[13,12,12,9],0xc5,0x4010040000000000000000000000000000000000000000000000000000000000000010040100401,215⟩,
  ⟨[13,12,12,10],0x5,0xe0040100401,216⟩,
  ⟨[13,12,12,11],0x5,0xe0040100401,217⟩,
  ⟨[13,12,12,12],0x4,0x380100401,218⟩,
  ⟨[13,13,10,9],0x1107,0x23000000000000000000000000000000000000000000000000000000000000000300401004000000000000000000000000000000000000000000000000000000000e004010040100401,219⟩]
def gateData40 : Array RowGate := #[
  ⟨[13,13,10,10],0xc5,0xc010040000000000000000000000000000000000000000000000000000000000000010040100401,220⟩,
  ⟨[13,13,11,8],0x1107,0x23000000000000000000000000000000000000000000000000000000000000000300401004000000000000000000000000000000000000000000000000000000000e004010040100401,221⟩,
  ⟨[13,13,11,9],0xc5,0x4010040000000000000000000000000000000000000000000000000000000000000010040100401,222⟩,
  ⟨[13,13,11,10],0x5,0x10040100401,223⟩,
  ⟨[13,13,11,11],0x5,0xe0040100401,224⟩,
  ⟨[13,13,12,8],0xc5,0x4010040000000000000000000000000000000000000000000000000000000000000010040100401,225⟩,
  ⟨[13,13,12,9],0x5,0x10040100401,226⟩,
  ⟨[13,13,12,10],0x5,0xe0040100401,227⟩,
  ⟨[13,13,12,11],0x4,0x40100401,228⟩,
  ⟨[13,13,12,12],0x4,0x40100401,229⟩,
  ⟨[13,13,13,7],0xc5,0x4010040000000000000000000000000000000000000000000000000000000000000010040100401,230⟩,
  ⟨[13,13,13,8],0x5,0x10040100401,231⟩,
  ⟨[13,13,13,9],0x5,0xe0040100401,232⟩,
  ⟨[13,13,13,10],0x4,0x380100401,233⟩,
  ⟨[13,13,13,11],0x4,0x40100401,234⟩,
  ⟨[13,13,13,12],0x4,0x380100401,235⟩]
def gateData41 : Array RowGate := #[
  ⟨[13,13,13,13],0x4,0x380100401,236⟩,
  ⟨[14,10,10,9],0x1107,0x610000000000000000000000000000000000000000000000000000000000000006008c2308c000000000000000000000000000000000000000000000000000000001004010040100401,200⟩,
  ⟨[14,10,10,10],0x5,0x10040100401,201⟩,
  ⟨[14,11,10,9],0x5,0x10040100401,202⟩,
  ⟨[14,11,10,10],0x5,0x10040100401,203⟩,
  ⟨[14,11,11,8],0x5,0x10040100401,204⟩,
  ⟨[14,11,11,9],0x5,0x10040100401,205⟩,
  ⟨[14,11,11,10],0x5,0x10040100401,206⟩,
  ⟨[14,11,11,11],0x5,0x10040100401,207⟩,
  ⟨[14,12,10,9],0x5,0x10040100401,208⟩,
  ⟨[14,12,10,10],0x5,0x10040100401,209⟩,
  ⟨[14,12,11,8],0x5,0x10040100401,210⟩,
  ⟨[14,12,11,9],0x5,0x10040100401,211⟩,
  ⟨[14,12,11,10],0x5,0x10040100401,212⟩,
  ⟨[14,12,11,11],0x5,0xe0040100401,213⟩,
  ⟨[14,12,12,8],0x5,0x10040100401,214⟩]
def gateData42 : Array RowGate := #[
  ⟨[14,12,12,9],0x5,0x10040100401,215⟩,
  ⟨[14,12,12,10],0x5,0xe0040100401,216⟩,
  ⟨[14,12,12,11],0x4,0x40100401,217⟩,
  ⟨[14,12,12,12],0x4,0x380100401,218⟩,
  ⟨[14,13,10,9],0x5,0x10040100401,219⟩,
  ⟨[14,13,10,10],0x5,0x10040100401,220⟩,
  ⟨[14,13,11,8],0x5,0x10040100401,221⟩,
  ⟨[14,13,11,9],0x5,0x10040100401,222⟩,
  ⟨[14,13,11,10],0x5,0x10040100401,223⟩,
  ⟨[14,13,11,11],0x4,0x40100401,224⟩,
  ⟨[14,13,12,8],0x5,0x10040100401,225⟩,
  ⟨[14,13,12,9],0x5,0x10040100401,226⟩,
  ⟨[14,13,12,10],0x4,0x40100401,227⟩,
  ⟨[14,13,12,11],0x4,0x40100401,228⟩,
  ⟨[14,13,12,12],0x4,0x380100401,229⟩,
  ⟨[14,13,13,7],0x5,0x10040100401,230⟩]
def gateData43 : Array RowGate := #[
  ⟨[14,13,13,8],0x5,0x10040100401,231⟩,
  ⟨[14,13,13,9],0x4,0x40100401,232⟩,
  ⟨[14,13,13,10],0x4,0x380100401,233⟩,
  ⟨[14,13,13,11],0x4,0x380100401,234⟩,
  ⟨[14,13,13,12],0x4,0x380e00401,235⟩,
  ⟨[14,13,13,13],0x4,0x380100401,236⟩,
  ⟨[14,14,10,9],0x5,0x10040100401,237⟩,
  ⟨[14,14,10,10],0x5,0x10040100401,238⟩,
  ⟨[14,14,11,8],0x5,0x10040100401,239⟩,
  ⟨[14,14,11,9],0x5,0xe0040100401,240⟩,
  ⟨[14,14,11,10],0x4,0x40100401,241⟩,
  ⟨[14,14,11,11],0x4,0x40100401,242⟩,
  ⟨[14,14,12,8],0x5,0x10040100401,243⟩,
  ⟨[14,14,12,9],0x4,0x40100401,244⟩,
  ⟨[14,14,12,10],0x4,0x40100401,245⟩,
  ⟨[14,14,12,11],0x4,0x380100401,246⟩]
def gateData44 : Array RowGate := #[
  ⟨[14,14,12,12],0x4,0x380100401,247⟩,
  ⟨[14,14,13,7],0x5,0x10040100401,248⟩,
  ⟨[14,14,13,8],0x4,0x40100401,249⟩,
  ⟨[14,14,13,9],0x4,0x40100401,250⟩,
  ⟨[14,14,13,10],0x4,0x380100401,251⟩,
  ⟨[14,14,13,11],0x4,0x40100401,252⟩,
  ⟨[14,14,13,12],0x4,0x380100401,253⟩,
  ⟨[14,14,13,13],0x3,0x100401,254⟩,
  ⟨[14,14,14,7],0x4,0x40100401,255⟩,
  ⟨[14,14,14,8],0x4,0x40100401,256⟩,
  ⟨[14,14,14,9],0x4,0x40100401,257⟩,
  ⟨[14,14,14,10],0x4,0x40100401,258⟩,
  ⟨[14,14,14,11],0x4,0x380100401,259⟩,
  ⟨[14,14,14,12],0x3,0x100401,260⟩,
  ⟨[14,14,14,13],0x3,0x100401,261⟩,
  ⟨[14,14,14,14],0x3,0xe00401,262⟩]
def gateData45 : Array RowGate := #[
  ⟨[15,10,10,9],0x5,0x10040100401,200⟩,
  ⟨[15,10,10,10],0x5,0x10040100401,201⟩,
  ⟨[15,11,10,9],0x5,0x10040100401,202⟩,
  ⟨[15,11,10,10],0x5,0x10040100401,203⟩,
  ⟨[15,11,11,8],0x5,0x10040100401,204⟩,
  ⟨[15,11,11,9],0x5,0x10040100401,205⟩,
  ⟨[15,11,11,10],0x5,0x10040100401,206⟩,
  ⟨[15,11,11,11],0x5,0x10040100401,207⟩,
  ⟨[15,12,10,9],0x5,0x10040100401,208⟩,
  ⟨[15,12,10,10],0x5,0x10040100401,209⟩,
  ⟨[15,12,11,8],0x5,0x10040100401,210⟩,
  ⟨[15,12,11,9],0x5,0x10040100401,211⟩,
  ⟨[15,12,11,10],0x5,0x10040100401,212⟩,
  ⟨[15,12,11,11],0x4,0x40100401,213⟩,
  ⟨[15,12,12,8],0x5,0x10040100401,214⟩,
  ⟨[15,12,12,9],0x5,0x10040100401,215⟩]
def gateData46 : Array RowGate := #[
  ⟨[15,12,12,10],0x4,0x40100401,216⟩,
  ⟨[15,12,12,11],0x4,0x40100401,217⟩,
  ⟨[15,12,12,12],0x4,0x380100401,218⟩,
  ⟨[15,13,10,9],0x5,0x10040100401,219⟩,
  ⟨[15,13,10,10],0x5,0x10040100401,220⟩,
  ⟨[15,13,11,8],0x5,0x10040100401,221⟩,
  ⟨[15,13,11,9],0x5,0x10040100401,222⟩,
  ⟨[15,13,11,10],0x4,0x40100401,223⟩,
  ⟨[15,13,11,11],0x4,0x40100401,224⟩,
  ⟨[15,13,12,8],0x5,0x10040100401,225⟩,
  ⟨[15,13,12,9],0x4,0x40100401,226⟩,
  ⟨[15,13,12,10],0x4,0x40100401,227⟩,
  ⟨[15,13,12,11],0x4,0x40100401,228⟩,
  ⟨[15,13,12,12],0x4,0x380100401,229⟩,
  ⟨[15,13,13,7],0x5,0x10040100401,230⟩,
  ⟨[15,13,13,8],0x4,0x40100401,231⟩]
def gateData47 : Array RowGate := #[
  ⟨[15,13,13,9],0x4,0x40100401,232⟩,
  ⟨[15,13,13,10],0x4,0x380100401,233⟩,
  ⟨[15,13,13,11],0x4,0x380100401,234⟩,
  ⟨[15,13,13,12],0x4,0x380e00401,235⟩,
  ⟨[15,13,13,13],0x3,0xe00401,236⟩,
  ⟨[15,14,10,9],0x5,0x10040100401,237⟩,
  ⟨[15,14,10,10],0x4,0x40100401,238⟩,
  ⟨[15,14,11,8],0x5,0x10040100401,239⟩,
  ⟨[15,14,11,9],0x4,0x40100401,240⟩,
  ⟨[15,14,11,10],0x4,0x40100401,241⟩,
  ⟨[15,14,11,11],0x4,0x40100401,242⟩,
  ⟨[15,14,12,8],0x4,0x40100401,243⟩,
  ⟨[15,14,12,9],0x4,0x40100401,244⟩,
  ⟨[15,14,12,10],0x4,0x40100401,245⟩,
  ⟨[15,14,12,11],0x4,0x380100401,246⟩,
  ⟨[15,14,12,12],0x4,0x380100401,247⟩]
def gateData48 : Array RowGate := #[
  ⟨[15,14,13,7],0x4,0x40100401,248⟩,
  ⟨[15,14,13,8],0x4,0x40100401,249⟩,
  ⟨[15,14,13,9],0x4,0x40100401,250⟩,
  ⟨[15,14,13,10],0x4,0x380100401,251⟩,
  ⟨[15,14,13,11],0x4,0x380100401,252⟩,
  ⟨[15,14,13,12],0x3,0xe00401,253⟩,
  ⟨[15,14,13,13],0x3,0x100401,254⟩,
  ⟨[15,14,14,7],0x4,0x40100401,255⟩,
  ⟨[15,14,14,8],0x4,0x40100401,256⟩,
  ⟨[15,14,14,9],0x4,0x40100401,257⟩,
  ⟨[15,14,14,10],0x4,0x380100401,258⟩,
  ⟨[15,14,14,11],0x3,0x100401,259⟩,
  ⟨[15,14,14,12],0x3,0x100401,260⟩,
  ⟨[15,15,10,9],0x4,0x40100401,263⟩,
  ⟨[15,15,10,10],0x4,0x40100401,264⟩,
  ⟨[15,15,11,8],0x4,0x40100401,265⟩]
def gateData49 : Array RowGate := #[
  ⟨[15,15,11,9],0x4,0x40100401,266⟩,
  ⟨[15,15,11,10],0x4,0x40100401,267⟩,
  ⟨[15,15,11,11],0x4,0x380100401,268⟩,
  ⟨[15,15,12,8],0x4,0x40100401,269⟩,
  ⟨[15,15,12,9],0x4,0x40100401,270⟩,
  ⟨[15,15,12,10],0x4,0x380100401,271⟩,
  ⟨[15,15,12,11],0x4,0x380100401,272⟩,
  ⟨[15,15,12,12],0x3,0xe00401,273⟩,
  ⟨[15,15,13,7],0x4,0x40100401,274⟩,
  ⟨[15,15,13,8],0x4,0x40100401,275⟩,
  ⟨[15,15,13,9],0x4,0x380100401,276⟩,
  ⟨[15,15,13,10],0x4,0x380100401,277⟩,
  ⟨[15,15,13,11],0x3,0x100401,278⟩,
  ⟨[15,15,13,12],0x3,0x100401,279⟩,
  ⟨[15,15,14,7],0x4,0x40100401,281⟩,
  ⟨[15,15,14,8],0x4,0x40100401,282⟩]
def gateData50 : Array RowGate := #[
  ⟨[15,15,14,9],0x4,0x380100401,283⟩,
  ⟨[15,15,14,10],0x3,0x100401,284⟩,
  ⟨[15,15,14,11],0x3,0x100401,285⟩,
  ⟨[15,15,15,6],0x4,0x40100401,289⟩,
  ⟨[15,15,15,7],0x4,0x40100401,290⟩,
  ⟨[15,15,15,8],0x4,0x40100401,291⟩,
  ⟨[15,15,15,9],0x3,0x100401,292⟩,
  ⟨[15,15,15,10],0x3,0x100401,293⟩,
  ⟨[16,10,10,9],0x5,0x10040100401,200⟩,
  ⟨[16,10,10,10],0x5,0x10040100401,201⟩,
  ⟨[16,11,10,9],0x5,0x10040100401,202⟩,
  ⟨[16,11,10,10],0x5,0x10040100401,203⟩,
  ⟨[16,11,11,8],0x5,0x10040100401,204⟩,
  ⟨[16,11,11,9],0x5,0x10040100401,205⟩,
  ⟨[16,11,11,10],0x5,0x10040100401,206⟩,
  ⟨[16,11,11,11],0x4,0x40100401,207⟩]
def gateData51 : Array RowGate := #[
  ⟨[16,12,10,9],0x5,0x10040100401,208⟩,
  ⟨[16,12,10,10],0x5,0x10040100401,209⟩,
  ⟨[16,12,11,8],0x5,0x10040100401,210⟩,
  ⟨[16,12,11,9],0x5,0x10040100401,211⟩,
  ⟨[16,12,11,10],0x4,0x40100401,212⟩,
  ⟨[16,12,11,11],0x4,0x40100401,213⟩,
  ⟨[16,12,12,8],0x5,0x10040100401,214⟩,
  ⟨[16,12,12,9],0x4,0x40100401,215⟩,
  ⟨[16,12,12,10],0x4,0x40100401,216⟩,
  ⟨[16,12,12,11],0x4,0x40100401,217⟩,
  ⟨[16,12,12,12],0x4,0x380100401,218⟩,
  ⟨[16,13,10,9],0x5,0x10040100401,219⟩,
  ⟨[16,13,10,10],0x4,0x40100401,220⟩,
  ⟨[16,13,11,8],0x5,0x10040100401,221⟩,
  ⟨[16,13,11,9],0x4,0x40100401,222⟩,
  ⟨[16,13,11,10],0x4,0x40100401,223⟩]
def gateData52 : Array RowGate := #[
  ⟨[16,13,11,11],0x4,0x40100401,224⟩,
  ⟨[16,13,12,8],0x4,0x40100401,225⟩,
  ⟨[16,13,12,9],0x4,0x40100401,226⟩,
  ⟨[16,13,12,10],0x4,0x40100401,227⟩,
  ⟨[16,13,12,11],0x4,0x40100401,228⟩,
  ⟨[16,13,12,12],0x4,0x380100401,229⟩,
  ⟨[16,13,13,7],0x4,0x40100401,230⟩,
  ⟨[16,13,13,8],0x4,0x40100401,231⟩,
  ⟨[16,13,13,9],0x4,0x40100401,232⟩,
  ⟨[16,13,13,10],0x4,0x380100401,233⟩,
  ⟨[16,13,13,11],0x4,0x380100401,234⟩,
  ⟨[16,14,10,9],0x4,0x40100401,237⟩,
  ⟨[16,14,10,10],0x4,0x40100401,238⟩,
  ⟨[16,14,11,8],0x4,0x40100401,239⟩,
  ⟨[16,14,11,9],0x4,0x40100401,240⟩,
  ⟨[16,14,11,10],0x4,0x40100401,241⟩]
def gateData53 : Array RowGate := #[
  ⟨[16,14,11,11],0x4,0x40100401,242⟩,
  ⟨[16,14,12,8],0x4,0x40100401,243⟩,
  ⟨[16,14,12,9],0x4,0x40100401,244⟩,
  ⟨[16,14,12,10],0x4,0x40100401,245⟩,
  ⟨[16,14,12,11],0x4,0x380100401,246⟩,
  ⟨[16,14,13,7],0x4,0x40100401,248⟩,
  ⟨[16,14,13,8],0x4,0x40100401,249⟩,
  ⟨[16,14,13,9],0x4,0x40100401,250⟩,
  ⟨[16,14,13,10],0x4,0x380100401,251⟩,
  ⟨[16,14,14,7],0x4,0x40100401,255⟩,
  ⟨[16,14,14,8],0x4,0x40100401,256⟩,
  ⟨[16,14,14,9],0x4,0x40100401,257⟩,
  ⟨[16,15,10,9],0x4,0x40100401,263⟩,
  ⟨[16,15,10,10],0x4,0x40100401,264⟩,
  ⟨[16,15,11,8],0x4,0x40100401,265⟩,
  ⟨[16,15,11,9],0x4,0x40100401,266⟩]
def gateData54 : Array RowGate := #[
  ⟨[16,15,11,10],0x4,0x40100401,267⟩,
  ⟨[16,15,11,11],0x4,0x380100401,268⟩,
  ⟨[16,15,12,8],0x4,0x40100401,269⟩,
  ⟨[16,15,12,9],0x4,0x40100401,270⟩,
  ⟨[16,15,12,10],0x4,0x380100401,271⟩,
  ⟨[16,15,13,7],0x4,0x40100401,274⟩,
  ⟨[16,15,13,8],0x4,0x40100401,275⟩,
  ⟨[16,15,13,9],0x4,0x380100401,276⟩,
  ⟨[16,15,14,7],0x4,0x40100401,281⟩,
  ⟨[16,15,14,8],0x4,0x40100401,282⟩,
  ⟨[16,15,15,6],0x4,0x40100401,289⟩,
  ⟨[16,15,15,7],0x4,0x40100401,290⟩,
  ⟨[16,16,10,9],0x4,0x40100401,299⟩,
  ⟨[16,16,10,10],0x4,0x40100401,300⟩,
  ⟨[16,16,11,8],0x4,0x40100401,301⟩,
  ⟨[16,16,11,9],0x4,0x40100401,302⟩]
def gateData55 : Array RowGate := #[
  ⟨[16,16,11,10],0x4,0x40100401,303⟩,
  ⟨[16,16,12,8],0x4,0x40100401,305⟩,
  ⟨[16,16,12,9],0x4,0x40100401,306⟩,
  ⟨[16,16,13,7],0x4,0x40100401,310⟩,
  ⟨[16,16,13,8],0x4,0x40100401,311⟩,
  ⟨[16,16,14,7],0x4,0x40100401,317⟩,
  ⟨[16,16,15,6],0x4,0x40100401,325⟩,
  ⟨[17,10,10,9],0x5,0x10040100401,200⟩,
  ⟨[17,10,10,10],0x5,0x10040100401,201⟩,
  ⟨[17,11,10,9],0x5,0x10040100401,202⟩,
  ⟨[17,11,10,10],0x5,0x10040100401,203⟩,
  ⟨[17,11,11,8],0x5,0x10040100401,204⟩,
  ⟨[17,11,11,9],0x5,0x10040100401,205⟩,
  ⟨[17,11,11,10],0x4,0x40100401,206⟩,
  ⟨[17,11,11,11],0x4,0x40100401,207⟩,
  ⟨[17,12,10,9],0x5,0x10040100401,208⟩]
def gateData56 : Array RowGate := #[
  ⟨[17,12,10,10],0x4,0x40100401,209⟩,
  ⟨[17,12,11,8],0x5,0x10040100401,210⟩,
  ⟨[17,12,11,9],0x4,0x40100401,211⟩,
  ⟨[17,12,11,10],0x4,0x40100401,212⟩,
  ⟨[17,12,11,11],0x4,0x40100401,213⟩,
  ⟨[17,12,12,8],0x4,0x40100401,214⟩,
  ⟨[17,12,12,9],0x4,0x40100401,215⟩,
  ⟨[17,12,12,10],0x4,0x40100401,216⟩,
  ⟨[17,13,10,9],0x4,0x40100401,219⟩,
  ⟨[17,13,10,10],0x4,0x40100401,220⟩,
  ⟨[17,13,11,8],0x4,0x40100401,221⟩,
  ⟨[17,13,11,9],0x4,0x40100401,222⟩,
  ⟨[17,13,11,10],0x4,0x40100401,223⟩,
  ⟨[17,13,12,8],0x4,0x40100401,225⟩,
  ⟨[17,13,12,9],0x4,0x40100401,226⟩,
  ⟨[17,13,13,7],0x4,0x40100401,230⟩]
def gateData57 : Array RowGate := #[
  ⟨[17,13,13,8],0x4,0x40100401,231⟩,
  ⟨[17,14,10,9],0x4,0x40100401,237⟩,
  ⟨[17,14,10,10],0x4,0x40100401,238⟩,
  ⟨[17,14,11,8],0x4,0x40100401,239⟩,
  ⟨[17,14,11,9],0x4,0x40100401,240⟩,
  ⟨[17,14,12,8],0x4,0x40100401,243⟩,
  ⟨[17,14,13,7],0x4,0x40100401,248⟩,
  ⟨[17,15,10,9],0x4,0x40100401,263⟩,
  ⟨[17,15,11,8],0x4,0x40100401,265⟩,
  ⟨[18,10,10,9],0x5,0x10040100401,200⟩,
  ⟨[18,10,10,10],0x5,0x10040100401,201⟩,
  ⟨[18,11,10,9],0x5,0x10040100401,202⟩,
  ⟨[18,11,10,10],0x4,0x40100401,203⟩,
  ⟨[18,11,11,8],0x5,0x10040100401,204⟩,
  ⟨[18,11,11,9],0x4,0x40100401,205⟩,
  ⟨[18,12,10,9],0x4,0x40100401,208⟩]
def gateData58 : Array RowGate := #[
  ⟨[18,12,11,8],0x4,0x40100401,210⟩,
  ⟨[10,10,10,10,9],0xc5,0x1203f0fc0000000000000000000000000000000000000000000000000000000000000e0040100401,591⟩,
  ⟨[10,10,10,10,10],0x84,0x480fc000000000000000000000000000000000000000000000000000000000000000380100401,592⟩,
  ⟨[11,10,10,10,9],0x84,0x3f0fc000000000000000000000000000000000000000000000000000000000000000380100401,591⟩,
  ⟨[11,10,10,10,10],0x84,0x480fc000000000000000000000000000000000000000000000000000000000000000380100401,592⟩,
  ⟨[11,11,10,10,9],0x84,0x480fc000000000000000000000000000000000000000000000000000000000000000380100401,593⟩,
  ⟨[11,11,10,10,10],0x44,0xfc000000000000000000000000000000000000000000000000000000000000000380e00401,594⟩,
  ⟨[11,11,11,10,9],0x84,0x480fc000000000000000000000000000000000000000000000000000000000000000380100401,595⟩,
  ⟨[11,11,11,10,10],0x4,0x380100401,596⟩,
  ⟨[11,11,11,11,8],0x84,0x480fc000000000000000000000000000000000000000000000000000000000000000380100401,597⟩,
  ⟨[11,11,11,11,9],0x4,0x380100401,598⟩,
  ⟨[11,11,11,11,10],0x3,0xe00401,599⟩,
  ⟨[11,11,11,11,11],0x3,0xe00401,600⟩,
  ⟨[12,10,10,10,9],0x4,0x380100401,591⟩,
  ⟨[12,10,10,10,10],0x4,0x380100401,592⟩,
  ⟨[12,11,10,10,9],0x4,0x380100401,593⟩]
def gateData59 : Array RowGate := #[
  ⟨[12,11,10,10,10],0x4,0x380e00401,594⟩,
  ⟨[12,11,11,10,9],0x4,0x380100401,595⟩,
  ⟨[12,11,11,10,10],0x3,0xe00401,596⟩,
  ⟨[12,11,11,11,8],0x4,0x380100401,597⟩,
  ⟨[12,11,11,11,9],0x3,0xe00401,598⟩,
  ⟨[12,11,11,11,10],0x3,0xe00401,599⟩,
  ⟨[12,11,11,11,11],0x3,0xe00401,600⟩,
  ⟨[12,12,10,10,9],0x4,0x380e00401,601⟩,
  ⟨[12,12,10,10,10],0x3,0xe00401,602⟩,
  ⟨[12,12,11,10,9],0x3,0xe00401,603⟩,
  ⟨[12,12,11,10,10],0x3,0xe00401,604⟩,
  ⟨[12,12,11,11,8],0x3,0xe00401,605⟩,
  ⟨[12,12,11,11,9],0x3,0x100401,606⟩,
  ⟨[12,12,11,11,10],0x3,0xe00401,607⟩,
  ⟨[12,12,11,11,11],0x3,0xe00401,608⟩,
  ⟨[12,12,12,10,9],0x3,0x100401,609⟩]
def gateData60 : Array RowGate := #[
  ⟨[12,12,12,10,10],0x3,0xe00401,610⟩,
  ⟨[12,12,12,11,8],0x3,0x100401,611⟩,
  ⟨[12,12,12,11,9],0x3,0x100401,612⟩,
  ⟨[12,12,12,11,10],0x3,0xe00401,613⟩,
  ⟨[12,12,12,11,11],0x3,0xe00401,614⟩,
  ⟨[12,12,12,12,8],0x3,0x100401,615⟩,
  ⟨[12,12,12,12,9],0x3,0xe00401,616⟩,
  ⟨[12,12,12,12,10],0x3,0xe00401,617⟩,
  ⟨[12,12,12,12,11],0x2,0x401,618⟩,
  ⟨[12,12,12,12,12],0x2,0x401,619⟩,
  ⟨[13,10,10,10,9],0x4,0x380100401,591⟩,
  ⟨[13,10,10,10,10],0x4,0x380100401,592⟩,
  ⟨[13,11,10,10,9],0x4,0x380100401,593⟩,
  ⟨[13,11,10,10,10],0x3,0xe00401,594⟩,
  ⟨[13,11,11,10,9],0x3,0x100401,595⟩,
  ⟨[13,11,11,10,10],0x3,0xe00401,596⟩]
def gateData61 : Array RowGate := #[
  ⟨[13,11,11,11,8],0x3,0x100401,597⟩,
  ⟨[13,11,11,11,9],0x3,0xe00401,598⟩,
  ⟨[13,11,11,11,10],0x3,0xe00401,599⟩,
  ⟨[13,11,11,11,11],0x3,0xe00401,600⟩,
  ⟨[13,12,10,10,9],0x3,0xe00401,601⟩,
  ⟨[13,12,10,10,10],0x3,0xe00401,602⟩,
  ⟨[13,12,11,10,9],0x3,0xe00401,603⟩,
  ⟨[13,12,11,10,10],0x3,0xe00401,604⟩,
  ⟨[13,12,11,11,8],0x3,0xe00401,605⟩,
  ⟨[13,12,11,11,9],0x3,0xe00401,606⟩,
  ⟨[13,12,11,11,10],0x3,0xe00401,607⟩,
  ⟨[13,12,11,11,11],0x3,0xe00401,608⟩,
  ⟨[13,12,12,10,9],0x3,0xe00401,609⟩,
  ⟨[13,12,12,10,10],0x3,0xe00401,610⟩,
  ⟨[13,12,12,11,8],0x3,0xe00401,611⟩,
  ⟨[13,12,12,11,9],0x3,0x100401,612⟩]
def gateData62 : Array RowGate := #[
  ⟨[13,12,12,11,10],0x3,0xe00401,613⟩,
  ⟨[13,12,12,11,11],0x2,0x401,614⟩,
  ⟨[13,12,12,12,8],0x3,0x100401,615⟩,
  ⟨[13,12,12,12,9],0x3,0xe00401,616⟩,
  ⟨[13,12,12,12,10],0x2,0x401,617⟩,
  ⟨[13,13,10,10,9],0x3,0xe00401,620⟩,
  ⟨[13,13,10,10,10],0x3,0xe00401,621⟩,
  ⟨[13,13,11,10,9],0x3,0xe00401,622⟩,
  ⟨[13,13,11,10,10],0x3,0xe00401,623⟩,
  ⟨[13,13,11,11,8],0x3,0xe00401,624⟩,
  ⟨[13,13,11,11,9],0x3,0xe00401,625⟩,
  ⟨[13,13,11,11,10],0x3,0x5f00401,626⟩,
  ⟨[13,13,11,11,11],0x2,0x401,627⟩,
  ⟨[13,13,12,10,9],0x3,0xe00401,628⟩,
  ⟨[13,13,12,10,10],0x3,0x5f00401,629⟩,
  ⟨[13,13,12,11,8],0x3,0x100401,630⟩]
def gateData63 : Array RowGate := #[
  ⟨[13,13,12,11,9],0x3,0xe00401,631⟩,
  ⟨[13,13,12,11,10],0x2,0x401,632⟩,
  ⟨[13,13,12,12,8],0x3,0xe00401,634⟩,
  ⟨[13,13,12,12,9],0x2,0x401,635⟩,
  ⟨[13,13,13,10,9],0x3,0xe00401,639⟩,
  ⟨[13,13,13,10,10],0x2,0x401,640⟩,
  ⟨[13,13,13,11,8],0x3,0xe00401,641⟩,
  ⟨[13,13,13,11,9],0x2,0x401,642⟩,
  ⟨[13,13,13,12,8],0x2,0x401,645⟩,
  ⟨[13,13,13,13,7],0x2,0x401,650⟩,
  ⟨[14,10,10,10,9],0x4,0x380100401,591⟩,
  ⟨[14,10,10,10,10],0x3,0x100401,592⟩,
  ⟨[14,11,10,10,9],0x3,0x100401,593⟩,
  ⟨[14,11,10,10,10],0x3,0xe00401,594⟩,
  ⟨[14,11,11,10,9],0x3,0x100401,595⟩,
  ⟨[14,11,11,10,10],0x3,0xe00401,596⟩]
def gateData64 : Array RowGate := #[
  ⟨[14,11,11,11,8],0x3,0x100401,597⟩,
  ⟨[14,11,11,11,9],0x3,0xe00401,598⟩,
  ⟨[14,11,11,11,10],0x3,0xe00401,599⟩,
  ⟨[14,12,10,10,9],0x3,0xe00401,601⟩,
  ⟨[14,12,10,10,10],0x3,0xe00401,602⟩,
  ⟨[14,12,11,10,9],0x3,0xe00401,603⟩,
  ⟨[14,12,11,10,10],0x3,0xe00401,604⟩,
  ⟨[14,12,11,11,8],0x3,0xe00401,605⟩,
  ⟨[14,12,11,11,9],0x3,0xe00401,606⟩,
  ⟨[14,12,12,10,9],0x3,0xe00401,609⟩,
  ⟨[14,12,12,11,8],0x3,0xe00401,611⟩,
  ⟨[14,13,10,10,9],0x3,0xe00401,620⟩,
  ⟨[14,13,10,10,10],0x3,0xe00401,621⟩,
  ⟨[14,13,11,10,9],0x3,0xe00401,622⟩,
  ⟨[14,13,11,11,8],0x3,0xe00401,624⟩,
  ⟨[14,14,10,10,9],0x3,0xe00401,657⟩]
def gateData65 : Array RowGate := #[
  ⟨[15,10,10,10,9],0x3,0x100401,591⟩,
  ⟨[15,10,10,10,10],0x3,0x100401,592⟩,
  ⟨[15,11,10,10,9],0x3,0x100401,593⟩,
  ⟨[10,10,10,10,10,9],0x2,0x401,929⟩,
  ⟨[10,10,10,10,10,10],0x2,0x401,930⟩,
  ⟨[11,10,10,10,10,9],0x2,0x401,929⟩,
  ⟨[11,10,10,10,10,10],0x2,0x401,930⟩,
  ⟨[11,11,10,10,10,9],0x2,0x401,931⟩,
  ⟨[11,11,10,10,10,10],0x2,0x401,932⟩,
  ⟨[11,11,11,10,10,9],0x2,0x401,933⟩,
  ⟨[11,11,11,10,10,10],0x2,0x3801,934⟩,
  ⟨[11,11,11,11,10,9],0x2,0x401,935⟩,
  ⟨[11,11,11,11,11,8],0x2,0x401,937⟩,
  ⟨[12,10,10,10,10,9],0x2,0x401,929⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 1054
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [149,149,149,149,149,149,149,149,2,165,165,165,165,165,165,165,2,178,178,178,178,178,2,188,188,188,188,2,195,195,2,199,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [393,393,393,393,393,393,393,74,452,452,452,452,452,74,512,512,512,512,74,561,561,74,588,74,74,74,74,74,74,74,74,74,74,74,3,462,462,462,462,462,87,519,519,519,87,565,565,87,87,87,87,87,87,87,87,87,87,87,87,3,525,525,525,101,568,101,101,101,101,101,101,101,101,101,101,101,3,570,116,116,116,116,116,116,116,116,116,116,116,3,132,132,132,132,132,132,132,132,132,3,150,150,150,150,150,150,150,150,3,166,166,166,166,166,166,3,179,179,179,179,179,3,189,189,189,3,196,196,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [803,803,803,289,874,289,289,289,289,289,289,289,289,289,53,886,325,325,325,325,325,325,325,325,325,53,372,372,372,372,372,372,372,53,432,432,432,432,432,432,53,497,497,497,497,53,552,552,552,53,585,53,53,53,53,53,53,53,53,53,53,53,53,4,335,335,335,335,335,335,335,335,63,382,382,382,382,382,382,382,63,442,442,442,442,442,63,505,505,505,505,63,557,557,63,587,63,63,63,63,63,63,63,63,63,63,63,4,394,394,394,394,394,394,75,453,453,453,453,453,75,513,513,513,75,562,562,75,75,75,75,75,75,75,75,75,75,75,75,4,463,463,463,463,88,520,520,520,88,566,88,88,88,88,88,88,88,88,88,88,88,4,526,526,102,569,102,102,102,102,102,102,102,102,102,102,102,4,117,117,117,117,117,117,117,117,117,117,4,133,133,133,133,133,133,133,133,133,4,151,151,151,151,151,151,151,4,167,167,167,167,167,167,4,180,180,180,180,4,190,190,190,4,197,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [1017,650,650,650,650,650,650,650,230,687,687,687,687,687,687,230,750,750,750,750,230,838,838,838,230,911,230,230,230,230,230,230,230,230,230,230,38,705,705,705,705,705,248,768,768,768,768,248,853,853,248,918,248,248,248,248,248,248,248,248,248,38,792,792,792,274,869,869,274,274,274,274,274,274,274,274,274,274,38,883,310,310,310,310,310,310,310,310,310,38,357,357,357,357,357,357,357,357,38,417,417,417,417,417,417,38,482,482,482,482,482,38,541,541,541,38,580,580,38,38,38,38,38,38,38,38,38,38,38,38,5,712,712,712,712,712,255,775,775,775,255,857,857,255,255,255,255,255,255,255,255,255,255,45,798,798,798,281,872,281,281,281,281,281,281,281,281,281,45,885,317,317,317,317,317,317,317,317,317,45,364,364,364,364,364,364,364,45,424,424,424,424,424,424,45,489,489,489,489,45,547,547,547,45,583,45,45,45,45,45,45,45,45,45,45,45,45,5,804,804,290,875,290,290,290,290,290,290,290,290,290,54,326,326,326,326,326,326,326,326,54,373,373,373,373,373,373,373,54,433,433,433,433,433,54,498,498,498,498,54,553,553,54,586,54,54,54,54,54,54,54,54,54,54,54,5,336,336,336,336,336,336,336,336,64,383,383,383,383,383,383,64,443,443,443,443,443,64,506,506,506,64,558,558,64,64,64,64,64,64,64,64,64,64,64,64,5,395,395,395,395,395,395,76,454,454,454,454,76,514,514,514,76,563,76,76,76,76,76,76,76,76,76,76,76,5,464,464,464,464,89,521,521,89,567,89,89,89,89,89,89,89,89,89,89,89,5,527,527,103,103,103,103,103,103,103,103,103,103,103,5,118,118,118,118,118,118,118,118,118,118,5,134,134,134,134,134,134,134,134,5,152,152,152,152,152,152,152,5,168,168,168,168,168,5,181,181,181,181,5,191,191,5,198,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [1052,937,937,937,937,937,937,597,947,947,947,947,947,597,976,976,976,597,1024,1024,597,597,597,597,597,597,597,597,597,204,955,955,955,955,605,984,984,984,605,1031,605,605,605,605,605,605,605,605,204,1001,1001,624,1038,624,624,624,624,624,624,624,624,204,661,661,661,661,661,661,661,204,724,724,724,724,724,724,204,812,812,812,812,204,891,891,891,204,925,204,204,204,204,204,204,204,204,204,204,29,961,961,961,961,611,990,990,611,1034,611,611,611,611,611,611,611,611,210,1007,1007,630,630,630,630,630,630,630,630,210,667,667,667,667,667,667,667,210,730,730,730,730,730,210,818,818,818,818,210,897,897,210,928,210,210,210,210,210,210,210,210,210,210,29,1014,641,641,641,641,641,641,641,641,221,678,678,678,678,678,678,221,741,741,741,741,741,221,829,829,829,221,906,906,221,221,221,221,221,221,221,221,221,221,29,696,696,696,696,696,696,239,759,759,759,759,239,845,845,845,239,915,239,239,239,239,239,239,239,239,239,239,29,783,783,783,783,265,862,862,265,920,265,265,265,265,265,265,265,265,265,29,878,878,301,301,301,301,301,301,301,301,301,301,29,348,348,348,348,348,348,348,348,29,408,408,408,408,408,408,408,29,473,473,473,473,473,29,532,532,532,532,29,573,573,29,590,29,29,29,29,29,29,29,29,29,29,29,29,6,965,965,965,615,994,994,615,615,615,615,615,615,615,615,214,1010,634,634,634,634,634,634,634,634,214,671,671,671,671,671,671,214,734,734,734,734,734,214,822,822,822,214,901,901,214,214,214,214,214,214,214,214,214,214,33,1016,645,645,645,645,645,645,645,225,682,682,682,682,682,682,225,745,745,745,745,225,833,833,833,225,909,225,225,225,225,225,225,225,225,225,225,33,700,700,700,700,700,243,763,763,763,763,243,849,849,243,917,243,243,243,243,243,243,243,243,243,33,787,787,787,269,866,866,269,269,269,269,269,269,269,269,269,269,33,881,305,305,305,305,305,305,305,305,305,33,352,352,352,352,352,352,352,352,33,412,412,412,412,412,412,33,477,477,477,477,477,33,536,536,536,33,577,577,33,33,33,33,33,33,33,33,33,33,33,33,6,651,651,651,651,651,651,651,231,688,688,688,688,688,231,751,751,751,751,231,839,839,231,912,231,231,231,231,231,231,231,231,231,39,706,706,706,706,706,249,769,769,769,249,854,854,249,249,249,249,249,249,249,249,249,249,39,793,793,793,275,870,275,275,275,275,275,275,275,275,275,39,884,311,311,311,311,311,311,311,311,311,39,358,358,358,358,358,358,358,39,418,418,418,418,418,418,39,483,483,483,483,39,542,542,542,39,581,39,39,39,39,39,39,39,39,39,39,39,39,6,713,713,713,713,256,776,776,776,256,858,256,256,256,256,256,256,256,256,256,46,799,799,282,873,282,282,282,282,282,282,282,282,282,46,318,318,318,318,318,318,318,318,46,365,365,365,365,365,365,365,46,425,425,425,425,425,46,490,490,490,490,46,548,548,46,584,46,46,46,46,46,46,46,46,46,46,46,6,805,805,291,291,291,291,291,291,291,291,291,55,327,327,327,327,327,327,327,327,55,374,374,374,374,374,374,55,434,434,434,434,434,55,499,499,499,55,554,554,55,55,55,55,55,55,55,55,55,55,55,55,6,337,337,337,337,337,337,337,65,384,384,384,384,384,384,65,444,444,444,444,65,507,507,507,65,559,65,65,65,65,65,65,65,65,65,65,65,6,396,396,396,396,396,77,455,455,455,455,77,515,515,77,564,77,77,77,77,77,77,77,77,77,77,77,6,465,465,465,90,522,522,90,90,90,90,90,90,90,90,90,90,90,6,528,104,104,104,104,104,104,104,104,104,104,104,6,119,119,119,119,119,119,119,119,119,6,135,135,135,135,135,135,135,135,6,153,153,153,153,153,153,6,169,169,169,169,169,6,182,182,182,6,192,192,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [1043,1043,1043,1043,929,1045,1045,929,1053,929,929,929,929,929,929,929,591,1047,1047,931,931,931,931,931,931,931,591,941,941,941,941,941,941,591,970,970,970,970,591,1018,1018,1018,591,1040,591,591,591,591,591,591,591,591,591,200,1049,933,933,933,933,933,933,933,593,943,943,943,943,943,593,972,972,972,972,593,1020,1020,593,1042,593,593,593,593,593,593,593,593,200,951,951,951,951,951,601,980,980,980,601,1027,1027,601,601,601,601,601,601,601,601,601,200,997,997,997,620,1035,620,620,620,620,620,620,620,620,200,1039,657,657,657,657,657,657,657,657,200,720,720,720,720,720,720,200,808,808,808,808,808,200,887,887,887,200,921,921,200,200,200,200,200,200,200,200,200,200,200,27,1051,935,935,935,935,935,935,595,945,945,945,945,945,595,974,974,974,595,1022,1022,595,595,595,595,595,595,595,595,595,202,953,953,953,953,603,982,982,982,603,1029,603,603,603,603,603,603,603,603,202,999,999,622,1037,622,622,622,622,622,622,622,622,202,659,659,659,659,659,659,659,202,722,722,722,722,722,722,202,810,810,810,810,202,889,889,889,202,923,202,202,202,202,202,202,202,202,202,202,27,959,959,959,959,609,988,988,609,1033,609,609,609,609,609,609,609,609,208,1005,1005,628,628,628,628,628,628,628,628,208,665,665,665,665,665,665,665,208,728,728,728,728,728,208,816,816,816,816,208,895,895,208,927,208,208,208,208,208,208,208,208,208,208,27,1012,639,639,639,639,639,639,639,639,219,676,676,676,676,676,676,219,739,739,739,739,739,219,827,827,827,219,904,904,219,219,219,219,219,219,219,219,219,219,27,694,694,694,694,694,694,237,757,757,757,757,237,843,843,843,237,913,237,237,237,237,237,237,237,237,237,237,27,781,781,781,781,263,860,860,263,919,263,263,263,263,263,263,263,263,263,27,876,876,299,299,299,299,299,299,299,299,299,299,27,346,346,346,346,346,346,346,346,27,406,406,406,406,406,406,406,27,471,471,471,471,471,27,530,530,530,530,27,571,571,27,589,27,27,27,27,27,27,27,27,27,27,27,27,7,938,938,938,938,938,938,598,948,948,948,948,598,977,977,977,598,1025,598,598,598,598,598,598,598,598,205,956,956,956,956,606,985,985,606,1032,606,606,606,606,606,606,606,606,205,1002,1002,625,625,625,625,625,625,625,625,205,662,662,662,662,662,662,662,205,725,725,725,725,725,205,813,813,813,813,205,892,892,205,926,205,205,205,205,205,205,205,205,205,205,30,962,962,962,612,991,991,612,612,612,612,612,612,612,612,211,1008,631,631,631,631,631,631,631,631,211,668,668,668,668,668,668,211,731,731,731,731,731,211,819,819,819,211,898,898,211,211,211,211,211,211,211,211,211,211,30,1015,642,642,642,642,642,642,642,222,679,679,679,679,679,679,222,742,742,742,742,222,830,830,830,222,907,222,222,222,222,222,222,222,222,222,222,30,697,697,697,697,697,240,760,760,760,760,240,846,846,240,916,240,240,240,240,240,240,240,240,240,30,784,784,784,266,863,863,266,266,266,266,266,266,266,266,266,266,30,879,302,302,302,302,302,302,302,302,302,30,349,349,349,349,349,349,349,349,30,409,409,409,409,409,409,30,474,474,474,474,474,30,533,533,533,30,574,574,30,30,30,30,30,30,30,30,30,30,30,30,7,966,966,966,616,995,616,616,616,616,616,616,616,616,215,1011,635,635,635,635,635,635,635,215,672,672,672,672,672,672,215,735,735,735,735,215,823,823,823,215,902,215,215,215,215,215,215,215,215,215,215,34,646,646,646,646,646,646,646,226,683,683,683,683,683,226,746,746,746,746,226,834,834,226,910,226,226,226,226,226,226,226,226,226,34,701,701,701,701,701,244,764,764,764,244,850,850,244,244,244,244,244,244,244,244,244,244,34,788,788,788,270,867,270,270,270,270,270,270,270,270,270,34,882,306,306,306,306,306,306,306,306,306,34,353,353,353,353,353,353,353,34,413,413,413,413,413,413,34,478,478,478,478,34,537,537,537,34,578,34,34,34,34,34,34,34,34,34,34,34,34,7,652,652,652,652,652,652,232,689,689,689,689,689,232,752,752,752,232,840,840,232,232,232,232,232,232,232,232,232,232,40,707,707,707,707,250,770,770,770,250,855,250,250,250,250,250,250,250,250,250,40,794,794,276,871,276,276,276,276,276,276,276,276,276,40,312,312,312,312,312,312,312,312,40,359,359,359,359,359,359,359,40,419,419,419,419,419,40,484,484,484,484,40,543,543,40,582,40,40,40,40,40,40,40,40,40,40,40,7,714,714,714,714,257,777,777,257,859,257,257,257,257,257,257,257,257,257,47,800,800,283,283,283,283,283,283,283,283,283,47,319,319,319,319,319,319,319,319,47,366,366,366,366,366,366,47,426,426,426,426,426,47,491,491,491,47,549,549,47,47,47,47,47,47,47,47,47,47,47,47,7,806,292,292,292,292,292,292,292,292,292,56,328,328,328,328,328,328,328,56,375,375,375,375,375,375,56,435,435,435,435,56,500,500,500,56,555,56,56,56,56,56,56,56,56,56,56,56,7,338,338,338,338,338,338,338,66,385,385,385,385,385,66,445,445,445,445,66,508,508,66,560,66,66,66,66,66,66,66,66,66,66,66,7,397,397,397,397,397,78,456,456,456,78,516,516,78,78,78,78,78,78,78,78,78,78,78,7,466,466,466,91,523,91,91,91,91,91,91,91,91,91,91,91,7,529,105,105,105,105,105,105,105,105,105,105,7,120,120,120,120,120,120,120,120,120,7,136,136,136,136,136,136,136,7,154,154,154,154,154,154,7,170,170,170,170,7,183,183,183,7,193,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [1044,1044,1044,930,1046,1046,930,930,930,930,930,930,930,592,1048,932,932,932,932,932,932,932,592,942,942,942,942,942,592,971,971,971,971,592,1019,1019,592,1041,592,592,592,592,592,592,592,592,201,1050,934,934,934,934,934,934,594,944,944,944,944,944,594,973,973,973,594,1021,1021,594,594,594,594,594,594,594,594,594,201,952,952,952,952,602,981,981,981,602,1028,602,602,602,602,602,602,602,602,201,998,998,621,1036,621,621,621,621,621,621,621,621,201,658,658,658,658,658,658,658,201,721,721,721,721,721,721,201,809,809,809,809,201,888,888,888,201,922,201,201,201,201,201,201,201,201,201,201,28,936,936,936,936,936,936,596,946,946,946,946,596,975,975,975,596,1023,596,596,596,596,596,596,596,596,203,954,954,954,954,604,983,983,604,1030,604,604,604,604,604,604,604,604,203,1000,1000,623,623,623,623,623,623,623,623,203,660,660,660,660,660,660,660,203,723,723,723,723,723,203,811,811,811,811,203,890,890,203,924,203,203,203,203,203,203,203,203,203,203,28,960,960,960,610,989,989,610,610,610,610,610,610,610,610,209,1006,629,629,629,629,629,629,629,629,209,666,666,666,666,666,666,209,729,729,729,729,729,209,817,817,817,209,896,896,209,209,209,209,209,209,209,209,209,209,28,1013,640,640,640,640,640,640,640,220,677,677,677,677,677,677,220,740,740,740,740,220,828,828,828,220,905,220,220,220,220,220,220,220,220,220,220,28,695,695,695,695,695,238,758,758,758,758,238,844,844,238,914,238,238,238,238,238,238,238,238,238,28,782,782,782,264,861,861,264,264,264,264,264,264,264,264,264,264,28,877,300,300,300,300,300,300,300,300,300,28,347,347,347,347,347,347,347,347,28,407,407,407,407,407,407,28,472,472,472,472,472,28,531,531,531,28,572,572,28,28,28,28,28,28,28,28,28,28,28,28,8,939,939,939,939,939,599,949,949,949,949,599,978,978,599,1026,599,599,599,599,599,599,599,599,206,957,957,957,607,986,986,607,607,607,607,607,607,607,607,206,1003,626,626,626,626,626,626,626,626,206,663,663,663,663,663,663,206,726,726,726,726,726,206,814,814,814,206,893,893,206,206,206,206,206,206,206,206,206,206,31,963,963,963,613,992,613,613,613,613,613,613,613,613,212,1009,632,632,632,632,632,632,632,212,669,669,669,669,669,669,212,732,732,732,732,212,820,820,820,212,899,212,212,212,212,212,212,212,212,212,212,31,643,643,643,643,643,643,643,223,680,680,680,680,680,223,743,743,743,743,223,831,831,223,908,223,223,223,223,223,223,223,223,223,31,698,698,698,698,698,241,761,761,761,241,847,847,241,241,241,241,241,241,241,241,241,241,31,785,785,785,267,864,267,267,267,267,267,267,267,267,267,31,880,303,303,303,303,303,303,303,303,303,31,350,350,350,350,350,350,350,31,410,410,410,410,410,410,31,475,475,475,475,31,534,534,534,31,575,31,31,31,31,31,31,31,31,31,31,31,31,8,967,967,617,996,617,617,617,617,617,617,617,216,636,636,636,636,636,636,636,216,673,673,673,673,673,216,736,736,736,736,216,824,824,216,903,216,216,216,216,216,216,216,216,216,35,647,647,647,647,647,647,227,684,684,684,684,684,227,747,747,747,227,835,835,227,227,227,227,227,227,227,227,227,227,35,702,702,702,702,245,765,765,765,245,851,245,245,245,245,245,245,245,245,245,35,789,789,271,868,271,271,271,271,271,271,271,271,271,35,307,307,307,307,307,307,307,307,35,354,354,354,354,354,354,354,35,414,414,414,414,414,35,479,479,479,479,35,538,538,35,579,35,35,35,35,35,35,35,35,35,35,35,8,653,653,653,653,653,653,233,690,690,690,690,233,753,753,753,233,841,233,233,233,233,233,233,233,233,233,41,708,708,708,708,251,771,771,251,856,251,251,251,251,251,251,251,251,251,41,795,795,277,277,277,277,277,277,277,277,277,41,313,313,313,313,313,313,313,313,41,360,360,360,360,360,360,41,420,420,420,420,420,41,485,485,485,41,544,544,41,41,41,41,41,41,41,41,41,41,41,41,8,715,715,715,258,778,778,258,258,258,258,258,258,258,258,258,48,801,284,284,284,284,284,284,284,284,284,48,320,320,320,320,320,320,320,48,367,367,367,367,367,367,48,427,427,427,427,48,492,492,492,48,550,48,48,48,48,48,48,48,48,48,48,48,8,807,293,293,293,293,293,293,293,293,57,329,329,329,329,329,329,329,57,376,376,376,376,376,57,436,436,436,436,57,501,501,57,556,57,57,57,57,57,57,57,57,57,57,57,8,339,339,339,339,339,339,67,386,386,386,386,386,67,446,446,446,67,509,509,67,67,67,67,67,67,67,67,67,67,67,8,398,398,398,398,79,457,457,457,79,517,79,79,79,79,79,79,79,79,79,79,79,8,467,467,92,524,92,92,92,92,92,92,92,92,92,92,8,106,106,106,106,106,106,106,106,106,106,8,121,121,121,121,121,121,121,121,8,137,137,137,137,137,137,137,8,155,155,155,155,155,8,171,171,171,171,8,184,184,8,194,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [940,940,940,940,940,600,950,950,950,600,979,979,600,600,600,600,600,600,600,600,207,958,958,958,608,987,608,608,608,608,608,608,608,608,207,1004,627,627,627,627,627,627,627,207,664,664,664,664,664,664,207,727,727,727,727,207,815,815,815,207,894,207,207,207,207,207,207,207,207,207,207,32,964,964,614,993,614,614,614,614,614,614,614,213,633,633,633,633,633,633,633,213,670,670,670,670,670,213,733,733,733,733,213,821,821,213,900,213,213,213,213,213,213,213,213,213,32,644,644,644,644,644,644,224,681,681,681,681,681,224,744,744,744,224,832,832,224,224,224,224,224,224,224,224,224,224,32,699,699,699,699,242,762,762,762,242,848,242,242,242,242,242,242,242,242,242,32,786,786,268,865,268,268,268,268,268,268,268,268,268,32,304,304,304,304,304,304,304,304,32,351,351,351,351,351,351,351,32,411,411,411,411,411,32,476,476,476,476,32,535,535,32,576,32,32,32,32,32,32,32,32,32,32,32,9,968,968,618,618,618,618,618,618,618,618,217,637,637,637,637,637,637,217,674,674,674,674,674,217,737,737,737,217,825,825,217,217,217,217,217,217,217,217,217,217,36,648,648,648,648,648,648,228,685,685,685,685,228,748,748,748,228,836,228,228,228,228,228,228,228,228,228,36,703,703,703,703,246,766,766,246,852,246,246,246,246,246,246,246,246,246,36,790,790,272,272,272,272,272,272,272,272,272,36,308,308,308,308,308,308,308,308,36,355,355,355,355,355,355,36,415,415,415,415,415,36,480,480,480,36,539,539,36,36,36,36,36,36,36,36,36,36,36,36,9,654,654,654,654,654,234,691,691,691,691,234,754,754,234,842,234,234,234,234,234,234,234,234,234,42,709,709,709,252,772,772,252,252,252,252,252,252,252,252,252,42,796,278,278,278,278,278,278,278,278,278,42,314,314,314,314,314,314,314,42,361,361,361,361,361,361,42,421,421,421,421,42,486,486,486,42,545,42,42,42,42,42,42,42,42,42,42,42,9,716,716,716,259,779,259,259,259,259,259,259,259,259,259,49,802,285,285,285,285,285,285,285,285,49,321,321,321,321,321,321,321,49,368,368,368,368,368,49,428,428,428,428,49,493,493,49,551,49,49,49,49,49,49,49,49,49,49,49,9,294,294,294,294,294,294,294,294,58,330,330,330,330,330,330,58,377,377,377,377,377,58,437,437,437,58,502,502,58,58,58,58,58,58,58,58,58,58,58,9,340,340,340,340,340,340,68,387,387,387,387,68,447,447,447,68,510,68,68,68,68,68,68,68,68,68,68,68,9,399,399,399,399,80,458,458,80,518,80,80,80,80,80,80,80,80,80,80,9,468,468,93,93,93,93,93,93,93,93,93,93,93,9,107,107,107,107,107,107,107,107,107,9,122,122,122,122,122,122,122,122,9,138,138,138,138,138,138,9,156,156,156,156,156,9,172,172,172,9,185,185,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [969,619,619,619,619,619,619,619,218,638,638,638,638,638,638,218,675,675,675,675,218,738,738,738,218,826,218,218,218,218,218,218,218,218,218,37,649,649,649,649,649,229,686,686,686,686,229,749,749,229,837,229,229,229,229,229,229,229,229,229,37,704,704,704,247,767,767,247,247,247,247,247,247,247,247,247,37,791,273,273,273,273,273,273,273,273,273,37,309,309,309,309,309,309,309,37,356,356,356,356,356,356,37,416,416,416,416,37,481,481,481,37,540,37,37,37,37,37,37,37,37,37,37,37,10,655,655,655,655,655,235,692,692,692,235,755,755,235,235,235,235,235,235,235,235,235,43,710,710,710,253,773,253,253,253,253,253,253,253,253,253,43,797,279,279,279,279,279,279,279,279,43,315,315,315,315,315,315,315,43,362,362,362,362,362,43,422,422,422,422,43,487,487,43,546,43,43,43,43,43,43,43,43,43,43,43,10,717,717,260,780,260,260,260,260,260,260,260,260,50,286,286,286,286,286,286,286,286,50,322,322,322,322,322,322,50,369,369,369,369,369,50,429,429,429,50,494,494,50,50,50,50,50,50,50,50,50,50,50,10,295,295,295,295,295,295,295,59,331,331,331,331,331,331,59,378,378,378,378,59,438,438,438,59,503,59,59,59,59,59,59,59,59,59,59,59,10,341,341,341,341,341,69,388,388,388,388,69,448,448,69,511,69,69,69,69,69,69,69,69,69,69,10,400,400,400,81,459,459,81,81,81,81,81,81,81,81,81,81,81,10,469,94,94,94,94,94,94,94,94,94,94,10,108,108,108,108,108,108,108,108,108,10,123,123,123,123,123,123,123,10,139,139,139,139,139,139,10,157,157,157,157,10,173,173,173,10,186,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [656,656,656,656,236,693,693,693,236,756,236,236,236,236,236,236,236,236,236,44,711,711,254,774,254,254,254,254,254,254,254,254,44,280,280,280,280,280,280,280,280,44,316,316,316,316,316,316,44,363,363,363,363,363,44,423,423,423,44,488,488,44,44,44,44,44,44,44,44,44,44,44,11,718,718,261,261,261,261,261,261,261,261,261,51,287,287,287,287,287,287,287,51,323,323,323,323,323,323,51,370,370,370,370,51,430,430,430,51,495,51,51,51,51,51,51,51,51,51,51,51,11,296,296,296,296,296,296,296,60,332,332,332,332,332,60,379,379,379,379,60,439,439,60,504,60,60,60,60,60,60,60,60,60,60,11,342,342,342,342,342,70,389,389,389,70,449,449,70,70,70,70,70,70,70,70,70,70,70,11,401,401,401,82,460,82,82,82,82,82,82,82,82,82,82,11,470,95,95,95,95,95,95,95,95,95,95,11,109,109,109,109,109,109,109,109,11,124,124,124,124,124,124,124,11,140,140,140,140,140,11,158,158,158,158,11,174,174,11,187,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [719,262,262,262,262,262,262,262,262,52,288,288,288,288,288,288,288,52,324,324,324,324,324,52,371,371,371,371,52,431,431,52,496,52,52,52,52,52,52,52,52,52,52,12,297,297,297,297,297,297,61,333,333,333,333,333,61,380,380,380,61,440,440,61,61,61,61,61,61,61,61,61,61,61,12,343,343,343,343,71,390,390,390,71,450,71,71,71,71,71,71,71,71,71,71,12,402,402,83,461,83,83,83,83,83,83,83,83,83,83,12,96,96,96,96,96,96,96,96,96,12,110,110,110,110,110,110,110,110,12,125,125,125,125,125,125,12,141,141,141,141,141,12,159,159,159,12,175,175,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [298,298,298,298,298,298,62,334,334,334,334,62,381,381,381,62,441,62,62,62,62,62,62,62,62,62,62,13,344,344,344,344,72,391,391,72,451,72,72,72,72,72,72,72,72,72,72,13,403,403,84,84,84,84,84,84,84,84,84,84,13,97,97,97,97,97,97,97,97,97,13,111,111,111,111,111,111,111,13,126,126,126,126,126,126,13,142,142,142,142,13,160,160,160,13,176,13,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [345,345,345,73,392,392,73,73,73,73,73,73,73,73,73,73,14,404,85,85,85,85,85,85,85,85,85,85,14,98,98,98,98,98,98,98,98,14,112,112,112,112,112,112,112,14,127,127,127,127,127,14,143,143,143,143,14,161,161,14,177,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [405,86,86,86,86,86,86,86,86,86,15,99,99,99,99,99,99,99,99,15,113,113,113,113,113,113,15,128,128,128,128,128,15,144,144,144,15,162,162,15,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [100,100,100,100,100,100,100,16,114,114,114,114,114,114,16,129,129,129,129,16,145,145,145,16,163,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [115,115,115,115,115,17,130,130,130,130,17,146,146,17,164,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [131,131,131,18,147,147,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [148,19,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,23,0]
  | 26 => [24,24,24,24,0]
  | 27 => [25,25,25,0]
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
  | 84 => []
  | 85 => [0]
  | _ => []


end ToroidalSide85Irreducible
end

section
namespace ToroidalSide85Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 8).all (fun j=> if 8*b+j < gateCount then gateOK gateData coeffId (8*b+j) else true)


end ToroidalSide85Irreducible
end

section
namespace ToroidalSide85Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
end ToroidalSide85Irreducible
end

section
namespace ToroidalSide85Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel
end ToroidalSide85Irreducible
end

section
namespace ToroidalSide85Irreducible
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
end ToroidalSide85Irreducible
end

section
namespace ToroidalSide85Irreducible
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
end ToroidalSide85Irreducible
end

section
namespace ToroidalSide85Irreducible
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
end ToroidalSide85Irreducible
end

section
namespace ToroidalSide85Irreducible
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
end ToroidalSide85Irreducible
end

section
namespace ToroidalSide85Irreducible
private theorem gateBlocks_0_16 (b : ℕ) (low : 0 ≤ b) (high : b < 16) : gateBlock b=true := by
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
  · exact gateBlock15

private theorem gateBlocks_16_24 (b : ℕ) (low : 16 ≤ b) (high : b < 24) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock16
  · exact gateBlock17
  · exact gateBlock18
  · exact gateBlock19
  · exact gateBlock20
  · exact gateBlock21
  · exact gateBlock22
  · exact gateBlock23

private theorem gateBlocks_24_33 (b : ℕ) (low : 24 ≤ b) (high : b < 33) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock24
  · exact gateBlock25
  · exact gateBlock26
  · exact gateBlock27
  · exact gateBlock28
  · exact gateBlock29
  · exact gateBlock30
  · exact gateBlock31
  · exact gateBlock32

private theorem gateBlocks_16_33 (b : ℕ) (low : 16 ≤ b) (high : b < 33) : gateBlock b=true := by
  by_cases bound : b < 24
  · exact gateBlocks_16_24 b low bound
  · exact gateBlocks_24_33 b (by omega) high

private theorem gateBlocks_0_33 (b : ℕ) (low : 0 ≤ b) (high : b < 33) : gateBlock b=true := by
  by_cases bound : b < 16
  · exact gateBlocks_0_16 b low bound
  · exact gateBlocks_16_33 b (by omega) high

private theorem gateBlocks_33_49 (b : ℕ) (low : 33 ≤ b) (high : b < 49) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock47
  · exact gateBlock48

private theorem gateBlocks_49_57 (b : ℕ) (low : 49 ≤ b) (high : b < 57) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock49
  · exact gateBlock50
  · exact gateBlock51
  · exact gateBlock52
  · exact gateBlock53
  · exact gateBlock54
  · exact gateBlock55
  · exact gateBlock56

private theorem gateBlocks_57_66 (b : ℕ) (low : 57 ≤ b) (high : b < 66) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock57
  · exact gateBlock58
  · exact gateBlock59
  · exact gateBlock60
  · exact gateBlock61
  · exact gateBlock62
  · exact gateBlock63
  · exact gateBlock64
  · exact gateBlock65

private theorem gateBlocks_49_66 (b : ℕ) (low : 49 ≤ b) (high : b < 66) : gateBlock b=true := by
  by_cases bound : b < 57
  · exact gateBlocks_49_57 b low bound
  · exact gateBlocks_57_66 b (by omega) high

private theorem gateBlocks_33_66 (b : ℕ) (low : 33 ≤ b) (high : b < 66) : gateBlock b=true := by
  by_cases bound : b < 49
  · exact gateBlocks_33_49 b low bound
  · exact gateBlocks_49_66 b (by omega) high

private theorem gateBlocks_0_66 (b : ℕ) (low : 0 ≤ b) (high : b < 66) : gateBlock b=true := by
  by_cases bound : b < 33
  · exact gateBlocks_0_33 b low bound
  · exact gateBlocks_33_66 b (by omega) high

private theorem gateBlocks_66_82 (b : ℕ) (low : 66 ≤ b) (high : b < 82) : gateBlock b=true := by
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
  · exact gateBlock79
  · exact gateBlock80
  · exact gateBlock81

private theorem gateBlocks_82_90 (b : ℕ) (low : 82 ≤ b) (high : b < 90) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock82
  · exact gateBlock83
  · exact gateBlock84
  · exact gateBlock85
  · exact gateBlock86
  · exact gateBlock87
  · exact gateBlock88
  · exact gateBlock89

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

private theorem gateBlocks_82_99 (b : ℕ) (low : 82 ≤ b) (high : b < 99) : gateBlock b=true := by
  by_cases bound : b < 90
  · exact gateBlocks_82_90 b low bound
  · exact gateBlocks_90_99 b (by omega) high

private theorem gateBlocks_66_99 (b : ℕ) (low : 66 ≤ b) (high : b < 99) : gateBlock b=true := by
  by_cases bound : b < 82
  · exact gateBlocks_66_82 b low bound
  · exact gateBlocks_82_99 b (by omega) high

private theorem gateBlocks_99_115 (b : ℕ) (low : 99 ≤ b) (high : b < 115) : gateBlock b=true := by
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
  · exact gateBlock109
  · exact gateBlock110
  · exact gateBlock111
  · exact gateBlock112
  · exact gateBlock113
  · exact gateBlock114

private theorem gateBlocks_115_123 (b : ℕ) (low : 115 ≤ b) (high : b < 123) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock115
  · exact gateBlock116
  · exact gateBlock117
  · exact gateBlock118
  · exact gateBlock119
  · exact gateBlock120
  · exact gateBlock121
  · exact gateBlock122

private theorem gateBlocks_123_132 (b : ℕ) (low : 123 ≤ b) (high : b < 132) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock123
  · exact gateBlock124
  · exact gateBlock125
  · exact gateBlock126
  · exact gateBlock127
  · exact gateBlock128
  · exact gateBlock129
  · exact gateBlock130
  · exact gateBlock131

private theorem gateBlocks_115_132 (b : ℕ) (low : 115 ≤ b) (high : b < 132) : gateBlock b=true := by
  by_cases bound : b < 123
  · exact gateBlocks_115_123 b low bound
  · exact gateBlocks_123_132 b (by omega) high

private theorem gateBlocks_99_132 (b : ℕ) (low : 99 ≤ b) (high : b < 132) : gateBlock b=true := by
  by_cases bound : b < 115
  · exact gateBlocks_99_115 b low bound
  · exact gateBlocks_115_132 b (by omega) high

private theorem gateBlocks_66_132 (b : ℕ) (low : 66 ≤ b) (high : b < 132) : gateBlock b=true := by
  by_cases bound : b < 99
  · exact gateBlocks_66_99 b low bound
  · exact gateBlocks_99_132 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 132) : gateBlock b=true := by
  by_cases bound : b < 66
  · exact gateBlocks_0_66 b low bound
  · exact gateBlocks_66_132 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 1054:=hi
  have group:=gateBlocks (i/8) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%8) (List.mem_range.mpr (by omega))
  rw [show 8*(i/8)+i%8=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide85Irreducible
end

section
namespace ToroidalSide85Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 85 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 42 2 0 85

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 85 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 85 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=85) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 85 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 42 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide85Irreducible
end

section
namespace ToroidalSide85Irreducible
open ToroidalSide85Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 85)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=85 ∧ b*a/85 < width (gateData id).cap 0 0)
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
  (enum 41 b b (85-b)).map (b::·)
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

private theorem byFirst_65_75 (b : ℕ) (low : 65 ≤ b) (high : b < 75) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_75_86 (b : ℕ) (low : 75 ≤ b) (high : b < 86) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first85

private theorem byFirst_65_86 (b : ℕ) (low : 65 ≤ b) (high : b < 86) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 75
  · exact byFirst_65_75 b low bound
  · exact byFirst_75_86 b (by omega) high

private theorem byFirst_44_86 (b : ℕ) (low : 44 ≤ b) (high : b < 86) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 65
  · exact byFirst_44_65 b low bound
  · exact byFirst_65_86 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 86) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 44
  · exact byFirst_2_44 b low bound
  · exact byFirst_44_86 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [85,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  unfold rootOK at h
  generalize s.reverse = w at h ⊢
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 85 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=85 ∧
      b*a/85 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide85Irreducible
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
namespace ToroidalSide85Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 85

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

end ToroidalSide85Strong
end

section
namespace ToroidalSide85Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 85 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [85,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[85,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [85,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide85Strong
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
namespace ToroidalSide85Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide85Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→85 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 85 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [85,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=85)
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
  change c.sum=85 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 85 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=85)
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

end ToroidalSide85Irreducible
end

section
namespace ToroidalSide85Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide85Strong
theorem shape85 (A : K→Finset K) (mass : (∑i,(A i).card)=85)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide85Irreducible
end
end ToroidalR8Vertical85

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical85.ToroidalSide85Irreducible.shape85
