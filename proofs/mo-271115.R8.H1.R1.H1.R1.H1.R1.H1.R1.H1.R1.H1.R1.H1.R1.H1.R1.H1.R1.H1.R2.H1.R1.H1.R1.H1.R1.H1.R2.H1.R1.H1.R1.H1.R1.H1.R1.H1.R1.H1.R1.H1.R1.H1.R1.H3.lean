import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 90 by 90 board to meet the bounds for rows of size two to four.
The ordinary orders begin with two columns meeting in at most their mean overlap.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
One exceptional profile starts with four columns meeting in one common row.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical90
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
namespace ToroidalSide90Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (90*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 90+15 ∧ 3*(3*t+4*q) ≤ 90+8 ∧ 3*p+2*(3*t+4*q) ≤ 90+1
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

end ToroidalSide90Strong
end

section
namespace ToroidalSide90Irreducible
open ToroidalSide90Strong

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
  if word < 64 then 1 else if word < 73786976294838206464 then 11 else 77

def width (word t q : ℕ) : ℕ :=
  if t < 11 ∧ t+11*q < spanCells word then (word >>> (6*(t+11*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=90-r-2*p-3*t-4*q
  [90-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=90-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 90 ∧ (q=0 ∨ bound < 90*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 90*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 90*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((90*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(90*(e:ℤ)-a*x)+(b:ℤ)*(90*f-a*y)+(c:ℤ)*(90*g-a*p)+(d:ℤ)*(90*k-a*t)+(u:ℤ)*(90*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=90-(a+rest.sum)-2*p-3*t-4*q
  let x:=90-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 90 ∧ (q=0 ∨ bound < 90*u) := of_decide_eq_true ok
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
  have sc : 90*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((90*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 90*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 90*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [90-a,a,0,0,0]) : Wins (a::rest) [90,0,0,0,0] := by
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
  change Wins rest [90-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=90)
    (later : ∀ f : ℕ, f ≤ b*a/90 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [90,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 90-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 90*f ≤ b*a := by
    change score 4 b [90-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((90*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [90-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [90-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [90] [90,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,90,0,0,0] = true)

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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (11*p+((row.coeff >>> (16*(t+11*q)))%65536)))%2048)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (11*p+(((get i).coeff >>> (16*(t+11*q)))%65536)))%2048)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide90Irreducible

end

section
namespace ToroidalSide90Irreducible
set_option maxRecDepth 16000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,2,1,0),(1,1,2,0),(1,2,3,0),(1,1,1,9),(1,1,1,10),(1,2,2,0),(1,1,1,8),(1,1,1,11),(1,1,1,12),(1,1,1,5),(1,1,1,6),(1,1,1,7),(1,1,1,13),(1,1,1,15),(1,1,1,14),(1,1,1,4),(1,2,1,10),(1,2,1,9),(1,1,1,16),(1,2,1,12),(1,2,1,11),(1,2,1,8),(1,2,1,13),(1,1,1,17),(1,2,1,7),(1,2,1,6),(1,1,2,9),(1,2,3,9),(1,2,2,8),(1,2,1,5),(1,3,2,0),(1,1,1,18),(1,1,2,8),(1,2,1,14),(1,2,2,9),(1,1,1,19),(1,2,2,10),(1,1,2,11),(1,1,1,20),(1,1,2,7),(1,2,3,8),(1,1,2,10),(1,2,2,6),(1,2,3,10),(1,1,2,12),(1,2,1,15),(1,1,2,13),(1,2,3,12),(1,1,2,6),(1,1,1,21),(1,3,2,8),(1,1,0,0),(1,2,2,11),(1,2,3,11),(1,3,2,12),(1,2,2,12),(1,1,1,23),(1,1,2,5),(1,2,2,7),(1,2,3,13),(1,2,3,15),(1,3,2,17),(1,3,2,5),(1,2,3,6),(1,3,2,14),(1,3,2,10),(1,2,1,4),(1,2,2,5),(1,1,1,22),(1,2,1,16),(1,3,2,15),(1,3,2,11),(1,1,1,24),(1,3,2,6),(1,2,2,14),(1,1,1,29),(1,3,2,13),(1,1,2,14),(1,2,2,15),(1,2,1,17),(1,1,1,25),(1,3,3,9),(1,1,2,15),(1,1,1,30),(1,1,1,26),(1,3,3,6),(1,2,3,16),(1,2,3,14),(1,1,0,9),(1,3,2,19),(1,3,3,12),(1,3,2,9),(1,3,2,7),(1,1,0,4),(15,30,60,0),(90,1,360,0),(270,360,1,0),(1,2,3,7),(70,1,200,0),(360,450,1,0),(1,2,2,13),(1,1,1,36),(1,1,0,5),(1,2,3,5),(79,142,316,0),(30,45,1,0),(328,518,1212,0),(90,1,315,0),(135,225,495,0),(17,19,1,0),(18,24,1,0),(489,684,1630,0),(270,360,810,0),(468,455,1378,0),(161,256,512,0),(21,20,62,0),(180,360,630,0),(17787,23716,77,139140),(11396,15554,77,90091),(270,270,720,0),(180,225,1,0),(17787,19096,61600,156157),(702,1404,3276,6085),(27,42,1,0),(858,1320,66,7657),(11,16,1,0),(1,1,2,16),(1,2,2,16),(30,36,1,0),(42,54,1,0),(42,48,1,0),(225,270,1,0),(1,2,3,17),(720,900,1440,0),(1,1,1,27),(1,3,2,21),(1,3,2,18),(1,3,3,0),(1,3,2,16),(1,3,3,11),(1,2,0,0),(17,26,68,0),(43,45,137,0),(78,141,360,0),(180,244,644,0),(102,178,382,0),(66,126,258,0),(51,70,191,0),(38,50,1,0),(99,190,350,0),(185,165,535,0),(119,243,476,0),(328,518,1302,0),(45,1,180,0),(45,90,180,0),(56,99,254,0),(227,333,897,0),(244,402,976,0),(60,90,1,0),(450,720,1710,0),(135,270,540,0),(373,595,1421,0),(30,75,135,0),(32,79,142,0),(39,62,147,0),(27,53,107,0),(32,34,1,0),(84,126,285,0),(10,30,50,0),(24,33,1,0),(11,32,53,0),(45,75,165,0),(51,84,198,0),(11,22,42,0),(23,34,57,0),(169,253,507,0),(720,720,2520,0),(158,208,560,0),(372,420,1380,0),(438,608,1460,0),(209,221,746,0),(109,109,383,0),(378,355,1117,0),(316,293,992,0),(270,299,887,0),(185,194,640,0),(468,476,1402,0),(127,135,467,0),(103,153,414,0),(332,385,998,0),(123,141,492,0),(197,287,771,0),(117,134,1,0),(167,232,546,0),(229,311,747,0),(492,508,1479,0),(151,172,674,0),(159,212,588,0),(65,98,228,0),(45,1,165,0),(159,87,506,0),(320,307,947,0),(647,790,1904,0),(176,156,548,0),(39,1,129,0),(167,277,546,0),(229,317,743,0),(471,643,974,0),(155,245,530,0),(202,252,611,0),(123,184,369,0),(468,485,1417,0),(308,363,929,0),(180,270,540,0),(468,491,1411,0),(18,36,90,0),(27,45,123,0),(2,1,14,0),(17,22,71,0),(4,1,32,0),(15,15,72,0),(12,15,1,0),(17,25,66,0),(19,24,76,0),(19,16,73,0),(24,30,90,0),(33,41,126,0),(12,12,48,0),(42,49,132,0),(31,44,109,0),(12,1,60,0),(9,15,45,0),(5,7,1,0),(38,55,147,0),(2,1,15,0),(8,26,46,0),(5,11,26,0),(26,36,93,0),(23,31,92,0),(10,20,34,0),(37,39,105,0),(21,24,63,0),(34,51,123,0),(9,37,55,0),(24,30,105,0),(36,60,156,0),(30,42,1,0),(50,68,164,0),(49,52,155,0),(17,28,62,0),(38,38,101,0),(8,13,30,0),(16,32,56,0),(12,24,42,0),(25,32,79,0),(16,32,51,0),(24,31,73,0),(16,14,48,0),(42,41,125,0),(36,48,1,0),(187,329,810,0),(45,1,225,0),(128,183,566,0),(114,180,489,0),(180,283,736,0),(242,270,996,0),(189,270,756,0),(339,412,1356,0),(177,282,586,0),(267,314,849,0),(128,188,512,0),(294,284,1171,0),(334,538,1397,0),(142,182,519,0),(149,240,483,0),(237,237,706,0),(16796,19912,37468,148429),(249,321,792,0),(270,450,900,0),(135,180,405,0),(141,196,419,0),(3952,4940,76,34581),(16796,19912,40356,148961),(1900,2736,76,17025),(114,146,1,0),(475,671,1734,0),(340,422,1563,0),(476,674,2172,0),(372,636,1476,0),(60,1,240,0),(420,620,1570,0),(585,675,1890,0),(101,219,371,0),(10395,14553,77,81082),(1617,77,10241,14015),(207,357,771,0),(162,234,1,0),(186,239,1,0),(390,452,1011,0),(668,1002,2237,0),(3234,7007,16709,28029),(360,450,900,0),(179,304,719,0),(24640,29414,77,196197),(501,668,1306,0),(258,398,958,0),(219,314,584,0),(35574,41503,77,283284),(129,166,1,0),(183,238,526,0),(771,1028,2116,0),(540,765,1620,0),(184,246,564,0),(142,240,382,0),(180,240,1,0),(1002,1503,2623,0),(335,577,891,0),(11858,17787,41503,106107),(225,315,585,0),(35574,47432,77,296297),(23716,29645,65219,208209),(4697,77,12551,42043),(45,60,1,0),(76,109,233,0),(20,28,75,0),(56,84,195,0),(42,61,133,0),(24,1,78,0),(3744,5460,14664,28705),(120,165,345,0),(54,81,159,0),(79,121,258,0),(1170,78,5616,9829),(67,95,145,0),(97,138,276,0),(4212,5382,78,30889),(2028,78,8112,16849),(40,53,120,0),(49,69,149,0),(4602,5226,78,33853),(5538,7098,14820,42433),(5538,6162,78,40717),(7332,8970,15522,55537),(5460,5304,16302,42745),(75,105,1,0),(1638,2262,78,12169),(390,78,2184,3433),(9,14,1,0),(75,105,165,0),(25,38,63,0),(4524,6084,78,33697),(2496,3120,78,18721),(3822,5616,7878,29641),(115,164,244,0),(6630,9360,14976,51325),(702,1716,3120,6241),(546,78,1950,4681),(29,44,1,0),(1404,2028,78,10921),(264,66,1122,2509),(24964,37446,79,172063),(18723,22594,63595,138172),(450,630,1080,0),(744,1082,1941,0),(281,464,753,0),(9717,14694,79,67783),(23226,23226,77420,170325),(12482,79,43687,96460),(4624,6936,68,36653),(595,781,1779,0),(440,658,1354,0),(540,900,1440,0),(13509,17617,79,92984),(4624,68,18496,38897),(360,450,720,0),(882,1251,1986,0),(496,809,1240,0),(16827,27808,61462,129482),(10744,21488,37051,84294),(4624,68,23120,39645),(360,450,990,0),(450,630,1170,0),(294,441,865,0),(30,1,75,0),(4624,9248,18496,39645),(81,103,171,0),(1920,2560,80,12001),(3520,5120,12160,24321),(2400,3600,8320,16481),(2000,3360,6640,14161),(210,70,1470,1681),(490,980,2450,3781),(18,27,1,0),(17,22,47,0),(800,1440,80,5521),(1120,1440,3120,7521),(4240,5520,12000,29201),(280,560,1190,2171),(19,27,1,0),(65,67,1,0),(78,87,1,0),(63,88,42,0),(720,990,1,0),(240,330,1,0),(464,696,1374,0),(834,1221,2732,0),(315,450,1,0),(900,1170,1,0),(41,52,224,0),(40,60,220,0),(19,25,95,0),(5,10,30,0),(40,46,149,0),(51,62,178,0),(28,27,117,0),(19,31,82,0),(35,50,1,0),(23,38,85,0),(11,26,55,0),(29,39,1,0),(42,63,136,0),(42,50,141,0),(49,62,154,0),(12,14,1,0),(24,34,50,0),(27,41,59,0),(77,98,63,0),(37,39,1,0),(92,107,103,0),(1029,1445,3754,0),(489,815,2387,0),(1197,1480,3860,0),(360,360,1440,0),(210,300,1,0),(652,978,2286,0),(696,1006,2355,0),(147,222,594,0),(625,1057,2068,0),(348,729,1345,0),(759,991,2277,0),(630,900,1,0),(267,361,1,0),(237,385,771,0),(332,382,1124,0),(92,155,351,0),(114,115,343,0),(263,316,1,0),(423,765,1221,0),(628,921,1445,0),(135,225,315,0),(182,251,132,0),(707,943,1100,0),(17464,23236,74,201281),(3480,5336,58,51969),(870,1334,3074,13457),(259,400,321,0),(24642,32856,74,293041),(20202,26418,74,236209),(21090,28638,18648,245089),(11322,15688,17538,133201),(21164,26714,37296,248641),(5476,10952,13690,69857),(4350,6206,58,64961),(661,899,528,0),(999,1449,1194,0),(330,545,635,0),(1998,3108,74,24865),(5254,7030,74,62161),(31746,42698,6216,365857),(20646,29304,22422,241537),(25974,35520,42180,307249),(13320,17390,21830,156881),(5550,9028,9028,65713),(2088,2494,58,31089),(3422,3480,8584,52897),(379,530,136,0),(263,500,410,0),(24642,32856,74,296593),(17094,26714,27306,213121),(754,1102,58,11601),(661,904,271,0),(1179,1566,942,0),(9990,14874,74,126097),(19314,23236,74,227329),(26714,36260,26122,320865),(9990,74,21978,127873),(4060,5046,5162,60785),(28,34,88,0),(30,48,114,0),(94,116,291,0),(37,48,122,0),(62,79,193,0),(40,58,129,0),(18,18,54,0),(2250,3000,75,23401),(825,975,2925,8926),(14,26,1,0),(19,26,80,0),(26,33,75,0),(43,67,148,0),(54,87,170,0),(20,30,59,0),(1125,1350,4350,12301),(375,750,1500,4426),(21,30,1,0),(6,1,15,0),(2250,3000,75,23701),(14,18,1,0),(36,48,72,0),(92,128,208,0),(63,99,144,0),(36,60,90,0),(3000,4125,75,32026),(54,72,108,0),(70,102,126,0),(36,54,84,0),(2400,2925,75,25426),(375,525,75,4051),(2100,3375,5175,23926),(900,1500,2250,10351),(480,480,1440,6601),(86,111,81,0),(46,58,72,0),(126,174,168,0),(69,97,149,0),(73,119,139,0),(56,98,108,0),(1125,1875,75,12976),(3000,4125,75,32476),(525,825,1425,6076),(2250,3750,5625,26176),(750,1500,1875,8851),(1200,1920,60,16501),(720,840,2400,10021),(40,52,80,0),(36,43,63,0),(162,228,276,0),(45,73,79,0),(78,140,156,0),(750,1125,75,8551),(3000,3750,75,32251),(6000,8250,6000,66001),(5025,7125,2475,54526),(1575,2325,2625,17701),(720,1080,60,9901),(60,70,78,0),(80,100,110,0),(56,81,109,0),(28,51,54,0),(3375,4500,75,37576),(1275,1575,75,13726),(2025,2625,3450,22426),(3300,4500,1500,35701),(2475,3525,2850,27076),(4875,6825,7125,54001),(1680,2400,60,23101),(1440,2160,2880,19981),(101,132,63,0),(57,66,60,0),(180,246,154,0),(52,78,58,0),(129,215,152,0),(111,216,129,0),(2700,3375,75,29701),(5400,7200,3600,59401),(3375,4725,900,36901),(3075,4275,2325,33601),(4275,6150,4575,46201),(1320,1680,60,18121),(420,600,60,5821),(154,178,85,0),(56,74,48,0),(130,183,122,0),(28,55,33,0),(51,85,70,0),(3000,3375,75,33226),(1725,2325,75,19726),(3375,4125,75,37051),(3600,5025,3975,40651),(9675,13875,6600,106951),(2400,4425,4200,27976),(1680,2160,60,23521),(720,960,60,10021),(1560,2040,1680,21421),(480,60,720,6601),(129,201,1,0),(269,347,731,0),(97,141,380,0),(380,615,1215,0),(7752,10260,33060,79801),(90,120,1,0),(14136,18392,76,137257),(120,184,1,0),(172,196,1,0),(429,557,694,0),(435,595,890,0),(138,209,326,0),(23104,31768,76,231421),(6536,8512,76,63841),(22496,31008,52820,230357),(85,120,1,0),(274,369,503,0),(23104,31768,76,233017),(17328,23104,76,171305),(375,512,438,0),(335,436,670,0),(23104,31768,76,234613),(6536,8664,76,64905),(31464,47424,33288,322393),(8816,15656,22876,96825),(7874,12028,62,98085),(2046,2790,8618,26475),(2294,2480,6758,29513),(288,369,459,0),(23104,28880,76,233017),(23104,28880,76,229825),(38836,53124,30780,394213),(17024,21888,21432,169709),(45600,65968,59432,468161),(20368,27892,40812,213333),(11532,17298,62,144523),(7874,12400,23622,101123),(129,177,258,0),(204,339,306,0),(1824,2584,76,19153),(41724,56012,25156,422941),(17024,21888,16568,169709),(21736,30400,19760,220249),(13604,19684,20748,140981),(14136,21204,21128,145769),(13454,19220,62,168393),(816,48,4032,13791),(723,924,666,0),(113,148,107,0),(886,1310,972,0),(900,1440,1125,0),(169,304,225,0),(23104,28880,76,235145),(41192,55480,23560,420281),(42104,55784,32376,422409),(72200,118408,101080,755441),(10944,22344,15048,114913),(540,720,1,0),(96,123,1,0),(758,1092,1754,0),(642,952,1838,0),(97,163,293,0),(141,282,344,0),(35574,47432,77,324325),(22176,40579,78617,222223),(6083,6622,18865,60061),(126,162,1,0),(540,630,1,0),(585,826,962,0),(62,83,150,0),(1322,1792,2542,0),(462,660,1078,0),(1182,1850,2743,0),(154,304,385,0),(35574,47432,77,326327),(21098,31339,66759,203204),(19789,30800,48356,191192),(224,244,1,0),(450,540,1,0),(192,242,512,0),(765,1080,1440,0),(1269,1839,2789,0),(488,732,1055,0),(35574,47432,77,328329),(21098,31339,56518,203204),(40579,62601,99715,395396),(630,720,1,0),(585,694,660,0),(1168,1412,1915,0),(597,735,1110,0),(1082,1313,2018,0),(488,732,933,0),(35574,47432,77,330331),(71148,106722,106722,678679),(9394,14091,23793,92093),(216,256,1,0),(413,493,893,0),(1530,1890,2340,0),(450,540,900,0),(373,562,869,0),(1448,2106,2498,0),(792,1421,1607,0),(7777,11627,77,76077),(35574,41503,77,319320),(25949,38962,40579,252253),(53361,77077,83006,510511),(54593,79079,89012,521522),(8192,12288,64,93185),(20160,30848,58688,233793),(8192,8192,24576,98177),(1288,1615,2065,0),(522,632,688,0),(746,1043,1202,0),(24486,33264,77,234235),(28182,41195,38192,273274),(101717,143913,119042,962963),(94710,142065,150920,915916),(88935,142296,148225,865866),(33803,60137,60137,332333),(28672,40960,64,325313),(31104,46656,57920,356097),(22080,36800,54272,261249),(1275,6528,7803,20554),(1938,2349,2282,0),(1428,1788,1632,0),(2520,3960,3060,0),(663,1178,912,0),(1336,2959,2004,0),(156,349,230,0),(23716,29645,77,222223),(27489,31262,77,246247),(78001,102410,63140,731732),(95634,131208,87472,896897),(126280,189420,132748,1197197),(25795,44891,35343,252253),(102564,179487,142373,985986),(17787,35574,29645,174175),(14336,20480,64,163905),(56448,82624,86144,644801),(12928,20992,29440,153089),(41,49,1,0),(98,126,146,0),(64,89,129,0),(37,56,87,0),(6084,8112,78,51169),(7410,10608,17472,64117),(2262,3510,5616,20125),(88,110,128,0),(107,152,192,0),(80,120,185,0),(167,265,332,0),(4836,6084,78,40249),(7410,10608,14274,64117),(3510,5304,8736,31357),(3510,5226,6786,30889),(98,123,159,0),(32,44,69,0),(160,217,313,0),(6084,8112,78,51793),(10140,15210,15210,88921),(114,129,207,0),(45,58,78,0),(202,275,369,0),(3198,3354,78,26365),(234,312,78,2029),(8580,11310,10998,73633),(4368,6474,7566,38845),(5694,8658,9594,50545),(6552,11310,14040,60685),(3510,78,5460,30421),(1386,2574,66,15049),(5742,8976,16302,60325),(858,1320,2574,9373),(36,48,67,0),(269,361,460,0),(4056,5070,78,35101),(2262,3276,78,20281),(9828,12246,6162,82525),(8424,11622,10686,73009),(10062,15210,16614,89857),(7254,11700,12246,65209),(5226,9204,8736,46957),(5082,7260,66,52009),(3894,6072,6864,40525),(4290,6864,10626,45673),(867,1126,1275,0),(1350,1890,2520,0),(1374,1971,2977,0),(1229,1962,2675,0),(37446,49928,79,288509),(17222,24411,33417,135565),(990,1170,1080,0),(702,795,960,0),(1279,1556,2334,0),(321,399,642,0),(37446,49928,79,293723),(37446,49928,79,290247),(26781,39105,35866,212037),(43529,69757,104359,364981),(62410,99856,149784,524877),(18881,37762,44714,164242),(13192,21828,48212,126413),(294,366,726,0),(245,306,515,0),(1995,2660,3095,0),(589,892,1062,0),(31363,35234,79,234631),(56327,71179,38394,430156),(18723,24964,31205,147731),(12482,24964,31205,111233),(8216,12877,12877,65176),(13872,20808,68,127909),(14280,22916,48824,136885),(6120,10608,18360,60589),(2223,3078,57,23827),(57,65,129,0),(47,67,106,0),(69,100,137,0),(1920,2560,80,13601),(2240,2560,80,14881),(3760,4880,6000,26401),(2400,3600,5680,17921),(6400,10240,15360,48801),(840,1400,3150,7211),(79,102,161,0),(144,198,270,0),(74,107,145,0),(3840,4480,80,26161),(3200,3840,3200,21841),(4480,5760,7360,32001),(5440,8560,8960,40481),(2240,3010,70,17851),(2450,3430,70,19531),(2310,3430,6860,19251),(840,1400,2730,7491),(180,321,1,0),(648,1043,454,0),(1536,3545,1012,0),(110,160,1,0),(330,450,1,0),(220,342,172,0),(192,331,195,0),(792,1902,360,0),(810,1752,486,0),(937,2316,654,0),(810,2580,720,0),(99,135,1,0),(68,109,43,0),(149,371,95,0),(175,595,144,0),(2869,6969,1670,0),(18,33,1,0),(56,74,51,0),(76,100,88,0),(72,85,40,0),(70,100,75,0),(38,51,21,0),(90,145,85,0),(151,218,83,0),(111,261,97,0),(166,353,108,0),(67,211,52,0),(1,2,1,18),(2160,3456,72,34345),(720,1152,72,11377),(3240,5760,792,51049),(1,2,2,17),(1,1,1,31),(892,1268,1976,0),(1274,1543,895,0),(826,1383,1707,0),(457,653,418,0),(1388,1635,835,0),(1999,2962,1114,0),(2886,4824,2088,0),(2634,7115,2283,0),(1083,2547,863,0),(53290,85264,73,796723),(38398,55407,73,552246),(34529,58838,7738,506329),(50078,97674,43070,749565),(170528,378359,143883,2544051),(79935,218489,53290,1178951),(15622,73,43070,245719),(153,234,63,0),(613,736,583,0),(265,289,216,0),(288,510,151,0),(923,1193,329,0),(437,674,419,0),(1029,2665,1054,0),(863,2220,564,0),(483,1659,897,0),(411,1604,802,0),(17538,28046,74,245681),(3774,5106,74,49729),(10730,14282,74,139121),(21386,31746,8214,282977),(29970,43290,1850,387761),(34558,64306,13394,473601),(20054,57202,25308,291857),(40404,100714,29082,557665),(38776,129352,30340,538721),(9990,3774,24272,140305),(20424,21534,48470,284161),(1,3,2,20),(270,354,150,0),(62,74,32,0),(270,402,174,0),(225,573,173,0),(192,423,145,0),(112,385,220,0),(147,441,249,0),(24,98,42,0),(16,92,32,0),(3750,5250,75,46951),(3000,3675,75,35626),(3750,4500,75,43651),(2850,4275,2850,35626),(3075,4050,300,36001),(11250,18750,7500,141001),(9600,18075,6975,121201),(6075,15000,6525,80326),(5625,12825,5025,72601),(6075,18225,5400,78301),(3000,8325,2850,38776),(7350,6975,17025,95251),(2250,75,5250,29851),(900,60,3180,15676),(90,360,45,2311),(1,1,1,28),(1101,1280,631,0),(536,602,496,0),(344,545,237,0),(975,1580,664,0),(320,879,508,0),(94,395,172,0),(22496,25384,76,244189),(5624,6156,76,59585),(28880,31768,76,301645),(27588,36784,8740,304837),(12388,14972,11400,132469),(29336,46740,11780,334629),(46664,65816,28044,511785),(58672,106096,33744,678833),(52744,153672,44232,638933),(8816,22724,7752,105337),(15580,44688,34960,201097),(7440,62,23064,115081),(2480,7440,7874,39131),(48,192,48,1121),(4896,16848,4896,100885),(2139,2706,1286,0),(2016,2418,1554,0),(868,1253,656,0),(1682,6728,2614,0),(1890,6930,2970,0),(249,1572,478,0),(33187,39424,61446,334335),(50358,53361,31108,472473),(177870,249018,106722,1813813),(87164,107877,53130,846847),(107030,166551,60907,1099099),(144683,348656,154924,1607607),(84546,188881,87241,924925),(30569,119581,61138,360361),(29645,77,71148,341342),(26880,37120,64,332801),(29760,50368,32960,385217),(1,3,3,15),(10965,32538,10965,195014),(9690,33201,4845,165816),(1,3,3,18),(7752,51,35190,140609),(7752,7752,34527,137957),(5700,24244,38,145315),(2850,38,25726,77104),(491,573,335,0),(344,373,204,0),(250,340,132,0),(204,264,144,0),(154,358,211,0),(86,306,123,0),(315,1155,495,0),(256,833,357,0),(54,297,107,0),(11388,14508,3276,102337),(5382,6006,4290,46645),(12792,17472,7098,116221),(18720,24180,12168,166297),(7488,13338,5148,72073),(8190,22698,15132,89389),(6708,24804,12558,73477),(5148,6336,66,55441),(6534,7986,66,69301),(6732,10296,5148,76033),(3300,4554,4422,36169),(6930,11946,9240,80521),(1782,3894,1848,21253),(7392,26862,26070,104209),(378,1350,1890,6541),(594,1998,1782,9793),(3132,13446,3402,48325),(378,54,1512,5881),(378,756,1512,5881),(1728,1728,8208,27265),(702,54,2808,11077),(126,462,42,2593),(294,1050,42,6133),(1050,4242,1050,21061),(168,882,462,3421),(630,42,4494,13393),(210,630,1554,4573),(90,30,1590,3145),(1,1,1,37),(1863,2342,1154,0),(1307,2097,1100,0),(962,2513,1436,0),(1395,4403,1887,0),(1370,3920,1680,0),(1582,4736,2260,0),(1714,5142,2152,0),(155,780,260,0),(303,1483,537,0),(170,1,580,0),(199712,255881,131061,1630245),(74655,85320,54194,583969),(154603,235025,93773,1294811),(103806,197263,82318,911582),(26702,66755,45030,260701),(29230,98118,49059,284164),(53088,177671,89902,526615),(22515,134853,44951,222465),(30736,31280,68,279753),(23120,32980,10540,228141),(66368,84116,65688,630565),(47872,68884,64192,471989),(29104,71536,23664,308177),(57936,202640,162112,712097),(15776,82620,74120,223719),(36822,127338,41838,477819),(6270,24510,14877,90344),(10488,57,34542,137985),(10488,10488,33915,135477),(26961,37221,96615,354300),(3420,29298,18981,63955),(9861,57,32661,130472),(7923,25536,32034,112289),(322,1564,8050,7646),(1886,6624,7544,32957),(4830,8648,25852,77474),(16192,74934,28014,274803),(1610,46,9154,27358),(4830,4830,26864,80488),(7038,17480,51658,129570),(4324,46,25852,77463),(4200,18900,35,94381),(1680,9660,9660,38545),(1680,35,20440,40833),(560,1680,6965,13883),(24,24,1080,1068),(180,202,140,0),(99,134,86,0),(252,567,324,0),(231,462,249,0),(119,325,136,0),(39,201,67,0),(48,214,80,0),(21,99,31,0),(15040,17600,7360,106881),(3200,4320,2080,23521),(11520,13440,7680,80401),(19520,32000,11840,147441),(8080,17920,12640,69601),(400,4480,1040,5041),(4560,14400,8880,41761),(3840,11520,5760,33841),(2640,14560,6160,24481),(1840,9920,3920,17441),(3360,4200,3360,28561),(6720,8750,6440,56491),(6230,9660,7000,54671),(140,2310,3850,4961),(1680,9100,4060,18901),(1260,11760,3570,14071),(1440,7440,5580,19441),(660,3300,2640,9241),(900,7080,3180,12361),(360,60,1560,4561),(1,3,3,14),(700,3100,650,9741),(600,2550,1350,8851),(600,50,2800,8281),(600,600,2750,8131),(1450,2850,7750,20581),(450,2700,2700,7651),(550,50,2650,7841),(200,800,1600,3441),(120,440,40,2051),(280,1000,40,4861),(160,720,720,2761),(760,4000,2440,13921),(40,40,400,741),(120,240,1120,2181),(80,320,1480,1901),(200,40,2080,4111),(90,780,30,2281),(60,30,1620,1601),(60,60,1590,1571),(141,165,113,0),(210,560,240,0),(162,364,162,0),(9,82,14,0),(7,50,26,0),(65,280,110,0),(33,141,47,0),(17,177,59,0),(13527,16443,9315,86509),(14661,14661,9720,87400),(21870,30618,13851,142318),(5265,13932,7452,40825),(4455,22923,8262,36694),(6561,32805,13122,56863),(729,81,4131,8182),(6696,8712,6048,48817),(6768,11304,8496,53065),(4824,12024,9720,43129),(864,3672,5040,10207),(1368,7128,4752,14617),(2880,11592,7632,28441),(864,7200,5544,11152),(1872,15696,7200,21457),(2646,3276,63,22051),(1071,1575,945,9262),(1260,4914,3843,13483),(504,2394,2457,6301),(3276,13419,9450,36982),(1197,8064,4032,13735),(1071,7812,3906,13483),(315,63,1134,3268),(756,10269,3213,9514),(810,54,3078,9100),(270,810,1080,3106),(864,1512,4374,10180),(324,1674,1674,4375),(594,3564,3564,8911),(756,54,2916,8623),(1134,3510,5616,13969),(1188,8424,5616,16255),(378,54,2754,5446),(180,630,630,2377),(630,2790,1170,8767),(540,2250,1755,7786),(360,45,2520,4969),(360,360,2475,4879),(675,2475,5445,10054),(810,4815,7020,13636),(315,45,2385,4708),(180,1440,2340,3493),(108,648,36,1864),(288,1800,36,5329),(36,36,684,658),(108,108,1944,1918),(72,1044,2088,1945),(72,36,1872,1855),(496,634,390,0),(370,654,318,0),(35,237,79,0),(99,339,113,0),(93,417,139,0),(53,225,75,0),(141,485,173,0),(83,735,245,0),(71,711,237,0),(46330,55186,27962,254529),(4100,9430,5904,28537),(9266,13858,9266,55105),(20418,50430,27306,138745),(14596,72898,24190,104305),(11972,65354,20910,91513),(12874,55842,19926,95121),(1886,82,8446,16801),(1558,20910,11234,19353),(24938,36408,28342,163393),(8806,27528,13764,68673),(888,5994,6438,10417),(3182,20276,13394,31377),(2812,19166,12802,30193),(74,74,3034,3025),(74,16946,16946,16873),(9306,11682,2376,64945),(8382,9966,8382,57553),(11286,15906,1122,78937),(4422,15642,15048,42505),(4158,15114,14454,41185),(528,3828,3102,6073),(1452,8976,5214,15049),(1320,6798,3498,12937),(4158,46134,15378,41977),(1122,19206,6402,15841),(1450,58,4466,13249),(870,4350,2842,8377),(5452,10498,18966,50601),(1218,5626,5626,13225),(3422,16414,16414,38977),(3190,12470,15022,35497),(4118,58,12586,37617),(5104,16182,18386,48985),(3422,21982,13514,37121),(3074,21286,13166,36425),(1102,58,5974,11873),(870,12702,6090,11833),(150,50,850,1617),(350,1050,1950,3817),(1800,3650,15850,21217),(2550,10750,18250,31401),(2350,11050,17750,30801),(950,50,5350,10625),(700,1250,10650,11025),(750,5950,5450,10401),(450,50,10050,10033),(2142,8778,42,26233),(1974,8442,42,25233),(1806,8106,42,24233),(714,42,9282,9249),(714,714,9114,9081),(546,5082,9618,9073),(462,4914,9366,8905),(42,42,714,689),(378,9282,9282,8905),(357,436,426,0),(444,721,388,0),(131,876,292,0),(186,1023,341,0),(381,1058,372,0),(111,351,109,0),(179,1341,447,0),(158,1164,388,0),(137,1257,419,0),(61835,81755,52124,305607),(46895,178533,62001,273652),(43990,176790,70716,274233),(41085,168656,62665,262032),(41583,146495,58598,259127),(8549,83,30295,60488),(7387,71878,35939,64492),(2075,28884,12367,22660),(68704,80636,74480,363357),(34580,51376,48032,196841),(31996,79572,51376,206417),(2736,22572,29336,34098),(22952,129504,64752,171305),(3420,24548,23788,37241),(18696,120992,60496,162793),(1520,76,27208,27189),(988,31844,31844,30857),(456,27892,27892,27665),(1,1,0,6),(23805,28566,23805,136690),(36846,85353,64032,255991),(14697,69276,34638,109159),(13731,67344,33672,107227),(12765,63480,26634,101431),(11799,63480,31740,103363),(3312,37467,10833,27532),(8487,85284,28428,76798),(7038,72381,23736,70036),(18228,19096,62,112407),(15438,19902,1426,98085),(22692,38440,19530,153637),(1,3,3,8),(16988,72168,48112,135843),(15686,75330,50220,134975),(14384,66526,43152,125861),(5518,62,22630,45172),(186,7688,1984,3039),(3782,49352,24676,45571),(1760,55,7370,14645),(5280,5280,21615,43135),(12045,23045,61655,102810),(4510,15235,23980,41196),(12760,39820,64515,116271),(11990,41855,59785,113576),(4895,55,20845,41602),(3190,14905,20460,30822),(165,6050,3300,3851),(935,10670,10670,13861),(495,55,6600,6574),(1100,20735,19910,19636),(5904,17856,48,53446),(5568,17184,48,51437),(5232,16512,48,49428),(4896,15840,48,47419),(912,3072,48,9122),(1968,48,18864,18824),(1968,1968,18528,18488),(816,6672,13344,10081),(2928,19104,38208,35281),(432,4992,9984,7393),(1632,48,17856,17823),(432,8016,8016,6721),(960,17616,17616,17137),(123,312,109,0),(8,79,21,0),(29,195,65,0),(13,112,33,0),(1,51,17,0),(5796,5796,2856,22765),(13944,13776,9072,54517),(5040,5040,3276,19657),(16464,16464,10584,63757),(5628,5460,3612,21505),(3276,8232,4116,16297),(84,2856,1428,1429),(1260,10080,4620,8821),(1092,10248,5124,9157),(13962,16770,14820,61777),(1092,8268,3588,7489),(4056,17004,9516,24337),(3744,18720,9360,24337),(1248,4992,4056,8425),(390,78,4134,4105),(156,2496,2262,2185),(78,2262,2262,2029),(78,2496,2418,2341),(1008,1224,1008,4753),(2376,10224,5112,15697),(2232,9936,4968,15409),(3456,10368,5184,20593),(1944,13824,4608,11881),(864,6696,2232,5833),(504,4320,1440,3817),(648,6264,2088,5617),(66,2178,594,925),(3234,12078,8052,20923),(1518,6798,4026,10561),(2838,11286,7524,19735),(1122,66,3564,7027),(330,3432,1320,2443),(858,7920,3960,7063),(726,7656,3828,6931),(1320,1500,60,7081),(540,60,1800,3493),(540,1080,1800,3493),(1260,2160,4980,8233),(720,2040,4020,5161),(1380,3600,5400,9421),(660,2640,3960,5281),(1260,3000,4920,8581),(1020,60,3360,6619),(1380,4200,6480,9679),(300,2100,1500,2401),(120,1620,1620,1561),(780,4020,4020,6481),(180,60,1620,1585),(60,1200,1200,901),(60,960,900,841),(432,54,3132,3085),(432,432,3078,3031),(756,3132,6642,5887),(702,3240,6480,5779),(648,2808,6102,5455),(594,3024,6048,5455),(378,54,2970,2929),(162,1836,1674,1513),(54,1026,1026,757),(54,1080,972,865),(41,213,71,0),(38,180,60,0),(5,67,13,0),(32,157,55,0),(29,189,63,0),(1955,11730,5865,9776),(1785,10880,4845,9096),(1615,11050,5525,9436),(640,80,4320,4281),(560,5360,5360,4801),(480,4560,4560,4321),(2700,15075,4575,12376),(825,7200,2400,4726),(2250,12075,3900,11326),(2025,13950,4650,11926),(1470,9240,4620,7771),(1330,8960,4480,7631),(1190,8680,4340,7491),(585,65,3510,3466),(520,3965,3575,3446),(65,1300,1300,846),(660,60,3540,3486),(660,660,3480,3426),(600,2340,4680,3481),(1140,3840,7680,6541),(540,2220,4440,3361),(120,60,720,671),(540,3900,3900,3361),(480,3420,3420,3181),(109,459,153,0),(103,447,149,0),(97,435,145,0),(91,423,141,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0xb34f00000000024c39048000000028c3904940000002cd3d14d55c000a30e41251661a00a30e41251661a70b34f45355765b75f,0x0,0⟩,
  ⟨[3],0x16,0x10,0⟩,
  ⟨[4],0x51c92cd3d14d665c,0x15a6b4567acc00000801002004008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d20785072206a9061a057504ba03e902f701e400b0,0⟩,
  ⟨[5],0x31470000000000c51c930000000010620a34f00000014724b3904c000318828c3d15160041c92cd41255764624b34f45359869c,0x2b2d64ac758ab0d60abf5780d01a0340680500b017576ae55b0ac1582b056080100200400801002004003c0780f01e03c0e80500a0140280500a0140280500a0140280500a01756aacd580d01281f83f07e0e81d044088110220440740e81d01e03c0780f01e03c0280500a0140400500a0140280500a0140280500a0140280800a0140280500a0140280500a0140280500a01555eab555aa80e81f83f07e0fc1f83a074110220440881102203a0740e8080100201782f05e03c0280500a014040080100200280500a0140280500a014028050100200400800a0140280500a0140280500a01402805010020040080100140280500a0140280500a0140280500a01402aa9d52aa20fc1f83f07e1a00801e03c0780f01e03c02805010020040080100200e80500a014040080100200400800a0140280500a01404008010020040080100140280500a0140280500a020040080100200400800a0140280500a0140280500a01404008010020040080100200280500a0140280500a0140280500a01404008010020040080100200280500a0140280500a0140280500a01402805550a9f5383404308610c218430740402184308610c2184302004008010020040080100200400801001402808010020040080100200400800a0140280501002004008010020040080100200280500a0140280501002004008010020040080100200280500a0140280500a0140400801002004008010020040080100140280500a0140280500a0140280801002004008010020040080100200280500a0140280500a0140280500a0140400801002004008010020040080100140280500a0140280500a0140280500a01402aa6d4ca9752aa4802002004008010020040080000000400801002004008010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f991f621f150000000000000000000000001ef41ebd1e701e0d1d89000000000000000000001d5d1d1b1cc31c551bc61b2100000000000000001aea1a9d1a3a19c11927187717a6000000001785174316eb167d15f91554149913bd12cb0000129f125211ef117610e710370f710e8a0d8d0c7a0c380bd50b5c0acd0a28096d089c07aa06a205840450,0⟩,
  ⟨[6],0x41890000000000c51ca34000000010624b39000000014828d3d14c000418a30e41251600420a34f45355760524b39049459869c,0x548a8f51aa2d44a8750aa0d40a7e0cc198330660cc1980c0180329f53da794ee9d539a714de9b535a694ce99531a600640c8190320640c8190180300652f0320640c8190320640c80c0180300600ca5d4b69652ba554a6945270560c41582b0560ac1582b0620c41881a0340680d01a0340681880b01602c0500a0ce0640c8190320640c80b01602c0580c0140280580b01602c0580b01602c0580b0160300600ca4d4969252306348a90d20094128250310620ac1582b0560ac1582b0620c418d1f0340680d01a0340680d01a01602c0580b0140280500a014028338670340680580b01602c0580a0140280500a01402c0580b01602c0580b01602c0580b0140280500a0140280580b01602c0580b01602c0580b01602c0651ea3b4728dd1aa334628b8560620780f01e03c0780f01e03c028055160560ac1582b0560ac1582b0140c41880a0140280500a0140280500a01402c0580b0160280500a0140280500a0140280500b01602c0580b0160280500a0140280500a0140280500b01602c0580b01602c0580a0140280500a0140280500a01402c0580b01602c0580b01602c0580a0140280500a0140280500a01402c0580b01602c0580b01602c0580b0174568a5130814482504a0941282502b0140780f01e03c0780f01e0620280551103c0780f01e03c0780f01e0140280500aa200280500a0140280500a0140280500a01402805d0f0140280500a0140280500a0140280500a01402c0580ba1c0280500a0140280500a0140280500a0140280580b01602c05d0d0140280500a0140280500a0140280500a01402c0580b01602c0580b0bc0280500a0140280500a0140280500a0140280580b01602c0580b01602c0580a0140280500a0140280500a0140280500a01602c0580b01602c0580b01602c05d0ca1742a84802a1007c0f81f03e07c0f802000004008010020040080100200000000000000000010020040080100200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210f20cd206a000000000000000000000000204920121fc51f571ec8000000000000000000001e9c1e5a1df71d7e1ce41c3400000000000000001bfd1ba51b371aa81a031948187700000000184b1809179b1717167d15cd1507142b13390000130d12b5124711b8111310580f870ea00da30c9b0c640c010b880aee0a3e0978089c07aa06a205840450,0⟩,
  ⟨[7],0x31480000000000841892c00000000c51ca30f00000010624b3904800031482cd41251600318930e41251660420b34f45355765b,0x507a0d41682503a05406804ff9fd3f67e4fb008010024fa9f33e27bcf69eb3d279cf29e33c27781d03a0740e81d03a01c03807024048090120240480380700e01c024ee9db3b275cea9d20a4148520a414a740290520a67381602c0580b01602c030038079cc0580b01602c0580b00c00e01c038070173940b01602c0580b01602c01c0380700e01c03ce49c738814ce19c137e6f028051374198330660cc198280500a00c8190320640c8190320a00600c0193700c8190320640c8190320640600c0180300600b01602c0580b01736c0b01602c0300600c0180300380b01602c0580b0160300600c0180300600c0180300380700f36a6ccd89af35a6acd405134c2e85d0ba174310280513481d83b0760ec1d83b0760a0140289a20640c8190320640c81903202c0580c0180280580b01602c0580b01602c0580b0160300600c0180280580b01602c0580b01602c0580b0160300600c0180300600a01602c0580b01602c0580b01602c0580c0180300600c0180300600a01602c0580b01602c0580b01602c0580c0180300600c0180300600c01934267cce99b33265cca0560c40d01a0340680d01a06202c05cc90340680d01a0340680d03101602c0580a0140280501a0340680d01a01602c0580b0160280500a01402c0580b01602c0580b01602c0580b0160280500a01402c0580b01602c0580b01602c0580b0160300600a0140280500b01602c0580b01602c0580b01602c0580c0180300600a0140280500b01602c0580b01602c0580b01602c0580c0180300600c0180280500a01402c0580b01602c0580b01602c0580b0160300600c0180300600c01932263cc6005316624c398407c0f802001304008010020040080100200800000980004008010020040080100200000000000000000000000000000000000400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ede1ea71e4f0000000000000000000000001e391e0d1dcb1d681cef000000000000000000001cce1c971c4a1bdc1b581ab300000000000000001a871a4519e2196918cf181f1759000000001738170116a9163015a114f1142b134f125d0000123c11fa1197111310790fc90f030e270d350c2d0c010ba90b300aa109fc094108700789068c05790450,0⟩,
  ⟨[8],0x210600000000004314724000000008418828c0000000c51ca30f44000210724c3d14d50021482cd3d14d55c31ca30f45355765b,0x12fe5f4bd9792ee5d4b99712dc040080132da5acb49672ca58cb095f2b8240480901200280500a044088110220140280500a01656cac9572aa54ca894f29a52ca494728821042084108118040080100901202404809004008010020040220440881102204402004008010020059432800e49f93d2740e82193926c290520420840e01602c0580b01602c0840380700f268090120240480901200e01c038070092664c012024048090120240480380700e010020040180300600c02404809012024048038070080100200400925e4b49592924c10c920660cc198330420840e81d03a0740e81d04208410c9102c0580b01602c0580b00c01801c0380b0160580b01602c0580b01602c0300380700e01c0580b0180300600c0180300600c01801c0380700e01c0380b0160300600c0180300600c0180300380700e01c0380700e01c0580b0180300600c0180300600c01801c0380700e01c0380700e01c0249091f23a46c8c0520a2458330660cc1983b0500a24548903a0740e81d03a0a0140280432200c8190320640c8190320a00600c0180300580b01602c0580b0320640c80c0180300600c01802c0580b01602c0580c0180300600c0180300600c01801c0580b01602c0580b0180300600c0180300600c0180300380700e02c0580b01602c0580c0180300600c0180300600c01801c0380700e01c0580b01602c0580b0180300600c0180300600c0180300380700e01c0380700f21e4300390b21241c829020080000100200400801002004010000012000080100200400801002000000000000023f8010020040080100200400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c971c6b1c290000000000000000000000001c1e1bfd1bc61b791b16000000000000000000001b001ad41a921a3a19cc19480000000000000000192718f018a3183517b1170c165100000000163b160f15c2155f14db1436137b12aa11c3000011ad1176111e10a510160f710eb60de50cfe0c010be00b930b250aa109fc094108700789068c05790450,0⟩,
  ⟨[9],0x10c500000000000210620000000004314724b00000008418828d3c00000c520b35049400110724c3d04945821892ce41251661a,0x47e8fb1f23dc7a8f203c0700e8f11de3b4758e91ce394718e002404809082104208090120240680d8df1ba36c6c8d71aa34c688ce0dc1b83706c0140400809a0dc1b83700a020040080100540a81502a05404008010020040088cd196324630580b2314618c00b01602c0901202404804a01002005022044088110220100200500a0162f811022044088110220100280500a01402c5e022044088110220440880500a0140280500a0162ec5c05916e2d45903606e2c0420841082e01b03606e2b8120240480901202406c03804009158090120240480901202401c020040080100600c0240480901202404809012008010020040080100600c00e01c0380700e01c0380703601002004008010020040180300380700e01c0380700e01c0200400801002004008010028058ab152298520431482e05c0b80741082103a0740e81d03a074108210431440b01602c0580b01604201c0380700f1422781602c0580b01602c0581080700e01c038070180300600c0180300601602c01c0380700e01c038070180300600c0180300600700e01c0380700e01c038070080100600c0180300600c01801c0380700e01c0380700e01c020040080100600c0180300600c01801c0380700e01c0380700e01c020040080100200489c00e26c4c897128030028931200f81f03e07c0100000000400801002004008010040000000088e00400801002004008010020000000000000000000000000008010020040080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a241a0319cc000000000000000000000000000019b6198a194818f00000000000000000000018e518c4188d184017dd17640000000000000000174e172216e01688161a158b14e600000000000014c5148e143613bd132e127e11b810dc000010d110a510580ff50f710ecc0e1c0d560c7a0b880b720b300acd0a5409ba090a084407680676056e0450,0⟩,
  ⟨[10],0x840000000000010c51c000000000210620a00000004314724b34000008418930e4530000c620b39049458114828d3d14d55d9,0x111a22c44048090124438851062043f87c0380700e87b0f00700e01c03809c3b8750e61c43786d0d61a433012024068470821040480901a0340684708e11c2380901a0340680d01b0ca1885b0610c2178300600c01b83706e0d4040080101342684d06e020040080100200a0140280500a008010020040080120500a0140280500a008010020040090120261703685b0b01282a0b62304602a0540a81282504a0941282a00801402c2b022044088110220440200500a01402c2a022044088110220440880500a0140280500a01c03c2902a0540a81502a0540a80500a0140280500a02003807008010020040080100201500a0140280500a014040080110a21381b84d0961202c03606e118420841081181b03606e110120240480901202401c02004009086100120240480901202406c020040080100200c83e0480901202404809012036010020040080100200c00e01c0380700e01c03807022010020040080100200400a0300380700e01c0380700e01c02004008010020040080100280500a0300380700e01c0380700e01c02004008010020040080100280500a0140280383d0760e00600506c0f81f03e07c0100200506a0c81f03e07c0f8020040080141800200400801002004008020000000000082e00400801002004008010020000000000000000000000000000000000000080100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017e317b7000000000000000000000000000017ac178b1754170700000000000000000000000016f116c51683162b15bd000000000000000015b21591155a150d14aa143113a2000000000000138c1360131e12bb1237119d10e21011000000000ff00fae0f560edd0e430d930ccd0bf10aff0af40abd0a6509f7096808c308080737065005530440,0⟩,
  ⟨[11],0x430000000000000841800000000010c51c900000000210620a30000004314828d3d20000851ca30f45354110724c3914d55d9,0x82c1442885582b05209820040082090200400801202482304207c0e81b0300780f01d02e0500f01e0380700e07c0f81f00f01c0380700e0270260440780d016024038040f004809012104208410120240480901a11c238470820240480901a0340681702e05c0b8170120240680d01a034068308020c0184000b60c0180307fe0dc1b83704c0140400802a0540a81502a01404008010021ff01502a0540a81502a02004008010020043fd7f80500a0140280500a00801002004008012024020047f60500a0140280500a00801002004008012024048097f40a9fcbf80840a8153f70901201282a0540a9fb01102204408811054010020057ea0440881102204408804008014028057e8fcc08811022044088110540100280500a0140280700e01c08811022044088110080140280500a0140280500e01c03804008010020040080100280500a0140280500a0200400700e01c02004008010020040080140280500a01402805010020040087e4fc5f8003004fbdf73ed7d8018010027d607c0f81f03e00801002004fa8008010020040080100400000000000fa4008010020040080100200000000000000000000000000080100200400801002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000161515f40000000000000000000000000000000015de15b2157000000000000000000000000015651544150d14c0145d000000000000000000001447141b13d913811313128f00000000000012841263122c11d4116610d710320f6c000000000f560f1f0ed20e640de00d3b0c800baf0ac80abd0a910a4409e1095d08c308080737065005530440,0⟩,
  ⟨[12],0x20000000000000431400000000000841880000000010c51c92c000000210624b3900000441892ce4125000c620b390494598,0x333e87ce1141c83908a0e41c839092f99f2be40300600c3e30300600c018040f89f081803006010020040f81efbde7baf701e80d01e03dedbda01a03c0780f01e0f81f08b01e03c0780f01c0381f03e07c0f80780f01e0380700e01c0f01e3d90780f01e04d09a19404009012f602084107802004809012025eb81702e05c0b8090120240480901af59ea81702e05c0b8170120240480901a03406bd47a605c0b81702e05c048090120240680d01a034068307a416c130267a20dc1802604c098088110220440882600a01402bd002a0540a81502a01402805010021e7bce02a0540a81502a054028050100200400879af300a81502a0540a81504c0140400801002004008008010020040b20500a0140280140400801002004008010024020040080100280500a014028050100200400801002004009012025e5803004f29e4bc800c008013c703e07c0f806004008010010020040080100200800000000001e33c5002004008010020040100000000000000788f0c0080100200400801002000000000000000000000000000000000004008010020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000013f513d4139d00000000000000000000000000001387135b131912c10000000000000000000012b61295125e121111ae11350000000000000000111f10f310b1104e0fd50f3b0e8b000000000e800e540e120daf0d360c9c0bec0b260a4a00000a2909e7098f0916087c07cc0706062a05380430,0⟩,
  ⟨[13],0x21000000000000431470000000000841882800000010c51c930e00004314828c3d24c00c51ca34f494598,0x1302604c0981502a3c204809c1382404e09c1383278209c138270640c8193c077eef80700e026ef40700e02604c09bbc1120380981302604c0c05a0b41680981302604c0c0180300f41e83d07aeec2580901a034238470120340680d01a12c2584b01a0340680d01e03ddd0220440881100d01a0340780f01e03ddc82e05c0b81700d01a0340780f01e03c0780e770edc1302d06e0dc1302d05aed9da84d070098040080100540a81502a05404008010020043b40280500a0140280200400801002404bb37640500a01402805013008010020048090120242cbb17600500a0140280500a008010020048090120240480900a0140280500a05c0b81702e020040090120240480901203406baf114009d73ad00c0080101f03e07c03002004008008010020040080200000000000758004008010020040080200000000000000eac00801002004008010020080000000000000000000001d5001002004008010020040000000000000000000000000000000000000000000000034068000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b311870000000000000000000000000000117c115b112410d700000000000000000000000010c1109510530ffb0f8d00000000000000000f820f610f2a0edd0e7a0df60d5c000000000d510d300cf90ca10c330baf0b0a0a44097300000952091b08ce086007d1072c0666058a04980390,0⟩,
  ⟨[14],0x10600000000000314724000000008418828c00000210724b3904c00841ca30e453557,0xe4248490920e424849092144288180300600c018030080103a903006010020040091d408803008010020048090123a774c15c0780f01e22c0780f01e03c0703e07c03c0780f01c0380702e05c0b80780f01c0380700e01c1182304601e03c0700e01c038070130260e016ba505a0b42c3a4746160168090120240a0140280500480901202404ba202e05c0b81701202404809012035d0ba002e05c0b81702e024048090120340680d73ee780b81702e05c0b8090120240480d01a0340680d00ae75ce39b044088110220440240480901a0340680d01a03c0788a004e6801802004e640f81f00c008010020020040080100200401000000001cc0010020040080100400000000000001cb80100200400801002008000000000000000072ce5400801002004008010020000000000000000000000000000000000d01a00100200400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f090ec700000000000000000000000000000ea60e6f0e220dbf000000000000000000000da90d7d0d3b0ce30c750bf10000000000000bdb0baf0b620aff0a8609ec093c086b00000855082907dc076e06ea0650059504c403dd02e0,0⟩,
  ⟨[15],0x4500000000000110620000000004314724b0000010c620a30f4400841892cd412557,0x98e502604c0a81501382404e09c1382404e09c13832064e4c1382704e0c81903208ae480700e01c0380700e02604c4480e01c04c098130261684280e02604c098130300602805001c04c098130260600c018030e45c803d07ae3dc702f01203406b8d71812c0480d01a03406b8b0440881100d01a0340680d01ee28110220440880680d01a0340780f01ee25c40220440881100d01a0340680f01e03c0780f70ee19c282e05c0b81700d01a0340780f01e03c0780e01ce10013830060080138270201801002004e01bf81f03e00401000000000008010020040080200000000000000df8008010020040080200000000000000001beb7c0020040080100200401000000000000000000001a0340020040080100200400800000000000000000000000000000000000000000000340020040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd50d9e00000000000000000000000000000d930d670d250ccd000000000000000000000cc20ca10c6a0c1d0bba0b410000000000000b360b150ad30a7b0a0d098908e408290000081307e707a5074206c9063a058a04c403dd02e0,0⟩,
  ⟨[16],0x20000000000000841c000000000210620a0000000c51c92ce40004314828d3d2516,0x660cc1141c8450720e41c84508a0e41c839092124098180260600c0180260600c018030081bd8180300600c020040080440180300600c020040080100246f4de42bb7809e0340680d6eedd80680d01a03c078220440880680d01e03c0780f6ea0b81702e01a03c0780f01e038073746e60b81702e01a03c0780f01e0380700e01cdc9b8b7008c1182300f01e03c0780e01c0380700e026009b7802004db803002004009b6b6c03e018010000000000080100200400800000000000006d6004008010020040100000000000000000da9b48010020040080100400000000000000000006d0d9db3001002004008010020000000000000000000000000000000000001a0010020040080100000000000000000000000000000000000000000000000000000010020000000000000000000000000000000c65000000000000000000000000000000000c4f0c230bd60000000000000000000000000bc00b940b520afa0a8c00000000000000000a6b0a3409e70984090b087107c1000007b60795075e0706069806090564049e03c202d0,0⟩,
  ⟨[17],0x31400000000000c51c900000004418828c38000210828c3914d6,0x1442a8550a21542a88710e08010020040080100240480801002004809012027040080100240480901382704ed942780f01e03db200f01e03c0780e6c62000780f01e0380700e6c41182300f01e0380700e01c04db084608c03c0780e01c0380701302604db035f0a01400780e01c0380701302604c0981800400801802004009af35d03e018010000000000080100200400800000000000006b80040080100200800000000000000006b6004008010020040100000000000000000001ad3596b0004008010020040000000000000000000000000346aed58008010020040080100000000000000000000000000000000000000000000000004008010020000000000000000000000000000000a700a3900000000000000000000000000000a1809e1099409310000000000000000092608fa08b8086007f2076e06d40000000006be0692063a05cc054804ae03f303220230,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x8000000000000218800000000110620b34000210624b390495,0x2a35504e0c81382704e0c81903204e09c138320640c82284501c0380700e0260380700e02604c09b5401c0380981302604c0c3530a00380701302604c09818030061a93516a00380981302604c0c0180300601000200407c01002004d3c030020000000034e69a07c008000000000000000200400801002000000000000000034c696004008010020080000000000000000000d29a4801002004008010000000000000000000000000d21a3b4600200400801002000000000000000000000000000000000001a28010020040080100200000000000000000000000000000009000000000000000000000000000000000008ea08a80850000000000000000000000845081907d7077f07060677000000000661063505f305900517047d03cd03070220,0⟩,
  ⟨[19],0xc51c92cd3d1,0x4008010060040000000068800400000000000000010020040000000000000000002004008020000000000000000000001002004008000000000000000000000000002004008010020000000000000000000000000000010020040080100200000000000000000000000000000003cf0398034b02e8026f01e0013b0080,0⟩,
  ⟨[20],0x51c92cd3d1,0x343004000000006840180000000000000001002004000000000000000000200400801000000000000000000000100200400800000000000000000000000068200400801002000000000000000000000000000340002004008010020000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[21],0x51c92cd3d1,0x33f0040000000067c018000000000000033d678004000000000000000000200400801000000000000000000033b00200400800000000000000000000000067400400801002000000000000000000000000000339670004008010020000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[22],0x18828c390,0x30000000000000066e004000000000000000000200400800000000000000000000080100200000000000000000000000019b00100200400000000000000000000000000066a0040080100200000000000000000000000000000002f4029c022e01aa01100060,0⟩,
  ⟨[23],0xd,0x10020000000000000000000000000000000010,0⟩,
  ⟨[24],0xd,0x10020000000000000000000000000000000010,0⟩,
  ⟨[25],0xc,0x20000000000000000000000000000000010,0⟩,
  ⟨[26],0xc,0x20000000000000000000000000000000010,0⟩,
  ⟨[27],0xc,0x20000000000000000000000000000000010,0⟩,
  ⟨[28],0xb,0x10,0⟩,
  ⟨[29],0xb,0x10,0⟩,
  ⟨[30],0xb,0x10,0⟩,
  ⟨[10,9],0x100000000000004418000000000214728d0000000851c92ce40000210728c3904d5,0x480504a014028050220140280500a0140380766801c0380400808c038070080100200466608c09007008010020040080119933102201c0380400801002004008010028210420740600c00e01c0e81d01801c0380700ecc01180c00e01c0380700e01d9780c01801c0380700e01c0380700ecb80600c01801c0380700e01c0380700e0100232d0180300600700e01c0380700e01c038040080100200200001800000000018030010000000000065801803001000000000000000019580600c01800000000000000000000019500600400000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c23000000000000000000000000000000000c180bec0baa0000000000000000000000000b940b5d0b100aa20a13000000000000000009fd09c609790916089d0803075300000000073d071106c4065605d20538048803b702d0,7⟩,
  ⟨[10,10],0x210000000000110624b0000000441892cd4000010c624b34f494,0x500a0140280500a01c0e00700e0100e00700e0100200465207003807008010020040080480900700e01002004008010020040420740600c00e0740600c00e01c03b2803a0740600700e01c0380764e0700600c00e01c0380700e01c03b260500300600700e01c0380700e01c0380464ac900600c01801c0380700e01c0380700e010020040040080000000c018000000000019180600c004000000000000032200c018008000000000000000000190806004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a650a390000000000000000000000000a2e0a0209c0095d08e4000000000000000008d908ad086b0808078f07000650000000000645062405e2057f0506047703d2030c0230,8⟩,
  ⟨[11,9],0x214000000000110624b0000000841c82cd3c000210724b390494,0x200432001002004809008c7c0200400a0940200400a01402b1e04a0100200500a0140280563a0540a80400a0140280500a0140431c03608c0380700ec6c1180700e01c0380404608c0380700e0100200463408c0900700e01c020040080100231902401c0380700e010020040080100200463001c0380700e01c02004008010020040080140280600001800000000018030060000000000000c0180300000000000000000c5c03006000000000000000000000010cc580100000000000000000000000000000018a8020000000000000000000000000000000000000018a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa70a700000000000000000000000000a650a3909f70994091b0000000000000000090508d9088c083407bb072c0687000000000671064505f80595051c048203d2030c0230,7⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,10],0x10c00000000000c520a00000000318828d3c00010c620a34f453,0x80100200482c0080101600400801402b130580100200500a014028110220100200500a0140280500a08c0380762408c0380700e01d8882300e01c038070080118802304601c038070080100200461e0480900700e01c0380400801002004008c398680700e01c0380700801002004008010020050040180000000c018000000000000300600c000000000000000300600c0000000000000000000618c2c010000000000000000000000000000c280100000000000000000000000000000000000061200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c0099f0000000000000000000000000000097e094708ef0881000000000000000000000860081e07c6075806c9062400000000061905f805b6055e04f0046103bc03010230,8⟩,
  ⟨[11,11],0x8000000000004418900000000210724c3800000851ca30e453,0x100200202c0080100282c0080100280500a044088040080140280500a0141180704201c0380703808c0380700e01c0201c04601c0380700e010020046100480900700e01c038040080100200460e0480380700e01c03804008010020040080100100000c01800000000018030000000000000060c01803000000000000000000018280600400000000000000000000000018200200000000000000000000000000000000010cc0c00000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000008be000000000000000000000000000008b30887084507e20000000000000000000007cc07a0075306f0066c05d200000000000005bc0585053804ca044603ac02f10220,9⟩,
  ⟨[12,8],0x314000000000210724b0000000851c92cd3c000210724c390495,0x1e02f01a05c0680d01a0341a80506a014040086040d4028080100200430102a0140400801002004008600050028080100200400801002404825054bfc128040080117f02500801002004008bf4128250080100200400a0157e011022010020040080140280500abec088110080100200400a0140280500a0157d2f9008010020040080140280500a01402808010018010060040080100600c004000000000000300600c00000000000000002f800c0180300100000000000000000002f700000400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae90ab20000000000000000000000000a9c0a700a2309c009470000000000000000093108fa08ad084a07d10742069d000000000687065b060e05ab0527048d03dd03170230,6⟩,
  ⟨[12,9],0x10c00000000000c520a00000004318828c3800010c620b34f454,0x1781701a0357b0050100d4028080100217a83500a020040080100217a01400a02004008010020040095e606c020045e40940200400801178825008010020040080157802502201002004008014028055de044088040080100200500a014028055dcbb4020040080100200500a0140280500a02001006004008030060000000000000c01800800000000000005d80180300600000000000000000002eb00c0180080000000000000000000000005d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cb09aa00000000000000000000000000000989095208fa088c000000000000000008810860081e07c6075806d4063a00000000062f060e05cc057404fb046c03c7030c0230,7⟩,
  ⟨[12,10],0x4000000000008418900000000214724c3800000851ca30e413,0x1a0d80283600a0200403600a020040080100540a805010020040080100200d80405806c020040080b01280400801002004058094020040080100200500aba408811022010020040080140280500aba008811008010020040080140280500a01402802004018010000000000300600000000000000b9c0300600c00000000000000002e600c0180300000000000000000000002e500000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c9000000000000000000000000000008b30887084507e20000000000000000000007cc0795074806e5066105c700000000000005b1057a052d04bf043b03a102f10220,8⟩,
  ⟨[12,11],0x314800000000210624b3400000841c930e412,0xd80280806c014040080100540a8050100200400801008c0dae40360100202c03601002004008b8c160250080100200400801571011022010020040080100280500ab8408811008010020040080140280500a0140100200c008000005c0018010000000000000300c01800000000000000005be00c0300600000000000000000000005bc0180000200000000000000000000000000016e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000794075d07050000000000000000000006ef06c30681061e05a50516000000000000050004d40487042403a0030602560190,9⟩,
  ⟨[12,12],0x11060000000000c520a3000000431882cd3d2,0xa0d80280801005402808010020040230360101601b008010022dc05806c02004008010022db04a044020040080100200500ab6808811008010020040080140280500a0080100200000c030020000000000300c00800000000000002d900601803000000000000000000016c00600c0080000000000000000000000002d70000000000000000000000000000000000000016b0000000000000000000000000000000000000000000000006d906ad066b000000000000000000000000064a061305bb054d04c900000000000004be049d045b0403038a02fb02560190,10⟩,
  ⟨[13,7],0x100000000000004314000000000214724b0000000c51c92cd40000314724b38f453,0x480f42780e01c0b80700e01c038168080700e004009012b540a008012024048095a8194040090120240480901ab4c0b808012024048090120340680d5a40a8132d1022014028055a00440280500a01402acf02a0540280500a0140280859c0540a82a00a01402805010020042cd02a1640a80500a0140280801002004008598b2c0201400a0140280500a0200400801002004009594008012c900c0080100259000400800000000002c700200400000000000000000020040080100000000000000000002c658a004000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb5000000000000000000000000000000000baa0b890b520000000000000000000000000b3c0b050ab80a5509dc000000000000000009bb0984093708d4085b07cc071c0000000006fb06c406770614059b0501045c03a102d0,5⟩,
  ⟨[13,8],0x21000000000010c620a00000008418828c38000210620b34f453,0x2c407a0b80700e01c0b41c008012b0c1c00801202404ac20280200480901202404ac102e020048090120240480d01a094152c000801402abf0080140280500aaf81a80500a0140280500aaf40a81500a0140280500a020042bc02a1640280500a01402808010020042bb0080540280500a0140280801002004008010018010060040080100600c000000000000180300000000000000000ae8030060020000000000000000000572018008000000000000000000000000000ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0d09e100000000000000000000000009d609b50973091b08ad00000000000000000897086b082907d1076306df064500000000062f060305c1056904f0046103bc03010230,6⟩,
  ⟨[13,9],0x800000000000841c900000000314724b3800010c620a30f453,0x1c0395b8080700200480956c0e00400901202404ab502e020048090120240480d04a01002836008014028055680100280500a01402ab306a0140280500a014028085640540a80500a01402805010020042b15600100a80500a01402805010020040080100080300200401803000000000002af00c01800000000000002ae00c0180000000000000000000ab4030010000000000000000000000000ab15580000000000000000000000000000000000055400800000000000000000000000000000000000000000aa4000000000000000000000000000000000000000000000000009160000000000000000000000000000090008d40887082400000000000000000000080307cc077f071c06a306090000000005fe05dd059b054304d5045103ac02f10220,7⟩,
  ⟨[13,10],0x4314800000000210624b3400000851c92ce412,0x600c004009060020048090120500a0080120240480901209402025008014028360080140280500aaa01b00400a0140280500a0155381502a0140280500a01402808010a980a80402a0140280500a014040080100200100200c01800000000018030000000000000054a0180300000000000000000a90030060000000000000000000000546a8801000000000000000000000000000000150802000000000000000000000000000000000000001500000000000000000000000000000000000000000000000007c507a4076d07150000000000000000000006ff06d30691062e05b50526000000000000051004d9048c042903b00316026601a0,8⟩,
  ⟨[13,11],0x21070000000010c520a3000000441892cd3d2,0x30010098040090120500a008012024048090540940200504a0100280500aa7c1b00400a0140280500aa780a80400a0140280500a0140429d02a0100280500a014028050100200400200c0080000000c018000000000014e00600c000000000000000029b00601800000000000000000000014d0010040000000000000000000000000002990040000000000000000000000000000000000014c29700000000000000000000000000000000000000000000070506d9068c0000000000000000000006810660062905d1056304df00000000000004d404a804660403038a02fb02560190,9⟩,
  ⟨[13,12],0xc50000000000841c92c000000314828c3d1,0x9804009028020048090120940202500801402a9604a0100280500a0154a8110080140280500a01402a9402a0100280500a0140280501002149802000018010000000014900600c000000000000014880600c000000000000000000052001801000000000000000000000000051ea380100000000000000000000000000000000028d51800000000000000000000000000000000000000000062405ed00000000000000000000000005d705ab055e04fb048200000000000000000461042a03d2036402e0023b0180,10⟩,
  ⟨[13,13],0x4300000000000314828000000210724c391,0x2004009012a2c0200504a0100280500aa280d80400a0140280500aa240200400a0140280500a0140428800400c01000000a1c01002000000000000060180100000000000000000a18018020040000000000000000000000a140180200000000000000000000000000000028450600400000000000000000000000000000000000000058a056900000000000000000000000000000548051104b9044b00000000000000000435040903bc035902d5023b0180,11⟩,
  ⟨[14,7],0x21000000000010c51c900000008418828c38000210724b34f412,0x428180a00600c0180120bc0680d02e0bc0680d01a12c1780d01a0340780f0440880680d01a03c0780f01e0d41328200a0140428100a014040080100540a80501002004008010a000a0140100200400801002404a7f028050040080100200400901202404a7e0280140a0080100200400901202404809012018010060040080127d002004000000000013e006002004000000000000027b00200400800000000000000000013d0010020040080000000000000000000000004f200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ec09c000000000000000000000000009b50994095d091008ad00000000000000000897086b082907d1076306df064500000000062f060305b6055304da044b03a602f60230,5⟩,
  ⟨[14,8],0x10c000000000008418900000004314724c3400010c620a30f3d1,0x13c03e0300601782f0b00bc0680d0960bc0680d01a03d3b82201a0340680d01e03c0782606a01402a7600a014040084ea014028080100200427402801404008010020040094e69c80a00501002004008010024048094e205002808010020040080120240480901200803002004018030000000000000600c018000000000000000600c01800000000000000000009c00080100200000000000000000000009bc000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091b08fa000000000000000000000000000008e408b8087608130000000000000000080807e707b007630700067c05ed0000000005e205c1057f052704b90435039002eb0230,6⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,9],0x4000000000000318800000000210620b3400000851c92ce412,0x301941780d4dc1601780d01a0353682201a0340680d01e03c1a80506a014028084d8014028080100213580500a020040080100213526902801404008010020040090129a13381400a02004008010020048090120240100200c01800000000018030000000000000000c01803000000000000000000180300100000000000000000000004cc000008010000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084500000000000000000000000000000000082407e2078a0000000000000000000007740748070606ae063505a600000000000005900559050c04a90430039602e60220,7⟩,
  ⟨[14,10],0x21070000000010c520a3400000441882cd3d1,0x4ca0bd3202f01a0353182201a0340680d01e0981a80500a0d4028050100213103000a014040080100213081400a01404008010020040094c097c0a01400a020040080100200480901200803002000000030020000000000000c01800000000000000004bc01803006000000000000000000025d002004008000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fa06ce06810000000000000000000006760655061e05c6055804c900000000000004be0492045003f8037f02f0024b0190,8⟩,
  ⟨[14,11],0xc600000000008418930000000314724c3d2,0xf01780d02e0240680d01a0341300506a01402808054014028080100200a81500a014040080100200425c4b605002805010020040080100240480200400003002000000000060040000000000000003006000000000000000000000600200400000000000000000000000025a0040000000000000000000000000000000000004225900000000000000000000000000000000000000000000062405e200000000000000000000000005cc05a0055e04fb047700000000000000000456041f03d2036f02eb02460180,9⟩,
  ⟨[14,12],0x840000000000431882c000000214728c391,0x1e02f0120340680d04c0d4028054b00a8028050100201a82a00a014040080100212ba56028014028080100200400801200801003004008000000060180100000000000255006018010000000000000000095003006002000000000000000000000094c010000000000000000000000000000000002524a20000000000000000000000000000000000000000005cc05a000000000000000000000000005950574053204da04610000000000000000044b041403c7035902d5023b0180,10⟩,
  ⟨[14,13],0x200000000000214728000000110624b350,0x680d06c0141b02a00a01404036054014028080100212801500a014028080100200400800400c0100200000c0100200000000003006008010000000000000000600c03002000000000000000000000300400000000000000000000000000000049e00400000000000000000000000000000000000000050c000000000000000000000000000004f604bf04720404000000000000000003f903cd038b032802af02200170,11⟩,
  ⟨[14,14],0x10c62400000010c520a350,0xd81500500a9381500500a0200401502a014028050100200400800600c0100200600801000000934018020040000000000093001802004000000000000000024b00c0080000000000000000000000000000f292800000000000000000000000000000000000000041e03fd03bb03580000000000000000034d032c02f5029d022f01a000f0,12⟩,
  ⟨[15,6],0x21000000000010c51c900000008418828c38000210724b34f412,0x12024048090120274920880780f09c03c0780e01c9200780f01c0380700e48e9180780e01c038070130260e016a4501002004814010020048090120500a008012024048090129100b8170120240480901203406a4302e05c048090120240480d01a03406a42482900110090120240480d01a0340680d01e8fc010060040080123e0020040100000000000801002008000000000000023d00200400802000000000000000011e00100200400800000000000000000000023b0020001a034002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ec09c000000000000000000000000009b50994095d091008ad00000000000000000897086b082907d1076306df064500000000062f060305b6055304da044b03a602f60230,4⟩,
  ⟨[15,7],0xc000000000008418900000004314724c3400010c620a30f3d1,0x240480902780f09c03c0780e09e03c0780e01c0391d23901e03c0700e01c0380982d02a02004238010020048090280200400901202404a3702e020048090120240480d46c8d40b808012024048090120340680d46805c0b8090120240480901a0340680d01a008010020048cc0080000000000232002004000000000000023100200401000000000000000008c00080100200000000000000000000008bd170010000d01a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ea000000000000000000000000000008d408a808660803000000000000000007f807d707a0075306f0066c05dd0000000005d205b1056f051704a90425038002db0220,5⟩,
  ⟨[15,8],0x8000000000004318800000000210624b3400000c51c930e411,0x480901e84e0a603d1684f01e03c0700e4580b80780f01c0380700e05a0201c008010025158080100240480945405004008012024048090128a514017010024048090120240680d44e8980b808012024048090120340680d01a8940100200c00000000000018030000000000000000c018000000000000000000089003001002000000000000000000000088c030010000d0000000000000000000000000222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008660000000000000000000000000000085b083a07f807a000000000000000000000078a075e071c06b9064005b100000000000005900559050c04a90425038b02db0220,6⟩,
  ⟨[15,9],0x21070000000010c51ca3000000841c92cd3d2,0x1e85307a1380780e4420b80780f01c0380702d07002004038010020048094400200400901202404a1f43c020040090120240480901a8750e017010024048090120240680d01a008010060000000021b00c000000000000010d00600c000000000000000021900c01800000000000000000000010c0060020000000000000000000000000002170000000000000000000000000000000000000004180000000000000000000000000000000000000000000000071006e4069700000000000000000000068c066b063405e7057904f500000000000004df04b304660403038a02fb02560190,7⟩,
  ⟨[15,10],0xc60000000000c51c930000004418828c3d1,0x10b04e01e8541700f01e0380721405a0210983801002004a1204c020040090120240a0140100200480901202404a1142005c04008012024048090120340680200c0080000041e0180000000000107006000000000000000010680600c000000000000000000041800400800000000000000000000000041682800000000000000000000000000000000000083000000000000000000000000000000000000000000000671062f000000000000000000000000060e05d7058a052704a30000000000000498046c042a03d2036402e0023b0180,8⟩,
  ⟨[15,11],0x840000000000441882c000000314728c390,0x8242702e01e03c0702d4100b40400840e098040080120240a026010020048090120250320502e020040090120240480901a0180100000c0080000000000c030000000000000040800c0300000000000000000001018060020000000000000000000000001010060000000000000000000000000000000001040000000000000000000000000000000000000000005d705ab00000000000000000000000005a00574053204da046100000000000000000440040903bc034e02ca02300180,9⟩,
  ⟨[15,12],0x300000000000314728000000110724b350,0x2201e03c1802d0100c0130080100241c026010020048090128040a008010020048090120240480200c0080000040001801000000000001ff00601800000000000000003fc0180080000000000000000000001fd00c0000000000000000000000000000003f82080000000000000000000000000000000000000005220000000000000000000000000000050104ca047d040f0000000000000000040403d8038b032802af02200170,10⟩,
  ⟨[15,13],0x1062400000010c520a30f,0x3004c0200403004c020040090127ec0a00801002004809012024fd00300400001802000000000030040080000000000000003006008000000000000000000000c0100000000000000000000000000007e40080000000000000000000000000000000000003d70395033200000000000000000327030602cf02770209018500e0,11⟩,
  ⟨[15,14],0xc52000000000851ca30f,0x7e0130083ee098040080120500a0080100200480901200c011f6006008000003ea00801000000000001f43e600801000000000000000007c8008020000000000000000000000000204f880100000000000000000000000000000000003a0036903110000000000000000000002fb02c402770209018500e0,12⟩,
  ⟨[15,15],0x441c000000008418930f,0x4c7c0130080107bc04008010020048093dc00cf6803004000f6002004000000003d67a801002000000000000007a4f400600400000000000000000000001f8408010000000000000000000000000000000000369033d02f00000000000000000000002da02ae026c0209018500e0,13⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,6],0xc000000000008418700000004314724b34000110620a30e3d1,0x1903208a0b8071e701c04c0985301c04c09813030038098130260600c0183cc0500480902e0240480901a05c048090120340680d02e05c0480901a0340680d01a794110090120340680d01a0340780f3c878c1100901a0340680d01a03c0780f01e00803002004008008010040000000000200400800000000000000020040080200000000000000000f10010020040000000000000000000000f080100200400800000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c9000000000000000000000000000008b30887084507f8000000000000000007ed07cc0795074806e5066c05dd0000000005d205a60564050c049e041a038002db0220,4⟩,
  ⟨[16,7],0x8000000000004314700000000210620a3000000851c92cd390,0x320641fc4000e02614c0701302604cf000e02604c098180300bc04814012024048170120240480d01a05c048090120340680d01a77c110090120340680d01a034079de0440240480d01a0340680d01e03c0780200400401000000000ee801000000000000000040080100000000000000000008010020000000000000000000000770008010020000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000007ed000000000000000000000000000007e207c1078a073d00000000000000000000072706fb06b9066105f3056f0000000000000559052204d5047203f9036a02d00220,5⟩,
  ⟨[16,8],0x210600000000210620a3000000851c92cd390,0x76c3f85301c04c099da01c04c09813030764179d805e024049d705a0240480901a7580b8090120240680d01a7540b8090120240680d01a034069d43a60880480901a0340680d01a03c078020040180300000000003006000000000000007480300600000000000000000e880100200000000000000000000007400300100200000000000000000000000000300100000000000000000000000000000000000000000000000000000000000000000000000000000071b06ef06ad000000000000000000000697066b062905d1056304df00000000000004c90492044503e2036902da02400190,6⟩,
  ⟨[16,9],0xc60000000000c51c92c000004314724c391,0xae038099cf01c038098130267381780939a0b404809012730168090120240680d39605c048090120340680d01a728e48090120240680d01a0340680f0040080000000400000000000018000000000000000000c00400000000000000000007200080100000000000000000000000000000300100000000000000000000000000000000000000000000000000000000000000000000000000000062f05ed00000000000000000000000005cc0595054804e5046c00000000000004610440040903bc035902d5023b0180,7⟩,
  ⟨[16,10],0x850000000000841882c000000210724c390,0xe385738c038070130260b41783c05a0240483c05a0240480901a05c168090120240680d01a7140b8170120240480d01a0340680d0040000100000000003002000000000000000180300000000000000000000e20010020040000000000000000000000e18000020040000000000000000000000000000000000000000000000000000000000000000000000005cc0595000000000000000000000000057f0553051104b904400000000000000000042a03fe03b1034e02ca02300180,8⟩,
  ⟨[16,11],0x210620a30e,0x400801002000000030020000000000000c008000000000000000000200400000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000002c20296025401fc018e010a0070,9⟩,
  ⟨[16,12],0x10620a30e,0xe1002004000e080200400000000380018010000000000000000c0180100000000000000000000030000020000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,10⟩,
  ⟨[16,13],0xc51c92cd,0x6008010030040080000000600801000000000000030040080000000000000000004000000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,11⟩,
  ⟨[16,14],0x841882ce,0x300400c0100200000c010020000000000300400800000000000000060040000000000000000000000000df8010000000000000000000000000000000000239020d01cb017300fa0060,12⟩,
  ⟨[16,15],0x314728d,0x180200400c01002000000018020040000000000000c01000000000000000000000000100000000000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[16,16],0x314728d,0xdf0030046f401802004000de003004008000000006ec0100200000000000000000001ba00200000000000000000000000000000001d1019a014d00df0050,14⟩,
  ⟨[17,6],0x418828c390,0x100000000000800000000000000020080000000000000000002004010000000000000000000000801002000000000000000000000000000034002004000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,4⟩,
  ⟨[17,7],0x314724b34f,0x4000000000000000000200800000000000000000000040080000000000000000000000000000d000800000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,5⟩,
  ⟨[17,8],0x314724b34f,0x18000000000000000000200000000000000000000000040080000000000000000000000000020001a000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,6⟩,
  ⟨[17,9],0x210620a30e,0x2000000000000000000000200000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000002c20296025401fc018e010a0070,7⟩,
  ⟨[17,10],0x10620a30e,0x1000000000030000000000000000c00000000000000000000020040000000000000000000000008010000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,8⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,11],0x10620a30e,0x3002000000030020000000000000601800000000000000000020040000000000000000000000030010000000000000000000000000000008000000000000000000000000000000000000286024401ec017e00fa0060,9⟩,
  ⟨[17,12],0xc51c92cd,0xc008000060040000000000c0080000000000000006004000000000000000000000c004000000000000000000000000001000000000000000000000000000000000024f021801cb016800ef0060,10⟩,
  ⟨[17,13],0x41882ce,0xc01000000008010000000000000200400000000000000000030020000000000000000000000000dc80100000000000000000000000000000000001fd01bb016300ea0050,11⟩,
  ⟨[17,14],0x418828c,0x37000c0100036e00801000000000db0020040000000000000000802000000000000000000000000200000000000000000000000000000001dc019a014200d40050,12⟩,
  ⟨[17,15],0x314728d,0x180300400c01002000000018020040000000000000c03002000000000000000000000100000000000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[17,16],0x114728d,0x66d401802004000da003004008000000006cc0180600000000000000000001b200200000000000000000000000000000001d1019a014d00df0050,14⟩,
  ⟨[17,17],0x10624c,0x6c4018020046c001802004000001af35c00c00000000000000000020040000000000000000000000000000169012700c40040,15⟩,
  ⟨[18,5],0x418828c390,0x1000000000008000000000000000200800000000000000000020040100000000000000000000008010020000000000000000000000000d6801002004000000000000000000000000000000000000010020000000000000000000000000000000346030402ac023e01ba01200070,3⟩,
  ⟨[18,6],0x314724b34f,0x40000000000000000002008000000000000000000000400800000000000000000000000000200400800000000000000000000000000000000000002000000000000000000000000000000030402cd0280021d01a401150070,4⟩,
  ⟨[18,7],0x314724b34f,0x4000000000000000000200400000000000000000000040080000000000000000000000000020040080000000000000000000000000006b000000000000000000000000000000000000000030402cd0280021d01a401150070,5⟩,
  ⟨[18,8],0x10620a30e,0x200000000000000000000020000000000000000000000000008010000000000000000000000000000008000000000000000000000000000000000000286024401ec017e00fa0060,6⟩,
  ⟨[18,9],0x10620a30e,0x1000000000010000000000000000c00000000000000000000020040000000000000000000000030010000000000000000000000000000008010000000000000000000000000000000000286024401ec017e00fa0060,7⟩,
  ⟨[18,10],0x10620a30e,0x1002000000030020000000000000c00800000000000000000020040000000000000000000000d58010020000000000000000000000000000010020000000000000000000000000000000286024401ec017e00fa0060,8⟩,
  ⟨[18,11],0xc51c92cd,0x4008000020040000000000c00800000000000000010040000000000000000000002004000000000000000000000000000002000000000000000000000000000000024f021801cb016800ef0060,9⟩,
  ⟨[18,12],0x51c92cd,0x1aa00400800000352008010000000000000600c008000000000000000000c0040100000000000000000000001a8000004000000000000000000000000000020801bb015800df0050,10⟩,
  ⟨[18,13],0x418828c,0x60080100000600801000000000018020040000000000000003000000000000000000000000000000000000000000000000000000000001dc019a014200d40050,11⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,14],0x114728d,0x400c01002000000018020040000000000001801000000000000000000000006f00200000000000000000000000000000001d1019a014d00df0050,12⟩,
  ⟨[18,15],0x114728d,0x469c01802004000d3003004008000000006940180200000000000000000001a400200000000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[18,16],0xc624c,0x180200468c01802004000001a200600000000000000000003420040000000000000000000000000000169012700c40040,14⟩,
  ⟨[18,17],0x8620b,0xc011a033e00c01002000678ce800000000000000000040080000000000000000000000000153011100b90040,15⟩,
  ⟨[18,18],0x8520b,0xce00333600c01802004668cc803004000000000000040080000000000000000000000000148011100b90040,16⟩,
  ⟨[19,5],0x314724b34f,0x80000000000000000002008000000000000000000000400800000000000000000000000000200400800000000000000000000000000000000801002000000000000000000000000000000030402cd0280021d01a401150070,3⟩,
  ⟨[19,6],0x14724b34f,0x40000000000000000002008000000000000000000000400800000000000000000000000000c0040080000000000000000000000000000000000100200000000000000000000000000000002bd0270020d019401050060,4⟩,
  ⟨[19,7],0x10620a30e,0x200000000000000000000020000000000000000000000000008010000000000000000000000000000000000020000000000000000000000000000000286024401ec017e00fa0060,5⟩,
  ⟨[19,8],0x10620a30e,0x200000000000000000000020000000000000000000000000008010000000000000000000000000000008000000000000000000000000000000000000286024401ec017e00fa0060,6⟩,
  ⟨[19,9],0x10620a30e,0x1000000000030000000000000000c000000000000000000000c0040000000000000000000000030010000000000000000000000000000cc0010000000000000000000000000000000000286024401ec017e00fa0060,7⟩,
  ⟨[19,10],0x51c92cd,0x20000000000000400000000000000000010000000000000000000000002004000000000000000000000000001002000000000000000000000000000000020801bb015800df0050,8⟩,
  ⟨[19,11],0x51c92cd,0x2004000000000060080000000000000001004000000000000000000000c004000000000000000000000000001002000000000000000000000000000000020801bb015800df0050,9⟩,
  ⟨[19,12],0x418828c,0x40080000000400800000000000030020000000000000000003002000000000000000000000000200400000000000000000000000000001dc019a014200d40050,10⟩,
  ⟨[19,13],0x114728d,0x801000000000010020000000000000000c01000000000000000000000019700000400000000000000000000000000001d1019a014d00df0050,11⟩,
  ⟨[19,14],0x114728d,0x465801002000000ca8020040000000000001800802000000000000000000019432600000000000000000000000000000001d1019a014d00df0050,12⟩,
  ⟨[19,15],0x9,0x10,13⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,16],0x9,0x10,14⟩,
  ⟨[19,17],0x9,0x10,15⟩,
  ⟨[19,18],0x8,0x10,16⟩,
  ⟨[19,19],0x8,0x10,17⟩,
  ⟨[20,5],0x14724b34f,0x4000000000000000000200800000000000000000000040080000000000000000000000003240040080000000000000000000000000006440080100200000000000000000000000000000002bd0270020d019401050060,3⟩,
  ⟨[20,6],0x10620a30e,0x200000000000000000000020000000000000000000000000008010000000000000000000000000000008010020000000000000000000000000000000286024401ec017e00fa0060,4⟩,
  ⟨[20,7],0x10620a30e,0x200000000000000000000020000000000000000000000000008010000000000000000000000000000c80010020000000000000000000000000000000286024401ec017e00fa0060,5⟩,
  ⟨[20,8],0x51c92cd,0x10000000000000000000000002000000000000000000000000000001002000000000000000000000000000000020801bb015800df0050,6⟩,
  ⟨[20,9],0x51c92cd,0x1000000000000000000000000c004000000000000000000000000001002000000000000000000000000000000020801bb015800df0050,7⟩,
  ⟨[20,10],0x51c92cd,0x20000000000000c0000000000000000001000000000000000000000000200400000000000000000000000018f002004000000000000000000000000000020801bb015800df0050,8⟩,
  ⟨[20,11],0xa,0x10,9⟩,
  ⟨[20,12],0xa,0x10,10⟩,
  ⟨[20,13],0xa,0x10,11⟩,
  ⟨[20,14],0x9,0x10,12⟩,
  ⟨[20,15],0x9,0x10,13⟩,
  ⟨[20,16],0x9,0x10,14⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,17],0x8,0x10,15⟩,
  ⟨[20,18],0x8,0x10,16⟩,
  ⟨[20,19],0x8,0x10,17⟩,
  ⟨[20,20],0x7,0x10,18⟩,
  ⟨[21,5],0x10620a30e,0x400000000000000000000020000000000000000000000000008010000000000000000000000000000008010020000000000000000000000000000000286024401ec017e00fa0060,3⟩,
  ⟨[21,6],0x51c92cd,0x2000000000000000000000000000001002000000000000000000000000000000020801bb015800df0050,4⟩,
  ⟨[21,7],0xb,0x10,5⟩,
  ⟨[21,8],0xb,0x10,6⟩,
  ⟨[21,9],0xb,0x10,7⟩,
  ⟨[21,10],0xa,0x10,8⟩,
  ⟨[21,11],0xa,0x10,9⟩,
  ⟨[21,12],0xa,0x10,10⟩,
  ⟨[21,13],0x9,0x10,11⟩,
  ⟨[21,14],0x9,0x10,12⟩,
  ⟨[21,15],0x9,0x10,13⟩,
  ⟨[21,16],0x8,0x10,14⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,17],0x8,0x10,15⟩,
  ⟨[21,18],0x8,0x10,16⟩,
  ⟨[21,19],0x7,0x10,17⟩,
  ⟨[21,20],0x7,0x10,18⟩,
  ⟨[21,21],0x7,0x10,19⟩,
  ⟨[22,5],0xc,0x20000000000000000000000000000000010,3⟩,
  ⟨[22,6],0xb,0x10,4⟩,
  ⟨[22,7],0xb,0x10,5⟩,
  ⟨[22,8],0xb,0x10,6⟩,
  ⟨[22,9],0xa,0x10,7⟩,
  ⟨[22,10],0xa,0x10,8⟩,
  ⟨[22,11],0xa,0x10,9⟩,
  ⟨[22,12],0x9,0x10,10⟩,
  ⟨[22,13],0x9,0x10,11⟩,
  ⟨[22,14],0x9,0x10,12⟩,
  ⟨[22,15],0x8,0x10,13⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,16],0x8,0x10,14⟩,
  ⟨[22,17],0x8,0x10,15⟩,
  ⟨[22,18],0x7,0x10,16⟩,
  ⟨[22,19],0x7,0x10,17⟩,
  ⟨[22,20],0x7,0x10,18⟩,
  ⟨[22,21],0x7,0x10,19⟩,
  ⟨[22,22],0x6,0x10,20⟩,
  ⟨[23,4],0xc,0x20000000000000000000000000000000010,2⟩,
  ⟨[23,5],0xb,0x10,3⟩,
  ⟨[23,6],0xb,0x10,4⟩,
  ⟨[23,7],0xb,0x10,5⟩,
  ⟨[23,8],0xa,0x10,6⟩,
  ⟨[23,9],0xa,0x10,7⟩,
  ⟨[23,10],0xa,0x10,8⟩,
  ⟨[23,11],0x9,0x10,9⟩,
  ⟨[23,12],0x9,0x10,10⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,13],0x9,0x10,11⟩,
  ⟨[23,14],0x8,0x10,12⟩,
  ⟨[23,15],0x8,0x10,13⟩,
  ⟨[23,16],0x8,0x10,14⟩,
  ⟨[23,17],0x7,0x10,15⟩,
  ⟨[23,18],0x7,0x10,16⟩,
  ⟨[23,19],0x7,0x10,17⟩,
  ⟨[23,20],0x7,0x10,18⟩,
  ⟨[23,21],0x6,0x10,19⟩,
  ⟨[24,4],0xb,0x10,2⟩,
  ⟨[24,5],0xb,0x10,3⟩,
  ⟨[24,6],0xb,0x10,4⟩,
  ⟨[24,7],0xa,0x10,5⟩,
  ⟨[24,8],0xa,0x10,6⟩,
  ⟨[24,9],0xa,0x10,7⟩,
  ⟨[24,10],0x9,0x10,8⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,11],0x9,0x10,9⟩,
  ⟨[24,12],0x9,0x10,10⟩,
  ⟨[24,13],0x8,0x10,11⟩,
  ⟨[24,14],0x8,0x10,12⟩,
  ⟨[24,15],0x8,0x10,13⟩,
  ⟨[24,16],0x7,0x10,14⟩,
  ⟨[24,17],0x7,0x10,15⟩,
  ⟨[24,18],0x7,0x10,16⟩,
  ⟨[25,4],0xb,0x10,2⟩,
  ⟨[25,5],0xb,0x10,3⟩,
  ⟨[25,6],0xa,0x10,4⟩,
  ⟨[25,7],0xa,0x10,5⟩,
  ⟨[25,8],0xa,0x10,6⟩,
  ⟨[25,9],0x9,0x10,7⟩,
  ⟨[25,10],0x9,0x10,8⟩,
  ⟨[25,11],0x9,0x10,9⟩]
def gateData13 : Array RowGate := #[
  ⟨[25,12],0x8,0x10,10⟩,
  ⟨[25,13],0x8,0x10,11⟩,
  ⟨[25,14],0x8,0x10,12⟩,
  ⟨[25,15],0x7,0x10,13⟩,
  ⟨[26,4],0xb,0x10,2⟩,
  ⟨[26,5],0xa,0x10,3⟩,
  ⟨[26,6],0xa,0x10,4⟩,
  ⟨[26,7],0xa,0x10,5⟩,
  ⟨[26,8],0x9,0x10,6⟩,
  ⟨[26,9],0x9,0x10,7⟩,
  ⟨[26,10],0x9,0x10,8⟩,
  ⟨[26,11],0x8,0x10,9⟩,
  ⟨[26,12],0x8,0x10,10⟩,
  ⟨[27,4],0xa,0x10,2⟩,
  ⟨[27,5],0xa,0x10,3⟩,
  ⟨[27,6],0xa,0x10,4⟩]
def gateData14 : Array RowGate := #[
  ⟨[27,7],0x9,0x10,5⟩,
  ⟨[27,8],0x9,0x10,6⟩,
  ⟨[27,9],0x9,0x10,7⟩,
  ⟨[28,4],0xa,0x10,2⟩,
  ⟨[28,5],0xa,0x10,3⟩,
  ⟨[28,6],0x9,0x10,4⟩,
  ⟨[10,10,9],0xc600000000000314828000000110620b350,0xc70290420580b00700e01c0398d0520a0c603b050030060190320a00600c0180300618b02c0300600c0180300600700e00c018030060080180200400801002006008010020040000000031401801000000000000000000000000300400000000000000000000000000000031200000000000000000000000000000000000000000056905270000000000000000000000000000050604cf04770409000000000000000003fe03d20390033802bf02300180,29⟩,
  ⟨[10,10,10],0x840000000000021472800000000c51ca30f,0xc418702c01c0380730c0a4c29840520a01403b0320a00600c018030c181602c0300600c0180300600700600c0180300400c01002006008010020040000018200c00800000000000000000000180100000000000000000000000000001f80000000000000000000000000000000000000004f004c4000000000000000000000000000004ae0477042a03bc00000000000000000000039b0364031702a902250180,30⟩,
  ⟨[11,10,9],0x850000000000021072400000010c520a34f,0x30207009007008010020290520a40e82100e0581400c00e01c0380702c0300600700e01c0380700e6000180300400c01002004008bf80300400801002000000bf00100000800000000000000002fa00800000000000000000000000000000000000000000000000000000000000000000000000050604cf000000000000000000000000000004b9048d044003dd000000000000000003d203b1037a032202b402250180,29⟩,
  ⟨[11,10,10],0x430000000000021062400000000851c930e,0xbe007008010bd8292f40a41482103a0a00600700e01c0b0160180300380700e01c038030065e401803004008bc003006008010020000180300000400000000000000bb80200000000000000000000000000000000000000000000000000000000000000000004a304820000000000000000000000000000046c044003fe039b000000000000000000000385034e0301029e021a0180,30⟩,
  ⟨[11,11,9],0x430000000000011062400000000c51ca30f,0x2ec01c020040520a41481d0420741400c00e01c039750180300600700e01c038072e800c0187100600c0100200600c010020040080017300400800002000000000000005c80100000000000000000000000000001900000000000000000000000000000000000000004b904980000000000000000000000000000048d0461041f03bc00000000000000000000039b0364031702a902250180,31⟩,
  ⟨[11,11,10],0x30000000000010c62400000000841892ce,0x2e201c021702de0a41482903a0300600700e5b80b0160180300380700e01cb68032d800c0180200600c01802004008b58020040000100000000000002000000000000000000000000000032000000000000000000000000000000000000043b00000000000000000000000000000430040f03cd036a000000000000000000000354032802e60283020a0170,32⟩,
  ⟨[11,11,11],0x20000000000000852000000000441882cd,0x2c01cb50290520740600c00e5a40b00c0180300380700e00c0180300600c0180300600c01002006008010020040000000000600801000000000000000000000000100000000000000000000000000000000003ee0000000000000000000000000000000003d803a1034900000000000000000000033e031202d0027801ff0170,33⟩,
  ⟨[12,10,9],0x440000000000010c62400000000c51c930f,0x5a00880400a0140e01c03601c0902100e01c020042ce0480380700e0100200400800c018030060080300200400c010020040080000000c008010000000000000000000c0300000000000000000000000000005980080000000000000000000000000000000000004ae0482000000000000000000000000000004770456041403b10000000000000000000003900359030c02a902250180,29⟩,
  ⟨[12,10,10],0x30000000000010c62000000000841892ce,0x1f4020052ca5900e01c2c608c0380700e0100901200e01c038040080100180300600c0180200600c01002004000b1006004008000000000000000600200000000000000000000000003e001000000000000000000000000000000000043000000000000000000000000000000425040403c2036a000000000000000000000354032802e60283020a0170,30⟩,
  ⟨[12,11,9],0x30000000000000c62000000000841892ce,0x3e80400a0700e01b2c208c0380700e010b000700e01c038040080100180300600c018020060080100200400001802004008000000000000000300400000000000000000000000003e000000000000000000000000000000000000042500000000000000000000000000000000040403c2036a000000000000000000000354032802e60283020a0170,31⟩]
def gateData15 : Array RowGate := #[
  ⟨[12,11,10],0x20000000000000852000000000431892cd,0x80103d81c0380840380700e57c0900700e01c0380400800c0180300600c018030040080115e00600801002000000000002ba01801000000000000000000000015c00000000000000000000000000000000003ee0000000000000000000000000000000003d803a1034900000000000000000000033e031d02db027801ff0170,32⟩,
  ⟨[12,11,11],0x10000000000000441c000000000314728d,0x10ad81d04201c0395a02401c0380700e0100180300600c01803004008018020040080000000000c030020000000000000000000159002000000000000000000000000000000039600000000000000000000000000000000038b035f031200000000000000000000000002f102ba026d01ff0170,33⟩,
  ⟨[12,12,8],0x30000000000011062000000000841892ce,0x80100281c2b00701081b2ae0840380700e010ab00700e01c03804008010018030060080300200600801002000000018020040000000000000000003000000000000000000000000000000800000000000000000000000000000000000043b00000000000000000000000000000430040403c2036a000000000000000000000354032802e60283020a0170,34⟩,
  ⟨[12,12,9],0x20000000000000851c00000000441892cd,0x80103d81c2aa0840380700e5500380700e01c0200400600c0180300600c018030040080115300600801002000000000002a400c01000000000000000000000000100000000000000000000000000000000003ee0000000000000000000000000000000003d803a10354000000000000000000000349031d02db027801ff0170,35⟩,
  ⟨[12,12,10],0x10000000000000441c000000000314828c,0x10a881d04201c0395002401c0380700e0100180300600c0180300600ca780300400800000000000a70060040000000000000000000002000000000000000000000000000000039600000000000000000000000000000000038b035f031200000000000000000000000002f102ba026201f40170,36⟩,
  ⟨[12,12,11],0x4418000000000214828c,0x29a0a40e82100e0580380700e01c038030065300180300600ca580300600801000000000a5003004000000000000000000000000400000000000000000000000000002e502b902770000000000000000000000000261022a01d2016400e0,37⟩,
  ⟨[12,12,12],0x314000000000110724c,0x1490520840b00700e01c0394828e00c0180328c514018060040000014400600801000000000000002860000080000000000000000000000000272023b0000000000000000000000000230020401b7015400d0,38⟩,
  ⟨[13,10,9],0x30000000000010c62000000000841892cc,0x1500a020a114103606c0901200801002004280044020040080100200500600c01806004008018020040080000027e004010020000000000000000c000000000000000000000000000000000000000000000000000000000000041a0000000000000000000000000000040f03ee03ac035400000000000000000000033e031202d0026d01f40170,29⟩,
  ⟨[13,10,10],0x10000000000000c520000000004418828d,0x149f01c03808c0d80400801009012008010020040080100193d00600c0113c00600c01002004018030020040000000000000400000000000000000000000013b00000000000000000000000000000000003ee0000000000000000000000000000000003cd0396033e000000000000000000000333030702c5026d01ff0170,30⟩,
  ⟨[13,11,9],0x20000000000000c51c00000000841892cc,0x500a0700e01b04606c0200400801c020040080100200427400c9c8030060080180300c0080100027000801002004000000000004dc01000000000000000000000000000000000000000000000000000000000003f90000000000000000000000000000000003d803a1035400000000000000000000033e031202d0026d01f40170,31⟩,
  ⟨[13,11,10],0x10000000000000851c000000004314728d,0x287a0380701181b008010090070080100200400818c9b00300600c01803004008010060040000000000001801000000000000000000000013500000000000000000000000000000000003b70000000000000000000000000000000003a1036a031d00000000000000000000031202f102ba026d01ff0170,32⟩,
  ⟨[13,11,11],0x418000000000314728c,0x701181b008048038040080100200300600c0180300600c010030040180100000000001806004000000000000000000000200000000000000000000000000000002a902670000000000000000000000000246020f01c2015400d0,33⟩,
  ⟨[13,12,8],0x20000000000010c52000000000841c92cc,0xa0140e01c03806c1181b0080100213400e010020040080100207800600c018060044cc018030040080100026400801000000000000000004c4000000000000000000000000000000000000000000000000000000000000041a0000000000000000000000000000040f03ee03b7035f000000000000000000000349031d02d0026d01f40170,34⟩,
  ⟨[13,12,9],0x10000000000000841c000000004314728d,0x50f40701181b008010980070080100200400818c0180300600c0180300400801002004000000000004bc01000000000000000000000007900000000000000000000000000000000003ac000000000000000000000000000000000396036a031d00000000000000000000031202f102ba026d01ff0170,35⟩,
  ⟨[13,12,10],0x418000000000314728c,0x701181b008048038040080100200300600c0180300600c018030040080000000000097006004000000000000000000000200000000000000000000000000000002a902670000000000000000000000000246020f01c2015400d0,36⟩,
  ⟨[13,12,11],0x318000000000210624c,0xe0230081dc038070080100200300600c0180300600c010060000000000300400000000000000000000c8004000000000000000000000000000027d023b000000000000000000000000022501f901b7015400d0,37⟩]
def gateData16 : Array RowGate := #[
  ⟨[13,12,12],0x214000000000010620b,0x25a0703b00700e0100207500600c0192c00600c0300000000c01002000000000000000040080000000000000000000000000246020f000000000000000000000000000001e301a1014900d0,38⟩,
  ⟨[13,13,7],0x20000000000010c52000000000841892cc,0x140281c0380700d8230080100200402401c02004008010020040f000c9580300400801803004008010000040080100000000000000000008000000000000000000000000000000000000000000000000000000000000040f0000000000000000000000000000040403e303ac035400000000000000000000033e031202d0026d01f40170,39⟩,
  ⟨[13,13,8],0x10000000000000841c000000004314728d,0x503807011804008010038070080100200400818c0180300400c01802004008010020000000000000000800000000000000000000000012a00000000000000000000000000000000003ac000000000000000000000000000000000396036a031d00000000000000000000031202f102ba026d01ff0170,40⟩,
  ⟨[13,13,9],0x318000000004314728d,0x460100200700e0100200400800c0180300600c01803006008018020040000000000000c01000000000000000000000012900000000000000000000000000000000002bf027d0000000000000000000002720251021a01cd015f00d0,41⟩,
  ⟨[13,13,10],0x318000000000210624c,0xe0230081dc038070080100200300600c0180300600c010020000000000300400000000000000000000c2000000000000000000000000000000027d023b000000000000000000000000022501f901b7015400d0,42⟩,
  ⟨[13,13,11],0x214000000000010620b,0x3801c3b00700e0100212800600c018030060080100000000c01000000000000000000040000000000000000000000000000246020f000000000000000000000000000001e301a1014900d0,43⟩,
  ⟨[13,13,12],0x11000000000000c520a,0x49c9300700e01092803006490018030040009180300400000000000000008000000000000000000000000021a01ee000000000000000000000000000001cd0196013e00d0,44⟩,
  ⟨[13,13,13],0x451ca,0x4889092023e00c0191e00601800000000000008010000000000000000000000013200fb00ae0040,45⟩,
  ⟨[14,10,9],0x10000000000000451c000000008418828c,0x120a80880400a014028110080140280500a0140180300600c0180200600801002000000030020040000000000000003002000000000000000000000000200000000000000000000000000000003cd0000000000000000000000000000000003c2038b033e00000000000000000000032802fc02ba026201f40170,29⟩,
  ⟨[14,10,10],0x10000000000000441c000000004314728d,0x100b00d80400a014088040080140280500a00c0180300600c01802004008030020040000000000001800802000000000000000000011d00200400000000000000000000000000003a1000000000000000000000000000000000396036a031d00000000000000000000031202f102ba026d01ff0170,30⟩,
  ⟨[14,11,9],0x10000000000000441c000000004314728d,0x100b00d80400a0148e0040080140280500a00c0180300600c01802004000010020040000000000000c01000000000000000000000000000200000000000000000000000000000003a1000000000000000000000000000000000396036a031d00000000000000000000031202f102ba026d01ff0170,31⟩,
  ⟨[14,11,10],0x210624c,0x300600c018020040180100000000000006004008000000000000000000000400000000000000000000000000001a50179013700d40050,32⟩,
  ⟨[14,11,11],0x210620b,0xc0180300600c0100300c008000000000180100000000000000000000008000000000000000000000000018f0163012100c90050,33⟩,
  ⟨[14,12,8],0x10000000000000851c00000000441892cd,0x201602c23606c0200500a4680200400a0140280500600c0180300600c0180200400800119006008010000000000000023000c01000000000000000000000000000200000000000000000000000000000003ee0000000000000000000000000000000003d803a10354000000000000000000000349031d02db027801ff0170,34⟩,
  ⟨[14,12,9],0x314724b,0xc0180300600c0180200400c0100200000000000006008000000000000000000000400000000000000000000000000001b00179012c00c90050,35⟩,
  ⟨[14,12,10],0x210620b,0xc0180300600c01803004008000000000180100000000000000000000008000000000000000000000000018f0163012100c90050,36⟩]
def gateData17 : Array RowGate := #[
  ⟨[14,12,11],0x10620b,0x11700600c0180300c0180100000000c01000000000000000001840000000000000000000000000000153011100b90040,37⟩,
  ⟨[14,12,12],0xc51ca,0x7500600c8b00300c0080000600200000000000000008000000000000000000000000013200fb00ae0040,38⟩,
  ⟨[14,13,7],0x10000000000000451c000000004314728d,0x80584540200400a014020040080140280500a00c0180200400c01002004000010020000000000000000800000000000000000000000000000000000000000000000000000000000003ac0000000000000000000000000000000003a1036a031d00000000000000000000031202f102ba026d01ff0170,39⟩,
  ⟨[14,13,8],0x314724b,0xc0180200600c0100200400c0100200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,40⟩,
  ⟨[14,13,9],0x210620b,0xc0180300600c01003004008000000000080100000000000000000000000000000000000000000000000018f0163012100c90050,41⟩,
  ⟨[14,13,10],0x10620b,0x11400600c0180300c0080100000000c01000000000000000000000000000000000000000000000000153011100b90040,42⟩,
  ⟨[14,13,11],0xc51ca,0x11300600c018060040080000600400000000000000000000000000000000000000000013200fb00ae0040,43⟩,
  ⟨[14,13,12],0x451ca,0xc890030060080100300c00800000000000008000000000000000000000000013200fb00ae0040,44⟩,
  ⟨[14,13,13],0x441ca,0x3011122000c0190f00601801000000000008010000000000000000000000012700fb00ae0040,45⟩,
  ⟨[14,14,7],0x314724b,0xc0180200600c0100200400c0100200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,46⟩,
  ⟨[14,14,8],0x210620b,0xc0180300600801003004008000000000080000000000000000000000000000000000000000000000000018f0163012100c90050,47⟩,
  ⟨[14,14,9],0x10620b,0x10e00600c0180300c0180100000000c01000000000000000000000000000000000000000000000000153011100b90040,48⟩,
  ⟨[14,14,10],0xc51ca,0x10d00600c018060040080000100400000000000000000000000000000000000000000013200fb00ae0040,49⟩,
  ⟨[14,14,11],0x451ca,0xc0180300c0080000600200800000000000008000000000000000000000000013200fb00ae0040,50⟩,
  ⟨[14,14,12],0x441ca,0x190c00600c0100300c00401000000000008010000000000000000000000012700fb00ae0040,51⟩,
  ⟨[14,14,13],0x4189,0x42c8510900600c0300100000000001002000000000000000000000d500930030,52⟩]
def gateData18 : Array RowGate := #[
  ⟨[14,14,14],0x3189,0x8410720c4140180600200000001002000000000000000000000d500930030,53⟩,
  ⟨[15,10,9],0x314724b,0xc01802006018010020000040100200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,29⟩,
  ⟨[15,10,10],0x10624c,0xc01802004018010000000000000100400000000000000000002080040000000000000000000000000000169012700c40040,30⟩,
  ⟨[15,11,9],0x314724b,0x40c0180300600c030020040080300200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,31⟩,
  ⟨[15,11,10],0x210620b,0x4080190100600c0100600c0000000000000801000000000000000001b8000000000000000000000000000018f0163012100c90050,32⟩,
  ⟨[15,11,11],0x210620a,0x180300600c0180300601803000000000030020000000000000000000800000000000000000000000001840158011600be0050,33⟩,
  ⟨[15,12,8],0x314724b,0xc0180300600c030020040080100000000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,34⟩,
  ⟨[15,12,9],0x210620b,0x400018ff00600c0100200c000000000000080000000000000000000004000000000000000000000000000018f0163012100c90050,35⟩,
  ⟨[15,12,10],0x210620a,0x180300600c0180300600801000000000030020000000000000000000800000000000000000000000001840158011600be0050,36⟩,
  ⟨[15,12,11],0x10620a,0x1fc00c0180300600c0300200000001802000000000000000000080000000000000000000000000148010600ae0040,37⟩,
  ⟨[15,12,12],0xc51c9,0x1fa00c018fc00600c0100000601800000000000000010000000000000000000000012700f000a30040,38⟩,
  ⟨[15,13,7],0x314724b,0x3ec0180200600c010020040080100000000000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,39⟩,
  ⟨[15,13,8],0x210620b,0xc0180300600801002004000000000000000000000000000000000000000000000000000000000000000018f0163012100c90050,40⟩,
  ⟨[15,13,9],0x210620a,0x180300600c0180300600801000000000010020000000000000000000000000000000000000000000001840158011600be0050,41⟩,
  ⟨[15,13,10],0xc51ca,0x300600c018020040000000200000000000000000008000000000000000000000000013200fb00ae0040,42⟩,
  ⟨[15,13,11],0xc51c9,0x1f400c018030060080100000600800000000000000010000000000000000000000012700f000a30040,43⟩]
def gateData19 : Array RowGate := #[
  ⟨[15,13,12],0x441ca,0x18f9006008010f8006008000000000007b8010020000000000000000000012700fb00ae0040,44⟩,
  ⟨[15,13,13],0x4189,0x3d87a8f40063cc0180200000000001002000000000000000000000d500930030,45⟩,
  ⟨[15,14,7],0x314724b,0x1d0018031e400c018020043c40100200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,46⟩,
  ⟨[15,14,8],0x210620a,0x180300600c0180200600801000000000010000000000000000000000000000000000000000000000001840158011600be0050,47⟩,
  ⟨[15,14,9],0xc51ca,0x300600c018060040000000200000000000000000008000000000000000000000000013200fb00ae0040,48⟩,
  ⟨[15,14,10],0xc51c9,0x1e000c018030060080100000c00800000000000000010000000000000000000000012700f000a30040,49⟩,
  ⟨[15,14,11],0x441ca,0x18030060080000300c00800000000000008010020000000000000000000012700fb00ae0040,50⟩,
  ⟨[15,14,12],0x4189,0x3bc7700300400c0080200000000001002000000000000000000000d500930030,51⟩,
  ⟨[15,14,13],0x3189,0x768ec1d63a803001000000000e9002004000000000000000000d500930030,52⟩,
  ⟨[15,14,14],0x2148,0x3a07380300c00400000002000000000000000000000bf00880030,53⟩,
  ⟨[15,15,6],0x314724b,0x1d0018031cc00c018020043940100200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,54⟩,
  ⟨[15,15,7],0x210620a,0x180300600c0180200600801000000000010000000000000000000000000000000000000000000000001840158011600be0050,55⟩,
  ⟨[15,15,8],0x10620a,0x600c0180300600c0100200000001802000000000000000000000000000000000000000000000148010600ae0040,56⟩,
  ⟨[15,15,9],0xc51c9,0x1c800c018030060080100000600800000000000000000000000000000000000000012700f000a30040,57⟩,
  ⟨[15,15,10],0x441ca,0x18030060080000300c00000000000000000010000000000000000000000012700fb00ae0040,58⟩,
  ⟨[15,15,11],0x4189,0x38c7100300400c0080000000000000002000000000000000000000d500930030,59⟩]
def gateData20 : Array RowGate := #[
  ⟨[15,15,12],0x3189,0x708e000637c03002000000000de002004000000000000000000d500930030,60⟩,
  ⟨[15,15,13],0x2148,0x3746e00300c00800000002000000000000000000000bf00880030,61⟩,
  ⟨[15,15,14],0x2148,0x36c6d0d900601801000002004000000000000000000bf00880030,62⟩,
  ⟨[15,15,15],0x108,0x1b000c03000002004000000000000000000780020,63⟩,
  ⟨[16,10,9],0x314724b,0xc0180300600c01002000018010020000000000000c008000000000000000000000400000000000000000000000000001b00179012c00c90050,29⟩,
  ⟨[16,10,10],0x10620b,0x3006008010060040000000000000401000000000000000000040080000000000000000000000000153011100b90040,30⟩,
  ⟨[16,11,9],0x10620b,0x3006008010060040000000000000800000000000000000000000000000000000000000000000000153011100b90040,31⟩,
  ⟨[16,11,10],0x10620a,0x1ae00c018020060180100000000003001000000000000000000000000000000000000000000000148010600ae0040,32⟩,
  ⟨[16,11,11],0x10620a,0x1ac354018030e60180300200000001801004000000000000000080000000000000000000000000148010600ae0040,33⟩,
  ⟨[16,12,8],0x314724b,0xc0180300600c0180200400c0100200000000000006008000000000000000000000000000000000000000000000000001b00179012c00c90050,34⟩,
  ⟨[16,12,9],0x10620a,0x1a800c018020060180100000000001802000000000000000000000000000000000000000000000148010600ae0040,35⟩,
  ⟨[16,12,10],0x10620a,0x1a6348688030e60180100200000068001004000000000000000080000000000000000000000000148010600ae0040,36⟩,
  ⟨[16,12,11],0xc51c9,0x19e3386680300c0080100000400000000000000000000000000000000000000000012700f000a30040,37⟩,
  ⟨[16,12,12],0x441ca,0x18030060080100300c00000000000000008010000000000000000000000012700fb00ae0040,38⟩,
  ⟨[16,13,7],0x10620b,0x3004008010020040000000000000800000000000000000000000000000000000000000000000000153011100b90040,39⟩,
  ⟨[16,13,8],0x10620a,0x600c010020060080100000000000000000000000000000000000000000000000000000000000148010600ae0040,40⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,13,9],0x10620a,0xe4330018031960180100200000001001000000000000000000000000000000000000000000000148010600ae0040,41⟩,
  ⟨[16,13,10],0xc51c9,0x1943246400300c0080100000400000000000000000000000000000000000000000012700f000a30040,42⟩,
  ⟨[16,13,11],0xc51c9,0x18e00c018030060180100000600800000000000000010000000000000000000000012700f000a30040,43⟩,
  ⟨[16,13,12],0x4189,0x3180180300400c0100000000000001002000000000000000000000d500930030,44⟩,
  ⟨[16,13,13],0x2148,0x3140180300400000000002000000000000000000000bf00880030,45⟩,
  ⟨[16,14,7],0x10620a,0x600c010020060080100000000000000000000000000000000000000000000000000000000000148010600ae0040,46⟩,
  ⟨[16,14,8],0x10620a,0x18800c018020060180100200000001000000000000000000000000000000000000000000000000148010600ae0040,47⟩,
  ⟨[16,14,9],0xc51c9,0x1863080180300c0080000000400000000000000000000000000000000000000000012700f000a30040,48⟩,
  ⟨[16,14,10],0x441ca,0x180300c0080000600400000000000000608010000000000000000000000012700fb00ae0040,49⟩,
  ⟨[16,14,11],0x4189,0xc018060040180100000000000001002000000000000000000000d500930030,50⟩,
  ⟨[16,14,12],0x4188,0x600bf00600c0180600400000000002000000000000000000000ca00880030,51⟩,
  ⟨[16,14,13],0x7,0x400000000000000000010,52⟩,
  ⟨[16,14,14],0x6,0x10,53⟩,
  ⟨[16,15,6],0x10620a,0x600c010020060080100000000000000000000000000000000000000000000000000000000000148010600ae0040,54⟩,
  ⟨[16,15,7],0x10620a,0xe400c018020060180100200000001000000000000000000000000000000000000000000000000148010600ae0040,55⟩,
  ⟨[16,15,8],0xc51c9,0x17c00c0180300c0080000000400000000000000000000000000000000000000000012700f000a30040,56⟩]
def gateData22 : Array RowGate := #[
  ⟨[16,15,9],0x441ca,0x180300c0080000300400000000000000008000000000000000000000000012700fb00ae0040,57⟩,
  ⟨[16,15,10],0x4189,0xc018060040180000000000000001000000000000000000000000d500930030,58⟩,
  ⟨[16,15,11],0x4188,0x5e8bc00600c0180600000000000002000000000000000000000ca00880030,59⟩,
  ⟨[16,15,12],0x7,0x400000000000000000010,60⟩,
  ⟨[16,15,13],0x6,0x10,61⟩,
  ⟨[16,15,14],0x6,0x800000000000000010,62⟩,
  ⟨[16,15,15],0x6,0x10,63⟩,
  ⟨[16,16,6],0x10620a,0x17600c018021742e40180200400001000000000000000000000000000000000000000000000000148010600ae0040,64⟩,
  ⟨[16,16,7],0xc51c9,0x17000c018b70060080100000400000000000000000000000000000000000000000012700f000a30040,65⟩,
  ⟨[16,16,8],0xc51c9,0x16c00c018b500600c0100200400000000000000000000000000000000000000000012700f000a30040,66⟩,
  ⟨[16,16,9],0x4189,0xc0180600400c0000000000000001000000000000000000000000d500930030,67⟩,
  ⟨[16,16,10],0x4188,0x368030060080180200000000000002000000000000000000000ca00880030,68⟩,
  ⟨[16,16,11],0x7,0x10,69⟩,
  ⟨[16,16,12],0x6,0x10,70⟩,
  ⟨[16,16,13],0x6,0x10,71⟩,
  ⟨[16,16,14],0x6,0x10,72⟩]
def gateData23 : Array RowGate := #[
  ⟨[16,16,15],0x6,0x800000000000000010,73⟩,
  ⟨[16,16,16],0x5,0x10,74⟩,
  ⟨[17,10,9],0x10620a,0x6018010020040080000000000001000000000000000000000000000000000000000000000000148010600ae0040,29⟩,
  ⟨[17,10,10],0x10620a,0xe200c0180200c0080000000000000802000000000000000000080000000000000000000000000148010600ae0040,30⟩,
  ⟨[17,11,9],0x10620a,0x600c0300200c0080000000000001000000000000000000000000000000000000000000000000148010600ae0040,31⟩,
  ⟨[17,11,10],0x451ca,0xc030020000000000100000000000000000008000000000000000000000000013200fb00ae0040,32⟩,
  ⟨[17,11,11],0xc51c9,0xe000c0180300c0080000000c00800000000000000010000000000000000000000012700f000a30040,33⟩,
  ⟨[17,12,8],0x10620a,0x600c010020040080000000000001000000000000000000000000000000000000000000000000148010600ae0040,34⟩,
  ⟨[17,12,9],0x10620a,0x16800c018030060180100000000001802000000000000000000080000000000000000000000000148010600ae0040,35⟩,
  ⟨[17,12,10],0xc51c9,0xe02cc018030040080000000c00800000000000000010000000000000000000000012700f000a30040,36⟩,
  ⟨[17,12,11],0x7,0x10,37⟩,
  ⟨[17,12,12],0x7,0x10,38⟩,
  ⟨[17,13,7],0x10620a,0x600c010020040080000000000001000000000000000000000000000000000000000000000000148010600ae0040,39⟩,
  ⟨[17,13,8],0x10620a,0x600c018020060080100000000001000000000000000000000000000000000000000000000000148010600ae0040,40⟩,
  ⟨[17,13,9],0xc51c9,0x16400c018030040080000000c00000000000000000000000000000000000000000012700f000a30040,41⟩,
  ⟨[17,13,10],0x7,0x10,42⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,13,11],0x7,0x10,43⟩,
  ⟨[17,13,12],0x7,0x10,44⟩,
  ⟨[17,13,13],0x7,0x10,45⟩,
  ⟨[17,14,7],0x10620a,0x600c018020060080100000000001000000000000000000000000000000000000000000000000148010600ae0040,46⟩,
  ⟨[17,14,8],0xc51c9,0x600c018030040080000000400000000000000000000000000000000000000000012700f000a30040,47⟩,
  ⟨[17,14,9],0x7,0x10,48⟩,
  ⟨[17,14,10],0x7,0x10,49⟩,
  ⟨[17,14,11],0x7,0x10,50⟩,
  ⟨[17,14,12],0x7,0x10,51⟩,
  ⟨[17,14,13],0x6,0x10,52⟩,
  ⟨[17,14,14],0x6,0x10,53⟩,
  ⟨[17,15,6],0x10620a,0x600c018020060080100000000001000000000000000000000000000000000000000000000000148010600ae0040,54⟩,
  ⟨[17,15,7],0xc51c9,0x600c018030040080000000400000000000000000000000000000000000000000012700f000a30040,55⟩,
  ⟨[17,15,8],0x7,0x10,56⟩,
  ⟨[17,15,9],0x7,0x10,57⟩,
  ⟨[17,15,10],0x7,0x10,58⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,15,11],0x7,0x10,59⟩,
  ⟨[17,15,12],0x6,0x10,60⟩,
  ⟨[17,15,13],0x6,0x10,61⟩,
  ⟨[17,15,14],0x6,0x800000000000000010,62⟩,
  ⟨[17,15,15],0x6,0x800000000000000010,63⟩,
  ⟨[17,16,6],0xc51c9,0x600c018b10060080100000400000000000000000000000000000000000000000012700f000a30040,64⟩,
  ⟨[17,16,7],0x7,0x10,65⟩,
  ⟨[17,16,8],0x7,0x10,66⟩,
  ⟨[17,16,9],0x7,0x10,67⟩,
  ⟨[17,16,10],0x7,0x10,68⟩,
  ⟨[17,16,11],0x6,0x10,69⟩,
  ⟨[17,16,12],0x6,0x10,70⟩,
  ⟨[17,16,13],0x6,0x10,71⟩,
  ⟨[17,16,14],0x6,0x800000000000000010,72⟩,
  ⟨[17,16,15],0x5,0x1000000000000010,73⟩,
  ⟨[17,16,16],0x5,0x10,74⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,17,6],0x7,0x10,75⟩,
  ⟨[17,17,7],0x7,0x10,76⟩,
  ⟨[17,17,8],0x7,0x10,77⟩,
  ⟨[17,17,9],0x7,0x10,78⟩,
  ⟨[17,17,10],0x6,0x10,79⟩,
  ⟨[17,17,11],0x6,0x10,80⟩,
  ⟨[17,17,12],0x6,0x10,81⟩,
  ⟨[17,17,13],0x6,0x800000000000000010,82⟩,
  ⟨[17,17,14],0x5,0x10,83⟩,
  ⟨[17,17,15],0x5,0x10,84⟩,
  ⟨[17,17,16],0x5,0x1000000000000010,85⟩,
  ⟨[17,17,17],0x5,0x1000000000000010,86⟩,
  ⟨[18,10,9],0x8,0x10,29⟩,
  ⟨[18,10,10],0x8,0x10,30⟩,
  ⟨[18,11,9],0x8,0x10,31⟩,
  ⟨[18,11,10],0x8,0x10,32⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,11,11],0x7,0x10,33⟩,
  ⟨[18,12,8],0x8,0x10,34⟩,
  ⟨[18,12,9],0x8,0x10,35⟩,
  ⟨[18,12,10],0x7,0x10,36⟩,
  ⟨[18,12,11],0x7,0x10,37⟩,
  ⟨[18,12,12],0x7,0x10,38⟩,
  ⟨[18,13,7],0x8,0x10,39⟩,
  ⟨[18,13,8],0x8,0x10,40⟩,
  ⟨[18,13,9],0x7,0x10,41⟩,
  ⟨[18,13,10],0x7,0x10,42⟩,
  ⟨[18,13,11],0x7,0x10,43⟩,
  ⟨[18,13,12],0x7,0x10,44⟩,
  ⟨[18,13,13],0x6,0x10,45⟩,
  ⟨[18,14,7],0x8,0x10,46⟩,
  ⟨[18,14,8],0x7,0x10,47⟩,
  ⟨[18,14,9],0x7,0x10,48⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,14,10],0x7,0x10,49⟩,
  ⟨[18,14,11],0x7,0x10,50⟩,
  ⟨[18,14,12],0x6,0x10,51⟩,
  ⟨[18,14,13],0x6,0x10,52⟩,
  ⟨[18,14,14],0x6,0x10,53⟩,
  ⟨[18,15,6],0x8,0x10,54⟩,
  ⟨[18,15,7],0x7,0x10,55⟩,
  ⟨[18,15,8],0x7,0x10,56⟩,
  ⟨[18,15,9],0x7,0x10,57⟩,
  ⟨[18,15,10],0x7,0x10,58⟩,
  ⟨[18,15,11],0x6,0x10,59⟩,
  ⟨[18,15,12],0x6,0x10,60⟩,
  ⟨[18,15,13],0x6,0x10,61⟩,
  ⟨[18,15,14],0x6,0x800000000000000010,62⟩,
  ⟨[18,15,15],0x5,0x10,63⟩,
  ⟨[18,16,6],0x7,0x10,64⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,16,7],0x7,0x10,65⟩,
  ⟨[18,16,8],0x7,0x10,66⟩,
  ⟨[18,16,9],0x7,0x10,67⟩,
  ⟨[18,16,10],0x6,0x10,68⟩,
  ⟨[18,16,11],0x6,0x10,69⟩,
  ⟨[18,16,12],0x6,0x10,70⟩,
  ⟨[18,16,13],0x6,0x10,71⟩,
  ⟨[18,16,14],0x5,0x10,72⟩,
  ⟨[18,16,15],0x5,0x1000000000000010,73⟩,
  ⟨[18,16,16],0x5,0x1000000000000010,74⟩,
  ⟨[18,17,6],0x7,0x10,75⟩,
  ⟨[18,17,7],0x7,0x10,76⟩,
  ⟨[18,17,8],0x7,0x10,77⟩,
  ⟨[18,17,9],0x6,0x10,78⟩,
  ⟨[18,17,10],0x6,0x10,79⟩,
  ⟨[18,17,11],0x6,0x10,80⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,17,12],0x6,0x10,81⟩,
  ⟨[18,17,13],0x5,0x10,82⟩,
  ⟨[18,17,14],0x5,0x10,83⟩,
  ⟨[18,17,15],0x5,0x1000000000000010,84⟩,
  ⟨[18,17,16],0x5,0x1000000000000010,85⟩,
  ⟨[18,17,17],0x5,0x1002000000000010,86⟩,
  ⟨[18,18,5],0x7,0x10,87⟩,
  ⟨[18,18,6],0x7,0x10,88⟩,
  ⟨[18,18,7],0x7,0x10,89⟩,
  ⟨[18,18,8],0x6,0x10,90⟩,
  ⟨[18,18,9],0x6,0x10,91⟩,
  ⟨[18,18,10],0x6,0x10,92⟩,
  ⟨[18,18,11],0x6,0x10,93⟩,
  ⟨[18,18,12],0x5,0x10,94⟩,
  ⟨[18,18,13],0x5,0x10,95⟩,
  ⟨[18,18,14],0x5,0x1000000000000010,96⟩]
def gateData31 : Array RowGate := #[
  ⟨[18,18,15],0x5,0x1000000000000010,97⟩,
  ⟨[18,18,16],0x5,0x1002000000000010,98⟩,
  ⟨[18,18,17],0x4,0x2000000000010,99⟩,
  ⟨[18,18,18],0x4,0x2000000000010,100⟩,
  ⟨[19,10,9],0x8,0x10,29⟩,
  ⟨[19,10,10],0x8,0x10,30⟩,
  ⟨[19,11,9],0x8,0x10,31⟩,
  ⟨[19,11,10],0x7,0x10,32⟩,
  ⟨[19,11,11],0x7,0x10,33⟩,
  ⟨[19,12,8],0x8,0x10,34⟩,
  ⟨[19,12,9],0x7,0x10,35⟩,
  ⟨[19,12,10],0x7,0x10,36⟩,
  ⟨[19,12,11],0x7,0x10,37⟩,
  ⟨[19,12,12],0x7,0x10,38⟩,
  ⟨[19,13,7],0x8,0x10,39⟩,
  ⟨[19,13,8],0x7,0x10,40⟩]
def gateData32 : Array RowGate := #[
  ⟨[19,13,9],0x7,0x10,41⟩,
  ⟨[19,13,10],0x7,0x10,42⟩,
  ⟨[19,13,11],0x7,0x10,43⟩,
  ⟨[19,13,12],0x6,0x10,44⟩,
  ⟨[19,13,13],0x6,0x10,45⟩,
  ⟨[19,14,7],0x7,0x10,46⟩,
  ⟨[19,14,8],0x7,0x10,47⟩,
  ⟨[19,14,9],0x7,0x10,48⟩,
  ⟨[19,14,10],0x7,0x10,49⟩,
  ⟨[19,14,11],0x6,0x10,50⟩,
  ⟨[19,14,12],0x6,0x10,51⟩,
  ⟨[19,14,13],0x6,0x10,52⟩,
  ⟨[19,14,14],0x6,0x800000000000000010,53⟩,
  ⟨[19,15,6],0x7,0x10,54⟩,
  ⟨[19,15,7],0x7,0x10,55⟩,
  ⟨[19,15,8],0x7,0x10,56⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,15,9],0x7,0x10,57⟩,
  ⟨[19,15,10],0x6,0x10,58⟩,
  ⟨[19,15,11],0x6,0x10,59⟩,
  ⟨[19,15,12],0x6,0x10,60⟩,
  ⟨[19,15,13],0x6,0x800000000000000010,61⟩,
  ⟨[19,15,14],0x5,0x10,62⟩,
  ⟨[19,15,15],0x5,0x10,63⟩,
  ⟨[19,16,6],0x7,0x10,64⟩,
  ⟨[19,16,7],0x7,0x10,65⟩,
  ⟨[19,16,8],0x7,0x10,66⟩,
  ⟨[19,16,9],0x6,0x10,67⟩,
  ⟨[19,16,10],0x6,0x10,68⟩,
  ⟨[19,16,11],0x6,0x10,69⟩,
  ⟨[19,16,12],0x6,0x10,70⟩,
  ⟨[19,16,13],0x5,0x10,71⟩,
  ⟨[19,16,14],0x5,0x10,72⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,16,15],0x5,0x1000000000000010,73⟩,
  ⟨[19,16,16],0x5,0x1000000000000010,74⟩,
  ⟨[19,17,6],0x7,0x10,75⟩,
  ⟨[19,17,7],0x7,0x10,76⟩,
  ⟨[19,17,8],0x6,0x10,77⟩,
  ⟨[19,17,9],0x6,0x10,78⟩,
  ⟨[19,17,10],0x6,0x10,79⟩,
  ⟨[19,17,11],0x6,0x10,80⟩,
  ⟨[19,17,12],0x5,0x10,81⟩,
  ⟨[19,17,13],0x5,0x10,82⟩,
  ⟨[19,17,14],0x5,0x10,83⟩,
  ⟨[19,17,15],0x5,0x1000000000000010,84⟩,
  ⟨[19,17,16],0x5,0x1000000000000010,85⟩,
  ⟨[19,18,5],0x7,0x10,87⟩,
  ⟨[19,18,6],0x7,0x10,88⟩,
  ⟨[19,18,7],0x6,0x10,89⟩]
def gateData35 : Array RowGate := #[
  ⟨[19,18,8],0x6,0x10,90⟩,
  ⟨[19,18,9],0x6,0x10,91⟩,
  ⟨[19,18,10],0x6,0x10,92⟩,
  ⟨[19,18,11],0x5,0x10,93⟩,
  ⟨[19,18,12],0x5,0x10,94⟩,
  ⟨[19,18,13],0x5,0x10,95⟩,
  ⟨[19,18,14],0x5,0x1000000000000010,96⟩,
  ⟨[19,18,15],0x5,0x1000000000000010,97⟩,
  ⟨[19,19,5],0x7,0x10,101⟩,
  ⟨[19,19,6],0x6,0x10,102⟩,
  ⟨[19,19,7],0x6,0x10,103⟩,
  ⟨[19,19,8],0x6,0x10,104⟩,
  ⟨[19,19,9],0x6,0x10,105⟩,
  ⟨[19,19,10],0x5,0x10,106⟩,
  ⟨[19,19,11],0x5,0x10,107⟩,
  ⟨[19,19,12],0x5,0x10,108⟩]
def gateData36 : Array RowGate := #[
  ⟨[19,19,13],0x5,0x1000000000000010,109⟩,
  ⟨[19,19,14],0x5,0x1000000000000010,110⟩,
  ⟨[20,10,9],0x8,0x10,29⟩,
  ⟨[20,10,10],0x7,0x10,30⟩,
  ⟨[20,11,9],0x7,0x10,31⟩,
  ⟨[20,11,10],0x7,0x10,32⟩,
  ⟨[20,11,11],0x7,0x10,33⟩,
  ⟨[20,12,8],0x7,0x10,34⟩,
  ⟨[20,12,9],0x7,0x10,35⟩,
  ⟨[20,12,10],0x7,0x10,36⟩,
  ⟨[20,12,11],0x7,0x10,37⟩,
  ⟨[20,12,12],0x6,0x10,38⟩,
  ⟨[20,13,7],0x7,0x10,39⟩,
  ⟨[20,13,8],0x7,0x10,40⟩,
  ⟨[20,13,9],0x7,0x10,41⟩,
  ⟨[20,13,10],0x7,0x10,42⟩]
def gateData37 : Array RowGate := #[
  ⟨[20,13,11],0x6,0x10,43⟩,
  ⟨[20,13,12],0x6,0x10,44⟩,
  ⟨[20,13,13],0x6,0x10,45⟩,
  ⟨[20,14,7],0x7,0x10,46⟩,
  ⟨[20,14,8],0x7,0x10,47⟩,
  ⟨[20,14,9],0x7,0x10,48⟩,
  ⟨[20,14,10],0x6,0x10,49⟩,
  ⟨[20,14,11],0x6,0x10,50⟩,
  ⟨[20,14,12],0x6,0x10,51⟩,
  ⟨[20,14,13],0x6,0x10,52⟩,
  ⟨[20,14,14],0x5,0x10,53⟩,
  ⟨[20,15,6],0x7,0x10,54⟩,
  ⟨[20,15,7],0x7,0x10,55⟩,
  ⟨[20,15,8],0x7,0x10,56⟩,
  ⟨[20,15,9],0x6,0x10,57⟩,
  ⟨[20,15,10],0x6,0x10,58⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,15,11],0x6,0x10,59⟩,
  ⟨[20,15,12],0x6,0x10,60⟩,
  ⟨[20,15,13],0x5,0x10,61⟩,
  ⟨[20,15,14],0x5,0x10,62⟩,
  ⟨[20,15,15],0x5,0x1000000000000010,63⟩,
  ⟨[20,16,6],0x7,0x10,64⟩,
  ⟨[20,16,7],0x7,0x10,65⟩,
  ⟨[20,16,8],0x6,0x10,66⟩,
  ⟨[20,16,9],0x6,0x10,67⟩,
  ⟨[20,16,10],0x6,0x10,68⟩,
  ⟨[20,16,11],0x6,0x10,69⟩,
  ⟨[20,16,12],0x5,0x10,70⟩,
  ⟨[20,16,13],0x5,0x10,71⟩,
  ⟨[20,16,14],0x5,0x1000000000000010,72⟩,
  ⟨[20,17,6],0x7,0x10,75⟩,
  ⟨[20,17,7],0x6,0x10,76⟩]
def gateData39 : Array RowGate := #[
  ⟨[20,17,8],0x6,0x10,77⟩,
  ⟨[20,17,9],0x6,0x10,78⟩,
  ⟨[20,17,10],0x6,0x10,79⟩,
  ⟨[20,17,11],0x5,0x10,80⟩,
  ⟨[20,17,12],0x5,0x10,81⟩,
  ⟨[20,17,13],0x5,0x1000000000000010,82⟩,
  ⟨[20,18,5],0x7,0x10,87⟩,
  ⟨[20,18,6],0x6,0x10,88⟩,
  ⟨[20,18,7],0x6,0x10,89⟩,
  ⟨[20,18,8],0x6,0x10,90⟩,
  ⟨[20,18,9],0x6,0x10,91⟩,
  ⟨[20,18,10],0x5,0x10,92⟩,
  ⟨[20,18,11],0x5,0x10,93⟩,
  ⟨[20,18,12],0x5,0x10,94⟩,
  ⟨[20,19,5],0x6,0x10,101⟩,
  ⟨[20,19,6],0x6,0x10,102⟩]
def gateData40 : Array RowGate := #[
  ⟨[20,19,7],0x6,0x10,103⟩,
  ⟨[20,19,8],0x6,0x10,104⟩,
  ⟨[20,19,9],0x5,0x10,105⟩,
  ⟨[20,19,10],0x5,0x10,106⟩,
  ⟨[20,19,11],0x5,0x10,107⟩,
  ⟨[20,20,5],0x6,0x10,116⟩,
  ⟨[20,20,6],0x6,0x10,117⟩,
  ⟨[20,20,7],0x6,0x10,118⟩,
  ⟨[20,20,8],0x5,0x10,119⟩,
  ⟨[20,20,9],0x5,0x10,120⟩,
  ⟨[20,20,10],0x5,0x10,121⟩,
  ⟨[21,10,9],0x7,0x10,29⟩,
  ⟨[21,10,10],0x7,0x10,30⟩,
  ⟨[21,11,9],0x7,0x10,31⟩,
  ⟨[21,11,10],0x7,0x10,32⟩,
  ⟨[21,11,11],0x7,0x10,33⟩]
def gateData41 : Array RowGate := #[
  ⟨[21,12,8],0x7,0x10,34⟩,
  ⟨[21,12,9],0x7,0x10,35⟩,
  ⟨[21,12,10],0x7,0x10,36⟩,
  ⟨[21,12,11],0x6,0x10,37⟩,
  ⟨[21,12,12],0x6,0x10,38⟩,
  ⟨[21,13,7],0x7,0x10,39⟩,
  ⟨[21,13,8],0x7,0x10,40⟩,
  ⟨[21,13,9],0x7,0x10,41⟩,
  ⟨[21,13,10],0x6,0x10,42⟩,
  ⟨[21,13,11],0x6,0x10,43⟩,
  ⟨[21,13,12],0x6,0x10,44⟩,
  ⟨[21,13,13],0x6,0x10,45⟩,
  ⟨[21,14,7],0x7,0x10,46⟩,
  ⟨[21,14,8],0x7,0x10,47⟩,
  ⟨[21,14,9],0x6,0x10,48⟩,
  ⟨[21,14,10],0x6,0x10,49⟩]
def gateData42 : Array RowGate := #[
  ⟨[21,14,11],0x6,0x10,50⟩,
  ⟨[21,14,12],0x6,0x10,51⟩,
  ⟨[21,14,13],0x5,0x10,52⟩,
  ⟨[21,15,6],0x7,0x10,54⟩,
  ⟨[21,15,7],0x7,0x10,55⟩,
  ⟨[21,15,8],0x6,0x10,56⟩,
  ⟨[21,15,9],0x6,0x10,57⟩,
  ⟨[21,15,10],0x6,0x10,58⟩,
  ⟨[21,15,11],0x6,0x10,59⟩,
  ⟨[21,15,12],0x5,0x10,60⟩,
  ⟨[21,16,6],0x7,0x10,64⟩,
  ⟨[21,16,7],0x6,0x10,65⟩,
  ⟨[21,16,8],0x6,0x10,66⟩,
  ⟨[21,16,9],0x6,0x10,67⟩,
  ⟨[21,16,10],0x6,0x10,68⟩,
  ⟨[21,16,11],0x5,0x10,69⟩]
def gateData43 : Array RowGate := #[
  ⟨[21,17,6],0x6,0x10,75⟩,
  ⟨[21,17,7],0x6,0x10,76⟩,
  ⟨[21,17,8],0x6,0x10,77⟩,
  ⟨[21,17,9],0x6,0x10,78⟩,
  ⟨[21,17,10],0x5,0x10,79⟩,
  ⟨[21,18,5],0x6,0x10,87⟩,
  ⟨[21,18,6],0x6,0x10,88⟩,
  ⟨[21,18,7],0x6,0x10,89⟩,
  ⟨[21,18,8],0x6,0x10,90⟩,
  ⟨[21,18,9],0x5,0x10,91⟩,
  ⟨[21,19,5],0x6,0x10,101⟩,
  ⟨[21,19,6],0x6,0x10,102⟩,
  ⟨[21,19,7],0x6,0x10,103⟩,
  ⟨[21,19,8],0x5,0x10,104⟩,
  ⟨[21,20,5],0x6,0x10,116⟩,
  ⟨[21,20,6],0x6,0x10,117⟩]
def gateData44 : Array RowGate := #[
  ⟨[21,20,7],0x5,0x10,118⟩,
  ⟨[21,21,5],0x6,0x10,132⟩,
  ⟨[21,21,6],0x5,0x10,133⟩,
  ⟨[22,10,9],0x7,0x10,29⟩,
  ⟨[22,10,10],0x7,0x10,30⟩,
  ⟨[22,11,9],0x7,0x10,31⟩,
  ⟨[22,11,10],0x7,0x10,32⟩,
  ⟨[22,11,11],0x6,0x10,33⟩,
  ⟨[22,12,8],0x7,0x10,34⟩,
  ⟨[22,12,9],0x7,0x10,35⟩,
  ⟨[22,12,10],0x6,0x10,36⟩,
  ⟨[22,12,11],0x6,0x10,37⟩,
  ⟨[22,12,12],0x6,0x10,38⟩,
  ⟨[22,13,7],0x7,0x10,39⟩,
  ⟨[22,13,8],0x7,0x10,40⟩,
  ⟨[22,13,9],0x6,0x10,41⟩]
def gateData45 : Array RowGate := #[
  ⟨[22,13,10],0x6,0x10,42⟩,
  ⟨[22,13,11],0x6,0x10,43⟩,
  ⟨[22,14,7],0x7,0x10,46⟩,
  ⟨[22,14,8],0x6,0x10,47⟩,
  ⟨[22,14,9],0x6,0x10,48⟩,
  ⟨[22,14,10],0x6,0x10,49⟩,
  ⟨[22,15,6],0x7,0x10,54⟩,
  ⟨[22,15,7],0x6,0x10,55⟩,
  ⟨[22,15,8],0x6,0x10,56⟩,
  ⟨[22,15,9],0x6,0x10,57⟩,
  ⟨[22,16,6],0x6,0x10,64⟩,
  ⟨[22,16,7],0x6,0x10,65⟩,
  ⟨[22,16,8],0x6,0x10,66⟩,
  ⟨[22,17,6],0x6,0x10,75⟩,
  ⟨[22,17,7],0x6,0x10,76⟩,
  ⟨[22,18,5],0x6,0x10,87⟩]
def gateData46 : Array RowGate := #[
  ⟨[22,18,6],0x6,0x10,88⟩,
  ⟨[22,19,5],0x6,0x10,101⟩,
  ⟨[23,10,9],0x7,0x10,29⟩,
  ⟨[23,10,10],0x7,0x10,30⟩,
  ⟨[23,11,9],0x7,0x10,31⟩,
  ⟨[23,11,10],0x6,0x10,32⟩,
  ⟨[23,12,8],0x7,0x10,34⟩,
  ⟨[23,12,9],0x6,0x10,35⟩,
  ⟨[23,13,7],0x7,0x10,39⟩,
  ⟨[23,13,8],0x6,0x10,40⟩,
  ⟨[23,14,7],0x6,0x10,46⟩,
  ⟨[23,15,6],0x6,0x10,54⟩,
  ⟨[10,10,10,9],0x31400000000010c620b,0x2b06202c0d00b01602c058030060180100300c0180100000000c01000004000000000000040000000000000000000000000000246020f000000000000000000000000020401e301a1014900d0,230⟩,
  ⟨[10,10,10,10],0x21400000000000841ca,0x200310340680580b01600c010030040080000200400000000000000008000000000000000000000000020401cd000000000000000000000000000001b7018b013e00d0,231⟩,
  ⟨[11,10,10,9],0x21000000000000c51ca,0xec0600b018030060b000c008030060040000000600400800000000000008000000000000000000000000020f01e3000000000000000000000000000001c2018b013e00d0,230⟩,
  ⟨[11,10,10,10],0x11000000000000841ca,0xc40640580c01800c01003004008000060020080000000000000801000000000000000000000001f901cd000000000000000000000000000001b7018b013e00d0,231⟩]
def gateData47 : Array RowGate := #[
  ⟨[11,11,10,9],0xc00000000000851ca,0x2c0600c006008018060040080000300c0080000000000000801000000000000000000000001c8000000000000000000000000000001b2017b012e00c0,232⟩,
  ⟨[11,11,10,10],0xc00000000000841c9,0xb0160300180300600c010020060180100000000000000002000000000000000000001b20000000000000000000000000000019c0170012300c0,233⟩,
  ⟨[11,11,11,9],0xc00000000000841c9,0xb0160300180300600c010020060180080200000000000000000000000000000000001b20000000000000000000000000000019c0170012300c0,234⟩,
  ⟨[11,11,11,10],0x1100000000000004189,0x800680d00b01600c018060040180080200000000001000000000000000000000001cd01a1000000000000000000000000000000000175013300d0,235⟩,
  ⟨[11,11,11,11],0xc0000000000043188,0x1a01602c300030060080180600200800000000000000000000000000001860000000000000000000000000000017b015a011800c0,236⟩,
  ⟨[12,10,10,9],0x21000000000000841c9,0x760300c80c0180300180300c018000000060080100000000000000000000000000000000000001ee01c2000000000000000000000000000001ac0180013300d0,230⟩,
  ⟨[12,10,10,10],0x11000000000000441c9,0x31019018030060030060080100015e0180100000000000001000000000000000000000001e301b7000000000000000000000000000001ac0180013300d0,231⟩,
  ⟨[12,11,10,9],0xc00000000000841c9,0x19018030570030060080100015a00c0100000000000001000000000000000000000001b20000000000000000000000000000019c0170012300c0,232⟩,
  ⟨[12,11,10,10],0x3189,0x180200400c010000000000006f002000000000000000000000d500930030,233⟩,
  ⟨[12,11,11,9],0x4189,0x2b00180200400c0300200000000001000000000000000000000000d500930030,234⟩,
  ⟨[12,11,11,10],0x3148,0x60180100100400000000002000000000000000000000bf00880030,235⟩,
  ⟨[12,11,11,11],0x2148,0xc01006002008000000dc004000000000000000000bf00880030,236⟩,
  ⟨[12,12,10,9],0x3189,0x180200000c0300200000000001000000000000000000000000d500930030,237⟩,
  ⟨[12,12,10,10],0x3148,0x60180100300400000000002000000000000000000000bf00880030,238⟩,
  ⟨[12,12,11,9],0x3148,0x60180100300200000000002000000000000000000000bf00880030,239⟩,
  ⟨[12,12,11,10],0x3148,0x15600c0100600200800000154004000000000000000000bf00880030,240⟩]
def gateData48 : Array RowGate := #[
  ⟨[12,12,11,11],0x1107,0x601800800000004008000000000000000a9007d0030,241⟩,
  ⟨[12,12,12,8],0x3148,0x60180100300400000000002000000000000000000000bf00880030,242⟩,
  ⟨[12,12,12,9],0x3148,0x15200c010a800c0080000014e004000000000000000000bf00880030,243⟩,
  ⟨[12,12,12,10],0x1107,0x601800800000004008000000000000000a9007d0030,244⟩,
  ⟨[12,12,12,11],0x2107,0x300600c03000000004008000000000000000a9007d0030,245⟩,
  ⟨[12,12,12,12],0x2107,0xa600629401802000004008010000000000000a9007d0030,246⟩,
  ⟨[13,10,10,9],0x84189,0x30060180300200001800800000000000000000000000000000000000011100e500a30040,230⟩,
  ⟨[13,10,10,10],0x4189,0xc018020040180080200000000001000000000000000000000000d500930030,231⟩,
  ⟨[13,11,10,9],0x4189,0xc0300200000c0300200000000001000000000000000000000000d500930030,232⟩,
  ⟨[13,11,10,10],0x3148,0x600c0100200000000000002000000000000000000000bf00880030,233⟩,
  ⟨[13,11,11,9],0x3148,0x600c0100600200000000000000000000000000000000bf00880030,234⟩,
  ⟨[13,11,11,10],0x3147,0xc0180200c00800000000000000000000000000000b4007d0030,235⟩,
  ⟨[13,11,11,11],0x1107,0x601801000000004000000000000000000a9007d0030,236⟩,
  ⟨[13,12,10,9],0x3148,0x60180100600200800000000000000000000000000000bf00880030,237⟩,
  ⟨[13,12,10,10],0x3147,0xc0180200600800000000000000000000000000000b4007d0030,238⟩,
  ⟨[13,12,11,9],0x3147,0xc0180200601800000000000000000000000000000b4007d0030,239⟩]
def gateData49 : Array RowGate := #[
  ⟨[13,12,11,10],0x3147,0x2900180300601801000000004000000000000000000b4007d0030,240⟩,
  ⟨[13,12,11,11],0x1107,0x600c00800000004008000000000000000a9007d0030,241⟩,
  ⟨[13,12,12,8],0x3147,0xc0180200600800000000000000000000000000000b4007d0030,242⟩,
  ⟨[13,12,12,9],0x3147,0x28c0180314400c01000000004000000000000000000b4007d0030,243⟩,
  ⟨[13,12,12,10],0x1107,0x600c00800000184008000000000000000a9007d0030,244⟩,
  ⟨[13,12,12,11],0x2107,0xa10c02800300000027c008000000000000000a9007d0030,245⟩,
  ⟨[13,12,12,12],0x1107,0x627801802000004008010000000000000a9007d0030,246⟩,
  ⟨[13,13,10,9],0x3147,0xc0180200600800000000000000000000000000000b4007d0030,247⟩,
  ⟨[13,13,10,10],0x1107,0x601800000000004000000000000000000a9007d0030,248⟩,
  ⟨[13,13,11,9],0x3147,0x1b40180313a00c00000000000000000000000000000b4007d0030,249⟩,
  ⟨[13,13,11,10],0x1107,0x600c01000000004000000000000000000a9007d0030,250⟩,
  ⟨[13,13,11,11],0x1107,0xd81ac030000001a8008000000000000000a9007d0030,251⟩,
  ⟨[13,13,12,8],0x3147,0x2700180300600800000000000000000000000000000b4007d0030,252⟩,
  ⟨[13,13,12,9],0x1107,0x600c01000000004000000000000000000a9007d0030,253⟩,
  ⟨[13,13,12,10],0x1107,0xd81ac030000001a8008000000000000000a9007d0030,254⟩,
  ⟨[13,13,12,11],0x1107,0x600c03002000004008000000000000000a9007d0030,255⟩]
def gateData50 : Array RowGate := #[
  ⟨[13,13,12,12],0xc6,0x300c000008010000000000000620020,256⟩,
  ⟨[13,13,13,7],0x3147,0x26c0180300600800000000000000000000000000000b4007d0030,257⟩,
  ⟨[13,13,13,8],0x1107,0x600c01000000004000000000000000000a9007d0030,258⟩,
  ⟨[13,13,13,9],0x1107,0x13426403002000004000000000000000000a9007d0030,259⟩,
  ⟨[13,13,13,10],0x1107,0x600c03002000004008000000000000000a9007d0030,260⟩,
  ⟨[13,13,13,11],0xc6,0x300c000008010000000000000620020,261⟩,
  ⟨[13,13,13,12],0xc5,0x13000c010010000000000000570020,262⟩,
  ⟨[13,13,13,13],0x5,0x1002000000000010,263⟩,
  ⟨[14,10,10,9],0x4189,0xc0300200000c0300000000000001002000000000000000000000d500930030,230⟩,
  ⟨[14,10,10,10],0x3147,0xc0100200200800000000004000000000000000000b4007d0030,231⟩,
  ⟨[14,11,10,9],0x3147,0x180100000600800000000000000000000000000000b4007d0030,232⟩,
  ⟨[14,11,10,10],0x3147,0x25c0180200c00800000000004000000000000000000b4007d0030,233⟩,
  ⟨[14,11,11,9],0x3147,0x2580180200c00400000000004000000000000000000b4007d0030,234⟩,
  ⟨[14,11,11,10],0x3147,0xc0180200c00401000000000000000000000000000b4007d0030,235⟩,
  ⟨[14,11,11,11],0x1107,0x601800800000004000000000000000000a9007d0030,236⟩,
  ⟨[14,12,10,9],0x2148,0x180100600200800000000004000000000000000000bf00880030,237⟩]
def gateData51 : Array RowGate := #[
  ⟨[14,12,10,10],0x3147,0xc0180200601801000000000000000000000000000b4007d0030,238⟩,
  ⟨[14,12,11,9],0x3147,0xc0180200601801000000000000000000000000000b4007d0030,239⟩,
  ⟨[14,12,11,10],0x1107,0x601800800000004000000000000000000a9007d0030,240⟩,
  ⟨[14,12,11,11],0x1107,0x600c03002000004008000000000000000a9007d0030,241⟩,
  ⟨[14,12,12,8],0x3147,0xc0180200601800000000000000000000000000000b4007d0030,242⟩,
  ⟨[14,12,12,9],0x1107,0x600c03000000004000000000000000000a9007d0030,243⟩,
  ⟨[14,12,12,10],0x1107,0x600c03002000254008000000000000000a9007d0030,244⟩,
  ⟨[14,12,12,11],0x5,0x10,245⟩,
  ⟨[14,12,12,12],0x5,0x1000000000000010,246⟩,
  ⟨[14,13,10,9],0x3147,0xc0180200601801000000000000000000000000000b4007d0030,247⟩,
  ⟨[14,13,10,10],0x1107,0x601801000000004000000000000000000a9007d0030,248⟩,
  ⟨[14,13,11,9],0x1107,0x600c01000000000000000000000000000a9007d0030,249⟩,
  ⟨[14,13,11,10],0x1107,0x600c03000000004000000000000000000a9007d0030,250⟩,
  ⟨[14,13,11,11],0x5,0x10,251⟩,
  ⟨[14,13,12,8],0x3147,0x2500180300601801000000000000000000000000000b4007d0030,252⟩,
  ⟨[14,13,12,9],0x1107,0x600c03002000004000000000000000000a9007d0030,253⟩]
def gateData52 : Array RowGate := #[
  ⟨[14,13,12,10],0x5,0x10,254⟩,
  ⟨[14,13,12,11],0x5,0x10,255⟩,
  ⟨[14,13,12,12],0x5,0x1000000000000010,256⟩,
  ⟨[14,13,13,7],0x1107,0x601801000000000000000000000000000a9007d0030,257⟩,
  ⟨[14,13,13,8],0x1107,0x600c03002000004000000000000000000a9007d0030,258⟩,
  ⟨[14,13,13,9],0x5,0x10,259⟩,
  ⟨[14,13,13,10],0x5,0x10,260⟩,
  ⟨[14,13,13,11],0x5,0x1000000000000010,261⟩,
  ⟨[14,13,13,12],0x5,0x1000000000000010,262⟩,
  ⟨[14,13,13,13],0x4,0x2000000000010,263⟩,
  ⟨[14,14,10,9],0x1107,0x600c03000000000000000000000000000a9007d0030,264⟩,
  ⟨[14,14,10,10],0x1107,0x600c03002000004000000000000000000a9007d0030,265⟩,
  ⟨[14,14,11,9],0x1107,0x600c03002000004000000000000000000a9007d0030,266⟩,
  ⟨[14,14,11,10],0x5,0x10,267⟩,
  ⟨[14,14,11,11],0x5,0x10,268⟩,
  ⟨[14,14,12,8],0x3147,0x24c4900312200c03000000004000000000000000000b4007d0030,269⟩]
def gateData53 : Array RowGate := #[
  ⟨[14,14,12,9],0x5,0x10,270⟩,
  ⟨[14,14,12,10],0x5,0x10,271⟩,
  ⟨[14,14,12,11],0x5,0x1000000000000010,272⟩,
  ⟨[14,14,12,12],0x5,0x1000000000000010,273⟩,
  ⟨[14,14,13,7],0x1107,0x600c03000000004000000000000000000a9007d0030,274⟩,
  ⟨[14,14,13,8],0x5,0x10,275⟩,
  ⟨[14,14,13,9],0x5,0x10,276⟩,
  ⟨[14,14,13,10],0x5,0x1000000000000010,277⟩,
  ⟨[14,14,13,11],0x5,0x1000000000000010,278⟩,
  ⟨[14,14,13,12],0x4,0x2000000000010,279⟩,
  ⟨[14,14,13,13],0x4,0x2000000000010,280⟩,
  ⟨[14,14,14,7],0x5,0x10,281⟩,
  ⟨[14,14,14,8],0x5,0x10,282⟩,
  ⟨[14,14,14,9],0x5,0x1000000000000010,283⟩,
  ⟨[14,14,14,10],0x5,0x1000000000000010,284⟩,
  ⟨[14,14,14,11],0x4,0x2000000000010,285⟩]
def gateData54 : Array RowGate := #[
  ⟨[14,14,14,12],0x4,0x2000000000010,286⟩,
  ⟨[14,14,14,13],0x4,0x2000000000010,287⟩,
  ⟨[14,14,14,14],0x4,0x2000000000010,288⟩,
  ⟨[15,10,10,9],0x3147,0x180100000c00000000000000000000000000000000b4007d0030,230⟩,
  ⟨[15,10,10,10],0x3147,0xc0180200c00800000000004000000000000000000b4007d0030,231⟩,
  ⟨[15,11,10,9],0x3147,0xc0300000600800000000000000000000000000000b4007d0030,232⟩,
  ⟨[15,11,10,10],0x6,0x10,233⟩,
  ⟨[15,11,11,9],0x6,0x10,234⟩,
  ⟨[15,11,11,10],0x6,0x10,235⟩,
  ⟨[15,11,11,11],0x5,0x10,236⟩,
  ⟨[15,12,10,9],0x6,0x10,237⟩,
  ⟨[15,12,10,10],0x6,0x10,238⟩,
  ⟨[15,12,11,9],0x6,0x10,239⟩,
  ⟨[15,12,11,10],0x5,0x10,240⟩,
  ⟨[15,12,11,11],0x5,0x10,241⟩,
  ⟨[15,12,12,8],0x6,0x10,242⟩]
def gateData55 : Array RowGate := #[
  ⟨[15,12,12,9],0x5,0x10,243⟩,
  ⟨[15,12,12,10],0x5,0x10,244⟩,
  ⟨[15,12,12,11],0x5,0x1000000000000010,245⟩,
  ⟨[15,12,12,12],0x5,0x1000000000000010,246⟩,
  ⟨[15,13,10,9],0x6,0x10,247⟩,
  ⟨[15,13,10,10],0x5,0x10,248⟩,
  ⟨[15,13,11,9],0x5,0x10,249⟩,
  ⟨[15,13,11,10],0x5,0x10,250⟩,
  ⟨[15,13,11,11],0x5,0x10,251⟩,
  ⟨[15,13,12,8],0x5,0x10,252⟩,
  ⟨[15,13,12,9],0x5,0x10,253⟩,
  ⟨[15,13,12,10],0x5,0x10,254⟩,
  ⟨[15,13,12,11],0x5,0x10,255⟩,
  ⟨[15,13,12,12],0x5,0x1000000000000010,256⟩,
  ⟨[15,13,13,7],0x5,0x10,257⟩,
  ⟨[15,13,13,8],0x5,0x10,258⟩]
def gateData56 : Array RowGate := #[
  ⟨[15,13,13,9],0x5,0x10,259⟩,
  ⟨[15,13,13,10],0x5,0x10,260⟩,
  ⟨[15,13,13,11],0x5,0x1000000000000010,261⟩,
  ⟨[15,13,13,12],0x4,0x10,262⟩,
  ⟨[15,13,13,13],0x4,0x2000000000010,263⟩,
  ⟨[15,14,10,9],0x5,0x10,264⟩,
  ⟨[15,14,10,10],0x5,0x10,265⟩,
  ⟨[15,14,11,9],0x5,0x10,266⟩,
  ⟨[15,14,11,10],0x5,0x1000000000000010,267⟩,
  ⟨[15,14,11,11],0x5,0x10,268⟩,
  ⟨[15,14,12,8],0x5,0x10,269⟩,
  ⟨[15,14,12,9],0x5,0x10,270⟩,
  ⟨[15,14,12,10],0x5,0x10,271⟩,
  ⟨[15,14,12,11],0x5,0x1000000000000010,272⟩,
  ⟨[15,14,12,12],0x4,0x10,273⟩,
  ⟨[15,14,13,7],0x5,0x10,274⟩]
def gateData57 : Array RowGate := #[
  ⟨[15,14,13,8],0x5,0x10,275⟩,
  ⟨[15,14,13,9],0x5,0x10,276⟩,
  ⟨[15,14,13,10],0x5,0x1000000000000010,277⟩,
  ⟨[15,14,13,11],0x4,0x10,278⟩,
  ⟨[15,14,13,12],0x4,0x2000000000010,279⟩,
  ⟨[15,14,13,13],0x4,0x2000000000010,280⟩,
  ⟨[15,14,14,7],0x5,0x10,281⟩,
  ⟨[15,14,14,8],0x5,0x10,282⟩,
  ⟨[15,14,14,9],0x5,0x1000000000000010,283⟩,
  ⟨[15,14,14,10],0x4,0x10,284⟩,
  ⟨[15,14,14,11],0x4,0x2000000000010,285⟩,
  ⟨[15,14,14,12],0x4,0x2000000000010,286⟩,
  ⟨[15,14,14,13],0x4,0x2000000000010,287⟩,
  ⟨[15,14,14,14],0x4,0x2004000000010,288⟩,
  ⟨[15,15,10,9],0x5,0x10,289⟩,
  ⟨[15,15,10,10],0x5,0x1000000000000010,290⟩]
def gateData58 : Array RowGate := #[
  ⟨[15,15,11,9],0x5,0x10,291⟩,
  ⟨[15,15,11,10],0x5,0x10,292⟩,
  ⟨[15,15,11,11],0x5,0x10,293⟩,
  ⟨[15,15,12,8],0x5,0x10,294⟩,
  ⟨[15,15,12,9],0x5,0x10,295⟩,
  ⟨[15,15,12,10],0x5,0x10,296⟩,
  ⟨[15,15,12,11],0x4,0x10,297⟩,
  ⟨[15,15,12,12],0x4,0x10,298⟩,
  ⟨[15,15,13,7],0x5,0x10,299⟩,
  ⟨[15,15,13,8],0x5,0x10,300⟩,
  ⟨[15,15,13,9],0x5,0x10,301⟩,
  ⟨[15,15,13,10],0x4,0x10,302⟩,
  ⟨[15,15,13,11],0x4,0x10,303⟩,
  ⟨[15,15,13,12],0x4,0x2000000000010,304⟩,
  ⟨[15,15,13,13],0x4,0x2000000000010,305⟩,
  ⟨[15,15,14,7],0x5,0x10,306⟩]
def gateData59 : Array RowGate := #[
  ⟨[15,15,14,8],0x5,0x10,307⟩,
  ⟨[15,15,14,9],0x4,0x10,308⟩,
  ⟨[15,15,14,10],0x4,0x10,309⟩,
  ⟨[15,15,14,11],0x4,0x2000000000010,310⟩,
  ⟨[15,15,14,12],0x4,0x2000000000010,311⟩,
  ⟨[15,15,14,13],0x4,0x2004000000010,312⟩,
  ⟨[15,15,14,14],0x3,0x4000000010,313⟩,
  ⟨[15,15,15,6],0x5,0x10,314⟩,
  ⟨[15,15,15,7],0x5,0x10,315⟩,
  ⟨[15,15,15,8],0x4,0x10,316⟩,
  ⟨[15,15,15,9],0x4,0x10,317⟩,
  ⟨[15,15,15,10],0x4,0x2000000000010,318⟩,
  ⟨[15,15,15,11],0x4,0x2000000000010,319⟩,
  ⟨[15,15,15,12],0x4,0x2004000000010,320⟩,
  ⟨[15,15,15,13],0x3,0x4000000010,321⟩,
  ⟨[15,15,15,14],0x3,0x4000000010,322⟩]
def gateData60 : Array RowGate := #[
  ⟨[15,15,15,15],0x3,0x7c000000010,323⟩,
  ⟨[16,10,10,9],0x6,0x10,230⟩,
  ⟨[16,10,10,10],0x6,0x10,231⟩,
  ⟨[16,11,10,9],0x6,0x10,232⟩,
  ⟨[16,11,10,10],0x6,0x10,233⟩,
  ⟨[16,11,11,9],0x6,0x10,234⟩,
  ⟨[16,11,11,10],0x5,0x10,235⟩,
  ⟨[16,11,11,11],0x5,0x10,236⟩,
  ⟨[16,12,10,9],0x6,0x10,237⟩,
  ⟨[16,12,10,10],0x5,0x10,238⟩,
  ⟨[16,12,11,9],0x5,0x10,239⟩,
  ⟨[16,12,11,10],0x5,0x10,240⟩,
  ⟨[16,12,11,11],0x5,0x10,241⟩,
  ⟨[16,12,12,8],0x5,0x10,242⟩,
  ⟨[16,12,12,9],0x5,0x10,243⟩,
  ⟨[16,12,12,10],0x5,0x10,244⟩]
def gateData61 : Array RowGate := #[
  ⟨[16,12,12,11],0x5,0x1000000000000010,245⟩,
  ⟨[16,12,12,12],0x5,0x1000000000000010,246⟩,
  ⟨[16,13,10,9],0x5,0x10,247⟩,
  ⟨[16,13,10,10],0x5,0x10,248⟩,
  ⟨[16,13,11,9],0x5,0x10,249⟩,
  ⟨[16,13,11,10],0x5,0x10,250⟩,
  ⟨[16,13,11,11],0x5,0x10,251⟩,
  ⟨[16,13,12,8],0x5,0x10,252⟩,
  ⟨[16,13,12,9],0x5,0x10,253⟩,
  ⟨[16,13,12,10],0x5,0x10,254⟩,
  ⟨[16,13,12,11],0x5,0x1000000000000010,255⟩,
  ⟨[16,13,12,12],0x4,0x10,256⟩,
  ⟨[16,13,13,7],0x5,0x10,257⟩,
  ⟨[16,13,13,8],0x5,0x10,258⟩,
  ⟨[16,13,13,9],0x5,0x10,259⟩,
  ⟨[16,13,13,10],0x5,0x1000000000000010,260⟩]
def gateData62 : Array RowGate := #[
  ⟨[16,13,13,11],0x4,0x10,261⟩,
  ⟨[16,13,13,12],0x4,0x10,262⟩,
  ⟨[16,13,13,13],0x4,0x2000000000010,263⟩,
  ⟨[16,14,10,9],0x5,0x10,264⟩,
  ⟨[16,14,10,10],0x5,0x10,265⟩,
  ⟨[16,14,11,9],0x5,0x10,266⟩,
  ⟨[16,14,11,10],0x5,0x1000000000000010,267⟩,
  ⟨[16,14,11,11],0x5,0x1000000000000010,268⟩,
  ⟨[16,14,12,8],0x5,0x10,269⟩,
  ⟨[16,14,12,9],0x5,0x10,270⟩,
  ⟨[16,14,12,10],0x5,0x1000000000000010,271⟩,
  ⟨[16,14,12,11],0x4,0x10,272⟩,
  ⟨[16,14,12,12],0x4,0x10,273⟩,
  ⟨[16,14,13,7],0x5,0x10,274⟩,
  ⟨[16,14,13,8],0x5,0x10,275⟩,
  ⟨[16,14,13,9],0x5,0x1000000000000010,276⟩]
def gateData63 : Array RowGate := #[
  ⟨[16,14,13,10],0x4,0x10,277⟩,
  ⟨[16,14,13,11],0x4,0x10,278⟩,
  ⟨[16,14,13,12],0x4,0x2000000000010,279⟩,
  ⟨[16,14,13,13],0x4,0x2000000000010,280⟩,
  ⟨[16,14,14,7],0x5,0x10,281⟩,
  ⟨[16,14,14,8],0x5,0x1000000000000010,282⟩,
  ⟨[16,14,14,9],0x4,0x10,283⟩,
  ⟨[16,14,14,10],0x4,0x10,284⟩,
  ⟨[16,14,14,11],0x4,0x2000000000010,285⟩,
  ⟨[16,14,14,12],0x4,0x2000000000010,286⟩,
  ⟨[16,14,14,13],0x4,0x2000000000010,287⟩,
  ⟨[16,14,14,14],0x3,0x4000000010,288⟩,
  ⟨[16,15,10,9],0x5,0x10,289⟩,
  ⟨[16,15,10,10],0x5,0x1000000000000010,290⟩,
  ⟨[16,15,11,9],0x5,0x10,291⟩,
  ⟨[16,15,11,10],0x5,0x1000000000000010,292⟩]
def gateData64 : Array RowGate := #[
  ⟨[16,15,11,11],0x4,0x10,293⟩,
  ⟨[16,15,12,8],0x5,0x10,294⟩,
  ⟨[16,15,12,9],0x5,0x1000000000000010,295⟩,
  ⟨[16,15,12,10],0x4,0x10,296⟩,
  ⟨[16,15,12,11],0x4,0x10,297⟩,
  ⟨[16,15,12,12],0x4,0x10,298⟩,
  ⟨[16,15,13,7],0x5,0x10,299⟩,
  ⟨[16,15,13,8],0x5,0x1000000000000010,300⟩,
  ⟨[16,15,13,9],0x4,0x10,301⟩,
  ⟨[16,15,13,10],0x4,0x10,302⟩,
  ⟨[16,15,13,11],0x4,0x10,303⟩,
  ⟨[16,15,13,12],0x4,0x2000000000010,304⟩,
  ⟨[16,15,13,13],0x4,0x2000000000010,305⟩,
  ⟨[16,15,14,7],0x5,0x10,306⟩,
  ⟨[16,15,14,8],0x4,0x10,307⟩,
  ⟨[16,15,14,9],0x4,0x10,308⟩]
def gateData65 : Array RowGate := #[
  ⟨[16,15,14,10],0x4,0x10,309⟩,
  ⟨[16,15,14,11],0x4,0x2000000000010,310⟩,
  ⟨[16,15,14,12],0x4,0x2000000000010,311⟩,
  ⟨[16,15,14,13],0x3,0x4000000010,312⟩,
  ⟨[16,15,15,6],0x5,0x10,314⟩,
  ⟨[16,15,15,7],0x4,0x10,315⟩,
  ⟨[16,15,15,8],0x4,0x10,316⟩,
  ⟨[16,15,15,9],0x4,0x10,317⟩,
  ⟨[16,15,15,10],0x4,0x2000000000010,318⟩,
  ⟨[16,15,15,11],0x4,0x2000000000010,319⟩,
  ⟨[16,15,15,12],0x3,0x4000000010,320⟩,
  ⟨[16,16,10,9],0x5,0x10,324⟩,
  ⟨[16,16,10,10],0x5,0x1000000000000010,325⟩,
  ⟨[16,16,11,9],0x5,0x1000000000000010,326⟩,
  ⟨[16,16,11,10],0x4,0x10,327⟩,
  ⟨[16,16,11,11],0x4,0x10,328⟩]
def gateData66 : Array RowGate := #[
  ⟨[16,16,12,8],0x5,0x10,329⟩,
  ⟨[16,16,12,9],0x4,0x10,330⟩,
  ⟨[16,16,12,10],0x4,0x10,331⟩,
  ⟨[16,16,12,11],0x4,0x10,332⟩,
  ⟨[16,16,12,12],0x4,0x2000000000010,333⟩,
  ⟨[16,16,13,7],0x5,0x1000000000000010,334⟩,
  ⟨[16,16,13,8],0x4,0x10,335⟩,
  ⟨[16,16,13,9],0x4,0x10,336⟩,
  ⟨[16,16,13,10],0x4,0x10,337⟩,
  ⟨[16,16,13,11],0x4,0x10,338⟩,
  ⟨[16,16,13,12],0x4,0x2000000000010,339⟩,
  ⟨[16,16,13,13],0x3,0x4000000010,340⟩,
  ⟨[16,16,14,7],0x4,0x10,341⟩,
  ⟨[16,16,14,8],0x4,0x10,342⟩,
  ⟨[16,16,14,9],0x4,0x10,343⟩,
  ⟨[16,16,14,10],0x4,0x2000000000010,344⟩]
def gateData67 : Array RowGate := #[
  ⟨[16,16,14,11],0x4,0x2000000000010,345⟩,
  ⟨[16,16,14,12],0x3,0x10,346⟩,
  ⟨[16,16,15,6],0x4,0x10,349⟩,
  ⟨[16,16,15,7],0x4,0x10,350⟩,
  ⟨[16,16,15,8],0x4,0x10,351⟩,
  ⟨[16,16,15,9],0x4,0x2000000000010,352⟩,
  ⟨[16,16,15,10],0x4,0x2000000000010,353⟩,
  ⟨[16,16,15,11],0x3,0x10,354⟩,
  ⟨[16,16,16,6],0x4,0x10,359⟩,
  ⟨[16,16,16,7],0x4,0x10,360⟩,
  ⟨[16,16,16,8],0x4,0x10,361⟩,
  ⟨[16,16,16,9],0x4,0x2000000000010,362⟩,
  ⟨[16,16,16,10],0x3,0x10,363⟩,
  ⟨[17,10,10,9],0x6,0x10,230⟩,
  ⟨[17,10,10,10],0x6,0x10,231⟩,
  ⟨[17,11,10,9],0x6,0x10,232⟩]
def gateData68 : Array RowGate := #[
  ⟨[17,11,10,10],0x5,0x10,233⟩,
  ⟨[17,11,11,9],0x5,0x10,234⟩,
  ⟨[17,11,11,10],0x5,0x10,235⟩,
  ⟨[17,11,11,11],0x5,0x10,236⟩,
  ⟨[17,12,10,9],0x5,0x10,237⟩,
  ⟨[17,12,10,10],0x5,0x10,238⟩,
  ⟨[17,12,11,9],0x5,0x10,239⟩,
  ⟨[17,12,11,10],0x5,0x10,240⟩,
  ⟨[17,12,11,11],0x5,0x10,241⟩,
  ⟨[17,12,12,8],0x5,0x10,242⟩,
  ⟨[17,12,12,9],0x5,0x10,243⟩,
  ⟨[17,12,12,10],0x5,0x10,244⟩,
  ⟨[17,12,12,11],0x5,0x1000000000000010,245⟩,
  ⟨[17,12,12,12],0x4,0x10,246⟩,
  ⟨[17,13,10,9],0x5,0x10,247⟩,
  ⟨[17,13,10,10],0x5,0x10,248⟩]
def gateData69 : Array RowGate := #[
  ⟨[17,13,11,9],0x5,0x10,249⟩,
  ⟨[17,13,11,10],0x5,0x10,250⟩,
  ⟨[17,13,11,11],0x5,0x10,251⟩,
  ⟨[17,13,12,8],0x5,0x10,252⟩,
  ⟨[17,13,12,9],0x5,0x10,253⟩,
  ⟨[17,13,12,10],0x5,0x10,254⟩,
  ⟨[17,13,12,11],0x4,0x10,255⟩,
  ⟨[17,13,12,12],0x4,0x10,256⟩,
  ⟨[17,13,13,7],0x5,0x10,257⟩,
  ⟨[17,13,13,8],0x5,0x10,258⟩,
  ⟨[17,13,13,9],0x5,0x10,259⟩,
  ⟨[17,13,13,10],0x4,0x10,260⟩,
  ⟨[17,13,13,11],0x4,0x10,261⟩,
  ⟨[17,13,13,12],0x4,0x2000000000010,262⟩,
  ⟨[17,13,13,13],0x4,0x2000000000010,263⟩,
  ⟨[17,14,10,9],0x5,0x10,264⟩]
def gateData70 : Array RowGate := #[
  ⟨[17,14,10,10],0x5,0x10,265⟩,
  ⟨[17,14,11,9],0x5,0x10,266⟩,
  ⟨[17,14,11,10],0x5,0x1000000000000010,267⟩,
  ⟨[17,14,11,11],0x4,0x10,268⟩,
  ⟨[17,14,12,8],0x5,0x10,269⟩,
  ⟨[17,14,12,9],0x5,0x10,270⟩,
  ⟨[17,14,12,10],0x4,0x10,271⟩,
  ⟨[17,14,12,11],0x4,0x10,272⟩,
  ⟨[17,14,12,12],0x4,0x2000000000010,273⟩,
  ⟨[17,14,13,7],0x5,0x10,274⟩,
  ⟨[17,14,13,8],0x5,0x10,275⟩,
  ⟨[17,14,13,9],0x4,0x10,276⟩,
  ⟨[17,14,13,10],0x4,0x10,277⟩,
  ⟨[17,14,13,11],0x4,0x2000000000010,278⟩,
  ⟨[17,14,13,12],0x4,0x2000000000010,279⟩,
  ⟨[17,14,14,7],0x5,0x10,281⟩]
def gateData71 : Array RowGate := #[
  ⟨[17,14,14,8],0x4,0x10,282⟩,
  ⟨[17,14,14,9],0x4,0x10,283⟩,
  ⟨[17,14,14,10],0x4,0x2000000000010,284⟩,
  ⟨[17,14,14,11],0x4,0x2000000000010,285⟩,
  ⟨[17,15,10,9],0x5,0x10,289⟩,
  ⟨[17,15,10,10],0x5,0x1000000000000010,290⟩,
  ⟨[17,15,11,9],0x5,0x10,291⟩,
  ⟨[17,15,11,10],0x4,0x10,292⟩,
  ⟨[17,15,11,11],0x4,0x10,293⟩,
  ⟨[17,15,12,8],0x5,0x10,294⟩,
  ⟨[17,15,12,9],0x4,0x10,295⟩,
  ⟨[17,15,12,10],0x4,0x10,296⟩,
  ⟨[17,15,12,11],0x4,0x10,297⟩,
  ⟨[17,15,12,12],0x4,0x10,298⟩,
  ⟨[17,15,13,7],0x5,0x10,299⟩,
  ⟨[17,15,13,8],0x4,0x10,300⟩]
def gateData72 : Array RowGate := #[
  ⟨[17,15,13,9],0x4,0x10,301⟩,
  ⟨[17,15,13,10],0x4,0x2000000000010,302⟩,
  ⟨[17,15,13,11],0x4,0x10,303⟩,
  ⟨[17,15,14,7],0x4,0x10,306⟩,
  ⟨[17,15,14,8],0x4,0x10,307⟩,
  ⟨[17,15,14,9],0x4,0x2000000000010,308⟩,
  ⟨[17,15,14,10],0x4,0x10,309⟩,
  ⟨[17,15,15,6],0x4,0x10,314⟩,
  ⟨[17,15,15,7],0x4,0x10,315⟩,
  ⟨[17,15,15,8],0x4,0x10,316⟩,
  ⟨[17,15,15,9],0x4,0x10,317⟩,
  ⟨[17,16,10,9],0x5,0x10,324⟩,
  ⟨[17,16,10,10],0x4,0x10,325⟩,
  ⟨[17,16,11,9],0x4,0x10,326⟩,
  ⟨[17,16,11,10],0x4,0x10,327⟩,
  ⟨[17,16,11,11],0x4,0x10,328⟩]
def gateData73 : Array RowGate := #[
  ⟨[17,16,12,8],0x4,0x10,329⟩,
  ⟨[17,16,12,9],0x4,0x10,330⟩,
  ⟨[17,16,12,10],0x4,0x10,331⟩,
  ⟨[17,16,12,11],0x4,0x10,332⟩,
  ⟨[17,16,13,7],0x4,0x10,334⟩,
  ⟨[17,16,13,8],0x4,0x10,335⟩,
  ⟨[17,16,13,9],0x4,0x10,336⟩,
  ⟨[17,16,13,10],0x4,0x10,337⟩,
  ⟨[17,16,14,7],0x4,0x10,341⟩,
  ⟨[17,16,14,8],0x4,0x10,342⟩,
  ⟨[17,16,14,9],0x4,0x10,343⟩,
  ⟨[17,16,15,6],0x4,0x10,349⟩,
  ⟨[17,16,15,7],0x4,0x10,350⟩,
  ⟨[17,16,15,8],0x4,0x10,351⟩,
  ⟨[17,16,16,6],0x4,0x10,359⟩,
  ⟨[17,16,16,7],0x4,0x10,360⟩]
def gateData74 : Array RowGate := #[
  ⟨[17,17,10,9],0x4,0x10,370⟩,
  ⟨[17,17,10,10],0x4,0x10,371⟩,
  ⟨[17,17,11,9],0x4,0x10,372⟩,
  ⟨[17,17,11,10],0x4,0x2000000000010,373⟩,
  ⟨[17,17,11,11],0x4,0x10,374⟩,
  ⟨[17,17,12,8],0x4,0x10,375⟩,
  ⟨[17,17,12,9],0x4,0x10,376⟩,
  ⟨[17,17,12,10],0x4,0x10,377⟩,
  ⟨[17,17,13,7],0x4,0x10,380⟩,
  ⟨[17,17,13,8],0x4,0x10,381⟩,
  ⟨[17,17,13,9],0x4,0x10,382⟩,
  ⟨[17,17,14,7],0x4,0x10,387⟩,
  ⟨[17,17,14,8],0x4,0x10,388⟩,
  ⟨[17,17,15,6],0x4,0x10,395⟩,
  ⟨[17,17,15,7],0x4,0x10,396⟩,
  ⟨[17,17,16,6],0x4,0x10,405⟩]
def gateData75 : Array RowGate := #[
  ⟨[18,10,10,9],0x6,0x10,230⟩,
  ⟨[18,10,10,10],0x5,0x10,231⟩,
  ⟨[18,11,10,9],0x5,0x10,232⟩,
  ⟨[18,11,10,10],0x5,0x10,233⟩,
  ⟨[18,11,11,9],0x5,0x10,234⟩,
  ⟨[18,11,11,10],0x5,0x10,235⟩,
  ⟨[18,11,11,11],0x5,0x10,236⟩,
  ⟨[18,12,10,9],0x5,0x10,237⟩,
  ⟨[18,12,10,10],0x5,0x10,238⟩,
  ⟨[18,12,11,9],0x5,0x10,239⟩,
  ⟨[18,12,11,10],0x5,0x1000000000000010,240⟩,
  ⟨[18,12,11,11],0x5,0x10,241⟩,
  ⟨[18,12,12,8],0x5,0x10,242⟩,
  ⟨[18,12,12,9],0x5,0x10,243⟩,
  ⟨[18,12,12,10],0x5,0x10,244⟩,
  ⟨[18,12,12,11],0x4,0x10,245⟩]
def gateData76 : Array RowGate := #[
  ⟨[18,12,12,12],0x4,0x10,246⟩,
  ⟨[18,13,10,9],0x5,0x10,247⟩,
  ⟨[18,13,10,10],0x5,0x10,248⟩,
  ⟨[18,13,11,9],0x5,0x10,249⟩,
  ⟨[18,13,11,10],0x5,0x10,250⟩,
  ⟨[18,13,11,11],0x4,0x10,251⟩,
  ⟨[18,13,12,8],0x5,0x10,252⟩,
  ⟨[18,13,12,9],0x5,0x10,253⟩,
  ⟨[18,13,12,10],0x4,0x10,254⟩,
  ⟨[18,13,12,11],0x4,0x10,255⟩,
  ⟨[18,13,13,7],0x5,0x10,257⟩,
  ⟨[18,13,13,8],0x5,0x10,258⟩,
  ⟨[18,13,13,9],0x4,0x10,259⟩,
  ⟨[18,13,13,10],0x4,0x10,260⟩,
  ⟨[18,14,10,9],0x5,0x10,264⟩,
  ⟨[18,14,10,10],0x5,0x10,265⟩]
def gateData77 : Array RowGate := #[
  ⟨[18,14,11,9],0x5,0x10,266⟩,
  ⟨[18,14,11,10],0x4,0x10,267⟩,
  ⟨[18,14,11,11],0x4,0x10,268⟩,
  ⟨[18,14,12,8],0x5,0x10,269⟩,
  ⟨[18,14,12,9],0x4,0x10,270⟩,
  ⟨[18,14,12,10],0x4,0x10,271⟩,
  ⟨[18,14,13,7],0x5,0x10,274⟩,
  ⟨[18,14,13,8],0x4,0x10,275⟩,
  ⟨[18,14,13,9],0x4,0x10,276⟩,
  ⟨[18,14,14,7],0x4,0x10,281⟩,
  ⟨[18,14,14,8],0x4,0x10,282⟩,
  ⟨[18,15,10,9],0x5,0x10,289⟩,
  ⟨[18,15,10,10],0x4,0x10,290⟩,
  ⟨[18,15,11,9],0x4,0x10,291⟩,
  ⟨[18,15,11,10],0x4,0x10,292⟩,
  ⟨[18,15,12,8],0x4,0x10,294⟩]
def gateData78 : Array RowGate := #[
  ⟨[18,15,12,9],0x4,0x10,295⟩,
  ⟨[18,15,13,7],0x4,0x10,299⟩,
  ⟨[18,15,13,8],0x4,0x10,300⟩,
  ⟨[18,15,14,7],0x4,0x10,306⟩,
  ⟨[18,15,15,6],0x4,0x10,314⟩,
  ⟨[18,16,10,9],0x4,0x10,324⟩,
  ⟨[18,16,10,10],0x4,0x10,325⟩,
  ⟨[18,16,11,9],0x4,0x10,326⟩,
  ⟨[18,16,12,8],0x4,0x10,329⟩,
  ⟨[18,16,13,7],0x4,0x10,334⟩,
  ⟨[18,17,10,9],0x4,0x10,370⟩,
  ⟨[19,10,10,9],0x5,0x10,230⟩,
  ⟨[19,10,10,10],0x5,0x10,231⟩,
  ⟨[19,11,10,9],0x5,0x10,232⟩,
  ⟨[19,11,10,10],0x5,0x10,233⟩,
  ⟨[19,11,11,9],0x5,0x10,234⟩]
def gateData79 : Array RowGate := #[
  ⟨[19,11,11,10],0x5,0x10,235⟩,
  ⟨[19,11,11,11],0x5,0x10,236⟩,
  ⟨[19,12,10,9],0x5,0x10,237⟩,
  ⟨[19,12,10,10],0x5,0x10,238⟩,
  ⟨[19,12,11,9],0x5,0x10,239⟩,
  ⟨[19,12,11,10],0x5,0x1000000000000010,240⟩,
  ⟨[19,12,12,8],0x5,0x10,242⟩,
  ⟨[19,12,12,9],0x5,0x10,243⟩,
  ⟨[19,13,10,9],0x5,0x10,247⟩,
  ⟨[19,13,10,10],0x5,0x10,248⟩,
  ⟨[19,13,11,9],0x5,0x10,249⟩,
  ⟨[19,13,12,8],0x5,0x10,252⟩,
  ⟨[19,13,13,7],0x5,0x10,257⟩,
  ⟨[19,14,10,9],0x5,0x10,264⟩,
  ⟨[20,10,10,9],0x5,0x10,230⟩,
  ⟨[20,10,10,10],0x5,0x10,231⟩]
def gateData80 : Array RowGate := #[
  ⟨[20,11,10,9],0x5,0x10,232⟩,
  ⟨[10,10,10,10,9],0x40000000000002107,0x500300600c030000000040080000000000000014f000000000000000000000000000000000139010d00c0,748⟩,
  ⟨[10,10,10,10,10],0x400000000000000c6,0x500600400000801000000000000123000000000000000000000000000000000000010200c0,749⟩,
  ⟨[11,10,10,10,9],0x2106,0x600c018060000000080000000000000009e00720030,748⟩,
  ⟨[11,10,10,10,10],0xc6,0x6004000008010000000000000620020,749⟩,
  ⟨[11,11,10,10,9],0xc6,0x3004000008010000000000000620020,750⟩,
  ⟨[11,11,10,10,10],0xc6,0x300c000008010000000000000620020,751⟩,
  ⟨[11,11,11,10,9],0xc6,0x90006008008010000000000000620020,752⟩,
  ⟨[11,11,11,10,10],0xc5,0xd200c010010000000000000570020,753⟩,
  ⟨[11,11,11,11,9],0xc5,0xd200c010010000000000000570020,754⟩,
  ⟨[11,11,11,11,10],0x85,0x18000010020000000000570020,755⟩,
  ⟨[11,11,11,11,11],0x84,0x180200000000000004c0020,756⟩,
  ⟨[12,10,10,10,9],0xc6,0x3000000008000000000000000620020,748⟩,
  ⟨[12,10,10,10,10],0xc5,0xc008000010000000000000570020,749⟩,
  ⟨[12,11,10,10,9],0xc5,0x11e008000010000000000000570020,750⟩,
  ⟨[12,11,10,10,10],0xc5,0x6018000010000000000000570020,751⟩]
def gateData81 : Array RowGate := #[
  ⟨[12,11,11,10,9],0xc5,0x11c00c010010000000000000570020,752⟩,
  ⟨[12,11,11,10,10],0xc5,0xbe00c010010000000000000570020,753⟩,
  ⟨[12,11,11,11,9],0xc5,0xbe00c010010000000000000570020,754⟩,
  ⟨[12,11,11,11,10],0x4,0x2000000000010,755⟩,
  ⟨[12,11,11,11,11],0x4,0x2000000000010,756⟩,
  ⟨[12,12,10,10,9],0xc5,0x6008000010000000000000570020,757⟩,
  ⟨[12,12,10,10,10],0xc5,0x6018000010020000000000570020,758⟩,
  ⟨[12,12,11,10,9],0xc5,0xbe00c010010000000000000570020,759⟩,
  ⟨[12,12,11,10,10],0x4,0x2000000000010,760⟩,
  ⟨[12,12,11,11,9],0x4,0x2000000000010,761⟩,
  ⟨[12,12,11,11,10],0x4,0x2000000000010,762⟩,
  ⟨[12,12,11,11,11],0x4,0x2004000000010,763⟩,
  ⟨[12,12,12,10,9],0x4,0x2000000000010,764⟩,
  ⟨[12,12,12,10,10],0x4,0x2000000000010,765⟩,
  ⟨[12,12,12,11,9],0x4,0x2000000000010,766⟩,
  ⟨[12,12,12,11,10],0x4,0x2000000000010,767⟩]
def gateData82 : Array RowGate := #[
  ⟨[12,12,12,11,11],0x3,0x4000000010,768⟩,
  ⟨[12,12,12,12,8],0x4,0x2000000000010,769⟩,
  ⟨[12,12,12,12,9],0x4,0x2000000000010,770⟩,
  ⟨[12,12,12,12,10],0x3,0x4000000010,771⟩,
  ⟨[12,12,12,12,11],0x3,0x10,772⟩,
  ⟨[12,12,12,12,12],0x3,0x10,773⟩,
  ⟨[13,10,10,10,9],0x5,0x10,748⟩,
  ⟨[13,10,10,10,10],0x4,0x10,749⟩,
  ⟨[13,11,10,10,9],0x4,0x10,750⟩,
  ⟨[13,11,10,10,10],0x4,0x10,751⟩,
  ⟨[13,11,11,10,9],0x4,0x10,752⟩,
  ⟨[13,11,11,10,10],0x4,0x10,753⟩,
  ⟨[13,11,11,11,9],0x4,0x10,754⟩,
  ⟨[13,11,11,11,10],0x4,0x2000000000010,755⟩,
  ⟨[13,11,11,11,11],0x4,0x2000000000010,756⟩,
  ⟨[13,12,10,10,9],0x4,0x10,757⟩]
def gateData83 : Array RowGate := #[
  ⟨[13,12,10,10,10],0x4,0x2000000000010,758⟩,
  ⟨[13,12,11,10,9],0x4,0x10,759⟩,
  ⟨[13,12,11,10,10],0x4,0x2000000000010,760⟩,
  ⟨[13,12,11,11,9],0x4,0x2000000000010,761⟩,
  ⟨[13,12,11,11,10],0x4,0x2000000000010,762⟩,
  ⟨[13,12,11,11,11],0x3,0x4000000010,763⟩,
  ⟨[13,12,12,10,9],0x4,0x2000000000010,764⟩,
  ⟨[13,12,12,10,10],0x4,0x2000000000010,765⟩,
  ⟨[13,12,12,11,9],0x4,0x2000000000010,766⟩,
  ⟨[13,12,12,11,10],0x3,0x10,767⟩,
  ⟨[13,12,12,11,11],0x3,0x4000000010,768⟩,
  ⟨[13,12,12,12,8],0x4,0x2000000000010,769⟩,
  ⟨[13,12,12,12,9],0x3,0x10,770⟩,
  ⟨[13,12,12,12,10],0x3,0x4000000010,771⟩,
  ⟨[13,12,12,12,11],0x3,0x4000000010,772⟩,
  ⟨[13,12,12,12,12],0x3,0x10,773⟩]
def gateData84 : Array RowGate := #[
  ⟨[13,13,10,10,9],0x4,0x10,774⟩,
  ⟨[13,13,10,10,10],0x4,0x2000000000010,775⟩,
  ⟨[13,13,11,10,9],0x4,0x2000000000010,776⟩,
  ⟨[13,13,11,10,10],0x4,0x2000000000010,777⟩,
  ⟨[13,13,11,11,9],0x4,0x2000000000010,778⟩,
  ⟨[13,13,11,11,10],0x3,0x10,779⟩,
  ⟨[13,13,11,11,11],0x3,0x4000000010,780⟩,
  ⟨[13,13,12,10,9],0x4,0x2000000000010,781⟩,
  ⟨[13,13,12,10,10],0x3,0x10,782⟩,
  ⟨[13,13,12,11,9],0x3,0x10,783⟩,
  ⟨[13,13,12,11,10],0x3,0x10,784⟩,
  ⟨[13,13,12,11,11],0x3,0x4000000010,785⟩,
  ⟨[13,13,12,12,8],0x3,0x10,786⟩,
  ⟨[13,13,12,12,9],0x3,0x10,787⟩,
  ⟨[13,13,12,12,10],0x3,0x4000000010,788⟩,
  ⟨[13,13,12,12,11],0x3,0x10,789⟩]
def gateData85 : Array RowGate := #[
  ⟨[13,13,12,12,12],0x3,0x4000000010,790⟩,
  ⟨[13,13,13,10,9],0x3,0x10,791⟩,
  ⟨[13,13,13,10,10],0x3,0x4000000010,792⟩,
  ⟨[13,13,13,11,9],0x3,0x10,793⟩,
  ⟨[13,13,13,11,10],0x3,0x4000000010,794⟩,
  ⟨[13,13,13,11,11],0x3,0x4000000010,795⟩,
  ⟨[13,13,13,12,8],0x3,0x10,796⟩,
  ⟨[13,13,13,12,9],0x3,0x4000000010,797⟩,
  ⟨[13,13,13,12,10],0x3,0x4000000010,798⟩,
  ⟨[13,13,13,12,11],0x3,0x4000000010,799⟩,
  ⟨[13,13,13,12,12],0x3,0x4000000010,800⟩,
  ⟨[13,13,13,13,7],0x3,0x10,801⟩,
  ⟨[13,13,13,13,8],0x3,0x4000000010,802⟩,
  ⟨[13,13,13,13,9],0x3,0x4000000010,803⟩,
  ⟨[13,13,13,13,10],0x3,0x4000000010,804⟩,
  ⟨[13,13,13,13,11],0x3,0x4000000010,805⟩]
def gateData86 : Array RowGate := #[
  ⟨[13,13,13,13,12],0x2,0x10,806⟩,
  ⟨[14,10,10,10,9],0x4,0x10,748⟩,
  ⟨[14,10,10,10,10],0x4,0x2000000000010,749⟩,
  ⟨[14,11,10,10,9],0x4,0x10,750⟩,
  ⟨[14,11,10,10,10],0x4,0x10,751⟩,
  ⟨[14,11,11,10,9],0x4,0x10,752⟩,
  ⟨[14,11,11,10,10],0x4,0x10,753⟩,
  ⟨[14,11,11,11,9],0x4,0x10,754⟩,
  ⟨[14,11,11,11,10],0x4,0x2000000000010,755⟩,
  ⟨[14,11,11,11,11],0x3,0x10,756⟩,
  ⟨[14,12,10,10,9],0x4,0x10,757⟩,
  ⟨[14,12,10,10,10],0x4,0x2000000000010,758⟩,
  ⟨[14,12,11,10,9],0x4,0x10,759⟩,
  ⟨[14,12,11,10,10],0x4,0x2000000000010,760⟩,
  ⟨[14,12,11,11,9],0x4,0x2000000000010,761⟩,
  ⟨[14,12,11,11,10],0x3,0x10,762⟩]
def gateData87 : Array RowGate := #[
  ⟨[14,12,11,11,11],0x3,0x4000000010,763⟩,
  ⟨[14,12,12,10,9],0x4,0x2000000000010,764⟩,
  ⟨[14,12,12,10,10],0x3,0x10,765⟩,
  ⟨[14,12,12,11,9],0x3,0x10,766⟩,
  ⟨[14,12,12,11,10],0x3,0x10,767⟩,
  ⟨[14,12,12,11,11],0x3,0x4000000010,768⟩,
  ⟨[14,12,12,12,8],0x3,0x10,769⟩,
  ⟨[14,12,12,12,9],0x3,0x10,770⟩,
  ⟨[14,12,12,12,10],0x3,0x4000000010,771⟩,
  ⟨[14,12,12,12,11],0x3,0x4000000010,772⟩,
  ⟨[14,12,12,12,12],0x3,0x4000000010,773⟩,
  ⟨[14,13,10,10,9],0x4,0x10,774⟩,
  ⟨[14,13,10,10,10],0x4,0x2000000000010,775⟩,
  ⟨[14,13,11,10,9],0x4,0x2000000000010,776⟩,
  ⟨[14,13,11,10,10],0x3,0x10,777⟩,
  ⟨[14,13,11,11,9],0x3,0x10,778⟩]
def gateData88 : Array RowGate := #[
  ⟨[14,13,11,11,10],0x3,0x10,779⟩,
  ⟨[14,13,11,11,11],0x3,0x4000000010,780⟩,
  ⟨[14,13,12,10,9],0x3,0x10,781⟩,
  ⟨[14,13,12,10,10],0x3,0x10,782⟩,
  ⟨[14,13,12,11,9],0x3,0x10,783⟩,
  ⟨[14,13,12,11,10],0x3,0x10,784⟩,
  ⟨[14,13,12,11,11],0x3,0x4000000010,785⟩,
  ⟨[14,13,12,12,8],0x3,0x10,786⟩,
  ⟨[14,13,12,12,9],0x3,0x10,787⟩,
  ⟨[14,13,12,12,10],0x3,0x4000000010,788⟩,
  ⟨[14,13,12,12,11],0x3,0x4000000010,789⟩,
  ⟨[14,13,13,10,9],0x3,0x10,791⟩,
  ⟨[14,13,13,10,10],0x3,0x4000000010,792⟩,
  ⟨[14,13,13,11,9],0x3,0x10,793⟩,
  ⟨[14,13,13,11,10],0x3,0x4000000010,794⟩,
  ⟨[14,13,13,11,11],0x3,0x4000000010,795⟩]
def gateData89 : Array RowGate := #[
  ⟨[14,13,13,12,8],0x3,0x10,796⟩,
  ⟨[14,13,13,12,9],0x3,0x4000000010,797⟩,
  ⟨[14,13,13,12,10],0x3,0x4000000010,798⟩,
  ⟨[14,13,13,13,7],0x3,0x10,801⟩,
  ⟨[14,13,13,13,8],0x3,0x4000000010,802⟩,
  ⟨[14,13,13,13,9],0x3,0x4000000010,803⟩,
  ⟨[14,14,10,10,9],0x4,0x2000000000010,808⟩,
  ⟨[14,14,10,10,10],0x3,0x10,809⟩,
  ⟨[14,14,11,10,9],0x3,0x10,810⟩,
  ⟨[14,14,11,10,10],0x3,0x10,811⟩,
  ⟨[14,14,11,11,9],0x3,0x10,812⟩,
  ⟨[14,14,11,11,10],0x3,0x10,813⟩,
  ⟨[14,14,11,11,11],0x3,0x4000000010,814⟩,
  ⟨[14,14,12,10,9],0x3,0x4000000010,815⟩,
  ⟨[14,14,12,10,10],0x3,0x10,816⟩,
  ⟨[14,14,12,11,9],0x3,0x10,817⟩]
def gateData90 : Array RowGate := #[
  ⟨[14,14,12,11,10],0x3,0x4000000010,818⟩,
  ⟨[14,14,12,11,11],0x3,0x4000000010,819⟩,
  ⟨[14,14,12,12,8],0x3,0x10,820⟩,
  ⟨[14,14,12,12,9],0x3,0x4000000010,821⟩,
  ⟨[14,14,12,12,10],0x3,0x4000000010,822⟩,
  ⟨[14,14,13,10,9],0x3,0x10,825⟩,
  ⟨[14,14,13,10,10],0x3,0x4000000010,826⟩,
  ⟨[14,14,13,11,9],0x3,0x4000000010,827⟩,
  ⟨[14,14,13,11,10],0x3,0x4000000010,828⟩,
  ⟨[14,14,13,12,8],0x3,0x10,830⟩,
  ⟨[14,14,13,12,9],0x3,0x4000000010,831⟩,
  ⟨[14,14,13,13,7],0x3,0x4000000010,835⟩,
  ⟨[14,14,13,13,8],0x3,0x4000000010,836⟩,
  ⟨[14,14,14,10,9],0x3,0x4000000010,842⟩,
  ⟨[14,14,14,10,10],0x3,0x4000000010,843⟩,
  ⟨[14,14,14,11,9],0x3,0x4000000010,844⟩]
def gateData91 : Array RowGate := #[
  ⟨[14,14,14,12,8],0x3,0x10,847⟩,
  ⟨[14,14,14,13,7],0x3,0x4000000010,852⟩,
  ⟨[15,10,10,10,9],0x4,0x10,748⟩,
  ⟨[15,10,10,10,10],0x4,0x2000000000010,749⟩,
  ⟨[15,11,10,10,9],0x4,0x10,750⟩,
  ⟨[15,11,10,10,10],0x4,0x2000000000010,751⟩,
  ⟨[15,11,11,10,9],0x4,0x2000000000010,752⟩,
  ⟨[15,11,11,10,10],0x4,0x2000000000010,753⟩,
  ⟨[15,11,11,11,9],0x4,0x2000000000010,754⟩,
  ⟨[15,11,11,11,10],0x3,0x10,755⟩,
  ⟨[15,11,11,11,11],0x3,0x10,756⟩,
  ⟨[15,12,10,10,9],0x4,0x2000000000010,757⟩,
  ⟨[15,12,10,10,10],0x4,0x2000000000010,758⟩,
  ⟨[15,12,11,10,9],0x4,0x2000000000010,759⟩,
  ⟨[15,12,11,10,10],0x3,0x4000000010,760⟩,
  ⟨[15,12,11,11,9],0x3,0x10,761⟩]
def gateData92 : Array RowGate := #[
  ⟨[15,12,11,11,10],0x3,0x10,762⟩,
  ⟨[15,12,11,11,11],0x3,0x4000000010,763⟩,
  ⟨[15,12,12,10,9],0x3,0x4000000010,764⟩,
  ⟨[15,12,12,10,10],0x3,0x10,765⟩,
  ⟨[15,12,12,11,9],0x3,0x10,766⟩,
  ⟨[15,12,12,11,10],0x3,0x10,767⟩,
  ⟨[15,12,12,12,8],0x3,0x10,769⟩,
  ⟨[15,12,12,12,9],0x3,0x10,770⟩,
  ⟨[15,13,10,10,9],0x4,0x2000000000010,774⟩,
  ⟨[15,13,10,10,10],0x3,0x10,775⟩,
  ⟨[15,13,11,10,9],0x3,0x10,776⟩,
  ⟨[15,13,11,10,10],0x3,0x10,777⟩,
  ⟨[15,13,11,11,9],0x3,0x10,778⟩,
  ⟨[15,13,11,11,10],0x3,0x10,779⟩,
  ⟨[15,13,12,10,9],0x3,0x10,781⟩,
  ⟨[15,13,12,10,10],0x3,0x10,782⟩]
def gateData93 : Array RowGate := #[
  ⟨[15,13,12,11,9],0x3,0x10,783⟩,
  ⟨[15,13,12,12,8],0x3,0x10,786⟩,
  ⟨[15,13,13,10,9],0x3,0x10,791⟩,
  ⟨[15,14,10,10,9],0x3,0x10,808⟩,
  ⟨[15,14,10,10,10],0x3,0x10,809⟩,
  ⟨[15,14,11,10,9],0x3,0x10,810⟩,
  ⟨[15,14,11,10,10],0x3,0x10,811⟩,
  ⟨[15,14,11,11,9],0x3,0x10,812⟩,
  ⟨[15,14,12,10,9],0x3,0x4000000010,815⟩,
  ⟨[15,15,10,10,9],0x3,0x10,867⟩,
  ⟨[15,15,10,10,10],0x3,0x10,868⟩,
  ⟨[15,15,11,10,9],0x3,0x10,869⟩,
  ⟨[16,10,10,10,9],0x4,0x10,748⟩,
  ⟨[16,10,10,10,10],0x4,0x2000000000010,749⟩,
  ⟨[16,11,10,10,9],0x4,0x10,750⟩,
  ⟨[16,11,10,10,10],0x4,0x2000000000010,751⟩]
def gateData94 : Array RowGate := #[
  ⟨[16,11,11,10,9],0x4,0x2000000000010,752⟩,
  ⟨[16,11,11,10,10],0x3,0x10,753⟩,
  ⟨[16,11,11,11,9],0x3,0x10,754⟩,
  ⟨[16,12,10,10,9],0x4,0x2000000000010,757⟩,
  ⟨[16,12,10,10,10],0x3,0x10,758⟩,
  ⟨[16,12,11,10,9],0x3,0x10,759⟩,
  ⟨[16,13,10,10,9],0x3,0x10,774⟩,
  ⟨[17,10,10,10,9],0x4,0x10,748⟩,
  ⟨[10,10,10,10,10,9],0x44,0x300200000000004c0020,1281⟩,
  ⟨[10,10,10,10,10,10],0x3,0x4000000010,1282⟩,
  ⟨[11,10,10,10,10,9],0x3,0x10,1281⟩,
  ⟨[11,10,10,10,10,10],0x3,0x4000000010,1282⟩,
  ⟨[11,11,10,10,10,9],0x3,0x10,1283⟩,
  ⟨[11,11,10,10,10,10],0x3,0x4000000010,1284⟩,
  ⟨[11,11,11,10,10,9],0x3,0x4000000010,1285⟩,
  ⟨[11,11,11,10,10,10],0x3,0x4000000010,1286⟩]
def gateData95 : Array RowGate := #[
  ⟨[11,11,11,11,10,9],0x3,0x4000000010,1287⟩,
  ⟨[11,11,11,11,10,10],0x2,0x10,1288⟩,
  ⟨[11,11,11,11,11,9],0x2,0x10,1289⟩,
  ⟨[11,11,11,11,11,10],0x2,0x10,1290⟩,
  ⟨[11,11,11,11,11,11],0x2,0x10,1291⟩,
  ⟨[12,10,10,10,10,9],0x3,0x10,1281⟩,
  ⟨[12,10,10,10,10,10],0x3,0x4000000010,1282⟩,
  ⟨[12,11,10,10,10,9],0x3,0x10,1283⟩,
  ⟨[12,11,10,10,10,10],0x3,0x4000000010,1284⟩,
  ⟨[12,11,11,10,10,9],0x3,0x4000000010,1285⟩,
  ⟨[12,11,11,10,10,10],0x2,0x10,1286⟩,
  ⟨[12,11,11,11,10,9],0x2,0x10,1287⟩,
  ⟨[12,11,11,11,10,10],0x2,0x10,1288⟩,
  ⟨[12,11,11,11,11,9],0x2,0x10,1289⟩,
  ⟨[12,11,11,11,11,10],0x2,0x8000010,1290⟩,
  ⟨[12,12,10,10,10,9],0x3,0x4000000010,1292⟩]
def gateData96 : Array RowGate := #[
  ⟨[12,12,10,10,10,10],0x2,0x10,1293⟩,
  ⟨[12,12,11,10,10,9],0x2,0x10,1294⟩,
  ⟨[12,12,11,10,10,10],0x2,0x10,1295⟩,
  ⟨[12,12,11,11,10,9],0x2,0x10,1296⟩,
  ⟨[12,12,11,11,10,10],0x2,0x10,1297⟩,
  ⟨[12,12,11,11,11,9],0x2,0x10,1298⟩,
  ⟨[12,12,12,10,10,9],0x2,0x10,1301⟩,
  ⟨[12,12,12,10,10,10],0x2,0x10,1302⟩,
  ⟨[12,12,12,11,10,9],0x2,0x10,1303⟩,
  ⟨[13,10,10,10,10,9],0x3,0x10,1281⟩,
  ⟨[13,10,10,10,10,10],0x3,0x4000000010,1282⟩,
  ⟨[13,11,10,10,10,9],0x3,0x10,1283⟩,
  ⟨[13,11,10,10,10,10],0x2,0x10,1284⟩,
  ⟨[13,11,11,10,10,9],0x2,0x10,1285⟩,
  ⟨[13,12,10,10,10,9],0x2,0x10,1292⟩,
  ⟨[10,10,10,10,10,10,9],0x2,0x468340010,1512⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 1552
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [167,167,167,167,167,167,167,167,167,2,185,185,185,185,185,185,185,185,2,200,200,200,200,200,200,2,212,212,212,212,212,2,221,221,221,2,227,227,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [486,486,486,486,486,486,486,87,557,557,557,557,557,557,87,630,630,630,630,87,693,693,693,87,735,87,87,87,87,87,87,87,87,87,87,87,87,3,568,568,568,568,568,101,638,638,638,638,101,698,698,101,737,101,101,101,101,101,101,101,101,101,101,101,101,3,645,645,645,116,702,702,116,116,116,116,116,116,116,116,116,116,116,116,3,705,132,132,132,132,132,132,132,132,132,132,132,132,3,149,149,149,149,149,149,149,149,149,149,3,168,168,168,168,168,168,168,168,168,3,186,186,186,186,186,186,186,3,201,201,201,201,201,201,3,213,213,213,213,3,222,222,222,3,228,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [951,951,951,951,951,314,1044,1044,1044,1044,314,1159,1159,314,1252,314,314,314,314,314,314,314,314,314,314,54,1074,1074,1074,349,1179,1179,349,349,349,349,349,349,349,349,349,349,54,1197,395,395,395,395,395,395,395,395,395,395,54,453,453,453,453,453,453,453,453,54,525,525,525,525,525,525,525,54,603,603,603,603,603,54,675,675,675,675,54,726,726,54,747,54,54,54,54,54,54,54,54,54,54,54,54,4,1080,1080,1080,359,1182,359,359,359,359,359,359,359,359,359,359,64,1199,405,405,405,405,405,405,405,405,405,64,463,463,463,463,463,463,463,463,64,535,535,535,535,535,535,64,613,613,613,613,613,64,682,682,682,64,730,730,64,64,64,64,64,64,64,64,64,64,64,64,64,4,416,416,416,416,416,416,416,416,416,75,474,474,474,474,474,474,474,75,546,546,546,546,546,546,75,622,622,622,622,75,688,688,688,75,733,75,75,75,75,75,75,75,75,75,75,75,75,4,487,487,487,487,487,487,487,88,558,558,558,558,558,88,631,631,631,631,88,694,694,88,736,88,88,88,88,88,88,88,88,88,88,88,88,4,569,569,569,569,569,102,639,639,639,102,699,699,102,102,102,102,102,102,102,102,102,102,102,102,4,646,646,646,117,703,117,117,117,117,117,117,117,117,117,117,117,117,4,706,133,133,133,133,133,133,133,133,133,133,133,4,150,150,150,150,150,150,150,150,150,150,4,169,169,169,169,169,169,169,169,4,187,187,187,187,187,187,187,4,202,202,202,202,202,4,214,214,214,214,4,223,223,4,229,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [1371,1371,1371,801,1427,1427,801,801,801,801,801,801,801,801,801,257,1451,835,835,835,835,835,835,835,835,257,894,894,894,894,894,894,894,257,988,988,988,988,988,257,1112,1112,1112,1112,257,1226,1226,257,1276,257,257,257,257,257,257,257,257,257,257,39,1457,852,852,852,852,852,852,852,852,274,911,911,911,911,911,911,274,1005,1005,1005,1005,1005,274,1129,1129,1129,274,1238,1238,274,274,274,274,274,274,274,274,274,274,274,39,936,936,936,936,936,936,299,1030,1030,1030,1030,299,1150,1150,1150,299,1249,299,299,299,299,299,299,299,299,299,299,39,1061,1061,1061,1061,334,1172,1172,334,1257,334,334,334,334,334,334,334,334,334,334,39,1192,1192,380,380,380,380,380,380,380,380,380,380,39,438,438,438,438,438,438,438,438,438,39,510,510,510,510,510,510,510,39,588,588,588,588,588,588,39,661,661,661,661,39,717,717,717,39,744,39,39,39,39,39,39,39,39,39,39,39,39,39,5,859,859,859,859,859,859,859,281,918,918,918,918,918,918,281,1012,1012,1012,1012,281,1135,1135,1135,281,1241,281,281,281,281,281,281,281,281,281,281,46,943,943,943,943,943,306,1037,1037,1037,1037,306,1155,1155,306,1251,306,306,306,306,306,306,306,306,306,306,46,1068,1068,1068,341,1176,1176,341,341,341,341,341,341,341,341,341,341,46,1195,387,387,387,387,387,387,387,387,387,387,46,445,445,445,445,445,445,445,445,46,517,517,517,517,517,517,517,46,595,595,595,595,595,46,668,668,668,668,46,722,722,46,746,46,46,46,46,46,46,46,46,46,46,46,46,5,952,952,952,952,952,315,1045,1045,1045,315,1160,1160,315,315,315,315,315,315,315,315,315,315,55,1075,1075,1075,350,1180,350,350,350,350,350,350,350,350,350,350,55,1198,396,396,396,396,396,396,396,396,396,55,454,454,454,454,454,454,454,454,55,526,526,526,526,526,526,55,604,604,604,604,604,55,676,676,676,55,727,727,55,55,55,55,55,55,55,55,55,55,55,55,55,5,1081,1081,360,1183,360,360,360,360,360,360,360,360,360,65,406,406,406,406,406,406,406,406,406,65,464,464,464,464,464,464,464,65,536,536,536,536,536,536,65,614,614,614,614,65,683,683,683,65,731,65,65,65,65,65,65,65,65,65,65,65,65,5,417,417,417,417,417,417,417,417,76,475,475,475,475,475,475,475,76,547,547,547,547,547,76,623,623,623,623,76,689,689,76,734,76,76,76,76,76,76,76,76,76,76,76,76,5,488,488,488,488,488,488,89,559,559,559,559,559,89,632,632,632,89,695,695,89,89,89,89,89,89,89,89,89,89,89,89,5,570,570,570,570,103,640,640,640,103,700,103,103,103,103,103,103,103,103,103,103,103,103,5,647,647,118,704,118,118,118,118,118,118,118,118,118,118,118,5,134,134,134,134,134,134,134,134,134,134,134,5,151,151,151,151,151,151,151,151,151,5,170,170,170,170,170,170,170,170,5,188,188,188,188,188,188,5,203,203,203,203,203,5,215,215,215,5,224,224,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [1313,1313,1313,1313,1313,1313,769,1339,1339,1339,1339,769,1398,1398,1398,769,1478,769,769,769,769,769,769,769,769,769,242,1356,1356,1356,1356,786,1415,1415,786,1489,786,786,786,786,786,786,786,786,242,1442,1442,820,820,820,820,820,820,820,820,820,242,879,879,879,879,879,879,879,242,973,973,973,973,973,973,242,1097,1097,1097,1097,242,1212,1212,1212,242,1270,242,242,242,242,242,242,242,242,242,242,242,34,1366,1366,1366,796,1424,1424,796,796,796,796,796,796,796,796,796,252,1449,830,830,830,830,830,830,830,830,252,889,889,889,889,889,889,889,252,983,983,983,983,983,252,1107,1107,1107,1107,252,1222,1222,252,1275,252,252,252,252,252,252,252,252,252,252,34,1456,847,847,847,847,847,847,847,847,269,906,906,906,906,906,906,269,1000,1000,1000,1000,1000,269,1124,1124,1124,269,1235,1235,269,269,269,269,269,269,269,269,269,269,269,34,931,931,931,931,931,931,294,1025,1025,1025,1025,294,1145,1145,1145,294,1247,294,294,294,294,294,294,294,294,294,294,34,1056,1056,1056,1056,329,1168,1168,329,1256,329,329,329,329,329,329,329,329,329,329,34,1189,1189,375,375,375,375,375,375,375,375,375,375,34,433,433,433,433,433,433,433,433,433,34,505,505,505,505,505,505,505,34,583,583,583,583,583,583,34,656,656,656,656,34,712,712,712,34,742,34,34,34,34,34,34,34,34,34,34,34,34,34,6,1372,1372,1372,802,1428,802,802,802,802,802,802,802,802,258,1452,836,836,836,836,836,836,836,836,258,895,895,895,895,895,895,258,989,989,989,989,989,258,1113,1113,1113,258,1227,1227,258,258,258,258,258,258,258,258,258,258,258,40,853,853,853,853,853,853,853,275,912,912,912,912,912,912,275,1006,1006,1006,1006,275,1130,1130,1130,275,1239,275,275,275,275,275,275,275,275,275,275,40,937,937,937,937,937,300,1031,1031,1031,1031,300,1151,1151,300,1250,300,300,300,300,300,300,300,300,300,300,40,1062,1062,1062,335,1173,1173,335,335,335,335,335,335,335,335,335,335,40,1193,381,381,381,381,381,381,381,381,381,381,40,439,439,439,439,439,439,439,439,40,511,511,511,511,511,511,511,40,589,589,589,589,589,40,662,662,662,662,40,718,718,40,745,40,40,40,40,40,40,40,40,40,40,40,40,6,860,860,860,860,860,860,860,282,919,919,919,919,919,282,1013,1013,1013,1013,282,1136,1136,282,1242,282,282,282,282,282,282,282,282,282,282,47,944,944,944,944,944,307,1038,1038,1038,307,1156,1156,307,307,307,307,307,307,307,307,307,307,47,1069,1069,1069,342,1177,342,342,342,342,342,342,342,342,342,342,47,1196,388,388,388,388,388,388,388,388,388,47,446,446,446,446,446,446,446,446,47,518,518,518,518,518,518,47,596,596,596,596,596,47,669,669,669,47,723,723,47,47,47,47,47,47,47,47,47,47,47,47,47,6,953,953,953,953,316,1046,1046,1046,316,1161,316,316,316,316,316,316,316,316,316,316,56,1076,1076,351,1181,351,351,351,351,351,351,351,351,351,56,397,397,397,397,397,397,397,397,397,56,455,455,455,455,455,455,455,56,527,527,527,527,527,527,56,605,605,605,605,56,677,677,677,56,728,56,56,56,56,56,56,56,56,56,56,56,56,6,1082,1082,361,361,361,361,361,361,361,361,361,361,66,407,407,407,407,407,407,407,407,66,465,465,465,465,465,465,465,66,537,537,537,537,537,66,615,615,615,615,66,684,684,66,732,66,66,66,66,66,66,66,66,66,66,66,66,6,418,418,418,418,418,418,418,418,77,476,476,476,476,476,476,77,548,548,548,548,548,77,624,624,624,77,690,690,77,77,77,77,77,77,77,77,77,77,77,77,6,489,489,489,489,489,489,90,560,560,560,560,90,633,633,633,90,696,90,90,90,90,90,90,90,90,90,90,90,90,6,571,571,571,571,104,641,641,104,701,104,104,104,104,104,104,104,104,104,104,104,6,648,648,119,119,119,119,119,119,119,119,119,119,119,119,6,135,135,135,135,135,135,135,135,135,135,6,152,152,152,152,152,152,152,152,152,6,171,171,171,171,171,171,171,6,189,189,189,189,189,189,6,204,204,204,204,6,216,216,216,6,225,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [1551,1512,1512,1512,1512,1512,1512,1281,1514,1514,1514,1514,1514,1281,1525,1525,1525,1281,1545,1545,1281,1281,1281,1281,1281,1281,1281,1281,748,1516,1516,1516,1516,1283,1527,1527,1527,1283,1547,1283,1283,1283,1283,1283,1283,1283,1283,748,1535,1535,1292,1550,1292,1292,1292,1292,1292,1292,1292,748,1318,1318,1318,1318,1318,1318,1318,748,1377,1377,1377,1377,1377,748,1458,1458,1458,1458,748,1500,1500,748,1511,748,748,748,748,748,748,748,748,748,230,1518,1518,1518,1518,1285,1529,1529,1285,1549,1285,1285,1285,1285,1285,1285,1285,750,1537,1537,1294,1294,1294,1294,1294,1294,1294,1294,750,1320,1320,1320,1320,1320,1320,750,1379,1379,1379,1379,1379,750,1460,1460,1460,750,1502,1502,750,750,750,750,750,750,750,750,750,750,230,1542,1301,1301,1301,1301,1301,1301,1301,757,1327,1327,1327,1327,1327,1327,757,1386,1386,1386,1386,757,1467,1467,1467,757,1507,757,757,757,757,757,757,757,757,757,230,1344,1344,1344,1344,1344,774,1403,1403,1403,1403,774,1480,1480,774,1510,774,774,774,774,774,774,774,774,774,230,1430,1430,1430,808,1491,1491,808,808,808,808,808,808,808,808,808,230,1497,867,867,867,867,867,867,867,867,867,230,961,961,961,961,961,961,961,230,1085,1085,1085,1085,1085,1085,230,1200,1200,1200,1200,230,1259,1259,1259,230,1278,230,230,230,230,230,230,230,230,230,230,230,29,1520,1520,1520,1287,1531,1531,1287,1287,1287,1287,1287,1287,1287,1287,752,1539,1296,1296,1296,1296,1296,1296,1296,752,1322,1322,1322,1322,1322,1322,752,1381,1381,1381,1381,752,1462,1462,1462,752,1504,752,752,752,752,752,752,752,752,752,232,1544,1303,1303,1303,1303,1303,1303,1303,759,1329,1329,1329,1329,1329,759,1388,1388,1388,1388,759,1469,1469,759,1509,759,759,759,759,759,759,759,759,759,232,1346,1346,1346,1346,1346,776,1405,1405,1405,776,1482,1482,776,776,776,776,776,776,776,776,776,232,1432,1432,1432,810,1493,810,810,810,810,810,810,810,810,810,232,1499,869,869,869,869,869,869,869,869,232,963,963,963,963,963,963,963,232,1087,1087,1087,1087,1087,232,1202,1202,1202,1202,232,1261,1261,232,1280,232,232,232,232,232,232,232,232,232,232,232,29,1308,1308,1308,1308,1308,1308,764,1334,1334,1334,1334,1334,764,1393,1393,1393,764,1474,1474,764,764,764,764,764,764,764,764,764,237,1351,1351,1351,1351,781,1410,1410,1410,781,1486,781,781,781,781,781,781,781,781,781,237,1437,1437,815,1496,815,815,815,815,815,815,815,815,237,874,874,874,874,874,874,874,874,237,968,968,968,968,968,968,237,1092,1092,1092,1092,1092,237,1207,1207,1207,237,1266,1266,237,237,237,237,237,237,237,237,237,237,237,29,1361,1361,1361,1361,791,1419,1419,791,1490,791,791,791,791,791,791,791,791,247,1445,1445,825,825,825,825,825,825,825,825,825,247,884,884,884,884,884,884,884,247,978,978,978,978,978,978,247,1102,1102,1102,1102,247,1217,1217,1217,247,1272,247,247,247,247,247,247,247,247,247,247,247,29,1453,842,842,842,842,842,842,842,842,264,901,901,901,901,901,901,901,264,995,995,995,995,995,264,1119,1119,1119,1119,264,1230,1230,264,1277,264,264,264,264,264,264,264,264,264,264,29,926,926,926,926,926,926,289,1020,1020,1020,1020,1020,289,1140,1140,1140,289,1243,1243,289,289,289,289,289,289,289,289,289,289,289,29,1051,1051,1051,1051,324,1163,1163,1163,324,1253,324,324,324,324,324,324,324,324,324,324,29,1184,1184,370,1258,370,370,370,370,370,370,370,370,370,370,29,428,428,428,428,428,428,428,428,428,29,500,500,500,500,500,500,500,500,29,578,578,578,578,578,578,29,651,651,651,651,651,29,707,707,707,29,738,738,29,29,29,29,29,29,29,29,29,29,29,29,29,7,1522,1522,1522,1289,1533,1289,1289,1289,1289,1289,1289,1289,754,1541,1298,1298,1298,1298,1298,1298,1298,754,1324,1324,1324,1324,1324,754,1383,1383,1383,1383,754,1464,1464,754,1506,754,754,754,754,754,754,754,754,754,234,1305,1305,1305,1305,1305,1305,761,1331,1331,1331,1331,1331,761,1390,1390,1390,761,1471,1471,761,761,761,761,761,761,761,761,761,234,1348,1348,1348,1348,778,1407,1407,1407,778,1484,778,778,778,778,778,778,778,778,778,234,1434,1434,812,1495,812,812,812,812,812,812,812,812,234,871,871,871,871,871,871,871,871,234,965,965,965,965,965,965,234,1089,1089,1089,1089,1089,234,1204,1204,1204,234,1263,1263,234,234,234,234,234,234,234,234,234,234,234,31,1310,1310,1310,1310,1310,1310,766,1336,1336,1336,1336,766,1395,1395,1395,766,1476,766,766,766,766,766,766,766,766,766,239,1353,1353,1353,1353,783,1412,1412,783,1488,783,783,783,783,783,783,783,783,239,1439,1439,817,817,817,817,817,817,817,817,817,239,876,876,876,876,876,876,876,239,970,970,970,970,970,970,239,1094,1094,1094,1094,239,1209,1209,1209,239,1268,239,239,239,239,239,239,239,239,239,239,239,31,1363,1363,1363,793,1421,1421,793,793,793,793,793,793,793,793,793,249,1447,827,827,827,827,827,827,827,827,249,886,886,886,886,886,886,886,249,980,980,980,980,980,249,1104,1104,1104,1104,249,1219,1219,249,1274,249,249,249,249,249,249,249,249,249,249,31,1455,844,844,844,844,844,844,844,844,266,903,903,903,903,903,903,266,997,997,997,997,997,266,1121,1121,1121,266,1232,1232,266,266,266,266,266,266,266,266,266,266,266,31,928,928,928,928,928,928,291,1022,1022,1022,1022,291,1142,1142,1142,291,1245,291,291,291,291,291,291,291,291,291,291,31,1053,1053,1053,1053,326,1165,1165,326,1255,326,326,326,326,326,326,326,326,326,326,31,1186,1186,372,372,372,372,372,372,372,372,372,372,31,430,430,430,430,430,430,430,430,430,31,502,502,502,502,502,502,502,31,580,580,580,580,580,580,31,653,653,653,653,31,709,709,709,31,740,31,31,31,31,31,31,31,31,31,31,31,31,31,7,1314,1314,1314,1314,1314,770,1340,1340,1340,1340,770,1399,1399,770,1479,770,770,770,770,770,770,770,770,243,1357,1357,1357,787,1416,1416,787,787,787,787,787,787,787,787,787,243,1443,821,821,821,821,821,821,821,821,243,880,880,880,880,880,880,880,243,974,974,974,974,974,243,1098,1098,1098,1098,243,1213,1213,243,1271,243,243,243,243,243,243,243,243,243,243,35,1367,1367,1367,797,1425,797,797,797,797,797,797,797,797,253,1450,831,831,831,831,831,831,831,831,253,890,890,890,890,890,890,253,984,984,984,984,984,253,1108,1108,1108,253,1223,1223,253,253,253,253,253,253,253,253,253,253,253,35,848,848,848,848,848,848,848,270,907,907,907,907,907,907,270,1001,1001,1001,1001,270,1125,1125,1125,270,1236,270,270,270,270,270,270,270,270,270,270,35,932,932,932,932,932,295,1026,1026,1026,1026,295,1146,1146,295,1248,295,295,295,295,295,295,295,295,295,295,35,1057,1057,1057,330,1169,1169,330,330,330,330,330,330,330,330,330,330,35,1190,376,376,376,376,376,376,376,376,376,376,35,434,434,434,434,434,434,434,434,35,506,506,506,506,506,506,506,35,584,584,584,584,584,35,657,657,657,657,35,713,713,35,743,35,35,35,35,35,35,35,35,35,35,35,35,7,1373,1373,803,1429,803,803,803,803,803,803,803,803,259,837,837,837,837,837,837,837,259,896,896,896,896,896,896,259,990,990,990,990,259,1114,1114,1114,259,1228,259,259,259,259,259,259,259,259,259,259,41,854,854,854,854,854,854,854,276,913,913,913,913,913,276,1007,1007,1007,1007,276,1131,1131,276,1240,276,276,276,276,276,276,276,276,276,276,41,938,938,938,938,938,301,1032,1032,1032,301,1152,1152,301,301,301,301,301,301,301,301,301,301,41,1063,1063,1063,336,1174,336,336,336,336,336,336,336,336,336,336,41,1194,382,382,382,382,382,382,382,382,382,41,440,440,440,440,440,440,440,440,41,512,512,512,512,512,512,41,590,590,590,590,590,41,663,663,663,41,719,719,41,41,41,41,41,41,41,41,41,41,41,41,41,7,861,861,861,861,861,861,283,920,920,920,920,920,283,1014,1014,1014,283,1137,1137,283,283,283,283,283,283,283,283,283,283,48,945,945,945,945,308,1039,1039,1039,308,1157,308,308,308,308,308,308,308,308,308,308,48,1070,1070,343,1178,343,343,343,343,343,343,343,343,343,48,389,389,389,389,389,389,389,389,389,48,447,447,447,447,447,447,447,48,519,519,519,519,519,519,48,597,597,597,597,48,670,670,670,48,724,48,48,48,48,48,48,48,48,48,48,48,48,7,954,954,954,954,317,1047,1047,317,1162,317,317,317,317,317,317,317,317,317,57,1077,1077,352,352,352,352,352,352,352,352,352,352,57,398,398,398,398,398,398,398,398,57,456,456,456,456,456,456,456,57,528,528,528,528,528,57,606,606,606,606,57,678,678,57,729,57,57,57,57,57,57,57,57,57,57,57,57,7,1083,362,362,362,362,362,362,362,362,362,67,408,408,408,408,408,408,408,408,67,466,466,466,466,466,466,67,538,538,538,538,538,67,616,616,616,67,685,685,67,67,67,67,67,67,67,67,67,67,67,67,7,419,419,419,419,419,419,419,78,477,477,477,477,477,477,78,549,549,549,549,78,625,625,625,78,691,78,78,78,78,78,78,78,78,78,78,78,78,7,490,490,490,490,490,91,561,561,561,561,91,634,634,91,697,91,91,91,91,91,91,91,91,91,91,91,7,572,572,572,105,642,642,105,105,105,105,105,105,105,105,105,105,105,105,7,649,120,120,120,120,120,120,120,120,120,120,120,7,136,136,136,136,136,136,136,136,136,136,7,153,153,153,153,153,153,153,153,7,172,172,172,172,172,172,172,7,190,190,190,190,190,7,205,205,205,205,7,217,217,7,226,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [0,1513,1513,1513,1513,1513,1513,1282,1515,1515,1515,1515,1282,1526,1526,1526,1282,1546,1282,1282,1282,1282,1282,1282,1282,1282,749,1517,1517,1517,1517,1284,1528,1528,1284,1548,1284,1284,1284,1284,1284,1284,1284,749,1536,1536,1293,1293,1293,1293,1293,1293,1293,1293,749,1319,1319,1319,1319,1319,1319,749,1378,1378,1378,1378,1378,749,1459,1459,1459,749,1501,1501,749,749,749,749,749,749,749,749,749,749,231,1519,1519,1519,1286,1530,1530,1286,1286,1286,1286,1286,1286,1286,1286,751,1538,1295,1295,1295,1295,1295,1295,1295,751,1321,1321,1321,1321,1321,1321,751,1380,1380,1380,1380,751,1461,1461,1461,751,1503,751,751,751,751,751,751,751,751,751,231,1543,1302,1302,1302,1302,1302,1302,1302,758,1328,1328,1328,1328,1328,758,1387,1387,1387,1387,758,1468,1468,758,1508,758,758,758,758,758,758,758,758,758,231,1345,1345,1345,1345,1345,775,1404,1404,1404,775,1481,1481,775,775,775,775,775,775,775,775,775,231,1431,1431,1431,809,1492,809,809,809,809,809,809,809,809,809,231,1498,868,868,868,868,868,868,868,868,231,962,962,962,962,962,962,962,231,1086,1086,1086,1086,1086,231,1201,1201,1201,1201,231,1260,1260,231,1279,231,231,231,231,231,231,231,231,231,231,231,30,1521,1521,1521,1288,1532,1288,1288,1288,1288,1288,1288,1288,753,1540,1297,1297,1297,1297,1297,1297,1297,753,1323,1323,1323,1323,1323,753,1382,1382,1382,1382,753,1463,1463,753,1505,753,753,753,753,753,753,753,753,753,233,1304,1304,1304,1304,1304,1304,760,1330,1330,1330,1330,1330,760,1389,1389,1389,760,1470,1470,760,760,760,760,760,760,760,760,760,233,1347,1347,1347,1347,777,1406,1406,1406,777,1483,777,777,777,777,777,777,777,777,777,233,1433,1433,811,1494,811,811,811,811,811,811,811,811,233,870,870,870,870,870,870,870,870,233,964,964,964,964,964,964,233,1088,1088,1088,1088,1088,233,1203,1203,1203,233,1262,1262,233,233,233,233,233,233,233,233,233,233,233,30,1309,1309,1309,1309,1309,1309,765,1335,1335,1335,1335,765,1394,1394,1394,765,1475,765,765,765,765,765,765,765,765,765,238,1352,1352,1352,1352,782,1411,1411,782,1487,782,782,782,782,782,782,782,782,238,1438,1438,816,816,816,816,816,816,816,816,816,238,875,875,875,875,875,875,875,238,969,969,969,969,969,969,238,1093,1093,1093,1093,238,1208,1208,1208,238,1267,238,238,238,238,238,238,238,238,238,238,238,30,1362,1362,1362,792,1420,1420,792,792,792,792,792,792,792,792,792,248,1446,826,826,826,826,826,826,826,826,248,885,885,885,885,885,885,885,248,979,979,979,979,979,248,1103,1103,1103,1103,248,1218,1218,248,1273,248,248,248,248,248,248,248,248,248,248,30,1454,843,843,843,843,843,843,843,843,265,902,902,902,902,902,902,265,996,996,996,996,996,265,1120,1120,1120,265,1231,1231,265,265,265,265,265,265,265,265,265,265,265,30,927,927,927,927,927,927,290,1021,1021,1021,1021,290,1141,1141,1141,290,1244,290,290,290,290,290,290,290,290,290,290,30,1052,1052,1052,1052,325,1164,1164,325,1254,325,325,325,325,325,325,325,325,325,325,30,1185,1185,371,371,371,371,371,371,371,371,371,371,30,429,429,429,429,429,429,429,429,429,30,501,501,501,501,501,501,501,30,579,579,579,579,579,579,30,652,652,652,652,30,708,708,708,30,739,30,30,30,30,30,30,30,30,30,30,30,30,30,8,1523,1523,1290,1534,1290,1290,1290,1290,1290,1290,1290,755,1299,1299,1299,1299,1299,1299,755,1325,1325,1325,1325,1325,755,1384,1384,1384,755,1465,1465,755,755,755,755,755,755,755,755,755,235,1306,1306,1306,1306,1306,1306,762,1332,1332,1332,1332,762,1391,1391,1391,762,1472,762,762,762,762,762,762,762,762,762,235,1349,1349,1349,1349,779,1408,1408,779,1485,779,779,779,779,779,779,779,779,235,1435,1435,813,813,813,813,813,813,813,813,813,235,872,872,872,872,872,872,872,235,966,966,966,966,966,966,235,1090,1090,1090,1090,235,1205,1205,1205,235,1264,235,235,235,235,235,235,235,235,235,235,235,32,1311,1311,1311,1311,1311,767,1337,1337,1337,1337,767,1396,1396,767,1477,767,767,767,767,767,767,767,767,240,1354,1354,1354,784,1413,1413,784,784,784,784,784,784,784,784,784,240,1440,818,818,818,818,818,818,818,818,240,877,877,877,877,877,877,877,240,971,971,971,971,971,240,1095,1095,1095,1095,240,1210,1210,240,1269,240,240,240,240,240,240,240,240,240,240,32,1364,1364,1364,794,1422,794,794,794,794,794,794,794,794,250,1448,828,828,828,828,828,828,828,828,250,887,887,887,887,887,887,250,981,981,981,981,981,250,1105,1105,1105,250,1220,1220,250,250,250,250,250,250,250,250,250,250,250,32,845,845,845,845,845,845,845,267,904,904,904,904,904,904,267,998,998,998,998,267,1122,1122,1122,267,1233,267,267,267,267,267,267,267,267,267,267,32,929,929,929,929,929,292,1023,1023,1023,1023,292,1143,1143,292,1246,292,292,292,292,292,292,292,292,292,292,32,1054,1054,1054,327,1166,1166,327,327,327,327,327,327,327,327,327,327,32,1187,373,373,373,373,373,373,373,373,373,373,32,431,431,431,431,431,431,431,431,32,503,503,503,503,503,503,503,32,581,581,581,581,581,32,654,654,654,654,32,710,710,32,741,32,32,32,32,32,32,32,32,32,32,32,32,8,1315,1315,1315,1315,1315,771,1341,1341,1341,771,1400,1400,771,771,771,771,771,771,771,771,771,244,1358,1358,1358,788,1417,788,788,788,788,788,788,788,788,244,1444,822,822,822,822,822,822,822,822,244,881,881,881,881,881,881,244,975,975,975,975,975,244,1099,1099,1099,244,1214,1214,244,244,244,244,244,244,244,244,244,244,244,36,1368,1368,798,1426,798,798,798,798,798,798,798,798,254,832,832,832,832,832,832,832,254,891,891,891,891,891,891,254,985,985,985,985,254,1109,1109,1109,254,1224,254,254,254,254,254,254,254,254,254,254,36,849,849,849,849,849,849,849,271,908,908,908,908,908,271,1002,1002,1002,1002,271,1126,1126,271,1237,271,271,271,271,271,271,271,271,271,271,36,933,933,933,933,933,296,1027,1027,1027,296,1147,1147,296,296,296,296,296,296,296,296,296,296,36,1058,1058,1058,331,1170,331,331,331,331,331,331,331,331,331,331,36,1191,377,377,377,377,377,377,377,377,377,36,435,435,435,435,435,435,435,435,36,507,507,507,507,507,507,36,585,585,585,585,585,36,658,658,658,36,714,714,36,36,36,36,36,36,36,36,36,36,36,36,36,8,1374,1374,804,804,804,804,804,804,804,804,260,838,838,838,838,838,838,838,260,897,897,897,897,897,260,991,991,991,991,260,1115,1115,260,1229,260,260,260,260,260,260,260,260,260,260,42,855,855,855,855,855,855,277,914,914,914,914,914,277,1008,1008,1008,277,1132,1132,277,277,277,277,277,277,277,277,277,277,42,939,939,939,939,302,1033,1033,1033,302,1153,302,302,302,302,302,302,302,302,302,302,42,1064,1064,337,1175,337,337,337,337,337,337,337,337,337,42,383,383,383,383,383,383,383,383,383,42,441,441,441,441,441,441,441,42,513,513,513,513,513,513,42,591,591,591,591,42,664,664,664,42,720,42,42,42,42,42,42,42,42,42,42,42,42,8,862,862,862,862,862,862,284,921,921,921,921,284,1015,1015,1015,284,1138,284,284,284,284,284,284,284,284,284,284,49,946,946,946,946,309,1040,1040,309,1158,309,309,309,309,309,309,309,309,309,49,1071,1071,344,344,344,344,344,344,344,344,344,344,49,390,390,390,390,390,390,390,390,49,448,448,448,448,448,448,448,49,520,520,520,520,520,49,598,598,598,598,49,671,671,49,725,49,49,49,49,49,49,49,49,49,49,49,49,8,955,955,955,318,1048,1048,318,318,318,318,318,318,318,318,318,318,58,1078,353,353,353,353,353,353,353,353,353,58,399,399,399,399,399,399,399,399,58,457,457,457,457,457,457,58,529,529,529,529,529,58,607,607,607,58,679,679,58,58,58,58,58,58,58,58,58,58,58,58,8,1084,363,363,363,363,363,363,363,363,363,68,409,409,409,409,409,409,409,68,467,467,467,467,467,467,68,539,539,539,539,68,617,617,617,68,686,68,68,68,68,68,68,68,68,68,68,68,68,8,420,420,420,420,420,420,420,79,478,478,478,478,478,79,550,550,550,550,79,626,626,79,692,79,79,79,79,79,79,79,79,79,79,79,8,491,491,491,491,491,92,562,562,562,92,635,635,92,92,92,92,92,92,92,92,92,92,92,92,8,573,573,573,106,643,106,106,106,106,106,106,106,106,106,106,106,8,650,121,121,121,121,121,121,121,121,121,121,121,8,137,137,137,137,137,137,137,137,137,8,154,154,154,154,154,154,154,154,8,173,173,173,173,173,173,8,191,191,191,191,191,8,206,206,206,8,218,218,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [1524,1524,1291,1291,1291,1291,1291,1291,1291,756,1300,1300,1300,1300,1300,1300,756,1326,1326,1326,1326,756,1385,1385,1385,756,1466,756,756,756,756,756,756,756,756,756,236,1307,1307,1307,1307,1307,763,1333,1333,1333,1333,763,1392,1392,763,1473,763,763,763,763,763,763,763,763,236,1350,1350,1350,780,1409,1409,780,780,780,780,780,780,780,780,780,236,1436,814,814,814,814,814,814,814,814,236,873,873,873,873,873,873,873,236,967,967,967,967,967,236,1091,1091,1091,1091,236,1206,1206,236,1265,236,236,236,236,236,236,236,236,236,236,33,1312,1312,1312,1312,1312,768,1338,1338,1338,768,1397,1397,768,768,768,768,768,768,768,768,768,241,1355,1355,1355,785,1414,785,785,785,785,785,785,785,785,241,1441,819,819,819,819,819,819,819,819,241,878,878,878,878,878,878,241,972,972,972,972,972,241,1096,1096,1096,241,1211,1211,241,241,241,241,241,241,241,241,241,241,241,33,1365,1365,795,1423,795,795,795,795,795,795,795,795,251,829,829,829,829,829,829,829,251,888,888,888,888,888,888,251,982,982,982,982,251,1106,1106,1106,251,1221,251,251,251,251,251,251,251,251,251,251,33,846,846,846,846,846,846,846,268,905,905,905,905,905,268,999,999,999,999,268,1123,1123,268,1234,268,268,268,268,268,268,268,268,268,268,33,930,930,930,930,930,293,1024,1024,1024,293,1144,1144,293,293,293,293,293,293,293,293,293,293,33,1055,1055,1055,328,1167,328,328,328,328,328,328,328,328,328,328,33,1188,374,374,374,374,374,374,374,374,374,33,432,432,432,432,432,432,432,432,33,504,504,504,504,504,504,33,582,582,582,582,582,33,655,655,655,33,711,711,33,33,33,33,33,33,33,33,33,33,33,33,33,9,1316,1316,1316,1316,772,1342,1342,1342,772,1401,772,772,772,772,772,772,772,772,245,1359,1359,789,1418,789,789,789,789,789,789,789,789,245,823,823,823,823,823,823,823,245,882,882,882,882,882,882,245,976,976,976,976,245,1100,1100,1100,245,1215,245,245,245,245,245,245,245,245,245,245,37,1369,1369,799,799,799,799,799,799,799,799,255,833,833,833,833,833,833,833,255,892,892,892,892,892,255,986,986,986,986,255,1110,1110,255,1225,255,255,255,255,255,255,255,255,255,255,37,850,850,850,850,850,850,272,909,909,909,909,909,272,1003,1003,1003,272,1127,1127,272,272,272,272,272,272,272,272,272,272,37,934,934,934,934,297,1028,1028,1028,297,1148,297,297,297,297,297,297,297,297,297,297,37,1059,1059,332,1171,332,332,332,332,332,332,332,332,332,37,378,378,378,378,378,378,378,378,378,37,436,436,436,436,436,436,436,37,508,508,508,508,508,508,37,586,586,586,586,37,659,659,659,37,715,37,37,37,37,37,37,37,37,37,37,37,37,9,1375,805,805,805,805,805,805,805,805,261,839,839,839,839,839,839,261,898,898,898,898,898,261,992,992,992,261,1116,1116,261,261,261,261,261,261,261,261,261,261,43,856,856,856,856,856,856,278,915,915,915,915,278,1009,1009,1009,278,1133,278,278,278,278,278,278,278,278,278,278,43,940,940,940,940,303,1034,1034,303,1154,303,303,303,303,303,303,303,303,303,43,1065,1065,338,338,338,338,338,338,338,338,338,338,43,384,384,384,384,384,384,384,384,43,442,442,442,442,442,442,442,43,514,514,514,514,514,43,592,592,592,592,43,665,665,43,721,43,43,43,43,43,43,43,43,43,43,43,43,9,863,863,863,863,863,285,922,922,922,922,285,1016,1016,285,1139,285,285,285,285,285,285,285,285,285,50,947,947,947,310,1041,1041,310,310,310,310,310,310,310,310,310,310,50,1072,345,345,345,345,345,345,345,345,345,50,391,391,391,391,391,391,391,391,50,449,449,449,449,449,449,50,521,521,521,521,521,50,599,599,599,50,672,672,50,50,50,50,50,50,50,50,50,50,50,50,9,956,956,956,319,1049,319,319,319,319,319,319,319,319,319,59,1079,354,354,354,354,354,354,354,354,354,59,400,400,400,400,400,400,400,59,458,458,458,458,458,458,59,530,530,530,530,59,608,608,608,59,680,59,59,59,59,59,59,59,59,59,59,59,59,9,364,364,364,364,364,364,364,364,69,410,410,410,410,410,410,410,69,468,468,468,468,468,69,540,540,540,540,69,618,618,69,687,69,69,69,69,69,69,69,69,69,69,69,9,421,421,421,421,421,421,80,479,479,479,479,479,80,551,551,551,80,627,627,80,80,80,80,80,80,80,80,80,80,80,80,9,492,492,492,492,93,563,563,563,93,636,93,93,93,93,93,93,93,93,93,93,93,9,574,574,107,644,107,107,107,107,107,107,107,107,107,107,107,9,122,122,122,122,122,122,122,122,122,122,9,138,138,138,138,138,138,138,138,138,9,155,155,155,155,155,155,155,9,174,174,174,174,174,174,9,192,192,192,192,9,207,207,207,9,219,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [1317,1317,1317,1317,773,1343,1343,773,1402,773,773,773,773,773,773,773,773,246,1360,1360,790,790,790,790,790,790,790,790,246,824,824,824,824,824,824,824,246,883,883,883,883,883,246,977,977,977,977,246,1101,1101,246,1216,246,246,246,246,246,246,246,246,246,246,38,1370,800,800,800,800,800,800,800,800,256,834,834,834,834,834,834,256,893,893,893,893,893,256,987,987,987,256,1111,1111,256,256,256,256,256,256,256,256,256,256,38,851,851,851,851,851,851,273,910,910,910,910,273,1004,1004,1004,273,1128,273,273,273,273,273,273,273,273,273,273,38,935,935,935,935,298,1029,1029,298,1149,298,298,298,298,298,298,298,298,298,38,1060,1060,333,333,333,333,333,333,333,333,333,333,38,379,379,379,379,379,379,379,379,38,437,437,437,437,437,437,437,38,509,509,509,509,509,38,587,587,587,587,38,660,660,38,716,38,38,38,38,38,38,38,38,38,38,38,38,10,1376,806,806,806,806,806,806,806,262,840,840,840,840,840,840,262,899,899,899,899,262,993,993,993,262,1117,262,262,262,262,262,262,262,262,262,262,44,857,857,857,857,857,279,916,916,916,916,279,1010,1010,279,1134,279,279,279,279,279,279,279,279,279,44,941,941,941,304,1035,1035,304,304,304,304,304,304,304,304,304,304,44,1066,339,339,339,339,339,339,339,339,339,44,385,385,385,385,385,385,385,385,44,443,443,443,443,443,443,44,515,515,515,515,515,44,593,593,593,44,666,666,44,44,44,44,44,44,44,44,44,44,44,44,10,864,864,864,864,864,286,923,923,923,286,1017,1017,286,286,286,286,286,286,286,286,286,286,51,948,948,948,311,1042,311,311,311,311,311,311,311,311,311,51,1073,346,346,346,346,346,346,346,346,346,51,392,392,392,392,392,392,392,51,450,450,450,450,450,450,51,522,522,522,522,51,600,600,600,51,673,51,51,51,51,51,51,51,51,51,51,51,51,10,957,957,320,1050,320,320,320,320,320,320,320,320,320,60,355,355,355,355,355,355,355,355,60,401,401,401,401,401,401,401,60,459,459,459,459,459,60,531,531,531,531,60,609,609,60,681,60,60,60,60,60,60,60,60,60,60,60,10,365,365,365,365,365,365,365,365,70,411,411,411,411,411,411,70,469,469,469,469,469,70,541,541,541,70,619,619,70,70,70,70,70,70,70,70,70,70,70,70,10,422,422,422,422,422,422,81,480,480,480,480,81,552,552,552,81,628,81,81,81,81,81,81,81,81,81,81,81,10,493,493,493,493,94,564,564,94,637,94,94,94,94,94,94,94,94,94,94,94,10,575,575,108,108,108,108,108,108,108,108,108,108,108,10,123,123,123,123,123,123,123,123,123,123,10,139,139,139,139,139,139,139,139,10,156,156,156,156,156,156,156,10,175,175,175,175,175,10,193,193,193,193,10,208,208,10,220,10,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [807,807,807,807,807,807,807,263,841,841,841,841,841,263,900,900,900,900,263,994,994,263,1118,263,263,263,263,263,263,263,263,263,45,858,858,858,858,858,280,917,917,917,280,1011,1011,280,280,280,280,280,280,280,280,280,280,45,942,942,942,305,1036,305,305,305,305,305,305,305,305,305,45,1067,340,340,340,340,340,340,340,340,340,45,386,386,386,386,386,386,386,45,444,444,444,444,444,444,45,516,516,516,516,45,594,594,594,45,667,45,45,45,45,45,45,45,45,45,45,45,45,11,865,865,865,865,287,924,924,924,287,1018,287,287,287,287,287,287,287,287,287,52,949,949,312,1043,312,312,312,312,312,312,312,312,312,52,347,347,347,347,347,347,347,347,52,393,393,393,393,393,393,393,52,451,451,451,451,451,52,523,523,523,523,52,601,601,52,674,52,52,52,52,52,52,52,52,52,52,52,11,958,958,321,321,321,321,321,321,321,321,321,61,356,356,356,356,356,356,356,356,61,402,402,402,402,402,402,61,460,460,460,460,460,61,532,532,532,61,610,610,61,61,61,61,61,61,61,61,61,61,61,61,11,366,366,366,366,366,366,366,71,412,412,412,412,412,412,71,470,470,470,470,71,542,542,542,71,620,71,71,71,71,71,71,71,71,71,71,71,11,423,423,423,423,423,82,481,481,481,481,82,553,553,82,629,82,82,82,82,82,82,82,82,82,82,82,11,494,494,494,95,565,565,95,95,95,95,95,95,95,95,95,95,95,11,576,109,109,109,109,109,109,109,109,109,109,109,11,124,124,124,124,124,124,124,124,124,11,140,140,140,140,140,140,140,140,11,157,157,157,157,157,157,11,176,176,176,176,176,11,194,194,194,11,209,209,11,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [866,866,866,866,288,925,925,288,1019,288,288,288,288,288,288,288,288,288,53,950,950,313,313,313,313,313,313,313,313,313,53,348,348,348,348,348,348,348,348,53,394,394,394,394,394,394,53,452,452,452,452,452,53,524,524,524,53,602,602,53,53,53,53,53,53,53,53,53,53,53,53,12,959,322,322,322,322,322,322,322,322,322,62,357,357,357,357,357,357,357,62,403,403,403,403,403,403,62,461,461,461,461,62,533,533,533,62,611,62,62,62,62,62,62,62,62,62,62,62,12,367,367,367,367,367,367,367,72,413,413,413,413,413,72,471,471,471,471,72,543,543,72,621,72,72,72,72,72,72,72,72,72,72,72,12,424,424,424,424,424,83,482,482,482,83,554,554,83,83,83,83,83,83,83,83,83,83,83,12,495,495,495,96,566,96,96,96,96,96,96,96,96,96,96,96,12,577,110,110,110,110,110,110,110,110,110,110,12,125,125,125,125,125,125,125,125,125,12,141,141,141,141,141,141,141,12,158,158,158,158,158,158,12,177,177,177,177,12,195,195,195,12,210,12,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [960,323,323,323,323,323,323,323,323,63,358,358,358,358,358,358,358,63,404,404,404,404,404,63,462,462,462,462,63,534,534,63,612,63,63,63,63,63,63,63,63,63,63,63,13,368,368,368,368,368,368,73,414,414,414,414,414,73,472,472,472,73,544,544,73,73,73,73,73,73,73,73,73,73,73,13,425,425,425,425,84,483,483,483,84,555,84,84,84,84,84,84,84,84,84,84,84,13,496,496,97,567,97,97,97,97,97,97,97,97,97,97,13,111,111,111,111,111,111,111,111,111,111,13,126,126,126,126,126,126,126,126,13,142,142,142,142,142,142,142,13,159,159,159,159,159,13,178,178,178,178,13,196,196,13,211,13,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [369,369,369,369,369,369,74,415,415,415,415,74,473,473,473,74,545,74,74,74,74,74,74,74,74,74,74,74,14,426,426,426,426,85,484,484,85,556,85,85,85,85,85,85,85,85,85,85,14,497,497,98,98,98,98,98,98,98,98,98,98,98,14,112,112,112,112,112,112,112,112,112,14,127,127,127,127,127,127,127,127,14,143,143,143,143,143,143,14,160,160,160,160,160,14,179,179,179,14,197,197,14,14,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [427,427,427,86,485,485,86,86,86,86,86,86,86,86,86,86,86,15,498,99,99,99,99,99,99,99,99,99,99,15,113,113,113,113,113,113,113,113,113,15,128,128,128,128,128,128,128,15,144,144,144,144,144,144,15,161,161,161,161,15,180,180,180,15,198,15,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [499,100,100,100,100,100,100,100,100,100,100,16,114,114,114,114,114,114,114,114,16,129,129,129,129,129,129,129,16,145,145,145,145,145,16,162,162,162,162,16,181,181,16,199,16,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [115,115,115,115,115,115,115,115,17,130,130,130,130,130,130,17,146,146,146,146,146,17,163,163,163,17,182,182,17,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [131,131,131,131,131,131,18,147,147,147,147,18,164,164,164,18,183,18,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [148,148,148,148,19,165,165,19,184,19,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [166,166,20,20,20,20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,23,23,23,0]
  | 26 => [24,24,24,24,24,24,24,0]
  | 27 => [25,25,25,25,25,0]
  | 28 => [26,26,26,26,0]
  | 29 => [27,27,0]
  | 30 => [28,0]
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
  | 44 => [0]
  | 45 => [0]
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
  | 87 => []
  | 88 => []
  | 89 => []
  | 90 => [0]
  | _ => []


end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 2).all (fun j=> if 2*b+j < gateCount then gateOK gateData coeffId (2*b+j) else true)


end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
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
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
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
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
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
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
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
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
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
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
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
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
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
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock318 : gateBlock 318=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock319 : gateBlock 319=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock320 : gateBlock 320=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock321 : gateBlock 321=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock322 : gateBlock 322=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock323 : gateBlock 323=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock324 : gateBlock 324=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock325 : gateBlock 325=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock326 : gateBlock 326=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock327 : gateBlock 327=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock328 : gateBlock 328=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock329 : gateBlock 329=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock330 : gateBlock 330=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock331 : gateBlock 331=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock332 : gateBlock 332=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock333 : gateBlock 333=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock334 : gateBlock 334=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock335 : gateBlock 335=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock336 : gateBlock 336=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock337 : gateBlock 337=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock338 : gateBlock 338=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock339 : gateBlock 339=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock340 : gateBlock 340=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock341 : gateBlock 341=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock342 : gateBlock 342=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock343 : gateBlock 343=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock344 : gateBlock 344=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock345 : gateBlock 345=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock346 : gateBlock 346=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock347 : gateBlock 347=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock348 : gateBlock 348=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock349 : gateBlock 349=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock350 : gateBlock 350=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock351 : gateBlock 351=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock352 : gateBlock 352=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock353 : gateBlock 353=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock354 : gateBlock 354=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock355 : gateBlock 355=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock356 : gateBlock 356=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock357 : gateBlock 357=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock358 : gateBlock 358=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock359 : gateBlock 359=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock360 : gateBlock 360=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock361 : gateBlock 361=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock362 : gateBlock 362=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock363 : gateBlock 363=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock364 : gateBlock 364=true := by decide +kernel
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock365 : gateBlock 365=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock366 : gateBlock 366=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock367 : gateBlock 367=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock368 : gateBlock 368=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock369 : gateBlock 369=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock370 : gateBlock 370=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock371 : gateBlock 371=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock372 : gateBlock 372=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock373 : gateBlock 373=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock374 : gateBlock 374=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock375 : gateBlock 375=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock376 : gateBlock 376=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock377 : gateBlock 377=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock378 : gateBlock 378=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock379 : gateBlock 379=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock380 : gateBlock 380=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock381 : gateBlock 381=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock382 : gateBlock 382=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock383 : gateBlock 383=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock384 : gateBlock 384=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock385 : gateBlock 385=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock386 : gateBlock 386=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock387 : gateBlock 387=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock388 : gateBlock 388=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock389 : gateBlock 389=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock390 : gateBlock 390=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock391 : gateBlock 391=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock392 : gateBlock 392=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock393 : gateBlock 393=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock394 : gateBlock 394=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock395 : gateBlock 395=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock396 : gateBlock 396=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock397 : gateBlock 397=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock398 : gateBlock 398=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock399 : gateBlock 399=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock400 : gateBlock 400=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock401 : gateBlock 401=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock402 : gateBlock 402=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock403 : gateBlock 403=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock404 : gateBlock 404=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock405 : gateBlock 405=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock406 : gateBlock 406=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock407 : gateBlock 407=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock408 : gateBlock 408=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock409 : gateBlock 409=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock410 : gateBlock 410=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock411 : gateBlock 411=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock412 : gateBlock 412=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock413 : gateBlock 413=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock414 : gateBlock 414=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock415 : gateBlock 415=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock416 : gateBlock 416=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock417 : gateBlock 417=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock418 : gateBlock 418=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock419 : gateBlock 419=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock420 : gateBlock 420=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock421 : gateBlock 421=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock422 : gateBlock 422=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock423 : gateBlock 423=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock424 : gateBlock 424=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock425 : gateBlock 425=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock426 : gateBlock 426=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock427 : gateBlock 427=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock428 : gateBlock 428=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock429 : gateBlock 429=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock430 : gateBlock 430=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock431 : gateBlock 431=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock432 : gateBlock 432=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock433 : gateBlock 433=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock434 : gateBlock 434=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock435 : gateBlock 435=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock436 : gateBlock 436=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock437 : gateBlock 437=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock438 : gateBlock 438=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock439 : gateBlock 439=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock440 : gateBlock 440=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock441 : gateBlock 441=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock442 : gateBlock 442=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock443 : gateBlock 443=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock444 : gateBlock 444=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock445 : gateBlock 445=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock446 : gateBlock 446=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock447 : gateBlock 447=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock448 : gateBlock 448=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock449 : gateBlock 449=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock450 : gateBlock 450=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock451 : gateBlock 451=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock452 : gateBlock 452=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock453 : gateBlock 453=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock454 : gateBlock 454=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock455 : gateBlock 455=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock456 : gateBlock 456=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock457 : gateBlock 457=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock458 : gateBlock 458=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock459 : gateBlock 459=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock460 : gateBlock 460=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock461 : gateBlock 461=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock462 : gateBlock 462=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock463 : gateBlock 463=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock464 : gateBlock 464=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock465 : gateBlock 465=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock466 : gateBlock 466=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock467 : gateBlock 467=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock468 : gateBlock 468=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock469 : gateBlock 469=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock470 : gateBlock 470=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock471 : gateBlock 471=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock472 : gateBlock 472=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock473 : gateBlock 473=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock474 : gateBlock 474=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock475 : gateBlock 475=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock476 : gateBlock 476=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock477 : gateBlock 477=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock478 : gateBlock 478=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock479 : gateBlock 479=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock480 : gateBlock 480=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock481 : gateBlock 481=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock482 : gateBlock 482=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock483 : gateBlock 483=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock484 : gateBlock 484=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock485 : gateBlock 485=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock486 : gateBlock 486=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock487 : gateBlock 487=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock488 : gateBlock 488=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock489 : gateBlock 489=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock490 : gateBlock 490=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock491 : gateBlock 491=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock492 : gateBlock 492=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock493 : gateBlock 493=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock494 : gateBlock 494=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock495 : gateBlock 495=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock496 : gateBlock 496=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock497 : gateBlock 497=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock498 : gateBlock 498=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock499 : gateBlock 499=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock500 : gateBlock 500=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock501 : gateBlock 501=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock502 : gateBlock 502=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock503 : gateBlock 503=true := by decide +kernel
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock504 : gateBlock 504=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock505 : gateBlock 505=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock506 : gateBlock 506=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock507 : gateBlock 507=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock508 : gateBlock 508=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock509 : gateBlock 509=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock510 : gateBlock 510=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock511 : gateBlock 511=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock512 : gateBlock 512=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock513 : gateBlock 513=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock514 : gateBlock 514=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock515 : gateBlock 515=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock516 : gateBlock 516=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock517 : gateBlock 517=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock518 : gateBlock 518=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock519 : gateBlock 519=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock520 : gateBlock 520=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock521 : gateBlock 521=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock522 : gateBlock 522=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock523 : gateBlock 523=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock524 : gateBlock 524=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock525 : gateBlock 525=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock526 : gateBlock 526=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock527 : gateBlock 527=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock528 : gateBlock 528=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock529 : gateBlock 529=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock530 : gateBlock 530=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock531 : gateBlock 531=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock532 : gateBlock 532=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock533 : gateBlock 533=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock534 : gateBlock 534=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock535 : gateBlock 535=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock536 : gateBlock 536=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock537 : gateBlock 537=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock538 : gateBlock 538=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock539 : gateBlock 539=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock540 : gateBlock 540=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock541 : gateBlock 541=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock542 : gateBlock 542=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock543 : gateBlock 543=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock544 : gateBlock 544=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock545 : gateBlock 545=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock546 : gateBlock 546=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock547 : gateBlock 547=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock548 : gateBlock 548=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock549 : gateBlock 549=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock550 : gateBlock 550=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock551 : gateBlock 551=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock552 : gateBlock 552=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock553 : gateBlock 553=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock554 : gateBlock 554=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock555 : gateBlock 555=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock556 : gateBlock 556=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock557 : gateBlock 557=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock558 : gateBlock 558=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock559 : gateBlock 559=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock560 : gateBlock 560=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock561 : gateBlock 561=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock562 : gateBlock 562=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock563 : gateBlock 563=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock564 : gateBlock 564=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock565 : gateBlock 565=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock566 : gateBlock 566=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock567 : gateBlock 567=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock568 : gateBlock 568=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock569 : gateBlock 569=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock570 : gateBlock 570=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock571 : gateBlock 571=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock572 : gateBlock 572=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock573 : gateBlock 573=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock574 : gateBlock 574=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock575 : gateBlock 575=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock576 : gateBlock 576=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock577 : gateBlock 577=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock578 : gateBlock 578=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock579 : gateBlock 579=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock580 : gateBlock 580=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock581 : gateBlock 581=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock582 : gateBlock 582=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock583 : gateBlock 583=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock584 : gateBlock 584=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock585 : gateBlock 585=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock586 : gateBlock 586=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock587 : gateBlock 587=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock588 : gateBlock 588=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock589 : gateBlock 589=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock590 : gateBlock 590=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock591 : gateBlock 591=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock592 : gateBlock 592=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock593 : gateBlock 593=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock594 : gateBlock 594=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock595 : gateBlock 595=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock596 : gateBlock 596=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock597 : gateBlock 597=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock598 : gateBlock 598=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock599 : gateBlock 599=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock600 : gateBlock 600=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock601 : gateBlock 601=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock602 : gateBlock 602=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock603 : gateBlock 603=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock604 : gateBlock 604=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock605 : gateBlock 605=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock606 : gateBlock 606=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock607 : gateBlock 607=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock608 : gateBlock 608=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock609 : gateBlock 609=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock610 : gateBlock 610=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock611 : gateBlock 611=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock612 : gateBlock 612=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock613 : gateBlock 613=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock614 : gateBlock 614=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock615 : gateBlock 615=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock616 : gateBlock 616=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock617 : gateBlock 617=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock618 : gateBlock 618=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock619 : gateBlock 619=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock620 : gateBlock 620=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock621 : gateBlock 621=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock622 : gateBlock 622=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock623 : gateBlock 623=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock624 : gateBlock 624=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock625 : gateBlock 625=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock626 : gateBlock 626=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock627 : gateBlock 627=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock628 : gateBlock 628=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock629 : gateBlock 629=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock630 : gateBlock 630=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock631 : gateBlock 631=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock632 : gateBlock 632=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock633 : gateBlock 633=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock634 : gateBlock 634=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock635 : gateBlock 635=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock636 : gateBlock 636=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock637 : gateBlock 637=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock638 : gateBlock 638=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock639 : gateBlock 639=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock640 : gateBlock 640=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock641 : gateBlock 641=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock642 : gateBlock 642=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock643 : gateBlock 643=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock644 : gateBlock 644=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock645 : gateBlock 645=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock646 : gateBlock 646=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock647 : gateBlock 647=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock648 : gateBlock 648=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock649 : gateBlock 649=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock650 : gateBlock 650=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock651 : gateBlock 651=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock652 : gateBlock 652=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock653 : gateBlock 653=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock654 : gateBlock 654=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock655 : gateBlock 655=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock656 : gateBlock 656=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock657 : gateBlock 657=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock658 : gateBlock 658=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock659 : gateBlock 659=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock660 : gateBlock 660=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock661 : gateBlock 661=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock662 : gateBlock 662=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock663 : gateBlock 663=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock664 : gateBlock 664=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock665 : gateBlock 665=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock666 : gateBlock 666=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock667 : gateBlock 667=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock668 : gateBlock 668=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock669 : gateBlock 669=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock670 : gateBlock 670=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock671 : gateBlock 671=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock672 : gateBlock 672=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock673 : gateBlock 673=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock674 : gateBlock 674=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock675 : gateBlock 675=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock676 : gateBlock 676=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock677 : gateBlock 677=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock678 : gateBlock 678=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock679 : gateBlock 679=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock680 : gateBlock 680=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock681 : gateBlock 681=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock682 : gateBlock 682=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock683 : gateBlock 683=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock684 : gateBlock 684=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock685 : gateBlock 685=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock686 : gateBlock 686=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock687 : gateBlock 687=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock688 : gateBlock 688=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock689 : gateBlock 689=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock690 : gateBlock 690=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock691 : gateBlock 691=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock692 : gateBlock 692=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock693 : gateBlock 693=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock694 : gateBlock 694=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock695 : gateBlock 695=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock696 : gateBlock 696=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock697 : gateBlock 697=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock698 : gateBlock 698=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock699 : gateBlock 699=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock700 : gateBlock 700=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock701 : gateBlock 701=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock702 : gateBlock 702=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock703 : gateBlock 703=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock704 : gateBlock 704=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock705 : gateBlock 705=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock706 : gateBlock 706=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock707 : gateBlock 707=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock708 : gateBlock 708=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock709 : gateBlock 709=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock710 : gateBlock 710=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock711 : gateBlock 711=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock712 : gateBlock 712=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock713 : gateBlock 713=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock714 : gateBlock 714=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock715 : gateBlock 715=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock716 : gateBlock 716=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock717 : gateBlock 717=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock718 : gateBlock 718=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock719 : gateBlock 719=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock720 : gateBlock 720=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock721 : gateBlock 721=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock722 : gateBlock 722=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock723 : gateBlock 723=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock724 : gateBlock 724=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock725 : gateBlock 725=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock726 : gateBlock 726=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock727 : gateBlock 727=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock728 : gateBlock 728=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock729 : gateBlock 729=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock730 : gateBlock 730=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock731 : gateBlock 731=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock732 : gateBlock 732=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock733 : gateBlock 733=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock734 : gateBlock 734=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock735 : gateBlock 735=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock736 : gateBlock 736=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock737 : gateBlock 737=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock738 : gateBlock 738=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock739 : gateBlock 739=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock740 : gateBlock 740=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock741 : gateBlock 741=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock742 : gateBlock 742=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock743 : gateBlock 743=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock744 : gateBlock 744=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock745 : gateBlock 745=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock746 : gateBlock 746=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock747 : gateBlock 747=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock748 : gateBlock 748=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock749 : gateBlock 749=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock750 : gateBlock 750=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock751 : gateBlock 751=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock752 : gateBlock 752=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock753 : gateBlock 753=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock754 : gateBlock 754=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock755 : gateBlock 755=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock756 : gateBlock 756=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock757 : gateBlock 757=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock758 : gateBlock 758=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock759 : gateBlock 759=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock760 : gateBlock 760=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock761 : gateBlock 761=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock762 : gateBlock 762=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock763 : gateBlock 763=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock764 : gateBlock 764=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock765 : gateBlock 765=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock766 : gateBlock 766=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock767 : gateBlock 767=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock768 : gateBlock 768=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock769 : gateBlock 769=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock770 : gateBlock 770=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock771 : gateBlock 771=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock772 : gateBlock 772=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock773 : gateBlock 773=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock774 : gateBlock 774=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock775 : gateBlock 775=true := by decide +kernel
end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
private theorem gateBlocks_0_12 (b : ℕ) (low : 0 ≤ b) (high : b < 12) : gateBlock b=true := by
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

private theorem gateBlocks_12_24 (b : ℕ) (low : 12 ≤ b) (high : b < 24) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock23

private theorem gateBlocks_0_24 (b : ℕ) (low : 0 ≤ b) (high : b < 24) : gateBlock b=true := by
  by_cases bound : b < 12
  · exact gateBlocks_0_12 b low bound
  · exact gateBlocks_12_24 b (by omega) high

private theorem gateBlocks_24_36 (b : ℕ) (low : 24 ≤ b) (high : b < 36) : gateBlock b=true := by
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
  · exact gateBlock33
  · exact gateBlock34
  · exact gateBlock35

private theorem gateBlocks_36_48 (b : ℕ) (low : 36 ≤ b) (high : b < 48) : gateBlock b=true := by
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
  · exact gateBlock45
  · exact gateBlock46
  · exact gateBlock47

private theorem gateBlocks_24_48 (b : ℕ) (low : 24 ≤ b) (high : b < 48) : gateBlock b=true := by
  by_cases bound : b < 36
  · exact gateBlocks_24_36 b low bound
  · exact gateBlocks_36_48 b (by omega) high

private theorem gateBlocks_0_48 (b : ℕ) (low : 0 ≤ b) (high : b < 48) : gateBlock b=true := by
  by_cases bound : b < 24
  · exact gateBlocks_0_24 b low bound
  · exact gateBlocks_24_48 b (by omega) high

private theorem gateBlocks_48_60 (b : ℕ) (low : 48 ≤ b) (high : b < 60) : gateBlock b=true := by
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
  · exact gateBlock58
  · exact gateBlock59

private theorem gateBlocks_60_72 (b : ℕ) (low : 60 ≤ b) (high : b < 72) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock60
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

private theorem gateBlocks_48_72 (b : ℕ) (low : 48 ≤ b) (high : b < 72) : gateBlock b=true := by
  by_cases bound : b < 60
  · exact gateBlocks_48_60 b low bound
  · exact gateBlocks_60_72 b (by omega) high

private theorem gateBlocks_72_84 (b : ℕ) (low : 72 ≤ b) (high : b < 84) : gateBlock b=true := by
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
  · exact gateBlock81
  · exact gateBlock82
  · exact gateBlock83

private theorem gateBlocks_84_97 (b : ℕ) (low : 84 ≤ b) (high : b < 97) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock95
  · exact gateBlock96

private theorem gateBlocks_72_97 (b : ℕ) (low : 72 ≤ b) (high : b < 97) : gateBlock b=true := by
  by_cases bound : b < 84
  · exact gateBlocks_72_84 b low bound
  · exact gateBlocks_84_97 b (by omega) high

private theorem gateBlocks_48_97 (b : ℕ) (low : 48 ≤ b) (high : b < 97) : gateBlock b=true := by
  by_cases bound : b < 72
  · exact gateBlocks_48_72 b low bound
  · exact gateBlocks_72_97 b (by omega) high

private theorem gateBlocks_0_97 (b : ℕ) (low : 0 ≤ b) (high : b < 97) : gateBlock b=true := by
  by_cases bound : b < 48
  · exact gateBlocks_0_48 b low bound
  · exact gateBlocks_48_97 b (by omega) high

private theorem gateBlocks_97_109 (b : ℕ) (low : 97 ≤ b) (high : b < 109) : gateBlock b=true := by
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
  · exact gateBlock107
  · exact gateBlock108

private theorem gateBlocks_109_121 (b : ℕ) (low : 109 ≤ b) (high : b < 121) : gateBlock b=true := by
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
  · exact gateBlock119
  · exact gateBlock120

private theorem gateBlocks_97_121 (b : ℕ) (low : 97 ≤ b) (high : b < 121) : gateBlock b=true := by
  by_cases bound : b < 109
  · exact gateBlocks_97_109 b low bound
  · exact gateBlocks_109_121 b (by omega) high

private theorem gateBlocks_121_133 (b : ℕ) (low : 121 ≤ b) (high : b < 133) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock121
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

private theorem gateBlocks_133_145 (b : ℕ) (low : 133 ≤ b) (high : b < 145) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock133
  · exact gateBlock134
  · exact gateBlock135
  · exact gateBlock136
  · exact gateBlock137
  · exact gateBlock138
  · exact gateBlock139
  · exact gateBlock140
  · exact gateBlock141
  · exact gateBlock142
  · exact gateBlock143
  · exact gateBlock144

private theorem gateBlocks_121_145 (b : ℕ) (low : 121 ≤ b) (high : b < 145) : gateBlock b=true := by
  by_cases bound : b < 133
  · exact gateBlocks_121_133 b low bound
  · exact gateBlocks_133_145 b (by omega) high

private theorem gateBlocks_97_145 (b : ℕ) (low : 97 ≤ b) (high : b < 145) : gateBlock b=true := by
  by_cases bound : b < 121
  · exact gateBlocks_97_121 b low bound
  · exact gateBlocks_121_145 b (by omega) high

private theorem gateBlocks_145_157 (b : ℕ) (low : 145 ≤ b) (high : b < 157) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock145
  · exact gateBlock146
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

private theorem gateBlocks_157_169 (b : ℕ) (low : 157 ≤ b) (high : b < 169) : gateBlock b=true := by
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
  · exact gateBlock166
  · exact gateBlock167
  · exact gateBlock168

private theorem gateBlocks_145_169 (b : ℕ) (low : 145 ≤ b) (high : b < 169) : gateBlock b=true := by
  by_cases bound : b < 157
  · exact gateBlocks_145_157 b low bound
  · exact gateBlocks_157_169 b (by omega) high

private theorem gateBlocks_169_181 (b : ℕ) (low : 169 ≤ b) (high : b < 181) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_181_194 (b : ℕ) (low : 181 ≤ b) (high : b < 194) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock181
  · exact gateBlock182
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

private theorem gateBlocks_169_194 (b : ℕ) (low : 169 ≤ b) (high : b < 194) : gateBlock b=true := by
  by_cases bound : b < 181
  · exact gateBlocks_169_181 b low bound
  · exact gateBlocks_181_194 b (by omega) high

private theorem gateBlocks_145_194 (b : ℕ) (low : 145 ≤ b) (high : b < 194) : gateBlock b=true := by
  by_cases bound : b < 169
  · exact gateBlocks_145_169 b low bound
  · exact gateBlocks_169_194 b (by omega) high

private theorem gateBlocks_97_194 (b : ℕ) (low : 97 ≤ b) (high : b < 194) : gateBlock b=true := by
  by_cases bound : b < 145
  · exact gateBlocks_97_145 b low bound
  · exact gateBlocks_145_194 b (by omega) high

private theorem gateBlocks_0_194 (b : ℕ) (low : 0 ≤ b) (high : b < 194) : gateBlock b=true := by
  by_cases bound : b < 97
  · exact gateBlocks_0_97 b low bound
  · exact gateBlocks_97_194 b (by omega) high

private theorem gateBlocks_194_206 (b : ℕ) (low : 194 ≤ b) (high : b < 206) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock194
  · exact gateBlock195
  · exact gateBlock196
  · exact gateBlock197
  · exact gateBlock198
  · exact gateBlock199
  · exact gateBlock200
  · exact gateBlock201
  · exact gateBlock202
  · exact gateBlock203
  · exact gateBlock204
  · exact gateBlock205

private theorem gateBlocks_206_218 (b : ℕ) (low : 206 ≤ b) (high : b < 218) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock206
  · exact gateBlock207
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

private theorem gateBlocks_194_218 (b : ℕ) (low : 194 ≤ b) (high : b < 218) : gateBlock b=true := by
  by_cases bound : b < 206
  · exact gateBlocks_194_206 b low bound
  · exact gateBlocks_206_218 b (by omega) high

private theorem gateBlocks_218_230 (b : ℕ) (low : 218 ≤ b) (high : b < 230) : gateBlock b=true := by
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
  · exact gateBlock228
  · exact gateBlock229

private theorem gateBlocks_230_242 (b : ℕ) (low : 230 ≤ b) (high : b < 242) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_218_242 (b : ℕ) (low : 218 ≤ b) (high : b < 242) : gateBlock b=true := by
  by_cases bound : b < 230
  · exact gateBlocks_218_230 b low bound
  · exact gateBlocks_230_242 b (by omega) high

private theorem gateBlocks_194_242 (b : ℕ) (low : 194 ≤ b) (high : b < 242) : gateBlock b=true := by
  by_cases bound : b < 218
  · exact gateBlocks_194_218 b low bound
  · exact gateBlocks_218_242 b (by omega) high

private theorem gateBlocks_242_254 (b : ℕ) (low : 242 ≤ b) (high : b < 254) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock242
  · exact gateBlock243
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

private theorem gateBlocks_254_266 (b : ℕ) (low : 254 ≤ b) (high : b < 266) : gateBlock b=true := by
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
  · exact gateBlock264
  · exact gateBlock265

private theorem gateBlocks_242_266 (b : ℕ) (low : 242 ≤ b) (high : b < 266) : gateBlock b=true := by
  by_cases bound : b < 254
  · exact gateBlocks_242_254 b low bound
  · exact gateBlocks_254_266 b (by omega) high

private theorem gateBlocks_266_278 (b : ℕ) (low : 266 ≤ b) (high : b < 278) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock266
  · exact gateBlock267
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

private theorem gateBlocks_278_291 (b : ℕ) (low : 278 ≤ b) (high : b < 291) : gateBlock b=true := by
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
  · exact gateBlock288
  · exact gateBlock289
  · exact gateBlock290

private theorem gateBlocks_266_291 (b : ℕ) (low : 266 ≤ b) (high : b < 291) : gateBlock b=true := by
  by_cases bound : b < 278
  · exact gateBlocks_266_278 b low bound
  · exact gateBlocks_278_291 b (by omega) high

private theorem gateBlocks_242_291 (b : ℕ) (low : 242 ≤ b) (high : b < 291) : gateBlock b=true := by
  by_cases bound : b < 266
  · exact gateBlocks_242_266 b low bound
  · exact gateBlocks_266_291 b (by omega) high

private theorem gateBlocks_194_291 (b : ℕ) (low : 194 ≤ b) (high : b < 291) : gateBlock b=true := by
  by_cases bound : b < 242
  · exact gateBlocks_194_242 b low bound
  · exact gateBlocks_242_291 b (by omega) high

private theorem gateBlocks_291_303 (b : ℕ) (low : 291 ≤ b) (high : b < 303) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock291
  · exact gateBlock292
  · exact gateBlock293
  · exact gateBlock294
  · exact gateBlock295
  · exact gateBlock296
  · exact gateBlock297
  · exact gateBlock298
  · exact gateBlock299
  · exact gateBlock300
  · exact gateBlock301
  · exact gateBlock302

private theorem gateBlocks_303_315 (b : ℕ) (low : 303 ≤ b) (high : b < 315) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock303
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
  · exact gateBlock314

private theorem gateBlocks_291_315 (b : ℕ) (low : 291 ≤ b) (high : b < 315) : gateBlock b=true := by
  by_cases bound : b < 303
  · exact gateBlocks_291_303 b low bound
  · exact gateBlocks_303_315 b (by omega) high

private theorem gateBlocks_315_327 (b : ℕ) (low : 315 ≤ b) (high : b < 327) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock315
  · exact gateBlock316
  · exact gateBlock317
  · exact gateBlock318
  · exact gateBlock319
  · exact gateBlock320
  · exact gateBlock321
  · exact gateBlock322
  · exact gateBlock323
  · exact gateBlock324
  · exact gateBlock325
  · exact gateBlock326

private theorem gateBlocks_327_339 (b : ℕ) (low : 327 ≤ b) (high : b < 339) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock327
  · exact gateBlock328
  · exact gateBlock329
  · exact gateBlock330
  · exact gateBlock331
  · exact gateBlock332
  · exact gateBlock333
  · exact gateBlock334
  · exact gateBlock335
  · exact gateBlock336
  · exact gateBlock337
  · exact gateBlock338

private theorem gateBlocks_315_339 (b : ℕ) (low : 315 ≤ b) (high : b < 339) : gateBlock b=true := by
  by_cases bound : b < 327
  · exact gateBlocks_315_327 b low bound
  · exact gateBlocks_327_339 b (by omega) high

private theorem gateBlocks_291_339 (b : ℕ) (low : 291 ≤ b) (high : b < 339) : gateBlock b=true := by
  by_cases bound : b < 315
  · exact gateBlocks_291_315 b low bound
  · exact gateBlocks_315_339 b (by omega) high

private theorem gateBlocks_339_351 (b : ℕ) (low : 339 ≤ b) (high : b < 351) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock339
  · exact gateBlock340
  · exact gateBlock341
  · exact gateBlock342
  · exact gateBlock343
  · exact gateBlock344
  · exact gateBlock345
  · exact gateBlock346
  · exact gateBlock347
  · exact gateBlock348
  · exact gateBlock349
  · exact gateBlock350

private theorem gateBlocks_351_363 (b : ℕ) (low : 351 ≤ b) (high : b < 363) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock351
  · exact gateBlock352
  · exact gateBlock353
  · exact gateBlock354
  · exact gateBlock355
  · exact gateBlock356
  · exact gateBlock357
  · exact gateBlock358
  · exact gateBlock359
  · exact gateBlock360
  · exact gateBlock361
  · exact gateBlock362

private theorem gateBlocks_339_363 (b : ℕ) (low : 339 ≤ b) (high : b < 363) : gateBlock b=true := by
  by_cases bound : b < 351
  · exact gateBlocks_339_351 b low bound
  · exact gateBlocks_351_363 b (by omega) high

private theorem gateBlocks_363_375 (b : ℕ) (low : 363 ≤ b) (high : b < 375) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock363
  · exact gateBlock364
  · exact gateBlock365
  · exact gateBlock366
  · exact gateBlock367
  · exact gateBlock368
  · exact gateBlock369
  · exact gateBlock370
  · exact gateBlock371
  · exact gateBlock372
  · exact gateBlock373
  · exact gateBlock374

private theorem gateBlocks_375_388 (b : ℕ) (low : 375 ≤ b) (high : b < 388) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock375
  · exact gateBlock376
  · exact gateBlock377
  · exact gateBlock378
  · exact gateBlock379
  · exact gateBlock380
  · exact gateBlock381
  · exact gateBlock382
  · exact gateBlock383
  · exact gateBlock384
  · exact gateBlock385
  · exact gateBlock386
  · exact gateBlock387

private theorem gateBlocks_363_388 (b : ℕ) (low : 363 ≤ b) (high : b < 388) : gateBlock b=true := by
  by_cases bound : b < 375
  · exact gateBlocks_363_375 b low bound
  · exact gateBlocks_375_388 b (by omega) high

private theorem gateBlocks_339_388 (b : ℕ) (low : 339 ≤ b) (high : b < 388) : gateBlock b=true := by
  by_cases bound : b < 363
  · exact gateBlocks_339_363 b low bound
  · exact gateBlocks_363_388 b (by omega) high

private theorem gateBlocks_291_388 (b : ℕ) (low : 291 ≤ b) (high : b < 388) : gateBlock b=true := by
  by_cases bound : b < 339
  · exact gateBlocks_291_339 b low bound
  · exact gateBlocks_339_388 b (by omega) high

private theorem gateBlocks_194_388 (b : ℕ) (low : 194 ≤ b) (high : b < 388) : gateBlock b=true := by
  by_cases bound : b < 291
  · exact gateBlocks_194_291 b low bound
  · exact gateBlocks_291_388 b (by omega) high

private theorem gateBlocks_0_388 (b : ℕ) (low : 0 ≤ b) (high : b < 388) : gateBlock b=true := by
  by_cases bound : b < 194
  · exact gateBlocks_0_194 b low bound
  · exact gateBlocks_194_388 b (by omega) high

private theorem gateBlocks_388_400 (b : ℕ) (low : 388 ≤ b) (high : b < 400) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock388
  · exact gateBlock389
  · exact gateBlock390
  · exact gateBlock391
  · exact gateBlock392
  · exact gateBlock393
  · exact gateBlock394
  · exact gateBlock395
  · exact gateBlock396
  · exact gateBlock397
  · exact gateBlock398
  · exact gateBlock399

private theorem gateBlocks_400_412 (b : ℕ) (low : 400 ≤ b) (high : b < 412) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock400
  · exact gateBlock401
  · exact gateBlock402
  · exact gateBlock403
  · exact gateBlock404
  · exact gateBlock405
  · exact gateBlock406
  · exact gateBlock407
  · exact gateBlock408
  · exact gateBlock409
  · exact gateBlock410
  · exact gateBlock411

private theorem gateBlocks_388_412 (b : ℕ) (low : 388 ≤ b) (high : b < 412) : gateBlock b=true := by
  by_cases bound : b < 400
  · exact gateBlocks_388_400 b low bound
  · exact gateBlocks_400_412 b (by omega) high

private theorem gateBlocks_412_424 (b : ℕ) (low : 412 ≤ b) (high : b < 424) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock412
  · exact gateBlock413
  · exact gateBlock414
  · exact gateBlock415
  · exact gateBlock416
  · exact gateBlock417
  · exact gateBlock418
  · exact gateBlock419
  · exact gateBlock420
  · exact gateBlock421
  · exact gateBlock422
  · exact gateBlock423

private theorem gateBlocks_424_436 (b : ℕ) (low : 424 ≤ b) (high : b < 436) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock424
  · exact gateBlock425
  · exact gateBlock426
  · exact gateBlock427
  · exact gateBlock428
  · exact gateBlock429
  · exact gateBlock430
  · exact gateBlock431
  · exact gateBlock432
  · exact gateBlock433
  · exact gateBlock434
  · exact gateBlock435

private theorem gateBlocks_412_436 (b : ℕ) (low : 412 ≤ b) (high : b < 436) : gateBlock b=true := by
  by_cases bound : b < 424
  · exact gateBlocks_412_424 b low bound
  · exact gateBlocks_424_436 b (by omega) high

private theorem gateBlocks_388_436 (b : ℕ) (low : 388 ≤ b) (high : b < 436) : gateBlock b=true := by
  by_cases bound : b < 412
  · exact gateBlocks_388_412 b low bound
  · exact gateBlocks_412_436 b (by omega) high

private theorem gateBlocks_436_448 (b : ℕ) (low : 436 ≤ b) (high : b < 448) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock436
  · exact gateBlock437
  · exact gateBlock438
  · exact gateBlock439
  · exact gateBlock440
  · exact gateBlock441
  · exact gateBlock442
  · exact gateBlock443
  · exact gateBlock444
  · exact gateBlock445
  · exact gateBlock446
  · exact gateBlock447

private theorem gateBlocks_448_460 (b : ℕ) (low : 448 ≤ b) (high : b < 460) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock448
  · exact gateBlock449
  · exact gateBlock450
  · exact gateBlock451
  · exact gateBlock452
  · exact gateBlock453
  · exact gateBlock454
  · exact gateBlock455
  · exact gateBlock456
  · exact gateBlock457
  · exact gateBlock458
  · exact gateBlock459

private theorem gateBlocks_436_460 (b : ℕ) (low : 436 ≤ b) (high : b < 460) : gateBlock b=true := by
  by_cases bound : b < 448
  · exact gateBlocks_436_448 b low bound
  · exact gateBlocks_448_460 b (by omega) high

private theorem gateBlocks_460_472 (b : ℕ) (low : 460 ≤ b) (high : b < 472) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock460
  · exact gateBlock461
  · exact gateBlock462
  · exact gateBlock463
  · exact gateBlock464
  · exact gateBlock465
  · exact gateBlock466
  · exact gateBlock467
  · exact gateBlock468
  · exact gateBlock469
  · exact gateBlock470
  · exact gateBlock471

private theorem gateBlocks_472_485 (b : ℕ) (low : 472 ≤ b) (high : b < 485) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock472
  · exact gateBlock473
  · exact gateBlock474
  · exact gateBlock475
  · exact gateBlock476
  · exact gateBlock477
  · exact gateBlock478
  · exact gateBlock479
  · exact gateBlock480
  · exact gateBlock481
  · exact gateBlock482
  · exact gateBlock483
  · exact gateBlock484

private theorem gateBlocks_460_485 (b : ℕ) (low : 460 ≤ b) (high : b < 485) : gateBlock b=true := by
  by_cases bound : b < 472
  · exact gateBlocks_460_472 b low bound
  · exact gateBlocks_472_485 b (by omega) high

private theorem gateBlocks_436_485 (b : ℕ) (low : 436 ≤ b) (high : b < 485) : gateBlock b=true := by
  by_cases bound : b < 460
  · exact gateBlocks_436_460 b low bound
  · exact gateBlocks_460_485 b (by omega) high

private theorem gateBlocks_388_485 (b : ℕ) (low : 388 ≤ b) (high : b < 485) : gateBlock b=true := by
  by_cases bound : b < 436
  · exact gateBlocks_388_436 b low bound
  · exact gateBlocks_436_485 b (by omega) high

private theorem gateBlocks_485_497 (b : ℕ) (low : 485 ≤ b) (high : b < 497) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock485
  · exact gateBlock486
  · exact gateBlock487
  · exact gateBlock488
  · exact gateBlock489
  · exact gateBlock490
  · exact gateBlock491
  · exact gateBlock492
  · exact gateBlock493
  · exact gateBlock494
  · exact gateBlock495
  · exact gateBlock496

private theorem gateBlocks_497_509 (b : ℕ) (low : 497 ≤ b) (high : b < 509) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock497
  · exact gateBlock498
  · exact gateBlock499
  · exact gateBlock500
  · exact gateBlock501
  · exact gateBlock502
  · exact gateBlock503
  · exact gateBlock504
  · exact gateBlock505
  · exact gateBlock506
  · exact gateBlock507
  · exact gateBlock508

private theorem gateBlocks_485_509 (b : ℕ) (low : 485 ≤ b) (high : b < 509) : gateBlock b=true := by
  by_cases bound : b < 497
  · exact gateBlocks_485_497 b low bound
  · exact gateBlocks_497_509 b (by omega) high

private theorem gateBlocks_509_521 (b : ℕ) (low : 509 ≤ b) (high : b < 521) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock509
  · exact gateBlock510
  · exact gateBlock511
  · exact gateBlock512
  · exact gateBlock513
  · exact gateBlock514
  · exact gateBlock515
  · exact gateBlock516
  · exact gateBlock517
  · exact gateBlock518
  · exact gateBlock519
  · exact gateBlock520

private theorem gateBlocks_521_533 (b : ℕ) (low : 521 ≤ b) (high : b < 533) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock521
  · exact gateBlock522
  · exact gateBlock523
  · exact gateBlock524
  · exact gateBlock525
  · exact gateBlock526
  · exact gateBlock527
  · exact gateBlock528
  · exact gateBlock529
  · exact gateBlock530
  · exact gateBlock531
  · exact gateBlock532

private theorem gateBlocks_509_533 (b : ℕ) (low : 509 ≤ b) (high : b < 533) : gateBlock b=true := by
  by_cases bound : b < 521
  · exact gateBlocks_509_521 b low bound
  · exact gateBlocks_521_533 b (by omega) high

private theorem gateBlocks_485_533 (b : ℕ) (low : 485 ≤ b) (high : b < 533) : gateBlock b=true := by
  by_cases bound : b < 509
  · exact gateBlocks_485_509 b low bound
  · exact gateBlocks_509_533 b (by omega) high

private theorem gateBlocks_533_545 (b : ℕ) (low : 533 ≤ b) (high : b < 545) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock533
  · exact gateBlock534
  · exact gateBlock535
  · exact gateBlock536
  · exact gateBlock537
  · exact gateBlock538
  · exact gateBlock539
  · exact gateBlock540
  · exact gateBlock541
  · exact gateBlock542
  · exact gateBlock543
  · exact gateBlock544

private theorem gateBlocks_545_557 (b : ℕ) (low : 545 ≤ b) (high : b < 557) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock545
  · exact gateBlock546
  · exact gateBlock547
  · exact gateBlock548
  · exact gateBlock549
  · exact gateBlock550
  · exact gateBlock551
  · exact gateBlock552
  · exact gateBlock553
  · exact gateBlock554
  · exact gateBlock555
  · exact gateBlock556

private theorem gateBlocks_533_557 (b : ℕ) (low : 533 ≤ b) (high : b < 557) : gateBlock b=true := by
  by_cases bound : b < 545
  · exact gateBlocks_533_545 b low bound
  · exact gateBlocks_545_557 b (by omega) high

private theorem gateBlocks_557_569 (b : ℕ) (low : 557 ≤ b) (high : b < 569) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock557
  · exact gateBlock558
  · exact gateBlock559
  · exact gateBlock560
  · exact gateBlock561
  · exact gateBlock562
  · exact gateBlock563
  · exact gateBlock564
  · exact gateBlock565
  · exact gateBlock566
  · exact gateBlock567
  · exact gateBlock568

private theorem gateBlocks_569_582 (b : ℕ) (low : 569 ≤ b) (high : b < 582) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock569
  · exact gateBlock570
  · exact gateBlock571
  · exact gateBlock572
  · exact gateBlock573
  · exact gateBlock574
  · exact gateBlock575
  · exact gateBlock576
  · exact gateBlock577
  · exact gateBlock578
  · exact gateBlock579
  · exact gateBlock580
  · exact gateBlock581

private theorem gateBlocks_557_582 (b : ℕ) (low : 557 ≤ b) (high : b < 582) : gateBlock b=true := by
  by_cases bound : b < 569
  · exact gateBlocks_557_569 b low bound
  · exact gateBlocks_569_582 b (by omega) high

private theorem gateBlocks_533_582 (b : ℕ) (low : 533 ≤ b) (high : b < 582) : gateBlock b=true := by
  by_cases bound : b < 557
  · exact gateBlocks_533_557 b low bound
  · exact gateBlocks_557_582 b (by omega) high

private theorem gateBlocks_485_582 (b : ℕ) (low : 485 ≤ b) (high : b < 582) : gateBlock b=true := by
  by_cases bound : b < 533
  · exact gateBlocks_485_533 b low bound
  · exact gateBlocks_533_582 b (by omega) high

private theorem gateBlocks_388_582 (b : ℕ) (low : 388 ≤ b) (high : b < 582) : gateBlock b=true := by
  by_cases bound : b < 485
  · exact gateBlocks_388_485 b low bound
  · exact gateBlocks_485_582 b (by omega) high

private theorem gateBlocks_582_594 (b : ℕ) (low : 582 ≤ b) (high : b < 594) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock582
  · exact gateBlock583
  · exact gateBlock584
  · exact gateBlock585
  · exact gateBlock586
  · exact gateBlock587
  · exact gateBlock588
  · exact gateBlock589
  · exact gateBlock590
  · exact gateBlock591
  · exact gateBlock592
  · exact gateBlock593

private theorem gateBlocks_594_606 (b : ℕ) (low : 594 ≤ b) (high : b < 606) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock594
  · exact gateBlock595
  · exact gateBlock596
  · exact gateBlock597
  · exact gateBlock598
  · exact gateBlock599
  · exact gateBlock600
  · exact gateBlock601
  · exact gateBlock602
  · exact gateBlock603
  · exact gateBlock604
  · exact gateBlock605

private theorem gateBlocks_582_606 (b : ℕ) (low : 582 ≤ b) (high : b < 606) : gateBlock b=true := by
  by_cases bound : b < 594
  · exact gateBlocks_582_594 b low bound
  · exact gateBlocks_594_606 b (by omega) high

private theorem gateBlocks_606_618 (b : ℕ) (low : 606 ≤ b) (high : b < 618) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock606
  · exact gateBlock607
  · exact gateBlock608
  · exact gateBlock609
  · exact gateBlock610
  · exact gateBlock611
  · exact gateBlock612
  · exact gateBlock613
  · exact gateBlock614
  · exact gateBlock615
  · exact gateBlock616
  · exact gateBlock617

private theorem gateBlocks_618_630 (b : ℕ) (low : 618 ≤ b) (high : b < 630) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock618
  · exact gateBlock619
  · exact gateBlock620
  · exact gateBlock621
  · exact gateBlock622
  · exact gateBlock623
  · exact gateBlock624
  · exact gateBlock625
  · exact gateBlock626
  · exact gateBlock627
  · exact gateBlock628
  · exact gateBlock629

private theorem gateBlocks_606_630 (b : ℕ) (low : 606 ≤ b) (high : b < 630) : gateBlock b=true := by
  by_cases bound : b < 618
  · exact gateBlocks_606_618 b low bound
  · exact gateBlocks_618_630 b (by omega) high

private theorem gateBlocks_582_630 (b : ℕ) (low : 582 ≤ b) (high : b < 630) : gateBlock b=true := by
  by_cases bound : b < 606
  · exact gateBlocks_582_606 b low bound
  · exact gateBlocks_606_630 b (by omega) high

private theorem gateBlocks_630_642 (b : ℕ) (low : 630 ≤ b) (high : b < 642) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock630
  · exact gateBlock631
  · exact gateBlock632
  · exact gateBlock633
  · exact gateBlock634
  · exact gateBlock635
  · exact gateBlock636
  · exact gateBlock637
  · exact gateBlock638
  · exact gateBlock639
  · exact gateBlock640
  · exact gateBlock641

private theorem gateBlocks_642_654 (b : ℕ) (low : 642 ≤ b) (high : b < 654) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock642
  · exact gateBlock643
  · exact gateBlock644
  · exact gateBlock645
  · exact gateBlock646
  · exact gateBlock647
  · exact gateBlock648
  · exact gateBlock649
  · exact gateBlock650
  · exact gateBlock651
  · exact gateBlock652
  · exact gateBlock653

private theorem gateBlocks_630_654 (b : ℕ) (low : 630 ≤ b) (high : b < 654) : gateBlock b=true := by
  by_cases bound : b < 642
  · exact gateBlocks_630_642 b low bound
  · exact gateBlocks_642_654 b (by omega) high

private theorem gateBlocks_654_666 (b : ℕ) (low : 654 ≤ b) (high : b < 666) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock654
  · exact gateBlock655
  · exact gateBlock656
  · exact gateBlock657
  · exact gateBlock658
  · exact gateBlock659
  · exact gateBlock660
  · exact gateBlock661
  · exact gateBlock662
  · exact gateBlock663
  · exact gateBlock664
  · exact gateBlock665

private theorem gateBlocks_666_679 (b : ℕ) (low : 666 ≤ b) (high : b < 679) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock666
  · exact gateBlock667
  · exact gateBlock668
  · exact gateBlock669
  · exact gateBlock670
  · exact gateBlock671
  · exact gateBlock672
  · exact gateBlock673
  · exact gateBlock674
  · exact gateBlock675
  · exact gateBlock676
  · exact gateBlock677
  · exact gateBlock678

private theorem gateBlocks_654_679 (b : ℕ) (low : 654 ≤ b) (high : b < 679) : gateBlock b=true := by
  by_cases bound : b < 666
  · exact gateBlocks_654_666 b low bound
  · exact gateBlocks_666_679 b (by omega) high

private theorem gateBlocks_630_679 (b : ℕ) (low : 630 ≤ b) (high : b < 679) : gateBlock b=true := by
  by_cases bound : b < 654
  · exact gateBlocks_630_654 b low bound
  · exact gateBlocks_654_679 b (by omega) high

private theorem gateBlocks_582_679 (b : ℕ) (low : 582 ≤ b) (high : b < 679) : gateBlock b=true := by
  by_cases bound : b < 630
  · exact gateBlocks_582_630 b low bound
  · exact gateBlocks_630_679 b (by omega) high

private theorem gateBlocks_679_691 (b : ℕ) (low : 679 ≤ b) (high : b < 691) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock679
  · exact gateBlock680
  · exact gateBlock681
  · exact gateBlock682
  · exact gateBlock683
  · exact gateBlock684
  · exact gateBlock685
  · exact gateBlock686
  · exact gateBlock687
  · exact gateBlock688
  · exact gateBlock689
  · exact gateBlock690

private theorem gateBlocks_691_703 (b : ℕ) (low : 691 ≤ b) (high : b < 703) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock691
  · exact gateBlock692
  · exact gateBlock693
  · exact gateBlock694
  · exact gateBlock695
  · exact gateBlock696
  · exact gateBlock697
  · exact gateBlock698
  · exact gateBlock699
  · exact gateBlock700
  · exact gateBlock701
  · exact gateBlock702

private theorem gateBlocks_679_703 (b : ℕ) (low : 679 ≤ b) (high : b < 703) : gateBlock b=true := by
  by_cases bound : b < 691
  · exact gateBlocks_679_691 b low bound
  · exact gateBlocks_691_703 b (by omega) high

private theorem gateBlocks_703_715 (b : ℕ) (low : 703 ≤ b) (high : b < 715) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock703
  · exact gateBlock704
  · exact gateBlock705
  · exact gateBlock706
  · exact gateBlock707
  · exact gateBlock708
  · exact gateBlock709
  · exact gateBlock710
  · exact gateBlock711
  · exact gateBlock712
  · exact gateBlock713
  · exact gateBlock714

private theorem gateBlocks_715_727 (b : ℕ) (low : 715 ≤ b) (high : b < 727) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock715
  · exact gateBlock716
  · exact gateBlock717
  · exact gateBlock718
  · exact gateBlock719
  · exact gateBlock720
  · exact gateBlock721
  · exact gateBlock722
  · exact gateBlock723
  · exact gateBlock724
  · exact gateBlock725
  · exact gateBlock726

private theorem gateBlocks_703_727 (b : ℕ) (low : 703 ≤ b) (high : b < 727) : gateBlock b=true := by
  by_cases bound : b < 715
  · exact gateBlocks_703_715 b low bound
  · exact gateBlocks_715_727 b (by omega) high

private theorem gateBlocks_679_727 (b : ℕ) (low : 679 ≤ b) (high : b < 727) : gateBlock b=true := by
  by_cases bound : b < 703
  · exact gateBlocks_679_703 b low bound
  · exact gateBlocks_703_727 b (by omega) high

private theorem gateBlocks_727_739 (b : ℕ) (low : 727 ≤ b) (high : b < 739) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock727
  · exact gateBlock728
  · exact gateBlock729
  · exact gateBlock730
  · exact gateBlock731
  · exact gateBlock732
  · exact gateBlock733
  · exact gateBlock734
  · exact gateBlock735
  · exact gateBlock736
  · exact gateBlock737
  · exact gateBlock738

private theorem gateBlocks_739_751 (b : ℕ) (low : 739 ≤ b) (high : b < 751) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock739
  · exact gateBlock740
  · exact gateBlock741
  · exact gateBlock742
  · exact gateBlock743
  · exact gateBlock744
  · exact gateBlock745
  · exact gateBlock746
  · exact gateBlock747
  · exact gateBlock748
  · exact gateBlock749
  · exact gateBlock750

private theorem gateBlocks_727_751 (b : ℕ) (low : 727 ≤ b) (high : b < 751) : gateBlock b=true := by
  by_cases bound : b < 739
  · exact gateBlocks_727_739 b low bound
  · exact gateBlocks_739_751 b (by omega) high

private theorem gateBlocks_751_763 (b : ℕ) (low : 751 ≤ b) (high : b < 763) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock751
  · exact gateBlock752
  · exact gateBlock753
  · exact gateBlock754
  · exact gateBlock755
  · exact gateBlock756
  · exact gateBlock757
  · exact gateBlock758
  · exact gateBlock759
  · exact gateBlock760
  · exact gateBlock761
  · exact gateBlock762

private theorem gateBlocks_763_776 (b : ℕ) (low : 763 ≤ b) (high : b < 776) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock763
  · exact gateBlock764
  · exact gateBlock765
  · exact gateBlock766
  · exact gateBlock767
  · exact gateBlock768
  · exact gateBlock769
  · exact gateBlock770
  · exact gateBlock771
  · exact gateBlock772
  · exact gateBlock773
  · exact gateBlock774
  · exact gateBlock775

private theorem gateBlocks_751_776 (b : ℕ) (low : 751 ≤ b) (high : b < 776) : gateBlock b=true := by
  by_cases bound : b < 763
  · exact gateBlocks_751_763 b low bound
  · exact gateBlocks_763_776 b (by omega) high

private theorem gateBlocks_727_776 (b : ℕ) (low : 727 ≤ b) (high : b < 776) : gateBlock b=true := by
  by_cases bound : b < 751
  · exact gateBlocks_727_751 b low bound
  · exact gateBlocks_751_776 b (by omega) high

private theorem gateBlocks_679_776 (b : ℕ) (low : 679 ≤ b) (high : b < 776) : gateBlock b=true := by
  by_cases bound : b < 727
  · exact gateBlocks_679_727 b low bound
  · exact gateBlocks_727_776 b (by omega) high

private theorem gateBlocks_582_776 (b : ℕ) (low : 582 ≤ b) (high : b < 776) : gateBlock b=true := by
  by_cases bound : b < 679
  · exact gateBlocks_582_679 b low bound
  · exact gateBlocks_679_776 b (by omega) high

private theorem gateBlocks_388_776 (b : ℕ) (low : 388 ≤ b) (high : b < 776) : gateBlock b=true := by
  by_cases bound : b < 582
  · exact gateBlocks_388_582 b low bound
  · exact gateBlocks_582_776 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 776) : gateBlock b=true := by
  by_cases bound : b < 388
  · exact gateBlocks_0_388 b low bound
  · exact gateBlocks_388_776 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 1552:=hi
  have group:=gateBlocks (i/2) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%2) (List.mem_range.mpr (by omega))
  rw [show 2*(i/2)+i%2=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 90 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 45 2 0 90

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 90 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 90 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=90) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 90 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 45 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
open ToroidalSide90Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 90)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=90 ∧ b*a/90 < width (gateData id).cap 0 0)
  | [],_ => false

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  if s=[10,10,10,10,10,10,10,10,10] then true else canStart s.reverse id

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
  (enum 44 b b (90-b)).map (b::·)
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

private theorem byFirst_13_24 (b : ℕ) (low : 13 ≤ b) (high : b < 24) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_2_24 (b : ℕ) (low : 2 ≤ b) (high : b < 24) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 13
  · exact byFirst_2_13 b low bound
  · exact byFirst_13_24 b (by omega) high

private theorem byFirst_24_35 (b : ℕ) (low : 24 ≤ b) (high : b < 35) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first34

private theorem byFirst_35_46 (b : ℕ) (low : 35 ≤ b) (high : b < 46) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first45

private theorem byFirst_24_46 (b : ℕ) (low : 24 ≤ b) (high : b < 46) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 35
  · exact byFirst_24_35 b low bound
  · exact byFirst_35_46 b (by omega) high

private theorem byFirst_2_46 (b : ℕ) (low : 2 ≤ b) (high : b < 46) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 24
  · exact byFirst_2_24 b low bound
  · exact byFirst_24_46 b (by omega) high

private theorem byFirst_46_57 (b : ℕ) (low : 46 ≤ b) (high : b < 57) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first46
  · exact first47
  · exact first48
  · exact first49
  · exact first50
  · exact first51
  · exact first52
  · exact first53
  · exact first54
  · exact first55
  · exact first56

private theorem byFirst_57_68 (b : ℕ) (low : 57 ≤ b) (high : b < 68) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first57
  · exact first58
  · exact first59
  · exact first60
  · exact first61
  · exact first62
  · exact first63
  · exact first64
  · exact first65
  · exact first66
  · exact first67

private theorem byFirst_46_68 (b : ℕ) (low : 46 ≤ b) (high : b < 68) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 57
  · exact byFirst_46_57 b low bound
  · exact byFirst_57_68 b (by omega) high

private theorem byFirst_68_79 (b : ℕ) (low : 68 ≤ b) (high : b < 79) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first68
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

private theorem byFirst_79_91 (b : ℕ) (low : 79 ≤ b) (high : b < 91) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first79
  · exact first80
  · exact first81
  · exact first82
  · exact first83
  · exact first84
  · exact first85
  · exact first86
  · exact first87
  · exact first88
  · exact first89
  · exact first90

private theorem byFirst_68_91 (b : ℕ) (low : 68 ≤ b) (high : b < 91) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 79
  · exact byFirst_68_79 b low bound
  · exact byFirst_79_91 b (by omega) high

private theorem byFirst_46_91 (b : ℕ) (low : 46 ≤ b) (high : b < 91) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 68
  · exact byFirst_46_68 b low bound
  · exact byFirst_68_91 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 91) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 46
  · exact byFirst_2_46 b low bound
  · exact byFirst_46_91 b (by omega) high

private theorem launch (s : List ℕ) (mem : s∈profiles) : ∃id,rootOK s id=true := by
  unfold profiles at mem
  rw [enum, if_neg (by decide)] at mem
  obtain ⟨b,hb,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨less,ok⟩ := List.mem_filter.mp hb
  have lo : 2 ≤ b := (of_decide_eq_true ok).1
  exact cover_mem (initial b) (origins b) (byFirst b lo (List.mem_range.mp less)) s here

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem afterAnchors : Wins [10,10,10,10,10] [90-37,36,0,0,1] := by
  let i : ℕ := 1282
  have good : i < gateCount ∧ (gateData i).order = [10,10,10,10,10] ∧
      0 < width (gateData i).cap 0 1 := by unfold i; decide +kernel
  obtain ⟨bound,eq,low⟩ := good
  have win := gates_win gateData coeffId gateCount checkedGate i bound 0 0 1 low
  rw [eq] at win
  exact win

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) (ne : s ≠ [10,10,10,10,10,10,10,10,10]) :
    ∃w,w.Perm s ∧ Wins w [90,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  rw [rootOK, if_neg ne] at h
  generalize s.reverse = w at h ⊢
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 90 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=90 ∧
      b*a/90 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide90Irreducible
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
namespace ToroidalSide90Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 90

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

end ToroidalSide90Strong
end

section
namespace ToroidalSide90Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 90 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [90,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[90,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [90,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide90Strong
end

namespace TorAnchor
open Finset

variable {V : Type} [DecidableEq V]

private def links (R : V → V → Prop) [DecidableRel R] (s t : Finset V) :=
  ∑ x∈s, (t.filter (R x)).card

private theorem reverseLinks (R : V → V → Prop) [DecidableRel R]
    (sym : ∀ x y, R x y → R y x) (s t : Finset V) :
    links R s t = links R t s := by
  simp only [links,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  have eq : R x y ↔ R y x := ⟨sym x y,sym y x⟩
  simp only [eq]

/-- Remove all vertices outside the neighborhood of a maximum-degree vertex.
Each removed vertex accounts for at most twice the maximum degree in the sum. -/
private theorem descend (s : Finset V) (R : V → V → Prop) [DecidableRel R]
    (sym : ∀ x y, R x y → R y x) (pos : 0 < links R s s) :
    ∃ x∈s, let t := s.filter (R x)
      t.Nonempty ∧ links R s s + 2*t.card^2 ≤ links R t t + 2*s.card*t.card := by
  have ns : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at pos
    simp [links] at pos
  obtain ⟨x,hx,greatest⟩ := s.exists_max_image (fun x => (s.filter (R x)).card) ns
  let t := s.filter (R x)
  let u := s \ t
  have sub : t ⊆ s := filter_subset _ _
  have apart : Disjoint t u :=
    disjoint_left.mpr fun _ ht hu => (mem_sdiff.mp hu).2 ht
  have together : t∪u=s := by
    ext y
    simp only [u,mem_union,mem_sdiff]
    constructor
    · rintro (h|⟨h,_⟩)
      · exact sub h
      · exact h
    · intro h
      by_cases ht : y∈t
      · exact Or.inl ht
      · exact Or.inr ⟨h,ht⟩
  have separate (w : Finset V) : links R s w = links R t w + links R u w := by
    unfold links
    rw [← sum_union apart,together]
  have us : links R u s ≤ u.card*t.card := by
    calc
      _ ≤ ∑ _∈u, t.card := by
        apply sum_le_sum
        intro y hy
        exact greatest y (mem_sdiff.mp hy).1
      _ = _ := by rw [sum_const,smul_eq_mul]
  have ut : links R u t ≤ u.card*t.card := by
    calc
      _ ≤ ∑ _∈u, t.card := by
        apply sum_le_sum
        intro y _
        exact card_le_card (filter_subset _ _)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have count : s.card = t.card+u.card := by
    rw [← card_union_of_disjoint apart,together]
  have eq : links R s s = links R t t + links R u t + links R u s := by
    rw [separate s,reverseLinks R sym t s,separate t]
  have bound : links R s s + 2*t.card^2 ≤ links R t t + 2*s.card*t.card := by
    nlinarith only [eq,us,ut,congrArg (fun a => a*t.card) count]
  refine ⟨x,hx,?_,bound⟩
  change t.Nonempty
  by_contra h
  have empty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have noEdges : links R t t = 0 := by rw [empty]; simp [links]
  have noVertices : t.card = 0 := by rw [empty,card_empty]
  rw [noEdges,noVertices,Nat.mul_zero] at bound
  omega

private def hasClique (s : Finset V) (R : V → V → Prop) (k : ℕ) :=
  ∃ t : Finset V, t ⊆ s ∧ t.card=k ∧ ∀ x∈t, ∀ y∈t, x≠y → R x y

private theorem addVertex (s : Finset V) (R : V → V → Prop) [DecidableRel R]
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x) (x : V) (hx : x∈s)
    {k : ℕ} (found : hasClique (s.filter (R x)) R k) : hasClique s R (k+1) := by
  obtain ⟨t,ht,ct,complete⟩ := found
  have adj : ∀ y∈t, R x y := fun _ hy => (mem_filter.mp (ht hy)).2
  have fresh : x∉t := fun h => irr x (adj x h)
  refine ⟨insert x t,insert_subset hx (ht.trans (filter_subset _ _)),?_,?_⟩
  · rw [card_insert_of_notMem fresh,ct]
  intro a ha b hb ne
  rcases mem_insert.mp ha with ha|ha
  · subst a
    exact adj b ((mem_insert.mp hb).resolve_left ne.symm)
  rcases mem_insert.mp hb with hb|hb
  · subst b
    exact sym x a (adj a ha)
  exact complete a ha b hb ne

theorem clique {V : Type} [DecidableEq V] (s : Finset V) (R : V → V → Prop)
    [DecidableRel R] (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (dense : 2*s.card^2 < 3*(∑ x∈s, (s.filter (R x)).card)) :
    ∃ t : Finset V, t ⊆ s ∧ t.card=4 ∧ (∀ x∈t, ∀ y∈t, x≠y → R x y) := by
  change 2*s.card^2 < 3*links R s s at dense
  obtain ⟨x,hx,_,first⟩ := descend s R sym (by omega)
  let t := s.filter (R x)
  have triangle : t.card^2 < 2*links R t t := by
    change links R s s + 2*t.card^2 ≤ links R t t + 2*s.card*t.card at first
    zify at dense first ⊢
    nlinarith only [dense,first,sq_nonneg (2*(s.card : ℤ)-3*t.card)]
  obtain ⟨y,hy,_,second⟩ := descend t R sym (by omega)
  let u := t.filter (R y)
  have edge : 0 < links R u u := by
    change links R t t + 2*u.card^2 ≤ links R u u + 2*t.card*u.card at second
    zify at triangle second ⊢
    nlinarith only [triangle,second,sq_nonneg ((t.card : ℤ)-2*u.card)]
  obtain ⟨z,hz,⟨w,hw⟩,_⟩ := descend u R sym edge
  have one : hasClique (u.filter (R z)) R 1 := by
    refine ⟨{w},singleton_subset_iff.mpr hw,card_singleton _,?_⟩
    simp
  exact addVertex s R sym irr x hx
    (addVertex t R sym irr y hy (addVertex u R sym irr z hz one))

end TorAnchor

namespace TorAnchor
open Finset
variable {n : ℕ} [NeZero n]

def good (A : Fin n → Finset (Fin n)) (x y : Fin n × Fin n) : Prop :=
  x.1 ≠ y.1 ∧ ∀ u∈A x.1, ∀ v∈A y.1, u-v=x.2-y.2 → u=x.2

def points (A : Fin n → Finset (Fin n)) (I : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  I.biUnion (fun i => (A i).image (fun x => (i,x)))

private theorem anchorSym (A : Fin n → Finset (Fin n)) (x y : Fin n × Fin n)
    (h : good A x y) : good A y x := by
  refine ⟨h.1.symm,?_⟩
  intro u hu v hv he
  have ev : v=x.2 := h.2 v hv u hu (by rw [← neg_sub,he,neg_sub])
  rw [ev] at he
  exact sub_left_inj.mp he

private theorem pointSum (A : Fin n → Finset (Fin n)) (I : Finset (Fin n))
    (f : Fin n × Fin n → ℕ) :
    (∑ x∈points A I, f x) = ∑ i∈I, ∑ u∈A i, f (i,u) := by
  classical
  have apart : (↑I : Set (Fin n)).PairwiseDisjoint
      (fun i => (A i).image (fun u => (i,u))) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,eq⟩ := mem_image.mp hy
    exact ne (congrArg Prod.fst eq.symm)
  rw [points, Finset.sum_biUnion apart]
  apply sum_congr rfl
  intro i _
  exact sum_image (fun _ _ _ _ eq => congrArg Prod.snd eq)

/-- Of the 100 pairs of marked points, at least 80 have a unique difference. -/
private theorem manyGood (large : 90 ≤ n) (A : Fin n → Finset (Fin n))
    [DecidableRel (good A)] (i j : Fin n) (ne : i ≠ j)
    (si : (A i).card=10) (sj : (A j).card=10)
    (cover : ∀ z : Fin n, ∃ y ∈ A i, y-z ∈ A j) :
    80 ≤ ∑ u∈A i, ((A j).filter (fun v => good A (i,u) (j,v))).card := by
  classical
  let P := A i ×ˢ A j
  let diff (p : Fin n × Fin n) := p.1-p.2
  let fiber (z : Fin n) := P.filter (fun p => diff p=z)
  let U := univ.filter (fun z => (fiber z).card=1)
  let G := P.filter (fun p => good A (i,p.1) (j,p.2))
  have total : (∑ z, (fiber z).card) = 100 := by
    simpa [fiber,P,si,sj] using sum_card_fiberwise_eq_card_filter P univ diff
  have enough : 80 ≤ U.card := by
    have h : 2*n ≤ (∑ z, (fiber z).card) + U.card := by
      dsimp only [U]
      rw [card_filter, ← sum_add_distrib]
      calc
        2*n = ∑ _z : Fin n, (2:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := by
          apply sum_le_sum
          intro z _
          obtain ⟨y,hy,hz⟩ := cover z
          have mem : (y,y-z) ∈ fiber z :=
            mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,by simp [diff]⟩
          have pos : 0 < (fiber z).card := card_pos.mpr ⟨_,mem⟩
          split <;> omega
    omega
  have incl : U ⊆ G.image diff := by
    intro z hz
    obtain ⟨p,hp⟩ := card_eq_one.mp (mem_filter.mp hz).2
    have mem : p ∈ fiber z := by rw [hp]; exact mem_singleton_self _
    obtain ⟨old,eq⟩ := mem_filter.mp mem
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨old,ne,?_⟩,eq⟩
    intro u hu v hv same
    have uv : (u,v) ∈ fiber z :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,same.trans eq⟩
    rw [hp,mem_singleton] at uv
    exact congrArg Prod.fst uv
  have count : 80 ≤ G.card := enough.trans ((card_le_card incl).trans card_image_le)
  simpa only [G,P,card_filter,Finset.sum_product] using count

theorem anchors (large : 90 ≤ n) (A : Fin n → Finset (Fin n)) (I : Finset (Fin n))
    (num : I.card = 8) (size : ∀ i ∈ I, (A i).card=10)
    (cover : ∀ i∈I, ∀ j∈I, i≠j → ∀ z : Fin n, ∃ y ∈ A i, y-z ∈ A j) :
    ∃ t : Finset (Fin n × Fin n), t ⊆ points A I ∧ t.card=4 ∧
      (∀ x∈t, ∀ y∈t, x≠y → good A x y) := by
  classical
  have numPoints : (points A I).card = 80 := by
    calc
      _ = ∑ _x∈points A I, (1:ℕ) := by simp
      _ = ∑ i∈I, ∑ _u∈A i, (1:ℕ) := pointSum A I (fun _ => 1)
      _ = ∑ _i∈I, (10:ℕ) := sum_congr rfl (fun i hi => by simp [size i hi])
      _ = 80 := by simp [num]
  have edges : 4480 ≤ ∑ x∈points A I, ((points A I).filter (good A x)).card := by
    rw [pointSum]
    calc
      4480 = ∑ _i∈I, (560:ℕ) := by simp [num]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        let c (j : Fin n) := ∑ u∈A i, ((A j).filter (fun v => good A (i,u) (j,v))).card
        calc
          560 = ∑ _j∈I.erase i, (80:ℕ) := by simp [card_erase_of_mem hi,num]
          _ ≤ ∑ j∈I.erase i, c j := by
            apply sum_le_sum
            intro j hj
            obtain ⟨ji,mem⟩ := mem_erase.mp hj
            exact manyGood large A i j ji.symm (size i hi) (size j mem)
              (cover i hi j mem ji.symm)
          _ ≤ ∑ j∈I, c j := sum_le_sum_of_subset (erase_subset i I)
          _ = ∑ u∈A i, ∑ j∈I, ((A j).filter (fun v => good A (i,u) (j,v))).card :=
            Finset.sum_comm
          _ = _ := by
            apply sum_congr rfl
            intro u _
            simp only [card_filter]
            exact (pointSum A I (fun y => if good A (i,u) y then 1 else 0)).symm
  apply clique (points A I) (good A) (anchorSym A) (fun x h => h.1 rfl)
  rw [numPoints]
  omega

end TorAnchor

namespace TorAnchor
open Finset ToroidalSmallColumns
variable {n : ℕ} [NeZero n]

theorem align (A : Fin n → Finset (Fin n)) (I : Finset (Fin n))
    (t : Finset (Fin n × Fin n)) (sub : t ⊆ points A I) (num : t.card=4)
    (ok : ∀ x∈t, ∀ y∈t, x≠y → good A x y) :
    ∃ (U : Finset (Fin n)) (v : Fin n → Fin n), U ⊆ I ∧ U.card=4 ∧
      (row A U v 0).card=4 ∧ (∀ y : Fin n, y≠0 → (row A U v y).card ≤ 1) := by
  classical
  let U := t.image Prod.fst
  have count : U.card=4 := by
    change (t.image Prod.fst).card=4
    rw [← num]
    apply card_image_iff.mpr
    intro x hx y hy same
    by_contra ne
    exact (ok x hx y hy ne).1 same
  have selected : ∀ i : Fin n, ∃ z : Fin n, i ∈ U → (i,z) ∈ t := by
    intro i
    by_cases hi : i ∈ U
    · obtain ⟨⟨j,z⟩,hz,eq⟩ := mem_image.mp hi
      change j=i at eq
      subst j
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose a mem using selected
  have marked (i : Fin n) (hi : i ∈ U) : i ∈ I ∧ a i ∈ A i := by
    obtain ⟨j,hj,hit⟩ := mem_biUnion.mp (sub (mem i hi))
    obtain ⟨z,hz,eq⟩ := mem_image.mp hit
    have ej : j=i := congrArg Prod.fst eq
    have ez : z=a i := congrArg Prod.snd eq
    subst j
    subst z
    exact ⟨hj,hz⟩
  let v := fun i => -a i
  have center : row A U v 0 = U := by
    ext i
    simp only [row,mem_filter,v,sub_neg_eq_add,zero_add]
    exact ⟨And.left,fun hi => ⟨hi,(marked i hi).2⟩⟩
  refine ⟨U,v,fun i hi => (marked i hi).1,count,by rw [center,count],?_⟩
  intro y hy
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨iu,left⟩ := mem_filter.mp hi
  obtain ⟨ju,right⟩ := mem_filter.mp hj
  by_contra ne
  have apart : (i,a i) ≠ (j,a j) := fun e => ne (congrArg Prod.fst e)
  have unique := (ok _ (mem i iu) _ (mem j ju) apart).2
  have li : y+a i ∈ A i := by simpa only [v,sub_neg_eq_add] using left
  have lj : y+a j ∈ A j := by simpa only [v,sub_neg_eq_add] using right
  have same : y+a i=a i := unique _ li _ lj (show y+a i-(y+a j)=a i-a j by abel)
  exact hy (add_right_cancel (same.trans (zero_add _).symm))

end TorAnchor

namespace ToroidalSide90Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide90Strong

theorem anchor_hist (l : K → ℕ) (sum : (∑ y,l y)=40) (center : l 0=4)
    (small : ∀ y : K, y≠0 → l y ≤ 1) : hist 4 l = [90-37,36,0,0,1] := by
  have shape (y : K) : l y = 0 ∨ l y = 1 ∨ l y = 4 := by
    by_cases h : y=0
    · exact Or.inr (Or.inr (h ▸ center))
    · have := small y h
      omega
  have unique : level l 4 = {0} := by
    ext y
    simp only [level,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      by_contra ne
      have := small y ne
      omega
    · rintro rfl
      exact center
  have missing (k : ℕ) (hk : k=2 ∨ k=3) : level l k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have atLevel : l y=k := (mem_filter.mp hy).2
    have := shape y
    omega
  have marks : (level l 1).card + 4*(level l 4).card = ∑ y, l y := by
    simp only [level,card_filter]
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rcases shape y with h|h|h <;> simp [h]
  have rows : (level l 0).card + (level l 1).card + (level l 4).card = 90 := by
    have total : (univ : Finset K).card = 90 := by rw [card_univ,Fintype.card_fin]
    simp only [level,card_filter]
    refine Eq.trans ?_ total
    rw [card_eq_sum_ones, ←sum_add_distrib, ←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rcases shape y with h|h|h <;> simp [h]
  rw [unique,card_singleton,sum] at marks
  rw [unique,card_singleton] at rows
  have one : (level l 1).card = 36 := by omega
  have zero : (level l 0).card = 90-37 := by omega
  change [(level l 0).card,(level l 1).card,(level l 2).card,(level l 3).card,
    (level l 4).card] = _
  rw [zero,one,missing 2 (Or.inl rfl),missing 3 (Or.inr rfl),unique,card_singleton,card_empty]

end ToroidalSide90Irreducible


namespace ToroidalSide90Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide90Strong

/-- Start with a quadruple at zero and 36 singleton rows, and follow the certified order on the other five columns. -/
theorem play_anchor (B : K → Finset K) (C : Finset K)
    (cover : ∀ i, (B i).Nonempty → i∈C)
    (meet : ∀ i j, i≠j → (B i).Nonempty → (B j).Nonempty → ∀z:K,hits (B i) (B j) z ≠ 0)
    (xs : List K) (p : xs.Perm C.toList)
    (sizes : xs.map (fun i => (B i).card) = [10,10,10,10,10,10,10,10,10])
    (win : Wins [10,10,10,10,10] [90-37,36,0,0,1]) :
    ∃ v : K→K, Reached (load B v) := by
  classical
  let f := fun i => (B i).card
  change xs.map f = [10,10,10,10,10,10,10,10,10] at sizes
  let I := (xs.take 8).toFinset
  have inc : I ⊆ C := by
    intro i hi
    exact mem_toList.mp (p.mem_iff.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi)))
  have eight : I.card = 8 := by
    have nd := (p.nodup_iff.mpr C.nodup_toList).sublist (List.take_sublist 8 xs)
    have len : xs.length=9 := by
      have eq := congrArg List.length sizes
      rw [List.length_map] at eq
      exact eq
    simp [I,List.toFinset_card_of_nodup nd,len]
  have ten (i : K) (hi : i ∈ I) : (B i).card=10 := by
    have mem : f i ∈ (xs.take 8).map f := List.mem_map_of_mem (List.mem_toFinset.mp hi)
    rw [List.map_take,sizes] at mem
    simpa [f,List.take] using mem
  have live (i : K) (hi : i∈I) : (B i).Nonempty := card_pos.mp (by rw [ten i hi]; decide)
  have all : ∀ i∈I, ∀ j∈I, i≠j → ∀z:K, ∃y∈B i, y-z∈B j := by
    intro i hi j hj ne z
    have pos := Nat.pos_of_ne_zero (meet i j ne (live i hi) (live j hj) z)
    obtain ⟨y,hy⟩ := card_pos.mp pos
    exact ⟨y,mem_filter.mp hy⟩
  obtain ⟨t,inside,num,ok⟩ := TorAnchor.anchors (n:=90) (by decide) B I eight ten all
  obtain ⟨U,v,sub,four,center,small⟩ := TorAnchor.align B I t inside num ok
  let l := fun y => (row B U v y).card
  have total : (∑ y, l y)=40 := by
    rw [show (∑ y,l y)=∑ j∈U,(B j).card from row_sum B U v]
    have c : (∑ j∈U,(B j).card) = U.card*10 := sum_const_nat (fun j hj => ten j (sub hj))
    rw [c,four]
  have history := anchor_hist l total center small
  have upper (y : K) : l y ≤ 4 := by
    by_cases z : y=0
    · subst y; exact center.le
    exact (small y z).trans (by decide)
  let V := C \ U
  have dis : Disjoint U V := disjoint_left.mpr (fun _ hi hv => (mem_sdiff.mp hv).2 hi)
  have joined : U ∪ V = C := by
    ext i
    simp only [V,mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun m => inc (sub m)) And.left,
      fun hi => or_iff_not_imp_left.mpr (fun no => ⟨hi,no⟩)⟩
  have nd : (U.toList++V.toList).Nodup := by
    refine List.nodup_append.mpr ⟨U.nodup_toList,V.nodup_toList,?_⟩
    intro i hi j hj eq
    subst j
    exact disjoint_left.mp dis (mem_toList.mp hi) (mem_toList.mp hj)
  have perm : (U.toList++V.toList).Perm C.toList := by
    apply (List.perm_ext_iff_of_nodup nd C.nodup_toList).mpr
    intro i
    simp only [List.mem_append,mem_toList,← mem_union,joined]
  have head : U.toList.map f = [10,10,10,10] := by
    have e := (List.map_eq_replicate_iff (l:=U.toList) (f:=f) (b:=10)).mpr
      (fun i hi => ten i (sub (mem_toList.mp hi)))
    rw [length_toList,four] at e
    exact e
  have rest : [10,10,10,10,10].Perm (V.toList.map f) := by
    have both := (p.trans perm.symm).map f
    rw [sizes,List.map_append,head] at both
    have regroup : ([10,10,10,10,10,10,10,10,10] : List ℕ).Perm ([10,10,10,10] ++ [10,10,10,10,10]) := by decide
    exact (List.perm_append_left_iff [10,10,10,10]).mp (regroup.symm.trans both)
  have lift : Relation.Comp (fun vals ids => vals=List.map f ids) List.Perm [10,10,10,10,10] V.toList := by
    rw [List.eq_map_comp_perm]
    exact rest
  obtain ⟨cols,eq,ord⟩ := lift
  rw [eq,←history] at win
  obtain ⟨w,done⟩ := follow B cols (ord.nodup_iff.mpr V.nodup_toList) l upper win
  let z := fun i => if i∈U then v i else w i
  have same : load B z = finish B l cols w := by
    funext y
    have vs : cols.toFinset=V := by
      ext i
      rw [List.mem_toFinset,ord.mem_iff,mem_toList]
    have split : row B univ z y = row B U v y ∪ row B V w y := by
      ext i
      simp only [row,mem_union,mem_filter,mem_univ,true_and,z]
      by_cases hi : i∈U
      · have no : i∉V := fun m => disjoint_left.mp dis hi m
        simp [hi,no]
      · have ins : y-w i ∈ B i → i∈V := fun h => mem_sdiff.mpr ⟨cover i ⟨_,h⟩,hi⟩
        simp only [hi,if_false,false_and,false_or]
        exact ⟨fun h => ⟨ins h,h⟩,And.right⟩
    have apart : Disjoint (row B U v y) (row B V w y) :=
      dis.mono (filter_subset _ _) (filter_subset _ _)
    unfold load finish
    rw [split,card_union_of_disjoint apart,vs]
  exact ⟨z,by rw [same]; exact done⟩

end ToroidalSide90Irreducible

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
namespace ToroidalSide90Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide90Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→90 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 90 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,s ≠ [10,10,10,10,10,10,10,10,10] → ∃w,w.Perm s ∧ Wins w [90,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=90)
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
  change c.sum=90 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 90 ≤ x*y) := by
    rw [eq]
    apply sizes_pairwise _ _ (p.nodup_iff.mpr C.nodup_toList)
    intro i hi j hj ne
    have h : (∑ _z:K, 1) ≤ ∑ z:K,hits (B i) (B j) z :=
      sum_le_sum (fun z _ => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (separated i j ne (on i hi) (on j hj) z)))
    rw [sum_hits] at h
    simpa [f,K] using h
  have mem := listed s (order.sum_eq.trans data.1) (fun x h=> data.2 _ (order.mem_iff.mp h)) sorted large
  by_cases same : s = [10,10,10,10,10,10,10,10,10]
  · exact play_anchor B C cover separated xs p (eq.symm.trans same) afterAnchors
  obtain ⟨w,ord,win⟩:=winner s mem same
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=90)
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

end ToroidalSide90Irreducible
end

section
namespace ToroidalSide90Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide90Strong
theorem shape90 (A : K→Finset K) (mass : (∑i,(A i).card)=90)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide90Irreducible
end
end ToroidalR8Vertical90

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  ToroidalR8Vertical90.ToroidalSide90Irreducible.shape90
