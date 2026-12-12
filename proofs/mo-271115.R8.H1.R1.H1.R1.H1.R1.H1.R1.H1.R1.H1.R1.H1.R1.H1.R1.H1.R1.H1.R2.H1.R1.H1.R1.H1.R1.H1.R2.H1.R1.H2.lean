import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-! Rotate columns of a 72 by 72 board to meet the bounds for rows of size two to four.
The last columns may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical72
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
namespace ToroidalSide72Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (72*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 72+15 ∧ 3*(3*t+4*q) ≤ 72+8 ∧ 3*p+2*(3*t+4*q) ≤ 72+1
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

end ToroidalSide72Strong
end

section
namespace ToroidalSide72Irreducible
open ToroidalSide72Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 64 then 1 else if word < 18014398509481984 then 9 else 54

def width (word t q : ℕ) : ℕ :=
  if t < 9 ∧ t+9*q < spanCells word then (word >>> (6*(t+9*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=72-r-2*p-3*t-4*q
  [72-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=72-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 72 ∧ (q=0 ∨ bound < 72*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 72*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 72*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((72*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(72*(e:ℤ)-a*x)+(b:ℤ)*(72*f-a*y)+(c:ℤ)*(72*g-a*p)+(d:ℤ)*(72*k-a*t)+(u:ℤ)*(72*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=72-(a+rest.sum)-2*p-3*t-4*q
  let x:=72-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 72 ∧ (q=0 ∨ bound < 72*u) := of_decide_eq_true ok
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
  have sc : 72*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((72*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 72*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 72*(d*k) := of_decide_eq_true high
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

def cellsOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) : Bool :=
  (List.range (spanCells word)).all (fun l =>
    (List.range (width word (l%9) (l/9))).all (fun p => test p (l%9) (l/9)))

private theorem cellOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) (ok : cellsOK word test=true)
    (p t q : ℕ) (fits : p < width word t q) : test p t q=true := by
  have ht : t < 9 ∧ t+9*q < spanCells word := by
    by_contra h
    simp only [width,if_neg h] at fits
    omega
  have all:=List.all_eq_true.mp ok (t+9*q) (List.mem_range.mpr ht.2)
  have rem : (t+9*q)%9=t := by omega
  have div : (t+9*q)/9=q := by omega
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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (9*(p+25*(t+9*q))))%512)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (9*(p+25*(t+9*q))))%512)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide72Irreducible

end

section
namespace ToroidalSide72Irreducible
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,1,2,0),(1,2,1,0),(1,1,1,8),(1,1,1,9),(1,1,1,5),(1,1,1,7),(1,1,1,10),(1,1,1,6),(1,2,2,0),(1,1,1,11),(1,2,3,0),(1,1,1,12),(1,1,1,4),(1,2,1,8),(1,2,1,9),(1,2,1,10),(1,1,1,13),(1,1,6,0),(1,2,1,7),(1,2,1,6),(1,2,1,5),(1,1,2,9),(1,2,1,11),(1,1,5,0),(1,1,2,8),(1,1,1,14),(1,1,1,15),(1,2,2,8),(1,1,2,7),(1,3,2,0),(1,1,2,10),(1,1,2,6),(1,2,0,0),(1,3,2,8),(1,1,1,16),(1,2,1,12),(1,2,3,9),(1,2,2,9),(1,2,2,7),(1,3,2,7),(1,2,3,10),(1,2,3,8),(1,3,2,10),(1,2,2,6),(1,2,1,4),(1,1,2,5),(1,2,2,10),(1,3,2,11),(1,2,3,5),(1,3,2,5),(1,1,1,18),(1,3,2,9),(1,3,2,12),(1,3,2,6),(1,2,2,5),(1,2,5,0),(1,1,2,11),(1,2,1,13),(1,2,2,12),(1,2,3,11),(1,3,3,6),(1,1,4,0),(1,2,4,0),(1,2,6,0),(1,1,2,12),(1,2,1,14),(1,1,1,19),(1,2,3,12),(1,1,1,17),(1,1,0,7),(1,3,2,14),(1,1,0,4),(2,3,0,0),(11,16,39,0),(2,1,9,0),(12,1,48,0),(4,10,18,0),(3,6,12,0),(16,24,60,0),(8,16,31,0),(93,124,260,0),(72,108,216,0),(51,87,210,0),(18,1,45,0),(94,137,264,0),(24,32,72,0),(328,396,1,0),(840,1118,849,0),(21299,29677,59,202489),(26137,37229,14101,242373),(14691,22951,21122,139595),(24367,31329,59,232402),(4416,5704,46,52625),(2208,46,3496,26313),(14,16,1,0),(24,30,1,0),(10,14,30,0),(12,12,36,0),(36,48,1,0),(36,47,93,0),(13,19,39,0),(10,15,24,0),(480,660,60,3961),(600,600,1800,5281),(18,24,1,0),(44,63,108,0),(19,27,43,0),(1200,1800,60,10201),(72,96,120,0),(1800,2400,60,15241),(1980,2700,2880,16741),(1860,2340,3540,15841),(41,56,80,0),(1800,2400,60,15361),(1920,2880,1860,16501),(1080,1620,2100,9481),(1620,2340,3240,14221),(480,576,48,4993),(384,384,1152,4129),(768,960,48,8065),(672,816,1632,7201),(66,102,68,0),(1680,1860,60,14401),(1320,1740,60,11581),(384,576,48,4177),(768,1056,1440,8257),(416,572,904,0),(200,297,548,0),(14884,22326,61,114071),(20313,29890,40626,159028),(360,504,720,0),(578,857,1149,0),(216,360,360,0),(9150,11773,61,69785),(11590,15982,20252,89915),(7442,11163,14884,59049),(13176,19764,26596,104677),(924,1368,1244,0),(11468,17934,61,95283),(6000,9300,50,57751),(129,189,177,0),(6200,7688,62,42161),(100,145,143,0),(322,449,610,0),(11532,15376,62,81841),(4030,5208,62,27901),(17,25,49,0),(32,40,56,0),(74,109,146,0),(28,50,46,0),(18,26,50,0),(18,26,42,0),(72,107,143,0),(32,56,56,0),(1575,2142,3024,10081),(378,567,882,2521),(10,16,1,0),(41,63,39,0),(83,184,43,0),(24,36,1,0),(50,73,14,0),(215,490,125,0),(380,900,176,0),(407,509,264,0),(166,266,97,0),(843,2325,699,0),(13456,21866,58,164431),(5104,7540,58,60089),(3828,6960,406,45879),(1,2,2,13),(506,691,649,0),(1382,1968,668,0),(1296,3332,916,0),(393,1305,655,0),(216,1080,360,0),(27848,41772,59,306801),(20178,26491,59,210926),(14868,22833,9558,158770),(18172,33630,16815,199421),(5192,59,14160,61361),(16,24,36,0),(107,148,59,0),(61,80,43,0),(96,236,58,0),(91,200,63,0),(8,30,15,0),(41,156,79,0),(2400,3300,60,23581),(540,660,60,5041),(1320,1500,60,11821),(2520,3600,1140,24061),(4320,7560,2520,42481),(1,2,2,11),(4440,10980,3540,45961),(1620,5640,1080,16561),(1860,1560,3840,18661),(1,3,2,15),(797,1131,579,0),(696,780,464,0),(719,1231,730,0),(366,1050,549,0),(487,2154,768,0),(29768,37210,61,257665),(21411,28792,17690,183855),(12322,14213,3050,97967),(76494,118462,42944,662949),(81862,152561,63257,728707),(55205,151036,42517,507948),(12700,19500,50,136401),(1,3,2,13),(5460,16770,39,83711),(711,749,319,0),(87,123,66,0),(208,355,180,0),(124,364,182,0),(241,1043,403,0),(216,864,288,0),(8928,13268,18786,74091),(13392,18042,8804,101061),(27900,46872,17856,217621),(21142,52948,21266,179181),(6386,19158,11594,56731),(1302,7130,2418,11471),(3692,4888,52,33541),(9464,12168,52,83981),(11440,19292,13104,109201),(3796,8476,3588,37441),(2688,8442,2688,33641),(2016,42,8652,25861),(1,1,1,20),(112,132,91,0),(22,52,27,0),(53,224,94,0),(24,111,37,0),(9702,11466,5292,62497),(5544,7497,4221,36793),(7497,13671,5733,52291),(3465,9135,5670,27091),(1,3,3,9),(2268,2916,54,17821),(2268,2592,54,16903),(1890,2484,2484,14635),(1458,3726,1458,12583),(1944,6858,6426,19207),(180,675,270,1918),(90,45,360,973),(135,540,540,1513),(144,504,36,1909),(216,36,1512,2971),(72,83,62,0),(126,176,81,0),(41,171,57,0),(54,216,72,0),(27,129,33,0),(15,127,40,0),(9728,11008,6144,53761),(1856,2816,1280,10881),(2304,5376,3584,15681),(1984,8960,3136,14017),(4312,5096,4704,27777),(1344,1960,1624,9129),(1232,7840,4480,11185),(336,1008,336,2913),(384,2736,1824,4321),(160,600,480,1705),(160,40,880,1697),(40,320,280,497),(96,32,1344,1321),(423,465,276,0),(337,972,324,0),(139,1035,345,0),(132,882,294,0),(71825,88725,46475,345801),(30550,61100,35815,170626),(28015,108485,40170,166986),(27495,93275,37310,163801),(5265,65,18265,36450),(39672,47038,43036,215587),(27956,44196,32480,162401),(1,2,3,7),(25520,61364,45646,166867),(2610,17516,18734,26020),(12876,75168,37584,99877),(928,58,15892,15877),(9690,12240,51,60691),(1785,2958,1479,11782),(5661,25857,19125,46054),(10251,43299,28866,83182),(408,9945,1989,4642),(3256,44,13288,26503),(3256,3256,12980,25887),(880,5940,5940,9241),(2948,44,12364,24662),(1110,3404,37,10123),(185,37,1850,1821),(111,1110,1332,1303),(5,60,20,0),(11,75,25,0),(26,152,51,0),(4224,4224,2046,16501),(1782,4422,2310,8779),(1,2,3,6),(66,1848,924,991),(4200,5280,5160,19321),(1800,9600,3720,10801),(2280,11280,5640,14641),(60,60,660,637),(180,2640,2520,2461),(1944,2430,1944,9613),(54,648,432,595),(1944,6480,4806,12475),(54,1620,270,541),(918,7614,2538,6697),(768,1152,48,4417),(1200,2400,48,7057),(336,48,1104,2125),(48,672,240,397),(144,864,864,1153),(528,2592,2592,4129),(624,48,2016,3955),(528,4512,2256,3985),(252,42,1848,1813),(252,252,1806,1771),(420,1806,3822,3403),(42,42,378,349),(161,831,277,0),(146,693,231,0),(131,771,257,0),(136,636,212,0),(5963,35778,17889,29816),(5293,34438,17219,29146),(1984,62,12772,12741),(558,6634,5518,4961),(7752,43947,12711,36196),(6897,43092,14364,36196),(4108,26208,13104,22101),(43,180,60,0),(1,27,4,0),(37,168,56,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x1c930000000020a30e00000024b34f44000828c39049400828c3904945892cd3d14d55d9,0x0,0⟩,
  ⟨[2],0x1,0x0,0⟩,
  ⟨[3],0x11,0x0,0⟩,
  ⟨[4],0x418828c390494,0xaa54ea4000000000000000000000000000000000000000000000030180c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x841880000000c51c92c000210620a35000314724b3914c51c92cd3d2516,0x151190000000000000000000000000000000000000000000000007c3e190c80000000000000000000000000000000000000000000582c16030180c000000000000000000000000000000000000000b0582c16030180c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a14f178000000000000000000000000000000000000000000000cc6633178bc00000000000000000000000000000000000000000b0582c16030180c0000000000000000000000000000000000000e248582c16030180c06000000000000000000000000000000001c06030180c06030180c06030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029d4d000000000000000000000000000000000000000000000000cc66320700000000000000000000000000000000000000000001c0e07038178bc000000000000000000000000000000000000000e070381c2f030180c00000000000000000000000000000000001c0e070380c06030180c06000000000000000000000000000070381c0e070180c06030180c06030000000000000000000001c0e070381c0e030180c06030180c06030180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005329632000000000000000000000000000000000000000000000170b85c2f07000000000000000000000000000000000000000002e170b85c0e070380000000000000000000000000000000000001c0e070381c0e070180c00000000000000000000000000000000381c0e070381c0e030180c0600000000000000000000000000e070381c0e070381c06030180c06030000000000000000000381c0e070381c0e070380c06030180c06030180000000000000070381c0e070381c0e070180c06030180c06030180c0000000000000000000000000000000000000000000014aa4d228e020000000000000000000000000000000000000000006030180c06000000000000000000000000000000000000000000c06030180c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x431800000000841c90000000c520b34000210728c39000218828c3d14841892cd411515,0xa30000000000000000000000000000000000000000000000000145a250c00000000000000000000000000000000000000000008c46230381c0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142a0800000000000000000000000000000000000000000000002813f9f4f400000000000000000000000000000000000000009e0a45229048240e0000000000000000000000000000000000013b0a05028140481c0e07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027539108000000000000000000000000000000000000000000004e26e371088400000000000000000000000000000000000000150a8542a15048241200000000000000000000000000000004d82a150a8542a15048241209000000000000000000000000000030180c140a0502814048241209038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026b34000000000000000000000000000000000000000000000004ce643e10800000000000000000000000000000000000000002d168b45a2d108840000000000000000000000000000000004c42a150a8542a15048241200000000000000000000000000000030180c06030180c21048241209000000000000000000000000006030180c06030181209048241209048000000000000000000000c06030180c0603024120904824120904824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002612f00000000000000000000000000000000000000000012e1b8dc6e2d030000000000000000000000000000000000000002c160b0582c21030180000000000000000000000000000000000582c160b0582c06030180c00000000000000000000000000000030180c06030180c06030181209000000000000000000000025a06030180c06030180c06030241209048000000000000000001240c06030180c06030180c06048241209048240000000000000000180c06030180c06030180c09048241209048241200000000000000000000000000000000000000000000000964ae540200000000000000000000000000000000000000000001f0f87c3e020000000000000000000000000000000000000000c06030180c06000000000000000000000000000000000000000000006030180c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x21000000000431470000000841892c00010c624b34f00110728c3904831482cd3d14d3,0x94ca00000000000000000000000000000000000000000000000127028140a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009300000000000000000000000000000000000000000000000001259248c0000000000000000000000000000000000000000000006a350201008000000000000000000000000000000000000000003c1e0f020100804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122158000000000000000000000000000000000000000000000024320158ac00000000000000000000000000000000000000000008c46230381c0e0000000000000000000000000000000000011f0783c1e0f0381c0e04000000000000000000000000000000023c0f0783c1e0f0381c080402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d00000000000000000000000000000000000000000000000002391b0f00000000000000000000000000000000000000000008d0a453190f07800000000000000000000000000000000000230140a05028140481c0e000000000000000000000000000000045c28140a05028140381c0e0700000000000000000000000000004824120904824121e0381c0e07038000000000000000000000009048241209048240e070381c0e070381c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011600000000000000000000000000000000000000000000000456282d108000000000000000000000000000000000000000113148a45221108780000000000000000000000000000000004482a150a8542a21048241200000000000000000000000000000030180c150a8542a09048241209000000000000000000000000006030181209048241209048241207038000000000000000000000c06030241209048241209048240e070381c0000000000000000180c060482412090482412090481c0e070381c0e000000000000000000000000000000000000000000000000044620020000000000000000000000000000000000000000000008787c3e020000000000000000000000000000000000000000006030180c06000000000000000000000000000000000000008700c06030180c0600000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x10c00000000021060000000431472400000841ca30e0000c624b34f44214828d3d14d5,0x43400000000000000000000000000000000000000000000000000582c1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008642c000000000000000000000000000000000000000000000010a028201000000000000000000000000000000000000000000006231040201008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000109130980000000000000000000000000000000000000000000021035020100a00000000000000000000000000000000000000000b0582c020140a05000000000000000000000000000000000000080402010028140a050280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001070d00000000000000000000000000000000000000000000000046230d06800000000000000000000000000000000000000000e8743a1d038100800000000000000000000000000000000020c0f0783c1e0f020100804000000000000000000000000000004141e0f0783c1e0f0201008040200000000000000000000000000381c0e070381c200402010080402014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002082b0f00000000000000000000000000000000000000000008188c46280f07800000000000000000000000000000000000204140a050281e0381c0e000000000000000000000000000000040428140a050281e0381c0e070000000000000000000000000000482412090783c1e070381c0e070200000000000000000000000090482412070381c0e070381c0e04020100000000000000000001209048240e070381c0e070381c080402010080000000000000000000000000000000000000000000000000002000c0000000000000000000000000000000000000000000007fbf9fa020000000000000000000000000000000000000000006030180c0602000000000000000000000000000000000000003f006030180c06000000000000000000000000000000000000007d80c06030180c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x800000000010c50000000021062000000431882cd00008520a30e40110724c390494,0x703800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e80000000000000000000000000000000000000000000000000058341a000000000000000000000000000000000000000000000f9068341a0d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c3dc00000000000000000000000000000000000000000000000f6040201000000000000000000000000000000000000000000006c31040201008000000000000000000000000000000000000000d86c3604020100b0580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000000000000000000000000000000f5150a80000000000000000000000000000000000000000003d0582c020140a00000000000000000000000000000000000000080402010028140a0500000000000000000000000000000001e610080402010028140a05028000000000000000000000000003c9e211088442205028140a050402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00d0000000000000000000000000000000000000000000003bc6a1d0d06800000000000000000000000000000000000000ee0783c1e0f02010080000000000000000000000000000000001da0f0783c1e1a020100804000000000000000000000000000003b01e0f0783c1e1a0201008040200000000000000000000000000381c0e070391c20040201008040281400000000000000000000070381c0e07020100804020100805028140a0000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000003add4020100000000000000000000000000000000000000000e90f87c3e020100800000000000000000000000000000000000006030180c06020000000000000000000000000000000000007400c06030180c06000000000000000000000000000000000000000000000030180c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x400000000000840000000010c51c000000210724c0000841892ce40110624b350494,0x1ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c36000000000000000000000000000000000000000000000000d86c381c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800000000000000000000000000000000000000000000000000582c16000000000000000000000000000000000000000000000e50582c1a0d000000000000000000000000000000000000000009048058341a0d0680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8f4000000000000000000000000000000000000000000000003102820100000000000000000000000000000000000000000390623d04020100800000000000000000000000000000000000071860301804020100805800000000000000000000000000001c4e10c060300804020100b0582c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00b800000000000000000000000000000000000000000000001be2a0b85c0000000000000000000000000000000000000000003785827020100a000000000000000000000000000000000000dd080402010020140a0500000000000000000000000000000001b810080402017028140a050280000000000000000000000000391db611088442205028140a05028200000000000000000000007020100804020102205028140a0504020100000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000369b20a0100000000000000000000000000000000000000000006c07c3e0201008000000000000000000000000000000000001ae030180c06020000000000000000000000000000000000000035806030180c06000000000000000000000000000000000000006a80c06030180c0600000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x30000000000841800000010c51ca00004314828d3c00c520a34f452,0x118683400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048240000000000000000000000000000000000000000000000009048241b0000000000000000000000000000000000000000000d409048361b0d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011400000000000000000000000000000000000000000000000000402c16000000000000000000000000000000000000000000000d30582c160b00000000000000000000000000000000000000000783c0582c160d068000000000000000000000000000000000690944a0b0582c1a0d06834000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000002c10080000000000000000000000000000000000000000000001a230028140a000000000000000000000000000000000000006804422110281410080000000000000000000000000000000000cf088442211028201008040000000000000000000000000003399a110884422050402010080402000000000000000000000000201198180c06030080402010080402c160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001960c010000000000000000000000000000000000000000000003283e0a0100800000000000000000000000000000000000000030180c06020000000000000000000000000000000000000000192030180c06020000000000000000000000000000000000006431c06030180c06000000000000000000000000000000000000000000002010180c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0x314000000008418800000210624b3800841c930e412,0x7048240000000000000000000000000000000000000000000000e0904824230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000341a00000000000000000000000000000000000000000000000068341a120000000000000000000000000000000000000000000c606834241209000000000000000000000000000000000000000860d0684824120906c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006291400000000000000000000000000000000000000000000000c40402010000000000000000000000000000000000000000000186c204020100b00000000000000000000000000000000000060860301804020160b0580000000000000000000000000000000c00c06030080402c160b0582c0000000000000000000000002fd7cbd128944a080582c160b058341a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc01000000000000000000000000000000000000000000000001760a0100800000000000000000000000000000000000000005d2e43e020000000000000000000000000000000000000000000030180c0602000000000000000000000000000000000000002e16e030180c060200000000000000000000000000000000000000ad806030180c06000000000000000000000000000000000000000000000000080c0600000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0x10c00000000431470000010c520a3000841882cd3d0,0x3400000000000000000000000000000000000000000000000000684422000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000048361b0000000000000000000000000000000000000000000000906c361b0d80000000000000000000000000000000000000000120d86c361b0e0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d400000000000000000000000000000000000000000000000000402c160000000000000000000000000000000000000000000003c0582c160b000000000000000000000000000000000000002d04a250582c160d068000000000000000000000000000000000598944a0b0582c1a0d0683400000000000000000000000000000b2588ec760b058341a0d0683424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0010000000000000000000000000000000000000000000000015e0a010080000000000000000000000000000000000000000002b83e030000000000000000000000000000000000000000000000180c0602000000000000000000000000000000000000000015a030180c0602000000000000000000000000000000000000002b006030180c06000000000000000000000000000000000000000000002030180c0600000000000000000000000000000000000000000000000000000600000000000000000000,0⟩,
  ⟨[14],0x21060000000841892c004314724c391,0x381c00000000000000000000000000000000000000000000000070381c1200000000000000000000000000000000000000000000e07038241209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c1a00000000000000000000000000000000000000000000000058341a0d0000000000000000000000000000000000000000000ab068341a0d090000000000000000000000000000000000002a8760d068341a1209048000000000000000000000000000000054aa0860d06834241209048360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000001f010080000000000000000000000000000000000000000000014e0a0000000000000000000000000000000000000000000000000c06020000000000000000000000000000000000000000000000180c0602000000000000000000000000000000000000000014c030180c06000000000000000000000000000000000000000029406030180c06000000000000000000000000000000000000000000000000180c0600000000000000000000,0⟩,
  ⟨[15],0x210620a30e,0x1008000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000148030000000000000000000000000000000000000000000000000c06020000000000000000000000000000000000000000000000180c06000000000000000000000000000000000000000000000030180c06000000000000000000000000000000000000000000006030180c0600000000000000000000,0⟩,
  ⟨[16],0x10620a30e,0xa0000000000000000000000000000000000000000000000000146030000000000000000000000000000000000000000000000000c06020000000000000000000000000000000000000000000000180c06000000000000000000000000000000000000000000000a20180c06000000000000000000000000000000000000000000142030180c0600000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0xc51c92cd,0xa0000000000000000000000000000000000000000000000000006030000000000000000000000000000000000000000000000000c06000000000000000000000000000000000000000000000000180c06000000000000000000000000000000000000000000000030180c0600000000000000000000,0⟩,
  ⟨[18],0x51c92cd,0xa0000000000000000000000000000000000000000000000000140030000000000000000000000000000000000000000000000000c06000000000000000000000000000000000000000000000004f80c060000000000000000000000000000000000000000000009e0180c0600000000000000000000,0⟩,
  ⟨[19],0xa,0x600000000000000000000,0⟩,
  ⟨[20],0xa,0x600000000000000000000,0⟩,
  ⟨[21],0xa,0x600000000000000000000,0⟩,
  ⟨[22],0x9,0x0,0⟩,
  ⟨[23],0x9,0x0,0⟩,
  ⟨[24],0x9,0x0,0⟩,
  ⟨[25],0x1,0x0,0⟩,
  ⟨[26],0x1,0x0,0⟩,
  ⟨[27],0x1,0x0,0⟩,
  ⟨[28],0x1,0x0,0⟩,
  ⟨[29],0x1,0x0,0⟩,
  ⟨[30],0x1,0x0,0⟩,
  ⟨[31],0x1,0x0,0⟩,
  ⟨[32],0x1,0x0,0⟩]
def gateData2 : Array RowGate := #[
  ⟨[33],0x1,0x0,0⟩,
  ⟨[34],0x1,0x0,0⟩,
  ⟨[35],0x1,0x0,0⟩,
  ⟨[36],0x1,0x0,0⟩,
  ⟨[72],0x1,0x0,0⟩,
  ⟨[9,8],0x400000000031470000000c51c92c000214728c38f,0x28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac340400000000000000000000000000000000000000000000015874080402000000000000000000000000000000000000000000f078100804020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140780e000000000000000000000000000000000000000000000281401c0e07000000000000000000000000000000000000000013a1d0381c0e07038000000000000000000000000000000000002701e0f0381c0e070381000000000000000000000000000000000483c0e070381c0e0702010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000001360a00000000000000000000000000000000000000000000000028140200000000000000000000000000000000000000000009a05028000000000000000000000000000000000000000000001320a000000000000000000000000000000000000000000000002600000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[9,9],0x110600000008418828000110624b34e,0x1a000000000000000000000000000000000000000000000000ac34040200000000000000000000000000000000000000000000783c0804020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a03c00000000000000000000000000000000000000000000000140780e070000000000000000000000000000000000000000000281401c0e070380000000000000000000000000000000000000028140381c0e070381c0000000000000000000000000000000000241e070381c0e0703810080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000009701000000000000000000000000000000000000000000000000140a0000000000000000000000000000000000000000000004b0281400000000000000000000000000000000000000000000095050000000000000000000000000000000000000000000000012800000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[10,8],0x21060000000841882c000210724b34e,0x4c17000000000000000000000000000000000000000000000000982e05028000000000000000000000000000000000000000000080400a05028140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000740e000000000000000000000000000000000000000000000000e81c0e0400000000000000000000000000000000000000000001d0381c0804020000000000000000000000000000000000000001e0f03810080402010000000000000000000000000000000049a480e07020100804020100a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000028140a000000000000000000000000000000000000000000000488280000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,9],0xc50000000431472800010c620a30d,0x4c17028000000000000000000000000000000000000000000000400a05028140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003400000000000000000000000000000000000000000000000000740e070000000000000000000000000000000000000000000000e81c0e0402000000000000000000000000000000000000000000f0381c08040201000000000000000000000000000000000023c1e0703810080402010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000140a000000000000000000000000000000000000000000000000281400000000000000000000000000000000000000000000000470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[10,10],0x440000000021072400000841ca2ce,0xb8000000000000000000000000000000000000000000000002005028140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a07000000000000000000000000000000000000000000000000780e0702000000000000000000000000000000000000000001d0f01c0e04020100000000000000000000000000000000000001e070381c080402010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000140a000000000000000000000000000000000000000000000050080400000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[11,7],0x210600000008418828000110624a2cd,0x6020000000000000000000000000000000000000000000000000c040080400000000000000000000000000000000000000000004682010080402c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c0800000000000000000000000000000000000000000000000138100804000000000000000000000000000000000000000000027020100805028000000000000000000000000000000000000002010020100a05028140000000000000000000000000000000002302204020140a0502814100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000140a000000000000000000000000000000000000000000000458280600000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[11,8],0x10c50000000431472400010c51c92cd,0x2a000000000000000000000000000000000000000000000000005420040000000000000000000000000000000000000000000000441008040200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e00000000000000000000000000000000000000000000000000680804000000000000000000000000000000000000000000000138100804028000000000000000000000000000000000000000010020100805028140000000000000000000000000000000000002010020100a05028140a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000014020000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[11,9],0x840000000431472400000c520a30d,0x2a100000000000000000000000000000000000000000000000002208040200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003400000000000000000000000000000000000000000000000002283404000000000000000000000000000000000000000000000448680804020000000000000000000000000000000000000000088080100804028140000000000000000000000000000000000010e10020100805028140a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043008000000000000000000000000000000000000000000000000a01000000000000000000000000000000000000000000000214140a000000000000000000000000000000000000000000000420280600000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,10],0x300000000210620000008418928c,0x11040200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a1a0000000000000000000000000000000000000000000000020c3404020000000000000000000000000000000000000000000138680804020140000000000000000000000000000000000000010020100804028140a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008040000000000000000000000000000000000000000000000001008000000000000000000000000000000000000000000000000a010000000000000000000000000000000000000000000000281402000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[11,11],0x10000000000852000000431892cd,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a020000000000000000000000000000000000000000000000983404020100000000000000000000000000000000000000082080100804020140a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000008040000000000000000000000000000000000000000000000c01008000000000000000000000000000000000000000000204180a010000000000000000000000000000000000000000000400280400000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[12,6],0x4000000000210600000008418828000110624a2cd,0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000740b000000000000000000000000000000000000000000000001fc160b0680000000000000000000000000000000000000000003f02c160d068340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400a000000000000000000000000000000000000000000000000b8140a05000000000000000000000000000000000000000000011028140a08040000000000000000000000000000000000000002211028141008040200000000000000000000000000000000001f4f8050282010080402016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000006020000000000000000000000000000000000000000000003d80c06000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩]
def gateData3 : Array RowGate := #[
  ⟨[12,7],0x10c50000000431472400010c51c92cd,0x3a00000000000000000000000000000000000000000000000000f40b058000000000000000000000000000000000000000000001e4160b0683400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000005c0a05000000000000000000000000000000000000000000000180140a05040000000000000000000000000000000000000000011028140a0804020000000000000000000000000000000000000221102814100804020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000602000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[12,8],0x840000000431472400000841ca28c,0x781d000000000000000000000000000000000000000000000000ee0b058340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e00000000000000000000000000000000000000000000000001d82e050000000000000000000000000000000000000000000003a85c0a05028000000000000000000000000000000000000000074088140a0504020000000000000000000000000000000000000e611028140a0804020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140a000000000000000000000000000000000000000000000390280002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,9],0x300000000210620000008418928c,0x180582c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e17000000000000000000000000000000000000000000000001c42e050280000000000000000000000000000000000000000003805c0a0502820000000000000000000000000000000000000006f088140a0504020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000001b80600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[12,10],0x20000000010c52000000431892cd,0xc02c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017000000000000000000000000000000000000000000000000004e17028000000000000000000000000000000000000000000000402e0502814000000000000000000000000000000000000006d088140a0502820100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000a010000000000000000000000000000000000000000000001b0140300000000000000000000000000000000000000000000035808000000000000000000000000000000000000000000000006a000000000000000000000000000,9⟩,
  ⟨[12,11],0x841c000000314828c,0x690b8000000000000000000000000000000000000000000000004e17028140000000000000000000000000000000000000000340440a050281410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c040000000000000000000000000000000000000000000000006008000000000000000000000000000000000000000000000cc0a010000000000000000000000000000000000000000000001940400000000000000000000000000000000000000000000000320000000000000000000000000,10⟩,
  ⟨[12,12],0x318000000210724c,0x260b8140000000000000000000000000000000000000000000402005028140a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c602000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000062010080000000000000000000000000000000000000000000001402000000000000000000000000000000000000000000000309800000000000000000000000,11⟩,
  ⟨[13,6],0x10c50000000431472400010c51c92cd,0x5f00000000000000000000000000000000000000000000000000840d090000000000000000000000000000000000000000000001781a120904800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000008010080000000000000000000000000000000000000000000001002010080400000000000000000000000000000000000000000180402010080582c000000000000000000000000000000000000ba1804020100b0582c16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[13,7],0x840000000431472400000841ca28c,0x42068000000000000000000000000000000000000000000000001a0d090480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000c040080000000000000000000000000000000000000000000002e080100804000000000000000000000000000000000000000005b0c02010080402c000000000000000000000000000000000000b4180402010080582c16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014020000000000000000000000000000000000000000000002c80c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,8],0x4418828c,0x1000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000006020000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[13,9],0x314724b,0x80000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[13,10],0x314724b,0x8040000000000000000000000000000000000000000000000001008000000000000000000000000000000000000000000000000a010000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[13,11],0x210620a,0x402000000000000000000000000000000000000000000000000080400000000000000000000000000000000000000000000000010080000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,12],0x10620b,0x30040200000000000000000000000000000000000000000000006008040000000000000000000000000000000000000000000000a010000000000000000000000000000000000000000000001600000000000000000000000,11⟩,
  ⟨[13,13],0xc51c9,0x1802010000000000000000000000000000000000000000000000300402000000000000000000000000000000000000000000000060080000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[14,6],0x8418828c,0x600000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[14,7],0x418828c,0x3000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩]
def gateData4 : Array RowGate := #[
  ⟨[14,8],0x314724b,0x3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[14,9],0x314724b,0x80000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,10],0x210620a,0x400000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[14,11],0x10620a,0x80400000000000000000000000000000000000000000000000010080000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[14,12],0xc51c9,0x402000000000000000000000000000000000000000000000000080400000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,13],0xc51c9,0x1802010000000000000000000000000000000000000000000000300402000000000000000000000000000000000000000000000060080000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[14,14],0x4189,0x1802010000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000003000000000000000000,13⟩,
  ⟨[15,5],0x418828c,0x20000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000c0600000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[15,6],0x418828c,0x2000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000280600000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,7],0x314724b,0x2000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,8],0x314724b,0x800000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000006020000000000000000000000000000000000000000000000000c0000000000000000000000,7⟩,
  ⟨[15,9],0x10620a,0x80000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000600000000000000000000,8⟩,
  ⟨[15,10],0x10620a,0x80400000000000000000000000000000000000000000000000010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,11],0xc51c9,0x402000000000000000000000000000000000000000000000000080400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[15,12],0xc51c9,0x1802010000000000000000000000000000000000000000000000300402000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[15,13],0x7,0x0,12⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,14],0x7,0x0,13⟩,
  ⟨[15,15],0x7,0x0,14⟩,
  ⟨[16,5],0x418828c,0x20000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000c06000000000000000000000000000000000000000000000000000c0600000000000000000000,4⟩,
  ⟨[16,6],0x314724b,0x600000000000000000000000000000000000000000000000000000600000000000000000000,5⟩,
  ⟨[16,7],0x10620a,0x0,6⟩,
  ⟨[16,8],0x10620a,0x2000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[16,9],0x8,0x0,8⟩,
  ⟨[16,10],0x8,0x0,9⟩,
  ⟨[16,11],0x8,0x0,10⟩,
  ⟨[16,12],0x7,0x0,11⟩,
  ⟨[16,13],0x7,0x0,12⟩,
  ⟨[16,14],0x7,0x0,13⟩,
  ⟨[16,15],0x6,0x0,14⟩,
  ⟨[16,16],0x6,0x0,15⟩,
  ⟨[17,5],0x9,0x0,4⟩,
  ⟨[17,6],0x9,0x0,5⟩]
def gateData6 : Array RowGate := #[
  ⟨[17,7],0x9,0x0,6⟩,
  ⟨[17,8],0x8,0x0,7⟩,
  ⟨[17,9],0x8,0x0,8⟩,
  ⟨[17,10],0x8,0x0,9⟩,
  ⟨[17,11],0x7,0x0,10⟩,
  ⟨[17,12],0x7,0x0,11⟩,
  ⟨[17,13],0x7,0x0,12⟩,
  ⟨[17,14],0x6,0x0,13⟩,
  ⟨[17,15],0x6,0x0,14⟩,
  ⟨[17,16],0x6,0x0,15⟩,
  ⟨[17,17],0x6,0x0,16⟩,
  ⟨[18,4],0x9,0x0,3⟩,
  ⟨[18,5],0x9,0x0,4⟩,
  ⟨[18,6],0x9,0x0,5⟩,
  ⟨[18,7],0x8,0x0,6⟩,
  ⟨[18,8],0x8,0x0,7⟩]
def gateData7 : Array RowGate := #[
  ⟨[18,9],0x8,0x0,8⟩,
  ⟨[18,10],0x7,0x0,9⟩,
  ⟨[18,11],0x7,0x0,10⟩,
  ⟨[18,12],0x7,0x0,11⟩,
  ⟨[18,13],0x6,0x0,12⟩,
  ⟨[18,14],0x6,0x0,13⟩,
  ⟨[18,15],0x6,0x0,14⟩,
  ⟨[18,16],0x6,0x0,15⟩,
  ⟨[18,17],0x5,0x0,16⟩,
  ⟨[18,18],0x5,0x0,17⟩,
  ⟨[19,4],0x9,0x0,3⟩,
  ⟨[19,5],0x9,0x0,4⟩,
  ⟨[19,6],0x8,0x0,5⟩,
  ⟨[19,7],0x8,0x0,6⟩,
  ⟨[19,8],0x8,0x0,7⟩,
  ⟨[19,9],0x7,0x0,8⟩]
def gateData8 : Array RowGate := #[
  ⟨[19,10],0x7,0x0,9⟩,
  ⟨[19,11],0x7,0x0,10⟩,
  ⟨[19,12],0x6,0x0,11⟩,
  ⟨[19,13],0x6,0x0,12⟩,
  ⟨[19,14],0x6,0x0,13⟩,
  ⟨[19,15],0x6,0x0,14⟩,
  ⟨[19,16],0x1,0x0,15⟩,
  ⟨[19,17],0x1,0x0,16⟩,
  ⟨[19,18],0x1,0x0,17⟩,
  ⟨[19,19],0x1,0x0,18⟩,
  ⟨[20,4],0x9,0x0,3⟩,
  ⟨[20,5],0x8,0x0,4⟩,
  ⟨[20,6],0x8,0x0,5⟩,
  ⟨[20,7],0x8,0x0,6⟩,
  ⟨[20,8],0x7,0x0,7⟩,
  ⟨[20,9],0x7,0x0,8⟩]
def gateData9 : Array RowGate := #[
  ⟨[20,10],0x7,0x0,9⟩,
  ⟨[20,11],0x6,0x0,10⟩,
  ⟨[20,12],0x6,0x0,11⟩,
  ⟨[20,13],0x1,0x0,12⟩,
  ⟨[20,14],0x1,0x0,13⟩,
  ⟨[20,15],0x1,0x0,14⟩,
  ⟨[20,16],0x1,0x0,15⟩,
  ⟨[20,17],0x1,0x0,16⟩,
  ⟨[20,18],0x1,0x0,17⟩,
  ⟨[20,19],0x1,0x0,18⟩,
  ⟨[20,20],0x1,0x0,19⟩,
  ⟨[21,4],0x8,0x0,3⟩,
  ⟨[21,5],0x8,0x0,4⟩,
  ⟨[21,6],0x8,0x0,5⟩,
  ⟨[21,7],0x7,0x0,6⟩,
  ⟨[21,8],0x7,0x0,7⟩]
def gateData10 : Array RowGate := #[
  ⟨[21,9],0x7,0x0,8⟩,
  ⟨[21,10],0x1,0x0,9⟩,
  ⟨[21,11],0x1,0x0,10⟩,
  ⟨[21,12],0x1,0x0,11⟩,
  ⟨[21,13],0x1,0x0,12⟩,
  ⟨[21,14],0x1,0x0,13⟩,
  ⟨[21,15],0x1,0x0,14⟩,
  ⟨[21,16],0x1,0x0,15⟩,
  ⟨[21,17],0x1,0x0,16⟩,
  ⟨[21,18],0x1,0x0,17⟩,
  ⟨[21,19],0x1,0x0,18⟩,
  ⟨[21,20],0x1,0x0,19⟩,
  ⟨[21,21],0x1,0x0,20⟩,
  ⟨[22,4],0x8,0x0,3⟩,
  ⟨[22,5],0x8,0x0,4⟩,
  ⟨[22,6],0x7,0x0,5⟩]
def gateData11 : Array RowGate := #[
  ⟨[22,7],0x1,0x0,6⟩,
  ⟨[22,8],0x1,0x0,7⟩,
  ⟨[22,9],0x1,0x0,8⟩,
  ⟨[22,10],0x1,0x0,9⟩,
  ⟨[22,11],0x1,0x0,10⟩,
  ⟨[22,12],0x1,0x0,11⟩,
  ⟨[22,13],0x1,0x0,12⟩,
  ⟨[22,14],0x1,0x0,13⟩,
  ⟨[22,15],0x1,0x0,14⟩,
  ⟨[22,16],0x1,0x0,15⟩,
  ⟨[22,17],0x1,0x0,16⟩,
  ⟨[22,18],0x1,0x0,17⟩,
  ⟨[22,19],0x1,0x0,18⟩,
  ⟨[22,20],0x1,0x0,19⟩,
  ⟨[22,21],0x1,0x0,20⟩,
  ⟨[22,22],0x1,0x0,21⟩]
def gateData12 : Array RowGate := #[
  ⟨[23,4],0x1,0x0,3⟩,
  ⟨[23,5],0x1,0x0,4⟩,
  ⟨[23,6],0x1,0x0,5⟩,
  ⟨[23,7],0x1,0x0,6⟩,
  ⟨[23,8],0x1,0x0,7⟩,
  ⟨[23,9],0x1,0x0,8⟩,
  ⟨[23,10],0x1,0x0,9⟩,
  ⟨[23,11],0x1,0x0,10⟩,
  ⟨[23,12],0x1,0x0,11⟩,
  ⟨[23,13],0x1,0x0,12⟩,
  ⟨[23,14],0x1,0x0,13⟩,
  ⟨[23,15],0x1,0x0,14⟩,
  ⟨[23,16],0x1,0x0,15⟩,
  ⟨[23,17],0x1,0x0,16⟩,
  ⟨[23,18],0x1,0x0,17⟩,
  ⟨[23,19],0x1,0x0,18⟩]
def gateData13 : Array RowGate := #[
  ⟨[23,20],0x1,0x0,19⟩,
  ⟨[23,21],0x1,0x0,20⟩,
  ⟨[23,22],0x1,0x0,21⟩,
  ⟨[23,23],0x1,0x0,22⟩,
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩,
  ⟨[24,5],0x1,0x0,4⟩,
  ⟨[24,6],0x1,0x0,5⟩,
  ⟨[24,7],0x1,0x0,6⟩,
  ⟨[24,8],0x1,0x0,7⟩,
  ⟨[24,9],0x1,0x0,8⟩,
  ⟨[24,10],0x1,0x0,9⟩,
  ⟨[24,11],0x1,0x0,10⟩,
  ⟨[24,12],0x1,0x0,11⟩,
  ⟨[24,13],0x1,0x0,12⟩,
  ⟨[24,14],0x1,0x0,13⟩]
def gateData14 : Array RowGate := #[
  ⟨[24,15],0x1,0x0,14⟩,
  ⟨[24,16],0x1,0x0,15⟩,
  ⟨[24,17],0x1,0x0,16⟩,
  ⟨[24,18],0x1,0x0,17⟩,
  ⟨[24,19],0x1,0x0,18⟩,
  ⟨[24,20],0x1,0x0,19⟩,
  ⟨[24,21],0x1,0x0,20⟩,
  ⟨[24,22],0x1,0x0,21⟩,
  ⟨[24,23],0x1,0x0,22⟩,
  ⟨[24,24],0x1,0x0,23⟩,
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[25,6],0x1,0x0,5⟩,
  ⟨[25,7],0x1,0x0,6⟩,
  ⟨[25,8],0x1,0x0,7⟩]
def gateData15 : Array RowGate := #[
  ⟨[25,9],0x1,0x0,8⟩,
  ⟨[25,10],0x1,0x0,9⟩,
  ⟨[25,11],0x1,0x0,10⟩,
  ⟨[25,12],0x1,0x0,11⟩,
  ⟨[25,13],0x1,0x0,12⟩,
  ⟨[25,14],0x1,0x0,13⟩,
  ⟨[25,15],0x1,0x0,14⟩,
  ⟨[25,16],0x1,0x0,15⟩,
  ⟨[25,17],0x1,0x0,16⟩,
  ⟨[25,18],0x1,0x0,17⟩,
  ⟨[25,19],0x1,0x0,18⟩,
  ⟨[25,20],0x1,0x0,19⟩,
  ⟨[25,21],0x1,0x0,20⟩,
  ⟨[25,22],0x1,0x0,21⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩]
def gateData16 : Array RowGate := #[
  ⟨[26,5],0x1,0x0,4⟩,
  ⟨[26,6],0x1,0x0,5⟩,
  ⟨[26,7],0x1,0x0,6⟩,
  ⟨[26,8],0x1,0x0,7⟩,
  ⟨[26,9],0x1,0x0,8⟩,
  ⟨[26,10],0x1,0x0,9⟩,
  ⟨[26,11],0x1,0x0,10⟩,
  ⟨[26,12],0x1,0x0,11⟩,
  ⟨[26,13],0x1,0x0,12⟩,
  ⟨[26,14],0x1,0x0,13⟩,
  ⟨[26,15],0x1,0x0,14⟩,
  ⟨[26,16],0x1,0x0,15⟩,
  ⟨[26,17],0x1,0x0,16⟩,
  ⟨[26,18],0x1,0x0,17⟩,
  ⟨[26,19],0x1,0x0,18⟩,
  ⟨[26,20],0x1,0x0,19⟩]
def gateData17 : Array RowGate := #[
  ⟨[27,3],0x1,0x0,2⟩,
  ⟨[27,4],0x1,0x0,3⟩,
  ⟨[27,5],0x1,0x0,4⟩,
  ⟨[27,6],0x1,0x0,5⟩,
  ⟨[27,7],0x1,0x0,6⟩,
  ⟨[27,8],0x1,0x0,7⟩,
  ⟨[27,9],0x1,0x0,8⟩,
  ⟨[27,10],0x1,0x0,9⟩,
  ⟨[27,11],0x1,0x0,10⟩,
  ⟨[27,12],0x1,0x0,11⟩,
  ⟨[27,13],0x1,0x0,12⟩,
  ⟨[27,14],0x1,0x0,13⟩,
  ⟨[27,15],0x1,0x0,14⟩,
  ⟨[27,16],0x1,0x0,15⟩,
  ⟨[27,17],0x1,0x0,16⟩,
  ⟨[27,18],0x1,0x0,17⟩]
def gateData18 : Array RowGate := #[
  ⟨[28,3],0x1,0x0,2⟩,
  ⟨[28,4],0x1,0x0,3⟩,
  ⟨[28,5],0x1,0x0,4⟩,
  ⟨[28,6],0x1,0x0,5⟩,
  ⟨[28,7],0x1,0x0,6⟩,
  ⟨[28,8],0x1,0x0,7⟩,
  ⟨[28,9],0x1,0x0,8⟩,
  ⟨[28,10],0x1,0x0,9⟩,
  ⟨[28,11],0x1,0x0,10⟩,
  ⟨[28,12],0x1,0x0,11⟩,
  ⟨[28,13],0x1,0x0,12⟩,
  ⟨[28,14],0x1,0x0,13⟩,
  ⟨[28,15],0x1,0x0,14⟩,
  ⟨[28,16],0x1,0x0,15⟩,
  ⟨[29,3],0x1,0x0,2⟩,
  ⟨[29,4],0x1,0x0,3⟩]
def gateData19 : Array RowGate := #[
  ⟨[29,5],0x1,0x0,4⟩,
  ⟨[29,6],0x1,0x0,5⟩,
  ⟨[29,7],0x1,0x0,6⟩,
  ⟨[29,8],0x1,0x0,7⟩,
  ⟨[29,9],0x1,0x0,8⟩,
  ⟨[29,10],0x1,0x0,9⟩,
  ⟨[29,11],0x1,0x0,10⟩,
  ⟨[29,12],0x1,0x0,11⟩,
  ⟨[29,13],0x1,0x0,12⟩,
  ⟨[29,14],0x1,0x0,13⟩,
  ⟨[30,3],0x1,0x0,2⟩,
  ⟨[30,4],0x1,0x0,3⟩,
  ⟨[30,5],0x1,0x0,4⟩,
  ⟨[30,6],0x1,0x0,5⟩,
  ⟨[30,7],0x1,0x0,6⟩,
  ⟨[30,8],0x1,0x0,7⟩]
def gateData20 : Array RowGate := #[
  ⟨[30,9],0x1,0x0,8⟩,
  ⟨[30,10],0x1,0x0,9⟩,
  ⟨[30,11],0x1,0x0,10⟩,
  ⟨[30,12],0x1,0x0,11⟩,
  ⟨[31,3],0x1,0x0,2⟩,
  ⟨[31,4],0x1,0x0,3⟩,
  ⟨[31,5],0x1,0x0,4⟩,
  ⟨[31,6],0x1,0x0,5⟩,
  ⟨[31,7],0x1,0x0,6⟩,
  ⟨[31,8],0x1,0x0,7⟩,
  ⟨[31,9],0x1,0x0,8⟩,
  ⟨[31,10],0x1,0x0,9⟩,
  ⟨[32,3],0x1,0x0,2⟩,
  ⟨[32,4],0x1,0x0,3⟩,
  ⟨[32,5],0x1,0x0,4⟩,
  ⟨[32,6],0x1,0x0,5⟩]
def gateData21 : Array RowGate := #[
  ⟨[32,7],0x1,0x0,6⟩,
  ⟨[32,8],0x1,0x0,7⟩,
  ⟨[33,3],0x1,0x0,2⟩,
  ⟨[33,4],0x1,0x0,3⟩,
  ⟨[33,5],0x1,0x0,4⟩,
  ⟨[33,6],0x1,0x0,5⟩,
  ⟨[34,3],0x1,0x0,2⟩,
  ⟨[34,4],0x1,0x0,3⟩,
  ⟨[36,36],0x1,0x0,35⟩,
  ⟨[37,35],0x1,0x0,34⟩,
  ⟨[38,34],0x1,0x0,33⟩,
  ⟨[39,33],0x1,0x0,32⟩,
  ⟨[40,32],0x1,0x0,31⟩,
  ⟨[41,31],0x1,0x0,30⟩,
  ⟨[42,30],0x1,0x0,29⟩,
  ⟨[43,29],0x1,0x0,28⟩]
def gateData22 : Array RowGate := #[
  ⟨[44,28],0x1,0x0,27⟩,
  ⟨[45,27],0x1,0x0,26⟩,
  ⟨[46,26],0x1,0x0,25⟩,
  ⟨[47,25],0x1,0x0,24⟩,
  ⟨[48,24],0x1,0x0,23⟩,
  ⟨[49,23],0x1,0x0,22⟩,
  ⟨[50,22],0x1,0x0,21⟩,
  ⟨[51,21],0x1,0x0,20⟩,
  ⟨[52,20],0x1,0x0,19⟩,
  ⟨[53,19],0x1,0x0,18⟩,
  ⟨[54,18],0x1,0x0,17⟩,
  ⟨[55,17],0x1,0x0,16⟩,
  ⟨[56,16],0x1,0x0,15⟩,
  ⟨[57,15],0x1,0x0,14⟩,
  ⟨[58,14],0x1,0x0,13⟩,
  ⟨[59,13],0x1,0x0,12⟩]
def gateData23 : Array RowGate := #[
  ⟨[60,12],0x1,0x0,11⟩,
  ⟨[61,11],0x1,0x0,10⟩,
  ⟨[62,10],0x1,0x0,9⟩,
  ⟨[63,9],0x1,0x0,8⟩,
  ⟨[64,8],0x1,0x0,7⟩,
  ⟨[65,7],0x1,0x0,6⟩,
  ⟨[66,6],0x1,0x0,5⟩,
  ⟨[67,5],0x1,0x0,4⟩,
  ⟨[68,4],0x1,0x0,3⟩,
  ⟨[69,3],0x1,0x0,2⟩,
  ⟨[70,2],0x1,0x0,1⟩,
  ⟨[9,9,8],0x214724a,0x140200000000000000000000000000000000000000000000006028040201000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[9,9,9],0x110624a,0xc00000000000000000000000000000000000000000000000030140201000000000000000000000000000000000000000000006008040000000000000000000000000000000000000000000ae02000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[10,9,8],0x210720a,0x140200000000000000000000000000000000000000000000000028040201000000000000000000000000000000000000000005605008040000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[10,9,9],0x10c520a,0x55000000000000000000000000000000000000000000000000001402010000000000000000000000000000000000000000000000280402000000000000000000000000000000000000000000054050000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[10,10,8],0x110620a,0x20000000000000000000000000000000000000000000000014c040201000000000000000000000000000000000000000000029008040000000000000000000000000000000000000000000000a010000000000000000000000000000000000000000000000000000000000000000000000,39⟩]
def gateData24 : Array RowGate := #[
  ⟨[10,10,9],0x10c51c9,0xc00000000000000000000000000000000000000000000000000180a010000000000000000000000000000000000000000000000300402000000000000000000000000000000000000000000000050080000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[10,10,10],0x84188,0xc06000000000000000000000000000000000000000000000000180a010000000000000000000000000000000000000000000000280400000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[11,9,8],0x1106209,0xc00000000000000000000000000000000000000000000000030040c01000000000000000000000000000000000000000000006008040000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[11,9,9],0x84188,0x2060000000000000000000000000000000000000000000000000402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[11,10,8],0x84188,0x2060000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[11,10,9],0x84188,0xa010000000000000000000000000000000000000000000000000402000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[11,10,10],0x3148,0xa010000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000018000000000000000,41⟩,
  ⟨[11,11,7],0x84188,0x2060000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[11,11,8],0x84188,0x2010000000000000000000000000000000000000000000000000402000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[11,11,9],0x84188,0xc010000000000000000000000000000000000000000000000001802010000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000,44⟩,
  ⟨[11,11,10],0x3147,0xc050080000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[11,11,11],0x3147,0xc0603000000000000000000000000000000000000000000000014030100000000000000000000000000000000000000000000000c0000000000000,46⟩,
  ⟨[12,9,8],0x84188,0xc010000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[12,9,9],0x84188,0xc060000000000000000000000000000000000000000000000001402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[12,10,8],0x84188,0xc060000000000000000000000000000000000000000000000000402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[12,10,9],0x3147,0xa010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩]
def gateData25 : Array RowGate := #[
  ⟨[12,10,10],0x3147,0xc050080000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[12,11,7],0x84188,0xc060000000000000000000000000000000000000000000000000402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[12,11,8],0x3147,0x2010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[12,11,9],0x3147,0xc010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,44⟩,
  ⟨[12,11,10],0x3147,0xc060080000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[12,11,11],0x3147,0x5128030000000000000000000000000000000000000000000000180a0100000000000000000000000000000000000000000000000c0000000000000,46⟩,
  ⟨[12,12,6],0x84188,0xc010000000000000000000000000000000000000000000000000402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[12,12,7],0x3147,0x2010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[12,12,8],0x3147,0xc010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[12,12,9],0x3147,0xc060080000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000,50⟩,
  ⟨[12,12,10],0x3147,0x4f0603000000000000000000000000000000000000000000000018020000000000000000000000000000000000000000000000000c0000000000000,51⟩,
  ⟨[12,12,11],0x2106,0x27134000000000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000600000000000,52⟩,
  ⟨[12,12,12],0x1106,0x130000000000000000000000000000000000000000000000004b050080000000000000000000000000000000000000000000000600000000000,53⟩,
  ⟨[13,9,8],0x4188,0x400000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[13,9,9],0x3147,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[13,10,8],0x3147,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩]
def gateData26 : Array RowGate := #[
  ⟨[13,10,9],0x3147,0xa010000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[13,10,10],0x3147,0xc050080000000000000000000000000000000000000000000001402000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[13,11,7],0x3147,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[13,11,8],0x3147,0x2010000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[13,11,9],0x3147,0xc010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,44⟩,
  ⟨[13,11,10],0x6,0x0,45⟩,
  ⟨[13,11,11],0x5,0x0,46⟩,
  ⟨[13,12,6],0x3147,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[13,12,7],0x3147,0x2010000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[13,12,8],0x3147,0xc010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[13,12,9],0x6,0x0,50⟩,
  ⟨[13,12,10],0x5,0x0,51⟩,
  ⟨[13,12,11],0x5,0x0,52⟩,
  ⟨[13,12,12],0x5,0x0,53⟩,
  ⟨[13,13,6],0x3147,0x2010000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[13,13,7],0x3147,0xc010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,55⟩]
def gateData27 : Array RowGate := #[
  ⟨[13,13,8],0x6,0x0,56⟩,
  ⟨[13,13,9],0x5,0x0,57⟩,
  ⟨[13,13,10],0x5,0x0,58⟩,
  ⟨[13,13,11],0x5,0x0,59⟩,
  ⟨[13,13,12],0x5,0x3000000000,60⟩,
  ⟨[13,13,13],0x4,0x0,61⟩,
  ⟨[14,9,8],0x6,0x0,37⟩,
  ⟨[14,9,9],0x6,0x0,38⟩,
  ⟨[14,10,8],0x6,0x0,39⟩,
  ⟨[14,10,9],0x6,0x0,40⟩,
  ⟨[14,10,10],0x6,0x0,41⟩,
  ⟨[14,11,7],0x6,0x0,42⟩,
  ⟨[14,11,8],0x6,0x0,43⟩,
  ⟨[14,11,9],0x6,0x0,44⟩,
  ⟨[14,11,10],0x5,0x0,45⟩,
  ⟨[14,11,11],0x5,0x0,46⟩]
def gateData28 : Array RowGate := #[
  ⟨[14,12,6],0x6,0x0,47⟩,
  ⟨[14,12,7],0x6,0x0,48⟩,
  ⟨[14,12,8],0x6,0x0,49⟩,
  ⟨[14,12,9],0x5,0x0,50⟩,
  ⟨[14,12,10],0x5,0x0,51⟩,
  ⟨[14,12,11],0x5,0x0,52⟩,
  ⟨[14,12,12],0x5,0x0,53⟩,
  ⟨[14,13,6],0x6,0x0,54⟩,
  ⟨[14,13,7],0x6,0x0,55⟩,
  ⟨[14,13,8],0x5,0x0,56⟩,
  ⟨[14,13,9],0x5,0x0,57⟩,
  ⟨[14,13,10],0x5,0x0,58⟩,
  ⟨[14,13,11],0x5,0x0,59⟩,
  ⟨[14,13,12],0x4,0x0,60⟩,
  ⟨[14,13,13],0x4,0x0,61⟩,
  ⟨[14,14,6],0x6,0x0,62⟩]
def gateData29 : Array RowGate := #[
  ⟨[14,14,7],0x5,0x0,63⟩,
  ⟨[14,14,8],0x5,0x0,64⟩,
  ⟨[14,14,9],0x5,0x0,65⟩,
  ⟨[14,14,10],0x5,0x0,66⟩,
  ⟨[14,14,11],0x4,0x0,67⟩,
  ⟨[14,14,12],0x4,0x0,68⟩,
  ⟨[14,14,13],0x4,0x0,69⟩,
  ⟨[14,14,14],0x4,0x18000000,70⟩,
  ⟨[15,9,8],0x6,0x0,37⟩,
  ⟨[15,9,9],0x6,0x0,38⟩,
  ⟨[15,10,8],0x6,0x0,39⟩,
  ⟨[15,10,9],0x6,0x0,40⟩,
  ⟨[15,10,10],0x5,0x0,41⟩,
  ⟨[15,11,7],0x6,0x0,42⟩,
  ⟨[15,11,8],0x6,0x0,43⟩,
  ⟨[15,11,9],0x5,0x0,44⟩]
def gateData30 : Array RowGate := #[
  ⟨[15,11,10],0x5,0x0,45⟩,
  ⟨[15,11,11],0x5,0x0,46⟩,
  ⟨[15,12,6],0x6,0x0,47⟩,
  ⟨[15,12,7],0x6,0x0,48⟩,
  ⟨[15,12,8],0x5,0x0,49⟩,
  ⟨[15,12,9],0x5,0x0,50⟩,
  ⟨[15,12,10],0x5,0x0,51⟩,
  ⟨[15,12,11],0x5,0x0,52⟩,
  ⟨[15,12,12],0x4,0x0,53⟩,
  ⟨[15,13,6],0x6,0x0,54⟩,
  ⟨[15,13,7],0x5,0x0,55⟩,
  ⟨[15,13,8],0x5,0x0,56⟩,
  ⟨[15,13,9],0x5,0x0,57⟩,
  ⟨[15,13,10],0x5,0x0,58⟩,
  ⟨[15,13,11],0x4,0x0,59⟩,
  ⟨[15,13,12],0x4,0x0,60⟩]
def gateData31 : Array RowGate := #[
  ⟨[15,13,13],0x4,0x0,61⟩,
  ⟨[15,14,6],0x5,0x0,62⟩,
  ⟨[15,14,7],0x5,0x0,63⟩,
  ⟨[15,14,8],0x5,0x0,64⟩,
  ⟨[15,14,9],0x5,0x0,65⟩,
  ⟨[15,14,10],0x4,0x0,66⟩,
  ⟨[15,14,11],0x4,0x0,67⟩,
  ⟨[15,14,12],0x4,0x0,68⟩,
  ⟨[15,14,13],0x4,0x0,69⟩,
  ⟨[15,14,14],0x1,0x0,70⟩,
  ⟨[15,15,5],0x5,0x0,71⟩,
  ⟨[15,15,6],0x5,0x0,72⟩,
  ⟨[15,15,7],0x5,0x0,73⟩,
  ⟨[15,15,8],0x5,0x0,74⟩,
  ⟨[15,15,9],0x4,0x0,75⟩,
  ⟨[15,15,10],0x4,0x0,76⟩]
def gateData32 : Array RowGate := #[
  ⟨[15,15,11],0x4,0x0,77⟩,
  ⟨[15,15,12],0x4,0x0,78⟩,
  ⟨[15,15,13],0x1,0x0,79⟩,
  ⟨[15,15,14],0x1,0x0,80⟩,
  ⟨[15,15,15],0x1,0x0,81⟩,
  ⟨[16,9,8],0x6,0x0,37⟩,
  ⟨[16,9,9],0x6,0x0,38⟩,
  ⟨[16,10,8],0x6,0x0,39⟩,
  ⟨[16,10,9],0x5,0x0,40⟩,
  ⟨[16,10,10],0x5,0x0,41⟩,
  ⟨[16,11,7],0x6,0x0,42⟩,
  ⟨[16,11,8],0x5,0x0,43⟩,
  ⟨[16,11,9],0x5,0x0,44⟩,
  ⟨[16,11,10],0x5,0x0,45⟩,
  ⟨[16,11,11],0x5,0x0,46⟩,
  ⟨[16,12,6],0x6,0x0,47⟩]
def gateData33 : Array RowGate := #[
  ⟨[16,12,7],0x5,0x0,48⟩,
  ⟨[16,12,8],0x5,0x0,49⟩,
  ⟨[16,12,9],0x5,0x0,50⟩,
  ⟨[16,12,10],0x5,0x0,51⟩,
  ⟨[16,12,11],0x4,0x0,52⟩,
  ⟨[16,12,12],0x4,0x0,53⟩,
  ⟨[16,13,6],0x5,0x0,54⟩,
  ⟨[16,13,7],0x5,0x0,55⟩,
  ⟨[16,13,8],0x5,0x0,56⟩,
  ⟨[16,13,9],0x5,0x0,57⟩,
  ⟨[16,13,10],0x4,0x0,58⟩,
  ⟨[16,13,11],0x4,0x0,59⟩,
  ⟨[16,13,12],0x1,0x0,60⟩,
  ⟨[16,13,13],0x1,0x0,61⟩,
  ⟨[16,14,6],0x5,0x0,62⟩,
  ⟨[16,14,7],0x5,0x0,63⟩]
def gateData34 : Array RowGate := #[
  ⟨[16,14,8],0x5,0x0,64⟩,
  ⟨[16,14,9],0x4,0x0,65⟩,
  ⟨[16,14,10],0x4,0x0,66⟩,
  ⟨[16,14,11],0x1,0x0,67⟩,
  ⟨[16,14,12],0x1,0x0,68⟩,
  ⟨[16,14,13],0x1,0x0,69⟩,
  ⟨[16,14,14],0x1,0x0,70⟩,
  ⟨[16,15,5],0x5,0x0,71⟩,
  ⟨[16,15,6],0x5,0x0,72⟩,
  ⟨[16,15,7],0x5,0x0,73⟩,
  ⟨[16,15,8],0x4,0x0,74⟩,
  ⟨[16,15,9],0x4,0x0,75⟩,
  ⟨[16,15,10],0x1,0x0,76⟩,
  ⟨[16,15,11],0x1,0x0,77⟩,
  ⟨[16,15,12],0x1,0x0,78⟩,
  ⟨[16,15,13],0x1,0x0,79⟩]
def gateData35 : Array RowGate := #[
  ⟨[16,15,14],0x1,0x0,80⟩,
  ⟨[16,15,15],0x1,0x0,81⟩,
  ⟨[16,16,5],0x5,0x0,82⟩,
  ⟨[16,16,6],0x5,0x0,83⟩,
  ⟨[16,16,7],0x4,0x0,84⟩,
  ⟨[16,16,8],0x4,0x0,85⟩,
  ⟨[16,16,9],0x1,0x0,86⟩,
  ⟨[16,16,10],0x1,0x0,87⟩,
  ⟨[16,16,11],0x1,0x0,88⟩,
  ⟨[16,16,12],0x1,0x0,89⟩,
  ⟨[16,16,13],0x1,0x0,90⟩,
  ⟨[16,16,14],0x1,0x0,91⟩,
  ⟨[16,16,15],0x1,0x0,92⟩,
  ⟨[16,16,16],0x1,0x0,93⟩,
  ⟨[17,9,8],0x6,0x0,37⟩,
  ⟨[17,9,9],0x5,0x0,38⟩]
def gateData36 : Array RowGate := #[
  ⟨[17,10,8],0x5,0x0,39⟩,
  ⟨[17,10,9],0x5,0x0,40⟩,
  ⟨[17,10,10],0x5,0x0,41⟩,
  ⟨[17,11,7],0x5,0x0,42⟩,
  ⟨[17,11,8],0x5,0x0,43⟩,
  ⟨[17,11,9],0x5,0x0,44⟩,
  ⟨[17,11,10],0x5,0x0,45⟩,
  ⟨[17,11,11],0x1,0x0,46⟩,
  ⟨[17,12,6],0x5,0x0,47⟩,
  ⟨[17,12,7],0x5,0x0,48⟩,
  ⟨[17,12,8],0x5,0x0,49⟩,
  ⟨[17,12,9],0x5,0x0,50⟩,
  ⟨[17,12,10],0x1,0x0,51⟩,
  ⟨[17,12,11],0x1,0x0,52⟩,
  ⟨[17,12,12],0x1,0x0,53⟩,
  ⟨[17,13,6],0x5,0x0,54⟩]
def gateData37 : Array RowGate := #[
  ⟨[17,13,7],0x5,0x0,55⟩,
  ⟨[17,13,8],0x5,0x0,56⟩,
  ⟨[17,13,9],0x1,0x0,57⟩,
  ⟨[17,13,10],0x1,0x0,58⟩,
  ⟨[17,13,11],0x1,0x0,59⟩,
  ⟨[17,13,12],0x1,0x0,60⟩,
  ⟨[17,13,13],0x1,0x0,61⟩,
  ⟨[17,14,6],0x5,0x0,62⟩,
  ⟨[17,14,7],0x5,0x0,63⟩,
  ⟨[17,14,8],0x1,0x0,64⟩,
  ⟨[17,14,9],0x1,0x0,65⟩,
  ⟨[17,14,10],0x1,0x0,66⟩,
  ⟨[17,14,11],0x1,0x0,67⟩,
  ⟨[17,14,12],0x1,0x0,68⟩,
  ⟨[17,14,13],0x1,0x0,69⟩,
  ⟨[17,14,14],0x1,0x0,70⟩]
def gateData38 : Array RowGate := #[
  ⟨[17,15,5],0x5,0x0,71⟩,
  ⟨[17,15,6],0x5,0x0,72⟩,
  ⟨[17,15,7],0x1,0x0,73⟩,
  ⟨[17,15,8],0x1,0x0,74⟩,
  ⟨[17,15,9],0x1,0x0,75⟩,
  ⟨[17,15,10],0x1,0x0,76⟩,
  ⟨[17,15,11],0x1,0x0,77⟩,
  ⟨[17,15,12],0x1,0x0,78⟩,
  ⟨[17,15,13],0x1,0x0,79⟩,
  ⟨[17,15,14],0x1,0x0,80⟩,
  ⟨[17,15,15],0x1,0x0,81⟩,
  ⟨[17,16,5],0x5,0x0,82⟩,
  ⟨[17,16,6],0x1,0x0,83⟩,
  ⟨[17,16,7],0x1,0x0,84⟩,
  ⟨[17,16,8],0x1,0x0,85⟩,
  ⟨[17,16,9],0x1,0x0,86⟩]
def gateData39 : Array RowGate := #[
  ⟨[17,16,10],0x1,0x0,87⟩,
  ⟨[17,16,11],0x1,0x0,88⟩,
  ⟨[17,16,12],0x1,0x0,89⟩,
  ⟨[17,16,13],0x1,0x0,90⟩,
  ⟨[17,16,14],0x1,0x0,91⟩,
  ⟨[17,16,15],0x1,0x0,92⟩,
  ⟨[17,16,16],0x1,0x0,93⟩,
  ⟨[17,17,5],0x1,0x0,94⟩,
  ⟨[17,17,6],0x1,0x0,95⟩,
  ⟨[17,17,7],0x1,0x0,96⟩,
  ⟨[17,17,8],0x1,0x0,97⟩,
  ⟨[17,17,9],0x1,0x0,98⟩,
  ⟨[17,17,10],0x1,0x0,99⟩,
  ⟨[17,17,11],0x1,0x0,100⟩,
  ⟨[17,17,12],0x1,0x0,101⟩,
  ⟨[17,17,13],0x1,0x0,102⟩]
def gateData40 : Array RowGate := #[
  ⟨[17,17,14],0x1,0x0,103⟩,
  ⟨[17,17,15],0x1,0x0,104⟩,
  ⟨[17,17,16],0x1,0x0,105⟩,
  ⟨[17,17,17],0x1,0x0,106⟩,
  ⟨[18,9,8],0x5,0x0,37⟩,
  ⟨[18,9,9],0x5,0x0,38⟩,
  ⟨[18,10,8],0x5,0x0,39⟩,
  ⟨[18,10,9],0x1,0x0,40⟩,
  ⟨[18,10,10],0x1,0x0,41⟩,
  ⟨[18,11,7],0x5,0x0,42⟩,
  ⟨[18,11,8],0x1,0x0,43⟩,
  ⟨[18,11,9],0x1,0x0,44⟩,
  ⟨[18,11,10],0x1,0x0,45⟩,
  ⟨[18,11,11],0x1,0x0,46⟩,
  ⟨[18,12,6],0x5,0x0,47⟩,
  ⟨[18,12,7],0x1,0x0,48⟩]
def gateData41 : Array RowGate := #[
  ⟨[18,12,8],0x1,0x0,49⟩,
  ⟨[18,12,9],0x1,0x0,50⟩,
  ⟨[18,12,10],0x1,0x0,51⟩,
  ⟨[18,12,11],0x1,0x0,52⟩,
  ⟨[18,12,12],0x1,0x0,53⟩,
  ⟨[18,13,6],0x1,0x0,54⟩,
  ⟨[18,13,7],0x1,0x0,55⟩,
  ⟨[18,13,8],0x1,0x0,56⟩,
  ⟨[18,13,9],0x1,0x0,57⟩,
  ⟨[18,13,10],0x1,0x0,58⟩,
  ⟨[18,13,11],0x1,0x0,59⟩,
  ⟨[18,13,12],0x1,0x0,60⟩,
  ⟨[18,13,13],0x1,0x0,61⟩,
  ⟨[18,14,6],0x1,0x0,62⟩,
  ⟨[18,14,7],0x1,0x0,63⟩,
  ⟨[18,14,8],0x1,0x0,64⟩]
def gateData42 : Array RowGate := #[
  ⟨[18,14,9],0x1,0x0,65⟩,
  ⟨[18,14,10],0x1,0x0,66⟩,
  ⟨[18,14,11],0x1,0x0,67⟩,
  ⟨[18,14,12],0x1,0x0,68⟩,
  ⟨[18,14,13],0x1,0x0,69⟩,
  ⟨[18,14,14],0x1,0x0,70⟩,
  ⟨[18,15,5],0x1,0x0,71⟩,
  ⟨[18,15,6],0x1,0x0,72⟩,
  ⟨[18,15,7],0x1,0x0,73⟩,
  ⟨[18,15,8],0x1,0x0,74⟩,
  ⟨[18,15,9],0x1,0x0,75⟩,
  ⟨[18,15,10],0x1,0x0,76⟩,
  ⟨[18,15,11],0x1,0x0,77⟩,
  ⟨[18,15,12],0x1,0x0,78⟩,
  ⟨[18,15,13],0x1,0x0,79⟩,
  ⟨[18,15,14],0x1,0x0,80⟩]
def gateData43 : Array RowGate := #[
  ⟨[18,15,15],0x1,0x0,81⟩,
  ⟨[18,16,5],0x1,0x0,82⟩,
  ⟨[18,16,6],0x1,0x0,83⟩,
  ⟨[18,16,7],0x1,0x0,84⟩,
  ⟨[18,16,8],0x1,0x0,85⟩,
  ⟨[18,16,9],0x1,0x0,86⟩,
  ⟨[18,16,10],0x1,0x0,87⟩,
  ⟨[18,16,11],0x1,0x0,88⟩,
  ⟨[18,16,12],0x1,0x0,89⟩,
  ⟨[18,16,13],0x1,0x0,90⟩,
  ⟨[18,16,14],0x1,0x0,91⟩,
  ⟨[18,16,15],0x1,0x0,92⟩,
  ⟨[18,16,16],0x1,0x0,93⟩,
  ⟨[18,17,5],0x1,0x0,94⟩,
  ⟨[18,17,6],0x1,0x0,95⟩,
  ⟨[18,17,7],0x1,0x0,96⟩]
def gateData44 : Array RowGate := #[
  ⟨[18,17,8],0x1,0x0,97⟩,
  ⟨[18,17,9],0x1,0x0,98⟩,
  ⟨[18,17,10],0x1,0x0,99⟩,
  ⟨[18,17,11],0x1,0x0,100⟩,
  ⟨[18,17,12],0x1,0x0,101⟩,
  ⟨[18,17,13],0x1,0x0,102⟩,
  ⟨[18,17,14],0x1,0x0,103⟩,
  ⟨[18,17,15],0x1,0x0,104⟩,
  ⟨[18,17,16],0x1,0x0,105⟩,
  ⟨[18,17,17],0x1,0x0,106⟩,
  ⟨[18,18,4],0x1,0x0,107⟩,
  ⟨[18,18,5],0x1,0x0,108⟩,
  ⟨[18,18,6],0x1,0x0,109⟩,
  ⟨[18,18,7],0x1,0x0,110⟩,
  ⟨[18,18,8],0x1,0x0,111⟩,
  ⟨[18,18,9],0x1,0x0,112⟩]
def gateData45 : Array RowGate := #[
  ⟨[18,18,10],0x1,0x0,113⟩,
  ⟨[18,18,11],0x1,0x0,114⟩,
  ⟨[18,18,12],0x1,0x0,115⟩,
  ⟨[18,18,13],0x1,0x0,116⟩,
  ⟨[18,18,14],0x1,0x0,117⟩,
  ⟨[18,18,15],0x1,0x0,118⟩,
  ⟨[18,18,16],0x1,0x0,119⟩,
  ⟨[18,18,17],0x1,0x0,120⟩,
  ⟨[18,18,18],0x1,0x0,121⟩,
  ⟨[19,9,8],0x1,0x0,37⟩,
  ⟨[19,9,9],0x1,0x0,38⟩,
  ⟨[19,10,8],0x1,0x0,39⟩,
  ⟨[19,10,9],0x1,0x0,40⟩,
  ⟨[19,10,10],0x1,0x0,41⟩,
  ⟨[19,11,7],0x1,0x0,42⟩,
  ⟨[19,11,8],0x1,0x0,43⟩]
def gateData46 : Array RowGate := #[
  ⟨[19,11,9],0x1,0x0,44⟩,
  ⟨[19,11,10],0x1,0x0,45⟩,
  ⟨[19,11,11],0x1,0x0,46⟩,
  ⟨[19,12,6],0x1,0x0,47⟩,
  ⟨[19,12,7],0x1,0x0,48⟩,
  ⟨[19,12,8],0x1,0x0,49⟩,
  ⟨[19,12,9],0x1,0x0,50⟩,
  ⟨[19,12,10],0x1,0x0,51⟩,
  ⟨[19,12,11],0x1,0x0,52⟩,
  ⟨[19,12,12],0x1,0x0,53⟩,
  ⟨[19,13,6],0x1,0x0,54⟩,
  ⟨[19,13,7],0x1,0x0,55⟩,
  ⟨[19,13,8],0x1,0x0,56⟩,
  ⟨[19,13,9],0x1,0x0,57⟩,
  ⟨[19,13,10],0x1,0x0,58⟩,
  ⟨[19,13,11],0x1,0x0,59⟩]
def gateData47 : Array RowGate := #[
  ⟨[19,13,12],0x1,0x0,60⟩,
  ⟨[19,13,13],0x1,0x0,61⟩,
  ⟨[19,14,6],0x1,0x0,62⟩,
  ⟨[19,14,7],0x1,0x0,63⟩,
  ⟨[19,14,8],0x1,0x0,64⟩,
  ⟨[19,14,9],0x1,0x0,65⟩,
  ⟨[19,14,10],0x1,0x0,66⟩,
  ⟨[19,14,11],0x1,0x0,67⟩,
  ⟨[19,14,12],0x1,0x0,68⟩,
  ⟨[19,14,13],0x1,0x0,69⟩,
  ⟨[19,14,14],0x1,0x0,70⟩,
  ⟨[19,15,5],0x1,0x0,71⟩,
  ⟨[19,15,6],0x1,0x0,72⟩,
  ⟨[19,15,7],0x1,0x0,73⟩,
  ⟨[19,15,8],0x1,0x0,74⟩,
  ⟨[19,15,9],0x1,0x0,75⟩]
def gateData48 : Array RowGate := #[
  ⟨[19,15,10],0x1,0x0,76⟩,
  ⟨[19,15,11],0x1,0x0,77⟩,
  ⟨[19,15,12],0x1,0x0,78⟩,
  ⟨[19,15,13],0x1,0x0,79⟩,
  ⟨[19,15,14],0x1,0x0,80⟩,
  ⟨[19,15,15],0x1,0x0,81⟩,
  ⟨[19,16,5],0x1,0x0,82⟩,
  ⟨[19,16,6],0x1,0x0,83⟩,
  ⟨[19,16,7],0x1,0x0,84⟩,
  ⟨[19,16,8],0x1,0x0,85⟩,
  ⟨[19,16,9],0x1,0x0,86⟩,
  ⟨[19,16,10],0x1,0x0,87⟩,
  ⟨[19,16,11],0x1,0x0,88⟩,
  ⟨[19,16,12],0x1,0x0,89⟩,
  ⟨[19,16,13],0x1,0x0,90⟩,
  ⟨[19,16,14],0x1,0x0,91⟩]
def gateData49 : Array RowGate := #[
  ⟨[19,16,15],0x1,0x0,92⟩,
  ⟨[19,16,16],0x1,0x0,93⟩,
  ⟨[19,17,5],0x1,0x0,94⟩,
  ⟨[19,17,6],0x1,0x0,95⟩,
  ⟨[19,17,7],0x1,0x0,96⟩,
  ⟨[19,17,8],0x1,0x0,97⟩,
  ⟨[19,17,9],0x1,0x0,98⟩,
  ⟨[19,17,10],0x1,0x0,99⟩,
  ⟨[19,17,11],0x1,0x0,100⟩,
  ⟨[19,17,12],0x1,0x0,101⟩,
  ⟨[19,17,13],0x1,0x0,102⟩,
  ⟨[19,17,14],0x1,0x0,103⟩,
  ⟨[19,17,15],0x1,0x0,104⟩,
  ⟨[19,17,16],0x1,0x0,105⟩,
  ⟨[19,17,17],0x1,0x0,106⟩,
  ⟨[19,18,4],0x1,0x0,107⟩]
def gateData50 : Array RowGate := #[
  ⟨[19,18,5],0x1,0x0,108⟩,
  ⟨[19,18,6],0x1,0x0,109⟩,
  ⟨[19,18,7],0x1,0x0,110⟩,
  ⟨[19,18,8],0x1,0x0,111⟩,
  ⟨[19,18,9],0x1,0x0,112⟩,
  ⟨[19,18,10],0x1,0x0,113⟩,
  ⟨[19,18,11],0x1,0x0,114⟩,
  ⟨[19,18,12],0x1,0x0,115⟩,
  ⟨[19,18,13],0x1,0x0,116⟩,
  ⟨[19,18,14],0x1,0x0,117⟩,
  ⟨[19,18,15],0x1,0x0,118⟩,
  ⟨[19,18,16],0x1,0x0,119⟩,
  ⟨[19,19,4],0x1,0x0,122⟩,
  ⟨[19,19,5],0x1,0x0,123⟩,
  ⟨[19,19,6],0x1,0x0,124⟩,
  ⟨[19,19,7],0x1,0x0,125⟩]
def gateData51 : Array RowGate := #[
  ⟨[19,19,8],0x1,0x0,126⟩,
  ⟨[19,19,9],0x1,0x0,127⟩,
  ⟨[19,19,10],0x1,0x0,128⟩,
  ⟨[19,19,11],0x1,0x0,129⟩,
  ⟨[19,19,12],0x1,0x0,130⟩,
  ⟨[19,19,13],0x1,0x0,131⟩,
  ⟨[19,19,14],0x1,0x0,132⟩,
  ⟨[19,19,15],0x1,0x0,133⟩,
  ⟨[20,9,8],0x1,0x0,37⟩,
  ⟨[20,9,9],0x1,0x0,38⟩,
  ⟨[20,10,8],0x1,0x0,39⟩,
  ⟨[20,10,9],0x1,0x0,40⟩,
  ⟨[20,10,10],0x1,0x0,41⟩,
  ⟨[20,11,7],0x1,0x0,42⟩,
  ⟨[20,11,8],0x1,0x0,43⟩,
  ⟨[20,11,9],0x1,0x0,44⟩]
def gateData52 : Array RowGate := #[
  ⟨[20,11,10],0x1,0x0,45⟩,
  ⟨[20,11,11],0x1,0x0,46⟩,
  ⟨[20,12,6],0x1,0x0,47⟩,
  ⟨[20,12,7],0x1,0x0,48⟩,
  ⟨[20,12,8],0x1,0x0,49⟩,
  ⟨[20,12,9],0x1,0x0,50⟩,
  ⟨[20,12,10],0x1,0x0,51⟩,
  ⟨[20,12,11],0x1,0x0,52⟩,
  ⟨[20,12,12],0x1,0x0,53⟩,
  ⟨[20,13,6],0x1,0x0,54⟩,
  ⟨[20,13,7],0x1,0x0,55⟩,
  ⟨[20,13,8],0x1,0x0,56⟩,
  ⟨[20,13,9],0x1,0x0,57⟩,
  ⟨[20,13,10],0x1,0x0,58⟩,
  ⟨[20,13,11],0x1,0x0,59⟩,
  ⟨[20,13,12],0x1,0x0,60⟩]
def gateData53 : Array RowGate := #[
  ⟨[20,13,13],0x1,0x0,61⟩,
  ⟨[20,14,6],0x1,0x0,62⟩,
  ⟨[20,14,7],0x1,0x0,63⟩,
  ⟨[20,14,8],0x1,0x0,64⟩,
  ⟨[20,14,9],0x1,0x0,65⟩,
  ⟨[20,14,10],0x1,0x0,66⟩,
  ⟨[20,14,11],0x1,0x0,67⟩,
  ⟨[20,14,12],0x1,0x0,68⟩,
  ⟨[20,14,13],0x1,0x0,69⟩,
  ⟨[20,14,14],0x1,0x0,70⟩,
  ⟨[20,15,5],0x1,0x0,71⟩,
  ⟨[20,15,6],0x1,0x0,72⟩,
  ⟨[20,15,7],0x1,0x0,73⟩,
  ⟨[20,15,8],0x1,0x0,74⟩,
  ⟨[20,15,9],0x1,0x0,75⟩,
  ⟨[20,15,10],0x1,0x0,76⟩]
def gateData54 : Array RowGate := #[
  ⟨[20,15,11],0x1,0x0,77⟩,
  ⟨[20,15,12],0x1,0x0,78⟩,
  ⟨[20,15,13],0x1,0x0,79⟩,
  ⟨[20,15,14],0x1,0x0,80⟩,
  ⟨[20,15,15],0x1,0x0,81⟩,
  ⟨[20,16,5],0x1,0x0,82⟩,
  ⟨[20,16,6],0x1,0x0,83⟩,
  ⟨[20,16,7],0x1,0x0,84⟩,
  ⟨[20,16,8],0x1,0x0,85⟩,
  ⟨[20,16,9],0x1,0x0,86⟩,
  ⟨[20,16,10],0x1,0x0,87⟩,
  ⟨[20,16,11],0x1,0x0,88⟩,
  ⟨[20,16,12],0x1,0x0,89⟩,
  ⟨[20,16,13],0x1,0x0,90⟩,
  ⟨[20,16,14],0x1,0x0,91⟩,
  ⟨[20,16,15],0x1,0x0,92⟩]
def gateData55 : Array RowGate := #[
  ⟨[20,16,16],0x1,0x0,93⟩,
  ⟨[20,17,5],0x1,0x0,94⟩,
  ⟨[20,17,6],0x1,0x0,95⟩,
  ⟨[20,17,7],0x1,0x0,96⟩,
  ⟨[20,17,8],0x1,0x0,97⟩,
  ⟨[20,17,9],0x1,0x0,98⟩,
  ⟨[20,17,10],0x1,0x0,99⟩,
  ⟨[20,17,11],0x1,0x0,100⟩,
  ⟨[20,17,12],0x1,0x0,101⟩,
  ⟨[20,17,13],0x1,0x0,102⟩,
  ⟨[20,17,14],0x1,0x0,103⟩,
  ⟨[20,17,15],0x1,0x0,104⟩,
  ⟨[20,18,4],0x1,0x0,107⟩,
  ⟨[20,18,5],0x1,0x0,108⟩,
  ⟨[20,18,6],0x1,0x0,109⟩,
  ⟨[20,18,7],0x1,0x0,110⟩]
def gateData56 : Array RowGate := #[
  ⟨[20,18,8],0x1,0x0,111⟩,
  ⟨[20,18,9],0x1,0x0,112⟩,
  ⟨[20,18,10],0x1,0x0,113⟩,
  ⟨[20,18,11],0x1,0x0,114⟩,
  ⟨[20,18,12],0x1,0x0,115⟩,
  ⟨[20,18,13],0x1,0x0,116⟩,
  ⟨[20,18,14],0x1,0x0,117⟩,
  ⟨[20,19,4],0x1,0x0,122⟩,
  ⟨[20,19,5],0x1,0x0,123⟩,
  ⟨[20,19,6],0x1,0x0,124⟩,
  ⟨[20,19,7],0x1,0x0,125⟩,
  ⟨[20,19,8],0x1,0x0,126⟩,
  ⟨[20,19,9],0x1,0x0,127⟩,
  ⟨[20,19,10],0x1,0x0,128⟩,
  ⟨[20,19,11],0x1,0x0,129⟩,
  ⟨[20,19,12],0x1,0x0,130⟩]
def gateData57 : Array RowGate := #[
  ⟨[20,19,13],0x1,0x0,131⟩,
  ⟨[20,20,4],0x1,0x0,138⟩,
  ⟨[20,20,5],0x1,0x0,139⟩,
  ⟨[20,20,6],0x1,0x0,140⟩,
  ⟨[20,20,7],0x1,0x0,141⟩,
  ⟨[20,20,8],0x1,0x0,142⟩,
  ⟨[20,20,9],0x1,0x0,143⟩,
  ⟨[20,20,10],0x1,0x0,144⟩,
  ⟨[20,20,11],0x1,0x0,145⟩,
  ⟨[20,20,12],0x1,0x0,146⟩,
  ⟨[21,9,8],0x1,0x0,37⟩,
  ⟨[21,9,9],0x1,0x0,38⟩,
  ⟨[21,10,8],0x1,0x0,39⟩,
  ⟨[21,10,9],0x1,0x0,40⟩,
  ⟨[21,10,10],0x1,0x0,41⟩,
  ⟨[21,11,7],0x1,0x0,42⟩]
def gateData58 : Array RowGate := #[
  ⟨[21,11,8],0x1,0x0,43⟩,
  ⟨[21,11,9],0x1,0x0,44⟩,
  ⟨[21,11,10],0x1,0x0,45⟩,
  ⟨[21,11,11],0x1,0x0,46⟩,
  ⟨[21,12,6],0x1,0x0,47⟩,
  ⟨[21,12,7],0x1,0x0,48⟩,
  ⟨[21,12,8],0x1,0x0,49⟩,
  ⟨[21,12,9],0x1,0x0,50⟩,
  ⟨[21,12,10],0x1,0x0,51⟩,
  ⟨[21,12,11],0x1,0x0,52⟩,
  ⟨[21,12,12],0x1,0x0,53⟩,
  ⟨[21,13,6],0x1,0x0,54⟩,
  ⟨[21,13,7],0x1,0x0,55⟩,
  ⟨[21,13,8],0x1,0x0,56⟩,
  ⟨[21,13,9],0x1,0x0,57⟩,
  ⟨[21,13,10],0x1,0x0,58⟩]
def gateData59 : Array RowGate := #[
  ⟨[21,13,11],0x1,0x0,59⟩,
  ⟨[21,13,12],0x1,0x0,60⟩,
  ⟨[21,13,13],0x1,0x0,61⟩,
  ⟨[21,14,6],0x1,0x0,62⟩,
  ⟨[21,14,7],0x1,0x0,63⟩,
  ⟨[21,14,8],0x1,0x0,64⟩,
  ⟨[21,14,9],0x1,0x0,65⟩,
  ⟨[21,14,10],0x1,0x0,66⟩,
  ⟨[21,14,11],0x1,0x0,67⟩,
  ⟨[21,14,12],0x1,0x0,68⟩,
  ⟨[21,14,13],0x1,0x0,69⟩,
  ⟨[21,14,14],0x1,0x0,70⟩,
  ⟨[21,15,5],0x1,0x0,71⟩,
  ⟨[21,15,6],0x1,0x0,72⟩,
  ⟨[21,15,7],0x1,0x0,73⟩,
  ⟨[21,15,8],0x1,0x0,74⟩]
def gateData60 : Array RowGate := #[
  ⟨[21,15,9],0x1,0x0,75⟩,
  ⟨[21,15,10],0x1,0x0,76⟩,
  ⟨[21,15,11],0x1,0x0,77⟩,
  ⟨[21,15,12],0x1,0x0,78⟩,
  ⟨[21,15,13],0x1,0x0,79⟩,
  ⟨[21,15,14],0x1,0x0,80⟩,
  ⟨[21,15,15],0x1,0x0,81⟩,
  ⟨[21,16,5],0x1,0x0,82⟩,
  ⟨[21,16,6],0x1,0x0,83⟩,
  ⟨[21,16,7],0x1,0x0,84⟩,
  ⟨[21,16,8],0x1,0x0,85⟩,
  ⟨[21,16,9],0x1,0x0,86⟩,
  ⟨[21,16,10],0x1,0x0,87⟩,
  ⟨[21,16,11],0x1,0x0,88⟩,
  ⟨[21,16,12],0x1,0x0,89⟩,
  ⟨[21,16,13],0x1,0x0,90⟩]
def gateData61 : Array RowGate := #[
  ⟨[21,16,14],0x1,0x0,91⟩,
  ⟨[21,17,5],0x1,0x0,94⟩,
  ⟨[21,17,6],0x1,0x0,95⟩,
  ⟨[21,17,7],0x1,0x0,96⟩,
  ⟨[21,17,8],0x1,0x0,97⟩,
  ⟨[21,17,9],0x1,0x0,98⟩,
  ⟨[21,17,10],0x1,0x0,99⟩,
  ⟨[21,17,11],0x1,0x0,100⟩,
  ⟨[21,17,12],0x1,0x0,101⟩,
  ⟨[21,17,13],0x1,0x0,102⟩,
  ⟨[21,18,4],0x1,0x0,107⟩,
  ⟨[21,18,5],0x1,0x0,108⟩,
  ⟨[21,18,6],0x1,0x0,109⟩,
  ⟨[21,18,7],0x1,0x0,110⟩,
  ⟨[21,18,8],0x1,0x0,111⟩,
  ⟨[21,18,9],0x1,0x0,112⟩]
def gateData62 : Array RowGate := #[
  ⟨[21,18,10],0x1,0x0,113⟩,
  ⟨[21,18,11],0x1,0x0,114⟩,
  ⟨[21,18,12],0x1,0x0,115⟩,
  ⟨[21,19,4],0x1,0x0,122⟩,
  ⟨[21,19,5],0x1,0x0,123⟩,
  ⟨[21,19,6],0x1,0x0,124⟩,
  ⟨[21,19,7],0x1,0x0,125⟩,
  ⟨[21,19,8],0x1,0x0,126⟩,
  ⟨[21,19,9],0x1,0x0,127⟩,
  ⟨[21,19,10],0x1,0x0,128⟩,
  ⟨[21,19,11],0x1,0x0,129⟩,
  ⟨[21,20,4],0x1,0x0,138⟩,
  ⟨[21,20,5],0x1,0x0,139⟩,
  ⟨[21,20,6],0x1,0x0,140⟩,
  ⟨[21,20,7],0x1,0x0,141⟩,
  ⟨[21,20,8],0x1,0x0,142⟩]
def gateData63 : Array RowGate := #[
  ⟨[21,20,9],0x1,0x0,143⟩,
  ⟨[21,20,10],0x1,0x0,144⟩,
  ⟨[21,21,4],0x1,0x0,155⟩,
  ⟨[21,21,5],0x1,0x0,156⟩,
  ⟨[21,21,6],0x1,0x0,157⟩,
  ⟨[21,21,7],0x1,0x0,158⟩,
  ⟨[21,21,8],0x1,0x0,159⟩,
  ⟨[21,21,9],0x1,0x0,160⟩,
  ⟨[22,9,8],0x1,0x0,37⟩,
  ⟨[22,9,9],0x1,0x0,38⟩,
  ⟨[22,10,8],0x1,0x0,39⟩,
  ⟨[22,10,9],0x1,0x0,40⟩,
  ⟨[22,10,10],0x1,0x0,41⟩,
  ⟨[22,11,7],0x1,0x0,42⟩,
  ⟨[22,11,8],0x1,0x0,43⟩,
  ⟨[22,11,9],0x1,0x0,44⟩]
def gateData64 : Array RowGate := #[
  ⟨[22,11,10],0x1,0x0,45⟩,
  ⟨[22,11,11],0x1,0x0,46⟩,
  ⟨[22,12,6],0x1,0x0,47⟩,
  ⟨[22,12,7],0x1,0x0,48⟩,
  ⟨[22,12,8],0x1,0x0,49⟩,
  ⟨[22,12,9],0x1,0x0,50⟩,
  ⟨[22,12,10],0x1,0x0,51⟩,
  ⟨[22,12,11],0x1,0x0,52⟩,
  ⟨[22,12,12],0x1,0x0,53⟩,
  ⟨[22,13,6],0x1,0x0,54⟩,
  ⟨[22,13,7],0x1,0x0,55⟩,
  ⟨[22,13,8],0x1,0x0,56⟩,
  ⟨[22,13,9],0x1,0x0,57⟩,
  ⟨[22,13,10],0x1,0x0,58⟩,
  ⟨[22,13,11],0x1,0x0,59⟩,
  ⟨[22,13,12],0x1,0x0,60⟩]
def gateData65 : Array RowGate := #[
  ⟨[22,13,13],0x1,0x0,61⟩,
  ⟨[22,14,6],0x1,0x0,62⟩,
  ⟨[22,14,7],0x1,0x0,63⟩,
  ⟨[22,14,8],0x1,0x0,64⟩,
  ⟨[22,14,9],0x1,0x0,65⟩,
  ⟨[22,14,10],0x1,0x0,66⟩,
  ⟨[22,14,11],0x1,0x0,67⟩,
  ⟨[22,14,12],0x1,0x0,68⟩,
  ⟨[22,14,13],0x1,0x0,69⟩,
  ⟨[22,14,14],0x1,0x0,70⟩,
  ⟨[22,15,5],0x1,0x0,71⟩,
  ⟨[22,15,6],0x1,0x0,72⟩,
  ⟨[22,15,7],0x1,0x0,73⟩,
  ⟨[22,15,8],0x1,0x0,74⟩,
  ⟨[22,15,9],0x1,0x0,75⟩,
  ⟨[22,15,10],0x1,0x0,76⟩]
def gateData66 : Array RowGate := #[
  ⟨[22,15,11],0x1,0x0,77⟩,
  ⟨[22,15,12],0x1,0x0,78⟩,
  ⟨[22,15,13],0x1,0x0,79⟩,
  ⟨[22,16,5],0x1,0x0,82⟩,
  ⟨[22,16,6],0x1,0x0,83⟩,
  ⟨[22,16,7],0x1,0x0,84⟩,
  ⟨[22,16,8],0x1,0x0,85⟩,
  ⟨[22,16,9],0x1,0x0,86⟩,
  ⟨[22,16,10],0x1,0x0,87⟩,
  ⟨[22,16,11],0x1,0x0,88⟩,
  ⟨[22,16,12],0x1,0x0,89⟩,
  ⟨[22,17,5],0x1,0x0,94⟩,
  ⟨[22,17,6],0x1,0x0,95⟩,
  ⟨[22,17,7],0x1,0x0,96⟩,
  ⟨[22,17,8],0x1,0x0,97⟩,
  ⟨[22,17,9],0x1,0x0,98⟩]
def gateData67 : Array RowGate := #[
  ⟨[22,17,10],0x1,0x0,99⟩,
  ⟨[22,17,11],0x1,0x0,100⟩,
  ⟨[22,18,4],0x1,0x0,107⟩,
  ⟨[22,18,5],0x1,0x0,108⟩,
  ⟨[22,18,6],0x1,0x0,109⟩,
  ⟨[22,18,7],0x1,0x0,110⟩,
  ⟨[22,18,8],0x1,0x0,111⟩,
  ⟨[22,18,9],0x1,0x0,112⟩,
  ⟨[22,18,10],0x1,0x0,113⟩,
  ⟨[22,19,4],0x1,0x0,122⟩,
  ⟨[22,19,5],0x1,0x0,123⟩,
  ⟨[22,19,6],0x1,0x0,124⟩,
  ⟨[22,19,7],0x1,0x0,125⟩,
  ⟨[22,19,8],0x1,0x0,126⟩,
  ⟨[22,19,9],0x1,0x0,127⟩,
  ⟨[22,20,4],0x1,0x0,138⟩]
def gateData68 : Array RowGate := #[
  ⟨[22,20,5],0x1,0x0,139⟩,
  ⟨[22,20,6],0x1,0x0,140⟩,
  ⟨[22,20,7],0x1,0x0,141⟩,
  ⟨[22,20,8],0x1,0x0,142⟩,
  ⟨[22,21,4],0x1,0x0,155⟩,
  ⟨[22,21,5],0x1,0x0,156⟩,
  ⟨[22,21,6],0x1,0x0,157⟩,
  ⟨[22,21,7],0x1,0x0,158⟩,
  ⟨[22,22,4],0x1,0x0,173⟩,
  ⟨[22,22,5],0x1,0x0,174⟩,
  ⟨[22,22,6],0x1,0x0,175⟩,
  ⟨[23,9,8],0x1,0x0,37⟩,
  ⟨[23,9,9],0x1,0x0,38⟩,
  ⟨[23,10,8],0x1,0x0,39⟩,
  ⟨[23,10,9],0x1,0x0,40⟩,
  ⟨[23,10,10],0x1,0x0,41⟩]
def gateData69 : Array RowGate := #[
  ⟨[23,11,7],0x1,0x0,42⟩,
  ⟨[23,11,8],0x1,0x0,43⟩,
  ⟨[23,11,9],0x1,0x0,44⟩,
  ⟨[23,11,10],0x1,0x0,45⟩,
  ⟨[23,11,11],0x1,0x0,46⟩,
  ⟨[23,12,6],0x1,0x0,47⟩,
  ⟨[23,12,7],0x1,0x0,48⟩,
  ⟨[23,12,8],0x1,0x0,49⟩,
  ⟨[23,12,9],0x1,0x0,50⟩,
  ⟨[23,12,10],0x1,0x0,51⟩,
  ⟨[23,12,11],0x1,0x0,52⟩,
  ⟨[23,12,12],0x1,0x0,53⟩,
  ⟨[23,13,6],0x1,0x0,54⟩,
  ⟨[23,13,7],0x1,0x0,55⟩,
  ⟨[23,13,8],0x1,0x0,56⟩,
  ⟨[23,13,9],0x1,0x0,57⟩]
def gateData70 : Array RowGate := #[
  ⟨[23,13,10],0x1,0x0,58⟩,
  ⟨[23,13,11],0x1,0x0,59⟩,
  ⟨[23,13,12],0x1,0x0,60⟩,
  ⟨[23,13,13],0x1,0x0,61⟩,
  ⟨[23,14,6],0x1,0x0,62⟩,
  ⟨[23,14,7],0x1,0x0,63⟩,
  ⟨[23,14,8],0x1,0x0,64⟩,
  ⟨[23,14,9],0x1,0x0,65⟩,
  ⟨[23,14,10],0x1,0x0,66⟩,
  ⟨[23,14,11],0x1,0x0,67⟩,
  ⟨[23,14,12],0x1,0x0,68⟩,
  ⟨[23,15,5],0x1,0x0,71⟩,
  ⟨[23,15,6],0x1,0x0,72⟩,
  ⟨[23,15,7],0x1,0x0,73⟩,
  ⟨[23,15,8],0x1,0x0,74⟩,
  ⟨[23,15,9],0x1,0x0,75⟩]
def gateData71 : Array RowGate := #[
  ⟨[23,15,10],0x1,0x0,76⟩,
  ⟨[23,15,11],0x1,0x0,77⟩,
  ⟨[23,16,5],0x1,0x0,82⟩,
  ⟨[23,16,6],0x1,0x0,83⟩,
  ⟨[23,16,7],0x1,0x0,84⟩,
  ⟨[23,16,8],0x1,0x0,85⟩,
  ⟨[23,16,9],0x1,0x0,86⟩,
  ⟨[23,16,10],0x1,0x0,87⟩,
  ⟨[23,17,5],0x1,0x0,94⟩,
  ⟨[23,17,6],0x1,0x0,95⟩,
  ⟨[23,17,7],0x1,0x0,96⟩,
  ⟨[23,17,8],0x1,0x0,97⟩,
  ⟨[23,17,9],0x1,0x0,98⟩,
  ⟨[23,18,4],0x1,0x0,107⟩,
  ⟨[23,18,5],0x1,0x0,108⟩,
  ⟨[23,18,6],0x1,0x0,109⟩]
def gateData72 : Array RowGate := #[
  ⟨[23,18,7],0x1,0x0,110⟩,
  ⟨[23,18,8],0x1,0x0,111⟩,
  ⟨[23,19,4],0x1,0x0,122⟩,
  ⟨[23,19,5],0x1,0x0,123⟩,
  ⟨[23,19,6],0x1,0x0,124⟩,
  ⟨[23,19,7],0x1,0x0,125⟩,
  ⟨[23,20,4],0x1,0x0,138⟩,
  ⟨[23,20,5],0x1,0x0,139⟩,
  ⟨[23,20,6],0x1,0x0,140⟩,
  ⟨[23,21,4],0x1,0x0,155⟩,
  ⟨[23,21,5],0x1,0x0,156⟩,
  ⟨[23,22,4],0x1,0x0,173⟩,
  ⟨[24,9,8],0x1,0x0,37⟩,
  ⟨[24,9,9],0x1,0x0,38⟩,
  ⟨[24,10,8],0x1,0x0,39⟩,
  ⟨[24,10,9],0x1,0x0,40⟩]
def gateData73 : Array RowGate := #[
  ⟨[24,10,10],0x1,0x0,41⟩,
  ⟨[24,11,7],0x1,0x0,42⟩,
  ⟨[24,11,8],0x1,0x0,43⟩,
  ⟨[24,11,9],0x1,0x0,44⟩,
  ⟨[24,11,10],0x1,0x0,45⟩,
  ⟨[24,11,11],0x1,0x0,46⟩,
  ⟨[24,12,6],0x1,0x0,47⟩,
  ⟨[24,12,7],0x1,0x0,48⟩,
  ⟨[24,12,8],0x1,0x0,49⟩,
  ⟨[24,12,9],0x1,0x0,50⟩,
  ⟨[24,12,10],0x1,0x0,51⟩,
  ⟨[24,12,11],0x1,0x0,52⟩,
  ⟨[24,12,12],0x1,0x0,53⟩,
  ⟨[24,13,6],0x1,0x0,54⟩,
  ⟨[24,13,7],0x1,0x0,55⟩,
  ⟨[24,13,8],0x1,0x0,56⟩]
def gateData74 : Array RowGate := #[
  ⟨[24,13,9],0x1,0x0,57⟩,
  ⟨[24,13,10],0x1,0x0,58⟩,
  ⟨[24,13,11],0x1,0x0,59⟩,
  ⟨[24,14,6],0x1,0x0,62⟩,
  ⟨[24,14,7],0x1,0x0,63⟩,
  ⟨[24,14,8],0x1,0x0,64⟩,
  ⟨[24,14,9],0x1,0x0,65⟩,
  ⟨[24,14,10],0x1,0x0,66⟩,
  ⟨[24,15,5],0x1,0x0,71⟩,
  ⟨[24,15,6],0x1,0x0,72⟩,
  ⟨[24,15,7],0x1,0x0,73⟩,
  ⟨[24,15,8],0x1,0x0,74⟩,
  ⟨[24,15,9],0x1,0x0,75⟩,
  ⟨[24,16,5],0x1,0x0,82⟩,
  ⟨[24,16,6],0x1,0x0,83⟩,
  ⟨[24,16,7],0x1,0x0,84⟩]
def gateData75 : Array RowGate := #[
  ⟨[24,16,8],0x1,0x0,85⟩,
  ⟨[24,17,5],0x1,0x0,94⟩,
  ⟨[24,17,6],0x1,0x0,95⟩,
  ⟨[24,17,7],0x1,0x0,96⟩,
  ⟨[24,18,4],0x1,0x0,107⟩,
  ⟨[24,18,5],0x1,0x0,108⟩,
  ⟨[24,18,6],0x1,0x0,109⟩,
  ⟨[24,19,4],0x1,0x0,122⟩,
  ⟨[24,19,5],0x1,0x0,123⟩,
  ⟨[24,20,4],0x1,0x0,138⟩,
  ⟨[24,24,24],0x1,0x0,233⟩,
  ⟨[25,9,8],0x1,0x0,37⟩,
  ⟨[25,9,9],0x1,0x0,38⟩,
  ⟨[25,10,8],0x1,0x0,39⟩,
  ⟨[25,10,9],0x1,0x0,40⟩,
  ⟨[25,10,10],0x1,0x0,41⟩]
def gateData76 : Array RowGate := #[
  ⟨[25,11,7],0x1,0x0,42⟩,
  ⟨[25,11,8],0x1,0x0,43⟩,
  ⟨[25,11,9],0x1,0x0,44⟩,
  ⟨[25,11,10],0x1,0x0,45⟩,
  ⟨[25,11,11],0x1,0x0,46⟩,
  ⟨[25,12,6],0x1,0x0,47⟩,
  ⟨[25,12,7],0x1,0x0,48⟩,
  ⟨[25,12,8],0x1,0x0,49⟩,
  ⟨[25,12,9],0x1,0x0,50⟩,
  ⟨[25,12,10],0x1,0x0,51⟩,
  ⟨[25,13,6],0x1,0x0,54⟩,
  ⟨[25,13,7],0x1,0x0,55⟩,
  ⟨[25,13,8],0x1,0x0,56⟩,
  ⟨[25,13,9],0x1,0x0,57⟩,
  ⟨[25,14,6],0x1,0x0,62⟩,
  ⟨[25,14,7],0x1,0x0,63⟩]
def gateData77 : Array RowGate := #[
  ⟨[25,14,8],0x1,0x0,64⟩,
  ⟨[25,15,5],0x1,0x0,71⟩,
  ⟨[25,15,6],0x1,0x0,72⟩,
  ⟨[25,15,7],0x1,0x0,73⟩,
  ⟨[25,16,5],0x1,0x0,82⟩,
  ⟨[25,16,6],0x1,0x0,83⟩,
  ⟨[25,17,5],0x1,0x0,94⟩,
  ⟨[25,18,4],0x1,0x0,107⟩,
  ⟨[25,24,23],0x1,0x0,232⟩,
  ⟨[25,25,22],0x1,0x0,253⟩,
  ⟨[26,9,8],0x1,0x0,37⟩,
  ⟨[26,9,9],0x1,0x0,38⟩,
  ⟨[26,10,8],0x1,0x0,39⟩,
  ⟨[26,10,9],0x1,0x0,40⟩,
  ⟨[26,10,10],0x1,0x0,41⟩,
  ⟨[26,11,7],0x1,0x0,42⟩]
def gateData78 : Array RowGate := #[
  ⟨[26,11,8],0x1,0x0,43⟩,
  ⟨[26,11,9],0x1,0x0,44⟩,
  ⟨[26,12,6],0x1,0x0,47⟩,
  ⟨[26,12,7],0x1,0x0,48⟩,
  ⟨[26,12,8],0x1,0x0,49⟩,
  ⟨[26,13,6],0x1,0x0,54⟩,
  ⟨[26,13,7],0x1,0x0,55⟩,
  ⟨[26,14,6],0x1,0x0,62⟩,
  ⟨[26,15,5],0x1,0x0,71⟩,
  ⟨[26,23,23],0x1,0x0,211⟩,
  ⟨[26,24,22],0x1,0x0,231⟩,
  ⟨[26,25,21],0x1,0x0,252⟩,
  ⟨[26,26,20],0x1,0x0,271⟩,
  ⟨[27,9,8],0x1,0x0,37⟩,
  ⟨[27,9,9],0x1,0x0,38⟩,
  ⟨[27,10,8],0x1,0x0,39⟩]
def gateData79 : Array RowGate := #[
  ⟨[27,11,7],0x1,0x0,42⟩,
  ⟨[27,12,6],0x1,0x0,47⟩,
  ⟨[27,23,22],0x1,0x0,210⟩,
  ⟨[27,24,21],0x1,0x0,230⟩,
  ⟨[27,25,20],0x1,0x0,251⟩,
  ⟨[27,26,19],0x1,0x0,270⟩,
  ⟨[27,27,18],0x1,0x0,287⟩,
  ⟨[28,22,22],0x1,0x0,191⟩,
  ⟨[28,23,21],0x1,0x0,209⟩,
  ⟨[28,24,20],0x1,0x0,229⟩,
  ⟨[28,25,19],0x1,0x0,250⟩,
  ⟨[28,26,18],0x1,0x0,269⟩,
  ⟨[28,27,17],0x1,0x0,286⟩,
  ⟨[28,28,16],0x1,0x0,301⟩,
  ⟨[29,22,21],0x1,0x0,190⟩,
  ⟨[29,23,20],0x1,0x0,208⟩]
def gateData80 : Array RowGate := #[
  ⟨[29,24,19],0x1,0x0,228⟩,
  ⟨[29,25,18],0x1,0x0,249⟩,
  ⟨[29,26,17],0x1,0x0,268⟩,
  ⟨[29,27,16],0x1,0x0,285⟩,
  ⟨[29,28,15],0x1,0x0,300⟩,
  ⟨[29,29,14],0x1,0x0,313⟩,
  ⟨[30,21,21],0x1,0x0,172⟩,
  ⟨[30,22,20],0x1,0x0,189⟩,
  ⟨[30,23,19],0x1,0x0,207⟩,
  ⟨[30,24,18],0x1,0x0,227⟩,
  ⟨[30,25,17],0x1,0x0,248⟩,
  ⟨[30,26,16],0x1,0x0,267⟩,
  ⟨[30,27,15],0x1,0x0,284⟩,
  ⟨[30,28,14],0x1,0x0,299⟩,
  ⟨[30,29,13],0x1,0x0,312⟩,
  ⟨[30,30,12],0x1,0x0,323⟩]
def gateData81 : Array RowGate := #[
  ⟨[31,21,20],0x1,0x0,171⟩,
  ⟨[31,22,19],0x1,0x0,188⟩,
  ⟨[31,23,18],0x1,0x0,206⟩,
  ⟨[31,24,17],0x1,0x0,226⟩,
  ⟨[31,25,16],0x1,0x0,247⟩,
  ⟨[31,26,15],0x1,0x0,266⟩,
  ⟨[31,27,14],0x1,0x0,283⟩,
  ⟨[31,28,13],0x1,0x0,298⟩,
  ⟨[31,29,12],0x1,0x0,311⟩,
  ⟨[31,30,11],0x1,0x0,322⟩,
  ⟨[31,31,10],0x1,0x0,331⟩,
  ⟨[32,20,20],0x1,0x0,154⟩,
  ⟨[32,21,19],0x1,0x0,170⟩,
  ⟨[32,22,18],0x1,0x0,187⟩,
  ⟨[32,23,17],0x1,0x0,205⟩,
  ⟨[32,24,16],0x1,0x0,225⟩]
def gateData82 : Array RowGate := #[
  ⟨[32,25,15],0x1,0x0,246⟩,
  ⟨[32,26,14],0x1,0x0,265⟩,
  ⟨[32,27,13],0x1,0x0,282⟩,
  ⟨[32,28,12],0x1,0x0,297⟩,
  ⟨[32,29,11],0x1,0x0,310⟩,
  ⟨[32,30,10],0x1,0x0,321⟩,
  ⟨[32,31,9],0x1,0x0,330⟩,
  ⟨[32,32,8],0x1,0x0,337⟩,
  ⟨[33,20,19],0x1,0x0,153⟩,
  ⟨[33,21,18],0x1,0x0,169⟩,
  ⟨[33,22,17],0x1,0x0,186⟩,
  ⟨[33,23,16],0x1,0x0,204⟩,
  ⟨[33,24,15],0x1,0x0,224⟩,
  ⟨[33,25,14],0x1,0x0,245⟩,
  ⟨[33,26,13],0x1,0x0,264⟩,
  ⟨[33,27,12],0x1,0x0,281⟩]
def gateData83 : Array RowGate := #[
  ⟨[33,28,11],0x1,0x0,296⟩,
  ⟨[33,29,10],0x1,0x0,309⟩,
  ⟨[33,30,9],0x1,0x0,320⟩,
  ⟨[33,31,8],0x1,0x0,329⟩,
  ⟨[33,32,7],0x1,0x0,336⟩,
  ⟨[33,33,6],0x1,0x0,341⟩,
  ⟨[34,19,19],0x1,0x0,137⟩,
  ⟨[34,20,18],0x1,0x0,152⟩,
  ⟨[34,21,17],0x1,0x0,168⟩,
  ⟨[34,22,16],0x1,0x0,185⟩,
  ⟨[34,23,15],0x1,0x0,203⟩,
  ⟨[34,24,14],0x1,0x0,223⟩,
  ⟨[34,25,13],0x1,0x0,244⟩,
  ⟨[34,26,12],0x1,0x0,263⟩,
  ⟨[34,27,11],0x1,0x0,280⟩,
  ⟨[34,28,10],0x1,0x0,295⟩]
def gateData84 : Array RowGate := #[
  ⟨[34,29,9],0x1,0x0,308⟩,
  ⟨[34,30,8],0x1,0x0,319⟩,
  ⟨[34,31,7],0x1,0x0,328⟩,
  ⟨[34,32,6],0x1,0x0,335⟩,
  ⟨[34,33,5],0x1,0x0,340⟩,
  ⟨[34,34,4],0x1,0x0,343⟩,
  ⟨[35,19,18],0x1,0x0,136⟩,
  ⟨[35,20,17],0x1,0x0,151⟩,
  ⟨[35,21,16],0x1,0x0,167⟩,
  ⟨[35,22,15],0x1,0x0,184⟩,
  ⟨[35,23,14],0x1,0x0,202⟩,
  ⟨[35,24,13],0x1,0x0,222⟩,
  ⟨[35,25,12],0x1,0x0,243⟩,
  ⟨[35,26,11],0x1,0x0,262⟩,
  ⟨[35,27,10],0x1,0x0,279⟩,
  ⟨[35,28,9],0x1,0x0,294⟩]
def gateData85 : Array RowGate := #[
  ⟨[35,29,8],0x1,0x0,307⟩,
  ⟨[35,30,7],0x1,0x0,318⟩,
  ⟨[35,31,6],0x1,0x0,327⟩,
  ⟨[35,32,5],0x1,0x0,334⟩,
  ⟨[35,33,4],0x1,0x0,339⟩,
  ⟨[35,34,3],0x1,0x0,342⟩,
  ⟨[36,18,18],0x1,0x0,121⟩,
  ⟨[36,19,17],0x1,0x0,135⟩,
  ⟨[36,20,16],0x1,0x0,150⟩,
  ⟨[36,21,15],0x1,0x0,166⟩,
  ⟨[36,22,14],0x1,0x0,183⟩,
  ⟨[36,23,13],0x1,0x0,201⟩,
  ⟨[36,24,12],0x1,0x0,221⟩,
  ⟨[36,25,11],0x1,0x0,242⟩,
  ⟨[36,26,10],0x1,0x0,261⟩,
  ⟨[36,27,9],0x1,0x0,278⟩]
def gateData86 : Array RowGate := #[
  ⟨[36,28,8],0x1,0x0,293⟩,
  ⟨[36,29,7],0x1,0x0,306⟩,
  ⟨[36,30,6],0x1,0x0,317⟩,
  ⟨[36,31,5],0x1,0x0,326⟩,
  ⟨[36,32,4],0x1,0x0,333⟩,
  ⟨[36,33,3],0x1,0x0,338⟩,
  ⟨[37,18,17],0x1,0x0,120⟩,
  ⟨[37,19,16],0x1,0x0,134⟩,
  ⟨[37,20,15],0x1,0x0,149⟩,
  ⟨[37,21,14],0x1,0x0,165⟩,
  ⟨[37,22,13],0x1,0x0,182⟩,
  ⟨[37,23,12],0x1,0x0,200⟩,
  ⟨[37,24,11],0x1,0x0,220⟩,
  ⟨[37,25,10],0x1,0x0,241⟩,
  ⟨[37,26,9],0x1,0x0,260⟩,
  ⟨[37,27,8],0x1,0x0,277⟩]
def gateData87 : Array RowGate := #[
  ⟨[37,28,7],0x1,0x0,292⟩,
  ⟨[37,29,6],0x1,0x0,305⟩,
  ⟨[37,30,5],0x1,0x0,316⟩,
  ⟨[37,31,4],0x1,0x0,325⟩,
  ⟨[37,32,3],0x1,0x0,332⟩,
  ⟨[38,17,17],0x1,0x0,106⟩,
  ⟨[38,18,16],0x1,0x0,119⟩,
  ⟨[38,19,15],0x1,0x0,133⟩,
  ⟨[38,20,14],0x1,0x0,148⟩,
  ⟨[38,21,13],0x1,0x0,164⟩,
  ⟨[38,22,12],0x1,0x0,181⟩,
  ⟨[38,23,11],0x1,0x0,199⟩,
  ⟨[38,24,10],0x1,0x0,219⟩,
  ⟨[38,25,9],0x1,0x0,240⟩,
  ⟨[38,26,8],0x1,0x0,259⟩,
  ⟨[38,27,7],0x1,0x0,276⟩]
def gateData88 : Array RowGate := #[
  ⟨[38,28,6],0x1,0x0,291⟩,
  ⟨[38,29,5],0x1,0x0,304⟩,
  ⟨[38,30,4],0x1,0x0,315⟩,
  ⟨[38,31,3],0x1,0x0,324⟩,
  ⟨[39,17,16],0x1,0x0,105⟩,
  ⟨[39,18,15],0x1,0x0,118⟩,
  ⟨[39,19,14],0x1,0x0,132⟩,
  ⟨[39,20,13],0x1,0x0,147⟩,
  ⟨[39,21,12],0x1,0x0,163⟩,
  ⟨[39,22,11],0x1,0x0,180⟩,
  ⟨[39,23,10],0x1,0x0,198⟩,
  ⟨[39,24,9],0x1,0x0,218⟩,
  ⟨[39,25,8],0x1,0x0,239⟩,
  ⟨[39,26,7],0x1,0x0,258⟩,
  ⟨[39,27,6],0x1,0x0,275⟩,
  ⟨[39,28,5],0x1,0x0,290⟩]
def gateData89 : Array RowGate := #[
  ⟨[39,29,4],0x1,0x0,303⟩,
  ⟨[39,30,3],0x1,0x0,314⟩,
  ⟨[40,16,16],0x1,0x0,93⟩,
  ⟨[40,17,15],0x1,0x0,104⟩,
  ⟨[40,18,14],0x1,0x0,117⟩,
  ⟨[40,19,13],0x1,0x0,131⟩,
  ⟨[40,20,12],0x1,0x0,146⟩,
  ⟨[40,21,11],0x1,0x0,162⟩,
  ⟨[40,22,10],0x1,0x0,179⟩,
  ⟨[40,23,9],0x1,0x0,197⟩,
  ⟨[40,24,8],0x1,0x0,217⟩,
  ⟨[40,25,7],0x1,0x0,238⟩,
  ⟨[40,26,6],0x1,0x0,257⟩,
  ⟨[40,27,5],0x1,0x0,274⟩,
  ⟨[40,28,4],0x1,0x0,289⟩,
  ⟨[40,29,3],0x1,0x0,302⟩]
def gateData90 : Array RowGate := #[
  ⟨[41,16,15],0x1,0x0,92⟩,
  ⟨[41,17,14],0x1,0x0,103⟩,
  ⟨[41,18,13],0x1,0x0,116⟩,
  ⟨[41,19,12],0x1,0x0,130⟩,
  ⟨[41,20,11],0x1,0x0,145⟩,
  ⟨[41,21,10],0x1,0x0,161⟩,
  ⟨[41,22,9],0x1,0x0,178⟩,
  ⟨[41,23,8],0x1,0x0,196⟩,
  ⟨[41,24,7],0x1,0x0,216⟩,
  ⟨[41,25,6],0x1,0x0,237⟩,
  ⟨[41,26,5],0x1,0x0,256⟩,
  ⟨[41,27,4],0x1,0x0,273⟩,
  ⟨[41,28,3],0x1,0x0,288⟩,
  ⟨[42,15,15],0x1,0x0,81⟩,
  ⟨[42,16,14],0x1,0x0,91⟩,
  ⟨[42,17,13],0x1,0x0,102⟩]
def gateData91 : Array RowGate := #[
  ⟨[42,18,12],0x1,0x0,115⟩,
  ⟨[42,19,11],0x1,0x0,129⟩,
  ⟨[42,20,10],0x1,0x0,144⟩,
  ⟨[42,21,9],0x1,0x0,160⟩,
  ⟨[42,22,8],0x1,0x0,177⟩,
  ⟨[42,23,7],0x1,0x0,195⟩,
  ⟨[42,24,6],0x1,0x0,215⟩,
  ⟨[42,25,5],0x1,0x0,236⟩,
  ⟨[42,26,4],0x1,0x0,255⟩,
  ⟨[42,27,3],0x1,0x0,272⟩,
  ⟨[43,15,14],0x1,0x0,80⟩,
  ⟨[43,16,13],0x1,0x0,90⟩,
  ⟨[43,17,12],0x1,0x0,101⟩,
  ⟨[43,18,11],0x1,0x0,114⟩,
  ⟨[43,19,10],0x1,0x0,128⟩,
  ⟨[43,20,9],0x1,0x0,143⟩]
def gateData92 : Array RowGate := #[
  ⟨[43,21,8],0x1,0x0,159⟩,
  ⟨[43,22,7],0x1,0x0,176⟩,
  ⟨[43,23,6],0x1,0x0,194⟩,
  ⟨[43,24,5],0x1,0x0,214⟩,
  ⟨[43,25,4],0x1,0x0,235⟩,
  ⟨[43,26,3],0x1,0x0,254⟩,
  ⟨[44,14,14],0x1,0x0,70⟩,
  ⟨[44,15,13],0x1,0x0,79⟩,
  ⟨[44,16,12],0x1,0x0,89⟩,
  ⟨[44,17,11],0x1,0x0,100⟩,
  ⟨[44,18,10],0x1,0x0,113⟩,
  ⟨[44,19,9],0x1,0x0,127⟩,
  ⟨[44,20,8],0x1,0x0,142⟩,
  ⟨[44,21,7],0x1,0x0,158⟩,
  ⟨[44,22,6],0x1,0x0,175⟩,
  ⟨[44,23,5],0x1,0x0,193⟩]
def gateData93 : Array RowGate := #[
  ⟨[44,24,4],0x1,0x0,213⟩,
  ⟨[44,25,3],0x1,0x0,234⟩,
  ⟨[45,14,13],0x1,0x0,69⟩,
  ⟨[45,15,12],0x1,0x0,78⟩,
  ⟨[45,16,11],0x1,0x0,88⟩,
  ⟨[45,17,10],0x1,0x0,99⟩,
  ⟨[45,18,9],0x1,0x0,112⟩,
  ⟨[45,19,8],0x1,0x0,126⟩,
  ⟨[45,20,7],0x1,0x0,141⟩,
  ⟨[45,21,6],0x1,0x0,157⟩,
  ⟨[45,22,5],0x1,0x0,174⟩,
  ⟨[45,23,4],0x1,0x0,192⟩,
  ⟨[45,24,3],0x1,0x0,212⟩,
  ⟨[46,13,13],0x1,0x0,61⟩,
  ⟨[46,14,12],0x1,0x0,68⟩,
  ⟨[46,15,11],0x1,0x0,77⟩]
def gateData94 : Array RowGate := #[
  ⟨[46,16,10],0x1,0x0,87⟩,
  ⟨[46,17,9],0x1,0x0,98⟩,
  ⟨[46,18,8],0x1,0x0,111⟩,
  ⟨[46,19,7],0x1,0x0,125⟩,
  ⟨[46,20,6],0x1,0x0,140⟩,
  ⟨[46,21,5],0x1,0x0,156⟩,
  ⟨[46,22,4],0x1,0x0,173⟩,
  ⟨[47,13,12],0x1,0x0,60⟩,
  ⟨[47,14,11],0x1,0x0,67⟩,
  ⟨[47,15,10],0x1,0x0,76⟩,
  ⟨[47,16,9],0x1,0x0,86⟩,
  ⟨[47,17,8],0x1,0x0,97⟩,
  ⟨[47,18,7],0x1,0x0,110⟩,
  ⟨[47,19,6],0x1,0x0,124⟩,
  ⟨[47,20,5],0x1,0x0,139⟩,
  ⟨[47,21,4],0x1,0x0,155⟩]
def gateData95 : Array RowGate := #[
  ⟨[48,12,12],0x1,0x0,53⟩,
  ⟨[48,13,11],0x1,0x0,59⟩,
  ⟨[48,14,10],0x1,0x0,66⟩,
  ⟨[48,15,9],0x1,0x0,75⟩,
  ⟨[48,16,8],0x1,0x0,85⟩,
  ⟨[48,17,7],0x1,0x0,96⟩,
  ⟨[48,18,6],0x1,0x0,109⟩,
  ⟨[48,19,5],0x1,0x0,123⟩,
  ⟨[48,20,4],0x1,0x0,138⟩,
  ⟨[49,12,11],0x1,0x0,52⟩,
  ⟨[49,13,10],0x1,0x0,58⟩,
  ⟨[49,14,9],0x1,0x0,65⟩,
  ⟨[49,15,8],0x1,0x0,74⟩,
  ⟨[49,16,7],0x1,0x0,84⟩,
  ⟨[49,17,6],0x1,0x0,95⟩,
  ⟨[49,18,5],0x1,0x0,108⟩]
def gateData96 : Array RowGate := #[
  ⟨[49,19,4],0x1,0x0,122⟩,
  ⟨[50,11,11],0x1,0x0,46⟩,
  ⟨[50,12,10],0x1,0x0,51⟩,
  ⟨[50,13,9],0x1,0x0,57⟩,
  ⟨[50,14,8],0x1,0x0,64⟩,
  ⟨[50,15,7],0x1,0x0,73⟩,
  ⟨[50,16,6],0x1,0x0,83⟩,
  ⟨[50,17,5],0x1,0x0,94⟩,
  ⟨[50,18,4],0x1,0x0,107⟩,
  ⟨[51,11,10],0x1,0x0,45⟩,
  ⟨[51,12,9],0x1,0x0,50⟩,
  ⟨[51,13,8],0x1,0x0,56⟩,
  ⟨[51,14,7],0x1,0x0,63⟩,
  ⟨[51,15,6],0x1,0x0,72⟩,
  ⟨[51,16,5],0x1,0x0,82⟩,
  ⟨[52,10,10],0x1,0x0,41⟩]
def gateData97 : Array RowGate := #[
  ⟨[52,11,9],0x1,0x0,44⟩,
  ⟨[52,12,8],0x1,0x0,49⟩,
  ⟨[52,13,7],0x1,0x0,55⟩,
  ⟨[52,14,6],0x1,0x0,62⟩,
  ⟨[52,15,5],0x1,0x0,71⟩,
  ⟨[53,10,9],0x1,0x0,40⟩,
  ⟨[53,11,8],0x1,0x0,43⟩,
  ⟨[53,12,7],0x1,0x0,48⟩,
  ⟨[53,13,6],0x1,0x0,54⟩,
  ⟨[54,9,9],0x1,0x0,38⟩,
  ⟨[54,10,8],0x1,0x0,39⟩,
  ⟨[54,11,7],0x1,0x0,42⟩,
  ⟨[54,12,6],0x1,0x0,47⟩,
  ⟨[55,9,8],0x1,0x0,37⟩,
  ⟨[9,9,9,8],0x2147,0x984c00000000000000000000000000000000000000000000072190c8643200000000000000000000000000000000000000000040201008040201,379⟩,
  ⟨[9,9,9,9],0x2147,0xc84c00000000000000000000000000000000000000000000072390c8643200000000000000000000000000000000000000000040201008040201,380⟩]
def gateData98 : Array RowGate := #[
  ⟨[10,9,9,8],0x2106,0x984c00000000000000000000000000000000000000000000000190984c2600000000000000000000000000000000000000000000201008040201,379⟩,
  ⟨[10,9,9,9],0xc6,0xc84c2600000000000000000000000000000000000000000004401008040201,380⟩,
  ⟨[10,10,9,8],0x2106,0x2084c00000000000000000000000000000000000000000000000190c84c2600000000000000000000000000000000000000000000201008040201,381⟩,
  ⟨[10,10,9,9],0xc6,0xc8642600000000000000000000000000000000000000000004401008040201,382⟩,
  ⟨[10,10,10,8],0xc6,0xc8642600000000000000000000000000000000000000000004401008040201,383⟩,
  ⟨[10,10,10,9],0xc5,0xc8643200000000000000000000000000000000000000000000001008040201,384⟩,
  ⟨[10,10,10,10],0x84,0x643200000000000000000000000000000000000000000000000008040201,385⟩,
  ⟨[11,9,9,8],0xc6,0x984c2600000000000000000000000000000000000000000000201008040201,379⟩,
  ⟨[11,9,9,9],0xc5,0x984c2600000000000000000000000000000000000000000000001008040201,380⟩,
  ⟨[11,10,9,8],0xc5,0x984c2600000000000000000000000000000000000000000000001008040201,381⟩,
  ⟨[11,10,9,9],0xc5,0x2084c2600000000000000000000000000000000000000000000001008040201,382⟩,
  ⟨[11,10,10,8],0xc5,0x984c2600000000000000000000000000000000000000000000001008040201,383⟩,
  ⟨[11,10,10,9],0x4,0x8040201,384⟩,
  ⟨[11,10,10,10],0x4,0x8040201,385⟩,
  ⟨[11,11,9,8],0xc5,0x984c2600000000000000000000000000000000000000000000001008040201,386⟩,
  ⟨[11,11,9,9],0x4,0x8040201,387⟩]
def gateData99 : Array RowGate := #[
  ⟨[11,11,10,8],0x4,0x8040201,388⟩,
  ⟨[11,11,10,9],0x4,0x8040201,389⟩,
  ⟨[11,11,10,10],0x4,0x110040201,390⟩,
  ⟨[11,11,11,7],0x4,0x8040201,391⟩,
  ⟨[11,11,11,8],0x4,0x8040201,392⟩,
  ⟨[11,11,11,9],0x4,0x8040201,393⟩,
  ⟨[11,11,11,10],0x3,0x40201,394⟩,
  ⟨[11,11,11,11],0x3,0x40201,395⟩,
  ⟨[12,9,9,8],0x5,0x1008040201,379⟩,
  ⟨[12,9,9,9],0x4,0x8040201,380⟩,
  ⟨[12,10,9,8],0x4,0x8040201,381⟩,
  ⟨[12,10,9,9],0x4,0x8040201,382⟩,
  ⟨[12,10,10,8],0x4,0x8040201,383⟩,
  ⟨[12,10,10,9],0x4,0x8040201,384⟩,
  ⟨[12,10,10,10],0x4,0x8040201,385⟩,
  ⟨[12,11,9,8],0x4,0x8040201,386⟩]
def gateData100 : Array RowGate := #[
  ⟨[12,11,9,9],0x4,0x8040201,387⟩,
  ⟨[12,11,10,8],0x4,0x8040201,388⟩,
  ⟨[12,11,10,9],0x4,0x8040201,389⟩,
  ⟨[12,11,10,10],0x3,0x40201,390⟩,
  ⟨[12,11,11,7],0x4,0x8040201,391⟩,
  ⟨[12,11,11,8],0x4,0x8040201,392⟩,
  ⟨[12,11,11,9],0x3,0x40201,393⟩,
  ⟨[12,11,11,10],0x3,0x40201,394⟩,
  ⟨[12,11,11,11],0x3,0x40201,395⟩,
  ⟨[12,12,9,8],0x4,0x8040201,396⟩,
  ⟨[12,12,9,9],0x4,0x8040201,397⟩,
  ⟨[12,12,10,8],0x4,0x8040201,398⟩,
  ⟨[12,12,10,9],0x3,0x40201,399⟩,
  ⟨[12,12,10,10],0x3,0x40201,400⟩,
  ⟨[12,12,11,7],0x4,0x8040201,401⟩,
  ⟨[12,12,11,8],0x3,0x40201,402⟩]
def gateData101 : Array RowGate := #[
  ⟨[12,12,11,9],0x3,0x40201,403⟩,
  ⟨[12,12,11,10],0x3,0x40201,404⟩,
  ⟨[12,12,11,11],0x3,0x40201,405⟩,
  ⟨[12,12,12,6],0x4,0x8040201,406⟩,
  ⟨[12,12,12,7],0x3,0x40201,407⟩,
  ⟨[12,12,12,8],0x3,0x40201,408⟩,
  ⟨[12,12,12,9],0x3,0x40201,409⟩,
  ⟨[12,12,12,10],0x3,0x40201,410⟩,
  ⟨[12,12,12,11],0x3,0x40201,411⟩,
  ⟨[12,12,12,12],0x3,0x1280201,412⟩,
  ⟨[13,9,9,8],0x4,0x8040201,379⟩,
  ⟨[13,9,9,9],0x4,0x8040201,380⟩,
  ⟨[13,10,9,8],0x4,0x8040201,381⟩,
  ⟨[13,10,9,9],0x4,0x8040201,382⟩,
  ⟨[13,10,10,8],0x4,0x8040201,383⟩,
  ⟨[13,10,10,9],0x4,0x8040201,384⟩]
def gateData102 : Array RowGate := #[
  ⟨[13,10,10,10],0x3,0x40201,385⟩,
  ⟨[13,11,9,8],0x4,0x8040201,386⟩,
  ⟨[13,11,9,9],0x4,0x8040201,387⟩,
  ⟨[13,11,10,8],0x4,0x8040201,388⟩,
  ⟨[13,11,10,9],0x3,0x40201,389⟩,
  ⟨[13,11,10,10],0x3,0x40201,390⟩,
  ⟨[13,11,11,7],0x4,0x8040201,391⟩,
  ⟨[13,11,11,8],0x3,0x40201,392⟩,
  ⟨[13,11,11,9],0x3,0x40201,393⟩,
  ⟨[13,11,11,10],0x3,0x40201,394⟩,
  ⟨[13,11,11,11],0x3,0x40201,395⟩,
  ⟨[13,12,9,8],0x4,0x8040201,396⟩,
  ⟨[13,12,9,9],0x3,0x40201,397⟩,
  ⟨[13,12,10,8],0x3,0x40201,398⟩,
  ⟨[13,12,10,9],0x3,0x40201,399⟩,
  ⟨[13,12,10,10],0x3,0x40201,400⟩]
def gateData103 : Array RowGate := #[
  ⟨[13,12,11,7],0x3,0x40201,401⟩,
  ⟨[13,12,11,8],0x3,0x40201,402⟩,
  ⟨[13,12,11,9],0x3,0x40201,403⟩,
  ⟨[13,12,11,10],0x3,0x40201,404⟩,
  ⟨[13,12,11,11],0x1,0x1,405⟩,
  ⟨[13,12,12,6],0x3,0x40201,406⟩,
  ⟨[13,12,12,7],0x3,0x40201,407⟩,
  ⟨[13,12,12,8],0x3,0x40201,408⟩,
  ⟨[13,12,12,9],0x3,0x40201,409⟩,
  ⟨[13,12,12,10],0x1,0x1,410⟩,
  ⟨[13,12,12,11],0x1,0x1,411⟩,
  ⟨[13,12,12,12],0x1,0x1,412⟩,
  ⟨[13,13,9,8],0x3,0x40201,413⟩,
  ⟨[13,13,9,9],0x3,0x40201,414⟩,
  ⟨[13,13,10,8],0x3,0x40201,415⟩,
  ⟨[13,13,10,9],0x3,0x40201,416⟩]
def gateData104 : Array RowGate := #[
  ⟨[13,13,10,10],0x3,0x40201,417⟩,
  ⟨[13,13,11,7],0x3,0x40201,418⟩,
  ⟨[13,13,11,8],0x3,0x40201,419⟩,
  ⟨[13,13,11,9],0x3,0x40201,420⟩,
  ⟨[13,13,11,10],0x1,0x1,421⟩,
  ⟨[13,13,11,11],0x1,0x1,422⟩,
  ⟨[13,13,12,6],0x3,0x40201,423⟩,
  ⟨[13,13,12,7],0x3,0x40201,424⟩,
  ⟨[13,13,12,8],0x3,0x40201,425⟩,
  ⟨[13,13,12,9],0x1,0x1,426⟩,
  ⟨[13,13,12,10],0x1,0x1,427⟩,
  ⟨[13,13,12,11],0x1,0x1,428⟩,
  ⟨[13,13,12,12],0x1,0x1,429⟩,
  ⟨[13,13,13,6],0x3,0x40201,430⟩,
  ⟨[13,13,13,7],0x3,0x40201,431⟩,
  ⟨[13,13,13,8],0x1,0x1,432⟩]
def gateData105 : Array RowGate := #[
  ⟨[13,13,13,9],0x1,0x1,433⟩,
  ⟨[13,13,13,10],0x1,0x1,434⟩,
  ⟨[13,13,13,11],0x1,0x1,435⟩,
  ⟨[13,13,13,12],0x1,0x1,436⟩,
  ⟨[13,13,13,13],0x1,0x1,437⟩,
  ⟨[14,9,9,8],0x4,0x8040201,379⟩,
  ⟨[14,9,9,9],0x4,0x8040201,380⟩,
  ⟨[14,10,9,8],0x4,0x8040201,381⟩,
  ⟨[14,10,9,9],0x4,0x8040201,382⟩,
  ⟨[14,10,10,8],0x4,0x8040201,383⟩,
  ⟨[14,10,10,9],0x3,0x40201,384⟩,
  ⟨[14,10,10,10],0x3,0x40201,385⟩,
  ⟨[14,11,9,8],0x4,0x8040201,386⟩,
  ⟨[14,11,9,9],0x3,0x40201,387⟩,
  ⟨[14,11,10,8],0x3,0x40201,388⟩,
  ⟨[14,11,10,9],0x3,0x40201,389⟩]
def gateData106 : Array RowGate := #[
  ⟨[14,11,10,10],0x1,0x1,390⟩,
  ⟨[14,11,11,7],0x3,0x40201,391⟩,
  ⟨[14,11,11,8],0x3,0x40201,392⟩,
  ⟨[14,11,11,9],0x1,0x1,393⟩,
  ⟨[14,11,11,10],0x1,0x1,394⟩,
  ⟨[14,11,11,11],0x1,0x1,395⟩,
  ⟨[14,12,9,8],0x3,0x40201,396⟩,
  ⟨[14,12,9,9],0x3,0x40201,397⟩,
  ⟨[14,12,10,8],0x3,0x40201,398⟩,
  ⟨[14,12,10,9],0x1,0x1,399⟩,
  ⟨[14,12,10,10],0x1,0x1,400⟩,
  ⟨[14,12,11,7],0x3,0x40201,401⟩,
  ⟨[14,12,11,8],0x1,0x1,402⟩,
  ⟨[14,12,11,9],0x1,0x1,403⟩,
  ⟨[14,12,11,10],0x1,0x1,404⟩,
  ⟨[14,12,11,11],0x1,0x1,405⟩]
def gateData107 : Array RowGate := #[
  ⟨[14,12,12,6],0x3,0x40201,406⟩,
  ⟨[14,12,12,7],0x1,0x1,407⟩,
  ⟨[14,12,12,8],0x1,0x1,408⟩,
  ⟨[14,12,12,9],0x1,0x1,409⟩,
  ⟨[14,12,12,10],0x1,0x1,410⟩,
  ⟨[14,12,12,11],0x1,0x1,411⟩,
  ⟨[14,12,12,12],0x1,0x1,412⟩,
  ⟨[14,13,9,8],0x3,0x40201,413⟩,
  ⟨[14,13,9,9],0x1,0x1,414⟩,
  ⟨[14,13,10,8],0x1,0x1,415⟩,
  ⟨[14,13,10,9],0x1,0x1,416⟩,
  ⟨[14,13,10,10],0x1,0x1,417⟩,
  ⟨[14,13,11,7],0x1,0x1,418⟩,
  ⟨[14,13,11,8],0x1,0x1,419⟩,
  ⟨[14,13,11,9],0x1,0x1,420⟩,
  ⟨[14,13,11,10],0x1,0x1,421⟩]
def gateData108 : Array RowGate := #[
  ⟨[14,13,11,11],0x1,0x1,422⟩,
  ⟨[14,13,12,6],0x1,0x1,423⟩,
  ⟨[14,13,12,7],0x1,0x1,424⟩,
  ⟨[14,13,12,8],0x1,0x1,425⟩,
  ⟨[14,13,12,9],0x1,0x1,426⟩,
  ⟨[14,13,12,10],0x1,0x1,427⟩,
  ⟨[14,13,12,11],0x1,0x1,428⟩,
  ⟨[14,13,12,12],0x1,0x1,429⟩,
  ⟨[14,13,13,6],0x1,0x1,430⟩,
  ⟨[14,13,13,7],0x1,0x1,431⟩,
  ⟨[14,13,13,8],0x1,0x1,432⟩,
  ⟨[14,13,13,9],0x1,0x1,433⟩,
  ⟨[14,13,13,10],0x1,0x1,434⟩,
  ⟨[14,13,13,11],0x1,0x1,435⟩,
  ⟨[14,13,13,12],0x1,0x1,436⟩,
  ⟨[14,13,13,13],0x1,0x1,437⟩]
def gateData109 : Array RowGate := #[
  ⟨[14,14,9,8],0x1,0x1,438⟩,
  ⟨[14,14,9,9],0x1,0x1,439⟩,
  ⟨[14,14,10,8],0x1,0x1,440⟩,
  ⟨[14,14,10,9],0x1,0x1,441⟩,
  ⟨[14,14,10,10],0x1,0x1,442⟩,
  ⟨[14,14,11,7],0x1,0x1,443⟩,
  ⟨[14,14,11,8],0x1,0x1,444⟩,
  ⟨[14,14,11,9],0x1,0x1,445⟩,
  ⟨[14,14,11,10],0x1,0x1,446⟩,
  ⟨[14,14,11,11],0x1,0x1,447⟩,
  ⟨[14,14,12,6],0x1,0x1,448⟩,
  ⟨[14,14,12,7],0x1,0x1,449⟩,
  ⟨[14,14,12,8],0x1,0x1,450⟩,
  ⟨[14,14,12,9],0x1,0x1,451⟩,
  ⟨[14,14,12,10],0x1,0x1,452⟩,
  ⟨[14,14,12,11],0x1,0x1,453⟩]
def gateData110 : Array RowGate := #[
  ⟨[14,14,12,12],0x1,0x1,454⟩,
  ⟨[14,14,13,6],0x1,0x1,455⟩,
  ⟨[14,14,13,7],0x1,0x1,456⟩,
  ⟨[14,14,13,8],0x1,0x1,457⟩,
  ⟨[14,14,13,9],0x1,0x1,458⟩,
  ⟨[14,14,13,10],0x1,0x1,459⟩,
  ⟨[14,14,13,11],0x1,0x1,460⟩,
  ⟨[14,14,13,12],0x1,0x1,461⟩,
  ⟨[14,14,13,13],0x1,0x1,462⟩,
  ⟨[14,14,14,6],0x1,0x1,463⟩,
  ⟨[14,14,14,7],0x1,0x1,464⟩,
  ⟨[14,14,14,8],0x1,0x1,465⟩,
  ⟨[14,14,14,9],0x1,0x1,466⟩,
  ⟨[14,14,14,10],0x1,0x1,467⟩,
  ⟨[14,14,14,11],0x1,0x1,468⟩,
  ⟨[14,14,14,12],0x1,0x1,469⟩]
def gateData111 : Array RowGate := #[
  ⟨[14,14,14,13],0x1,0x1,470⟩,
  ⟨[14,14,14,14],0x1,0x1,471⟩,
  ⟨[15,9,9,8],0x4,0x8040201,379⟩,
  ⟨[15,9,9,9],0x4,0x8040201,380⟩,
  ⟨[15,10,9,8],0x4,0x8040201,381⟩,
  ⟨[15,10,9,9],0x1,0x1,382⟩,
  ⟨[15,10,10,8],0x1,0x1,383⟩,
  ⟨[15,10,10,9],0x1,0x1,384⟩,
  ⟨[15,10,10,10],0x1,0x1,385⟩,
  ⟨[15,11,9,8],0x1,0x1,386⟩,
  ⟨[15,11,9,9],0x1,0x1,387⟩,
  ⟨[15,11,10,8],0x1,0x1,388⟩,
  ⟨[15,11,10,9],0x1,0x1,389⟩,
  ⟨[15,11,10,10],0x1,0x1,390⟩,
  ⟨[15,11,11,7],0x1,0x1,391⟩,
  ⟨[15,11,11,8],0x1,0x1,392⟩]
def gateData112 : Array RowGate := #[
  ⟨[15,11,11,9],0x1,0x1,393⟩,
  ⟨[15,11,11,10],0x1,0x1,394⟩,
  ⟨[15,11,11,11],0x1,0x1,395⟩,
  ⟨[15,12,9,8],0x1,0x1,396⟩,
  ⟨[15,12,9,9],0x1,0x1,397⟩,
  ⟨[15,12,10,8],0x1,0x1,398⟩,
  ⟨[15,12,10,9],0x1,0x1,399⟩,
  ⟨[15,12,10,10],0x1,0x1,400⟩,
  ⟨[15,12,11,7],0x1,0x1,401⟩,
  ⟨[15,12,11,8],0x1,0x1,402⟩,
  ⟨[15,12,11,9],0x1,0x1,403⟩,
  ⟨[15,12,11,10],0x1,0x1,404⟩,
  ⟨[15,12,11,11],0x1,0x1,405⟩,
  ⟨[15,12,12,6],0x1,0x1,406⟩,
  ⟨[15,12,12,7],0x1,0x1,407⟩,
  ⟨[15,12,12,8],0x1,0x1,408⟩]
def gateData113 : Array RowGate := #[
  ⟨[15,12,12,9],0x1,0x1,409⟩,
  ⟨[15,12,12,10],0x1,0x1,410⟩,
  ⟨[15,12,12,11],0x1,0x1,411⟩,
  ⟨[15,12,12,12],0x1,0x1,412⟩,
  ⟨[15,13,9,8],0x1,0x1,413⟩,
  ⟨[15,13,9,9],0x1,0x1,414⟩,
  ⟨[15,13,10,8],0x1,0x1,415⟩,
  ⟨[15,13,10,9],0x1,0x1,416⟩,
  ⟨[15,13,10,10],0x1,0x1,417⟩,
  ⟨[15,13,11,7],0x1,0x1,418⟩,
  ⟨[15,13,11,8],0x1,0x1,419⟩,
  ⟨[15,13,11,9],0x1,0x1,420⟩,
  ⟨[15,13,11,10],0x1,0x1,421⟩,
  ⟨[15,13,11,11],0x1,0x1,422⟩,
  ⟨[15,13,12,6],0x1,0x1,423⟩,
  ⟨[15,13,12,7],0x1,0x1,424⟩]
def gateData114 : Array RowGate := #[
  ⟨[15,13,12,8],0x1,0x1,425⟩,
  ⟨[15,13,12,9],0x1,0x1,426⟩,
  ⟨[15,13,12,10],0x1,0x1,427⟩,
  ⟨[15,13,12,11],0x1,0x1,428⟩,
  ⟨[15,13,12,12],0x1,0x1,429⟩,
  ⟨[15,13,13,6],0x1,0x1,430⟩,
  ⟨[15,13,13,7],0x1,0x1,431⟩,
  ⟨[15,13,13,8],0x1,0x1,432⟩,
  ⟨[15,13,13,9],0x1,0x1,433⟩,
  ⟨[15,13,13,10],0x1,0x1,434⟩,
  ⟨[15,13,13,11],0x1,0x1,435⟩,
  ⟨[15,13,13,12],0x1,0x1,436⟩,
  ⟨[15,13,13,13],0x1,0x1,437⟩,
  ⟨[15,14,9,8],0x1,0x1,438⟩,
  ⟨[15,14,9,9],0x1,0x1,439⟩,
  ⟨[15,14,10,8],0x1,0x1,440⟩]
def gateData115 : Array RowGate := #[
  ⟨[15,14,10,9],0x1,0x1,441⟩,
  ⟨[15,14,10,10],0x1,0x1,442⟩,
  ⟨[15,14,11,7],0x1,0x1,443⟩,
  ⟨[15,14,11,8],0x1,0x1,444⟩,
  ⟨[15,14,11,9],0x1,0x1,445⟩,
  ⟨[15,14,11,10],0x1,0x1,446⟩,
  ⟨[15,14,11,11],0x1,0x1,447⟩,
  ⟨[15,14,12,6],0x1,0x1,448⟩,
  ⟨[15,14,12,7],0x1,0x1,449⟩,
  ⟨[15,14,12,8],0x1,0x1,450⟩,
  ⟨[15,14,12,9],0x1,0x1,451⟩,
  ⟨[15,14,12,10],0x1,0x1,452⟩,
  ⟨[15,14,12,11],0x1,0x1,453⟩,
  ⟨[15,14,12,12],0x1,0x1,454⟩,
  ⟨[15,14,13,6],0x1,0x1,455⟩,
  ⟨[15,14,13,7],0x1,0x1,456⟩]
def gateData116 : Array RowGate := #[
  ⟨[15,14,13,8],0x1,0x1,457⟩,
  ⟨[15,14,13,9],0x1,0x1,458⟩,
  ⟨[15,14,13,10],0x1,0x1,459⟩,
  ⟨[15,14,13,11],0x1,0x1,460⟩,
  ⟨[15,14,13,12],0x1,0x1,461⟩,
  ⟨[15,14,13,13],0x1,0x1,462⟩,
  ⟨[15,14,14,6],0x1,0x1,463⟩,
  ⟨[15,14,14,7],0x1,0x1,464⟩,
  ⟨[15,14,14,8],0x1,0x1,465⟩,
  ⟨[15,14,14,9],0x1,0x1,466⟩,
  ⟨[15,14,14,10],0x1,0x1,467⟩,
  ⟨[15,14,14,11],0x1,0x1,468⟩,
  ⟨[15,14,14,12],0x1,0x1,469⟩,
  ⟨[15,14,14,13],0x1,0x1,470⟩,
  ⟨[15,14,14,14],0x1,0x1,471⟩,
  ⟨[15,15,9,8],0x1,0x1,472⟩]
def gateData117 : Array RowGate := #[
  ⟨[15,15,9,9],0x1,0x1,473⟩,
  ⟨[15,15,10,8],0x1,0x1,474⟩,
  ⟨[15,15,10,9],0x1,0x1,475⟩,
  ⟨[15,15,10,10],0x1,0x1,476⟩,
  ⟨[15,15,11,7],0x1,0x1,477⟩,
  ⟨[15,15,11,8],0x1,0x1,478⟩,
  ⟨[15,15,11,9],0x1,0x1,479⟩,
  ⟨[15,15,11,10],0x1,0x1,480⟩,
  ⟨[15,15,11,11],0x1,0x1,481⟩,
  ⟨[15,15,12,6],0x1,0x1,482⟩,
  ⟨[15,15,12,7],0x1,0x1,483⟩,
  ⟨[15,15,12,8],0x1,0x1,484⟩,
  ⟨[15,15,12,9],0x1,0x1,485⟩,
  ⟨[15,15,12,10],0x1,0x1,486⟩,
  ⟨[15,15,12,11],0x1,0x1,487⟩,
  ⟨[15,15,12,12],0x1,0x1,488⟩]
def gateData118 : Array RowGate := #[
  ⟨[15,15,13,6],0x1,0x1,489⟩,
  ⟨[15,15,13,7],0x1,0x1,490⟩,
  ⟨[15,15,13,8],0x1,0x1,491⟩,
  ⟨[15,15,13,9],0x1,0x1,492⟩,
  ⟨[15,15,13,10],0x1,0x1,493⟩,
  ⟨[15,15,13,11],0x1,0x1,494⟩,
  ⟨[15,15,13,12],0x1,0x1,495⟩,
  ⟨[15,15,13,13],0x1,0x1,496⟩,
  ⟨[15,15,14,6],0x1,0x1,497⟩,
  ⟨[15,15,14,7],0x1,0x1,498⟩,
  ⟨[15,15,14,8],0x1,0x1,499⟩,
  ⟨[15,15,14,9],0x1,0x1,500⟩,
  ⟨[15,15,14,10],0x1,0x1,501⟩,
  ⟨[15,15,14,11],0x1,0x1,502⟩,
  ⟨[15,15,14,12],0x1,0x1,503⟩,
  ⟨[15,15,14,13],0x1,0x1,504⟩]
def gateData119 : Array RowGate := #[
  ⟨[15,15,15,5],0x1,0x1,506⟩,
  ⟨[15,15,15,6],0x1,0x1,507⟩,
  ⟨[15,15,15,7],0x1,0x1,508⟩,
  ⟨[15,15,15,8],0x1,0x1,509⟩,
  ⟨[15,15,15,9],0x1,0x1,510⟩,
  ⟨[15,15,15,10],0x1,0x1,511⟩,
  ⟨[15,15,15,11],0x1,0x1,512⟩,
  ⟨[15,15,15,12],0x1,0x1,513⟩,
  ⟨[16,9,9,8],0x1,0x1,379⟩,
  ⟨[16,9,9,9],0x1,0x1,380⟩,
  ⟨[16,10,9,8],0x1,0x1,381⟩,
  ⟨[16,10,9,9],0x1,0x1,382⟩,
  ⟨[16,10,10,8],0x1,0x1,383⟩,
  ⟨[16,10,10,9],0x1,0x1,384⟩,
  ⟨[16,10,10,10],0x1,0x1,385⟩,
  ⟨[16,11,9,8],0x1,0x1,386⟩]
def gateData120 : Array RowGate := #[
  ⟨[16,11,9,9],0x1,0x1,387⟩,
  ⟨[16,11,10,8],0x1,0x1,388⟩,
  ⟨[16,11,10,9],0x1,0x1,389⟩,
  ⟨[16,11,10,10],0x1,0x1,390⟩,
  ⟨[16,11,11,7],0x1,0x1,391⟩,
  ⟨[16,11,11,8],0x1,0x1,392⟩,
  ⟨[16,11,11,9],0x1,0x1,393⟩,
  ⟨[16,11,11,10],0x1,0x1,394⟩,
  ⟨[16,11,11,11],0x1,0x1,395⟩,
  ⟨[16,12,9,8],0x1,0x1,396⟩,
  ⟨[16,12,9,9],0x1,0x1,397⟩,
  ⟨[16,12,10,8],0x1,0x1,398⟩,
  ⟨[16,12,10,9],0x1,0x1,399⟩,
  ⟨[16,12,10,10],0x1,0x1,400⟩,
  ⟨[16,12,11,7],0x1,0x1,401⟩,
  ⟨[16,12,11,8],0x1,0x1,402⟩]
def gateData121 : Array RowGate := #[
  ⟨[16,12,11,9],0x1,0x1,403⟩,
  ⟨[16,12,11,10],0x1,0x1,404⟩,
  ⟨[16,12,11,11],0x1,0x1,405⟩,
  ⟨[16,12,12,6],0x1,0x1,406⟩,
  ⟨[16,12,12,7],0x1,0x1,407⟩,
  ⟨[16,12,12,8],0x1,0x1,408⟩,
  ⟨[16,12,12,9],0x1,0x1,409⟩,
  ⟨[16,12,12,10],0x1,0x1,410⟩,
  ⟨[16,12,12,11],0x1,0x1,411⟩,
  ⟨[16,12,12,12],0x1,0x1,412⟩,
  ⟨[16,13,9,8],0x1,0x1,413⟩,
  ⟨[16,13,9,9],0x1,0x1,414⟩,
  ⟨[16,13,10,8],0x1,0x1,415⟩,
  ⟨[16,13,10,9],0x1,0x1,416⟩,
  ⟨[16,13,10,10],0x1,0x1,417⟩,
  ⟨[16,13,11,7],0x1,0x1,418⟩]
def gateData122 : Array RowGate := #[
  ⟨[16,13,11,8],0x1,0x1,419⟩,
  ⟨[16,13,11,9],0x1,0x1,420⟩,
  ⟨[16,13,11,10],0x1,0x1,421⟩,
  ⟨[16,13,11,11],0x1,0x1,422⟩,
  ⟨[16,13,12,6],0x1,0x1,423⟩,
  ⟨[16,13,12,7],0x1,0x1,424⟩,
  ⟨[16,13,12,8],0x1,0x1,425⟩,
  ⟨[16,13,12,9],0x1,0x1,426⟩,
  ⟨[16,13,12,10],0x1,0x1,427⟩,
  ⟨[16,13,12,11],0x1,0x1,428⟩,
  ⟨[16,13,12,12],0x1,0x1,429⟩,
  ⟨[16,13,13,6],0x1,0x1,430⟩,
  ⟨[16,13,13,7],0x1,0x1,431⟩,
  ⟨[16,13,13,8],0x1,0x1,432⟩,
  ⟨[16,13,13,9],0x1,0x1,433⟩,
  ⟨[16,13,13,10],0x1,0x1,434⟩]
def gateData123 : Array RowGate := #[
  ⟨[16,13,13,11],0x1,0x1,435⟩,
  ⟨[16,13,13,12],0x1,0x1,436⟩,
  ⟨[16,13,13,13],0x1,0x1,437⟩,
  ⟨[16,14,9,8],0x1,0x1,438⟩,
  ⟨[16,14,9,9],0x1,0x1,439⟩,
  ⟨[16,14,10,8],0x1,0x1,440⟩,
  ⟨[16,14,10,9],0x1,0x1,441⟩,
  ⟨[16,14,10,10],0x1,0x1,442⟩,
  ⟨[16,14,11,7],0x1,0x1,443⟩,
  ⟨[16,14,11,8],0x1,0x1,444⟩,
  ⟨[16,14,11,9],0x1,0x1,445⟩,
  ⟨[16,14,11,10],0x1,0x1,446⟩,
  ⟨[16,14,11,11],0x1,0x1,447⟩,
  ⟨[16,14,12,6],0x1,0x1,448⟩,
  ⟨[16,14,12,7],0x1,0x1,449⟩,
  ⟨[16,14,12,8],0x1,0x1,450⟩]
def gateData124 : Array RowGate := #[
  ⟨[16,14,12,9],0x1,0x1,451⟩,
  ⟨[16,14,12,10],0x1,0x1,452⟩,
  ⟨[16,14,12,11],0x1,0x1,453⟩,
  ⟨[16,14,12,12],0x1,0x1,454⟩,
  ⟨[16,14,13,6],0x1,0x1,455⟩,
  ⟨[16,14,13,7],0x1,0x1,456⟩,
  ⟨[16,14,13,8],0x1,0x1,457⟩,
  ⟨[16,14,13,9],0x1,0x1,458⟩,
  ⟨[16,14,13,10],0x1,0x1,459⟩,
  ⟨[16,14,13,11],0x1,0x1,460⟩,
  ⟨[16,14,13,12],0x1,0x1,461⟩,
  ⟨[16,14,13,13],0x1,0x1,462⟩,
  ⟨[16,14,14,6],0x1,0x1,463⟩,
  ⟨[16,14,14,7],0x1,0x1,464⟩,
  ⟨[16,14,14,8],0x1,0x1,465⟩,
  ⟨[16,14,14,9],0x1,0x1,466⟩]
def gateData125 : Array RowGate := #[
  ⟨[16,14,14,10],0x1,0x1,467⟩,
  ⟨[16,14,14,11],0x1,0x1,468⟩,
  ⟨[16,14,14,12],0x1,0x1,469⟩,
  ⟨[16,15,9,8],0x1,0x1,472⟩,
  ⟨[16,15,9,9],0x1,0x1,473⟩,
  ⟨[16,15,10,8],0x1,0x1,474⟩,
  ⟨[16,15,10,9],0x1,0x1,475⟩,
  ⟨[16,15,10,10],0x1,0x1,476⟩,
  ⟨[16,15,11,7],0x1,0x1,477⟩,
  ⟨[16,15,11,8],0x1,0x1,478⟩,
  ⟨[16,15,11,9],0x1,0x1,479⟩,
  ⟨[16,15,11,10],0x1,0x1,480⟩,
  ⟨[16,15,11,11],0x1,0x1,481⟩,
  ⟨[16,15,12,6],0x1,0x1,482⟩,
  ⟨[16,15,12,7],0x1,0x1,483⟩,
  ⟨[16,15,12,8],0x1,0x1,484⟩]
def gateData126 : Array RowGate := #[
  ⟨[16,15,12,9],0x1,0x1,485⟩,
  ⟨[16,15,12,10],0x1,0x1,486⟩,
  ⟨[16,15,12,11],0x1,0x1,487⟩,
  ⟨[16,15,12,12],0x1,0x1,488⟩,
  ⟨[16,15,13,6],0x1,0x1,489⟩,
  ⟨[16,15,13,7],0x1,0x1,490⟩,
  ⟨[16,15,13,8],0x1,0x1,491⟩,
  ⟨[16,15,13,9],0x1,0x1,492⟩,
  ⟨[16,15,13,10],0x1,0x1,493⟩,
  ⟨[16,15,13,11],0x1,0x1,494⟩,
  ⟨[16,15,13,12],0x1,0x1,495⟩,
  ⟨[16,15,14,6],0x1,0x1,497⟩,
  ⟨[16,15,14,7],0x1,0x1,498⟩,
  ⟨[16,15,14,8],0x1,0x1,499⟩,
  ⟨[16,15,14,9],0x1,0x1,500⟩,
  ⟨[16,15,14,10],0x1,0x1,501⟩]
def gateData127 : Array RowGate := #[
  ⟨[16,15,14,11],0x1,0x1,502⟩,
  ⟨[16,15,15,5],0x1,0x1,506⟩,
  ⟨[16,15,15,6],0x1,0x1,507⟩,
  ⟨[16,15,15,7],0x1,0x1,508⟩,
  ⟨[16,15,15,8],0x1,0x1,509⟩,
  ⟨[16,15,15,9],0x1,0x1,510⟩,
  ⟨[16,15,15,10],0x1,0x1,511⟩,
  ⟨[16,16,9,8],0x1,0x1,517⟩,
  ⟨[16,16,9,9],0x1,0x1,518⟩,
  ⟨[16,16,10,8],0x1,0x1,519⟩,
  ⟨[16,16,10,9],0x1,0x1,520⟩,
  ⟨[16,16,10,10],0x1,0x1,521⟩,
  ⟨[16,16,11,7],0x1,0x1,522⟩,
  ⟨[16,16,11,8],0x1,0x1,523⟩,
  ⟨[16,16,11,9],0x1,0x1,524⟩,
  ⟨[16,16,11,10],0x1,0x1,525⟩]
def gateData128 : Array RowGate := #[
  ⟨[16,16,11,11],0x1,0x1,526⟩,
  ⟨[16,16,12,6],0x1,0x1,527⟩,
  ⟨[16,16,12,7],0x1,0x1,528⟩,
  ⟨[16,16,12,8],0x1,0x1,529⟩,
  ⟨[16,16,12,9],0x1,0x1,530⟩,
  ⟨[16,16,12,10],0x1,0x1,531⟩,
  ⟨[16,16,12,11],0x1,0x1,532⟩,
  ⟨[16,16,12,12],0x1,0x1,533⟩,
  ⟨[16,16,13,6],0x1,0x1,534⟩,
  ⟨[16,16,13,7],0x1,0x1,535⟩,
  ⟨[16,16,13,8],0x1,0x1,536⟩,
  ⟨[16,16,13,9],0x1,0x1,537⟩,
  ⟨[16,16,13,10],0x1,0x1,538⟩,
  ⟨[16,16,13,11],0x1,0x1,539⟩,
  ⟨[16,16,14,6],0x1,0x1,542⟩,
  ⟨[16,16,14,7],0x1,0x1,543⟩]
def gateData129 : Array RowGate := #[
  ⟨[16,16,14,8],0x1,0x1,544⟩,
  ⟨[16,16,14,9],0x1,0x1,545⟩,
  ⟨[16,16,14,10],0x1,0x1,546⟩,
  ⟨[16,16,15,5],0x1,0x1,551⟩,
  ⟨[16,16,15,6],0x1,0x1,552⟩,
  ⟨[16,16,15,7],0x1,0x1,553⟩,
  ⟨[16,16,15,8],0x1,0x1,554⟩,
  ⟨[16,16,15,9],0x1,0x1,555⟩,
  ⟨[16,16,16,5],0x1,0x1,562⟩,
  ⟨[16,16,16,6],0x1,0x1,563⟩,
  ⟨[16,16,16,7],0x1,0x1,564⟩,
  ⟨[16,16,16,8],0x1,0x1,565⟩,
  ⟨[17,9,9,8],0x1,0x1,379⟩,
  ⟨[17,9,9,9],0x1,0x1,380⟩,
  ⟨[17,10,9,8],0x1,0x1,381⟩,
  ⟨[17,10,9,9],0x1,0x1,382⟩]
def gateData130 : Array RowGate := #[
  ⟨[17,10,10,8],0x1,0x1,383⟩,
  ⟨[17,10,10,9],0x1,0x1,384⟩,
  ⟨[17,10,10,10],0x1,0x1,385⟩,
  ⟨[17,11,9,8],0x1,0x1,386⟩,
  ⟨[17,11,9,9],0x1,0x1,387⟩,
  ⟨[17,11,10,8],0x1,0x1,388⟩,
  ⟨[17,11,10,9],0x1,0x1,389⟩,
  ⟨[17,11,10,10],0x1,0x1,390⟩,
  ⟨[17,11,11,7],0x1,0x1,391⟩,
  ⟨[17,11,11,8],0x1,0x1,392⟩,
  ⟨[17,11,11,9],0x1,0x1,393⟩,
  ⟨[17,11,11,10],0x1,0x1,394⟩,
  ⟨[17,11,11,11],0x1,0x1,395⟩,
  ⟨[17,12,9,8],0x1,0x1,396⟩,
  ⟨[17,12,9,9],0x1,0x1,397⟩,
  ⟨[17,12,10,8],0x1,0x1,398⟩]
def gateData131 : Array RowGate := #[
  ⟨[17,12,10,9],0x1,0x1,399⟩,
  ⟨[17,12,10,10],0x1,0x1,400⟩,
  ⟨[17,12,11,7],0x1,0x1,401⟩,
  ⟨[17,12,11,8],0x1,0x1,402⟩,
  ⟨[17,12,11,9],0x1,0x1,403⟩,
  ⟨[17,12,11,10],0x1,0x1,404⟩,
  ⟨[17,12,11,11],0x1,0x1,405⟩,
  ⟨[17,12,12,6],0x1,0x1,406⟩,
  ⟨[17,12,12,7],0x1,0x1,407⟩,
  ⟨[17,12,12,8],0x1,0x1,408⟩,
  ⟨[17,12,12,9],0x1,0x1,409⟩,
  ⟨[17,12,12,10],0x1,0x1,410⟩,
  ⟨[17,12,12,11],0x1,0x1,411⟩,
  ⟨[17,12,12,12],0x1,0x1,412⟩,
  ⟨[17,13,9,8],0x1,0x1,413⟩,
  ⟨[17,13,9,9],0x1,0x1,414⟩]
def gateData132 : Array RowGate := #[
  ⟨[17,13,10,8],0x1,0x1,415⟩,
  ⟨[17,13,10,9],0x1,0x1,416⟩,
  ⟨[17,13,10,10],0x1,0x1,417⟩,
  ⟨[17,13,11,7],0x1,0x1,418⟩,
  ⟨[17,13,11,8],0x1,0x1,419⟩,
  ⟨[17,13,11,9],0x1,0x1,420⟩,
  ⟨[17,13,11,10],0x1,0x1,421⟩,
  ⟨[17,13,11,11],0x1,0x1,422⟩,
  ⟨[17,13,12,6],0x1,0x1,423⟩,
  ⟨[17,13,12,7],0x1,0x1,424⟩,
  ⟨[17,13,12,8],0x1,0x1,425⟩,
  ⟨[17,13,12,9],0x1,0x1,426⟩,
  ⟨[17,13,12,10],0x1,0x1,427⟩,
  ⟨[17,13,12,11],0x1,0x1,428⟩,
  ⟨[17,13,12,12],0x1,0x1,429⟩,
  ⟨[17,13,13,6],0x1,0x1,430⟩]
def gateData133 : Array RowGate := #[
  ⟨[17,13,13,7],0x1,0x1,431⟩,
  ⟨[17,13,13,8],0x1,0x1,432⟩,
  ⟨[17,13,13,9],0x1,0x1,433⟩,
  ⟨[17,13,13,10],0x1,0x1,434⟩,
  ⟨[17,13,13,11],0x1,0x1,435⟩,
  ⟨[17,13,13,12],0x1,0x1,436⟩,
  ⟨[17,14,9,8],0x1,0x1,438⟩,
  ⟨[17,14,9,9],0x1,0x1,439⟩,
  ⟨[17,14,10,8],0x1,0x1,440⟩,
  ⟨[17,14,10,9],0x1,0x1,441⟩,
  ⟨[17,14,10,10],0x1,0x1,442⟩,
  ⟨[17,14,11,7],0x1,0x1,443⟩,
  ⟨[17,14,11,8],0x1,0x1,444⟩,
  ⟨[17,14,11,9],0x1,0x1,445⟩,
  ⟨[17,14,11,10],0x1,0x1,446⟩,
  ⟨[17,14,11,11],0x1,0x1,447⟩]
def gateData134 : Array RowGate := #[
  ⟨[17,14,12,6],0x1,0x1,448⟩,
  ⟨[17,14,12,7],0x1,0x1,449⟩,
  ⟨[17,14,12,8],0x1,0x1,450⟩,
  ⟨[17,14,12,9],0x1,0x1,451⟩,
  ⟨[17,14,12,10],0x1,0x1,452⟩,
  ⟨[17,14,12,11],0x1,0x1,453⟩,
  ⟨[17,14,12,12],0x1,0x1,454⟩,
  ⟨[17,14,13,6],0x1,0x1,455⟩,
  ⟨[17,14,13,7],0x1,0x1,456⟩,
  ⟨[17,14,13,8],0x1,0x1,457⟩,
  ⟨[17,14,13,9],0x1,0x1,458⟩,
  ⟨[17,14,13,10],0x1,0x1,459⟩,
  ⟨[17,14,13,11],0x1,0x1,460⟩,
  ⟨[17,14,14,6],0x1,0x1,463⟩,
  ⟨[17,14,14,7],0x1,0x1,464⟩,
  ⟨[17,14,14,8],0x1,0x1,465⟩]
def gateData135 : Array RowGate := #[
  ⟨[17,14,14,9],0x1,0x1,466⟩,
  ⟨[17,14,14,10],0x1,0x1,467⟩,
  ⟨[17,15,9,8],0x1,0x1,472⟩,
  ⟨[17,15,9,9],0x1,0x1,473⟩,
  ⟨[17,15,10,8],0x1,0x1,474⟩,
  ⟨[17,15,10,9],0x1,0x1,475⟩,
  ⟨[17,15,10,10],0x1,0x1,476⟩,
  ⟨[17,15,11,7],0x1,0x1,477⟩,
  ⟨[17,15,11,8],0x1,0x1,478⟩,
  ⟨[17,15,11,9],0x1,0x1,479⟩,
  ⟨[17,15,11,10],0x1,0x1,480⟩,
  ⟨[17,15,11,11],0x1,0x1,481⟩,
  ⟨[17,15,12,6],0x1,0x1,482⟩,
  ⟨[17,15,12,7],0x1,0x1,483⟩,
  ⟨[17,15,12,8],0x1,0x1,484⟩,
  ⟨[17,15,12,9],0x1,0x1,485⟩]
def gateData136 : Array RowGate := #[
  ⟨[17,15,12,10],0x1,0x1,486⟩,
  ⟨[17,15,12,11],0x1,0x1,487⟩,
  ⟨[17,15,13,6],0x1,0x1,489⟩,
  ⟨[17,15,13,7],0x1,0x1,490⟩,
  ⟨[17,15,13,8],0x1,0x1,491⟩,
  ⟨[17,15,13,9],0x1,0x1,492⟩,
  ⟨[17,15,13,10],0x1,0x1,493⟩,
  ⟨[17,15,14,6],0x1,0x1,497⟩,
  ⟨[17,15,14,7],0x1,0x1,498⟩,
  ⟨[17,15,14,8],0x1,0x1,499⟩,
  ⟨[17,15,14,9],0x1,0x1,500⟩,
  ⟨[17,15,15,5],0x1,0x1,506⟩,
  ⟨[17,15,15,6],0x1,0x1,507⟩,
  ⟨[17,15,15,7],0x1,0x1,508⟩,
  ⟨[17,15,15,8],0x1,0x1,509⟩,
  ⟨[17,16,9,8],0x1,0x1,517⟩]
def gateData137 : Array RowGate := #[
  ⟨[17,16,9,9],0x1,0x1,518⟩,
  ⟨[17,16,10,8],0x1,0x1,519⟩,
  ⟨[17,16,10,9],0x1,0x1,520⟩,
  ⟨[17,16,10,10],0x1,0x1,521⟩,
  ⟨[17,16,11,7],0x1,0x1,522⟩,
  ⟨[17,16,11,8],0x1,0x1,523⟩,
  ⟨[17,16,11,9],0x1,0x1,524⟩,
  ⟨[17,16,11,10],0x1,0x1,525⟩,
  ⟨[17,16,11,11],0x1,0x1,526⟩,
  ⟨[17,16,12,6],0x1,0x1,527⟩,
  ⟨[17,16,12,7],0x1,0x1,528⟩,
  ⟨[17,16,12,8],0x1,0x1,529⟩,
  ⟨[17,16,12,9],0x1,0x1,530⟩,
  ⟨[17,16,12,10],0x1,0x1,531⟩,
  ⟨[17,16,13,6],0x1,0x1,534⟩,
  ⟨[17,16,13,7],0x1,0x1,535⟩]
def gateData138 : Array RowGate := #[
  ⟨[17,16,13,8],0x1,0x1,536⟩,
  ⟨[17,16,13,9],0x1,0x1,537⟩,
  ⟨[17,16,14,6],0x1,0x1,542⟩,
  ⟨[17,16,14,7],0x1,0x1,543⟩,
  ⟨[17,16,14,8],0x1,0x1,544⟩,
  ⟨[17,16,15,5],0x1,0x1,551⟩,
  ⟨[17,16,15,6],0x1,0x1,552⟩,
  ⟨[17,16,15,7],0x1,0x1,553⟩,
  ⟨[17,16,16,5],0x1,0x1,562⟩,
  ⟨[17,16,16,6],0x1,0x1,563⟩,
  ⟨[17,17,9,8],0x1,0x1,574⟩,
  ⟨[17,17,9,9],0x1,0x1,575⟩,
  ⟨[17,17,10,8],0x1,0x1,576⟩,
  ⟨[17,17,10,9],0x1,0x1,577⟩,
  ⟨[17,17,10,10],0x1,0x1,578⟩,
  ⟨[17,17,11,7],0x1,0x1,579⟩]
def gateData139 : Array RowGate := #[
  ⟨[17,17,11,8],0x1,0x1,580⟩,
  ⟨[17,17,11,9],0x1,0x1,581⟩,
  ⟨[17,17,11,10],0x1,0x1,582⟩,
  ⟨[17,17,12,6],0x1,0x1,584⟩,
  ⟨[17,17,12,7],0x1,0x1,585⟩,
  ⟨[17,17,12,8],0x1,0x1,586⟩,
  ⟨[17,17,12,9],0x1,0x1,587⟩,
  ⟨[17,17,13,6],0x1,0x1,591⟩,
  ⟨[17,17,13,7],0x1,0x1,592⟩,
  ⟨[17,17,13,8],0x1,0x1,593⟩,
  ⟨[17,17,14,6],0x1,0x1,599⟩,
  ⟨[17,17,14,7],0x1,0x1,600⟩,
  ⟨[17,17,15,5],0x1,0x1,608⟩,
  ⟨[17,17,15,6],0x1,0x1,609⟩,
  ⟨[17,17,16,5],0x1,0x1,619⟩,
  ⟨[18,9,9,8],0x1,0x1,379⟩]
def gateData140 : Array RowGate := #[
  ⟨[18,9,9,9],0x1,0x1,380⟩,
  ⟨[18,10,9,8],0x1,0x1,381⟩,
  ⟨[18,10,9,9],0x1,0x1,382⟩,
  ⟨[18,10,10,8],0x1,0x1,383⟩,
  ⟨[18,10,10,9],0x1,0x1,384⟩,
  ⟨[18,10,10,10],0x1,0x1,385⟩,
  ⟨[18,11,9,8],0x1,0x1,386⟩,
  ⟨[18,11,9,9],0x1,0x1,387⟩,
  ⟨[18,11,10,8],0x1,0x1,388⟩,
  ⟨[18,11,10,9],0x1,0x1,389⟩,
  ⟨[18,11,10,10],0x1,0x1,390⟩,
  ⟨[18,11,11,7],0x1,0x1,391⟩,
  ⟨[18,11,11,8],0x1,0x1,392⟩,
  ⟨[18,11,11,9],0x1,0x1,393⟩,
  ⟨[18,11,11,10],0x1,0x1,394⟩,
  ⟨[18,11,11,11],0x1,0x1,395⟩]
def gateData141 : Array RowGate := #[
  ⟨[18,12,9,8],0x1,0x1,396⟩,
  ⟨[18,12,9,9],0x1,0x1,397⟩,
  ⟨[18,12,10,8],0x1,0x1,398⟩,
  ⟨[18,12,10,9],0x1,0x1,399⟩,
  ⟨[18,12,10,10],0x1,0x1,400⟩,
  ⟨[18,12,11,7],0x1,0x1,401⟩,
  ⟨[18,12,11,8],0x1,0x1,402⟩,
  ⟨[18,12,11,9],0x1,0x1,403⟩,
  ⟨[18,12,11,10],0x1,0x1,404⟩,
  ⟨[18,12,11,11],0x1,0x1,405⟩,
  ⟨[18,12,12,6],0x1,0x1,406⟩,
  ⟨[18,12,12,7],0x1,0x1,407⟩,
  ⟨[18,12,12,8],0x1,0x1,408⟩,
  ⟨[18,12,12,9],0x1,0x1,409⟩,
  ⟨[18,12,12,10],0x1,0x1,410⟩,
  ⟨[18,12,12,11],0x1,0x1,411⟩]
def gateData142 : Array RowGate := #[
  ⟨[18,12,12,12],0x1,0x1,412⟩,
  ⟨[18,13,9,8],0x1,0x1,413⟩,
  ⟨[18,13,9,9],0x1,0x1,414⟩,
  ⟨[18,13,10,8],0x1,0x1,415⟩,
  ⟨[18,13,10,9],0x1,0x1,416⟩,
  ⟨[18,13,10,10],0x1,0x1,417⟩,
  ⟨[18,13,11,7],0x1,0x1,418⟩,
  ⟨[18,13,11,8],0x1,0x1,419⟩,
  ⟨[18,13,11,9],0x1,0x1,420⟩,
  ⟨[18,13,11,10],0x1,0x1,421⟩,
  ⟨[18,13,11,11],0x1,0x1,422⟩,
  ⟨[18,13,12,6],0x1,0x1,423⟩,
  ⟨[18,13,12,7],0x1,0x1,424⟩,
  ⟨[18,13,12,8],0x1,0x1,425⟩,
  ⟨[18,13,12,9],0x1,0x1,426⟩,
  ⟨[18,13,12,10],0x1,0x1,427⟩]
def gateData143 : Array RowGate := #[
  ⟨[18,13,12,11],0x1,0x1,428⟩,
  ⟨[18,13,13,6],0x1,0x1,430⟩,
  ⟨[18,13,13,7],0x1,0x1,431⟩,
  ⟨[18,13,13,8],0x1,0x1,432⟩,
  ⟨[18,13,13,9],0x1,0x1,433⟩,
  ⟨[18,13,13,10],0x1,0x1,434⟩,
  ⟨[18,14,9,8],0x1,0x1,438⟩,
  ⟨[18,14,9,9],0x1,0x1,439⟩,
  ⟨[18,14,10,8],0x1,0x1,440⟩,
  ⟨[18,14,10,9],0x1,0x1,441⟩,
  ⟨[18,14,10,10],0x1,0x1,442⟩,
  ⟨[18,14,11,7],0x1,0x1,443⟩,
  ⟨[18,14,11,8],0x1,0x1,444⟩,
  ⟨[18,14,11,9],0x1,0x1,445⟩,
  ⟨[18,14,11,10],0x1,0x1,446⟩,
  ⟨[18,14,11,11],0x1,0x1,447⟩]
def gateData144 : Array RowGate := #[
  ⟨[18,14,12,6],0x1,0x1,448⟩,
  ⟨[18,14,12,7],0x1,0x1,449⟩,
  ⟨[18,14,12,8],0x1,0x1,450⟩,
  ⟨[18,14,12,9],0x1,0x1,451⟩,
  ⟨[18,14,12,10],0x1,0x1,452⟩,
  ⟨[18,14,13,6],0x1,0x1,455⟩,
  ⟨[18,14,13,7],0x1,0x1,456⟩,
  ⟨[18,14,13,8],0x1,0x1,457⟩,
  ⟨[18,14,13,9],0x1,0x1,458⟩,
  ⟨[18,14,14,6],0x1,0x1,463⟩,
  ⟨[18,14,14,7],0x1,0x1,464⟩,
  ⟨[18,14,14,8],0x1,0x1,465⟩,
  ⟨[18,15,9,8],0x1,0x1,472⟩,
  ⟨[18,15,9,9],0x1,0x1,473⟩,
  ⟨[18,15,10,8],0x1,0x1,474⟩,
  ⟨[18,15,10,9],0x1,0x1,475⟩]
def gateData145 : Array RowGate := #[
  ⟨[18,15,10,10],0x1,0x1,476⟩,
  ⟨[18,15,11,7],0x1,0x1,477⟩,
  ⟨[18,15,11,8],0x1,0x1,478⟩,
  ⟨[18,15,11,9],0x1,0x1,479⟩,
  ⟨[18,15,11,10],0x1,0x1,480⟩,
  ⟨[18,15,12,6],0x1,0x1,482⟩,
  ⟨[18,15,12,7],0x1,0x1,483⟩,
  ⟨[18,15,12,8],0x1,0x1,484⟩,
  ⟨[18,15,12,9],0x1,0x1,485⟩,
  ⟨[18,15,13,6],0x1,0x1,489⟩,
  ⟨[18,15,13,7],0x1,0x1,490⟩,
  ⟨[18,15,13,8],0x1,0x1,491⟩,
  ⟨[18,15,14,6],0x1,0x1,497⟩,
  ⟨[18,15,14,7],0x1,0x1,498⟩,
  ⟨[18,15,15,5],0x1,0x1,506⟩,
  ⟨[18,15,15,6],0x1,0x1,507⟩]
def gateData146 : Array RowGate := #[
  ⟨[18,16,9,8],0x1,0x1,517⟩,
  ⟨[18,16,9,9],0x1,0x1,518⟩,
  ⟨[18,16,10,8],0x1,0x1,519⟩,
  ⟨[18,16,10,9],0x1,0x1,520⟩,
  ⟨[18,16,10,10],0x1,0x1,521⟩,
  ⟨[18,16,11,7],0x1,0x1,522⟩,
  ⟨[18,16,11,8],0x1,0x1,523⟩,
  ⟨[18,16,11,9],0x1,0x1,524⟩,
  ⟨[18,16,12,6],0x1,0x1,527⟩,
  ⟨[18,16,12,7],0x1,0x1,528⟩,
  ⟨[18,16,12,8],0x1,0x1,529⟩,
  ⟨[18,16,13,6],0x1,0x1,534⟩,
  ⟨[18,16,13,7],0x1,0x1,535⟩,
  ⟨[18,16,14,6],0x1,0x1,542⟩,
  ⟨[18,16,15,5],0x1,0x1,551⟩,
  ⟨[18,17,9,8],0x1,0x1,574⟩]
def gateData147 : Array RowGate := #[
  ⟨[18,17,9,9],0x1,0x1,575⟩,
  ⟨[18,17,10,8],0x1,0x1,576⟩,
  ⟨[18,17,10,9],0x1,0x1,577⟩,
  ⟨[18,17,11,7],0x1,0x1,579⟩,
  ⟨[18,17,11,8],0x1,0x1,580⟩,
  ⟨[18,17,12,6],0x1,0x1,584⟩,
  ⟨[18,17,12,7],0x1,0x1,585⟩,
  ⟨[18,17,13,6],0x1,0x1,591⟩,
  ⟨[18,18,9,8],0x1,0x1,644⟩,
  ⟨[18,18,9,9],0x1,0x1,645⟩,
  ⟨[18,18,10,8],0x1,0x1,646⟩,
  ⟨[18,18,11,7],0x1,0x1,649⟩,
  ⟨[18,18,12,6],0x1,0x1,654⟩,
  ⟨[18,18,18,18],0x1,0x1,728⟩,
  ⟨[19,9,9,8],0x1,0x1,379⟩,
  ⟨[19,9,9,9],0x1,0x1,380⟩]
def gateData148 : Array RowGate := #[
  ⟨[19,10,9,8],0x1,0x1,381⟩,
  ⟨[19,10,9,9],0x1,0x1,382⟩,
  ⟨[19,10,10,8],0x1,0x1,383⟩,
  ⟨[19,10,10,9],0x1,0x1,384⟩,
  ⟨[19,10,10,10],0x1,0x1,385⟩,
  ⟨[19,11,9,8],0x1,0x1,386⟩,
  ⟨[19,11,9,9],0x1,0x1,387⟩,
  ⟨[19,11,10,8],0x1,0x1,388⟩,
  ⟨[19,11,10,9],0x1,0x1,389⟩,
  ⟨[19,11,10,10],0x1,0x1,390⟩,
  ⟨[19,11,11,7],0x1,0x1,391⟩,
  ⟨[19,11,11,8],0x1,0x1,392⟩,
  ⟨[19,11,11,9],0x1,0x1,393⟩,
  ⟨[19,11,11,10],0x1,0x1,394⟩,
  ⟨[19,11,11,11],0x1,0x1,395⟩,
  ⟨[19,12,9,8],0x1,0x1,396⟩]
def gateData149 : Array RowGate := #[
  ⟨[19,12,9,9],0x1,0x1,397⟩,
  ⟨[19,12,10,8],0x1,0x1,398⟩,
  ⟨[19,12,10,9],0x1,0x1,399⟩,
  ⟨[19,12,10,10],0x1,0x1,400⟩,
  ⟨[19,12,11,7],0x1,0x1,401⟩,
  ⟨[19,12,11,8],0x1,0x1,402⟩,
  ⟨[19,12,11,9],0x1,0x1,403⟩,
  ⟨[19,12,11,10],0x1,0x1,404⟩,
  ⟨[19,12,11,11],0x1,0x1,405⟩,
  ⟨[19,12,12,6],0x1,0x1,406⟩,
  ⟨[19,12,12,7],0x1,0x1,407⟩,
  ⟨[19,12,12,8],0x1,0x1,408⟩,
  ⟨[19,12,12,9],0x1,0x1,409⟩,
  ⟨[19,12,12,10],0x1,0x1,410⟩,
  ⟨[19,13,9,8],0x1,0x1,413⟩,
  ⟨[19,13,9,9],0x1,0x1,414⟩]
def gateData150 : Array RowGate := #[
  ⟨[19,13,10,8],0x1,0x1,415⟩,
  ⟨[19,13,10,9],0x1,0x1,416⟩,
  ⟨[19,13,10,10],0x1,0x1,417⟩,
  ⟨[19,13,11,7],0x1,0x1,418⟩,
  ⟨[19,13,11,8],0x1,0x1,419⟩,
  ⟨[19,13,11,9],0x1,0x1,420⟩,
  ⟨[19,13,11,10],0x1,0x1,421⟩,
  ⟨[19,13,12,6],0x1,0x1,423⟩,
  ⟨[19,13,12,7],0x1,0x1,424⟩,
  ⟨[19,13,12,8],0x1,0x1,425⟩,
  ⟨[19,13,12,9],0x1,0x1,426⟩,
  ⟨[19,13,13,6],0x1,0x1,430⟩,
  ⟨[19,13,13,7],0x1,0x1,431⟩,
  ⟨[19,13,13,8],0x1,0x1,432⟩,
  ⟨[19,14,9,8],0x1,0x1,438⟩,
  ⟨[19,14,9,9],0x1,0x1,439⟩]
def gateData151 : Array RowGate := #[
  ⟨[19,14,10,8],0x1,0x1,440⟩,
  ⟨[19,14,10,9],0x1,0x1,441⟩,
  ⟨[19,14,10,10],0x1,0x1,442⟩,
  ⟨[19,14,11,7],0x1,0x1,443⟩,
  ⟨[19,14,11,8],0x1,0x1,444⟩,
  ⟨[19,14,11,9],0x1,0x1,445⟩,
  ⟨[19,14,12,6],0x1,0x1,448⟩,
  ⟨[19,14,12,7],0x1,0x1,449⟩,
  ⟨[19,14,12,8],0x1,0x1,450⟩,
  ⟨[19,14,13,6],0x1,0x1,455⟩,
  ⟨[19,14,13,7],0x1,0x1,456⟩,
  ⟨[19,14,14,6],0x1,0x1,463⟩,
  ⟨[19,15,9,8],0x1,0x1,472⟩,
  ⟨[19,15,9,9],0x1,0x1,473⟩,
  ⟨[19,15,10,8],0x1,0x1,474⟩,
  ⟨[19,15,10,9],0x1,0x1,475⟩]
def gateData152 : Array RowGate := #[
  ⟨[19,15,11,7],0x1,0x1,477⟩,
  ⟨[19,15,11,8],0x1,0x1,478⟩,
  ⟨[19,15,12,6],0x1,0x1,482⟩,
  ⟨[19,15,12,7],0x1,0x1,483⟩,
  ⟨[19,15,13,6],0x1,0x1,489⟩,
  ⟨[19,16,9,8],0x1,0x1,517⟩,
  ⟨[19,16,9,9],0x1,0x1,518⟩,
  ⟨[19,16,10,8],0x1,0x1,519⟩,
  ⟨[19,16,11,7],0x1,0x1,522⟩,
  ⟨[19,16,12,6],0x1,0x1,527⟩,
  ⟨[19,17,9,8],0x1,0x1,574⟩,
  ⟨[19,18,18,17],0x1,0x1,727⟩,
  ⟨[19,19,17,17],0x1,0x1,798⟩,
  ⟨[19,19,18,16],0x1,0x1,811⟩,
  ⟨[19,19,19,15],0x1,0x1,823⟩,
  ⟨[20,9,9,8],0x1,0x1,379⟩]
def gateData153 : Array RowGate := #[
  ⟨[20,9,9,9],0x1,0x1,380⟩,
  ⟨[20,10,9,8],0x1,0x1,381⟩,
  ⟨[20,10,9,9],0x1,0x1,382⟩,
  ⟨[20,10,10,8],0x1,0x1,383⟩,
  ⟨[20,10,10,9],0x1,0x1,384⟩,
  ⟨[20,10,10,10],0x1,0x1,385⟩,
  ⟨[20,11,9,8],0x1,0x1,386⟩,
  ⟨[20,11,9,9],0x1,0x1,387⟩,
  ⟨[20,11,10,8],0x1,0x1,388⟩,
  ⟨[20,11,10,9],0x1,0x1,389⟩,
  ⟨[20,11,10,10],0x1,0x1,390⟩,
  ⟨[20,11,11,7],0x1,0x1,391⟩,
  ⟨[20,11,11,8],0x1,0x1,392⟩,
  ⟨[20,11,11,9],0x1,0x1,393⟩,
  ⟨[20,11,11,10],0x1,0x1,394⟩,
  ⟨[20,12,9,8],0x1,0x1,396⟩]
def gateData154 : Array RowGate := #[
  ⟨[20,12,9,9],0x1,0x1,397⟩,
  ⟨[20,12,10,8],0x1,0x1,398⟩,
  ⟨[20,12,10,9],0x1,0x1,399⟩,
  ⟨[20,12,10,10],0x1,0x1,400⟩,
  ⟨[20,12,11,7],0x1,0x1,401⟩,
  ⟨[20,12,11,8],0x1,0x1,402⟩,
  ⟨[20,12,11,9],0x1,0x1,403⟩,
  ⟨[20,12,12,6],0x1,0x1,406⟩,
  ⟨[20,12,12,7],0x1,0x1,407⟩,
  ⟨[20,12,12,8],0x1,0x1,408⟩,
  ⟨[20,13,9,8],0x1,0x1,413⟩,
  ⟨[20,13,9,9],0x1,0x1,414⟩,
  ⟨[20,13,10,8],0x1,0x1,415⟩,
  ⟨[20,13,10,9],0x1,0x1,416⟩,
  ⟨[20,13,11,7],0x1,0x1,418⟩,
  ⟨[20,13,11,8],0x1,0x1,419⟩]
def gateData155 : Array RowGate := #[
  ⟨[20,13,12,6],0x1,0x1,423⟩,
  ⟨[20,13,12,7],0x1,0x1,424⟩,
  ⟨[20,13,13,6],0x1,0x1,430⟩,
  ⟨[20,14,9,8],0x1,0x1,438⟩,
  ⟨[20,14,9,9],0x1,0x1,439⟩,
  ⟨[20,14,10,8],0x1,0x1,440⟩,
  ⟨[20,14,11,7],0x1,0x1,443⟩,
  ⟨[20,14,12,6],0x1,0x1,448⟩,
  ⟨[20,15,9,8],0x1,0x1,472⟩,
  ⟨[20,18,17,17],0x1,0x1,713⟩,
  ⟨[20,18,18,16],0x1,0x1,726⟩,
  ⟨[20,19,17,16],0x1,0x1,797⟩,
  ⟨[20,19,18,15],0x1,0x1,810⟩,
  ⟨[20,19,19,14],0x1,0x1,822⟩,
  ⟨[20,20,16,16],0x1,0x1,880⟩,
  ⟨[20,20,17,15],0x1,0x1,891⟩]
def gateData156 : Array RowGate := #[
  ⟨[20,20,18,14],0x1,0x1,902⟩,
  ⟨[20,20,19,13],0x1,0x1,912⟩,
  ⟨[20,20,20,12],0x1,0x1,921⟩,
  ⟨[21,9,9,8],0x1,0x1,379⟩,
  ⟨[21,9,9,9],0x1,0x1,380⟩,
  ⟨[21,10,9,8],0x1,0x1,381⟩,
  ⟨[21,10,9,9],0x1,0x1,382⟩,
  ⟨[21,10,10,8],0x1,0x1,383⟩,
  ⟨[21,10,10,9],0x1,0x1,384⟩,
  ⟨[21,10,10,10],0x1,0x1,385⟩,
  ⟨[21,11,9,8],0x1,0x1,386⟩,
  ⟨[21,11,9,9],0x1,0x1,387⟩,
  ⟨[21,11,10,8],0x1,0x1,388⟩,
  ⟨[21,11,10,9],0x1,0x1,389⟩,
  ⟨[21,11,11,7],0x1,0x1,391⟩,
  ⟨[21,11,11,8],0x1,0x1,392⟩]
def gateData157 : Array RowGate := #[
  ⟨[21,12,9,8],0x1,0x1,396⟩,
  ⟨[21,12,9,9],0x1,0x1,397⟩,
  ⟨[21,12,10,8],0x1,0x1,398⟩,
  ⟨[21,12,11,7],0x1,0x1,401⟩,
  ⟨[21,12,12,6],0x1,0x1,406⟩,
  ⟨[21,13,9,8],0x1,0x1,413⟩,
  ⟨[21,17,17,17],0x1,0x1,643⟩,
  ⟨[21,18,17,16],0x1,0x1,712⟩,
  ⟨[21,18,18,15],0x1,0x1,725⟩,
  ⟨[21,19,16,16],0x1,0x1,785⟩,
  ⟨[21,19,17,15],0x1,0x1,796⟩,
  ⟨[21,19,18,14],0x1,0x1,809⟩,
  ⟨[21,19,19,13],0x1,0x1,821⟩,
  ⟨[21,20,16,15],0x1,0x1,879⟩,
  ⟨[21,20,17,14],0x1,0x1,890⟩,
  ⟨[21,20,18,13],0x1,0x1,901⟩]
def gateData158 : Array RowGate := #[
  ⟨[21,20,19,12],0x1,0x1,911⟩,
  ⟨[21,20,20,11],0x1,0x1,920⟩,
  ⟨[21,21,15,15],0x1,0x1,966⟩,
  ⟨[21,21,16,14],0x1,0x1,976⟩,
  ⟨[21,21,17,13],0x1,0x1,985⟩,
  ⟨[21,21,18,12],0x1,0x1,994⟩,
  ⟨[21,21,19,11],0x1,0x1,1002⟩,
  ⟨[21,21,20,10],0x1,0x1,1009⟩,
  ⟨[21,21,21,9],0x1,0x1,1015⟩,
  ⟨[22,9,9,8],0x1,0x1,379⟩,
  ⟨[22,9,9,9],0x1,0x1,380⟩,
  ⟨[22,10,9,8],0x1,0x1,381⟩,
  ⟨[22,10,9,9],0x1,0x1,382⟩,
  ⟨[22,10,10,8],0x1,0x1,383⟩,
  ⟨[22,11,9,8],0x1,0x1,386⟩,
  ⟨[22,17,17,16],0x1,0x1,642⟩]
def gateData159 : Array RowGate := #[
  ⟨[22,18,16,16],0x1,0x1,700⟩,
  ⟨[22,18,17,15],0x1,0x1,711⟩,
  ⟨[22,18,18,14],0x1,0x1,724⟩,
  ⟨[22,19,16,15],0x1,0x1,784⟩,
  ⟨[22,19,17,14],0x1,0x1,795⟩,
  ⟨[22,19,18,13],0x1,0x1,808⟩,
  ⟨[22,19,19,12],0x1,0x1,820⟩,
  ⟨[22,20,15,15],0x1,0x1,868⟩,
  ⟨[22,20,16,14],0x1,0x1,878⟩,
  ⟨[22,20,17,13],0x1,0x1,889⟩,
  ⟨[22,20,18,12],0x1,0x1,900⟩,
  ⟨[22,20,19,11],0x1,0x1,910⟩,
  ⟨[22,20,20,10],0x1,0x1,919⟩,
  ⟨[22,21,15,14],0x1,0x1,965⟩,
  ⟨[22,21,16,13],0x1,0x1,975⟩,
  ⟨[22,21,17,12],0x1,0x1,984⟩]
def gateData160 : Array RowGate := #[
  ⟨[22,21,18,11],0x1,0x1,993⟩,
  ⟨[22,21,19,10],0x1,0x1,1001⟩,
  ⟨[22,21,20,9],0x1,0x1,1008⟩,
  ⟨[22,21,21,8],0x1,0x1,1014⟩,
  ⟨[22,22,14,14],0x1,0x1,1049⟩,
  ⟨[22,22,15,13],0x1,0x1,1058⟩,
  ⟨[22,22,16,12],0x1,0x1,1066⟩,
  ⟨[22,22,17,11],0x1,0x1,1073⟩,
  ⟨[22,22,18,10],0x1,0x1,1080⟩,
  ⟨[22,22,19,9],0x1,0x1,1086⟩,
  ⟨[22,22,20,8],0x1,0x1,1091⟩,
  ⟨[22,22,21,7],0x1,0x1,1095⟩,
  ⟨[22,22,22,6],0x1,0x1,1098⟩,
  ⟨[23,9,9,8],0x1,0x1,379⟩,
  ⟨[23,17,16,16],0x1,0x1,630⟩,
  ⟨[23,17,17,15],0x1,0x1,641⟩]
def gateData161 : Array RowGate := #[
  ⟨[23,18,16,15],0x1,0x1,699⟩,
  ⟨[23,18,17,14],0x1,0x1,710⟩,
  ⟨[23,18,18,13],0x1,0x1,723⟩,
  ⟨[23,19,15,15],0x1,0x1,773⟩,
  ⟨[23,19,16,14],0x1,0x1,783⟩,
  ⟨[23,19,17,13],0x1,0x1,794⟩,
  ⟨[23,19,18,12],0x1,0x1,807⟩,
  ⟨[23,19,19,11],0x1,0x1,819⟩,
  ⟨[23,20,15,14],0x1,0x1,867⟩,
  ⟨[23,20,16,13],0x1,0x1,877⟩,
  ⟨[23,20,17,12],0x1,0x1,888⟩,
  ⟨[23,20,18,11],0x1,0x1,899⟩,
  ⟨[23,20,19,10],0x1,0x1,909⟩,
  ⟨[23,20,20,9],0x1,0x1,918⟩,
  ⟨[23,21,14,14],0x1,0x1,955⟩,
  ⟨[23,21,15,13],0x1,0x1,964⟩]
def gateData162 : Array RowGate := #[
  ⟨[23,21,16,12],0x1,0x1,974⟩,
  ⟨[23,21,17,11],0x1,0x1,983⟩,
  ⟨[23,21,18,10],0x1,0x1,992⟩,
  ⟨[23,21,19,9],0x1,0x1,1000⟩,
  ⟨[23,21,20,8],0x1,0x1,1007⟩,
  ⟨[23,21,21,7],0x1,0x1,1013⟩,
  ⟨[23,22,14,13],0x1,0x1,1048⟩,
  ⟨[23,22,15,12],0x1,0x1,1057⟩,
  ⟨[23,22,16,11],0x1,0x1,1065⟩,
  ⟨[23,22,17,10],0x1,0x1,1072⟩,
  ⟨[23,22,18,9],0x1,0x1,1079⟩,
  ⟨[23,22,19,8],0x1,0x1,1085⟩,
  ⟨[23,22,20,7],0x1,0x1,1090⟩,
  ⟨[23,22,21,6],0x1,0x1,1094⟩,
  ⟨[23,22,22,5],0x1,0x1,1097⟩,
  ⟨[23,23,13,13],0x1,0x1,1123⟩]
def gateData163 : Array RowGate := #[
  ⟨[23,23,14,12],0x1,0x1,1130⟩,
  ⟨[23,23,15,11],0x1,0x1,1137⟩,
  ⟨[23,23,16,10],0x1,0x1,1143⟩,
  ⟨[23,23,17,9],0x1,0x1,1148⟩,
  ⟨[23,23,18,8],0x1,0x1,1153⟩,
  ⟨[23,23,19,7],0x1,0x1,1157⟩,
  ⟨[23,23,20,6],0x1,0x1,1160⟩,
  ⟨[23,23,21,5],0x1,0x1,1162⟩,
  ⟨[23,23,22,4],0x1,0x1,1163⟩,
  ⟨[24,16,16,16],0x1,0x1,573⟩,
  ⟨[24,17,16,15],0x1,0x1,629⟩,
  ⟨[24,17,17,14],0x1,0x1,640⟩,
  ⟨[24,18,15,15],0x1,0x1,688⟩,
  ⟨[24,18,16,14],0x1,0x1,698⟩,
  ⟨[24,18,17,13],0x1,0x1,709⟩,
  ⟨[24,18,18,12],0x1,0x1,722⟩]
def gateData164 : Array RowGate := #[
  ⟨[24,19,15,14],0x1,0x1,772⟩,
  ⟨[24,19,16,13],0x1,0x1,782⟩,
  ⟨[24,19,17,12],0x1,0x1,793⟩,
  ⟨[24,19,18,11],0x1,0x1,806⟩,
  ⟨[24,19,19,10],0x1,0x1,818⟩,
  ⟨[24,20,14,14],0x1,0x1,857⟩,
  ⟨[24,20,15,13],0x1,0x1,866⟩,
  ⟨[24,20,16,12],0x1,0x1,876⟩,
  ⟨[24,20,17,11],0x1,0x1,887⟩,
  ⟨[24,20,18,10],0x1,0x1,898⟩,
  ⟨[24,20,19,9],0x1,0x1,908⟩,
  ⟨[24,20,20,8],0x1,0x1,917⟩,
  ⟨[24,21,14,13],0x1,0x1,954⟩,
  ⟨[24,21,15,12],0x1,0x1,963⟩,
  ⟨[24,21,16,11],0x1,0x1,973⟩,
  ⟨[24,21,17,10],0x1,0x1,982⟩]
def gateData165 : Array RowGate := #[
  ⟨[24,21,18,9],0x1,0x1,991⟩,
  ⟨[24,21,19,8],0x1,0x1,999⟩,
  ⟨[24,21,20,7],0x1,0x1,1006⟩,
  ⟨[24,21,21,6],0x1,0x1,1012⟩,
  ⟨[24,22,13,13],0x1,0x1,1040⟩,
  ⟨[24,22,14,12],0x1,0x1,1047⟩,
  ⟨[24,22,15,11],0x1,0x1,1056⟩,
  ⟨[24,22,16,10],0x1,0x1,1064⟩,
  ⟨[24,22,17,9],0x1,0x1,1071⟩,
  ⟨[24,22,18,8],0x1,0x1,1078⟩,
  ⟨[24,22,19,7],0x1,0x1,1084⟩,
  ⟨[24,22,20,6],0x1,0x1,1089⟩,
  ⟨[24,22,21,5],0x1,0x1,1093⟩,
  ⟨[24,22,22,4],0x1,0x1,1096⟩,
  ⟨[24,23,13,12],0x1,0x1,1122⟩,
  ⟨[24,23,14,11],0x1,0x1,1129⟩]
def gateData166 : Array RowGate := #[
  ⟨[24,23,15,10],0x1,0x1,1136⟩,
  ⟨[24,23,16,9],0x1,0x1,1142⟩,
  ⟨[24,23,17,8],0x1,0x1,1147⟩,
  ⟨[24,23,18,7],0x1,0x1,1152⟩,
  ⟨[24,23,19,6],0x1,0x1,1156⟩,
  ⟨[24,23,20,5],0x1,0x1,1159⟩,
  ⟨[24,23,21,4],0x1,0x1,1161⟩,
  ⟨[24,24,12,12],0x1,0x1,1180⟩,
  ⟨[24,24,13,11],0x1,0x1,1186⟩,
  ⟨[24,24,14,10],0x1,0x1,1191⟩,
  ⟨[24,24,15,9],0x1,0x1,1196⟩,
  ⟨[24,24,16,8],0x1,0x1,1200⟩,
  ⟨[24,24,17,7],0x1,0x1,1203⟩,
  ⟨[24,24,18,6],0x1,0x1,1206⟩,
  ⟨[24,24,19,5],0x1,0x1,1208⟩,
  ⟨[24,24,20,4],0x1,0x1,1209⟩]
def gateData167 : Array RowGate := #[
  ⟨[25,16,16,15],0x1,0x1,572⟩,
  ⟨[25,17,15,15],0x1,0x1,618⟩,
  ⟨[25,17,16,14],0x1,0x1,628⟩,
  ⟨[25,17,17,13],0x1,0x1,639⟩,
  ⟨[25,18,15,14],0x1,0x1,687⟩,
  ⟨[25,18,16,13],0x1,0x1,697⟩,
  ⟨[25,18,17,12],0x1,0x1,708⟩,
  ⟨[25,18,18,11],0x1,0x1,721⟩,
  ⟨[25,19,14,14],0x1,0x1,762⟩,
  ⟨[25,19,15,13],0x1,0x1,771⟩,
  ⟨[25,19,16,12],0x1,0x1,781⟩,
  ⟨[25,19,17,11],0x1,0x1,792⟩,
  ⟨[25,19,18,10],0x1,0x1,805⟩,
  ⟨[25,19,19,9],0x1,0x1,817⟩,
  ⟨[25,20,14,13],0x1,0x1,856⟩,
  ⟨[25,20,15,12],0x1,0x1,865⟩]
def gateData168 : Array RowGate := #[
  ⟨[25,20,16,11],0x1,0x1,875⟩,
  ⟨[25,20,17,10],0x1,0x1,886⟩,
  ⟨[25,20,18,9],0x1,0x1,897⟩,
  ⟨[25,20,19,8],0x1,0x1,907⟩,
  ⟨[25,20,20,7],0x1,0x1,916⟩,
  ⟨[25,21,13,13],0x1,0x1,946⟩,
  ⟨[25,21,14,12],0x1,0x1,953⟩,
  ⟨[25,21,15,11],0x1,0x1,962⟩,
  ⟨[25,21,16,10],0x1,0x1,972⟩,
  ⟨[25,21,17,9],0x1,0x1,981⟩,
  ⟨[25,21,18,8],0x1,0x1,990⟩,
  ⟨[25,21,19,7],0x1,0x1,998⟩,
  ⟨[25,21,20,6],0x1,0x1,1005⟩,
  ⟨[25,21,21,5],0x1,0x1,1011⟩,
  ⟨[25,22,13,12],0x1,0x1,1039⟩,
  ⟨[25,22,14,11],0x1,0x1,1046⟩]
def gateData169 : Array RowGate := #[
  ⟨[25,22,15,10],0x1,0x1,1055⟩,
  ⟨[25,22,16,9],0x1,0x1,1063⟩,
  ⟨[25,22,17,8],0x1,0x1,1070⟩,
  ⟨[25,22,18,7],0x1,0x1,1077⟩,
  ⟨[25,22,19,6],0x1,0x1,1083⟩,
  ⟨[25,22,20,5],0x1,0x1,1088⟩,
  ⟨[25,22,21,4],0x1,0x1,1092⟩,
  ⟨[25,23,12,12],0x1,0x1,1115⟩,
  ⟨[25,23,13,11],0x1,0x1,1121⟩,
  ⟨[25,23,14,10],0x1,0x1,1128⟩,
  ⟨[25,23,15,9],0x1,0x1,1135⟩,
  ⟨[25,23,16,8],0x1,0x1,1141⟩,
  ⟨[25,23,17,7],0x1,0x1,1146⟩,
  ⟨[25,23,18,6],0x1,0x1,1151⟩,
  ⟨[25,23,19,5],0x1,0x1,1155⟩,
  ⟨[25,23,20,4],0x1,0x1,1158⟩]
def gateData170 : Array RowGate := #[
  ⟨[25,24,12,11],0x1,0x1,1179⟩,
  ⟨[25,24,13,10],0x1,0x1,1185⟩,
  ⟨[25,24,14,9],0x1,0x1,1190⟩,
  ⟨[25,24,15,8],0x1,0x1,1195⟩,
  ⟨[25,24,16,7],0x1,0x1,1199⟩,
  ⟨[25,24,17,6],0x1,0x1,1202⟩,
  ⟨[25,24,18,5],0x1,0x1,1205⟩,
  ⟨[25,24,19,4],0x1,0x1,1207⟩,
  ⟨[25,25,11,11],0x1,0x1,1220⟩,
  ⟨[25,25,12,10],0x1,0x1,1225⟩,
  ⟨[25,25,13,9],0x1,0x1,1229⟩,
  ⟨[25,25,14,8],0x1,0x1,1232⟩,
  ⟨[25,25,15,7],0x1,0x1,1235⟩,
  ⟨[25,25,16,6],0x1,0x1,1237⟩,
  ⟨[25,25,17,5],0x1,0x1,1238⟩,
  ⟨[25,25,18,4],0x1,0x1,1239⟩]
def gateData171 : Array RowGate := #[
  ⟨[26,16,15,15],0x1,0x1,561⟩,
  ⟨[26,16,16,14],0x1,0x1,571⟩,
  ⟨[26,17,15,14],0x1,0x1,617⟩,
  ⟨[26,17,16,13],0x1,0x1,627⟩,
  ⟨[26,17,17,12],0x1,0x1,638⟩,
  ⟨[26,18,14,14],0x1,0x1,677⟩,
  ⟨[26,18,15,13],0x1,0x1,686⟩,
  ⟨[26,18,16,12],0x1,0x1,696⟩,
  ⟨[26,18,17,11],0x1,0x1,707⟩,
  ⟨[26,18,18,10],0x1,0x1,720⟩,
  ⟨[26,19,14,13],0x1,0x1,761⟩,
  ⟨[26,19,15,12],0x1,0x1,770⟩,
  ⟨[26,19,16,11],0x1,0x1,780⟩,
  ⟨[26,19,17,10],0x1,0x1,791⟩,
  ⟨[26,19,18,9],0x1,0x1,804⟩,
  ⟨[26,19,19,8],0x1,0x1,816⟩]
def gateData172 : Array RowGate := #[
  ⟨[26,20,13,13],0x1,0x1,848⟩,
  ⟨[26,20,14,12],0x1,0x1,855⟩,
  ⟨[26,20,15,11],0x1,0x1,864⟩,
  ⟨[26,20,16,10],0x1,0x1,874⟩,
  ⟨[26,20,17,9],0x1,0x1,885⟩,
  ⟨[26,20,18,8],0x1,0x1,896⟩,
  ⟨[26,20,19,7],0x1,0x1,906⟩,
  ⟨[26,20,20,6],0x1,0x1,915⟩,
  ⟨[26,21,13,12],0x1,0x1,945⟩,
  ⟨[26,21,14,11],0x1,0x1,952⟩,
  ⟨[26,21,15,10],0x1,0x1,961⟩,
  ⟨[26,21,16,9],0x1,0x1,971⟩,
  ⟨[26,21,17,8],0x1,0x1,980⟩,
  ⟨[26,21,18,7],0x1,0x1,989⟩,
  ⟨[26,21,19,6],0x1,0x1,997⟩,
  ⟨[26,21,20,5],0x1,0x1,1004⟩]
def gateData173 : Array RowGate := #[
  ⟨[26,21,21,4],0x1,0x1,1010⟩,
  ⟨[26,22,12,12],0x1,0x1,1032⟩,
  ⟨[26,22,13,11],0x1,0x1,1038⟩,
  ⟨[26,22,14,10],0x1,0x1,1045⟩,
  ⟨[26,22,15,9],0x1,0x1,1054⟩,
  ⟨[26,22,16,8],0x1,0x1,1062⟩,
  ⟨[26,22,17,7],0x1,0x1,1069⟩,
  ⟨[26,22,18,6],0x1,0x1,1076⟩,
  ⟨[26,22,19,5],0x1,0x1,1082⟩,
  ⟨[26,22,20,4],0x1,0x1,1087⟩,
  ⟨[26,23,12,11],0x1,0x1,1114⟩,
  ⟨[26,23,13,10],0x1,0x1,1120⟩,
  ⟨[26,23,14,9],0x1,0x1,1127⟩,
  ⟨[26,23,15,8],0x1,0x1,1134⟩,
  ⟨[26,23,16,7],0x1,0x1,1140⟩,
  ⟨[26,23,17,6],0x1,0x1,1145⟩]
def gateData174 : Array RowGate := #[
  ⟨[26,23,18,5],0x1,0x1,1150⟩,
  ⟨[26,23,19,4],0x1,0x1,1154⟩,
  ⟨[26,24,11,11],0x1,0x1,1173⟩,
  ⟨[26,24,12,10],0x1,0x1,1178⟩,
  ⟨[26,24,13,9],0x1,0x1,1184⟩,
  ⟨[26,24,14,8],0x1,0x1,1189⟩,
  ⟨[26,24,15,7],0x1,0x1,1194⟩,
  ⟨[26,24,16,6],0x1,0x1,1198⟩,
  ⟨[26,24,17,5],0x1,0x1,1201⟩,
  ⟨[26,24,18,4],0x1,0x1,1204⟩,
  ⟨[26,25,11,10],0x1,0x1,1219⟩,
  ⟨[26,25,12,9],0x1,0x1,1224⟩,
  ⟨[26,25,13,8],0x1,0x1,1228⟩,
  ⟨[26,25,14,7],0x1,0x1,1231⟩,
  ⟨[26,25,15,6],0x1,0x1,1234⟩,
  ⟨[26,25,16,5],0x1,0x1,1236⟩]
def gateData175 : Array RowGate := #[
  ⟨[26,26,10,10],0x1,0x1,1246⟩,
  ⟨[26,26,11,9],0x1,0x1,1249⟩,
  ⟨[26,26,12,8],0x1,0x1,1252⟩,
  ⟨[26,26,13,7],0x1,0x1,1254⟩,
  ⟨[26,26,14,6],0x1,0x1,1255⟩,
  ⟨[26,26,15,5],0x1,0x1,1256⟩,
  ⟨[27,15,15,15],0x1,0x1,516⟩,
  ⟨[27,16,15,14],0x1,0x1,560⟩,
  ⟨[27,16,16,13],0x1,0x1,570⟩,
  ⟨[27,17,14,14],0x1,0x1,607⟩,
  ⟨[27,17,15,13],0x1,0x1,616⟩,
  ⟨[27,17,16,12],0x1,0x1,626⟩,
  ⟨[27,17,17,11],0x1,0x1,637⟩,
  ⟨[27,18,14,13],0x1,0x1,676⟩,
  ⟨[27,18,15,12],0x1,0x1,685⟩,
  ⟨[27,18,16,11],0x1,0x1,695⟩]
def gateData176 : Array RowGate := #[
  ⟨[27,18,17,10],0x1,0x1,706⟩,
  ⟨[27,18,18,9],0x1,0x1,719⟩,
  ⟨[27,19,13,13],0x1,0x1,753⟩,
  ⟨[27,19,14,12],0x1,0x1,760⟩,
  ⟨[27,19,15,11],0x1,0x1,769⟩,
  ⟨[27,19,16,10],0x1,0x1,779⟩,
  ⟨[27,19,17,9],0x1,0x1,790⟩,
  ⟨[27,19,18,8],0x1,0x1,803⟩,
  ⟨[27,19,19,7],0x1,0x1,815⟩,
  ⟨[27,20,13,12],0x1,0x1,847⟩,
  ⟨[27,20,14,11],0x1,0x1,854⟩,
  ⟨[27,20,15,10],0x1,0x1,863⟩,
  ⟨[27,20,16,9],0x1,0x1,873⟩,
  ⟨[27,20,17,8],0x1,0x1,884⟩,
  ⟨[27,20,18,7],0x1,0x1,895⟩,
  ⟨[27,20,19,6],0x1,0x1,905⟩]
def gateData177 : Array RowGate := #[
  ⟨[27,20,20,5],0x1,0x1,914⟩,
  ⟨[27,21,12,12],0x1,0x1,938⟩,
  ⟨[27,21,13,11],0x1,0x1,944⟩,
  ⟨[27,21,14,10],0x1,0x1,951⟩,
  ⟨[27,21,15,9],0x1,0x1,960⟩,
  ⟨[27,21,16,8],0x1,0x1,970⟩,
  ⟨[27,21,17,7],0x1,0x1,979⟩,
  ⟨[27,21,18,6],0x1,0x1,988⟩,
  ⟨[27,21,19,5],0x1,0x1,996⟩,
  ⟨[27,21,20,4],0x1,0x1,1003⟩,
  ⟨[27,22,12,11],0x1,0x1,1031⟩,
  ⟨[27,22,13,10],0x1,0x1,1037⟩,
  ⟨[27,22,14,9],0x1,0x1,1044⟩,
  ⟨[27,22,15,8],0x1,0x1,1053⟩,
  ⟨[27,22,16,7],0x1,0x1,1061⟩,
  ⟨[27,22,17,6],0x1,0x1,1068⟩]
def gateData178 : Array RowGate := #[
  ⟨[27,22,18,5],0x1,0x1,1075⟩,
  ⟨[27,22,19,4],0x1,0x1,1081⟩,
  ⟨[27,23,11,11],0x1,0x1,1108⟩,
  ⟨[27,23,12,10],0x1,0x1,1113⟩,
  ⟨[27,23,13,9],0x1,0x1,1119⟩,
  ⟨[27,23,14,8],0x1,0x1,1126⟩,
  ⟨[27,23,15,7],0x1,0x1,1133⟩,
  ⟨[27,23,16,6],0x1,0x1,1139⟩,
  ⟨[27,23,17,5],0x1,0x1,1144⟩,
  ⟨[27,23,18,4],0x1,0x1,1149⟩,
  ⟨[27,24,11,10],0x1,0x1,1172⟩,
  ⟨[27,24,12,9],0x1,0x1,1177⟩,
  ⟨[27,24,13,8],0x1,0x1,1183⟩,
  ⟨[27,24,14,7],0x1,0x1,1188⟩,
  ⟨[27,24,15,6],0x1,0x1,1193⟩,
  ⟨[27,24,16,5],0x1,0x1,1197⟩]
def gateData179 : Array RowGate := #[
  ⟨[27,25,10,10],0x1,0x1,1215⟩,
  ⟨[27,25,11,9],0x1,0x1,1218⟩,
  ⟨[27,25,12,8],0x1,0x1,1223⟩,
  ⟨[27,25,13,7],0x1,0x1,1227⟩,
  ⟨[27,25,14,6],0x1,0x1,1230⟩,
  ⟨[27,25,15,5],0x1,0x1,1233⟩,
  ⟨[27,26,10,9],0x1,0x1,1245⟩,
  ⟨[27,26,11,8],0x1,0x1,1248⟩,
  ⟨[27,26,12,7],0x1,0x1,1251⟩,
  ⟨[27,26,13,6],0x1,0x1,1253⟩,
  ⟨[27,27,9,9],0x1,0x1,1262⟩,
  ⟨[27,27,10,8],0x1,0x1,1263⟩,
  ⟨[27,27,11,7],0x1,0x1,1264⟩,
  ⟨[27,27,12,6],0x1,0x1,1265⟩,
  ⟨[28,15,15,14],0x1,0x1,515⟩,
  ⟨[28,16,14,14],0x1,0x1,550⟩]
def gateData180 : Array RowGate := #[
  ⟨[28,16,15,13],0x1,0x1,559⟩,
  ⟨[28,16,16,12],0x1,0x1,569⟩,
  ⟨[28,17,14,13],0x1,0x1,606⟩,
  ⟨[28,17,15,12],0x1,0x1,615⟩,
  ⟨[28,17,16,11],0x1,0x1,625⟩,
  ⟨[28,17,17,10],0x1,0x1,636⟩,
  ⟨[28,18,13,13],0x1,0x1,668⟩,
  ⟨[28,18,14,12],0x1,0x1,675⟩,
  ⟨[28,18,15,11],0x1,0x1,684⟩,
  ⟨[28,18,16,10],0x1,0x1,694⟩,
  ⟨[28,18,17,9],0x1,0x1,705⟩,
  ⟨[28,18,18,8],0x1,0x1,718⟩,
  ⟨[28,19,13,12],0x1,0x1,752⟩,
  ⟨[28,19,14,11],0x1,0x1,759⟩,
  ⟨[28,19,15,10],0x1,0x1,768⟩,
  ⟨[28,19,16,9],0x1,0x1,778⟩]
def gateData181 : Array RowGate := #[
  ⟨[28,19,17,8],0x1,0x1,789⟩,
  ⟨[28,19,18,7],0x1,0x1,802⟩,
  ⟨[28,19,19,6],0x1,0x1,814⟩,
  ⟨[28,20,12,12],0x1,0x1,840⟩,
  ⟨[28,20,13,11],0x1,0x1,846⟩,
  ⟨[28,20,14,10],0x1,0x1,853⟩,
  ⟨[28,20,15,9],0x1,0x1,862⟩,
  ⟨[28,20,16,8],0x1,0x1,872⟩,
  ⟨[28,20,17,7],0x1,0x1,883⟩,
  ⟨[28,20,18,6],0x1,0x1,894⟩,
  ⟨[28,20,19,5],0x1,0x1,904⟩,
  ⟨[28,20,20,4],0x1,0x1,913⟩,
  ⟨[28,21,12,11],0x1,0x1,937⟩,
  ⟨[28,21,13,10],0x1,0x1,943⟩,
  ⟨[28,21,14,9],0x1,0x1,950⟩,
  ⟨[28,21,15,8],0x1,0x1,959⟩]
def gateData182 : Array RowGate := #[
  ⟨[28,21,16,7],0x1,0x1,969⟩,
  ⟨[28,21,17,6],0x1,0x1,978⟩,
  ⟨[28,21,18,5],0x1,0x1,987⟩,
  ⟨[28,21,19,4],0x1,0x1,995⟩,
  ⟨[28,22,11,11],0x1,0x1,1025⟩,
  ⟨[28,22,12,10],0x1,0x1,1030⟩,
  ⟨[28,22,13,9],0x1,0x1,1036⟩,
  ⟨[28,22,14,8],0x1,0x1,1043⟩,
  ⟨[28,22,15,7],0x1,0x1,1052⟩,
  ⟨[28,22,16,6],0x1,0x1,1060⟩,
  ⟨[28,22,17,5],0x1,0x1,1067⟩,
  ⟨[28,22,18,4],0x1,0x1,1074⟩,
  ⟨[28,23,11,10],0x1,0x1,1107⟩,
  ⟨[28,23,12,9],0x1,0x1,1112⟩,
  ⟨[28,23,13,8],0x1,0x1,1118⟩,
  ⟨[28,23,14,7],0x1,0x1,1125⟩]
def gateData183 : Array RowGate := #[
  ⟨[28,23,15,6],0x1,0x1,1132⟩,
  ⟨[28,23,16,5],0x1,0x1,1138⟩,
  ⟨[28,24,10,10],0x1,0x1,1168⟩,
  ⟨[28,24,11,9],0x1,0x1,1171⟩,
  ⟨[28,24,12,8],0x1,0x1,1176⟩,
  ⟨[28,24,13,7],0x1,0x1,1182⟩,
  ⟨[28,24,14,6],0x1,0x1,1187⟩,
  ⟨[28,24,15,5],0x1,0x1,1192⟩,
  ⟨[28,25,10,9],0x1,0x1,1214⟩,
  ⟨[28,25,11,8],0x1,0x1,1217⟩,
  ⟨[28,25,12,7],0x1,0x1,1222⟩,
  ⟨[28,25,13,6],0x1,0x1,1226⟩,
  ⟨[28,26,9,9],0x1,0x1,1243⟩,
  ⟨[28,26,10,8],0x1,0x1,1244⟩,
  ⟨[28,26,11,7],0x1,0x1,1247⟩,
  ⟨[28,26,12,6],0x1,0x1,1250⟩]
def gateData184 : Array RowGate := #[
  ⟨[28,27,9,8],0x1,0x1,1261⟩,
  ⟨[29,15,14,14],0x1,0x1,505⟩,
  ⟨[29,15,15,13],0x1,0x1,514⟩,
  ⟨[29,16,14,13],0x1,0x1,549⟩,
  ⟨[29,16,15,12],0x1,0x1,558⟩,
  ⟨[29,16,16,11],0x1,0x1,568⟩,
  ⟨[29,17,13,13],0x1,0x1,598⟩,
  ⟨[29,17,14,12],0x1,0x1,605⟩,
  ⟨[29,17,15,11],0x1,0x1,614⟩,
  ⟨[29,17,16,10],0x1,0x1,624⟩,
  ⟨[29,17,17,9],0x1,0x1,635⟩,
  ⟨[29,18,13,12],0x1,0x1,667⟩,
  ⟨[29,18,14,11],0x1,0x1,674⟩,
  ⟨[29,18,15,10],0x1,0x1,683⟩,
  ⟨[29,18,16,9],0x1,0x1,693⟩,
  ⟨[29,18,17,8],0x1,0x1,704⟩]
def gateData185 : Array RowGate := #[
  ⟨[29,18,18,7],0x1,0x1,717⟩,
  ⟨[29,19,12,12],0x1,0x1,745⟩,
  ⟨[29,19,13,11],0x1,0x1,751⟩,
  ⟨[29,19,14,10],0x1,0x1,758⟩,
  ⟨[29,19,15,9],0x1,0x1,767⟩,
  ⟨[29,19,16,8],0x1,0x1,777⟩,
  ⟨[29,19,17,7],0x1,0x1,788⟩,
  ⟨[29,19,18,6],0x1,0x1,801⟩,
  ⟨[29,19,19,5],0x1,0x1,813⟩,
  ⟨[29,20,12,11],0x1,0x1,839⟩,
  ⟨[29,20,13,10],0x1,0x1,845⟩,
  ⟨[29,20,14,9],0x1,0x1,852⟩,
  ⟨[29,20,15,8],0x1,0x1,861⟩,
  ⟨[29,20,16,7],0x1,0x1,871⟩,
  ⟨[29,20,17,6],0x1,0x1,882⟩,
  ⟨[29,20,18,5],0x1,0x1,893⟩]
def gateData186 : Array RowGate := #[
  ⟨[29,20,19,4],0x1,0x1,903⟩,
  ⟨[29,21,11,11],0x1,0x1,931⟩,
  ⟨[29,21,12,10],0x1,0x1,936⟩,
  ⟨[29,21,13,9],0x1,0x1,942⟩,
  ⟨[29,21,14,8],0x1,0x1,949⟩,
  ⟨[29,21,15,7],0x1,0x1,958⟩,
  ⟨[29,21,16,6],0x1,0x1,968⟩,
  ⟨[29,21,17,5],0x1,0x1,977⟩,
  ⟨[29,21,18,4],0x1,0x1,986⟩,
  ⟨[29,22,11,10],0x1,0x1,1024⟩,
  ⟨[29,22,12,9],0x1,0x1,1029⟩,
  ⟨[29,22,13,8],0x1,0x1,1035⟩,
  ⟨[29,22,14,7],0x1,0x1,1042⟩,
  ⟨[29,22,15,6],0x1,0x1,1051⟩,
  ⟨[29,22,16,5],0x1,0x1,1059⟩,
  ⟨[29,23,10,10],0x1,0x1,1103⟩]
def gateData187 : Array RowGate := #[
  ⟨[29,23,11,9],0x1,0x1,1106⟩,
  ⟨[29,23,12,8],0x1,0x1,1111⟩,
  ⟨[29,23,13,7],0x1,0x1,1117⟩,
  ⟨[29,23,14,6],0x1,0x1,1124⟩,
  ⟨[29,23,15,5],0x1,0x1,1131⟩,
  ⟨[29,24,10,9],0x1,0x1,1167⟩,
  ⟨[29,24,11,8],0x1,0x1,1170⟩,
  ⟨[29,24,12,7],0x1,0x1,1175⟩,
  ⟨[29,24,13,6],0x1,0x1,1181⟩,
  ⟨[29,25,9,9],0x1,0x1,1212⟩,
  ⟨[29,25,10,8],0x1,0x1,1213⟩,
  ⟨[29,25,11,7],0x1,0x1,1216⟩,
  ⟨[29,25,12,6],0x1,0x1,1221⟩,
  ⟨[29,26,9,8],0x1,0x1,1242⟩,
  ⟨[30,14,14,14],0x1,0x1,471⟩,
  ⟨[30,15,14,13],0x1,0x1,504⟩]
def gateData188 : Array RowGate := #[
  ⟨[30,15,15,12],0x1,0x1,513⟩,
  ⟨[30,16,13,13],0x1,0x1,541⟩,
  ⟨[30,16,14,12],0x1,0x1,548⟩,
  ⟨[30,16,15,11],0x1,0x1,557⟩,
  ⟨[30,16,16,10],0x1,0x1,567⟩,
  ⟨[30,17,13,12],0x1,0x1,597⟩,
  ⟨[30,17,14,11],0x1,0x1,604⟩,
  ⟨[30,17,15,10],0x1,0x1,613⟩,
  ⟨[30,17,16,9],0x1,0x1,623⟩,
  ⟨[30,17,17,8],0x1,0x1,634⟩,
  ⟨[30,18,12,12],0x1,0x1,660⟩,
  ⟨[30,18,13,11],0x1,0x1,666⟩,
  ⟨[30,18,14,10],0x1,0x1,673⟩,
  ⟨[30,18,15,9],0x1,0x1,682⟩,
  ⟨[30,18,16,8],0x1,0x1,692⟩,
  ⟨[30,18,17,7],0x1,0x1,703⟩]
def gateData189 : Array RowGate := #[
  ⟨[30,18,18,6],0x1,0x1,716⟩,
  ⟨[30,19,12,11],0x1,0x1,744⟩,
  ⟨[30,19,13,10],0x1,0x1,750⟩,
  ⟨[30,19,14,9],0x1,0x1,757⟩,
  ⟨[30,19,15,8],0x1,0x1,766⟩,
  ⟨[30,19,16,7],0x1,0x1,776⟩,
  ⟨[30,19,17,6],0x1,0x1,787⟩,
  ⟨[30,19,18,5],0x1,0x1,800⟩,
  ⟨[30,19,19,4],0x1,0x1,812⟩,
  ⟨[30,20,11,11],0x1,0x1,833⟩,
  ⟨[30,20,12,10],0x1,0x1,838⟩,
  ⟨[30,20,13,9],0x1,0x1,844⟩,
  ⟨[30,20,14,8],0x1,0x1,851⟩,
  ⟨[30,20,15,7],0x1,0x1,860⟩,
  ⟨[30,20,16,6],0x1,0x1,870⟩,
  ⟨[30,20,17,5],0x1,0x1,881⟩]
def gateData190 : Array RowGate := #[
  ⟨[30,20,18,4],0x1,0x1,892⟩,
  ⟨[30,21,11,10],0x1,0x1,930⟩,
  ⟨[30,21,12,9],0x1,0x1,935⟩,
  ⟨[30,21,13,8],0x1,0x1,941⟩,
  ⟨[30,21,14,7],0x1,0x1,948⟩,
  ⟨[30,21,15,6],0x1,0x1,957⟩,
  ⟨[30,21,16,5],0x1,0x1,967⟩,
  ⟨[30,22,10,10],0x1,0x1,1020⟩,
  ⟨[30,22,11,9],0x1,0x1,1023⟩,
  ⟨[30,22,12,8],0x1,0x1,1028⟩,
  ⟨[30,22,13,7],0x1,0x1,1034⟩,
  ⟨[30,22,14,6],0x1,0x1,1041⟩,
  ⟨[30,22,15,5],0x1,0x1,1050⟩,
  ⟨[30,23,10,9],0x1,0x1,1102⟩,
  ⟨[30,23,11,8],0x1,0x1,1105⟩,
  ⟨[30,23,12,7],0x1,0x1,1110⟩]
def gateData191 : Array RowGate := #[
  ⟨[30,23,13,6],0x1,0x1,1116⟩,
  ⟨[30,24,9,9],0x1,0x1,1165⟩,
  ⟨[30,24,10,8],0x1,0x1,1166⟩,
  ⟨[30,24,11,7],0x1,0x1,1169⟩,
  ⟨[30,24,12,6],0x1,0x1,1174⟩,
  ⟨[30,25,9,8],0x1,0x1,1211⟩,
  ⟨[31,14,14,13],0x1,0x1,470⟩,
  ⟨[31,15,13,13],0x1,0x1,496⟩,
  ⟨[31,15,14,12],0x1,0x1,503⟩,
  ⟨[31,15,15,11],0x1,0x1,512⟩,
  ⟨[31,16,13,12],0x1,0x1,540⟩,
  ⟨[31,16,14,11],0x1,0x1,547⟩,
  ⟨[31,16,15,10],0x1,0x1,556⟩,
  ⟨[31,16,16,9],0x1,0x1,566⟩,
  ⟨[31,17,12,12],0x1,0x1,590⟩,
  ⟨[31,17,13,11],0x1,0x1,596⟩]
def gateData192 : Array RowGate := #[
  ⟨[31,17,14,10],0x1,0x1,603⟩,
  ⟨[31,17,15,9],0x1,0x1,612⟩,
  ⟨[31,17,16,8],0x1,0x1,622⟩,
  ⟨[31,17,17,7],0x1,0x1,633⟩,
  ⟨[31,18,12,11],0x1,0x1,659⟩,
  ⟨[31,18,13,10],0x1,0x1,665⟩,
  ⟨[31,18,14,9],0x1,0x1,672⟩,
  ⟨[31,18,15,8],0x1,0x1,681⟩,
  ⟨[31,18,16,7],0x1,0x1,691⟩,
  ⟨[31,18,17,6],0x1,0x1,702⟩,
  ⟨[31,18,18,5],0x1,0x1,715⟩,
  ⟨[31,19,11,11],0x1,0x1,738⟩,
  ⟨[31,19,12,10],0x1,0x1,743⟩,
  ⟨[31,19,13,9],0x1,0x1,749⟩,
  ⟨[31,19,14,8],0x1,0x1,756⟩,
  ⟨[31,19,15,7],0x1,0x1,765⟩]
def gateData193 : Array RowGate := #[
  ⟨[31,19,16,6],0x1,0x1,775⟩,
  ⟨[31,19,17,5],0x1,0x1,786⟩,
  ⟨[31,19,18,4],0x1,0x1,799⟩,
  ⟨[31,20,11,10],0x1,0x1,832⟩,
  ⟨[31,20,12,9],0x1,0x1,837⟩,
  ⟨[31,20,13,8],0x1,0x1,843⟩,
  ⟨[31,20,14,7],0x1,0x1,850⟩,
  ⟨[31,20,15,6],0x1,0x1,859⟩,
  ⟨[31,20,16,5],0x1,0x1,869⟩,
  ⟨[31,21,10,10],0x1,0x1,926⟩,
  ⟨[31,21,11,9],0x1,0x1,929⟩,
  ⟨[31,21,12,8],0x1,0x1,934⟩,
  ⟨[31,21,13,7],0x1,0x1,940⟩,
  ⟨[31,21,14,6],0x1,0x1,947⟩,
  ⟨[31,21,15,5],0x1,0x1,956⟩,
  ⟨[31,22,10,9],0x1,0x1,1019⟩]
def gateData194 : Array RowGate := #[
  ⟨[31,22,11,8],0x1,0x1,1022⟩,
  ⟨[31,22,12,7],0x1,0x1,1027⟩,
  ⟨[31,22,13,6],0x1,0x1,1033⟩,
  ⟨[31,23,9,9],0x1,0x1,1100⟩,
  ⟨[31,23,10,8],0x1,0x1,1101⟩,
  ⟨[31,23,11,7],0x1,0x1,1104⟩,
  ⟨[31,23,12,6],0x1,0x1,1109⟩,
  ⟨[31,24,9,8],0x1,0x1,1164⟩,
  ⟨[32,14,13,13],0x1,0x1,462⟩,
  ⟨[32,14,14,12],0x1,0x1,469⟩,
  ⟨[32,15,13,12],0x1,0x1,495⟩,
  ⟨[32,15,14,11],0x1,0x1,502⟩,
  ⟨[32,15,15,10],0x1,0x1,511⟩,
  ⟨[32,16,12,12],0x1,0x1,533⟩,
  ⟨[32,16,13,11],0x1,0x1,539⟩,
  ⟨[32,16,14,10],0x1,0x1,546⟩]
def gateData195 : Array RowGate := #[
  ⟨[32,16,15,9],0x1,0x1,555⟩,
  ⟨[32,16,16,8],0x1,0x1,565⟩,
  ⟨[32,17,12,11],0x1,0x1,589⟩,
  ⟨[32,17,13,10],0x1,0x1,595⟩,
  ⟨[32,17,14,9],0x1,0x1,602⟩,
  ⟨[32,17,15,8],0x1,0x1,611⟩,
  ⟨[32,17,16,7],0x1,0x1,621⟩,
  ⟨[32,17,17,6],0x1,0x1,632⟩,
  ⟨[32,18,11,11],0x1,0x1,653⟩,
  ⟨[32,18,12,10],0x1,0x1,658⟩,
  ⟨[32,18,13,9],0x1,0x1,664⟩,
  ⟨[32,18,14,8],0x1,0x1,671⟩,
  ⟨[32,18,15,7],0x1,0x1,680⟩,
  ⟨[32,18,16,6],0x1,0x1,690⟩,
  ⟨[32,18,17,5],0x1,0x1,701⟩,
  ⟨[32,18,18,4],0x1,0x1,714⟩]
def gateData196 : Array RowGate := #[
  ⟨[32,19,11,10],0x1,0x1,737⟩,
  ⟨[32,19,12,9],0x1,0x1,742⟩,
  ⟨[32,19,13,8],0x1,0x1,748⟩,
  ⟨[32,19,14,7],0x1,0x1,755⟩,
  ⟨[32,19,15,6],0x1,0x1,764⟩,
  ⟨[32,19,16,5],0x1,0x1,774⟩,
  ⟨[32,20,10,10],0x1,0x1,828⟩,
  ⟨[32,20,11,9],0x1,0x1,831⟩,
  ⟨[32,20,12,8],0x1,0x1,836⟩,
  ⟨[32,20,13,7],0x1,0x1,842⟩,
  ⟨[32,20,14,6],0x1,0x1,849⟩,
  ⟨[32,20,15,5],0x1,0x1,858⟩,
  ⟨[32,21,10,9],0x1,0x1,925⟩,
  ⟨[32,21,11,8],0x1,0x1,928⟩,
  ⟨[32,21,12,7],0x1,0x1,933⟩,
  ⟨[32,21,13,6],0x1,0x1,939⟩]
def gateData197 : Array RowGate := #[
  ⟨[32,22,9,9],0x1,0x1,1017⟩,
  ⟨[32,22,10,8],0x1,0x1,1018⟩,
  ⟨[32,22,11,7],0x1,0x1,1021⟩,
  ⟨[32,22,12,6],0x1,0x1,1026⟩,
  ⟨[32,23,9,8],0x1,0x1,1099⟩,
  ⟨[33,13,13,13],0x1,0x1,437⟩,
  ⟨[33,14,13,12],0x1,0x1,461⟩,
  ⟨[33,14,14,11],0x1,0x1,468⟩,
  ⟨[33,15,12,12],0x1,0x1,488⟩,
  ⟨[33,15,13,11],0x1,0x1,494⟩,
  ⟨[33,15,14,10],0x1,0x1,501⟩,
  ⟨[33,15,15,9],0x1,0x1,510⟩,
  ⟨[33,16,12,11],0x1,0x1,532⟩,
  ⟨[33,16,13,10],0x1,0x1,538⟩,
  ⟨[33,16,14,9],0x1,0x1,545⟩,
  ⟨[33,16,15,8],0x1,0x1,554⟩]
def gateData198 : Array RowGate := #[
  ⟨[33,16,16,7],0x1,0x1,564⟩,
  ⟨[33,17,11,11],0x1,0x1,583⟩,
  ⟨[33,17,12,10],0x1,0x1,588⟩,
  ⟨[33,17,13,9],0x1,0x1,594⟩,
  ⟨[33,17,14,8],0x1,0x1,601⟩,
  ⟨[33,17,15,7],0x1,0x1,610⟩,
  ⟨[33,17,16,6],0x1,0x1,620⟩,
  ⟨[33,17,17,5],0x1,0x1,631⟩,
  ⟨[33,18,11,10],0x1,0x1,652⟩,
  ⟨[33,18,12,9],0x1,0x1,657⟩,
  ⟨[33,18,13,8],0x1,0x1,663⟩,
  ⟨[33,18,14,7],0x1,0x1,670⟩,
  ⟨[33,18,15,6],0x1,0x1,679⟩,
  ⟨[33,18,16,5],0x1,0x1,689⟩,
  ⟨[33,19,10,10],0x1,0x1,733⟩,
  ⟨[33,19,11,9],0x1,0x1,736⟩]
def gateData199 : Array RowGate := #[
  ⟨[33,19,12,8],0x1,0x1,741⟩,
  ⟨[33,19,13,7],0x1,0x1,747⟩,
  ⟨[33,19,14,6],0x1,0x1,754⟩,
  ⟨[33,19,15,5],0x1,0x1,763⟩,
  ⟨[33,20,10,9],0x1,0x1,827⟩,
  ⟨[33,20,11,8],0x1,0x1,830⟩,
  ⟨[33,20,12,7],0x1,0x1,835⟩,
  ⟨[33,20,13,6],0x1,0x1,841⟩,
  ⟨[33,21,9,9],0x1,0x1,923⟩,
  ⟨[33,21,10,8],0x1,0x1,924⟩,
  ⟨[33,21,11,7],0x1,0x1,927⟩,
  ⟨[33,21,12,6],0x1,0x1,932⟩,
  ⟨[33,22,9,8],0x1,0x1,1016⟩,
  ⟨[34,13,13,12],0x1,0x1,436⟩,
  ⟨[34,14,12,12],0x1,0x1,454⟩,
  ⟨[34,14,13,11],0x1,0x1,460⟩]
def gateData200 : Array RowGate := #[
  ⟨[34,14,14,10],0x1,0x1,467⟩,
  ⟨[34,15,12,11],0x1,0x1,487⟩,
  ⟨[34,15,13,10],0x1,0x1,493⟩,
  ⟨[34,15,14,9],0x1,0x1,500⟩,
  ⟨[34,15,15,8],0x1,0x1,509⟩,
  ⟨[34,16,11,11],0x1,0x1,526⟩,
  ⟨[34,16,12,10],0x1,0x1,531⟩,
  ⟨[34,16,13,9],0x1,0x1,537⟩,
  ⟨[34,16,14,8],0x1,0x1,544⟩,
  ⟨[34,16,15,7],0x1,0x1,553⟩,
  ⟨[34,16,16,6],0x1,0x1,563⟩,
  ⟨[34,17,11,10],0x1,0x1,582⟩,
  ⟨[34,17,12,9],0x1,0x1,587⟩,
  ⟨[34,17,13,8],0x1,0x1,593⟩,
  ⟨[34,17,14,7],0x1,0x1,600⟩,
  ⟨[34,17,15,6],0x1,0x1,609⟩]
def gateData201 : Array RowGate := #[
  ⟨[34,17,16,5],0x1,0x1,619⟩,
  ⟨[34,18,10,10],0x1,0x1,648⟩,
  ⟨[34,18,11,9],0x1,0x1,651⟩,
  ⟨[34,18,12,8],0x1,0x1,656⟩,
  ⟨[34,18,13,7],0x1,0x1,662⟩,
  ⟨[34,18,14,6],0x1,0x1,669⟩,
  ⟨[34,18,15,5],0x1,0x1,678⟩,
  ⟨[34,19,10,9],0x1,0x1,732⟩,
  ⟨[34,19,11,8],0x1,0x1,735⟩,
  ⟨[34,19,12,7],0x1,0x1,740⟩,
  ⟨[34,19,13,6],0x1,0x1,746⟩,
  ⟨[34,20,9,9],0x1,0x1,825⟩,
  ⟨[34,20,10,8],0x1,0x1,826⟩,
  ⟨[34,20,11,7],0x1,0x1,829⟩,
  ⟨[34,20,12,6],0x1,0x1,834⟩,
  ⟨[34,21,9,8],0x1,0x1,922⟩]
def gateData202 : Array RowGate := #[
  ⟨[35,13,12,12],0x1,0x1,429⟩,
  ⟨[35,13,13,11],0x1,0x1,435⟩,
  ⟨[35,14,12,11],0x1,0x1,453⟩,
  ⟨[35,14,13,10],0x1,0x1,459⟩,
  ⟨[35,14,14,9],0x1,0x1,466⟩,
  ⟨[35,15,11,11],0x1,0x1,481⟩,
  ⟨[35,15,12,10],0x1,0x1,486⟩,
  ⟨[35,15,13,9],0x1,0x1,492⟩,
  ⟨[35,15,14,8],0x1,0x1,499⟩,
  ⟨[35,15,15,7],0x1,0x1,508⟩,
  ⟨[35,16,11,10],0x1,0x1,525⟩,
  ⟨[35,16,12,9],0x1,0x1,530⟩,
  ⟨[35,16,13,8],0x1,0x1,536⟩,
  ⟨[35,16,14,7],0x1,0x1,543⟩,
  ⟨[35,16,15,6],0x1,0x1,552⟩,
  ⟨[35,16,16,5],0x1,0x1,562⟩]
def gateData203 : Array RowGate := #[
  ⟨[35,17,10,10],0x1,0x1,578⟩,
  ⟨[35,17,11,9],0x1,0x1,581⟩,
  ⟨[35,17,12,8],0x1,0x1,586⟩,
  ⟨[35,17,13,7],0x1,0x1,592⟩,
  ⟨[35,17,14,6],0x1,0x1,599⟩,
  ⟨[35,17,15,5],0x1,0x1,608⟩,
  ⟨[35,18,10,9],0x1,0x1,647⟩,
  ⟨[35,18,11,8],0x1,0x1,650⟩,
  ⟨[35,18,12,7],0x1,0x1,655⟩,
  ⟨[35,18,13,6],0x1,0x1,661⟩,
  ⟨[35,19,9,9],0x1,0x1,730⟩,
  ⟨[35,19,10,8],0x1,0x1,731⟩,
  ⟨[35,19,11,7],0x1,0x1,734⟩,
  ⟨[35,19,12,6],0x1,0x1,739⟩,
  ⟨[35,20,9,8],0x1,0x1,824⟩,
  ⟨[36,12,12,12],0x1,0x1,412⟩]
def gateData204 : Array RowGate := #[
  ⟨[36,13,12,11],0x1,0x1,428⟩,
  ⟨[36,13,13,10],0x1,0x1,434⟩,
  ⟨[36,14,11,11],0x1,0x1,447⟩,
  ⟨[36,14,12,10],0x1,0x1,452⟩,
  ⟨[36,14,13,9],0x1,0x1,458⟩,
  ⟨[36,14,14,8],0x1,0x1,465⟩,
  ⟨[36,15,11,10],0x1,0x1,480⟩,
  ⟨[36,15,12,9],0x1,0x1,485⟩,
  ⟨[36,15,13,8],0x1,0x1,491⟩,
  ⟨[36,15,14,7],0x1,0x1,498⟩,
  ⟨[36,15,15,6],0x1,0x1,507⟩,
  ⟨[36,16,10,10],0x1,0x1,521⟩,
  ⟨[36,16,11,9],0x1,0x1,524⟩,
  ⟨[36,16,12,8],0x1,0x1,529⟩,
  ⟨[36,16,13,7],0x1,0x1,535⟩,
  ⟨[36,16,14,6],0x1,0x1,542⟩]
def gateData205 : Array RowGate := #[
  ⟨[36,16,15,5],0x1,0x1,551⟩,
  ⟨[36,17,10,9],0x1,0x1,577⟩,
  ⟨[36,17,11,8],0x1,0x1,580⟩,
  ⟨[36,17,12,7],0x1,0x1,585⟩,
  ⟨[36,17,13,6],0x1,0x1,591⟩,
  ⟨[36,18,9,9],0x1,0x1,645⟩,
  ⟨[36,18,10,8],0x1,0x1,646⟩,
  ⟨[36,18,11,7],0x1,0x1,649⟩,
  ⟨[36,18,12,6],0x1,0x1,654⟩,
  ⟨[36,19,9,8],0x1,0x1,729⟩,
  ⟨[37,12,12,11],0x1,0x1,411⟩,
  ⟨[37,13,11,11],0x1,0x1,422⟩,
  ⟨[37,13,12,10],0x1,0x1,427⟩,
  ⟨[37,13,13,9],0x1,0x1,433⟩,
  ⟨[37,14,11,10],0x1,0x1,446⟩,
  ⟨[37,14,12,9],0x1,0x1,451⟩]
def gateData206 : Array RowGate := #[
  ⟨[37,14,13,8],0x1,0x1,457⟩,
  ⟨[37,14,14,7],0x1,0x1,464⟩,
  ⟨[37,15,10,10],0x1,0x1,476⟩,
  ⟨[37,15,11,9],0x1,0x1,479⟩,
  ⟨[37,15,12,8],0x1,0x1,484⟩,
  ⟨[37,15,13,7],0x1,0x1,490⟩,
  ⟨[37,15,14,6],0x1,0x1,497⟩,
  ⟨[37,15,15,5],0x1,0x1,506⟩,
  ⟨[37,16,10,9],0x1,0x1,520⟩,
  ⟨[37,16,11,8],0x1,0x1,523⟩,
  ⟨[37,16,12,7],0x1,0x1,528⟩,
  ⟨[37,16,13,6],0x1,0x1,534⟩,
  ⟨[37,17,9,9],0x1,0x1,575⟩,
  ⟨[37,17,10,8],0x1,0x1,576⟩,
  ⟨[37,17,11,7],0x1,0x1,579⟩,
  ⟨[37,17,12,6],0x1,0x1,584⟩]
def gateData207 : Array RowGate := #[
  ⟨[37,18,9,8],0x1,0x1,644⟩,
  ⟨[38,12,11,11],0x1,0x1,405⟩,
  ⟨[38,12,12,10],0x1,0x1,410⟩,
  ⟨[38,13,11,10],0x1,0x1,421⟩,
  ⟨[38,13,12,9],0x1,0x1,426⟩,
  ⟨[38,13,13,8],0x1,0x1,432⟩,
  ⟨[38,14,10,10],0x1,0x1,442⟩,
  ⟨[38,14,11,9],0x1,0x1,445⟩,
  ⟨[38,14,12,8],0x1,0x1,450⟩,
  ⟨[38,14,13,7],0x1,0x1,456⟩,
  ⟨[38,14,14,6],0x1,0x1,463⟩,
  ⟨[38,15,10,9],0x1,0x1,475⟩,
  ⟨[38,15,11,8],0x1,0x1,478⟩,
  ⟨[38,15,12,7],0x1,0x1,483⟩,
  ⟨[38,15,13,6],0x1,0x1,489⟩,
  ⟨[38,16,9,9],0x1,0x1,518⟩]
def gateData208 : Array RowGate := #[
  ⟨[38,16,10,8],0x1,0x1,519⟩,
  ⟨[38,16,11,7],0x1,0x1,522⟩,
  ⟨[38,16,12,6],0x1,0x1,527⟩,
  ⟨[38,17,9,8],0x1,0x1,574⟩,
  ⟨[39,11,11,11],0x1,0x1,395⟩,
  ⟨[39,12,11,10],0x1,0x1,404⟩,
  ⟨[39,12,12,9],0x1,0x1,409⟩,
  ⟨[39,13,10,10],0x1,0x1,417⟩,
  ⟨[39,13,11,9],0x1,0x1,420⟩,
  ⟨[39,13,12,8],0x1,0x1,425⟩,
  ⟨[39,13,13,7],0x1,0x1,431⟩,
  ⟨[39,14,10,9],0x1,0x1,441⟩,
  ⟨[39,14,11,8],0x1,0x1,444⟩,
  ⟨[39,14,12,7],0x1,0x1,449⟩,
  ⟨[39,14,13,6],0x1,0x1,455⟩,
  ⟨[39,15,9,9],0x1,0x1,473⟩]
def gateData209 : Array RowGate := #[
  ⟨[39,15,10,8],0x1,0x1,474⟩,
  ⟨[39,15,11,7],0x1,0x1,477⟩,
  ⟨[39,15,12,6],0x1,0x1,482⟩,
  ⟨[39,16,9,8],0x1,0x1,517⟩,
  ⟨[40,11,11,10],0x1,0x1,394⟩,
  ⟨[40,12,10,10],0x1,0x1,400⟩,
  ⟨[40,12,11,9],0x1,0x1,403⟩,
  ⟨[40,12,12,8],0x1,0x1,408⟩,
  ⟨[40,13,10,9],0x1,0x1,416⟩,
  ⟨[40,13,11,8],0x1,0x1,419⟩,
  ⟨[40,13,12,7],0x1,0x1,424⟩,
  ⟨[40,13,13,6],0x1,0x1,430⟩,
  ⟨[40,14,9,9],0x1,0x1,439⟩,
  ⟨[40,14,10,8],0x1,0x1,440⟩,
  ⟨[40,14,11,7],0x1,0x1,443⟩,
  ⟨[40,14,12,6],0x1,0x1,448⟩]
def gateData210 : Array RowGate := #[
  ⟨[40,15,9,8],0x1,0x1,472⟩,
  ⟨[41,11,10,10],0x1,0x1,390⟩,
  ⟨[41,11,11,9],0x1,0x1,393⟩,
  ⟨[41,12,10,9],0x1,0x1,399⟩,
  ⟨[41,12,11,8],0x1,0x1,402⟩,
  ⟨[41,12,12,7],0x1,0x1,407⟩,
  ⟨[41,13,9,9],0x1,0x1,414⟩,
  ⟨[41,13,10,8],0x1,0x1,415⟩,
  ⟨[41,13,11,7],0x1,0x1,418⟩,
  ⟨[41,13,12,6],0x1,0x1,423⟩,
  ⟨[41,14,9,8],0x1,0x1,438⟩,
  ⟨[42,10,10,10],0x1,0x1,385⟩,
  ⟨[42,11,10,9],0x1,0x1,389⟩,
  ⟨[42,11,11,8],0x1,0x1,392⟩,
  ⟨[42,12,9,9],0x1,0x1,397⟩,
  ⟨[42,12,10,8],0x1,0x1,398⟩]
def gateData211 : Array RowGate := #[
  ⟨[42,12,11,7],0x1,0x1,401⟩,
  ⟨[42,12,12,6],0x1,0x1,406⟩,
  ⟨[42,13,9,8],0x1,0x1,413⟩,
  ⟨[43,10,10,9],0x1,0x1,384⟩,
  ⟨[43,11,9,9],0x1,0x1,387⟩,
  ⟨[43,11,10,8],0x1,0x1,388⟩,
  ⟨[43,11,11,7],0x1,0x1,391⟩,
  ⟨[43,12,9,8],0x1,0x1,396⟩,
  ⟨[44,10,9,9],0x1,0x1,382⟩,
  ⟨[44,10,10,8],0x1,0x1,383⟩,
  ⟨[44,11,9,8],0x1,0x1,386⟩,
  ⟨[45,9,9,9],0x1,0x1,380⟩,
  ⟨[45,10,9,8],0x1,0x1,381⟩,
  ⟨[46,9,9,8],0x1,0x1,379⟩,
  ⟨[9,9,9,9,8],0x84,0x1007e00000000000000000000000000000000000000000000000110040201,1566⟩,
  ⟨[9,9,9,9,9],0x84,0x1007e00000000000000000000000000000000000000000000000110040201,1567⟩]
def gateData212 : Array RowGate := #[
  ⟨[10,9,9,9,8],0x3,0x40201,1566⟩,
  ⟨[10,9,9,9,9],0x3,0x40201,1567⟩,
  ⟨[10,10,9,9,8],0x3,0x40201,1568⟩,
  ⟨[10,10,9,9,9],0x3,0x880201,1569⟩,
  ⟨[10,10,10,9,8],0x3,0x40201,1570⟩,
  ⟨[10,10,10,9,9],0x3,0x880201,1571⟩,
  ⟨[10,10,10,10,8],0x3,0x880201,1572⟩,
  ⟨[10,10,10,10,9],0x2,0x201,1573⟩,
  ⟨[10,10,10,10,10],0x2,0x201,1574⟩,
  ⟨[11,9,9,9,8],0x3,0x40201,1566⟩,
  ⟨[11,9,9,9,9],0x3,0x40201,1567⟩,
  ⟨[11,10,9,9,8],0x3,0x40201,1568⟩,
  ⟨[11,10,9,9,9],0x3,0x880201,1569⟩,
  ⟨[11,10,10,9,8],0x3,0x40201,1570⟩,
  ⟨[11,10,10,9,9],0x2,0x201,1571⟩,
  ⟨[11,10,10,10,8],0x2,0x201,1572⟩]
def gateData213 : Array RowGate := #[
  ⟨[11,10,10,10,9],0x2,0x201,1573⟩,
  ⟨[11,10,10,10,10],0x1,0x1,1574⟩,
  ⟨[11,11,9,9,8],0x3,0x880201,1575⟩,
  ⟨[11,11,9,9,9],0x2,0x201,1576⟩,
  ⟨[11,11,10,9,8],0x2,0x201,1577⟩,
  ⟨[11,11,10,9,9],0x2,0x201,1578⟩,
  ⟨[11,11,10,10,8],0x2,0x201,1579⟩,
  ⟨[11,11,10,10,9],0x1,0x1,1580⟩,
  ⟨[11,11,10,10,10],0x1,0x1,1581⟩,
  ⟨[11,11,11,9,8],0x2,0x201,1582⟩,
  ⟨[11,11,11,9,9],0x1,0x1,1583⟩,
  ⟨[11,11,11,10,8],0x1,0x1,1584⟩,
  ⟨[11,11,11,10,9],0x1,0x1,1585⟩,
  ⟨[11,11,11,10,10],0x1,0x1,1586⟩,
  ⟨[11,11,11,11,7],0x1,0x1,1587⟩,
  ⟨[11,11,11,11,8],0x1,0x1,1588⟩]
def gateData214 : Array RowGate := #[
  ⟨[11,11,11,11,9],0x1,0x1,1589⟩,
  ⟨[11,11,11,11,10],0x1,0x1,1590⟩,
  ⟨[11,11,11,11,11],0x1,0x1,1591⟩,
  ⟨[12,9,9,9,8],0x3,0x40201,1566⟩,
  ⟨[12,9,9,9,9],0x3,0x40201,1567⟩,
  ⟨[12,10,9,9,8],0x3,0x40201,1568⟩,
  ⟨[12,10,9,9,9],0x1,0x1,1569⟩,
  ⟨[12,10,10,9,8],0x1,0x1,1570⟩,
  ⟨[12,10,10,9,9],0x1,0x1,1571⟩,
  ⟨[12,10,10,10,8],0x1,0x1,1572⟩,
  ⟨[12,10,10,10,9],0x1,0x1,1573⟩,
  ⟨[12,10,10,10,10],0x1,0x1,1574⟩,
  ⟨[12,11,9,9,8],0x1,0x1,1575⟩,
  ⟨[12,11,9,9,9],0x1,0x1,1576⟩,
  ⟨[12,11,10,9,8],0x1,0x1,1577⟩,
  ⟨[12,11,10,9,9],0x1,0x1,1578⟩]
def gateData215 : Array RowGate := #[
  ⟨[12,11,10,10,8],0x1,0x1,1579⟩,
  ⟨[12,11,10,10,9],0x1,0x1,1580⟩,
  ⟨[12,11,10,10,10],0x1,0x1,1581⟩,
  ⟨[12,11,11,9,8],0x1,0x1,1582⟩,
  ⟨[12,11,11,9,9],0x1,0x1,1583⟩,
  ⟨[12,11,11,10,8],0x1,0x1,1584⟩,
  ⟨[12,11,11,10,9],0x1,0x1,1585⟩,
  ⟨[12,11,11,10,10],0x1,0x1,1586⟩,
  ⟨[12,11,11,11,7],0x1,0x1,1587⟩,
  ⟨[12,11,11,11,8],0x1,0x1,1588⟩,
  ⟨[12,11,11,11,9],0x1,0x1,1589⟩,
  ⟨[12,11,11,11,10],0x1,0x1,1590⟩,
  ⟨[12,11,11,11,11],0x1,0x1,1591⟩,
  ⟨[12,12,9,9,8],0x1,0x1,1592⟩,
  ⟨[12,12,9,9,9],0x1,0x1,1593⟩,
  ⟨[12,12,10,9,8],0x1,0x1,1594⟩]
def gateData216 : Array RowGate := #[
  ⟨[12,12,10,9,9],0x1,0x1,1595⟩,
  ⟨[12,12,10,10,8],0x1,0x1,1596⟩,
  ⟨[12,12,10,10,9],0x1,0x1,1597⟩,
  ⟨[12,12,10,10,10],0x1,0x1,1598⟩,
  ⟨[12,12,11,9,8],0x1,0x1,1599⟩,
  ⟨[12,12,11,9,9],0x1,0x1,1600⟩,
  ⟨[12,12,11,10,8],0x1,0x1,1601⟩,
  ⟨[12,12,11,10,9],0x1,0x1,1602⟩,
  ⟨[12,12,11,10,10],0x1,0x1,1603⟩,
  ⟨[12,12,11,11,7],0x1,0x1,1604⟩,
  ⟨[12,12,11,11,8],0x1,0x1,1605⟩,
  ⟨[12,12,11,11,9],0x1,0x1,1606⟩,
  ⟨[12,12,11,11,10],0x1,0x1,1607⟩,
  ⟨[12,12,11,11,11],0x1,0x1,1608⟩,
  ⟨[12,12,12,9,8],0x1,0x1,1609⟩,
  ⟨[12,12,12,9,9],0x1,0x1,1610⟩]
def gateData217 : Array RowGate := #[
  ⟨[12,12,12,10,8],0x1,0x1,1611⟩,
  ⟨[12,12,12,10,9],0x1,0x1,1612⟩,
  ⟨[12,12,12,10,10],0x1,0x1,1613⟩,
  ⟨[12,12,12,11,7],0x1,0x1,1614⟩,
  ⟨[12,12,12,11,8],0x1,0x1,1615⟩,
  ⟨[12,12,12,11,9],0x1,0x1,1616⟩,
  ⟨[12,12,12,11,10],0x1,0x1,1617⟩,
  ⟨[12,12,12,11,11],0x1,0x1,1618⟩,
  ⟨[12,12,12,12,6],0x1,0x1,1619⟩,
  ⟨[12,12,12,12,7],0x1,0x1,1620⟩,
  ⟨[12,12,12,12,8],0x1,0x1,1621⟩,
  ⟨[12,12,12,12,9],0x1,0x1,1622⟩,
  ⟨[12,12,12,12,10],0x1,0x1,1623⟩,
  ⟨[12,12,12,12,11],0x1,0x1,1624⟩,
  ⟨[12,12,12,12,12],0x1,0x1,1625⟩,
  ⟨[13,9,9,9,8],0x1,0x1,1566⟩]
def gateData218 : Array RowGate := #[
  ⟨[13,9,9,9,9],0x1,0x1,1567⟩,
  ⟨[13,10,9,9,8],0x1,0x1,1568⟩,
  ⟨[13,10,9,9,9],0x1,0x1,1569⟩,
  ⟨[13,10,10,9,8],0x1,0x1,1570⟩,
  ⟨[13,10,10,9,9],0x1,0x1,1571⟩,
  ⟨[13,10,10,10,8],0x1,0x1,1572⟩,
  ⟨[13,10,10,10,9],0x1,0x1,1573⟩,
  ⟨[13,10,10,10,10],0x1,0x1,1574⟩,
  ⟨[13,11,9,9,8],0x1,0x1,1575⟩,
  ⟨[13,11,9,9,9],0x1,0x1,1576⟩,
  ⟨[13,11,10,9,8],0x1,0x1,1577⟩,
  ⟨[13,11,10,9,9],0x1,0x1,1578⟩,
  ⟨[13,11,10,10,8],0x1,0x1,1579⟩,
  ⟨[13,11,10,10,9],0x1,0x1,1580⟩,
  ⟨[13,11,10,10,10],0x1,0x1,1581⟩,
  ⟨[13,11,11,9,8],0x1,0x1,1582⟩]
def gateData219 : Array RowGate := #[
  ⟨[13,11,11,9,9],0x1,0x1,1583⟩,
  ⟨[13,11,11,10,8],0x1,0x1,1584⟩,
  ⟨[13,11,11,10,9],0x1,0x1,1585⟩,
  ⟨[13,11,11,10,10],0x1,0x1,1586⟩,
  ⟨[13,11,11,11,7],0x1,0x1,1587⟩,
  ⟨[13,11,11,11,8],0x1,0x1,1588⟩,
  ⟨[13,11,11,11,9],0x1,0x1,1589⟩,
  ⟨[13,11,11,11,10],0x1,0x1,1590⟩,
  ⟨[13,11,11,11,11],0x1,0x1,1591⟩,
  ⟨[13,12,9,9,8],0x1,0x1,1592⟩,
  ⟨[13,12,9,9,9],0x1,0x1,1593⟩,
  ⟨[13,12,10,9,8],0x1,0x1,1594⟩,
  ⟨[13,12,10,9,9],0x1,0x1,1595⟩,
  ⟨[13,12,10,10,8],0x1,0x1,1596⟩,
  ⟨[13,12,10,10,9],0x1,0x1,1597⟩,
  ⟨[13,12,10,10,10],0x1,0x1,1598⟩]
def gateData220 : Array RowGate := #[
  ⟨[13,12,11,9,8],0x1,0x1,1599⟩,
  ⟨[13,12,11,9,9],0x1,0x1,1600⟩,
  ⟨[13,12,11,10,8],0x1,0x1,1601⟩,
  ⟨[13,12,11,10,9],0x1,0x1,1602⟩,
  ⟨[13,12,11,10,10],0x1,0x1,1603⟩,
  ⟨[13,12,11,11,7],0x1,0x1,1604⟩,
  ⟨[13,12,11,11,8],0x1,0x1,1605⟩,
  ⟨[13,12,11,11,9],0x1,0x1,1606⟩,
  ⟨[13,12,11,11,10],0x1,0x1,1607⟩,
  ⟨[13,12,11,11,11],0x1,0x1,1608⟩,
  ⟨[13,12,12,9,8],0x1,0x1,1609⟩,
  ⟨[13,12,12,9,9],0x1,0x1,1610⟩,
  ⟨[13,12,12,10,8],0x1,0x1,1611⟩,
  ⟨[13,12,12,10,9],0x1,0x1,1612⟩,
  ⟨[13,12,12,10,10],0x1,0x1,1613⟩,
  ⟨[13,12,12,11,7],0x1,0x1,1614⟩]
def gateData221 : Array RowGate := #[
  ⟨[13,12,12,11,8],0x1,0x1,1615⟩,
  ⟨[13,12,12,11,9],0x1,0x1,1616⟩,
  ⟨[13,12,12,11,10],0x1,0x1,1617⟩,
  ⟨[13,12,12,11,11],0x1,0x1,1618⟩,
  ⟨[13,12,12,12,6],0x1,0x1,1619⟩,
  ⟨[13,12,12,12,7],0x1,0x1,1620⟩,
  ⟨[13,12,12,12,8],0x1,0x1,1621⟩,
  ⟨[13,12,12,12,9],0x1,0x1,1622⟩,
  ⟨[13,12,12,12,10],0x1,0x1,1623⟩,
  ⟨[13,13,9,9,8],0x1,0x1,1626⟩,
  ⟨[13,13,9,9,9],0x1,0x1,1627⟩,
  ⟨[13,13,10,9,8],0x1,0x1,1628⟩,
  ⟨[13,13,10,9,9],0x1,0x1,1629⟩,
  ⟨[13,13,10,10,8],0x1,0x1,1630⟩,
  ⟨[13,13,10,10,9],0x1,0x1,1631⟩,
  ⟨[13,13,10,10,10],0x1,0x1,1632⟩]
def gateData222 : Array RowGate := #[
  ⟨[13,13,11,9,8],0x1,0x1,1633⟩,
  ⟨[13,13,11,9,9],0x1,0x1,1634⟩,
  ⟨[13,13,11,10,8],0x1,0x1,1635⟩,
  ⟨[13,13,11,10,9],0x1,0x1,1636⟩,
  ⟨[13,13,11,10,10],0x1,0x1,1637⟩,
  ⟨[13,13,11,11,7],0x1,0x1,1638⟩,
  ⟨[13,13,11,11,8],0x1,0x1,1639⟩,
  ⟨[13,13,11,11,9],0x1,0x1,1640⟩,
  ⟨[13,13,11,11,10],0x1,0x1,1641⟩,
  ⟨[13,13,11,11,11],0x1,0x1,1642⟩,
  ⟨[13,13,12,9,8],0x1,0x1,1643⟩,
  ⟨[13,13,12,9,9],0x1,0x1,1644⟩,
  ⟨[13,13,12,10,8],0x1,0x1,1645⟩,
  ⟨[13,13,12,10,9],0x1,0x1,1646⟩,
  ⟨[13,13,12,10,10],0x1,0x1,1647⟩,
  ⟨[13,13,12,11,7],0x1,0x1,1648⟩]
def gateData223 : Array RowGate := #[
  ⟨[13,13,12,11,8],0x1,0x1,1649⟩,
  ⟨[13,13,12,11,9],0x1,0x1,1650⟩,
  ⟨[13,13,12,11,10],0x1,0x1,1651⟩,
  ⟨[13,13,12,12,6],0x1,0x1,1653⟩,
  ⟨[13,13,12,12,7],0x1,0x1,1654⟩,
  ⟨[13,13,12,12,8],0x1,0x1,1655⟩,
  ⟨[13,13,12,12,9],0x1,0x1,1656⟩,
  ⟨[13,13,13,9,8],0x1,0x1,1660⟩,
  ⟨[13,13,13,9,9],0x1,0x1,1661⟩,
  ⟨[13,13,13,10,8],0x1,0x1,1662⟩,
  ⟨[13,13,13,10,9],0x1,0x1,1663⟩,
  ⟨[13,13,13,10,10],0x1,0x1,1664⟩,
  ⟨[13,13,13,11,7],0x1,0x1,1665⟩,
  ⟨[13,13,13,11,8],0x1,0x1,1666⟩,
  ⟨[13,13,13,11,9],0x1,0x1,1667⟩,
  ⟨[13,13,13,12,6],0x1,0x1,1670⟩]
def gateData224 : Array RowGate := #[
  ⟨[13,13,13,12,7],0x1,0x1,1671⟩,
  ⟨[13,13,13,12,8],0x1,0x1,1672⟩,
  ⟨[13,13,13,13,6],0x1,0x1,1677⟩,
  ⟨[13,13,13,13,7],0x1,0x1,1678⟩,
  ⟨[14,9,9,9,8],0x1,0x1,1566⟩,
  ⟨[14,9,9,9,9],0x1,0x1,1567⟩,
  ⟨[14,10,9,9,8],0x1,0x1,1568⟩,
  ⟨[14,10,9,9,9],0x1,0x1,1569⟩,
  ⟨[14,10,10,9,8],0x1,0x1,1570⟩,
  ⟨[14,10,10,9,9],0x1,0x1,1571⟩,
  ⟨[14,10,10,10,8],0x1,0x1,1572⟩,
  ⟨[14,10,10,10,9],0x1,0x1,1573⟩,
  ⟨[14,10,10,10,10],0x1,0x1,1574⟩,
  ⟨[14,11,9,9,8],0x1,0x1,1575⟩,
  ⟨[14,11,9,9,9],0x1,0x1,1576⟩,
  ⟨[14,11,10,9,8],0x1,0x1,1577⟩]
def gateData225 : Array RowGate := #[
  ⟨[14,11,10,9,9],0x1,0x1,1578⟩,
  ⟨[14,11,10,10,8],0x1,0x1,1579⟩,
  ⟨[14,11,10,10,9],0x1,0x1,1580⟩,
  ⟨[14,11,10,10,10],0x1,0x1,1581⟩,
  ⟨[14,11,11,9,8],0x1,0x1,1582⟩,
  ⟨[14,11,11,9,9],0x1,0x1,1583⟩,
  ⟨[14,11,11,10,8],0x1,0x1,1584⟩,
  ⟨[14,11,11,10,9],0x1,0x1,1585⟩,
  ⟨[14,11,11,10,10],0x1,0x1,1586⟩,
  ⟨[14,11,11,11,7],0x1,0x1,1587⟩,
  ⟨[14,11,11,11,8],0x1,0x1,1588⟩,
  ⟨[14,11,11,11,9],0x1,0x1,1589⟩,
  ⟨[14,11,11,11,10],0x1,0x1,1590⟩,
  ⟨[14,11,11,11,11],0x1,0x1,1591⟩,
  ⟨[14,12,9,9,8],0x1,0x1,1592⟩,
  ⟨[14,12,9,9,9],0x1,0x1,1593⟩]
def gateData226 : Array RowGate := #[
  ⟨[14,12,10,9,8],0x1,0x1,1594⟩,
  ⟨[14,12,10,9,9],0x1,0x1,1595⟩,
  ⟨[14,12,10,10,8],0x1,0x1,1596⟩,
  ⟨[14,12,10,10,9],0x1,0x1,1597⟩,
  ⟨[14,12,10,10,10],0x1,0x1,1598⟩,
  ⟨[14,12,11,9,8],0x1,0x1,1599⟩,
  ⟨[14,12,11,9,9],0x1,0x1,1600⟩,
  ⟨[14,12,11,10,8],0x1,0x1,1601⟩,
  ⟨[14,12,11,10,9],0x1,0x1,1602⟩,
  ⟨[14,12,11,10,10],0x1,0x1,1603⟩,
  ⟨[14,12,11,11,7],0x1,0x1,1604⟩,
  ⟨[14,12,11,11,8],0x1,0x1,1605⟩,
  ⟨[14,12,11,11,9],0x1,0x1,1606⟩,
  ⟨[14,12,11,11,10],0x1,0x1,1607⟩,
  ⟨[14,12,12,9,8],0x1,0x1,1609⟩,
  ⟨[14,12,12,9,9],0x1,0x1,1610⟩]
def gateData227 : Array RowGate := #[
  ⟨[14,12,12,10,8],0x1,0x1,1611⟩,
  ⟨[14,12,12,10,9],0x1,0x1,1612⟩,
  ⟨[14,12,12,10,10],0x1,0x1,1613⟩,
  ⟨[14,12,12,11,7],0x1,0x1,1614⟩,
  ⟨[14,12,12,11,8],0x1,0x1,1615⟩,
  ⟨[14,12,12,11,9],0x1,0x1,1616⟩,
  ⟨[14,12,12,12,6],0x1,0x1,1619⟩,
  ⟨[14,12,12,12,7],0x1,0x1,1620⟩,
  ⟨[14,12,12,12,8],0x1,0x1,1621⟩,
  ⟨[14,13,9,9,8],0x1,0x1,1626⟩,
  ⟨[14,13,9,9,9],0x1,0x1,1627⟩,
  ⟨[14,13,10,9,8],0x1,0x1,1628⟩,
  ⟨[14,13,10,9,9],0x1,0x1,1629⟩,
  ⟨[14,13,10,10,8],0x1,0x1,1630⟩,
  ⟨[14,13,10,10,9],0x1,0x1,1631⟩,
  ⟨[14,13,10,10,10],0x1,0x1,1632⟩]
def gateData228 : Array RowGate := #[
  ⟨[14,13,11,9,8],0x1,0x1,1633⟩,
  ⟨[14,13,11,9,9],0x1,0x1,1634⟩,
  ⟨[14,13,11,10,8],0x1,0x1,1635⟩,
  ⟨[14,13,11,10,9],0x1,0x1,1636⟩,
  ⟨[14,13,11,10,10],0x1,0x1,1637⟩,
  ⟨[14,13,11,11,7],0x1,0x1,1638⟩,
  ⟨[14,13,11,11,8],0x1,0x1,1639⟩,
  ⟨[14,13,11,11,9],0x1,0x1,1640⟩,
  ⟨[14,13,12,9,8],0x1,0x1,1643⟩,
  ⟨[14,13,12,9,9],0x1,0x1,1644⟩,
  ⟨[14,13,12,10,8],0x1,0x1,1645⟩,
  ⟨[14,13,12,10,9],0x1,0x1,1646⟩,
  ⟨[14,13,12,11,7],0x1,0x1,1648⟩,
  ⟨[14,13,12,11,8],0x1,0x1,1649⟩,
  ⟨[14,13,12,12,6],0x1,0x1,1653⟩,
  ⟨[14,13,12,12,7],0x1,0x1,1654⟩]
def gateData229 : Array RowGate := #[
  ⟨[14,13,13,9,8],0x1,0x1,1660⟩,
  ⟨[14,13,13,9,9],0x1,0x1,1661⟩,
  ⟨[14,13,13,10,8],0x1,0x1,1662⟩,
  ⟨[14,13,13,11,7],0x1,0x1,1665⟩,
  ⟨[14,13,13,12,6],0x1,0x1,1670⟩,
  ⟨[14,14,9,9,8],0x1,0x1,1685⟩,
  ⟨[14,14,9,9,9],0x1,0x1,1686⟩,
  ⟨[14,14,10,9,8],0x1,0x1,1687⟩,
  ⟨[14,14,10,9,9],0x1,0x1,1688⟩,
  ⟨[14,14,10,10,8],0x1,0x1,1689⟩,
  ⟨[14,14,10,10,9],0x1,0x1,1690⟩,
  ⟨[14,14,10,10,10],0x1,0x1,1691⟩,
  ⟨[14,14,11,9,8],0x1,0x1,1692⟩,
  ⟨[14,14,11,9,9],0x1,0x1,1693⟩,
  ⟨[14,14,11,10,8],0x1,0x1,1694⟩,
  ⟨[14,14,11,10,9],0x1,0x1,1695⟩]
def gateData230 : Array RowGate := #[
  ⟨[14,14,11,11,7],0x1,0x1,1697⟩,
  ⟨[14,14,11,11,8],0x1,0x1,1698⟩,
  ⟨[14,14,12,9,8],0x1,0x1,1702⟩,
  ⟨[14,14,12,9,9],0x1,0x1,1703⟩,
  ⟨[14,14,12,10,8],0x1,0x1,1704⟩,
  ⟨[14,14,12,11,7],0x1,0x1,1707⟩,
  ⟨[14,14,12,12,6],0x1,0x1,1712⟩,
  ⟨[14,14,13,9,8],0x1,0x1,1719⟩,
  ⟨[15,9,9,9,8],0x1,0x1,1566⟩,
  ⟨[15,9,9,9,9],0x1,0x1,1567⟩,
  ⟨[15,10,9,9,8],0x1,0x1,1568⟩,
  ⟨[15,10,9,9,9],0x1,0x1,1569⟩,
  ⟨[15,10,10,9,8],0x1,0x1,1570⟩,
  ⟨[15,10,10,9,9],0x1,0x1,1571⟩,
  ⟨[15,10,10,10,8],0x1,0x1,1572⟩,
  ⟨[15,10,10,10,9],0x1,0x1,1573⟩]
def gateData231 : Array RowGate := #[
  ⟨[15,10,10,10,10],0x1,0x1,1574⟩,
  ⟨[15,11,9,9,8],0x1,0x1,1575⟩,
  ⟨[15,11,9,9,9],0x1,0x1,1576⟩,
  ⟨[15,11,10,9,8],0x1,0x1,1577⟩,
  ⟨[15,11,10,9,9],0x1,0x1,1578⟩,
  ⟨[15,11,10,10,8],0x1,0x1,1579⟩,
  ⟨[15,11,10,10,9],0x1,0x1,1580⟩,
  ⟨[15,11,10,10,10],0x1,0x1,1581⟩,
  ⟨[15,11,11,9,8],0x1,0x1,1582⟩,
  ⟨[15,11,11,9,9],0x1,0x1,1583⟩,
  ⟨[15,11,11,10,8],0x1,0x1,1584⟩,
  ⟨[15,11,11,10,9],0x1,0x1,1585⟩,
  ⟨[15,11,11,10,10],0x1,0x1,1586⟩,
  ⟨[15,11,11,11,7],0x1,0x1,1587⟩,
  ⟨[15,11,11,11,8],0x1,0x1,1588⟩,
  ⟨[15,11,11,11,9],0x1,0x1,1589⟩]
def gateData232 : Array RowGate := #[
  ⟨[15,12,9,9,8],0x1,0x1,1592⟩,
  ⟨[15,12,9,9,9],0x1,0x1,1593⟩,
  ⟨[15,12,10,9,8],0x1,0x1,1594⟩,
  ⟨[15,12,10,9,9],0x1,0x1,1595⟩,
  ⟨[15,12,10,10,8],0x1,0x1,1596⟩,
  ⟨[15,12,10,10,9],0x1,0x1,1597⟩,
  ⟨[15,12,10,10,10],0x1,0x1,1598⟩,
  ⟨[15,12,11,9,8],0x1,0x1,1599⟩,
  ⟨[15,12,11,9,9],0x1,0x1,1600⟩,
  ⟨[15,12,11,10,8],0x1,0x1,1601⟩,
  ⟨[15,12,11,10,9],0x1,0x1,1602⟩,
  ⟨[15,12,11,11,7],0x1,0x1,1604⟩,
  ⟨[15,12,11,11,8],0x1,0x1,1605⟩,
  ⟨[15,12,12,9,8],0x1,0x1,1609⟩,
  ⟨[15,12,12,9,9],0x1,0x1,1610⟩,
  ⟨[15,12,12,10,8],0x1,0x1,1611⟩]
def gateData233 : Array RowGate := #[
  ⟨[15,12,12,11,7],0x1,0x1,1614⟩,
  ⟨[15,12,12,12,6],0x1,0x1,1619⟩,
  ⟨[15,13,9,9,8],0x1,0x1,1626⟩,
  ⟨[15,13,9,9,9],0x1,0x1,1627⟩,
  ⟨[15,13,10,9,8],0x1,0x1,1628⟩,
  ⟨[15,13,10,9,9],0x1,0x1,1629⟩,
  ⟨[15,13,10,10,8],0x1,0x1,1630⟩,
  ⟨[15,13,10,10,9],0x1,0x1,1631⟩,
  ⟨[15,13,11,9,8],0x1,0x1,1633⟩,
  ⟨[15,13,11,9,9],0x1,0x1,1634⟩,
  ⟨[15,13,11,10,8],0x1,0x1,1635⟩,
  ⟨[15,13,11,11,7],0x1,0x1,1638⟩,
  ⟨[15,13,12,9,8],0x1,0x1,1643⟩,
  ⟨[15,14,9,9,8],0x1,0x1,1685⟩,
  ⟨[15,14,9,9,9],0x1,0x1,1686⟩,
  ⟨[15,14,10,9,8],0x1,0x1,1687⟩]
def gateData234 : Array RowGate := #[
  ⟨[15,14,10,9,9],0x1,0x1,1688⟩,
  ⟨[15,14,10,10,8],0x1,0x1,1689⟩,
  ⟨[15,14,11,9,8],0x1,0x1,1692⟩,
  ⟨[15,15,9,9,8],0x1,0x1,1778⟩,
  ⟨[15,15,9,9,9],0x1,0x1,1779⟩,
  ⟨[15,15,10,9,8],0x1,0x1,1780⟩,
  ⟨[15,15,14,14,14],0x1,0x1,1870⟩,
  ⟨[15,15,15,14,13],0x1,0x1,1903⟩,
  ⟨[15,15,15,15,12],0x1,0x1,1911⟩,
  ⟨[16,9,9,9,8],0x1,0x1,1566⟩,
  ⟨[16,9,9,9,9],0x1,0x1,1567⟩,
  ⟨[16,10,9,9,8],0x1,0x1,1568⟩,
  ⟨[16,10,9,9,9],0x1,0x1,1569⟩,
  ⟨[16,10,10,9,8],0x1,0x1,1570⟩,
  ⟨[16,10,10,9,9],0x1,0x1,1571⟩,
  ⟨[16,10,10,10,8],0x1,0x1,1572⟩]
def gateData235 : Array RowGate := #[
  ⟨[16,10,10,10,9],0x1,0x1,1573⟩,
  ⟨[16,10,10,10,10],0x1,0x1,1574⟩,
  ⟨[16,11,9,9,8],0x1,0x1,1575⟩,
  ⟨[16,11,9,9,9],0x1,0x1,1576⟩,
  ⟨[16,11,10,9,8],0x1,0x1,1577⟩,
  ⟨[16,11,10,9,9],0x1,0x1,1578⟩,
  ⟨[16,11,10,10,8],0x1,0x1,1579⟩,
  ⟨[16,11,10,10,9],0x1,0x1,1580⟩,
  ⟨[16,11,11,9,8],0x1,0x1,1582⟩,
  ⟨[16,11,11,9,9],0x1,0x1,1583⟩,
  ⟨[16,11,11,10,8],0x1,0x1,1584⟩,
  ⟨[16,11,11,11,7],0x1,0x1,1587⟩,
  ⟨[16,12,9,9,8],0x1,0x1,1592⟩,
  ⟨[16,12,9,9,9],0x1,0x1,1593⟩,
  ⟨[16,12,10,9,8],0x1,0x1,1594⟩,
  ⟨[16,12,10,9,9],0x1,0x1,1595⟩]
def gateData236 : Array RowGate := #[
  ⟨[16,12,10,10,8],0x1,0x1,1596⟩,
  ⟨[16,12,11,9,8],0x1,0x1,1599⟩,
  ⟨[16,13,9,9,8],0x1,0x1,1626⟩,
  ⟨[16,13,9,9,9],0x1,0x1,1627⟩,
  ⟨[16,13,10,9,8],0x1,0x1,1628⟩,
  ⟨[16,14,9,9,8],0x1,0x1,1685⟩,
  ⟨[16,14,14,14,14],0x1,0x1,1777⟩,
  ⟨[16,15,14,14,13],0x1,0x1,1869⟩,
  ⟨[16,15,15,13,13],0x1,0x1,1895⟩,
  ⟨[16,15,15,14,12],0x1,0x1,1902⟩,
  ⟨[16,15,15,15,11],0x1,0x1,1910⟩,
  ⟨[16,16,14,13,13],0x1,0x1,1995⟩,
  ⟨[16,16,14,14,12],0x1,0x1,2002⟩,
  ⟨[16,16,15,13,12],0x1,0x1,2026⟩,
  ⟨[16,16,15,14,11],0x1,0x1,2032⟩,
  ⟨[16,16,15,15,10],0x1,0x1,2038⟩]
def gateData237 : Array RowGate := #[
  ⟨[16,16,16,12,12],0x1,0x1,2055⟩,
  ⟨[16,16,16,13,11],0x1,0x1,2061⟩,
  ⟨[16,16,16,14,10],0x1,0x1,2066⟩,
  ⟨[16,16,16,15,9],0x1,0x1,2071⟩,
  ⟨[16,16,16,16,8],0x1,0x1,2075⟩,
  ⟨[17,9,9,9,8],0x1,0x1,1566⟩,
  ⟨[17,9,9,9,9],0x1,0x1,1567⟩,
  ⟨[17,10,9,9,8],0x1,0x1,1568⟩,
  ⟨[17,10,9,9,9],0x1,0x1,1569⟩,
  ⟨[17,10,10,9,8],0x1,0x1,1570⟩,
  ⟨[17,10,10,9,9],0x1,0x1,1571⟩,
  ⟨[17,10,10,10,8],0x1,0x1,1572⟩,
  ⟨[17,11,9,9,8],0x1,0x1,1575⟩,
  ⟨[17,11,9,9,9],0x1,0x1,1576⟩,
  ⟨[17,11,10,9,8],0x1,0x1,1577⟩,
  ⟨[17,12,9,9,8],0x1,0x1,1592⟩]
def gateData238 : Array RowGate := #[
  ⟨[17,14,14,14,13],0x1,0x1,1776⟩,
  ⟨[17,15,14,13,13],0x1,0x1,1861⟩,
  ⟨[17,15,14,14,12],0x1,0x1,1868⟩,
  ⟨[17,15,15,13,12],0x1,0x1,1894⟩,
  ⟨[17,15,15,14,11],0x1,0x1,1901⟩,
  ⟨[17,15,15,15,10],0x1,0x1,1909⟩,
  ⟨[17,16,13,13,13],0x1,0x1,1970⟩,
  ⟨[17,16,14,13,12],0x1,0x1,1994⟩,
  ⟨[17,16,14,14,11],0x1,0x1,2001⟩,
  ⟨[17,16,15,12,12],0x1,0x1,2019⟩,
  ⟨[17,16,15,13,11],0x1,0x1,2025⟩,
  ⟨[17,16,15,14,10],0x1,0x1,2031⟩,
  ⟨[17,16,15,15,9],0x1,0x1,2037⟩,
  ⟨[17,16,16,12,11],0x1,0x1,2054⟩,
  ⟨[17,16,16,13,10],0x1,0x1,2060⟩,
  ⟨[17,16,16,14,9],0x1,0x1,2065⟩]
def gateData239 : Array RowGate := #[
  ⟨[17,16,16,15,8],0x1,0x1,2070⟩,
  ⟨[17,16,16,16,7],0x1,0x1,2074⟩,
  ⟨[17,17,13,13,12],0x1,0x1,2133⟩,
  ⟨[17,17,14,12,12],0x1,0x1,2150⟩,
  ⟨[17,17,14,13,11],0x1,0x1,2156⟩,
  ⟨[17,17,14,14,10],0x1,0x1,2161⟩,
  ⟨[17,17,15,12,11],0x1,0x1,2177⟩,
  ⟨[17,17,15,13,10],0x1,0x1,2182⟩,
  ⟨[17,17,15,14,9],0x1,0x1,2186⟩,
  ⟨[17,17,15,15,8],0x1,0x1,2190⟩,
  ⟨[17,17,16,11,11],0x1,0x1,2200⟩,
  ⟨[17,17,16,12,10],0x1,0x1,2205⟩,
  ⟨[17,17,16,13,9],0x1,0x1,2209⟩,
  ⟨[17,17,16,14,8],0x1,0x1,2212⟩,
  ⟨[17,17,16,15,7],0x1,0x1,2215⟩,
  ⟨[17,17,16,16,6],0x1,0x1,2217⟩]
def gateData240 : Array RowGate := #[
  ⟨[17,17,17,11,10],0x1,0x1,2226⟩,
  ⟨[17,17,17,12,9],0x1,0x1,2230⟩,
  ⟨[17,17,17,13,8],0x1,0x1,2233⟩,
  ⟨[17,17,17,14,7],0x1,0x1,2235⟩,
  ⟨[17,17,17,15,6],0x1,0x1,2237⟩,
  ⟨[17,17,17,16,5],0x1,0x1,2238⟩,
  ⟨[18,9,9,9,8],0x1,0x1,1566⟩,
  ⟨[18,9,9,9,9],0x1,0x1,1567⟩,
  ⟨[18,10,9,9,8],0x1,0x1,1568⟩,
  ⟨[18,14,14,13,13],0x1,0x1,1768⟩,
  ⟨[18,14,14,14,12],0x1,0x1,1775⟩,
  ⟨[18,15,13,13,13],0x1,0x1,1836⟩,
  ⟨[18,15,14,13,12],0x1,0x1,1860⟩,
  ⟨[18,15,14,14,11],0x1,0x1,1867⟩,
  ⟨[18,15,15,12,12],0x1,0x1,1887⟩,
  ⟨[18,15,15,13,11],0x1,0x1,1893⟩]
def gateData241 : Array RowGate := #[
  ⟨[18,15,15,14,10],0x1,0x1,1900⟩,
  ⟨[18,15,15,15,9],0x1,0x1,1908⟩,
  ⟨[18,16,13,13,12],0x1,0x1,1969⟩,
  ⟨[18,16,14,12,12],0x1,0x1,1987⟩,
  ⟨[18,16,14,13,11],0x1,0x1,1993⟩,
  ⟨[18,16,14,14,10],0x1,0x1,2000⟩,
  ⟨[18,16,15,12,11],0x1,0x1,2018⟩,
  ⟨[18,16,15,13,10],0x1,0x1,2024⟩,
  ⟨[18,16,15,14,9],0x1,0x1,2030⟩,
  ⟨[18,16,15,15,8],0x1,0x1,2036⟩,
  ⟨[18,16,16,11,11],0x1,0x1,2048⟩,
  ⟨[18,16,16,12,10],0x1,0x1,2053⟩,
  ⟨[18,16,16,13,9],0x1,0x1,2059⟩,
  ⟨[18,16,16,14,8],0x1,0x1,2064⟩,
  ⟨[18,16,16,15,7],0x1,0x1,2069⟩,
  ⟨[18,16,16,16,6],0x1,0x1,2073⟩]
def gateData242 : Array RowGate := #[
  ⟨[18,17,13,12,12],0x1,0x1,2126⟩,
  ⟨[18,17,13,13,11],0x1,0x1,2132⟩,
  ⟨[18,17,14,12,11],0x1,0x1,2149⟩,
  ⟨[18,17,14,13,10],0x1,0x1,2155⟩,
  ⟨[18,17,14,14,9],0x1,0x1,2160⟩,
  ⟨[18,17,15,11,11],0x1,0x1,2171⟩,
  ⟨[18,17,15,12,10],0x1,0x1,2176⟩,
  ⟨[18,17,15,13,9],0x1,0x1,2181⟩,
  ⟨[18,17,15,14,8],0x1,0x1,2185⟩,
  ⟨[18,17,15,15,7],0x1,0x1,2189⟩,
  ⟨[18,17,16,11,10],0x1,0x1,2199⟩,
  ⟨[18,17,16,12,9],0x1,0x1,2204⟩,
  ⟨[18,17,16,13,8],0x1,0x1,2208⟩,
  ⟨[18,17,16,14,7],0x1,0x1,2211⟩,
  ⟨[18,17,16,15,6],0x1,0x1,2214⟩,
  ⟨[18,17,16,16,5],0x1,0x1,2216⟩]
def gateData243 : Array RowGate := #[
  ⟨[18,17,17,10,10],0x1,0x1,2222⟩,
  ⟨[18,17,17,11,9],0x1,0x1,2225⟩,
  ⟨[18,17,17,12,8],0x1,0x1,2229⟩,
  ⟨[18,17,17,13,7],0x1,0x1,2232⟩,
  ⟨[18,17,17,14,6],0x1,0x1,2234⟩,
  ⟨[18,17,17,15,5],0x1,0x1,2236⟩,
  ⟨[18,18,12,12,12],0x1,0x1,2272⟩,
  ⟨[18,18,13,12,11],0x1,0x1,2288⟩,
  ⟨[18,18,13,13,10],0x1,0x1,2293⟩,
  ⟨[18,18,14,11,11],0x1,0x1,2303⟩,
  ⟨[18,18,14,12,10],0x1,0x1,2308⟩,
  ⟨[18,18,14,13,9],0x1,0x1,2312⟩,
  ⟨[18,18,14,14,8],0x1,0x1,2315⟩,
  ⟨[18,18,15,11,10],0x1,0x1,2324⟩,
  ⟨[18,18,15,12,9],0x1,0x1,2328⟩,
  ⟨[18,18,15,13,8],0x1,0x1,2331⟩]
def gateData244 : Array RowGate := #[
  ⟨[18,18,15,14,7],0x1,0x1,2333⟩,
  ⟨[18,18,15,15,6],0x1,0x1,2335⟩,
  ⟨[18,18,16,10,10],0x1,0x1,2340⟩,
  ⟨[18,18,16,11,9],0x1,0x1,2343⟩,
  ⟨[18,18,16,12,8],0x1,0x1,2346⟩,
  ⟨[18,18,16,13,7],0x1,0x1,2348⟩,
  ⟨[18,18,16,14,6],0x1,0x1,2349⟩,
  ⟨[18,18,16,15,5],0x1,0x1,2350⟩,
  ⟨[18,18,17,10,9],0x1,0x1,2354⟩,
  ⟨[18,18,17,11,8],0x1,0x1,2356⟩,
  ⟨[18,18,17,12,7],0x1,0x1,2358⟩,
  ⟨[18,18,17,13,6],0x1,0x1,2359⟩,
  ⟨[18,18,18,9,9],0x1,0x1,2361⟩,
  ⟨[18,18,18,10,8],0x1,0x1,2362⟩,
  ⟨[18,18,18,11,7],0x1,0x1,2363⟩,
  ⟨[18,18,18,12,6],0x1,0x1,2364⟩]
def gateData245 : Array RowGate := #[
  ⟨[19,14,13,13,13],0x1,0x1,1743⟩,
  ⟨[19,14,14,13,12],0x1,0x1,1767⟩,
  ⟨[19,14,14,14,11],0x1,0x1,1774⟩,
  ⟨[19,15,13,13,12],0x1,0x1,1835⟩,
  ⟨[19,15,14,12,12],0x1,0x1,1853⟩,
  ⟨[19,15,14,13,11],0x1,0x1,1859⟩,
  ⟨[19,15,14,14,10],0x1,0x1,1866⟩,
  ⟨[19,15,15,12,11],0x1,0x1,1886⟩,
  ⟨[19,15,15,13,10],0x1,0x1,1892⟩,
  ⟨[19,15,15,14,9],0x1,0x1,1899⟩,
  ⟨[19,15,15,15,8],0x1,0x1,1907⟩,
  ⟨[19,16,13,12,12],0x1,0x1,1962⟩,
  ⟨[19,16,13,13,11],0x1,0x1,1968⟩,
  ⟨[19,16,14,12,11],0x1,0x1,1986⟩,
  ⟨[19,16,14,13,10],0x1,0x1,1992⟩,
  ⟨[19,16,14,14,9],0x1,0x1,1999⟩]
def gateData246 : Array RowGate := #[
  ⟨[19,16,15,11,11],0x1,0x1,2012⟩,
  ⟨[19,16,15,12,10],0x1,0x1,2017⟩,
  ⟨[19,16,15,13,9],0x1,0x1,2023⟩,
  ⟨[19,16,15,14,8],0x1,0x1,2029⟩,
  ⟨[19,16,15,15,7],0x1,0x1,2035⟩,
  ⟨[19,16,16,11,10],0x1,0x1,2047⟩,
  ⟨[19,16,16,12,9],0x1,0x1,2052⟩,
  ⟨[19,16,16,13,8],0x1,0x1,2058⟩,
  ⟨[19,16,16,14,7],0x1,0x1,2063⟩,
  ⟨[19,16,16,15,6],0x1,0x1,2068⟩,
  ⟨[19,16,16,16,5],0x1,0x1,2072⟩,
  ⟨[19,17,12,12,12],0x1,0x1,2109⟩,
  ⟨[19,17,13,12,11],0x1,0x1,2125⟩,
  ⟨[19,17,13,13,10],0x1,0x1,2131⟩,
  ⟨[19,17,14,11,11],0x1,0x1,2143⟩,
  ⟨[19,17,14,12,10],0x1,0x1,2148⟩]
def gateData247 : Array RowGate := #[
  ⟨[19,17,14,13,9],0x1,0x1,2154⟩,
  ⟨[19,17,14,14,8],0x1,0x1,2159⟩,
  ⟨[19,17,15,11,10],0x1,0x1,2170⟩,
  ⟨[19,17,15,12,9],0x1,0x1,2175⟩,
  ⟨[19,17,15,13,8],0x1,0x1,2180⟩,
  ⟨[19,17,15,14,7],0x1,0x1,2184⟩,
  ⟨[19,17,15,15,6],0x1,0x1,2188⟩,
  ⟨[19,17,16,10,10],0x1,0x1,2195⟩,
  ⟨[19,17,16,11,9],0x1,0x1,2198⟩,
  ⟨[19,17,16,12,8],0x1,0x1,2203⟩,
  ⟨[19,17,16,13,7],0x1,0x1,2207⟩,
  ⟨[19,17,16,14,6],0x1,0x1,2210⟩,
  ⟨[19,17,16,15,5],0x1,0x1,2213⟩,
  ⟨[19,17,17,10,9],0x1,0x1,2221⟩,
  ⟨[19,17,17,11,8],0x1,0x1,2224⟩,
  ⟨[19,17,17,12,7],0x1,0x1,2228⟩]
def gateData248 : Array RowGate := #[
  ⟨[19,17,17,13,6],0x1,0x1,2231⟩,
  ⟨[19,18,12,12,11],0x1,0x1,2271⟩,
  ⟨[19,18,13,11,11],0x1,0x1,2282⟩,
  ⟨[19,18,13,12,10],0x1,0x1,2287⟩,
  ⟨[19,18,13,13,9],0x1,0x1,2292⟩,
  ⟨[19,18,14,11,10],0x1,0x1,2302⟩,
  ⟨[19,18,14,12,9],0x1,0x1,2307⟩,
  ⟨[19,18,14,13,8],0x1,0x1,2311⟩,
  ⟨[19,18,14,14,7],0x1,0x1,2314⟩,
  ⟨[19,18,15,10,10],0x1,0x1,2320⟩,
  ⟨[19,18,15,11,9],0x1,0x1,2323⟩,
  ⟨[19,18,15,12,8],0x1,0x1,2327⟩,
  ⟨[19,18,15,13,7],0x1,0x1,2330⟩,
  ⟨[19,18,15,14,6],0x1,0x1,2332⟩,
  ⟨[19,18,15,15,5],0x1,0x1,2334⟩,
  ⟨[19,18,16,10,9],0x1,0x1,2339⟩]
def gateData249 : Array RowGate := #[
  ⟨[19,18,16,11,8],0x1,0x1,2342⟩,
  ⟨[19,18,16,12,7],0x1,0x1,2345⟩,
  ⟨[19,18,16,13,6],0x1,0x1,2347⟩,
  ⟨[19,18,17,9,9],0x1,0x1,2352⟩,
  ⟨[19,18,17,10,8],0x1,0x1,2353⟩,
  ⟨[19,18,17,11,7],0x1,0x1,2355⟩,
  ⟨[19,18,17,12,6],0x1,0x1,2357⟩,
  ⟨[19,18,18,9,8],0x1,0x1,2360⟩,
  ⟨[19,19,12,11,11],0x1,0x1,2392⟩,
  ⟨[19,19,12,12,10],0x1,0x1,2397⟩,
  ⟨[19,19,13,11,10],0x1,0x1,2406⟩,
  ⟨[19,19,13,12,9],0x1,0x1,2410⟩,
  ⟨[19,19,13,13,8],0x1,0x1,2413⟩,
  ⟨[19,19,14,10,10],0x1,0x1,2418⟩,
  ⟨[19,19,14,11,9],0x1,0x1,2421⟩,
  ⟨[19,19,14,12,8],0x1,0x1,2424⟩]
def gateData250 : Array RowGate := #[
  ⟨[19,19,14,13,7],0x1,0x1,2426⟩,
  ⟨[19,19,14,14,6],0x1,0x1,2427⟩,
  ⟨[19,19,15,10,9],0x1,0x1,2431⟩,
  ⟨[19,19,15,11,8],0x1,0x1,2433⟩,
  ⟨[19,19,15,12,7],0x1,0x1,2435⟩,
  ⟨[19,19,15,13,6],0x1,0x1,2436⟩,
  ⟨[19,19,16,9,9],0x1,0x1,2438⟩,
  ⟨[19,19,16,10,8],0x1,0x1,2439⟩,
  ⟨[19,19,16,11,7],0x1,0x1,2440⟩,
  ⟨[19,19,16,12,6],0x1,0x1,2441⟩,
  ⟨[19,19,17,9,8],0x1,0x1,2442⟩,
  ⟨[20,13,13,13,13],0x1,0x1,1684⟩,
  ⟨[20,14,13,13,12],0x1,0x1,1742⟩,
  ⟨[20,14,14,12,12],0x1,0x1,1760⟩,
  ⟨[20,14,14,13,11],0x1,0x1,1766⟩,
  ⟨[20,14,14,14,10],0x1,0x1,1773⟩]
def gateData251 : Array RowGate := #[
  ⟨[20,15,13,12,12],0x1,0x1,1828⟩,
  ⟨[20,15,13,13,11],0x1,0x1,1834⟩,
  ⟨[20,15,14,12,11],0x1,0x1,1852⟩,
  ⟨[20,15,14,13,10],0x1,0x1,1858⟩,
  ⟨[20,15,14,14,9],0x1,0x1,1865⟩,
  ⟨[20,15,15,11,11],0x1,0x1,1880⟩,
  ⟨[20,15,15,12,10],0x1,0x1,1885⟩,
  ⟨[20,15,15,13,9],0x1,0x1,1891⟩,
  ⟨[20,15,15,14,8],0x1,0x1,1898⟩,
  ⟨[20,15,15,15,7],0x1,0x1,1906⟩,
  ⟨[20,16,12,12,12],0x1,0x1,1945⟩,
  ⟨[20,16,13,12,11],0x1,0x1,1961⟩,
  ⟨[20,16,13,13,10],0x1,0x1,1967⟩,
  ⟨[20,16,14,11,11],0x1,0x1,1980⟩,
  ⟨[20,16,14,12,10],0x1,0x1,1985⟩,
  ⟨[20,16,14,13,9],0x1,0x1,1991⟩]
def gateData252 : Array RowGate := #[
  ⟨[20,16,14,14,8],0x1,0x1,1998⟩,
  ⟨[20,16,15,11,10],0x1,0x1,2011⟩,
  ⟨[20,16,15,12,9],0x1,0x1,2016⟩,
  ⟨[20,16,15,13,8],0x1,0x1,2022⟩,
  ⟨[20,16,15,14,7],0x1,0x1,2028⟩,
  ⟨[20,16,15,15,6],0x1,0x1,2034⟩,
  ⟨[20,16,16,10,10],0x1,0x1,2043⟩,
  ⟨[20,16,16,11,9],0x1,0x1,2046⟩,
  ⟨[20,16,16,12,8],0x1,0x1,2051⟩,
  ⟨[20,16,16,13,7],0x1,0x1,2057⟩,
  ⟨[20,16,16,14,6],0x1,0x1,2062⟩,
  ⟨[20,16,16,15,5],0x1,0x1,2067⟩,
  ⟨[20,17,12,12,11],0x1,0x1,2108⟩,
  ⟨[20,17,13,11,11],0x1,0x1,2119⟩,
  ⟨[20,17,13,12,10],0x1,0x1,2124⟩,
  ⟨[20,17,13,13,9],0x1,0x1,2130⟩]
def gateData253 : Array RowGate := #[
  ⟨[20,17,14,11,10],0x1,0x1,2142⟩,
  ⟨[20,17,14,12,9],0x1,0x1,2147⟩,
  ⟨[20,17,14,13,8],0x1,0x1,2153⟩,
  ⟨[20,17,14,14,7],0x1,0x1,2158⟩,
  ⟨[20,17,15,10,10],0x1,0x1,2166⟩,
  ⟨[20,17,15,11,9],0x1,0x1,2169⟩,
  ⟨[20,17,15,12,8],0x1,0x1,2174⟩,
  ⟨[20,17,15,13,7],0x1,0x1,2179⟩,
  ⟨[20,17,15,14,6],0x1,0x1,2183⟩,
  ⟨[20,17,15,15,5],0x1,0x1,2187⟩,
  ⟨[20,17,16,10,9],0x1,0x1,2194⟩,
  ⟨[20,17,16,11,8],0x1,0x1,2197⟩,
  ⟨[20,17,16,12,7],0x1,0x1,2202⟩,
  ⟨[20,17,16,13,6],0x1,0x1,2206⟩,
  ⟨[20,17,17,9,9],0x1,0x1,2219⟩,
  ⟨[20,17,17,10,8],0x1,0x1,2220⟩]
def gateData254 : Array RowGate := #[
  ⟨[20,17,17,11,7],0x1,0x1,2223⟩,
  ⟨[20,17,17,12,6],0x1,0x1,2227⟩,
  ⟨[20,18,12,11,11],0x1,0x1,2265⟩,
  ⟨[20,18,12,12,10],0x1,0x1,2270⟩,
  ⟨[20,18,13,11,10],0x1,0x1,2281⟩,
  ⟨[20,18,13,12,9],0x1,0x1,2286⟩,
  ⟨[20,18,13,13,8],0x1,0x1,2291⟩,
  ⟨[20,18,14,10,10],0x1,0x1,2298⟩,
  ⟨[20,18,14,11,9],0x1,0x1,2301⟩,
  ⟨[20,18,14,12,8],0x1,0x1,2306⟩,
  ⟨[20,18,14,13,7],0x1,0x1,2310⟩,
  ⟨[20,18,14,14,6],0x1,0x1,2313⟩,
  ⟨[20,18,15,10,9],0x1,0x1,2319⟩,
  ⟨[20,18,15,11,8],0x1,0x1,2322⟩,
  ⟨[20,18,15,12,7],0x1,0x1,2326⟩,
  ⟨[20,18,15,13,6],0x1,0x1,2329⟩]
def gateData255 : Array RowGate := #[
  ⟨[20,18,16,9,9],0x1,0x1,2337⟩,
  ⟨[20,18,16,10,8],0x1,0x1,2338⟩,
  ⟨[20,18,16,11,7],0x1,0x1,2341⟩,
  ⟨[20,18,16,12,6],0x1,0x1,2344⟩,
  ⟨[20,18,17,9,8],0x1,0x1,2351⟩,
  ⟨[20,19,11,11,11],0x1,0x1,2382⟩,
  ⟨[20,19,12,11,10],0x1,0x1,2391⟩,
  ⟨[20,19,12,12,9],0x1,0x1,2396⟩,
  ⟨[20,19,13,10,10],0x1,0x1,2402⟩,
  ⟨[20,19,13,11,9],0x1,0x1,2405⟩,
  ⟨[20,19,13,12,8],0x1,0x1,2409⟩,
  ⟨[20,19,13,13,7],0x1,0x1,2412⟩,
  ⟨[20,19,14,10,9],0x1,0x1,2417⟩,
  ⟨[20,19,14,11,8],0x1,0x1,2420⟩,
  ⟨[20,19,14,12,7],0x1,0x1,2423⟩,
  ⟨[20,19,14,13,6],0x1,0x1,2425⟩]
def gateData256 : Array RowGate := #[
  ⟨[20,19,15,9,9],0x1,0x1,2429⟩,
  ⟨[20,19,15,10,8],0x1,0x1,2430⟩,
  ⟨[20,19,15,11,7],0x1,0x1,2432⟩,
  ⟨[20,19,15,12,6],0x1,0x1,2434⟩,
  ⟨[20,19,16,9,8],0x1,0x1,2437⟩,
  ⟨[20,20,11,11,10],0x1,0x1,2462⟩,
  ⟨[20,20,12,10,10],0x1,0x1,2467⟩,
  ⟨[20,20,12,11,9],0x1,0x1,2470⟩,
  ⟨[20,20,12,12,8],0x1,0x1,2473⟩,
  ⟨[20,20,13,10,9],0x1,0x1,2477⟩,
  ⟨[20,20,13,11,8],0x1,0x1,2479⟩,
  ⟨[20,20,13,12,7],0x1,0x1,2481⟩,
  ⟨[20,20,13,13,6],0x1,0x1,2482⟩,
  ⟨[20,20,14,9,9],0x1,0x1,2484⟩,
  ⟨[20,20,14,10,8],0x1,0x1,2485⟩,
  ⟨[20,20,14,11,7],0x1,0x1,2486⟩]
def gateData257 : Array RowGate := #[
  ⟨[20,20,14,12,6],0x1,0x1,2487⟩,
  ⟨[20,20,15,9,8],0x1,0x1,2488⟩,
  ⟨[21,13,13,13,12],0x1,0x1,1683⟩,
  ⟨[21,14,13,12,12],0x1,0x1,1735⟩,
  ⟨[21,14,13,13,11],0x1,0x1,1741⟩,
  ⟨[21,14,14,12,11],0x1,0x1,1759⟩,
  ⟨[21,14,14,13,10],0x1,0x1,1765⟩,
  ⟨[21,14,14,14,9],0x1,0x1,1772⟩,
  ⟨[21,15,12,12,12],0x1,0x1,1811⟩,
  ⟨[21,15,13,12,11],0x1,0x1,1827⟩,
  ⟨[21,15,13,13,10],0x1,0x1,1833⟩,
  ⟨[21,15,14,11,11],0x1,0x1,1846⟩,
  ⟨[21,15,14,12,10],0x1,0x1,1851⟩,
  ⟨[21,15,14,13,9],0x1,0x1,1857⟩,
  ⟨[21,15,14,14,8],0x1,0x1,1864⟩,
  ⟨[21,15,15,11,10],0x1,0x1,1879⟩]
def gateData258 : Array RowGate := #[
  ⟨[21,15,15,12,9],0x1,0x1,1884⟩,
  ⟨[21,15,15,13,8],0x1,0x1,1890⟩,
  ⟨[21,15,15,14,7],0x1,0x1,1897⟩,
  ⟨[21,15,15,15,6],0x1,0x1,1905⟩,
  ⟨[21,16,12,12,11],0x1,0x1,1944⟩,
  ⟨[21,16,13,11,11],0x1,0x1,1955⟩,
  ⟨[21,16,13,12,10],0x1,0x1,1960⟩,
  ⟨[21,16,13,13,9],0x1,0x1,1966⟩,
  ⟨[21,16,14,11,10],0x1,0x1,1979⟩,
  ⟨[21,16,14,12,9],0x1,0x1,1984⟩,
  ⟨[21,16,14,13,8],0x1,0x1,1990⟩,
  ⟨[21,16,14,14,7],0x1,0x1,1997⟩,
  ⟨[21,16,15,10,10],0x1,0x1,2007⟩,
  ⟨[21,16,15,11,9],0x1,0x1,2010⟩,
  ⟨[21,16,15,12,8],0x1,0x1,2015⟩,
  ⟨[21,16,15,13,7],0x1,0x1,2021⟩]
def gateData259 : Array RowGate := #[
  ⟨[21,16,15,14,6],0x1,0x1,2027⟩,
  ⟨[21,16,15,15,5],0x1,0x1,2033⟩,
  ⟨[21,16,16,10,9],0x1,0x1,2042⟩,
  ⟨[21,16,16,11,8],0x1,0x1,2045⟩,
  ⟨[21,16,16,12,7],0x1,0x1,2050⟩,
  ⟨[21,16,16,13,6],0x1,0x1,2056⟩,
  ⟨[21,17,12,11,11],0x1,0x1,2102⟩,
  ⟨[21,17,12,12,10],0x1,0x1,2107⟩,
  ⟨[21,17,13,11,10],0x1,0x1,2118⟩,
  ⟨[21,17,13,12,9],0x1,0x1,2123⟩,
  ⟨[21,17,13,13,8],0x1,0x1,2129⟩,
  ⟨[21,17,14,10,10],0x1,0x1,2138⟩,
  ⟨[21,17,14,11,9],0x1,0x1,2141⟩,
  ⟨[21,17,14,12,8],0x1,0x1,2146⟩,
  ⟨[21,17,14,13,7],0x1,0x1,2152⟩,
  ⟨[21,17,14,14,6],0x1,0x1,2157⟩]
def gateData260 : Array RowGate := #[
  ⟨[21,17,15,10,9],0x1,0x1,2165⟩,
  ⟨[21,17,15,11,8],0x1,0x1,2168⟩,
  ⟨[21,17,15,12,7],0x1,0x1,2173⟩,
  ⟨[21,17,15,13,6],0x1,0x1,2178⟩,
  ⟨[21,17,16,9,9],0x1,0x1,2192⟩,
  ⟨[21,17,16,10,8],0x1,0x1,2193⟩,
  ⟨[21,17,16,11,7],0x1,0x1,2196⟩,
  ⟨[21,17,16,12,6],0x1,0x1,2201⟩,
  ⟨[21,17,17,9,8],0x1,0x1,2218⟩,
  ⟨[21,18,11,11,11],0x1,0x1,2255⟩,
  ⟨[21,18,12,11,10],0x1,0x1,2264⟩,
  ⟨[21,18,12,12,9],0x1,0x1,2269⟩,
  ⟨[21,18,13,10,10],0x1,0x1,2277⟩,
  ⟨[21,18,13,11,9],0x1,0x1,2280⟩,
  ⟨[21,18,13,12,8],0x1,0x1,2285⟩,
  ⟨[21,18,13,13,7],0x1,0x1,2290⟩]
def gateData261 : Array RowGate := #[
  ⟨[21,18,14,10,9],0x1,0x1,2297⟩,
  ⟨[21,18,14,11,8],0x1,0x1,2300⟩,
  ⟨[21,18,14,12,7],0x1,0x1,2305⟩,
  ⟨[21,18,14,13,6],0x1,0x1,2309⟩,
  ⟨[21,18,15,9,9],0x1,0x1,2317⟩,
  ⟨[21,18,15,10,8],0x1,0x1,2318⟩,
  ⟨[21,18,15,11,7],0x1,0x1,2321⟩,
  ⟨[21,18,15,12,6],0x1,0x1,2325⟩,
  ⟨[21,18,16,9,8],0x1,0x1,2336⟩,
  ⟨[21,19,11,11,10],0x1,0x1,2381⟩,
  ⟨[21,19,12,10,10],0x1,0x1,2387⟩,
  ⟨[21,19,12,11,9],0x1,0x1,2390⟩,
  ⟨[21,19,12,12,8],0x1,0x1,2395⟩,
  ⟨[21,19,13,10,9],0x1,0x1,2401⟩,
  ⟨[21,19,13,11,8],0x1,0x1,2404⟩,
  ⟨[21,19,13,12,7],0x1,0x1,2408⟩]
def gateData262 : Array RowGate := #[
  ⟨[21,19,13,13,6],0x1,0x1,2411⟩,
  ⟨[21,19,14,9,9],0x1,0x1,2415⟩,
  ⟨[21,19,14,10,8],0x1,0x1,2416⟩,
  ⟨[21,19,14,11,7],0x1,0x1,2419⟩,
  ⟨[21,19,14,12,6],0x1,0x1,2422⟩,
  ⟨[21,19,15,9,8],0x1,0x1,2428⟩,
  ⟨[21,20,11,10,10],0x1,0x1,2458⟩,
  ⟨[21,20,11,11,9],0x1,0x1,2461⟩,
  ⟨[21,20,12,10,9],0x1,0x1,2466⟩,
  ⟨[21,20,12,11,8],0x1,0x1,2469⟩,
  ⟨[21,20,12,12,7],0x1,0x1,2472⟩,
  ⟨[21,20,13,9,9],0x1,0x1,2475⟩,
  ⟨[21,20,13,10,8],0x1,0x1,2476⟩,
  ⟨[21,20,13,11,7],0x1,0x1,2478⟩,
  ⟨[21,20,13,12,6],0x1,0x1,2480⟩,
  ⟨[21,20,14,9,8],0x1,0x1,2483⟩]
def gateData263 : Array RowGate := #[
  ⟨[21,21,10,10,10],0x1,0x1,2505⟩,
  ⟨[21,21,11,10,9],0x1,0x1,2509⟩,
  ⟨[21,21,11,11,8],0x1,0x1,2511⟩,
  ⟨[21,21,12,9,9],0x1,0x1,2513⟩,
  ⟨[21,21,12,10,8],0x1,0x1,2514⟩,
  ⟨[21,21,12,11,7],0x1,0x1,2515⟩,
  ⟨[21,21,12,12,6],0x1,0x1,2516⟩,
  ⟨[21,21,13,9,8],0x1,0x1,2517⟩,
  ⟨[22,13,13,12,12],0x1,0x1,1676⟩,
  ⟨[22,13,13,13,11],0x1,0x1,1682⟩,
  ⟨[22,14,12,12,12],0x1,0x1,1718⟩,
  ⟨[22,14,13,12,11],0x1,0x1,1734⟩,
  ⟨[22,14,13,13,10],0x1,0x1,1740⟩,
  ⟨[22,14,14,11,11],0x1,0x1,1753⟩,
  ⟨[22,14,14,12,10],0x1,0x1,1758⟩,
  ⟨[22,14,14,13,9],0x1,0x1,1764⟩]
def gateData264 : Array RowGate := #[
  ⟨[22,14,14,14,8],0x1,0x1,1771⟩,
  ⟨[22,15,12,12,11],0x1,0x1,1810⟩,
  ⟨[22,15,13,11,11],0x1,0x1,1821⟩,
  ⟨[22,15,13,12,10],0x1,0x1,1826⟩,
  ⟨[22,15,13,13,9],0x1,0x1,1832⟩,
  ⟨[22,15,14,11,10],0x1,0x1,1845⟩,
  ⟨[22,15,14,12,9],0x1,0x1,1850⟩,
  ⟨[22,15,14,13,8],0x1,0x1,1856⟩,
  ⟨[22,15,14,14,7],0x1,0x1,1863⟩,
  ⟨[22,15,15,10,10],0x1,0x1,1875⟩,
  ⟨[22,15,15,11,9],0x1,0x1,1878⟩,
  ⟨[22,15,15,12,8],0x1,0x1,1883⟩,
  ⟨[22,15,15,13,7],0x1,0x1,1889⟩,
  ⟨[22,15,15,14,6],0x1,0x1,1896⟩,
  ⟨[22,15,15,15,5],0x1,0x1,1904⟩,
  ⟨[22,16,12,11,11],0x1,0x1,1938⟩]
def gateData265 : Array RowGate := #[
  ⟨[22,16,12,12,10],0x1,0x1,1943⟩,
  ⟨[22,16,13,11,10],0x1,0x1,1954⟩,
  ⟨[22,16,13,12,9],0x1,0x1,1959⟩,
  ⟨[22,16,13,13,8],0x1,0x1,1965⟩,
  ⟨[22,16,14,10,10],0x1,0x1,1975⟩,
  ⟨[22,16,14,11,9],0x1,0x1,1978⟩,
  ⟨[22,16,14,12,8],0x1,0x1,1983⟩,
  ⟨[22,16,14,13,7],0x1,0x1,1989⟩,
  ⟨[22,16,14,14,6],0x1,0x1,1996⟩,
  ⟨[22,16,15,10,9],0x1,0x1,2006⟩,
  ⟨[22,16,15,11,8],0x1,0x1,2009⟩,
  ⟨[22,16,15,12,7],0x1,0x1,2014⟩,
  ⟨[22,16,15,13,6],0x1,0x1,2020⟩,
  ⟨[22,16,16,9,9],0x1,0x1,2040⟩,
  ⟨[22,16,16,10,8],0x1,0x1,2041⟩,
  ⟨[22,16,16,11,7],0x1,0x1,2044⟩]
def gateData266 : Array RowGate := #[
  ⟨[22,16,16,12,6],0x1,0x1,2049⟩,
  ⟨[22,17,11,11,11],0x1,0x1,2092⟩,
  ⟨[22,17,12,11,10],0x1,0x1,2101⟩,
  ⟨[22,17,12,12,9],0x1,0x1,2106⟩,
  ⟨[22,17,13,10,10],0x1,0x1,2114⟩,
  ⟨[22,17,13,11,9],0x1,0x1,2117⟩,
  ⟨[22,17,13,12,8],0x1,0x1,2122⟩,
  ⟨[22,17,13,13,7],0x1,0x1,2128⟩,
  ⟨[22,17,14,10,9],0x1,0x1,2137⟩,
  ⟨[22,17,14,11,8],0x1,0x1,2140⟩,
  ⟨[22,17,14,12,7],0x1,0x1,2145⟩,
  ⟨[22,17,14,13,6],0x1,0x1,2151⟩,
  ⟨[22,17,15,9,9],0x1,0x1,2163⟩,
  ⟨[22,17,15,10,8],0x1,0x1,2164⟩,
  ⟨[22,17,15,11,7],0x1,0x1,2167⟩,
  ⟨[22,17,15,12,6],0x1,0x1,2172⟩]
def gateData267 : Array RowGate := #[
  ⟨[22,17,16,9,8],0x1,0x1,2191⟩,
  ⟨[22,18,11,11,10],0x1,0x1,2254⟩,
  ⟨[22,18,12,10,10],0x1,0x1,2260⟩,
  ⟨[22,18,12,11,9],0x1,0x1,2263⟩,
  ⟨[22,18,12,12,8],0x1,0x1,2268⟩,
  ⟨[22,18,13,10,9],0x1,0x1,2276⟩,
  ⟨[22,18,13,11,8],0x1,0x1,2279⟩,
  ⟨[22,18,13,12,7],0x1,0x1,2284⟩,
  ⟨[22,18,13,13,6],0x1,0x1,2289⟩,
  ⟨[22,18,14,9,9],0x1,0x1,2295⟩,
  ⟨[22,18,14,10,8],0x1,0x1,2296⟩,
  ⟨[22,18,14,11,7],0x1,0x1,2299⟩,
  ⟨[22,18,14,12,6],0x1,0x1,2304⟩,
  ⟨[22,18,15,9,8],0x1,0x1,2316⟩,
  ⟨[22,19,11,10,10],0x1,0x1,2377⟩,
  ⟨[22,19,11,11,9],0x1,0x1,2380⟩]
def gateData268 : Array RowGate := #[
  ⟨[22,19,12,10,9],0x1,0x1,2386⟩,
  ⟨[22,19,12,11,8],0x1,0x1,2389⟩,
  ⟨[22,19,12,12,7],0x1,0x1,2394⟩,
  ⟨[22,19,13,9,9],0x1,0x1,2399⟩,
  ⟨[22,19,13,10,8],0x1,0x1,2400⟩,
  ⟨[22,19,13,11,7],0x1,0x1,2403⟩,
  ⟨[22,19,13,12,6],0x1,0x1,2407⟩,
  ⟨[22,19,14,9,8],0x1,0x1,2414⟩,
  ⟨[22,20,10,10,10],0x1,0x1,2453⟩,
  ⟨[22,20,11,10,9],0x1,0x1,2457⟩,
  ⟨[22,20,11,11,8],0x1,0x1,2460⟩,
  ⟨[22,20,12,9,9],0x1,0x1,2464⟩,
  ⟨[22,20,12,10,8],0x1,0x1,2465⟩,
  ⟨[22,20,12,11,7],0x1,0x1,2468⟩,
  ⟨[22,20,12,12,6],0x1,0x1,2471⟩,
  ⟨[22,20,13,9,8],0x1,0x1,2474⟩]
def gateData269 : Array RowGate := #[
  ⟨[22,21,10,10,9],0x1,0x1,2504⟩,
  ⟨[22,21,11,9,9],0x1,0x1,2507⟩,
  ⟨[22,21,11,10,8],0x1,0x1,2508⟩,
  ⟨[22,21,11,11,7],0x1,0x1,2510⟩,
  ⟨[22,21,12,9,8],0x1,0x1,2512⟩,
  ⟨[22,22,10,9,9],0x1,0x1,2540⟩,
  ⟨[22,22,10,10,8],0x1,0x1,2541⟩,
  ⟨[22,22,11,9,8],0x1,0x1,2542⟩,
  ⟨[23,13,12,12,12],0x1,0x1,1659⟩,
  ⟨[23,13,13,12,11],0x1,0x1,1675⟩,
  ⟨[23,13,13,13,10],0x1,0x1,1681⟩,
  ⟨[23,14,12,12,11],0x1,0x1,1717⟩,
  ⟨[23,14,13,11,11],0x1,0x1,1728⟩,
  ⟨[23,14,13,12,10],0x1,0x1,1733⟩,
  ⟨[23,14,13,13,9],0x1,0x1,1739⟩,
  ⟨[23,14,14,11,10],0x1,0x1,1752⟩]
def gateData270 : Array RowGate := #[
  ⟨[23,14,14,12,9],0x1,0x1,1757⟩,
  ⟨[23,14,14,13,8],0x1,0x1,1763⟩,
  ⟨[23,14,14,14,7],0x1,0x1,1770⟩,
  ⟨[23,15,12,11,11],0x1,0x1,1804⟩,
  ⟨[23,15,12,12,10],0x1,0x1,1809⟩,
  ⟨[23,15,13,11,10],0x1,0x1,1820⟩,
  ⟨[23,15,13,12,9],0x1,0x1,1825⟩,
  ⟨[23,15,13,13,8],0x1,0x1,1831⟩,
  ⟨[23,15,14,10,10],0x1,0x1,1841⟩,
  ⟨[23,15,14,11,9],0x1,0x1,1844⟩,
  ⟨[23,15,14,12,8],0x1,0x1,1849⟩,
  ⟨[23,15,14,13,7],0x1,0x1,1855⟩,
  ⟨[23,15,14,14,6],0x1,0x1,1862⟩,
  ⟨[23,15,15,10,9],0x1,0x1,1874⟩,
  ⟨[23,15,15,11,8],0x1,0x1,1877⟩,
  ⟨[23,15,15,12,7],0x1,0x1,1882⟩]
def gateData271 : Array RowGate := #[
  ⟨[23,15,15,13,6],0x1,0x1,1888⟩,
  ⟨[23,16,11,11,11],0x1,0x1,1928⟩,
  ⟨[23,16,12,11,10],0x1,0x1,1937⟩,
  ⟨[23,16,12,12,9],0x1,0x1,1942⟩,
  ⟨[23,16,13,10,10],0x1,0x1,1950⟩,
  ⟨[23,16,13,11,9],0x1,0x1,1953⟩,
  ⟨[23,16,13,12,8],0x1,0x1,1958⟩,
  ⟨[23,16,13,13,7],0x1,0x1,1964⟩,
  ⟨[23,16,14,10,9],0x1,0x1,1974⟩,
  ⟨[23,16,14,11,8],0x1,0x1,1977⟩,
  ⟨[23,16,14,12,7],0x1,0x1,1982⟩,
  ⟨[23,16,14,13,6],0x1,0x1,1988⟩,
  ⟨[23,16,15,9,9],0x1,0x1,2004⟩,
  ⟨[23,16,15,10,8],0x1,0x1,2005⟩,
  ⟨[23,16,15,11,7],0x1,0x1,2008⟩,
  ⟨[23,16,15,12,6],0x1,0x1,2013⟩]
def gateData272 : Array RowGate := #[
  ⟨[23,16,16,9,8],0x1,0x1,2039⟩,
  ⟨[23,17,11,11,10],0x1,0x1,2091⟩,
  ⟨[23,17,12,10,10],0x1,0x1,2097⟩,
  ⟨[23,17,12,11,9],0x1,0x1,2100⟩,
  ⟨[23,17,12,12,8],0x1,0x1,2105⟩,
  ⟨[23,17,13,10,9],0x1,0x1,2113⟩,
  ⟨[23,17,13,11,8],0x1,0x1,2116⟩,
  ⟨[23,17,13,12,7],0x1,0x1,2121⟩,
  ⟨[23,17,13,13,6],0x1,0x1,2127⟩,
  ⟨[23,17,14,9,9],0x1,0x1,2135⟩,
  ⟨[23,17,14,10,8],0x1,0x1,2136⟩,
  ⟨[23,17,14,11,7],0x1,0x1,2139⟩,
  ⟨[23,17,14,12,6],0x1,0x1,2144⟩,
  ⟨[23,17,15,9,8],0x1,0x1,2162⟩,
  ⟨[23,18,11,10,10],0x1,0x1,2250⟩,
  ⟨[23,18,11,11,9],0x1,0x1,2253⟩]
def gateData273 : Array RowGate := #[
  ⟨[23,18,12,10,9],0x1,0x1,2259⟩,
  ⟨[23,18,12,11,8],0x1,0x1,2262⟩,
  ⟨[23,18,12,12,7],0x1,0x1,2267⟩,
  ⟨[23,18,13,9,9],0x1,0x1,2274⟩,
  ⟨[23,18,13,10,8],0x1,0x1,2275⟩,
  ⟨[23,18,13,11,7],0x1,0x1,2278⟩,
  ⟨[23,18,13,12,6],0x1,0x1,2283⟩,
  ⟨[23,18,14,9,8],0x1,0x1,2294⟩,
  ⟨[23,19,10,10,10],0x1,0x1,2372⟩,
  ⟨[23,19,11,10,9],0x1,0x1,2376⟩,
  ⟨[23,19,11,11,8],0x1,0x1,2379⟩,
  ⟨[23,19,12,9,9],0x1,0x1,2384⟩,
  ⟨[23,19,12,10,8],0x1,0x1,2385⟩,
  ⟨[23,19,12,11,7],0x1,0x1,2388⟩,
  ⟨[23,19,12,12,6],0x1,0x1,2393⟩,
  ⟨[23,19,13,9,8],0x1,0x1,2398⟩]
def gateData274 : Array RowGate := #[
  ⟨[23,20,10,10,9],0x1,0x1,2452⟩,
  ⟨[23,20,11,9,9],0x1,0x1,2455⟩,
  ⟨[23,20,11,10,8],0x1,0x1,2456⟩,
  ⟨[23,20,11,11,7],0x1,0x1,2459⟩,
  ⟨[23,20,12,9,8],0x1,0x1,2463⟩,
  ⟨[23,21,10,9,9],0x1,0x1,2502⟩,
  ⟨[23,21,10,10,8],0x1,0x1,2503⟩,
  ⟨[23,21,11,9,8],0x1,0x1,2506⟩,
  ⟨[23,22,9,9,9],0x1,0x1,2538⟩,
  ⟨[23,22,10,9,8],0x1,0x1,2539⟩,
  ⟨[23,23,9,9,8],0x1,0x1,2573⟩,
  ⟨[24,12,12,12,12],0x1,0x1,1625⟩,
  ⟨[24,13,12,12,11],0x1,0x1,1658⟩,
  ⟨[24,13,13,11,11],0x1,0x1,1669⟩,
  ⟨[24,13,13,12,10],0x1,0x1,1674⟩,
  ⟨[24,13,13,13,9],0x1,0x1,1680⟩]
def gateData275 : Array RowGate := #[
  ⟨[24,14,12,11,11],0x1,0x1,1711⟩,
  ⟨[24,14,12,12,10],0x1,0x1,1716⟩,
  ⟨[24,14,13,11,10],0x1,0x1,1727⟩,
  ⟨[24,14,13,12,9],0x1,0x1,1732⟩,
  ⟨[24,14,13,13,8],0x1,0x1,1738⟩,
  ⟨[24,14,14,10,10],0x1,0x1,1748⟩,
  ⟨[24,14,14,11,9],0x1,0x1,1751⟩,
  ⟨[24,14,14,12,8],0x1,0x1,1756⟩,
  ⟨[24,14,14,13,7],0x1,0x1,1762⟩,
  ⟨[24,14,14,14,6],0x1,0x1,1769⟩,
  ⟨[24,15,11,11,11],0x1,0x1,1794⟩,
  ⟨[24,15,12,11,10],0x1,0x1,1803⟩,
  ⟨[24,15,12,12,9],0x1,0x1,1808⟩,
  ⟨[24,15,13,10,10],0x1,0x1,1816⟩,
  ⟨[24,15,13,11,9],0x1,0x1,1819⟩,
  ⟨[24,15,13,12,8],0x1,0x1,1824⟩]
def gateData276 : Array RowGate := #[
  ⟨[24,15,13,13,7],0x1,0x1,1830⟩,
  ⟨[24,15,14,10,9],0x1,0x1,1840⟩,
  ⟨[24,15,14,11,8],0x1,0x1,1843⟩,
  ⟨[24,15,14,12,7],0x1,0x1,1848⟩,
  ⟨[24,15,14,13,6],0x1,0x1,1854⟩,
  ⟨[24,15,15,9,9],0x1,0x1,1872⟩,
  ⟨[24,15,15,10,8],0x1,0x1,1873⟩,
  ⟨[24,15,15,11,7],0x1,0x1,1876⟩,
  ⟨[24,15,15,12,6],0x1,0x1,1881⟩,
  ⟨[24,16,11,11,10],0x1,0x1,1927⟩,
  ⟨[24,16,12,10,10],0x1,0x1,1933⟩,
  ⟨[24,16,12,11,9],0x1,0x1,1936⟩,
  ⟨[24,16,12,12,8],0x1,0x1,1941⟩,
  ⟨[24,16,13,10,9],0x1,0x1,1949⟩,
  ⟨[24,16,13,11,8],0x1,0x1,1952⟩,
  ⟨[24,16,13,12,7],0x1,0x1,1957⟩]
def gateData277 : Array RowGate := #[
  ⟨[24,16,13,13,6],0x1,0x1,1963⟩,
  ⟨[24,16,14,9,9],0x1,0x1,1972⟩,
  ⟨[24,16,14,10,8],0x1,0x1,1973⟩,
  ⟨[24,16,14,11,7],0x1,0x1,1976⟩,
  ⟨[24,16,14,12,6],0x1,0x1,1981⟩,
  ⟨[24,16,15,9,8],0x1,0x1,2003⟩,
  ⟨[24,17,11,10,10],0x1,0x1,2087⟩,
  ⟨[24,17,11,11,9],0x1,0x1,2090⟩,
  ⟨[24,17,12,10,9],0x1,0x1,2096⟩,
  ⟨[24,17,12,11,8],0x1,0x1,2099⟩,
  ⟨[24,17,12,12,7],0x1,0x1,2104⟩,
  ⟨[24,17,13,9,9],0x1,0x1,2111⟩,
  ⟨[24,17,13,10,8],0x1,0x1,2112⟩,
  ⟨[24,17,13,11,7],0x1,0x1,2115⟩,
  ⟨[24,17,13,12,6],0x1,0x1,2120⟩,
  ⟨[24,17,14,9,8],0x1,0x1,2134⟩]
def gateData278 : Array RowGate := #[
  ⟨[24,18,10,10,10],0x1,0x1,2245⟩,
  ⟨[24,18,11,10,9],0x1,0x1,2249⟩,
  ⟨[24,18,11,11,8],0x1,0x1,2252⟩,
  ⟨[24,18,12,9,9],0x1,0x1,2257⟩,
  ⟨[24,18,12,10,8],0x1,0x1,2258⟩,
  ⟨[24,18,12,11,7],0x1,0x1,2261⟩,
  ⟨[24,18,12,12,6],0x1,0x1,2266⟩,
  ⟨[24,18,13,9,8],0x1,0x1,2273⟩,
  ⟨[24,19,10,10,9],0x1,0x1,2371⟩,
  ⟨[24,19,11,9,9],0x1,0x1,2374⟩,
  ⟨[24,19,11,10,8],0x1,0x1,2375⟩,
  ⟨[24,19,11,11,7],0x1,0x1,2378⟩,
  ⟨[24,19,12,9,8],0x1,0x1,2383⟩,
  ⟨[24,20,10,9,9],0x1,0x1,2450⟩,
  ⟨[24,20,10,10,8],0x1,0x1,2451⟩,
  ⟨[24,20,11,9,8],0x1,0x1,2454⟩]
def gateData279 : Array RowGate := #[
  ⟨[24,21,9,9,9],0x1,0x1,2500⟩,
  ⟨[24,21,10,9,8],0x1,0x1,2501⟩,
  ⟨[24,22,9,9,8],0x1,0x1,2537⟩,
  ⟨[25,12,12,12,11],0x1,0x1,1624⟩,
  ⟨[25,13,12,11,11],0x1,0x1,1652⟩,
  ⟨[25,13,12,12,10],0x1,0x1,1657⟩,
  ⟨[25,13,13,11,10],0x1,0x1,1668⟩,
  ⟨[25,13,13,12,9],0x1,0x1,1673⟩,
  ⟨[25,13,13,13,8],0x1,0x1,1679⟩,
  ⟨[25,14,11,11,11],0x1,0x1,1701⟩,
  ⟨[25,14,12,11,10],0x1,0x1,1710⟩,
  ⟨[25,14,12,12,9],0x1,0x1,1715⟩,
  ⟨[25,14,13,10,10],0x1,0x1,1723⟩,
  ⟨[25,14,13,11,9],0x1,0x1,1726⟩,
  ⟨[25,14,13,12,8],0x1,0x1,1731⟩,
  ⟨[25,14,13,13,7],0x1,0x1,1737⟩]
def gateData280 : Array RowGate := #[
  ⟨[25,14,14,10,9],0x1,0x1,1747⟩,
  ⟨[25,14,14,11,8],0x1,0x1,1750⟩,
  ⟨[25,14,14,12,7],0x1,0x1,1755⟩,
  ⟨[25,14,14,13,6],0x1,0x1,1761⟩,
  ⟨[25,15,11,11,10],0x1,0x1,1793⟩,
  ⟨[25,15,12,10,10],0x1,0x1,1799⟩,
  ⟨[25,15,12,11,9],0x1,0x1,1802⟩,
  ⟨[25,15,12,12,8],0x1,0x1,1807⟩,
  ⟨[25,15,13,10,9],0x1,0x1,1815⟩,
  ⟨[25,15,13,11,8],0x1,0x1,1818⟩,
  ⟨[25,15,13,12,7],0x1,0x1,1823⟩,
  ⟨[25,15,13,13,6],0x1,0x1,1829⟩,
  ⟨[25,15,14,9,9],0x1,0x1,1838⟩,
  ⟨[25,15,14,10,8],0x1,0x1,1839⟩,
  ⟨[25,15,14,11,7],0x1,0x1,1842⟩,
  ⟨[25,15,14,12,6],0x1,0x1,1847⟩]
def gateData281 : Array RowGate := #[
  ⟨[25,15,15,9,8],0x1,0x1,1871⟩,
  ⟨[25,16,11,10,10],0x1,0x1,1923⟩,
  ⟨[25,16,11,11,9],0x1,0x1,1926⟩,
  ⟨[25,16,12,10,9],0x1,0x1,1932⟩,
  ⟨[25,16,12,11,8],0x1,0x1,1935⟩,
  ⟨[25,16,12,12,7],0x1,0x1,1940⟩,
  ⟨[25,16,13,9,9],0x1,0x1,1947⟩,
  ⟨[25,16,13,10,8],0x1,0x1,1948⟩,
  ⟨[25,16,13,11,7],0x1,0x1,1951⟩,
  ⟨[25,16,13,12,6],0x1,0x1,1956⟩,
  ⟨[25,16,14,9,8],0x1,0x1,1971⟩,
  ⟨[25,17,10,10,10],0x1,0x1,2082⟩,
  ⟨[25,17,11,10,9],0x1,0x1,2086⟩,
  ⟨[25,17,11,11,8],0x1,0x1,2089⟩,
  ⟨[25,17,12,9,9],0x1,0x1,2094⟩,
  ⟨[25,17,12,10,8],0x1,0x1,2095⟩]
def gateData282 : Array RowGate := #[
  ⟨[25,17,12,11,7],0x1,0x1,2098⟩,
  ⟨[25,17,12,12,6],0x1,0x1,2103⟩,
  ⟨[25,17,13,9,8],0x1,0x1,2110⟩,
  ⟨[25,18,10,10,9],0x1,0x1,2244⟩,
  ⟨[25,18,11,9,9],0x1,0x1,2247⟩,
  ⟨[25,18,11,10,8],0x1,0x1,2248⟩,
  ⟨[25,18,11,11,7],0x1,0x1,2251⟩,
  ⟨[25,18,12,9,8],0x1,0x1,2256⟩,
  ⟨[25,19,10,9,9],0x1,0x1,2369⟩,
  ⟨[25,19,10,10,8],0x1,0x1,2370⟩,
  ⟨[25,19,11,9,8],0x1,0x1,2373⟩,
  ⟨[25,20,9,9,9],0x1,0x1,2448⟩,
  ⟨[25,20,10,9,8],0x1,0x1,2449⟩,
  ⟨[25,21,9,9,8],0x1,0x1,2499⟩,
  ⟨[26,12,12,11,11],0x1,0x1,1618⟩,
  ⟨[26,12,12,12,10],0x1,0x1,1623⟩]
def gateData283 : Array RowGate := #[
  ⟨[26,13,11,11,11],0x1,0x1,1642⟩,
  ⟨[26,13,12,11,10],0x1,0x1,1651⟩,
  ⟨[26,13,12,12,9],0x1,0x1,1656⟩,
  ⟨[26,13,13,10,10],0x1,0x1,1664⟩,
  ⟨[26,13,13,11,9],0x1,0x1,1667⟩,
  ⟨[26,13,13,12,8],0x1,0x1,1672⟩,
  ⟨[26,13,13,13,7],0x1,0x1,1678⟩,
  ⟨[26,14,11,11,10],0x1,0x1,1700⟩,
  ⟨[26,14,12,10,10],0x1,0x1,1706⟩,
  ⟨[26,14,12,11,9],0x1,0x1,1709⟩,
  ⟨[26,14,12,12,8],0x1,0x1,1714⟩,
  ⟨[26,14,13,10,9],0x1,0x1,1722⟩,
  ⟨[26,14,13,11,8],0x1,0x1,1725⟩,
  ⟨[26,14,13,12,7],0x1,0x1,1730⟩,
  ⟨[26,14,13,13,6],0x1,0x1,1736⟩,
  ⟨[26,14,14,9,9],0x1,0x1,1745⟩]
def gateData284 : Array RowGate := #[
  ⟨[26,14,14,10,8],0x1,0x1,1746⟩,
  ⟨[26,14,14,11,7],0x1,0x1,1749⟩,
  ⟨[26,14,14,12,6],0x1,0x1,1754⟩,
  ⟨[26,15,11,10,10],0x1,0x1,1789⟩,
  ⟨[26,15,11,11,9],0x1,0x1,1792⟩,
  ⟨[26,15,12,10,9],0x1,0x1,1798⟩,
  ⟨[26,15,12,11,8],0x1,0x1,1801⟩,
  ⟨[26,15,12,12,7],0x1,0x1,1806⟩,
  ⟨[26,15,13,9,9],0x1,0x1,1813⟩,
  ⟨[26,15,13,10,8],0x1,0x1,1814⟩,
  ⟨[26,15,13,11,7],0x1,0x1,1817⟩,
  ⟨[26,15,13,12,6],0x1,0x1,1822⟩,
  ⟨[26,15,14,9,8],0x1,0x1,1837⟩,
  ⟨[26,16,10,10,10],0x1,0x1,1918⟩,
  ⟨[26,16,11,10,9],0x1,0x1,1922⟩,
  ⟨[26,16,11,11,8],0x1,0x1,1925⟩]
def gateData285 : Array RowGate := #[
  ⟨[26,16,12,9,9],0x1,0x1,1930⟩,
  ⟨[26,16,12,10,8],0x1,0x1,1931⟩,
  ⟨[26,16,12,11,7],0x1,0x1,1934⟩,
  ⟨[26,16,12,12,6],0x1,0x1,1939⟩,
  ⟨[26,16,13,9,8],0x1,0x1,1946⟩,
  ⟨[26,17,10,10,9],0x1,0x1,2081⟩,
  ⟨[26,17,11,9,9],0x1,0x1,2084⟩,
  ⟨[26,17,11,10,8],0x1,0x1,2085⟩,
  ⟨[26,17,11,11,7],0x1,0x1,2088⟩,
  ⟨[26,17,12,9,8],0x1,0x1,2093⟩,
  ⟨[26,18,10,9,9],0x1,0x1,2242⟩,
  ⟨[26,18,10,10,8],0x1,0x1,2243⟩,
  ⟨[26,18,11,9,8],0x1,0x1,2246⟩,
  ⟨[26,19,9,9,9],0x1,0x1,2367⟩,
  ⟨[26,19,10,9,8],0x1,0x1,2368⟩,
  ⟨[26,20,9,9,8],0x1,0x1,2447⟩]
def gateData286 : Array RowGate := #[
  ⟨[27,12,11,11,11],0x1,0x1,1608⟩,
  ⟨[27,12,12,11,10],0x1,0x1,1617⟩,
  ⟨[27,12,12,12,9],0x1,0x1,1622⟩,
  ⟨[27,13,11,11,10],0x1,0x1,1641⟩,
  ⟨[27,13,12,10,10],0x1,0x1,1647⟩,
  ⟨[27,13,12,11,9],0x1,0x1,1650⟩,
  ⟨[27,13,12,12,8],0x1,0x1,1655⟩,
  ⟨[27,13,13,10,9],0x1,0x1,1663⟩,
  ⟨[27,13,13,11,8],0x1,0x1,1666⟩,
  ⟨[27,13,13,12,7],0x1,0x1,1671⟩,
  ⟨[27,13,13,13,6],0x1,0x1,1677⟩,
  ⟨[27,14,11,10,10],0x1,0x1,1696⟩,
  ⟨[27,14,11,11,9],0x1,0x1,1699⟩,
  ⟨[27,14,12,10,9],0x1,0x1,1705⟩,
  ⟨[27,14,12,11,8],0x1,0x1,1708⟩,
  ⟨[27,14,12,12,7],0x1,0x1,1713⟩]
def gateData287 : Array RowGate := #[
  ⟨[27,14,13,9,9],0x1,0x1,1720⟩,
  ⟨[27,14,13,10,8],0x1,0x1,1721⟩,
  ⟨[27,14,13,11,7],0x1,0x1,1724⟩,
  ⟨[27,14,13,12,6],0x1,0x1,1729⟩,
  ⟨[27,14,14,9,8],0x1,0x1,1744⟩,
  ⟨[27,15,10,10,10],0x1,0x1,1784⟩,
  ⟨[27,15,11,10,9],0x1,0x1,1788⟩,
  ⟨[27,15,11,11,8],0x1,0x1,1791⟩,
  ⟨[27,15,12,9,9],0x1,0x1,1796⟩,
  ⟨[27,15,12,10,8],0x1,0x1,1797⟩,
  ⟨[27,15,12,11,7],0x1,0x1,1800⟩,
  ⟨[27,15,12,12,6],0x1,0x1,1805⟩,
  ⟨[27,15,13,9,8],0x1,0x1,1812⟩,
  ⟨[27,16,10,10,9],0x1,0x1,1917⟩,
  ⟨[27,16,11,9,9],0x1,0x1,1920⟩,
  ⟨[27,16,11,10,8],0x1,0x1,1921⟩]
def gateData288 : Array RowGate := #[
  ⟨[27,16,11,11,7],0x1,0x1,1924⟩,
  ⟨[27,16,12,9,8],0x1,0x1,1929⟩,
  ⟨[27,17,10,9,9],0x1,0x1,2079⟩,
  ⟨[27,17,10,10,8],0x1,0x1,2080⟩,
  ⟨[27,17,11,9,8],0x1,0x1,2083⟩,
  ⟨[27,18,9,9,9],0x1,0x1,2240⟩,
  ⟨[27,18,10,9,8],0x1,0x1,2241⟩,
  ⟨[27,19,9,9,8],0x1,0x1,2366⟩,
  ⟨[28,11,11,11,11],0x1,0x1,1591⟩,
  ⟨[28,12,11,11,10],0x1,0x1,1607⟩,
  ⟨[28,12,12,10,10],0x1,0x1,1613⟩,
  ⟨[28,12,12,11,9],0x1,0x1,1616⟩,
  ⟨[28,12,12,12,8],0x1,0x1,1621⟩,
  ⟨[28,13,11,10,10],0x1,0x1,1637⟩,
  ⟨[28,13,11,11,9],0x1,0x1,1640⟩,
  ⟨[28,13,12,10,9],0x1,0x1,1646⟩]
def gateData289 : Array RowGate := #[
  ⟨[28,13,12,11,8],0x1,0x1,1649⟩,
  ⟨[28,13,12,12,7],0x1,0x1,1654⟩,
  ⟨[28,13,13,9,9],0x1,0x1,1661⟩,
  ⟨[28,13,13,10,8],0x1,0x1,1662⟩,
  ⟨[28,13,13,11,7],0x1,0x1,1665⟩,
  ⟨[28,13,13,12,6],0x1,0x1,1670⟩,
  ⟨[28,14,10,10,10],0x1,0x1,1691⟩,
  ⟨[28,14,11,10,9],0x1,0x1,1695⟩,
  ⟨[28,14,11,11,8],0x1,0x1,1698⟩,
  ⟨[28,14,12,9,9],0x1,0x1,1703⟩,
  ⟨[28,14,12,10,8],0x1,0x1,1704⟩,
  ⟨[28,14,12,11,7],0x1,0x1,1707⟩,
  ⟨[28,14,12,12,6],0x1,0x1,1712⟩,
  ⟨[28,14,13,9,8],0x1,0x1,1719⟩,
  ⟨[28,15,10,10,9],0x1,0x1,1783⟩,
  ⟨[28,15,11,9,9],0x1,0x1,1786⟩]
def gateData290 : Array RowGate := #[
  ⟨[28,15,11,10,8],0x1,0x1,1787⟩,
  ⟨[28,15,11,11,7],0x1,0x1,1790⟩,
  ⟨[28,15,12,9,8],0x1,0x1,1795⟩,
  ⟨[28,16,10,9,9],0x1,0x1,1915⟩,
  ⟨[28,16,10,10,8],0x1,0x1,1916⟩,
  ⟨[28,16,11,9,8],0x1,0x1,1919⟩,
  ⟨[28,17,9,9,9],0x1,0x1,2077⟩,
  ⟨[28,17,10,9,8],0x1,0x1,2078⟩,
  ⟨[28,18,9,9,8],0x1,0x1,2239⟩,
  ⟨[29,11,11,11,10],0x1,0x1,1590⟩,
  ⟨[29,12,11,10,10],0x1,0x1,1603⟩,
  ⟨[29,12,11,11,9],0x1,0x1,1606⟩,
  ⟨[29,12,12,10,9],0x1,0x1,1612⟩,
  ⟨[29,12,12,11,8],0x1,0x1,1615⟩,
  ⟨[29,12,12,12,7],0x1,0x1,1620⟩,
  ⟨[29,13,10,10,10],0x1,0x1,1632⟩]
def gateData291 : Array RowGate := #[
  ⟨[29,13,11,10,9],0x1,0x1,1636⟩,
  ⟨[29,13,11,11,8],0x1,0x1,1639⟩,
  ⟨[29,13,12,9,9],0x1,0x1,1644⟩,
  ⟨[29,13,12,10,8],0x1,0x1,1645⟩,
  ⟨[29,13,12,11,7],0x1,0x1,1648⟩,
  ⟨[29,13,12,12,6],0x1,0x1,1653⟩,
  ⟨[29,13,13,9,8],0x1,0x1,1660⟩,
  ⟨[29,14,10,10,9],0x1,0x1,1690⟩,
  ⟨[29,14,11,9,9],0x1,0x1,1693⟩,
  ⟨[29,14,11,10,8],0x1,0x1,1694⟩,
  ⟨[29,14,11,11,7],0x1,0x1,1697⟩,
  ⟨[29,14,12,9,8],0x1,0x1,1702⟩,
  ⟨[29,15,10,9,9],0x1,0x1,1781⟩,
  ⟨[29,15,10,10,8],0x1,0x1,1782⟩,
  ⟨[29,15,11,9,8],0x1,0x1,1785⟩,
  ⟨[29,16,9,9,9],0x1,0x1,1913⟩]
def gateData292 : Array RowGate := #[
  ⟨[29,16,10,9,8],0x1,0x1,1914⟩,
  ⟨[29,17,9,9,8],0x1,0x1,2076⟩,
  ⟨[30,11,11,10,10],0x1,0x1,1586⟩,
  ⟨[30,11,11,11,9],0x1,0x1,1589⟩,
  ⟨[30,12,10,10,10],0x1,0x1,1598⟩,
  ⟨[30,12,11,10,9],0x1,0x1,1602⟩,
  ⟨[30,12,11,11,8],0x1,0x1,1605⟩,
  ⟨[30,12,12,9,9],0x1,0x1,1610⟩,
  ⟨[30,12,12,10,8],0x1,0x1,1611⟩,
  ⟨[30,12,12,11,7],0x1,0x1,1614⟩,
  ⟨[30,12,12,12,6],0x1,0x1,1619⟩,
  ⟨[30,13,10,10,9],0x1,0x1,1631⟩,
  ⟨[30,13,11,9,9],0x1,0x1,1634⟩,
  ⟨[30,13,11,10,8],0x1,0x1,1635⟩,
  ⟨[30,13,11,11,7],0x1,0x1,1638⟩,
  ⟨[30,13,12,9,8],0x1,0x1,1643⟩]
def gateData293 : Array RowGate := #[
  ⟨[30,14,10,9,9],0x1,0x1,1688⟩,
  ⟨[30,14,10,10,8],0x1,0x1,1689⟩,
  ⟨[30,14,11,9,8],0x1,0x1,1692⟩,
  ⟨[30,15,9,9,9],0x1,0x1,1779⟩,
  ⟨[30,15,10,9,8],0x1,0x1,1780⟩,
  ⟨[30,16,9,9,8],0x1,0x1,1912⟩,
  ⟨[31,11,10,10,10],0x1,0x1,1581⟩,
  ⟨[31,11,11,10,9],0x1,0x1,1585⟩,
  ⟨[31,11,11,11,8],0x1,0x1,1588⟩,
  ⟨[31,12,10,10,9],0x1,0x1,1597⟩,
  ⟨[31,12,11,9,9],0x1,0x1,1600⟩,
  ⟨[31,12,11,10,8],0x1,0x1,1601⟩,
  ⟨[31,12,11,11,7],0x1,0x1,1604⟩,
  ⟨[31,12,12,9,8],0x1,0x1,1609⟩,
  ⟨[31,13,10,9,9],0x1,0x1,1629⟩,
  ⟨[31,13,10,10,8],0x1,0x1,1630⟩]
def gateData294 : Array RowGate := #[
  ⟨[31,13,11,9,8],0x1,0x1,1633⟩,
  ⟨[31,14,9,9,9],0x1,0x1,1686⟩,
  ⟨[31,14,10,9,8],0x1,0x1,1687⟩,
  ⟨[31,15,9,9,8],0x1,0x1,1778⟩,
  ⟨[32,10,10,10,10],0x1,0x1,1574⟩,
  ⟨[32,11,10,10,9],0x1,0x1,1580⟩,
  ⟨[32,11,11,9,9],0x1,0x1,1583⟩,
  ⟨[32,11,11,10,8],0x1,0x1,1584⟩,
  ⟨[32,11,11,11,7],0x1,0x1,1587⟩,
  ⟨[32,12,10,9,9],0x1,0x1,1595⟩,
  ⟨[32,12,10,10,8],0x1,0x1,1596⟩,
  ⟨[32,12,11,9,8],0x1,0x1,1599⟩,
  ⟨[32,13,9,9,9],0x1,0x1,1627⟩,
  ⟨[32,13,10,9,8],0x1,0x1,1628⟩,
  ⟨[32,14,9,9,8],0x1,0x1,1685⟩,
  ⟨[33,10,10,10,9],0x1,0x1,1573⟩]
def gateData295 : Array RowGate := #[
  ⟨[33,11,10,9,9],0x1,0x1,1578⟩,
  ⟨[33,11,10,10,8],0x1,0x1,1579⟩,
  ⟨[33,11,11,9,8],0x1,0x1,1582⟩,
  ⟨[33,12,9,9,9],0x1,0x1,1593⟩,
  ⟨[33,12,10,9,8],0x1,0x1,1594⟩,
  ⟨[33,13,9,9,8],0x1,0x1,1626⟩,
  ⟨[34,10,10,9,9],0x1,0x1,1571⟩,
  ⟨[34,10,10,10,8],0x1,0x1,1572⟩,
  ⟨[34,11,9,9,9],0x1,0x1,1576⟩,
  ⟨[34,11,10,9,8],0x1,0x1,1577⟩,
  ⟨[34,12,9,9,8],0x1,0x1,1592⟩,
  ⟨[35,10,9,9,9],0x1,0x1,1569⟩,
  ⟨[35,10,10,9,8],0x1,0x1,1570⟩,
  ⟨[35,11,9,9,8],0x1,0x1,1575⟩,
  ⟨[36,9,9,9,9],0x1,0x1,1567⟩,
  ⟨[36,10,9,9,8],0x1,0x1,1568⟩]
def gateData296 : Array RowGate := #[
  ⟨[37,9,9,9,8],0x1,0x1,1566⟩,
  ⟨[9,9,9,9,9,8],0x2,0x201,3390⟩,
  ⟨[9,9,9,9,9,9],0x2,0x201,3391⟩,
  ⟨[10,9,9,9,9,8],0x1,0x1,3390⟩,
  ⟨[10,9,9,9,9,9],0x1,0x1,3391⟩,
  ⟨[10,10,9,9,9,8],0x1,0x1,3392⟩,
  ⟨[10,10,9,9,9,9],0x1,0x1,3393⟩,
  ⟨[10,10,10,9,9,8],0x1,0x1,3394⟩,
  ⟨[10,10,10,9,9,9],0x1,0x1,3395⟩,
  ⟨[10,10,10,10,9,8],0x1,0x1,3396⟩,
  ⟨[10,10,10,10,9,9],0x1,0x1,3397⟩,
  ⟨[10,10,10,10,10,8],0x1,0x1,3398⟩,
  ⟨[10,10,10,10,10,9],0x1,0x1,3399⟩,
  ⟨[10,10,10,10,10,10],0x1,0x1,3400⟩,
  ⟨[11,9,9,9,9,8],0x1,0x1,3390⟩,
  ⟨[11,9,9,9,9,9],0x1,0x1,3391⟩]
def gateData297 : Array RowGate := #[
  ⟨[11,10,9,9,9,8],0x1,0x1,3392⟩,
  ⟨[11,10,9,9,9,9],0x1,0x1,3393⟩,
  ⟨[11,10,10,9,9,8],0x1,0x1,3394⟩,
  ⟨[11,10,10,9,9,9],0x1,0x1,3395⟩,
  ⟨[11,10,10,10,9,8],0x1,0x1,3396⟩,
  ⟨[11,10,10,10,9,9],0x1,0x1,3397⟩,
  ⟨[11,10,10,10,10,8],0x1,0x1,3398⟩,
  ⟨[11,10,10,10,10,9],0x1,0x1,3399⟩,
  ⟨[11,10,10,10,10,10],0x1,0x1,3400⟩,
  ⟨[11,11,9,9,9,8],0x1,0x1,3401⟩,
  ⟨[11,11,9,9,9,9],0x1,0x1,3402⟩,
  ⟨[11,11,10,9,9,8],0x1,0x1,3403⟩,
  ⟨[11,11,10,9,9,9],0x1,0x1,3404⟩,
  ⟨[11,11,10,10,9,8],0x1,0x1,3405⟩,
  ⟨[11,11,10,10,9,9],0x1,0x1,3406⟩,
  ⟨[11,11,10,10,10,8],0x1,0x1,3407⟩]
def gateData298 : Array RowGate := #[
  ⟨[11,11,10,10,10,9],0x1,0x1,3408⟩,
  ⟨[11,11,11,9,9,8],0x1,0x1,3410⟩,
  ⟨[11,11,11,9,9,9],0x1,0x1,3411⟩,
  ⟨[11,11,11,10,9,8],0x1,0x1,3412⟩,
  ⟨[11,11,11,10,9,9],0x1,0x1,3413⟩,
  ⟨[11,11,11,10,10,8],0x1,0x1,3414⟩,
  ⟨[11,11,11,11,9,8],0x1,0x1,3417⟩,
  ⟨[12,9,9,9,9,8],0x1,0x1,3390⟩,
  ⟨[12,9,9,9,9,9],0x1,0x1,3391⟩,
  ⟨[12,10,9,9,9,8],0x1,0x1,3392⟩,
  ⟨[12,10,9,9,9,9],0x1,0x1,3393⟩,
  ⟨[12,10,10,9,9,8],0x1,0x1,3394⟩,
  ⟨[12,10,10,9,9,9],0x1,0x1,3395⟩,
  ⟨[12,10,10,10,9,8],0x1,0x1,3396⟩,
  ⟨[12,10,10,10,9,9],0x1,0x1,3397⟩,
  ⟨[12,10,10,10,10,8],0x1,0x1,3398⟩]
def gateData299 : Array RowGate := #[
  ⟨[12,11,9,9,9,8],0x1,0x1,3401⟩,
  ⟨[12,11,9,9,9,9],0x1,0x1,3402⟩,
  ⟨[12,11,10,9,9,8],0x1,0x1,3403⟩,
  ⟨[12,11,10,9,9,9],0x1,0x1,3404⟩,
  ⟨[12,11,10,10,9,8],0x1,0x1,3405⟩,
  ⟨[12,11,11,9,9,8],0x1,0x1,3410⟩,
  ⟨[12,12,9,9,9,8],0x1,0x1,3427⟩,
  ⟨[12,12,9,9,9,9],0x1,0x1,3428⟩,
  ⟨[12,12,10,9,9,8],0x1,0x1,3429⟩,
  ⟨[12,12,12,12,12,12],0x1,0x1,3486⟩,
  ⟨[13,9,9,9,9,8],0x1,0x1,3390⟩,
  ⟨[13,9,9,9,9,9],0x1,0x1,3391⟩,
  ⟨[13,10,9,9,9,8],0x1,0x1,3392⟩,
  ⟨[13,10,9,9,9,9],0x1,0x1,3393⟩,
  ⟨[13,10,10,9,9,8],0x1,0x1,3394⟩,
  ⟨[13,11,9,9,9,8],0x1,0x1,3401⟩]
def gateData300 : Array RowGate := #[
  ⟨[13,12,12,12,12,11],0x1,0x1,3485⟩,
  ⟨[13,13,12,12,11,11],0x1,0x1,3539⟩,
  ⟨[13,13,12,12,12,10],0x1,0x1,3544⟩,
  ⟨[13,13,13,11,11,11],0x1,0x1,3561⟩,
  ⟨[13,13,13,12,11,10],0x1,0x1,3570⟩,
  ⟨[13,13,13,12,12,9],0x1,0x1,3574⟩,
  ⟨[13,13,13,13,10,10],0x1,0x1,3579⟩,
  ⟨[13,13,13,13,11,9],0x1,0x1,3582⟩,
  ⟨[13,13,13,13,12,8],0x1,0x1,3585⟩,
  ⟨[13,13,13,13,13,7],0x1,0x1,3587⟩,
  ⟨[14,9,9,9,9,8],0x1,0x1,3390⟩,
  ⟨[14,12,12,12,11,11],0x1,0x1,3479⟩,
  ⟨[14,12,12,12,12,10],0x1,0x1,3484⟩,
  ⟨[14,13,12,11,11,11],0x1,0x1,3529⟩,
  ⟨[14,13,12,12,11,10],0x1,0x1,3538⟩,
  ⟨[14,13,12,12,12,9],0x1,0x1,3543⟩]
def gateData301 : Array RowGate := #[
  ⟨[14,13,13,11,11,10],0x1,0x1,3560⟩,
  ⟨[14,13,13,12,10,10],0x1,0x1,3566⟩,
  ⟨[14,13,13,12,11,9],0x1,0x1,3569⟩,
  ⟨[14,13,13,12,12,8],0x1,0x1,3573⟩,
  ⟨[14,13,13,13,10,9],0x1,0x1,3578⟩,
  ⟨[14,13,13,13,11,8],0x1,0x1,3581⟩,
  ⟨[14,13,13,13,12,7],0x1,0x1,3584⟩,
  ⟨[14,13,13,13,13,6],0x1,0x1,3586⟩,
  ⟨[14,14,11,11,11,11],0x1,0x1,3613⟩,
  ⟨[14,14,12,11,11,10],0x1,0x1,3629⟩,
  ⟨[14,14,12,12,10,10],0x1,0x1,3634⟩,
  ⟨[14,14,12,12,11,9],0x1,0x1,3637⟩,
  ⟨[14,14,12,12,12,8],0x1,0x1,3640⟩,
  ⟨[14,14,13,11,10,10],0x1,0x1,3652⟩,
  ⟨[14,14,13,11,11,9],0x1,0x1,3655⟩,
  ⟨[14,14,13,12,10,9],0x1,0x1,3659⟩]
def gateData302 : Array RowGate := #[
  ⟨[14,14,13,12,11,8],0x1,0x1,3661⟩,
  ⟨[14,14,13,12,12,7],0x1,0x1,3663⟩,
  ⟨[14,14,13,13,9,9],0x1,0x1,3665⟩,
  ⟨[14,14,13,13,10,8],0x1,0x1,3666⟩,
  ⟨[14,14,13,13,11,7],0x1,0x1,3667⟩,
  ⟨[14,14,13,13,12,6],0x1,0x1,3668⟩,
  ⟨[14,14,14,10,10,10],0x1,0x1,3675⟩,
  ⟨[14,14,14,11,10,9],0x1,0x1,3679⟩,
  ⟨[14,14,14,11,11,8],0x1,0x1,3681⟩,
  ⟨[14,14,14,12,9,9],0x1,0x1,3683⟩,
  ⟨[14,14,14,12,10,8],0x1,0x1,3684⟩,
  ⟨[14,14,14,12,11,7],0x1,0x1,3685⟩,
  ⟨[14,14,14,12,12,6],0x1,0x1,3686⟩,
  ⟨[14,14,14,13,9,8],0x1,0x1,3687⟩,
  ⟨[15,12,12,11,11,11],0x1,0x1,3469⟩,
  ⟨[15,12,12,12,11,10],0x1,0x1,3478⟩]
def gateData303 : Array RowGate := #[
  ⟨[15,12,12,12,12,9],0x1,0x1,3483⟩,
  ⟨[15,13,11,11,11,11],0x1,0x1,3512⟩,
  ⟨[15,13,12,11,11,10],0x1,0x1,3528⟩,
  ⟨[15,13,12,12,10,10],0x1,0x1,3534⟩,
  ⟨[15,13,12,12,11,9],0x1,0x1,3537⟩,
  ⟨[15,13,12,12,12,8],0x1,0x1,3542⟩,
  ⟨[15,13,13,11,10,10],0x1,0x1,3556⟩,
  ⟨[15,13,13,11,11,9],0x1,0x1,3559⟩,
  ⟨[15,13,13,12,10,9],0x1,0x1,3565⟩,
  ⟨[15,13,13,12,11,8],0x1,0x1,3568⟩,
  ⟨[15,13,13,12,12,7],0x1,0x1,3572⟩,
  ⟨[15,13,13,13,9,9],0x1,0x1,3576⟩,
  ⟨[15,13,13,13,10,8],0x1,0x1,3577⟩,
  ⟨[15,13,13,13,11,7],0x1,0x1,3580⟩,
  ⟨[15,13,13,13,12,6],0x1,0x1,3583⟩,
  ⟨[15,14,11,11,11,10],0x1,0x1,3612⟩]
def gateData304 : Array RowGate := #[
  ⟨[15,14,12,11,10,10],0x1,0x1,3625⟩,
  ⟨[15,14,12,11,11,9],0x1,0x1,3628⟩,
  ⟨[15,14,12,12,10,9],0x1,0x1,3633⟩,
  ⟨[15,14,12,12,11,8],0x1,0x1,3636⟩,
  ⟨[15,14,12,12,12,7],0x1,0x1,3639⟩,
  ⟨[15,14,13,10,10,10],0x1,0x1,3647⟩,
  ⟨[15,14,13,11,10,9],0x1,0x1,3651⟩,
  ⟨[15,14,13,11,11,8],0x1,0x1,3654⟩,
  ⟨[15,14,13,12,9,9],0x1,0x1,3657⟩,
  ⟨[15,14,13,12,10,8],0x1,0x1,3658⟩,
  ⟨[15,14,13,12,11,7],0x1,0x1,3660⟩,
  ⟨[15,14,13,12,12,6],0x1,0x1,3662⟩,
  ⟨[15,14,13,13,9,8],0x1,0x1,3664⟩,
  ⟨[15,14,14,10,10,9],0x1,0x1,3674⟩,
  ⟨[15,14,14,11,9,9],0x1,0x1,3677⟩,
  ⟨[15,14,14,11,10,8],0x1,0x1,3678⟩]
def gateData305 : Array RowGate := #[
  ⟨[15,14,14,11,11,7],0x1,0x1,3680⟩,
  ⟨[15,14,14,12,9,8],0x1,0x1,3682⟩,
  ⟨[15,15,11,11,10,10],0x1,0x1,3708⟩,
  ⟨[15,15,11,11,11,9],0x1,0x1,3711⟩,
  ⟨[15,15,12,10,10,10],0x1,0x1,3718⟩,
  ⟨[15,15,12,11,10,9],0x1,0x1,3722⟩,
  ⟨[15,15,12,11,11,8],0x1,0x1,3724⟩,
  ⟨[15,15,12,12,9,9],0x1,0x1,3726⟩,
  ⟨[15,15,12,12,10,8],0x1,0x1,3727⟩,
  ⟨[15,15,12,12,11,7],0x1,0x1,3728⟩,
  ⟨[15,15,12,12,12,6],0x1,0x1,3729⟩,
  ⟨[15,15,13,10,10,9],0x1,0x1,3735⟩,
  ⟨[15,15,13,11,9,9],0x1,0x1,3737⟩,
  ⟨[15,15,13,11,10,8],0x1,0x1,3738⟩,
  ⟨[15,15,13,11,11,7],0x1,0x1,3739⟩,
  ⟨[15,15,13,12,9,8],0x1,0x1,3740⟩]
def gateData306 : Array RowGate := #[
  ⟨[15,15,14,10,9,9],0x1,0x1,3744⟩,
  ⟨[15,15,14,10,10,8],0x1,0x1,3745⟩,
  ⟨[15,15,14,11,9,8],0x1,0x1,3746⟩,
  ⟨[15,15,15,9,9,9],0x1,0x1,3748⟩,
  ⟨[15,15,15,10,9,8],0x1,0x1,3749⟩,
  ⟨[16,12,11,11,11,11],0x1,0x1,3452⟩,
  ⟨[16,12,12,11,11,10],0x1,0x1,3468⟩,
  ⟨[16,12,12,12,10,10],0x1,0x1,3474⟩,
  ⟨[16,12,12,12,11,9],0x1,0x1,3477⟩,
  ⟨[16,12,12,12,12,8],0x1,0x1,3482⟩,
  ⟨[16,13,11,11,11,10],0x1,0x1,3511⟩,
  ⟨[16,13,12,11,10,10],0x1,0x1,3524⟩,
  ⟨[16,13,12,11,11,9],0x1,0x1,3527⟩,
  ⟨[16,13,12,12,10,9],0x1,0x1,3533⟩,
  ⟨[16,13,12,12,11,8],0x1,0x1,3536⟩,
  ⟨[16,13,12,12,12,7],0x1,0x1,3541⟩]
def gateData307 : Array RowGate := #[
  ⟨[16,13,13,10,10,10],0x1,0x1,3551⟩,
  ⟨[16,13,13,11,10,9],0x1,0x1,3555⟩,
  ⟨[16,13,13,11,11,8],0x1,0x1,3558⟩,
  ⟨[16,13,13,12,9,9],0x1,0x1,3563⟩,
  ⟨[16,13,13,12,10,8],0x1,0x1,3564⟩,
  ⟨[16,13,13,12,11,7],0x1,0x1,3567⟩,
  ⟨[16,13,13,12,12,6],0x1,0x1,3571⟩,
  ⟨[16,13,13,13,9,8],0x1,0x1,3575⟩,
  ⟨[16,14,11,11,10,10],0x1,0x1,3608⟩,
  ⟨[16,14,11,11,11,9],0x1,0x1,3611⟩,
  ⟨[16,14,12,10,10,10],0x1,0x1,3620⟩,
  ⟨[16,14,12,11,10,9],0x1,0x1,3624⟩,
  ⟨[16,14,12,11,11,8],0x1,0x1,3627⟩,
  ⟨[16,14,12,12,9,9],0x1,0x1,3631⟩,
  ⟨[16,14,12,12,10,8],0x1,0x1,3632⟩,
  ⟨[16,14,12,12,11,7],0x1,0x1,3635⟩]
def gateData308 : Array RowGate := #[
  ⟨[16,14,12,12,12,6],0x1,0x1,3638⟩,
  ⟨[16,14,13,10,10,9],0x1,0x1,3646⟩,
  ⟨[16,14,13,11,9,9],0x1,0x1,3649⟩,
  ⟨[16,14,13,11,10,8],0x1,0x1,3650⟩,
  ⟨[16,14,13,11,11,7],0x1,0x1,3653⟩,
  ⟨[16,14,13,12,9,8],0x1,0x1,3656⟩,
  ⟨[16,14,14,10,9,9],0x1,0x1,3672⟩,
  ⟨[16,14,14,10,10,8],0x1,0x1,3673⟩,
  ⟨[16,14,14,11,9,8],0x1,0x1,3676⟩,
  ⟨[16,15,11,10,10,10],0x1,0x1,3703⟩,
  ⟨[16,15,11,11,10,9],0x1,0x1,3707⟩,
  ⟨[16,15,11,11,11,8],0x1,0x1,3710⟩,
  ⟨[16,15,12,10,10,9],0x1,0x1,3717⟩,
  ⟨[16,15,12,11,9,9],0x1,0x1,3720⟩,
  ⟨[16,15,12,11,10,8],0x1,0x1,3721⟩,
  ⟨[16,15,12,11,11,7],0x1,0x1,3723⟩]
def gateData309 : Array RowGate := #[
  ⟨[16,15,12,12,9,8],0x1,0x1,3725⟩,
  ⟨[16,15,13,10,9,9],0x1,0x1,3733⟩,
  ⟨[16,15,13,10,10,8],0x1,0x1,3734⟩,
  ⟨[16,15,13,11,9,8],0x1,0x1,3736⟩,
  ⟨[16,15,14,9,9,9],0x1,0x1,3742⟩,
  ⟨[16,15,14,10,9,8],0x1,0x1,3743⟩,
  ⟨[16,15,15,9,9,8],0x1,0x1,3747⟩,
  ⟨[16,16,10,10,10,10],0x1,0x1,3761⟩,
  ⟨[16,16,11,10,10,9],0x1,0x1,3767⟩,
  ⟨[16,16,11,11,9,9],0x1,0x1,3769⟩,
  ⟨[16,16,11,11,10,8],0x1,0x1,3770⟩,
  ⟨[16,16,11,11,11,7],0x1,0x1,3771⟩,
  ⟨[16,16,12,10,9,9],0x1,0x1,3775⟩,
  ⟨[16,16,12,10,10,8],0x1,0x1,3776⟩,
  ⟨[16,16,12,11,9,8],0x1,0x1,3777⟩,
  ⟨[16,16,13,9,9,9],0x1,0x1,3779⟩]
def gateData310 : Array RowGate := #[
  ⟨[16,16,13,10,9,8],0x1,0x1,3780⟩,
  ⟨[16,16,14,9,9,8],0x1,0x1,3781⟩,
  ⟨[17,11,11,11,11,11],0x1,0x1,3426⟩,
  ⟨[17,12,11,11,11,10],0x1,0x1,3451⟩,
  ⟨[17,12,12,11,10,10],0x1,0x1,3464⟩,
  ⟨[17,12,12,11,11,9],0x1,0x1,3467⟩,
  ⟨[17,12,12,12,10,9],0x1,0x1,3473⟩,
  ⟨[17,12,12,12,11,8],0x1,0x1,3476⟩,
  ⟨[17,12,12,12,12,7],0x1,0x1,3481⟩,
  ⟨[17,13,11,11,10,10],0x1,0x1,3507⟩,
  ⟨[17,13,11,11,11,9],0x1,0x1,3510⟩,
  ⟨[17,13,12,10,10,10],0x1,0x1,3519⟩,
  ⟨[17,13,12,11,10,9],0x1,0x1,3523⟩,
  ⟨[17,13,12,11,11,8],0x1,0x1,3526⟩,
  ⟨[17,13,12,12,9,9],0x1,0x1,3531⟩,
  ⟨[17,13,12,12,10,8],0x1,0x1,3532⟩]
def gateData311 : Array RowGate := #[
  ⟨[17,13,12,12,11,7],0x1,0x1,3535⟩,
  ⟨[17,13,12,12,12,6],0x1,0x1,3540⟩,
  ⟨[17,13,13,10,10,9],0x1,0x1,3550⟩,
  ⟨[17,13,13,11,9,9],0x1,0x1,3553⟩,
  ⟨[17,13,13,11,10,8],0x1,0x1,3554⟩,
  ⟨[17,13,13,11,11,7],0x1,0x1,3557⟩,
  ⟨[17,13,13,12,9,8],0x1,0x1,3562⟩,
  ⟨[17,14,11,10,10,10],0x1,0x1,3603⟩,
  ⟨[17,14,11,11,10,9],0x1,0x1,3607⟩,
  ⟨[17,14,11,11,11,8],0x1,0x1,3610⟩,
  ⟨[17,14,12,10,10,9],0x1,0x1,3619⟩,
  ⟨[17,14,12,11,9,9],0x1,0x1,3622⟩,
  ⟨[17,14,12,11,10,8],0x1,0x1,3623⟩,
  ⟨[17,14,12,11,11,7],0x1,0x1,3626⟩,
  ⟨[17,14,12,12,9,8],0x1,0x1,3630⟩,
  ⟨[17,14,13,10,9,9],0x1,0x1,3644⟩]
def gateData312 : Array RowGate := #[
  ⟨[17,14,13,10,10,8],0x1,0x1,3645⟩,
  ⟨[17,14,13,11,9,8],0x1,0x1,3648⟩,
  ⟨[17,14,14,9,9,9],0x1,0x1,3670⟩,
  ⟨[17,14,14,10,9,8],0x1,0x1,3671⟩,
  ⟨[17,15,10,10,10,10],0x1,0x1,3696⟩,
  ⟨[17,15,11,10,10,9],0x1,0x1,3702⟩,
  ⟨[17,15,11,11,9,9],0x1,0x1,3705⟩,
  ⟨[17,15,11,11,10,8],0x1,0x1,3706⟩,
  ⟨[17,15,11,11,11,7],0x1,0x1,3709⟩,
  ⟨[17,15,12,10,9,9],0x1,0x1,3715⟩,
  ⟨[17,15,12,10,10,8],0x1,0x1,3716⟩,
  ⟨[17,15,12,11,9,8],0x1,0x1,3719⟩,
  ⟨[17,15,13,9,9,9],0x1,0x1,3731⟩,
  ⟨[17,15,13,10,9,8],0x1,0x1,3732⟩,
  ⟨[17,15,14,9,9,8],0x1,0x1,3741⟩,
  ⟨[17,16,10,10,10,9],0x1,0x1,3760⟩]
def gateData313 : Array RowGate := #[
  ⟨[17,16,11,10,9,9],0x1,0x1,3765⟩,
  ⟨[17,16,11,10,10,8],0x1,0x1,3766⟩,
  ⟨[17,16,11,11,9,8],0x1,0x1,3768⟩,
  ⟨[17,16,12,9,9,9],0x1,0x1,3773⟩,
  ⟨[17,16,12,10,9,8],0x1,0x1,3774⟩,
  ⟨[17,16,13,9,9,8],0x1,0x1,3778⟩,
  ⟨[17,17,10,10,9,9],0x1,0x1,3802⟩,
  ⟨[17,17,10,10,10,8],0x1,0x1,3803⟩,
  ⟨[17,17,11,9,9,9],0x1,0x1,3805⟩,
  ⟨[17,17,11,10,9,8],0x1,0x1,3806⟩,
  ⟨[17,17,12,9,9,8],0x1,0x1,3807⟩,
  ⟨[18,11,11,11,11,10],0x1,0x1,3425⟩,
  ⟨[18,12,11,11,10,10],0x1,0x1,3447⟩,
  ⟨[18,12,11,11,11,9],0x1,0x1,3450⟩,
  ⟨[18,12,12,10,10,10],0x1,0x1,3459⟩,
  ⟨[18,12,12,11,10,9],0x1,0x1,3463⟩]
def gateData314 : Array RowGate := #[
  ⟨[18,12,12,11,11,8],0x1,0x1,3466⟩,
  ⟨[18,12,12,12,9,9],0x1,0x1,3471⟩,
  ⟨[18,12,12,12,10,8],0x1,0x1,3472⟩,
  ⟨[18,12,12,12,11,7],0x1,0x1,3475⟩,
  ⟨[18,12,12,12,12,6],0x1,0x1,3480⟩,
  ⟨[18,13,11,10,10,10],0x1,0x1,3502⟩,
  ⟨[18,13,11,11,10,9],0x1,0x1,3506⟩,
  ⟨[18,13,11,11,11,8],0x1,0x1,3509⟩,
  ⟨[18,13,12,10,10,9],0x1,0x1,3518⟩,
  ⟨[18,13,12,11,9,9],0x1,0x1,3521⟩,
  ⟨[18,13,12,11,10,8],0x1,0x1,3522⟩,
  ⟨[18,13,12,11,11,7],0x1,0x1,3525⟩,
  ⟨[18,13,12,12,9,8],0x1,0x1,3530⟩,
  ⟨[18,13,13,10,9,9],0x1,0x1,3548⟩,
  ⟨[18,13,13,10,10,8],0x1,0x1,3549⟩,
  ⟨[18,13,13,11,9,8],0x1,0x1,3552⟩]
def gateData315 : Array RowGate := #[
  ⟨[18,14,10,10,10,10],0x1,0x1,3596⟩,
  ⟨[18,14,11,10,10,9],0x1,0x1,3602⟩,
  ⟨[18,14,11,11,9,9],0x1,0x1,3605⟩,
  ⟨[18,14,11,11,10,8],0x1,0x1,3606⟩,
  ⟨[18,14,11,11,11,7],0x1,0x1,3609⟩,
  ⟨[18,14,12,10,9,9],0x1,0x1,3617⟩,
  ⟨[18,14,12,10,10,8],0x1,0x1,3618⟩,
  ⟨[18,14,12,11,9,8],0x1,0x1,3621⟩,
  ⟨[18,14,13,9,9,9],0x1,0x1,3642⟩,
  ⟨[18,14,13,10,9,8],0x1,0x1,3643⟩,
  ⟨[18,14,14,9,9,8],0x1,0x1,3669⟩,
  ⟨[18,15,10,10,10,9],0x1,0x1,3695⟩,
  ⟨[18,15,11,10,9,9],0x1,0x1,3700⟩,
  ⟨[18,15,11,10,10,8],0x1,0x1,3701⟩,
  ⟨[18,15,11,11,9,8],0x1,0x1,3704⟩,
  ⟨[18,15,12,9,9,9],0x1,0x1,3713⟩]
def gateData316 : Array RowGate := #[
  ⟨[18,15,12,10,9,8],0x1,0x1,3714⟩,
  ⟨[18,15,13,9,9,8],0x1,0x1,3730⟩,
  ⟨[18,16,10,10,9,9],0x1,0x1,3758⟩,
  ⟨[18,16,10,10,10,8],0x1,0x1,3759⟩,
  ⟨[18,16,11,9,9,9],0x1,0x1,3763⟩,
  ⟨[18,16,11,10,9,8],0x1,0x1,3764⟩,
  ⟨[18,16,12,9,9,8],0x1,0x1,3772⟩,
  ⟨[18,17,10,9,9,9],0x1,0x1,3800⟩,
  ⟨[18,17,10,10,9,8],0x1,0x1,3801⟩,
  ⟨[18,17,11,9,9,8],0x1,0x1,3804⟩,
  ⟨[18,18,9,9,9,9],0x1,0x1,3847⟩,
  ⟨[18,18,10,9,9,8],0x1,0x1,3848⟩,
  ⟨[19,11,11,11,10,10],0x1,0x1,3421⟩,
  ⟨[19,11,11,11,11,9],0x1,0x1,3424⟩,
  ⟨[19,12,11,10,10,10],0x1,0x1,3442⟩,
  ⟨[19,12,11,11,10,9],0x1,0x1,3446⟩]
def gateData317 : Array RowGate := #[
  ⟨[19,12,11,11,11,8],0x1,0x1,3449⟩,
  ⟨[19,12,12,10,10,9],0x1,0x1,3458⟩,
  ⟨[19,12,12,11,9,9],0x1,0x1,3461⟩,
  ⟨[19,12,12,11,10,8],0x1,0x1,3462⟩,
  ⟨[19,12,12,11,11,7],0x1,0x1,3465⟩,
  ⟨[19,12,12,12,9,8],0x1,0x1,3470⟩,
  ⟨[19,13,10,10,10,10],0x1,0x1,3495⟩,
  ⟨[19,13,11,10,10,9],0x1,0x1,3501⟩,
  ⟨[19,13,11,11,9,9],0x1,0x1,3504⟩,
  ⟨[19,13,11,11,10,8],0x1,0x1,3505⟩,
  ⟨[19,13,11,11,11,7],0x1,0x1,3508⟩,
  ⟨[19,13,12,10,9,9],0x1,0x1,3516⟩,
  ⟨[19,13,12,10,10,8],0x1,0x1,3517⟩,
  ⟨[19,13,12,11,9,8],0x1,0x1,3520⟩,
  ⟨[19,13,13,9,9,9],0x1,0x1,3546⟩,
  ⟨[19,13,13,10,9,8],0x1,0x1,3547⟩]
def gateData318 : Array RowGate := #[
  ⟨[19,14,10,10,10,9],0x1,0x1,3595⟩,
  ⟨[19,14,11,10,9,9],0x1,0x1,3600⟩,
  ⟨[19,14,11,10,10,8],0x1,0x1,3601⟩,
  ⟨[19,14,11,11,9,8],0x1,0x1,3604⟩,
  ⟨[19,14,12,9,9,9],0x1,0x1,3615⟩,
  ⟨[19,14,12,10,9,8],0x1,0x1,3616⟩,
  ⟨[19,14,13,9,9,8],0x1,0x1,3641⟩,
  ⟨[19,15,10,10,9,9],0x1,0x1,3693⟩,
  ⟨[19,15,10,10,10,8],0x1,0x1,3694⟩,
  ⟨[19,15,11,9,9,9],0x1,0x1,3698⟩,
  ⟨[19,15,11,10,9,8],0x1,0x1,3699⟩,
  ⟨[19,15,12,9,9,8],0x1,0x1,3712⟩,
  ⟨[19,16,10,9,9,9],0x1,0x1,3756⟩,
  ⟨[19,16,10,10,9,8],0x1,0x1,3757⟩,
  ⟨[19,16,11,9,9,8],0x1,0x1,3762⟩,
  ⟨[19,17,9,9,9,9],0x1,0x1,3798⟩]
def gateData319 : Array RowGate := #[
  ⟨[19,17,10,9,9,8],0x1,0x1,3799⟩,
  ⟨[19,18,9,9,9,8],0x1,0x1,3846⟩,
  ⟨[20,11,11,10,10,10],0x1,0x1,3416⟩,
  ⟨[20,11,11,11,10,9],0x1,0x1,3420⟩,
  ⟨[20,11,11,11,11,8],0x1,0x1,3423⟩,
  ⟨[20,12,10,10,10,10],0x1,0x1,3435⟩,
  ⟨[20,12,11,10,10,9],0x1,0x1,3441⟩,
  ⟨[20,12,11,11,9,9],0x1,0x1,3444⟩,
  ⟨[20,12,11,11,10,8],0x1,0x1,3445⟩,
  ⟨[20,12,11,11,11,7],0x1,0x1,3448⟩,
  ⟨[20,12,12,10,9,9],0x1,0x1,3456⟩,
  ⟨[20,12,12,10,10,8],0x1,0x1,3457⟩,
  ⟨[20,12,12,11,9,8],0x1,0x1,3460⟩,
  ⟨[20,13,10,10,10,9],0x1,0x1,3494⟩,
  ⟨[20,13,11,10,9,9],0x1,0x1,3499⟩,
  ⟨[20,13,11,10,10,8],0x1,0x1,3500⟩]
def gateData320 : Array RowGate := #[
  ⟨[20,13,11,11,9,8],0x1,0x1,3503⟩,
  ⟨[20,13,12,9,9,9],0x1,0x1,3514⟩,
  ⟨[20,13,12,10,9,8],0x1,0x1,3515⟩,
  ⟨[20,13,13,9,9,8],0x1,0x1,3545⟩,
  ⟨[20,14,10,10,9,9],0x1,0x1,3593⟩,
  ⟨[20,14,10,10,10,8],0x1,0x1,3594⟩,
  ⟨[20,14,11,9,9,9],0x1,0x1,3598⟩,
  ⟨[20,14,11,10,9,8],0x1,0x1,3599⟩,
  ⟨[20,14,12,9,9,8],0x1,0x1,3614⟩,
  ⟨[20,15,10,9,9,9],0x1,0x1,3691⟩,
  ⟨[20,15,10,10,9,8],0x1,0x1,3692⟩,
  ⟨[20,15,11,9,9,8],0x1,0x1,3697⟩,
  ⟨[20,16,9,9,9,9],0x1,0x1,3754⟩,
  ⟨[20,16,10,9,9,8],0x1,0x1,3755⟩,
  ⟨[20,17,9,9,9,8],0x1,0x1,3797⟩,
  ⟨[21,11,10,10,10,10],0x1,0x1,3409⟩]
def gateData321 : Array RowGate := #[
  ⟨[21,11,11,10,10,9],0x1,0x1,3415⟩,
  ⟨[21,11,11,11,9,9],0x1,0x1,3418⟩,
  ⟨[21,11,11,11,10,8],0x1,0x1,3419⟩,
  ⟨[21,11,11,11,11,7],0x1,0x1,3422⟩,
  ⟨[21,12,10,10,10,9],0x1,0x1,3434⟩,
  ⟨[21,12,11,10,9,9],0x1,0x1,3439⟩,
  ⟨[21,12,11,10,10,8],0x1,0x1,3440⟩,
  ⟨[21,12,11,11,9,8],0x1,0x1,3443⟩,
  ⟨[21,12,12,9,9,9],0x1,0x1,3454⟩,
  ⟨[21,12,12,10,9,8],0x1,0x1,3455⟩,
  ⟨[21,13,10,10,9,9],0x1,0x1,3492⟩,
  ⟨[21,13,10,10,10,8],0x1,0x1,3493⟩,
  ⟨[21,13,11,9,9,9],0x1,0x1,3497⟩,
  ⟨[21,13,11,10,9,8],0x1,0x1,3498⟩,
  ⟨[21,13,12,9,9,8],0x1,0x1,3513⟩,
  ⟨[21,14,10,9,9,9],0x1,0x1,3591⟩]
def gateData322 : Array RowGate := #[
  ⟨[21,14,10,10,9,8],0x1,0x1,3592⟩,
  ⟨[21,14,11,9,9,8],0x1,0x1,3597⟩,
  ⟨[21,15,9,9,9,9],0x1,0x1,3689⟩,
  ⟨[21,15,10,9,9,8],0x1,0x1,3690⟩,
  ⟨[21,16,9,9,9,8],0x1,0x1,3753⟩,
  ⟨[22,10,10,10,10,10],0x1,0x1,3400⟩,
  ⟨[22,11,10,10,10,9],0x1,0x1,3408⟩,
  ⟨[22,11,11,10,9,9],0x1,0x1,3413⟩,
  ⟨[22,11,11,10,10,8],0x1,0x1,3414⟩,
  ⟨[22,11,11,11,9,8],0x1,0x1,3417⟩,
  ⟨[22,12,10,10,9,9],0x1,0x1,3432⟩,
  ⟨[22,12,10,10,10,8],0x1,0x1,3433⟩,
  ⟨[22,12,11,9,9,9],0x1,0x1,3437⟩,
  ⟨[22,12,11,10,9,8],0x1,0x1,3438⟩,
  ⟨[22,12,12,9,9,8],0x1,0x1,3453⟩,
  ⟨[22,13,10,9,9,9],0x1,0x1,3490⟩]
def gateData323 : Array RowGate := #[
  ⟨[22,13,10,10,9,8],0x1,0x1,3491⟩,
  ⟨[22,13,11,9,9,8],0x1,0x1,3496⟩,
  ⟨[22,14,9,9,9,9],0x1,0x1,3589⟩,
  ⟨[22,14,10,9,9,8],0x1,0x1,3590⟩,
  ⟨[22,15,9,9,9,8],0x1,0x1,3688⟩,
  ⟨[23,10,10,10,10,9],0x1,0x1,3399⟩,
  ⟨[23,11,10,10,9,9],0x1,0x1,3406⟩,
  ⟨[23,11,10,10,10,8],0x1,0x1,3407⟩,
  ⟨[23,11,11,9,9,9],0x1,0x1,3411⟩,
  ⟨[23,11,11,10,9,8],0x1,0x1,3412⟩,
  ⟨[23,12,10,9,9,9],0x1,0x1,3430⟩,
  ⟨[23,12,10,10,9,8],0x1,0x1,3431⟩,
  ⟨[23,12,11,9,9,8],0x1,0x1,3436⟩,
  ⟨[23,13,9,9,9,9],0x1,0x1,3488⟩,
  ⟨[23,13,10,9,9,8],0x1,0x1,3489⟩,
  ⟨[23,14,9,9,9,8],0x1,0x1,3588⟩]
def gateData324 : Array RowGate := #[
  ⟨[24,10,10,10,9,9],0x1,0x1,3397⟩,
  ⟨[24,10,10,10,10,8],0x1,0x1,3398⟩,
  ⟨[24,11,10,9,9,9],0x1,0x1,3404⟩,
  ⟨[24,11,10,10,9,8],0x1,0x1,3405⟩,
  ⟨[24,11,11,9,9,8],0x1,0x1,3410⟩,
  ⟨[24,12,9,9,9,9],0x1,0x1,3428⟩,
  ⟨[24,12,10,9,9,8],0x1,0x1,3429⟩,
  ⟨[24,13,9,9,9,8],0x1,0x1,3487⟩,
  ⟨[25,10,10,9,9,9],0x1,0x1,3395⟩,
  ⟨[25,10,10,10,9,8],0x1,0x1,3396⟩,
  ⟨[25,11,9,9,9,9],0x1,0x1,3402⟩,
  ⟨[25,11,10,9,9,8],0x1,0x1,3403⟩,
  ⟨[25,12,9,9,9,8],0x1,0x1,3427⟩,
  ⟨[26,10,9,9,9,9],0x1,0x1,3393⟩,
  ⟨[26,10,10,9,9,8],0x1,0x1,3394⟩,
  ⟨[26,11,9,9,9,8],0x1,0x1,3401⟩]
def gateData325 : Array RowGate := #[
  ⟨[27,9,9,9,9,9],0x1,0x1,3391⟩,
  ⟨[27,10,9,9,9,8],0x1,0x1,3392⟩,
  ⟨[28,9,9,9,9,8],0x1,0x1,3390⟩,
  ⟨[9,9,9,9,9,9,8],0x1,0x1,4737⟩,
  ⟨[9,9,9,9,9,9,9],0x1,0x1,4738⟩,
  ⟨[11,11,10,10,10,10,10],0x1,0x1,4760⟩,
  ⟨[11,11,11,10,10,10,9],0x1,0x1,4768⟩,
  ⟨[11,11,11,11,10,9,9],0x1,0x1,4772⟩,
  ⟨[11,11,11,11,10,10,8],0x1,0x1,4773⟩,
  ⟨[11,11,11,11,11,9,8],0x1,0x1,4774⟩,
  ⟨[12,10,10,10,10,10,10],0x1,0x1,4749⟩,
  ⟨[12,11,10,10,10,10,9],0x1,0x1,4759⟩,
  ⟨[12,11,11,10,10,9,9],0x1,0x1,4766⟩,
  ⟨[12,11,11,10,10,10,8],0x1,0x1,4767⟩,
  ⟨[12,11,11,11,9,9,9],0x1,0x1,4770⟩,
  ⟨[12,11,11,11,10,9,8],0x1,0x1,4771⟩]
def gateData326 : Array RowGate := #[
  ⟨[12,12,10,10,10,9,9],0x1,0x1,4782⟩,
  ⟨[12,12,10,10,10,10,8],0x1,0x1,4783⟩,
  ⟨[12,12,11,10,9,9,9],0x1,0x1,4787⟩,
  ⟨[12,12,11,10,10,9,8],0x1,0x1,4788⟩,
  ⟨[12,12,11,11,9,9,8],0x1,0x1,4789⟩,
  ⟨[12,12,12,9,9,9,9],0x1,0x1,4791⟩,
  ⟨[12,12,12,10,9,9,8],0x1,0x1,4792⟩,
  ⟨[13,10,10,10,10,10,9],0x1,0x1,4748⟩,
  ⟨[13,11,10,10,10,9,9],0x1,0x1,4757⟩,
  ⟨[13,11,10,10,10,10,8],0x1,0x1,4758⟩,
  ⟨[13,11,11,10,9,9,9],0x1,0x1,4764⟩,
  ⟨[13,11,11,10,10,9,8],0x1,0x1,4765⟩,
  ⟨[13,11,11,11,9,9,8],0x1,0x1,4769⟩,
  ⟨[13,12,10,10,9,9,9],0x1,0x1,4780⟩,
  ⟨[13,12,10,10,10,9,8],0x1,0x1,4781⟩,
  ⟨[13,12,11,9,9,9,9],0x1,0x1,4785⟩]
def gateData327 : Array RowGate := #[
  ⟨[13,12,11,10,9,9,8],0x1,0x1,4786⟩,
  ⟨[13,12,12,9,9,9,8],0x1,0x1,4790⟩,
  ⟨[13,13,10,9,9,9,9],0x1,0x1,4797⟩,
  ⟨[13,13,10,10,9,9,8],0x1,0x1,4798⟩,
  ⟨[13,13,11,9,9,9,8],0x1,0x1,4799⟩,
  ⟨[14,10,10,10,10,9,9],0x1,0x1,4746⟩,
  ⟨[14,10,10,10,10,10,8],0x1,0x1,4747⟩,
  ⟨[14,11,10,10,9,9,9],0x1,0x1,4755⟩,
  ⟨[14,11,10,10,10,9,8],0x1,0x1,4756⟩,
  ⟨[14,11,11,9,9,9,9],0x1,0x1,4762⟩,
  ⟨[14,11,11,10,9,9,8],0x1,0x1,4763⟩,
  ⟨[14,12,10,9,9,9,9],0x1,0x1,4778⟩,
  ⟨[14,12,10,10,9,9,8],0x1,0x1,4779⟩,
  ⟨[14,12,11,9,9,9,8],0x1,0x1,4784⟩,
  ⟨[14,13,9,9,9,9,9],0x1,0x1,4795⟩,
  ⟨[14,13,10,9,9,9,8],0x1,0x1,4796⟩]
def gateData328 : Array RowGate := #[
  ⟨[14,14,9,9,9,9,8],0x1,0x1,4810⟩,
  ⟨[15,10,10,10,9,9,9],0x1,0x1,4744⟩,
  ⟨[15,10,10,10,10,9,8],0x1,0x1,4745⟩,
  ⟨[15,11,10,9,9,9,9],0x1,0x1,4753⟩,
  ⟨[15,11,10,10,9,9,8],0x1,0x1,4754⟩,
  ⟨[15,11,11,9,9,9,8],0x1,0x1,4761⟩,
  ⟨[15,12,9,9,9,9,9],0x1,0x1,4776⟩,
  ⟨[15,12,10,9,9,9,8],0x1,0x1,4777⟩,
  ⟨[15,13,9,9,9,9,8],0x1,0x1,4794⟩,
  ⟨[16,10,10,9,9,9,9],0x1,0x1,4742⟩,
  ⟨[16,10,10,10,9,9,8],0x1,0x1,4743⟩,
  ⟨[16,11,9,9,9,9,9],0x1,0x1,4751⟩,
  ⟨[16,11,10,9,9,9,8],0x1,0x1,4752⟩,
  ⟨[16,12,9,9,9,9,8],0x1,0x1,4775⟩,
  ⟨[17,10,9,9,9,9,9],0x1,0x1,4740⟩,
  ⟨[17,10,10,9,9,9,8],0x1,0x1,4741⟩]
def gateData329 : Array RowGate := #[
  ⟨[17,11,9,9,9,9,8],0x1,0x1,4750⟩,
  ⟨[18,9,9,9,9,9,9],0x1,0x1,4738⟩,
  ⟨[18,10,9,9,9,9,8],0x1,0x1,4739⟩,
  ⟨[19,9,9,9,9,9,8],0x1,0x1,4737⟩,
  ⟨[9,9,9,9,9,9,9,9],0x1,0x1,5204⟩,
  ⟨[10,9,9,9,9,9,9,8],0x1,0x1,5203⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168,gateData169,gateData170,gateData171,gateData172,gateData173,gateData174,gateData175,gateData176,gateData177,gateData178,gateData179,gateData180,gateData181,gateData182,gateData183,gateData184,gateData185,gateData186,gateData187,gateData188,gateData189,gateData190,gateData191,gateData192,gateData193,gateData194,gateData195,gateData196,gateData197,gateData198,gateData199,gateData200,gateData201,gateData202,gateData203,gateData204,gateData205,gateData206,gateData207,gateData208,gateData209,gateData210,gateData211,gateData212,gateData213,gateData214,gateData215,gateData216,gateData217,gateData218,gateData219,gateData220,gateData221,gateData222,gateData223,gateData224,gateData225,gateData226,gateData227,gateData228,gateData229,gateData230,gateData231,gateData232,gateData233,gateData234,gateData235,gateData236,gateData237,gateData238,gateData239,gateData240,gateData241,gateData242,gateData243,gateData244,gateData245,gateData246,gateData247,gateData248,gateData249,gateData250,gateData251,gateData252,gateData253,gateData254,gateData255,gateData256,gateData257,gateData258,gateData259,gateData260,gateData261,gateData262,gateData263,gateData264,gateData265,gateData266,gateData267,gateData268,gateData269,gateData270,gateData271,gateData272,gateData273,gateData274,gateData275,gateData276,gateData277,gateData278,gateData279,gateData280,gateData281,gateData282,gateData283,gateData284,gateData285,gateData286,gateData287,gateData288,gateData289,gateData290,gateData291,gateData292,gateData293,gateData294,gateData295,gateData296,gateData297,gateData298,gateData299,gateData300,gateData301,gateData302,gateData303,gateData304,gateData305,gateData306,gateData307,gateData308,gateData309,gateData310,gateData311,gateData312,gateData313,gateData314,gateData315,gateData316,gateData317,gateData318,gateData319,gateData320,gateData321,gateData322,gateData323,gateData324,gateData325,gateData326,gateData327,gateData328,gateData329]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 5270
def origins : ℕ → List ℕ
  | 2 => [378]
  | 3 => [1500,1489,1477,1465,1452,1439,1425,1411,1396,1381,1365,377]
  | 4 => [3135,3090,3040,2984,2923,2857,2793,2735,1544,3032,2976,2915,2849,2785,2727,1536,2907,2841,2777,2719,2671,1528,2768,2710,2662,1519,2653,2616,1510,1499,1488,1476,1464,1451,1438,1424,1410,1395,1380,1364,1349,376]
  | 5 => [4238,4145,4057,3982,3303,4043,3964,3911,3280,3893,3253,3222,3187,3147,3102,3052,2996,2935,2869,2805,1556,3946,3887,3247,3845,3216,3181,3141,3096,3046,2990,2929,2863,2799,1550,3175,3134,3089,3039,2983,2922,2856,2792,2734,1543,3082,3031,2975,2914,2848,2784,2726,1535,2968,2906,2840,2776,2718,2670,1527,2832,2767,2709,2661,1518,2701,2652,2615,1509,2606,1498,1487,1475,1463,1450,1437,1423,1409,1394,1379,1363,1348,375]
  | 6 => [5028,4977,4928,4890,4682,4918,4875,4661,4844,4636,4603,4563,4513,4454,4382,4302,4214,3377,4862,4837,4629,4595,4555,4505,4446,4374,4294,4206,3369,4546,4495,4436,4364,4284,4196,4112,3359,4424,4351,4271,4183,4099,3346,4256,4167,4083,4009,3330,4065,3990,3311,3919,3288,3261,3230,3195,3155,3110,3060,3004,2943,2877,1564,4823,4586,4542,4491,4432,4360,4280,4192,4108,3355,4483,4420,4347,4267,4179,4095,3342,4336,4252,4163,4079,4005,3326,4149,4061,3986,3307,3968,3915,3284,3257,3226,3191,3151,3106,3056,3000,2939,2873,1560,4409,4332,4248,4159,4075,4001,3322,4237,4144,4056,3981,3302,4042,3963,3910,3279,3892,3252,3221,3186,3146,3101,3051,2995,2934,2868,2804,1555,4131,4037,3958,3905,3274,3945,3886,3246,3844,3215,3180,3140,3095,3045,2989,2928,2862,2798,1549,3871,3839,3210,3174,3133,3088,3038,2982,2921,2855,2791,2733,1542,3127,3081,3030,2974,2913,2847,2783,2725,1534,3024,2967,2905,2839,2775,2717,2669,1526,2898,2831,2766,2708,2660,1517,2759,2700,2651,2614,1508,2643,2605,1497,2572,1486,1474,1462,1449,1436,1422,1408,1393,1378,1362,1347,1333,374]
  | 7 => [5139,5113,5082,5044,5000,4955,4712,5076,5035,4989,4943,4700,4981,4932,4894,4686,4880,4666,4641,4608,4568,4518,4459,4387,4307,3382,5027,4976,4927,4889,4681,4917,4874,4660,4843,4635,4602,4562,4512,4453,4381,4301,4213,3376,4861,4836,4628,4594,4554,4504,4445,4373,4293,4205,3368,4545,4494,4435,4363,4283,4195,4111,3358,4423,4350,4270,4182,4098,3345,4255,4166,4082,4008,3329,4064,3989,3310,3918,3287,3260,3229,3194,3154,3109,3059,3003,2942,2876,1563,4968,4911,4868,4654,4858,4833,4625,4591,4551,4501,4442,4370,4290,4202,3365,4822,4585,4541,4490,4431,4359,4279,4191,4107,3354,4482,4419,4346,4266,4178,4094,3341,4335,4251,4162,4078,4004,3325,4148,4060,3985,3306,3967,3914,3283,3256,3225,3190,3150,3105,3055,2999,2938,2872,1559,4809,4534,4479,4416,4343,4263,4175,4091,3338,4408,4331,4247,4158,4074,4000,3321,4236,4143,4055,3980,3301,4041,3962,3909,3278,3891,3251,3220,3185,3145,3100,3050,2994,2933,2867,2803,1554,4322,4232,4139,4051,3976,3297,4130,4036,3957,3904,3273,3944,3885,3245,3843,3214,3179,3139,3094,3044,2988,2927,2861,2797,1548,4025,3940,3881,3241,3870,3838,3209,3173,3132,3087,3037,2981,2920,2854,2790,2732,1541,3825,3168,3126,3080,3029,2973,2912,2846,2782,2724,1533,3075,3023,2966,2904,2838,2774,2716,2668,1525,2960,2897,2830,2765,2707,2659,1516,2824,2758,2699,2650,2613,1507,2692,2642,2604,1496,2597,2571,1485,1473,1461,1448,1435,1421,1407,1392,1377,1361,1346,1332,373]
  | 8 => [5269,5267,5266,5264,5261,5256,5248,5202,5263,5260,5255,5247,5201,5253,5245,5236,5199,5233,5196,5191,5183,5172,5156,5134,5105,4736,5258,5252,5244,5235,5198,5242,5232,5195,5222,5190,5182,5171,5155,5133,5104,5067,4735,5228,5220,5188,5180,5169,5153,5131,5102,5065,4733,5166,5150,5128,5099,5062,5018,4730,5123,5094,5057,5013,4725,5050,5006,4961,4718,4950,4707,4693,4673,4648,4615,4575,4525,4466,4394,3389,5250,5240,5230,5193,5227,5219,5187,5179,5168,5152,5130,5101,5064,4732,5215,5177,5165,5149,5127,5098,5061,5017,4729,5145,5122,5093,5056,5012,4724,5087,5049,5005,4960,4717,4995,4949,4706,4900,4692,4672,4647,4614,4574,4524,4465,4393,3388,5209,5161,5143,5120,5091,5054,5010,4722,5116,5085,5047,5003,4958,4715,5039,4993,4947,4704,4936,4898,4690,4670,4645,4612,4572,4522,4463,4391,4311,3386,5077,5036,4990,4944,4701,4982,4933,4895,4687,4881,4667,4642,4609,4569,4519,4460,4388,4308,3383,4919,4876,4662,4845,4637,4604,4564,4514,4455,4383,4303,4215,3378,4596,4556,4506,4447,4375,4295,4207,3370,4496,4437,4365,4285,4197,4113,3360,4352,4272,4184,4100,3347,4168,4084,4010,3331,3991,3312,3289,3262,3231,3196,3156,3111,3061,3005,2944,1565,5238,5225,5217,5185,5213,5175,5163,5147,5125,5096,5059,5015,4727,5208,5160,5142,5119,5090,5053,5009,4721,5115,5084,5046,5002,4957,4714,5038,4992,4946,4703,4935,4897,4689,4669,4644,4611,4571,4521,4462,4390,4310,3385,5138,5112,5081,5043,4999,4954,4711,5075,5034,4988,4942,4699,4980,4931,4893,4685,4879,4665,4640,4607,4567,4517,4458,4386,4306,3381,5026,4975,4926,4888,4680,4916,4873,4659,4842,4634,4601,4561,4511,4452,4380,4300,4212,3375,4860,4835,4627,4593,4553,4503,4444,4372,4292,4204,3367,4544,4493,4434,4362,4282,4194,4110,3357,4422,4349,4269,4181,4097,3344,4254,4165,4081,4007,3328,4063,3988,3309,3917,3286,3259,3228,3193,3153,3108,3058,3002,2941,2875,1562,5108,5072,5031,4985,4939,4696,5024,4973,4924,4886,4678,4914,4871,4657,4840,4632,4599,4559,4509,4450,4378,4298,4210,3373,4967,4910,4867,4653,4857,4832,4624,4590,4550,4500,4441,4369,4289,4201,3364,4821,4584,4540,4489,4430,4358,4278,4190,4106,3353,4481,4418,4345,4265,4177,4093,3340,4334,4250,4161,4077,4003,3324,4147,4059,3984,3305,3966,3913,3282,3255,3224,3189,3149,3104,3054,2998,2937,2871,1558,4905,4853,4828,4620,4819,4582,4538,4487,4428,4356,4276,4188,4104,3351,4808,4533,4478,4415,4342,4262,4174,4090,3337,4407,4330,4246,4157,4073,3999,3320,4235,4142,4054,3979,3300,4040,3961,3908,3277,3890,3250,3219,3184,3144,3099,3049,2993,2932,2866,2802,1553,4472,4404,4327,4243,4154,4070,3996,3317,4321,4231,4138,4050,3975,3296,4129,4035,3956,3903,3272,3943,3884,3244,3842,3213,3178,3138,3093,3043,2987,2926,2860,2796,1547,4224,4126,4032,3953,3900,3269,4024,3939,3880,3240,3869,3837,3208,3172,3131,3086,3036,2980,2919,2853,2789,2731,1540,3930,3865,3833,3204,3824,3167,3125,3079,3028,2972,2911,2845,2781,2723,1532,3796,3121,3074,3022,2965,2903,2837,2773,2715,2667,1524,3017,2959,2896,2829,2764,2706,2658,1515,2891,2823,2757,2698,2649,2612,1506,2751,2691,2641,2603,1495,2635,2596,2570,1484,2563,1472,1460,1447,1434,1420,1406,1391,1376,1360,1345,1331,1319,372]
  | 9 => [5268,5265,5262,5259,5254,5246,5200,5257,5251,5243,5234,5197,5241,5231,5194,5221,5189,5181,5170,5154,5132,5103,5066,4734,5249,5239,5229,5192,5226,5218,5186,5178,5167,5151,5129,5100,5063,4731,5214,5176,5164,5148,5126,5097,5060,5016,4728,5144,5121,5092,5055,5011,4723,5086,5048,5004,4959,4716,4994,4948,4705,4899,4691,4671,4646,4613,4573,4523,4464,4392,3387,5237,5224,5216,5184,5212,5174,5162,5146,5124,5095,5058,5014,4726,5207,5159,5141,5118,5089,5052,5008,4720,5114,5083,5045,5001,4956,4713,5037,4991,4945,4702,4934,4896,4688,4668,4643,4610,4570,4520,4461,4389,4309,3384,5137,5111,5080,5042,4998,4953,4710,5074,5033,4987,4941,4698,4979,4930,4892,4684,4878,4664,4639,4606,4566,4516,4457,4385,4305,3380,5025,4974,4925,4887,4679,4915,4872,4658,4841,4633,4600,4560,4510,4451,4379,4299,4211,3374,4859,4834,4626,4592,4552,4502,4443,4371,4291,4203,3366,4543,4492,4433,4361,4281,4193,4109,3356,4421,4348,4268,4180,4096,3343,4253,4164,4080,4006,3327,4062,3987,3308,3916,3285,3258,3227,3192,3152,3107,3057,3001,2940,2874,1561,5223,5211,5173,5206,5158,5140,5117,5088,5051,5007,4719,5136,5110,5079,5041,4997,4952,4709,5073,5032,4986,4940,4697,4978,4929,4891,4683,4877,4663,4638,4605,4565,4515,4456,4384,4304,3379,5107,5071,5030,4984,4938,4695,5023,4972,4923,4885,4677,4913,4870,4656,4839,4631,4598,4558,4508,4449,4377,4297,4209,3372,4966,4909,4866,4652,4856,4831,4623,4589,4549,4499,4440,4368,4288,4200,3363,4820,4583,4539,4488,4429,4357,4277,4189,4105,3352,4480,4417,4344,4264,4176,4092,3339,4333,4249,4160,4076,4002,3323,4146,4058,3983,3304,3965,3912,3281,3254,3223,3188,3148,3103,3053,2997,2936,2870,1557,5069,5021,4970,4921,4883,4675,4965,4908,4865,4651,4855,4830,4622,4588,4548,4498,4439,4367,4287,4199,3362,4904,4852,4827,4619,4818,4581,4537,4486,4427,4355,4275,4187,4103,3350,4807,4532,4477,4414,4341,4261,4173,4089,3336,4406,4329,4245,4156,4072,3998,3319,4234,4141,4053,3978,3299,4039,3960,3907,3276,3889,3249,3218,3183,3143,3098,3048,2992,2931,2865,2801,1552,4848,4815,4578,4805,4530,4475,4412,4339,4259,4171,4087,3334,4471,4403,4326,4242,4153,4069,3995,3316,4320,4230,4137,4049,3974,3295,4128,4034,3955,3902,3271,3942,3883,3243,3841,3212,3177,3137,3092,3042,2986,2925,2859,2795,1546,4399,4318,4228,4135,4047,3972,3293,4223,4125,4031,3952,3899,3268,4023,3938,3879,3239,3868,3836,3207,3171,3130,3085,3035,2979,2918,2852,2788,2730,1539,4119,4020,3935,3876,3236,3929,3864,3832,3203,3823,3166,3124,3078,3027,2971,2910,2844,2780,2722,1531,3857,3820,3163,3795,3120,3073,3021,2964,2902,2836,2772,2714,2666,1523,3069,3016,2958,2895,2828,2763,2705,2657,1514,2954,2890,2822,2756,2697,2648,2611,1505,2817,2750,2690,2640,2602,1494,2685,2634,2595,2569,1483,2589,2562,1471,2536,1459,1446,1433,1419,1405,1390,1375,1359,1344,1330,1318,371]
  | 10 => [5210,5205,5157,5135,5109,5078,5040,4996,4951,4708,5106,5070,5029,4983,4937,4694,5022,4971,4922,4884,4676,4912,4869,4655,4838,4630,4597,4557,4507,4448,4376,4296,4208,3371,5068,5020,4969,4920,4882,4674,4964,4907,4864,4650,4854,4829,4621,4587,4547,4497,4438,4366,4286,4198,3361,4903,4851,4826,4618,4817,4580,4536,4485,4426,4354,4274,4186,4102,3349,4806,4531,4476,4413,4340,4260,4172,4088,3335,4405,4328,4244,4155,4071,3997,3318,4233,4140,4052,3977,3298,4038,3959,3906,3275,3888,3248,3217,3182,3142,3097,3047,2991,2930,2864,2800,1551,5019,4963,4906,4863,4649,4902,4850,4825,4617,4816,4579,4535,4484,4425,4353,4273,4185,4101,3348,4847,4814,4577,4804,4529,4474,4411,4338,4258,4170,4086,3333,4470,4402,4325,4241,4152,4068,3994,3315,4319,4229,4136,4048,3973,3294,4127,4033,3954,3901,3270,3941,3882,3242,3840,3211,3176,3136,3091,3041,2985,2924,2858,2794,1545,4812,4802,4527,4469,4401,4324,4240,4151,4067,3993,3314,4398,4317,4227,4134,4046,3971,3292,4222,4124,4030,3951,3898,3267,4022,3937,3878,3238,3867,3835,3206,3170,3129,3084,3034,2978,2917,2851,2787,2729,1538,4314,4220,4122,4028,3949,3896,3265,4118,4019,3934,3875,3235,3928,3863,3831,3202,3822,3165,3123,3077,3026,2970,2909,2843,2779,2721,1530,4015,3926,3861,3829,3200,3856,3819,3162,3794,3119,3072,3020,2963,2901,2835,2771,2713,2665,1522,3813,3791,3116,3068,3015,2957,2894,2827,2762,2704,2656,1513,3012,2953,2889,2821,2755,2696,2647,2610,1504,2885,2816,2749,2689,2639,2601,1493,2745,2684,2633,2594,2568,1482,2628,2588,2561,1470,2556,2535,1458,1445,1432,1418,1404,1389,1374,1358,1343,1329,1317,1306,370]
  | 11 => [4962,4901,4849,4824,4616,4846,4813,4576,4803,4528,4473,4410,4337,4257,4169,4085,3332,4811,4801,4526,4468,4400,4323,4239,4150,4066,3992,3313,4397,4316,4226,4133,4045,3970,3291,4221,4123,4029,3950,3897,3266,4021,3936,3877,3237,3866,3834,3205,3169,3128,3083,3033,2977,2916,2850,2786,2728,1537,4800,4467,4396,4315,4225,4132,4044,3969,3290,4313,4219,4121,4027,3948,3895,3264,4117,4018,3933,3874,3234,3927,3862,3830,3201,3821,3164,3122,3076,3025,2969,2908,2842,2778,2720,1529,4217,4116,4017,3932,3873,3233,4014,3925,3860,3828,3199,3855,3818,3161,3793,3118,3071,3019,2962,2900,2834,2770,2712,2664,1521,3922,3853,3816,3159,3812,3790,3115,3067,3014,2956,2893,2826,2761,2703,2655,1512,3786,3065,3011,2952,2888,2820,2754,2695,2646,2609,1503,2949,2884,2815,2748,2688,2638,2600,1492,2812,2744,2683,2632,2593,2567,1481,2679,2627,2587,2560,1469,2583,2555,2534,1457,2529,1444,1431,1417,1403,1388,1373,1357,1342,1328,1316,1305,369]
  | 12 => [4793,4395,4312,4218,4120,4026,3947,3894,3263,4216,4115,4016,3931,3872,3232,4013,3924,3859,3827,3198,3854,3817,3160,3792,3117,3070,3018,2961,2899,2833,2769,2711,2663,1520,4114,4012,3923,3858,3826,3197,3921,3852,3815,3158,3811,3789,3114,3066,3013,2955,2892,2825,2760,2702,2654,1511,3850,3810,3788,3113,3785,3064,3010,2951,2887,2819,2753,2694,2645,2608,1502,3752,3008,2948,2883,2814,2747,2687,2637,2599,1491,2881,2811,2743,2682,2631,2592,2566,1480,2740,2678,2626,2586,2559,1468,2623,2582,2554,2533,1456,2550,2528,1443,2498,1430,1416,1402,1387,1372,1356,1341,1327,1315,1304,1295,368]
  | 13 => [4011,3920,3851,3814,3157,3849,3809,3787,3112,3784,3063,3009,2950,2886,2818,2752,2693,2644,2607,1501,3808,3783,3062,3751,3007,2947,2882,2813,2746,2686,2636,2598,1490,2946,2880,2810,2742,2681,2630,2591,2565,1479,2808,2739,2677,2625,2585,2558,1467,2675,2622,2581,2553,2532,1455,2578,2549,2527,1442,2524,2497,1429,1415,1401,1386,1371,1355,1340,1326,1314,1303,1294,367]
  | 14 => [3782,3750,3006,2945,2879,2809,2741,2680,2629,2590,2564,1478,2878,2807,2738,2676,2624,2584,2557,1466,2737,2674,2621,2580,2552,2531,1454,2619,2577,2548,2526,1441,2546,2523,2496,1428,2493,1414,1400,1385,1370,1354,1339,1325,1313,1302,1293,1285,366]
  | 15 => [2806,2736,2673,2620,2579,2551,2530,1453,2672,2618,2576,2547,2525,1440,2575,2545,2522,2495,1427,2520,2492,1413,2446,1399,1384,1369,1353,1338,1324,1312,1301,1292,1284,365]
  | 16 => [2617,2574,2544,2521,2494,1426,2543,2519,2491,1412,2490,2445,1398,1383,1368,1352,1337,1323,1311,1300,1291,1283,1277,364]
  | 17 => [2518,2489,2444,1397,2443,1382,1367,1351,1336,1322,1310,1299,1290,1282,1276,363]
  | 18 => [2365,1366,1350,1335,1321,1309,1298,1289,1281,1275,1270,362]
  | 19 => [1334,1320,1308,1297,1288,1280,1274,1269,361]
  | 20 => [1307,1296,1287,1279,1273,1268,1260,360]
  | 21 => [1286,1278,1272,1267,1259,359]
  | 22 => [1271,1266,1258,1241,358]
  | 23 => [1257,1240,357]
  | 24 => [1210,356]
  | 25 => [355]
  | 26 => [354]
  | 27 => [353]
  | 28 => [352]
  | 29 => [351]
  | 30 => [350]
  | 31 => [349]
  | 32 => [348]
  | 33 => [347]
  | 34 => [346]
  | 35 => [345]
  | 36 => [344]
  | 37 => []
  | 38 => []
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
  | 72 => [36]
  | _ => []


end ToroidalSide72Irreducible
end

section
namespace ToroidalSide72Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide72Irreducible
end

section
namespace ToroidalSide72Irreducible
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
end ToroidalSide72Irreducible
end

section
namespace ToroidalSide72Irreducible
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

private theorem gateBlocks_30_41 (b : ℕ) (low : 30 ≤ b) (high : b < 41) : gateBlock b=true := by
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

private theorem gateBlocks_20_41 (b : ℕ) (low : 20 ≤ b) (high : b < 41) : gateBlock b=true := by
  by_cases bound : b < 30
  · exact gateBlocks_20_30 b low bound
  · exact gateBlocks_30_41 b (by omega) high

private theorem gateBlocks_0_41 (b : ℕ) (low : 0 ≤ b) (high : b < 41) : gateBlock b=true := by
  by_cases bound : b < 20
  · exact gateBlocks_0_20 b low bound
  · exact gateBlocks_20_41 b (by omega) high

private theorem gateBlocks_41_51 (b : ℕ) (low : 41 ≤ b) (high : b < 51) : gateBlock b=true := by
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

private theorem gateBlocks_51_61 (b : ℕ) (low : 51 ≤ b) (high : b < 61) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_41_61 (b : ℕ) (low : 41 ≤ b) (high : b < 61) : gateBlock b=true := by
  by_cases bound : b < 51
  · exact gateBlocks_41_51 b low bound
  · exact gateBlocks_51_61 b (by omega) high

private theorem gateBlocks_61_71 (b : ℕ) (low : 61 ≤ b) (high : b < 71) : gateBlock b=true := by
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

private theorem gateBlocks_71_82 (b : ℕ) (low : 71 ≤ b) (high : b < 82) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_61_82 (b : ℕ) (low : 61 ≤ b) (high : b < 82) : gateBlock b=true := by
  by_cases bound : b < 71
  · exact gateBlocks_61_71 b low bound
  · exact gateBlocks_71_82 b (by omega) high

private theorem gateBlocks_41_82 (b : ℕ) (low : 41 ≤ b) (high : b < 82) : gateBlock b=true := by
  by_cases bound : b < 61
  · exact gateBlocks_41_61 b low bound
  · exact gateBlocks_61_82 b (by omega) high

private theorem gateBlocks_0_82 (b : ℕ) (low : 0 ≤ b) (high : b < 82) : gateBlock b=true := by
  by_cases bound : b < 41
  · exact gateBlocks_0_41 b low bound
  · exact gateBlocks_41_82 b (by omega) high

private theorem gateBlocks_82_92 (b : ℕ) (low : 82 ≤ b) (high : b < 92) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_92_102 (b : ℕ) (low : 92 ≤ b) (high : b < 102) : gateBlock b=true := by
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

private theorem gateBlocks_82_102 (b : ℕ) (low : 82 ≤ b) (high : b < 102) : gateBlock b=true := by
  by_cases bound : b < 92
  · exact gateBlocks_82_92 b low bound
  · exact gateBlocks_92_102 b (by omega) high

private theorem gateBlocks_102_112 (b : ℕ) (low : 102 ≤ b) (high : b < 112) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_112_123 (b : ℕ) (low : 112 ≤ b) (high : b < 123) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock122

private theorem gateBlocks_102_123 (b : ℕ) (low : 102 ≤ b) (high : b < 123) : gateBlock b=true := by
  by_cases bound : b < 112
  · exact gateBlocks_102_112 b low bound
  · exact gateBlocks_112_123 b (by omega) high

private theorem gateBlocks_82_123 (b : ℕ) (low : 82 ≤ b) (high : b < 123) : gateBlock b=true := by
  by_cases bound : b < 102
  · exact gateBlocks_82_102 b low bound
  · exact gateBlocks_102_123 b (by omega) high

private theorem gateBlocks_123_133 (b : ℕ) (low : 123 ≤ b) (high : b < 133) : gateBlock b=true := by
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
  · exact gateBlock132

private theorem gateBlocks_133_144 (b : ℕ) (low : 133 ≤ b) (high : b < 144) : gateBlock b=true := by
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

private theorem gateBlocks_123_144 (b : ℕ) (low : 123 ≤ b) (high : b < 144) : gateBlock b=true := by
  by_cases bound : b < 133
  · exact gateBlocks_123_133 b low bound
  · exact gateBlocks_133_144 b (by omega) high

private theorem gateBlocks_144_154 (b : ℕ) (low : 144 ≤ b) (high : b < 154) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock144
  · exact gateBlock145
  · exact gateBlock146
  · exact gateBlock147
  · exact gateBlock148
  · exact gateBlock149
  · exact gateBlock150
  · exact gateBlock151
  · exact gateBlock152
  · exact gateBlock153

private theorem gateBlocks_154_165 (b : ℕ) (low : 154 ≤ b) (high : b < 165) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_144_165 (b : ℕ) (low : 144 ≤ b) (high : b < 165) : gateBlock b=true := by
  by_cases bound : b < 154
  · exact gateBlocks_144_154 b low bound
  · exact gateBlocks_154_165 b (by omega) high

private theorem gateBlocks_123_165 (b : ℕ) (low : 123 ≤ b) (high : b < 165) : gateBlock b=true := by
  by_cases bound : b < 144
  · exact gateBlocks_123_144 b low bound
  · exact gateBlocks_144_165 b (by omega) high

private theorem gateBlocks_82_165 (b : ℕ) (low : 82 ≤ b) (high : b < 165) : gateBlock b=true := by
  by_cases bound : b < 123
  · exact gateBlocks_82_123 b low bound
  · exact gateBlocks_123_165 b (by omega) high

private theorem gateBlocks_0_165 (b : ℕ) (low : 0 ≤ b) (high : b < 165) : gateBlock b=true := by
  by_cases bound : b < 82
  · exact gateBlocks_0_82 b low bound
  · exact gateBlocks_82_165 b (by omega) high

private theorem gateBlocks_165_175 (b : ℕ) (low : 165 ≤ b) (high : b < 175) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock165
  · exact gateBlock166
  · exact gateBlock167
  · exact gateBlock168
  · exact gateBlock169
  · exact gateBlock170
  · exact gateBlock171
  · exact gateBlock172
  · exact gateBlock173
  · exact gateBlock174

private theorem gateBlocks_175_185 (b : ℕ) (low : 175 ≤ b) (high : b < 185) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock175
  · exact gateBlock176
  · exact gateBlock177
  · exact gateBlock178
  · exact gateBlock179
  · exact gateBlock180
  · exact gateBlock181
  · exact gateBlock182
  · exact gateBlock183
  · exact gateBlock184

private theorem gateBlocks_165_185 (b : ℕ) (low : 165 ≤ b) (high : b < 185) : gateBlock b=true := by
  by_cases bound : b < 175
  · exact gateBlocks_165_175 b low bound
  · exact gateBlocks_175_185 b (by omega) high

private theorem gateBlocks_185_195 (b : ℕ) (low : 185 ≤ b) (high : b < 195) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_195_206 (b : ℕ) (low : 195 ≤ b) (high : b < 206) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_185_206 (b : ℕ) (low : 185 ≤ b) (high : b < 206) : gateBlock b=true := by
  by_cases bound : b < 195
  · exact gateBlocks_185_195 b low bound
  · exact gateBlocks_195_206 b (by omega) high

private theorem gateBlocks_165_206 (b : ℕ) (low : 165 ≤ b) (high : b < 206) : gateBlock b=true := by
  by_cases bound : b < 185
  · exact gateBlocks_165_185 b low bound
  · exact gateBlocks_185_206 b (by omega) high

private theorem gateBlocks_206_216 (b : ℕ) (low : 206 ≤ b) (high : b < 216) : gateBlock b=true := by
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

private theorem gateBlocks_216_226 (b : ℕ) (low : 216 ≤ b) (high : b < 226) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_206_226 (b : ℕ) (low : 206 ≤ b) (high : b < 226) : gateBlock b=true := by
  by_cases bound : b < 216
  · exact gateBlocks_206_216 b low bound
  · exact gateBlocks_216_226 b (by omega) high

private theorem gateBlocks_226_236 (b : ℕ) (low : 226 ≤ b) (high : b < 236) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock226
  · exact gateBlock227
  · exact gateBlock228
  · exact gateBlock229
  · exact gateBlock230
  · exact gateBlock231
  · exact gateBlock232
  · exact gateBlock233
  · exact gateBlock234
  · exact gateBlock235

private theorem gateBlocks_236_247 (b : ℕ) (low : 236 ≤ b) (high : b < 247) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock236
  · exact gateBlock237
  · exact gateBlock238
  · exact gateBlock239
  · exact gateBlock240
  · exact gateBlock241
  · exact gateBlock242
  · exact gateBlock243
  · exact gateBlock244
  · exact gateBlock245
  · exact gateBlock246

private theorem gateBlocks_226_247 (b : ℕ) (low : 226 ≤ b) (high : b < 247) : gateBlock b=true := by
  by_cases bound : b < 236
  · exact gateBlocks_226_236 b low bound
  · exact gateBlocks_236_247 b (by omega) high

private theorem gateBlocks_206_247 (b : ℕ) (low : 206 ≤ b) (high : b < 247) : gateBlock b=true := by
  by_cases bound : b < 226
  · exact gateBlocks_206_226 b low bound
  · exact gateBlocks_226_247 b (by omega) high

private theorem gateBlocks_165_247 (b : ℕ) (low : 165 ≤ b) (high : b < 247) : gateBlock b=true := by
  by_cases bound : b < 206
  · exact gateBlocks_165_206 b low bound
  · exact gateBlocks_206_247 b (by omega) high

private theorem gateBlocks_247_257 (b : ℕ) (low : 247 ≤ b) (high : b < 257) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock247
  · exact gateBlock248
  · exact gateBlock249
  · exact gateBlock250
  · exact gateBlock251
  · exact gateBlock252
  · exact gateBlock253
  · exact gateBlock254
  · exact gateBlock255
  · exact gateBlock256

private theorem gateBlocks_257_267 (b : ℕ) (low : 257 ≤ b) (high : b < 267) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock257
  · exact gateBlock258
  · exact gateBlock259
  · exact gateBlock260
  · exact gateBlock261
  · exact gateBlock262
  · exact gateBlock263
  · exact gateBlock264
  · exact gateBlock265
  · exact gateBlock266

private theorem gateBlocks_247_267 (b : ℕ) (low : 247 ≤ b) (high : b < 267) : gateBlock b=true := by
  by_cases bound : b < 257
  · exact gateBlocks_247_257 b low bound
  · exact gateBlocks_257_267 b (by omega) high

private theorem gateBlocks_267_277 (b : ℕ) (low : 267 ≤ b) (high : b < 277) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_277_288 (b : ℕ) (low : 277 ≤ b) (high : b < 288) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock277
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

private theorem gateBlocks_267_288 (b : ℕ) (low : 267 ≤ b) (high : b < 288) : gateBlock b=true := by
  by_cases bound : b < 277
  · exact gateBlocks_267_277 b low bound
  · exact gateBlocks_277_288 b (by omega) high

private theorem gateBlocks_247_288 (b : ℕ) (low : 247 ≤ b) (high : b < 288) : gateBlock b=true := by
  by_cases bound : b < 267
  · exact gateBlocks_247_267 b low bound
  · exact gateBlocks_267_288 b (by omega) high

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

private theorem gateBlocks_298_309 (b : ℕ) (low : 298 ≤ b) (high : b < 309) : gateBlock b=true := by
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
  · exact gateBlock308

private theorem gateBlocks_288_309 (b : ℕ) (low : 288 ≤ b) (high : b < 309) : gateBlock b=true := by
  by_cases bound : b < 298
  · exact gateBlocks_288_298 b low bound
  · exact gateBlocks_298_309 b (by omega) high

private theorem gateBlocks_309_319 (b : ℕ) (low : 309 ≤ b) (high : b < 319) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock309
  · exact gateBlock310
  · exact gateBlock311
  · exact gateBlock312
  · exact gateBlock313
  · exact gateBlock314
  · exact gateBlock315
  · exact gateBlock316
  · exact gateBlock317
  · exact gateBlock318

private theorem gateBlocks_319_330 (b : ℕ) (low : 319 ≤ b) (high : b < 330) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock319
  · exact gateBlock320
  · exact gateBlock321
  · exact gateBlock322
  · exact gateBlock323
  · exact gateBlock324
  · exact gateBlock325
  · exact gateBlock326
  · exact gateBlock327
  · exact gateBlock328
  · exact gateBlock329

private theorem gateBlocks_309_330 (b : ℕ) (low : 309 ≤ b) (high : b < 330) : gateBlock b=true := by
  by_cases bound : b < 319
  · exact gateBlocks_309_319 b low bound
  · exact gateBlocks_319_330 b (by omega) high

private theorem gateBlocks_288_330 (b : ℕ) (low : 288 ≤ b) (high : b < 330) : gateBlock b=true := by
  by_cases bound : b < 309
  · exact gateBlocks_288_309 b low bound
  · exact gateBlocks_309_330 b (by omega) high

private theorem gateBlocks_247_330 (b : ℕ) (low : 247 ≤ b) (high : b < 330) : gateBlock b=true := by
  by_cases bound : b < 288
  · exact gateBlocks_247_288 b low bound
  · exact gateBlocks_288_330 b (by omega) high

private theorem gateBlocks_165_330 (b : ℕ) (low : 165 ≤ b) (high : b < 330) : gateBlock b=true := by
  by_cases bound : b < 247
  · exact gateBlocks_165_247 b low bound
  · exact gateBlocks_247_330 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 330) : gateBlock b=true := by
  by_cases bound : b < 165
  · exact gateBlocks_0_165 b low bound
  · exact gateBlocks_165_330 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 5270:=hi
  have group:=gateBlocks (i/16) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide72Irreducible
end

section
namespace ToroidalSide72Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 72 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 36 2 0 72

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 72 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 72 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=72) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 72 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 36 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide72Irreducible
end

section
namespace ToroidalSide72Irreducible
open ToroidalSide72Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=72 ∧ 0 < width (gateData id).cap 0 0)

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
  (enum 35 b b (72-b)).map (b::·)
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
private theorem byFirst_2_10 (b : ℕ) (low : 2 ≤ b) (high : b < 10) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first2
  · exact first3
  · exact first4
  · exact first5
  · exact first6
  · exact first7
  · exact first8
  · exact first9

private theorem byFirst_10_19 (b : ℕ) (low : 10 ≤ b) (high : b < 19) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first10
  · exact first11
  · exact first12
  · exact first13
  · exact first14
  · exact first15
  · exact first16
  · exact first17
  · exact first18

private theorem byFirst_2_19 (b : ℕ) (low : 2 ≤ b) (high : b < 19) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 10
  · exact byFirst_2_10 b low bound
  · exact byFirst_10_19 b (by omega) high

private theorem byFirst_19_28 (b : ℕ) (low : 19 ≤ b) (high : b < 28) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first19
  · exact first20
  · exact first21
  · exact first22
  · exact first23
  · exact first24
  · exact first25
  · exact first26
  · exact first27

private theorem byFirst_28_37 (b : ℕ) (low : 28 ≤ b) (high : b < 37) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first28
  · exact first29
  · exact first30
  · exact first31
  · exact first32
  · exact first33
  · exact first34
  · exact first35
  · exact first36

private theorem byFirst_19_37 (b : ℕ) (low : 19 ≤ b) (high : b < 37) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 28
  · exact byFirst_19_28 b low bound
  · exact byFirst_28_37 b (by omega) high

private theorem byFirst_2_37 (b : ℕ) (low : 2 ≤ b) (high : b < 37) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 19
  · exact byFirst_2_19 b low bound
  · exact byFirst_19_37 b (by omega) high

private theorem byFirst_37_46 (b : ℕ) (low : 37 ≤ b) (high : b < 46) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_46_55 (b : ℕ) (low : 46 ≤ b) (high : b < 55) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_37_55 (b : ℕ) (low : 37 ≤ b) (high : b < 55) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 46
  · exact byFirst_37_46 b low bound
  · exact byFirst_46_55 b (by omega) high

private theorem byFirst_55_64 (b : ℕ) (low : 55 ≤ b) (high : b < 64) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_64_73 (b : ℕ) (low : 64 ≤ b) (high : b < 73) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first64
  · exact first65
  · exact first66
  · exact first67
  · exact first68
  · exact first69
  · exact first70
  · exact first71
  · exact first72

private theorem byFirst_55_73 (b : ℕ) (low : 55 ≤ b) (high : b < 73) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 64
  · exact byFirst_55_64 b low bound
  · exact byFirst_64_73 b (by omega) high

private theorem byFirst_37_73 (b : ℕ) (low : 37 ≤ b) (high : b < 73) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 55
  · exact byFirst_37_55 b low bound
  · exact byFirst_55_73 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 73) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 37
  · exact byFirst_2_37 b low bound
  · exact byFirst_37_73 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [72,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=72 ∧
        0 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide72Irreducible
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
namespace ToroidalSide72Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 72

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

end ToroidalSide72Strong
end

section
namespace ToroidalSide72Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 72 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [72,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[72,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [72,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide72Strong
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
namespace ToroidalSide72Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide72Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→72 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 72 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [72,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=72)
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
  change c.sum=72 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 72 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=72)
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

end ToroidalSide72Irreducible
end

section
namespace ToroidalSide72Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide72Strong
theorem shape72 (A : K→Finset K) (mass : (∑i,(A i).card)=72)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide72Irreducible
end
end ToroidalR8Vertical72

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H2 :=
  ToroidalR8Vertical72.ToroidalSide72Irreducible.shape72
