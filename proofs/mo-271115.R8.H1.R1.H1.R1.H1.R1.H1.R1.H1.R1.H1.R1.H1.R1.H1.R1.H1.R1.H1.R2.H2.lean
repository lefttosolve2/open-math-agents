import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-! Rotate columns of a 56 by 56 board to meet the bounds for rows of size two to four.
Only the final column may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical56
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
namespace ToroidalSide56Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (56*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 56+15 ∧ 3*(3*t+4*q) ≤ 56+8 ∧ 3*p+2*(3*t+4*q) ≤ 56+1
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

end ToroidalSide56Strong
end

section
namespace ToroidalSide56Irreducible
open ToroidalSide56Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t < 8 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=56-r-2*p-3*t
  [56-(y+p+t),y,p,t,0]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=56-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 56 ∧ (t=0 ∨ bound < 56*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound < 56*(b*first+c*j)))
/-- All permitted last moves are bounded by the greatest affordable number of
single hits. Hits on triple rows now create rows of size four. -/
def finalMove (a p t : ℕ) (prices : ℕ×ℕ×ℕ) : Bool :=
  let y:=56-a-2*p-3*t
  let (b,c,d):=prices
  let limit:=a*(b*y+c*p+d*t)/56
  decide (0 < b) &&
    (List.range (min t a+1)).all (fun k =>
      (List.range (min p (a-k)+1)).all (fun g =>
        let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
        decide (limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k)))

def stepOK (rest : List ℕ) (a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  if rest=[] then finalMove a p t prices else smallMove (a+rest.sum) a p t prices nextCap

private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 4 a [x,y,p,t,0] [e,f,g,k,0] [0,b,c,d,0] =
      ((56*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(56*(e:ℤ)-a*x)+(b:ℤ)*(56*f-a*y)+(c:ℤ)*(56*g-a*p)+(d:ℤ)*(56*k-a*t)+0*(56*0-a*0)=_
  push_cast
  ring

private theorem final_bound (a p t e f g k b c d : ℕ)
    (check : finalMove a p t (b,c,d)=true)
    (mass : e+(f+(g+(k+0)))=a) (hy : f ≤ 56-a-2*p-3*t) (hp : g ≤ p) (ht : k ≤ t)
    (sc : 56*(b*f+c*g+d*k) ≤ a*(b*(56-a-2*p-3*t)+c*p+d*t)) :
    permitted (p-g+f) (t-k+g) k := by
  let y:=56-a-2*p-3*t
  let limit:=a*(b*y+c*p+d*t)/56
  let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
  obtain ⟨bpos,all⟩:=Bool.and_eq_true_iff.mp check
  have hb : 0 < b := of_decide_eq_true bpos
  have ik : k∈List.range (min t a+1) := List.mem_range.mpr (by omega)
  have ig : g∈List.range (min p (a-k)+1) := List.mem_range.mpr (by omega)
  have rule : limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k ik) g ig)
  have cost : b*f+c*g+d*k ≤ limit := by
    change 56*(b*f+c*g+d*k) ≤ a*(b*y+c*p+d*t) at sc
    dsimp only [limit]
    omega
  have affordable : f ≤ (limit-(c*g+d*k))/b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [Nat.mul_comm]
    omega
  have le : f ≤ u := by
    change f ≤ y at hy
    dsimp only [u]
    omega
  rcases rule with h|h
  · omega
  · unfold permitted at h ⊢
    omega

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t b c d nextCap : ℕ)
    (check : stepOK rest a p t (b,c,d) nextCap=true)
    (after : ∀p' t', p' < width nextCap t' → Wins rest (shape rest.sum p' t')) :
    Wins (a::rest) (shape (a+rest.sum) p t) := by
  let y:=56-(a+rest.sum)-2*p-3*t
  let x:=56-(y+p+t)
  let bound:=a*(b*y+c*p+d*t)
  refine ⟨[0,b,c,d,0],?_⟩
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
  have hl : l ≤ 0 := cap 4 (by decide)
  have l0 : l=0 := by omega
  subst l
  change score 4 a [x,y,p,t,0] [e,f,g,k,0] [0,b,c,d,0] ≤ 0 at scoreOK
  rw [expand_score] at scoreOK
  have sc : 56*(b*f+c*g+d*k) ≤ bound := by
    have z : ((56*(b*f+c*g+d*k):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
    exact_mod_cast z
  refine ⟨rfl,?_⟩
  change e+(f+(g+(k+0)))=a at mass
  by_cases last : rest=[]
  · subst rest
    simp only [stepOK,if_true] at check
    change terminal (next 4 [x,y,p,t,0] [e,f,g,k,0])=true
    apply decide_eq_true
    change permitted (p-g+f) (t-k+g) (0+k)
    rw [Nat.zero_add]
    exact final_bound a p t e f g k b c d check mass hy hp ht sc
  simp only [stepOK,if_neg last] at check
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t ≤ 56 ∧ (t=0 ∨ bound < 56*d) := of_decide_eq_true ok
  have k0 : k=0 := by
    rcases input.2 with h|h
    · omega
    · by_contra! pos
      have dk : d ≤ d*k := by simpa using (Nat.mul_le_mul_left d (show 1 ≤ k by omega))
      omega
  subst k
  simp only [Nat.mul_zero,Nat.add_zero] at sc mass
  have inside : g∈List.range (min p a+1) := List.mem_range.mpr (by omega)
  have rule:=of_decide_eq_true (List.all_eq_true.mp all g inside)
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound < 56*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
  have admits : p-g+f < width nextCap (t+g) := by
    by_contra! h
    have hf : width nextCap (t+g)-(p-g) ≤ f := by omega
    have bf:=Nat.mul_le_mul_left b hf
    omega
  have nextShape : next 4 [x,y,p,t,0] [e,f,g,0,0]=shape rest.sum (p-g+f) (t+g) := by
    change [x-e,y-f+e,p-g+f,t+g,0]=_
    unfold shape
    have total:=input.1
    dsimp [x,y] at hx hy ⊢
    simp only [List.cons.injEq, and_true]
    omega
  change Wins rest (next 4 [x,y,p,t,0] [e,f,g,0,0])
  rw [nextShape]
  exact after _ _ admits

def gateOK (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ) (i : ℕ) : Bool :=
  let row:=get i
  match row.order with
  | [] => (List.range 8).all (fun t=>(List.range (width row.cap t)).all (fun p=> terminal (shape 0 p t)))
  | a::tail =>
    let child:=get row.tailId
    decide (row.tailId < i ∧ child.order=tail) &&
      (List.range 8).all (fun t=>(List.range (width row.cap t)).all (fun p=>
        stepOK tail a p t (prices ((row.coeff >>> (6*(p+17*t)))%64)) child.cap))

theorem gates_win (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ) (count : ℕ)
    (checks : ∀i < count,gateOK get prices i=true) (i : ℕ) (inside : i < count)
    (p t : ℕ) (fits : p < width (get i).cap t) : Wins (get i).order (shape (get i).order.sum p t) := by
  induction i using Nat.strong_induction_on generalizing p t with
  | h i ih =>
    have check:=checks i inside
    have ht : t < 8 := by by_contra! h;simp [width,show ¬t < 8 by omega] at fits
    have tmem:=List.mem_range.mpr ht
    have pmem:=List.mem_range.mpr fits
    cases eq : (get i).order with
    | nil =>
      simp only [gateOK,eq] at check
      exact List.all_eq_true.mp (List.all_eq_true.mp check t tmem) p pmem
    | cons a tail =>
      simp only [gateOK,eq] at check
      obtain ⟨less,steps⟩:=Bool.and_eq_true_iff.mp check
      have lc : (get i).tailId < i ∧ (get (get i).tailId).order=tail := of_decide_eq_true less
      obtain ⟨smaller,correct⟩:=lc
      have step:=List.all_eq_true.mp (List.all_eq_true.mp steps t tmem) p pmem
      apply move_wins a tail p t ((prices (((get i).coeff >>> (6*(p+17*t)))%64)).1)
        ((prices (((get i).coeff >>> (6*(p+17*t)))%64)).2.1)
        ((prices (((get i).coeff >>> (6*(p+17*t)))%64)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide56Irreducible
end

section
namespace ToroidalSide56Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,1,8),(1,1,7),(1,1,9),(1,1,6),(1,1,2),(1,1,10),(1,1,5),(1,1,11),(1,3,0),(1,2,7),(1,3,6),(1,2,6),(1,1,12),(1,2,9),(1,2,3),(1,1,4),(1,3,4),(1,4,0),(1,3,7),(1,2,5),(1,1,13),(2,3,20),(2,3,15),(3,4,21),(2,3,18),(3,4,18),(11045,13254,64720),(2,3,16),(1,2,8),(2,3,12),(2,3,14),(742,971,687),(797,925,853),(111,170,115),(69,214,141),(384,446,400),(210,347,204),(262,855,386),(379,1100,550),(224,1176,392),(29,77,52),(48,118,59),(28,147,49),(73,91,81),(28,156,40),(26,108,39),(85,126,85),(18,148,31),(32,112,56),(112,420,140),(236,682,312),(240,656,328),(164,465,164)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x0,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0xd,0x1041041041041041041,0⟩,
  ⟨[4],0x314724b34f,0x30c1000000000000000000041041040000000000000001041041041000000000000041041041041040000000001041041041041041000000041041041041041041040001041041041041041041041,0⟩,
  ⟨[5],0x51c92cd3d1,0x38df64810000000000000000c30c3201040000000000001041041041041000000000041041041041041040000001041041041041041041000041041041041041041041041041041041041041041041041,0⟩,
  ⟨[6],0x41c92cd3d0,0xd74cc8000000000000000c830c30c1040000000000001041043201041000000000041041041041041040000001041041041041041041000041041041041041041041040041041041041041041041041,0⟩,
  ⟨[7],0x318828c38f,0x31c080000000000000000030c30c1040000000000000bc30c30c1041000000000001041041041041040000000041041041041041041000001041041041041041041040001041041041041041041041,0⟩,
  ⟨[8],0x214728c38f,0xb88000000000000000000b6c4882000000000000000030c30c10410000000000010430c3201041040000000041041041041041041000001041041041041041041040001041041041041041041041,0⟩,
  ⟨[9],0x210724b34e,0xac800000000000000000002aa482000000000000000280c30c10410000000000009c30c30c1041040000000001041041201041041000000041041041041041041040000041041041041041041041,0⟩,
  ⟨[10],0xc620a2cd,0x9882000000000000000000c30c80410000000000000250c30c10410400000000000430c3201041041000000000041041041041041040000001041041041041041041,0⟩,
  ⟨[11],0x8418a28c,0x82000000000000000000004880410000000000000000030c10410400000000009230c30c1041041000000000001043201041041040000000041041041041041041,0⟩,
  ⟨[12],0x314724b,0x80410000000000000000000c10410400000000000000030c10410410000000000000c3201041041040000000001041041041041041,0⟩,
  ⟨[13],0x314724b,0x80410000000000000000000c10410400000000000000030c10410410000000000000c30c1041041040000000001043041041041041,0⟩,
  ⟨[14],0x10620a,0x10410400000000000000000c10410410000000000000030c10410410400000000000c3041041041041,0⟩,
  ⟨[15],0x8,0x41041041041,0⟩,
  ⟨[16],0x8,0x41041041041,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x7,0x1041041041,0⟩,
  ⟨[18],0x7,0x1041041041,0⟩,
  ⟨[19],0x1,0x1,0⟩,
  ⟨[20],0x1,0x1,0⟩,
  ⟨[21],0x1,0x1,0⟩,
  ⟨[22],0x1,0x1,0⟩,
  ⟨[23],0x1,0x1,0⟩,
  ⟨[24],0x1,0x1,0⟩,
  ⟨[25],0x1,0x1,0⟩,
  ⟨[26],0x1,0x1,0⟩,
  ⟨[27],0x1,0x1,0⟩,
  ⟨[28],0x1,0x1,0⟩,
  ⟨[56],0x1,0x1,0⟩,
  ⟨[8,7],0xc628b,0x10418000000000000000088514514400000000000a8471c71c7145140000000000000000000000000,6⟩,
  ⟨[8,8],0xc624b,0x80410000000000000000034d14514500000000000028d1c71c71c5140000000000000000000000000,7⟩,
  ⟨[9,7],0x4524a,0x24000000000000000001f1041060000000000007871c5145145100000000000000000000000000,6⟩]
def gateData2 : Array RowGate := #[
  ⟨[9,8],0x4420a,0x24000000000000000000010410400000000000000d1c7145145140000000000000000000000000,7⟩,
  ⟨[9,9],0x4209,0x14410400000000000001d1c71c5145140000000000000000000000000,8⟩,
  ⟨[10,6],0x4524a,0x40000000000000000001c1862490000000000006da445104104180000000000000000000000000,5⟩,
  ⟨[10,7],0x418a,0x186189000000000000000005144104100000000000000000000000000,6⟩,
  ⟨[10,8],0x4189,0x446186000000000000000005145104100000000000000000000000000,7⟩,
  ⟨[10,9],0x3189,0x6186000000000000000005145144100000000000000000000000000,8⟩,
  ⟨[10,10],0x3148,0x4186000000000000000000145145100000000000000000000000000,9⟩,
  ⟨[11,6],0x418a,0x24b2cb000000000000000004106186180000000000000000000000000,5⟩,
  ⟨[11,7],0x3189,0x92cb000000000000000004104186180000000000000000000000000,6⟩,
  ⟨[11,8],0x3189,0x1924b000000000000000011104106180000000000000000000000000,7⟩,
  ⟨[11,9],0x2148,0x249000000000000000000104104180000000000000000000000000,8⟩,
  ⟨[11,10],0x1107,0x9000000000000000000004104100000000000000000000000000,9⟩,
  ⟨[11,11],0x1107,0x9000000000000000000005104100000000000000000000000000,10⟩,
  ⟨[12,5],0x118b,0x18000000000000000006189249240000000000000000000000000,4⟩,
  ⟨[12,6],0x218a,0x418000000000000000006186249240000000000000000000000000,5⟩,
  ⟨[12,7],0x148,0x186189240000000000000000000000000,6⟩]
def gateData3 : Array RowGate := #[
  ⟨[12,8],0x2148,0x2d0000000000000000000106186240000000000000000000000000,7⟩,
  ⟨[12,9],0x6,0x0,8⟩,
  ⟨[12,10],0x6,0x0,9⟩,
  ⟨[12,11],0x5,0x0,10⟩,
  ⟨[12,12],0x5,0x0,11⟩,
  ⟨[13,5],0x7,0x0,4⟩,
  ⟨[13,6],0x7,0x0,5⟩,
  ⟨[13,7],0x6,0x0,6⟩,
  ⟨[13,8],0x6,0x0,7⟩,
  ⟨[13,9],0x6,0x0,8⟩,
  ⟨[13,10],0x5,0x0,9⟩,
  ⟨[13,11],0x5,0x0,10⟩,
  ⟨[13,12],0x5,0x0,11⟩,
  ⟨[13,13],0x5,0x0,12⟩,
  ⟨[14,4],0x7,0x0,3⟩,
  ⟨[14,5],0x7,0x0,4⟩]
def gateData4 : Array RowGate := #[
  ⟨[14,6],0x6,0x0,5⟩,
  ⟨[14,7],0x6,0x0,6⟩,
  ⟨[14,8],0x6,0x0,7⟩,
  ⟨[14,9],0x5,0x0,8⟩,
  ⟨[14,10],0x5,0x0,9⟩,
  ⟨[14,11],0x5,0x0,10⟩,
  ⟨[14,12],0x5,0x0,11⟩,
  ⟨[14,13],0x4,0x0,12⟩,
  ⟨[14,14],0x4,0x0,13⟩,
  ⟨[15,4],0x7,0x0,3⟩,
  ⟨[15,5],0x6,0x0,4⟩,
  ⟨[15,6],0x6,0x0,5⟩,
  ⟨[15,7],0x6,0x0,6⟩,
  ⟨[15,8],0x5,0x0,7⟩,
  ⟨[15,9],0x5,0x0,8⟩,
  ⟨[15,10],0x5,0x0,9⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,11],0x5,0x0,10⟩,
  ⟨[15,12],0x1,0x0,11⟩,
  ⟨[15,13],0x1,0x0,12⟩,
  ⟨[15,14],0x1,0x0,13⟩,
  ⟨[15,15],0x1,0x0,14⟩,
  ⟨[16,4],0x6,0x0,3⟩,
  ⟨[16,5],0x6,0x0,4⟩,
  ⟨[16,6],0x6,0x0,5⟩,
  ⟨[16,7],0x5,0x0,6⟩,
  ⟨[16,8],0x5,0x0,7⟩,
  ⟨[16,9],0x1,0x0,8⟩,
  ⟨[16,10],0x1,0x0,9⟩,
  ⟨[16,11],0x1,0x0,10⟩,
  ⟨[16,12],0x1,0x0,11⟩,
  ⟨[16,13],0x1,0x0,12⟩,
  ⟨[16,14],0x1,0x0,13⟩]
def gateData6 : Array RowGate := #[
  ⟨[16,15],0x1,0x0,14⟩,
  ⟨[16,16],0x1,0x0,15⟩,
  ⟨[17,4],0x6,0x0,3⟩,
  ⟨[17,5],0x6,0x0,4⟩,
  ⟨[17,6],0x1,0x0,5⟩,
  ⟨[17,7],0x1,0x0,6⟩,
  ⟨[17,8],0x1,0x0,7⟩,
  ⟨[17,9],0x1,0x0,8⟩,
  ⟨[17,10],0x1,0x0,9⟩,
  ⟨[17,11],0x1,0x0,10⟩,
  ⟨[17,12],0x1,0x0,11⟩,
  ⟨[17,13],0x1,0x0,12⟩,
  ⟨[17,14],0x1,0x0,13⟩,
  ⟨[17,15],0x1,0x0,14⟩,
  ⟨[17,16],0x1,0x0,15⟩,
  ⟨[17,17],0x1,0x0,16⟩]
def gateData7 : Array RowGate := #[
  ⟨[18,4],0x1,0x0,3⟩,
  ⟨[18,5],0x1,0x0,4⟩,
  ⟨[18,6],0x1,0x0,5⟩,
  ⟨[18,7],0x1,0x0,6⟩,
  ⟨[18,8],0x1,0x0,7⟩,
  ⟨[18,9],0x1,0x0,8⟩,
  ⟨[18,10],0x1,0x0,9⟩,
  ⟨[18,11],0x1,0x0,10⟩,
  ⟨[18,12],0x1,0x0,11⟩,
  ⟨[18,13],0x1,0x0,12⟩,
  ⟨[18,14],0x1,0x0,13⟩,
  ⟨[18,15],0x1,0x0,14⟩,
  ⟨[18,16],0x1,0x0,15⟩,
  ⟨[18,17],0x1,0x0,16⟩,
  ⟨[18,18],0x1,0x0,17⟩,
  ⟨[19,3],0x1,0x0,2⟩]
def gateData8 : Array RowGate := #[
  ⟨[19,4],0x1,0x0,3⟩,
  ⟨[19,5],0x1,0x0,4⟩,
  ⟨[19,6],0x1,0x0,5⟩,
  ⟨[19,7],0x1,0x0,6⟩,
  ⟨[19,8],0x1,0x0,7⟩,
  ⟨[19,9],0x1,0x0,8⟩,
  ⟨[19,10],0x1,0x0,9⟩,
  ⟨[19,11],0x1,0x0,10⟩,
  ⟨[19,12],0x1,0x0,11⟩,
  ⟨[19,13],0x1,0x0,12⟩,
  ⟨[19,14],0x1,0x0,13⟩,
  ⟨[19,15],0x1,0x0,14⟩,
  ⟨[19,16],0x1,0x0,15⟩,
  ⟨[19,17],0x1,0x0,16⟩,
  ⟨[19,18],0x1,0x0,17⟩,
  ⟨[20,3],0x1,0x0,2⟩]
def gateData9 : Array RowGate := #[
  ⟨[20,4],0x1,0x0,3⟩,
  ⟨[20,5],0x1,0x0,4⟩,
  ⟨[20,6],0x1,0x0,5⟩,
  ⟨[20,7],0x1,0x0,6⟩,
  ⟨[20,8],0x1,0x0,7⟩,
  ⟨[20,9],0x1,0x0,8⟩,
  ⟨[20,10],0x1,0x0,9⟩,
  ⟨[20,11],0x1,0x0,10⟩,
  ⟨[20,12],0x1,0x0,11⟩,
  ⟨[20,13],0x1,0x0,12⟩,
  ⟨[20,14],0x1,0x0,13⟩,
  ⟨[20,15],0x1,0x0,14⟩,
  ⟨[20,16],0x1,0x0,15⟩,
  ⟨[21,3],0x1,0x0,2⟩,
  ⟨[21,4],0x1,0x0,3⟩,
  ⟨[21,5],0x1,0x0,4⟩]
def gateData10 : Array RowGate := #[
  ⟨[21,6],0x1,0x0,5⟩,
  ⟨[21,7],0x1,0x0,6⟩,
  ⟨[21,8],0x1,0x0,7⟩,
  ⟨[21,9],0x1,0x0,8⟩,
  ⟨[21,10],0x1,0x0,9⟩,
  ⟨[21,11],0x1,0x0,10⟩,
  ⟨[21,12],0x1,0x0,11⟩,
  ⟨[21,13],0x1,0x0,12⟩,
  ⟨[21,14],0x1,0x0,13⟩,
  ⟨[22,3],0x1,0x0,2⟩,
  ⟨[22,4],0x1,0x0,3⟩,
  ⟨[22,5],0x1,0x0,4⟩,
  ⟨[22,6],0x1,0x0,5⟩,
  ⟨[22,7],0x1,0x0,6⟩,
  ⟨[22,8],0x1,0x0,7⟩,
  ⟨[22,9],0x1,0x0,8⟩]
def gateData11 : Array RowGate := #[
  ⟨[22,10],0x1,0x0,9⟩,
  ⟨[22,11],0x1,0x0,10⟩,
  ⟨[22,12],0x1,0x0,11⟩,
  ⟨[23,3],0x1,0x0,2⟩,
  ⟨[23,4],0x1,0x0,3⟩,
  ⟨[23,5],0x1,0x0,4⟩,
  ⟨[23,6],0x1,0x0,5⟩,
  ⟨[23,7],0x1,0x0,6⟩,
  ⟨[23,8],0x1,0x0,7⟩,
  ⟨[23,9],0x1,0x0,8⟩,
  ⟨[23,10],0x1,0x0,9⟩,
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩,
  ⟨[24,5],0x1,0x0,4⟩,
  ⟨[24,6],0x1,0x0,5⟩,
  ⟨[24,7],0x1,0x0,6⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,8],0x1,0x0,7⟩,
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[25,6],0x1,0x0,5⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩,
  ⟨[28,28],0x1,0x0,27⟩,
  ⟨[29,27],0x1,0x0,26⟩,
  ⟨[30,26],0x1,0x0,25⟩,
  ⟨[31,25],0x1,0x0,24⟩,
  ⟨[32,24],0x1,0x0,23⟩,
  ⟨[33,23],0x1,0x0,22⟩,
  ⟨[34,22],0x1,0x0,21⟩,
  ⟨[35,21],0x1,0x0,20⟩,
  ⟨[36,20],0x1,0x0,19⟩]
def gateData13 : Array RowGate := #[
  ⟨[37,19],0x1,0x0,18⟩,
  ⟨[38,18],0x1,0x0,17⟩,
  ⟨[39,17],0x1,0x0,16⟩,
  ⟨[40,16],0x1,0x0,15⟩,
  ⟨[41,15],0x1,0x0,14⟩,
  ⟨[42,14],0x1,0x0,13⟩,
  ⟨[43,13],0x1,0x0,12⟩,
  ⟨[44,12],0x1,0x0,11⟩,
  ⟨[45,11],0x1,0x0,10⟩,
  ⟨[46,10],0x1,0x0,9⟩,
  ⟨[47,9],0x1,0x0,8⟩,
  ⟨[48,8],0x1,0x0,7⟩,
  ⟨[49,7],0x1,0x0,6⟩,
  ⟨[50,6],0x1,0x0,5⟩,
  ⟨[51,5],0x1,0x0,4⟩,
  ⟨[52,4],0x1,0x0,3⟩]
def gateData14 : Array RowGate := #[
  ⟨[53,3],0x1,0x0,2⟩,
  ⟨[54,2],0x1,0x0,1⟩,
  ⟨[8,8,7],0x1147,0x700000000000000000038f28a1c0000000000000002082000000,29⟩,
  ⟨[8,8,8],0x1147,0x70000000000000000005d728a280000000000000002002000000,30⟩,
  ⟨[9,8,7],0xc6,0x3c71c0000000000000000082000000,29⟩,
  ⟨[9,8,8],0xc6,0x2871c0000000000000000082000000,30⟩,
  ⟨[9,9,7],0xc6,0x3871c0000000000000000082080000,31⟩,
  ⟨[9,9,8],0xc5,0x38a1c0000000000000000002080000,32⟩,
  ⟨[9,9,9],0xc5,0x38a280000000000000000002080000,33⟩,
  ⟨[10,8,7],0xc5,0x347140000000000000000002000000,29⟩,
  ⟨[10,8,8],0xc5,0x3c71c0000000000000000002000000,30⟩,
  ⟨[10,9,7],0xc5,0x5871c0000000000000000002080000,31⟩,
  ⟨[10,9,8],0x4,0x80000,32⟩,
  ⟨[10,9,9],0x4,0x80000,33⟩,
  ⟨[10,10,6],0xc5,0x5871c0000000000000000002080000,34⟩,
  ⟨[10,10,7],0x4,0x80000,35⟩]
def gateData15 : Array RowGate := #[
  ⟨[10,10,8],0x4,0x80000,36⟩,
  ⟨[10,10,9],0x4,0x80000,37⟩,
  ⟨[10,10,10],0x4,0x80000,38⟩,
  ⟨[11,8,7],0x5,0x2000000,29⟩,
  ⟨[11,8,8],0x4,0x0,30⟩,
  ⟨[11,9,7],0x4,0x80000,31⟩,
  ⟨[11,9,8],0x4,0x80000,32⟩,
  ⟨[11,9,9],0x4,0x80000,33⟩,
  ⟨[11,10,6],0x4,0x80000,34⟩,
  ⟨[11,10,7],0x4,0x80000,35⟩,
  ⟨[11,10,8],0x4,0x80000,36⟩,
  ⟨[11,10,9],0x4,0x80000,37⟩,
  ⟨[11,10,10],0x3,0x0,38⟩,
  ⟨[11,11,6],0x4,0x80000,39⟩,
  ⟨[11,11,7],0x4,0x80000,40⟩,
  ⟨[11,11,8],0x4,0x80000,41⟩]
def gateData16 : Array RowGate := #[
  ⟨[11,11,9],0x3,0x2000,42⟩,
  ⟨[11,11,10],0x3,0x2000,43⟩,
  ⟨[11,11,11],0x3,0x2000,44⟩,
  ⟨[12,8,7],0x4,0x0,29⟩,
  ⟨[12,8,8],0x4,0x0,30⟩,
  ⟨[12,9,7],0x4,0x80000,31⟩,
  ⟨[12,9,8],0x4,0x80000,32⟩,
  ⟨[12,9,9],0x4,0x80000,33⟩,
  ⟨[12,10,6],0x4,0x80000,34⟩,
  ⟨[12,10,7],0x4,0x80000,35⟩,
  ⟨[12,10,8],0x4,0x80000,36⟩,
  ⟨[12,10,9],0x3,0x0,37⟩,
  ⟨[12,10,10],0x3,0x0,38⟩,
  ⟨[12,11,6],0x4,0x80000,39⟩,
  ⟨[12,11,7],0x4,0x82000,40⟩,
  ⟨[12,11,8],0x3,0x0,41⟩]
def gateData17 : Array RowGate := #[
  ⟨[12,11,9],0x3,0x2000,42⟩,
  ⟨[12,11,10],0x1,0x0,43⟩,
  ⟨[12,11,11],0x1,0x0,44⟩,
  ⟨[12,12,5],0x4,0x54c000,45⟩,
  ⟨[12,12,6],0x4,0x302000,46⟩,
  ⟨[12,12,7],0x3,0xc000,47⟩,
  ⟨[12,12,8],0x3,0x2000,48⟩,
  ⟨[12,12,9],0x1,0x0,49⟩,
  ⟨[12,12,10],0x1,0x0,50⟩,
  ⟨[12,12,11],0x1,0x0,51⟩,
  ⟨[12,12,12],0x1,0x0,52⟩,
  ⟨[13,8,7],0x4,0x0,29⟩,
  ⟨[13,8,8],0x4,0x0,30⟩,
  ⟨[13,9,7],0x4,0x80000,31⟩,
  ⟨[13,9,8],0x4,0x80000,32⟩,
  ⟨[13,9,9],0x1,0x0,33⟩]
def gateData18 : Array RowGate := #[
  ⟨[13,10,6],0x4,0x80000,34⟩,
  ⟨[13,10,7],0x4,0x300000,35⟩,
  ⟨[13,10,8],0x1,0x0,36⟩,
  ⟨[13,10,9],0x1,0x0,37⟩,
  ⟨[13,10,10],0x1,0x0,38⟩,
  ⟨[13,11,6],0x4,0x300000,39⟩,
  ⟨[13,11,7],0x1,0x0,40⟩,
  ⟨[13,11,8],0x1,0x0,41⟩,
  ⟨[13,11,9],0x1,0x0,42⟩,
  ⟨[13,11,10],0x1,0x0,43⟩,
  ⟨[13,11,11],0x1,0x0,44⟩,
  ⟨[13,12,5],0x4,0x54c000,45⟩,
  ⟨[13,12,6],0x1,0x0,46⟩,
  ⟨[13,12,7],0x1,0x0,47⟩,
  ⟨[13,12,8],0x1,0x0,48⟩,
  ⟨[13,12,9],0x1,0x0,49⟩]
def gateData19 : Array RowGate := #[
  ⟨[13,12,10],0x1,0x0,50⟩,
  ⟨[13,12,11],0x1,0x0,51⟩,
  ⟨[13,12,12],0x1,0x0,52⟩,
  ⟨[13,13,5],0x1,0x0,53⟩,
  ⟨[13,13,6],0x1,0x0,54⟩,
  ⟨[13,13,7],0x1,0x0,55⟩,
  ⟨[13,13,8],0x1,0x0,56⟩,
  ⟨[13,13,9],0x1,0x0,57⟩,
  ⟨[13,13,10],0x1,0x0,58⟩,
  ⟨[13,13,11],0x1,0x0,59⟩,
  ⟨[13,13,12],0x1,0x0,60⟩,
  ⟨[13,13,13],0x1,0x0,61⟩,
  ⟨[14,8,7],0x1,0x0,29⟩,
  ⟨[14,8,8],0x1,0x0,30⟩,
  ⟨[14,9,7],0x1,0x0,31⟩,
  ⟨[14,9,8],0x1,0x0,32⟩]
def gateData20 : Array RowGate := #[
  ⟨[14,9,9],0x1,0x0,33⟩,
  ⟨[14,10,6],0x1,0x0,34⟩,
  ⟨[14,10,7],0x1,0x0,35⟩,
  ⟨[14,10,8],0x1,0x0,36⟩,
  ⟨[14,10,9],0x1,0x0,37⟩,
  ⟨[14,10,10],0x1,0x0,38⟩,
  ⟨[14,11,6],0x1,0x0,39⟩,
  ⟨[14,11,7],0x1,0x0,40⟩,
  ⟨[14,11,8],0x1,0x0,41⟩,
  ⟨[14,11,9],0x1,0x0,42⟩,
  ⟨[14,11,10],0x1,0x0,43⟩,
  ⟨[14,11,11],0x1,0x0,44⟩,
  ⟨[14,12,5],0x1,0x0,45⟩,
  ⟨[14,12,6],0x1,0x0,46⟩,
  ⟨[14,12,7],0x1,0x0,47⟩,
  ⟨[14,12,8],0x1,0x0,48⟩]
def gateData21 : Array RowGate := #[
  ⟨[14,12,9],0x1,0x0,49⟩,
  ⟨[14,12,10],0x1,0x0,50⟩,
  ⟨[14,12,11],0x1,0x0,51⟩,
  ⟨[14,12,12],0x1,0x0,52⟩,
  ⟨[14,13,5],0x1,0x0,53⟩,
  ⟨[14,13,6],0x1,0x0,54⟩,
  ⟨[14,13,7],0x1,0x0,55⟩,
  ⟨[14,13,8],0x1,0x0,56⟩,
  ⟨[14,13,9],0x1,0x0,57⟩,
  ⟨[14,13,10],0x1,0x0,58⟩,
  ⟨[14,13,11],0x1,0x0,59⟩,
  ⟨[14,13,12],0x1,0x0,60⟩,
  ⟨[14,13,13],0x1,0x0,61⟩,
  ⟨[14,14,4],0x1,0x0,62⟩,
  ⟨[14,14,5],0x1,0x0,63⟩,
  ⟨[14,14,6],0x1,0x0,64⟩]
def gateData22 : Array RowGate := #[
  ⟨[14,14,7],0x1,0x0,65⟩,
  ⟨[14,14,8],0x1,0x0,66⟩,
  ⟨[14,14,9],0x1,0x0,67⟩,
  ⟨[14,14,10],0x1,0x0,68⟩,
  ⟨[14,14,11],0x1,0x0,69⟩,
  ⟨[14,14,12],0x1,0x0,70⟩,
  ⟨[14,14,13],0x1,0x0,71⟩,
  ⟨[14,14,14],0x1,0x0,72⟩,
  ⟨[15,8,7],0x1,0x0,29⟩,
  ⟨[15,8,8],0x1,0x0,30⟩,
  ⟨[15,9,7],0x1,0x0,31⟩,
  ⟨[15,9,8],0x1,0x0,32⟩,
  ⟨[15,9,9],0x1,0x0,33⟩,
  ⟨[15,10,6],0x1,0x0,34⟩,
  ⟨[15,10,7],0x1,0x0,35⟩,
  ⟨[15,10,8],0x1,0x0,36⟩]
def gateData23 : Array RowGate := #[
  ⟨[15,10,9],0x1,0x0,37⟩,
  ⟨[15,10,10],0x1,0x0,38⟩,
  ⟨[15,11,6],0x1,0x0,39⟩,
  ⟨[15,11,7],0x1,0x0,40⟩,
  ⟨[15,11,8],0x1,0x0,41⟩,
  ⟨[15,11,9],0x1,0x0,42⟩,
  ⟨[15,11,10],0x1,0x0,43⟩,
  ⟨[15,11,11],0x1,0x0,44⟩,
  ⟨[15,12,5],0x1,0x0,45⟩,
  ⟨[15,12,6],0x1,0x0,46⟩,
  ⟨[15,12,7],0x1,0x0,47⟩,
  ⟨[15,12,8],0x1,0x0,48⟩,
  ⟨[15,12,9],0x1,0x0,49⟩,
  ⟨[15,12,10],0x1,0x0,50⟩,
  ⟨[15,12,11],0x1,0x0,51⟩,
  ⟨[15,12,12],0x1,0x0,52⟩]
def gateData24 : Array RowGate := #[
  ⟨[15,13,5],0x1,0x0,53⟩,
  ⟨[15,13,6],0x1,0x0,54⟩,
  ⟨[15,13,7],0x1,0x0,55⟩,
  ⟨[15,13,8],0x1,0x0,56⟩,
  ⟨[15,13,9],0x1,0x0,57⟩,
  ⟨[15,13,10],0x1,0x0,58⟩,
  ⟨[15,13,11],0x1,0x0,59⟩,
  ⟨[15,13,12],0x1,0x0,60⟩,
  ⟨[15,13,13],0x1,0x0,61⟩,
  ⟨[15,14,4],0x1,0x0,62⟩,
  ⟨[15,14,5],0x1,0x0,63⟩,
  ⟨[15,14,6],0x1,0x0,64⟩,
  ⟨[15,14,7],0x1,0x0,65⟩,
  ⟨[15,14,8],0x1,0x0,66⟩,
  ⟨[15,14,9],0x1,0x0,67⟩,
  ⟨[15,14,10],0x1,0x0,68⟩]
def gateData25 : Array RowGate := #[
  ⟨[15,14,11],0x1,0x0,69⟩,
  ⟨[15,14,12],0x1,0x0,70⟩,
  ⟨[15,15,4],0x1,0x0,73⟩,
  ⟨[15,15,5],0x1,0x0,74⟩,
  ⟨[15,15,6],0x1,0x0,75⟩,
  ⟨[15,15,7],0x1,0x0,76⟩,
  ⟨[15,15,8],0x1,0x0,77⟩,
  ⟨[15,15,9],0x1,0x0,78⟩,
  ⟨[15,15,10],0x1,0x0,79⟩,
  ⟨[15,15,11],0x1,0x0,80⟩,
  ⟨[16,8,7],0x1,0x0,29⟩,
  ⟨[16,8,8],0x1,0x0,30⟩,
  ⟨[16,9,7],0x1,0x0,31⟩,
  ⟨[16,9,8],0x1,0x0,32⟩,
  ⟨[16,9,9],0x1,0x0,33⟩,
  ⟨[16,10,6],0x1,0x0,34⟩]
def gateData26 : Array RowGate := #[
  ⟨[16,10,7],0x1,0x0,35⟩,
  ⟨[16,10,8],0x1,0x0,36⟩,
  ⟨[16,10,9],0x1,0x0,37⟩,
  ⟨[16,10,10],0x1,0x0,38⟩,
  ⟨[16,11,6],0x1,0x0,39⟩,
  ⟨[16,11,7],0x1,0x0,40⟩,
  ⟨[16,11,8],0x1,0x0,41⟩,
  ⟨[16,11,9],0x1,0x0,42⟩,
  ⟨[16,11,10],0x1,0x0,43⟩,
  ⟨[16,11,11],0x1,0x0,44⟩,
  ⟨[16,12,5],0x1,0x0,45⟩,
  ⟨[16,12,6],0x1,0x0,46⟩,
  ⟨[16,12,7],0x1,0x0,47⟩,
  ⟨[16,12,8],0x1,0x0,48⟩,
  ⟨[16,12,9],0x1,0x0,49⟩,
  ⟨[16,12,10],0x1,0x0,50⟩]
def gateData27 : Array RowGate := #[
  ⟨[16,12,11],0x1,0x0,51⟩,
  ⟨[16,12,12],0x1,0x0,52⟩,
  ⟨[16,13,5],0x1,0x0,53⟩,
  ⟨[16,13,6],0x1,0x0,54⟩,
  ⟨[16,13,7],0x1,0x0,55⟩,
  ⟨[16,13,8],0x1,0x0,56⟩,
  ⟨[16,13,9],0x1,0x0,57⟩,
  ⟨[16,13,10],0x1,0x0,58⟩,
  ⟨[16,13,11],0x1,0x0,59⟩,
  ⟨[16,14,4],0x1,0x0,62⟩,
  ⟨[16,14,5],0x1,0x0,63⟩,
  ⟨[16,14,6],0x1,0x0,64⟩,
  ⟨[16,14,7],0x1,0x0,65⟩,
  ⟨[16,14,8],0x1,0x0,66⟩,
  ⟨[16,14,9],0x1,0x0,67⟩,
  ⟨[16,14,10],0x1,0x0,68⟩]
def gateData28 : Array RowGate := #[
  ⟨[16,15,4],0x1,0x0,73⟩,
  ⟨[16,15,5],0x1,0x0,74⟩,
  ⟨[16,15,6],0x1,0x0,75⟩,
  ⟨[16,15,7],0x1,0x0,76⟩,
  ⟨[16,15,8],0x1,0x0,77⟩,
  ⟨[16,15,9],0x1,0x0,78⟩,
  ⟨[16,16,4],0x1,0x0,85⟩,
  ⟨[16,16,5],0x1,0x0,86⟩,
  ⟨[16,16,6],0x1,0x0,87⟩,
  ⟨[16,16,7],0x1,0x0,88⟩,
  ⟨[16,16,8],0x1,0x0,89⟩,
  ⟨[17,8,7],0x1,0x0,29⟩,
  ⟨[17,8,8],0x1,0x0,30⟩,
  ⟨[17,9,7],0x1,0x0,31⟩,
  ⟨[17,9,8],0x1,0x0,32⟩,
  ⟨[17,9,9],0x1,0x0,33⟩]
def gateData29 : Array RowGate := #[
  ⟨[17,10,6],0x1,0x0,34⟩,
  ⟨[17,10,7],0x1,0x0,35⟩,
  ⟨[17,10,8],0x1,0x0,36⟩,
  ⟨[17,10,9],0x1,0x0,37⟩,
  ⟨[17,10,10],0x1,0x0,38⟩,
  ⟨[17,11,6],0x1,0x0,39⟩,
  ⟨[17,11,7],0x1,0x0,40⟩,
  ⟨[17,11,8],0x1,0x0,41⟩,
  ⟨[17,11,9],0x1,0x0,42⟩,
  ⟨[17,11,10],0x1,0x0,43⟩,
  ⟨[17,11,11],0x1,0x0,44⟩,
  ⟨[17,12,5],0x1,0x0,45⟩,
  ⟨[17,12,6],0x1,0x0,46⟩,
  ⟨[17,12,7],0x1,0x0,47⟩,
  ⟨[17,12,8],0x1,0x0,48⟩,
  ⟨[17,12,9],0x1,0x0,49⟩]
def gateData30 : Array RowGate := #[
  ⟨[17,12,10],0x1,0x0,50⟩,
  ⟨[17,13,5],0x1,0x0,53⟩,
  ⟨[17,13,6],0x1,0x0,54⟩,
  ⟨[17,13,7],0x1,0x0,55⟩,
  ⟨[17,13,8],0x1,0x0,56⟩,
  ⟨[17,13,9],0x1,0x0,57⟩,
  ⟨[17,14,4],0x1,0x0,62⟩,
  ⟨[17,14,5],0x1,0x0,63⟩,
  ⟨[17,14,6],0x1,0x0,64⟩,
  ⟨[17,14,7],0x1,0x0,65⟩,
  ⟨[17,14,8],0x1,0x0,66⟩,
  ⟨[17,15,4],0x1,0x0,73⟩,
  ⟨[17,15,5],0x1,0x0,74⟩,
  ⟨[17,15,6],0x1,0x0,75⟩,
  ⟨[17,15,7],0x1,0x0,76⟩,
  ⟨[17,16,4],0x1,0x0,85⟩]
def gateData31 : Array RowGate := #[
  ⟨[17,16,5],0x1,0x0,86⟩,
  ⟨[17,16,6],0x1,0x0,87⟩,
  ⟨[17,17,4],0x1,0x0,98⟩,
  ⟨[17,17,5],0x1,0x0,99⟩,
  ⟨[18,8,7],0x1,0x0,29⟩,
  ⟨[18,8,8],0x1,0x0,30⟩,
  ⟨[18,9,7],0x1,0x0,31⟩,
  ⟨[18,9,8],0x1,0x0,32⟩,
  ⟨[18,9,9],0x1,0x0,33⟩,
  ⟨[18,10,6],0x1,0x0,34⟩,
  ⟨[18,10,7],0x1,0x0,35⟩,
  ⟨[18,10,8],0x1,0x0,36⟩,
  ⟨[18,10,9],0x1,0x0,37⟩,
  ⟨[18,10,10],0x1,0x0,38⟩,
  ⟨[18,11,6],0x1,0x0,39⟩,
  ⟨[18,11,7],0x1,0x0,40⟩]
def gateData32 : Array RowGate := #[
  ⟨[18,11,8],0x1,0x0,41⟩,
  ⟨[18,11,9],0x1,0x0,42⟩,
  ⟨[18,12,5],0x1,0x0,45⟩,
  ⟨[18,12,6],0x1,0x0,46⟩,
  ⟨[18,12,7],0x1,0x0,47⟩,
  ⟨[18,12,8],0x1,0x0,48⟩,
  ⟨[18,13,5],0x1,0x0,53⟩,
  ⟨[18,13,6],0x1,0x0,54⟩,
  ⟨[18,13,7],0x1,0x0,55⟩,
  ⟨[18,14,4],0x1,0x0,62⟩,
  ⟨[18,14,5],0x1,0x0,63⟩,
  ⟨[18,14,6],0x1,0x0,64⟩,
  ⟨[18,15,4],0x1,0x0,73⟩,
  ⟨[18,15,5],0x1,0x0,74⟩,
  ⟨[18,16,4],0x1,0x0,85⟩,
  ⟨[19,8,7],0x1,0x0,29⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,8,8],0x1,0x0,30⟩,
  ⟨[19,9,7],0x1,0x0,31⟩,
  ⟨[19,9,8],0x1,0x0,32⟩,
  ⟨[19,9,9],0x1,0x0,33⟩,
  ⟨[19,10,6],0x1,0x0,34⟩,
  ⟨[19,10,7],0x1,0x0,35⟩,
  ⟨[19,10,8],0x1,0x0,36⟩,
  ⟨[19,11,6],0x1,0x0,39⟩,
  ⟨[19,11,7],0x1,0x0,40⟩,
  ⟨[19,12,5],0x1,0x0,45⟩,
  ⟨[19,12,6],0x1,0x0,46⟩,
  ⟨[19,13,5],0x1,0x0,53⟩,
  ⟨[19,14,4],0x1,0x0,62⟩,
  ⟨[19,19,18],0x1,0x0,142⟩,
  ⟨[20,8,7],0x1,0x0,29⟩,
  ⟨[20,8,8],0x1,0x0,30⟩]
def gateData34 : Array RowGate := #[
  ⟨[20,9,7],0x1,0x0,31⟩,
  ⟨[20,10,6],0x1,0x0,34⟩,
  ⟨[20,18,18],0x1,0x0,126⟩,
  ⟨[20,19,17],0x1,0x0,141⟩,
  ⟨[20,20,16],0x1,0x0,156⟩,
  ⟨[21,18,17],0x1,0x0,125⟩,
  ⟨[21,19,16],0x1,0x0,140⟩,
  ⟨[21,20,15],0x1,0x0,155⟩,
  ⟨[21,21,14],0x1,0x0,168⟩,
  ⟨[22,17,17],0x1,0x0,111⟩,
  ⟨[22,18,16],0x1,0x0,124⟩,
  ⟨[22,19,15],0x1,0x0,139⟩,
  ⟨[22,20,14],0x1,0x0,154⟩,
  ⟨[22,21,13],0x1,0x0,167⟩,
  ⟨[22,22,12],0x1,0x0,178⟩,
  ⟨[23,17,16],0x1,0x0,110⟩]
def gateData35 : Array RowGate := #[
  ⟨[23,18,15],0x1,0x0,123⟩,
  ⟨[23,19,14],0x1,0x0,138⟩,
  ⟨[23,20,13],0x1,0x0,153⟩,
  ⟨[23,21,12],0x1,0x0,166⟩,
  ⟨[23,22,11],0x1,0x0,177⟩,
  ⟨[23,23,10],0x1,0x0,186⟩,
  ⟨[24,16,16],0x1,0x0,97⟩,
  ⟨[24,17,15],0x1,0x0,109⟩,
  ⟨[24,18,14],0x1,0x0,122⟩,
  ⟨[24,19,13],0x1,0x0,137⟩,
  ⟨[24,20,12],0x1,0x0,152⟩,
  ⟨[24,21,11],0x1,0x0,165⟩,
  ⟨[24,22,10],0x1,0x0,176⟩,
  ⟨[24,23,9],0x1,0x0,185⟩,
  ⟨[24,24,8],0x1,0x0,192⟩,
  ⟨[25,16,15],0x1,0x0,96⟩]
def gateData36 : Array RowGate := #[
  ⟨[25,17,14],0x1,0x0,108⟩,
  ⟨[25,18,13],0x1,0x0,121⟩,
  ⟨[25,19,12],0x1,0x0,136⟩,
  ⟨[25,20,11],0x1,0x0,151⟩,
  ⟨[25,21,10],0x1,0x0,164⟩,
  ⟨[25,22,9],0x1,0x0,175⟩,
  ⟨[25,23,8],0x1,0x0,184⟩,
  ⟨[25,24,7],0x1,0x0,191⟩,
  ⟨[25,25,6],0x1,0x0,196⟩,
  ⟨[26,15,15],0x1,0x0,84⟩,
  ⟨[26,16,14],0x1,0x0,95⟩,
  ⟨[26,17,13],0x1,0x0,107⟩,
  ⟨[26,18,12],0x1,0x0,120⟩,
  ⟨[26,19,11],0x1,0x0,135⟩,
  ⟨[26,20,10],0x1,0x0,150⟩,
  ⟨[26,21,9],0x1,0x0,163⟩]
def gateData37 : Array RowGate := #[
  ⟨[26,22,8],0x1,0x0,174⟩,
  ⟨[26,23,7],0x1,0x0,183⟩,
  ⟨[26,24,6],0x1,0x0,190⟩,
  ⟨[26,25,5],0x1,0x0,195⟩,
  ⟨[26,26,4],0x1,0x0,198⟩,
  ⟨[27,15,14],0x1,0x0,83⟩,
  ⟨[27,16,13],0x1,0x0,94⟩,
  ⟨[27,17,12],0x1,0x0,106⟩,
  ⟨[27,18,11],0x1,0x0,119⟩,
  ⟨[27,19,10],0x1,0x0,134⟩,
  ⟨[27,20,9],0x1,0x0,149⟩,
  ⟨[27,21,8],0x1,0x0,162⟩,
  ⟨[27,22,7],0x1,0x0,173⟩,
  ⟨[27,23,6],0x1,0x0,182⟩,
  ⟨[27,24,5],0x1,0x0,189⟩,
  ⟨[27,25,4],0x1,0x0,194⟩]
def gateData38 : Array RowGate := #[
  ⟨[27,26,3],0x1,0x0,197⟩,
  ⟨[28,14,14],0x1,0x0,72⟩,
  ⟨[28,15,13],0x1,0x0,82⟩,
  ⟨[28,16,12],0x1,0x0,93⟩,
  ⟨[28,17,11],0x1,0x0,105⟩,
  ⟨[28,18,10],0x1,0x0,118⟩,
  ⟨[28,19,9],0x1,0x0,133⟩,
  ⟨[28,20,8],0x1,0x0,148⟩,
  ⟨[28,21,7],0x1,0x0,161⟩,
  ⟨[28,22,6],0x1,0x0,172⟩,
  ⟨[28,23,5],0x1,0x0,181⟩,
  ⟨[28,24,4],0x1,0x0,188⟩,
  ⟨[28,25,3],0x1,0x0,193⟩,
  ⟨[29,14,13],0x1,0x0,71⟩,
  ⟨[29,15,12],0x1,0x0,81⟩,
  ⟨[29,16,11],0x1,0x0,92⟩]
def gateData39 : Array RowGate := #[
  ⟨[29,17,10],0x1,0x0,104⟩,
  ⟨[29,18,9],0x1,0x0,117⟩,
  ⟨[29,19,8],0x1,0x0,132⟩,
  ⟨[29,20,7],0x1,0x0,147⟩,
  ⟨[29,21,6],0x1,0x0,160⟩,
  ⟨[29,22,5],0x1,0x0,171⟩,
  ⟨[29,23,4],0x1,0x0,180⟩,
  ⟨[29,24,3],0x1,0x0,187⟩,
  ⟨[30,13,13],0x1,0x0,61⟩,
  ⟨[30,14,12],0x1,0x0,70⟩,
  ⟨[30,15,11],0x1,0x0,80⟩,
  ⟨[30,16,10],0x1,0x0,91⟩,
  ⟨[30,17,9],0x1,0x0,103⟩,
  ⟨[30,18,8],0x1,0x0,116⟩,
  ⟨[30,19,7],0x1,0x0,131⟩,
  ⟨[30,20,6],0x1,0x0,146⟩]
def gateData40 : Array RowGate := #[
  ⟨[30,21,5],0x1,0x0,159⟩,
  ⟨[30,22,4],0x1,0x0,170⟩,
  ⟨[30,23,3],0x1,0x0,179⟩,
  ⟨[31,13,12],0x1,0x0,60⟩,
  ⟨[31,14,11],0x1,0x0,69⟩,
  ⟨[31,15,10],0x1,0x0,79⟩,
  ⟨[31,16,9],0x1,0x0,90⟩,
  ⟨[31,17,8],0x1,0x0,102⟩,
  ⟨[31,18,7],0x1,0x0,115⟩,
  ⟨[31,19,6],0x1,0x0,130⟩,
  ⟨[31,20,5],0x1,0x0,145⟩,
  ⟨[31,21,4],0x1,0x0,158⟩,
  ⟨[31,22,3],0x1,0x0,169⟩,
  ⟨[32,12,12],0x1,0x0,52⟩,
  ⟨[32,13,11],0x1,0x0,59⟩,
  ⟨[32,14,10],0x1,0x0,68⟩]
def gateData41 : Array RowGate := #[
  ⟨[32,15,9],0x1,0x0,78⟩,
  ⟨[32,16,8],0x1,0x0,89⟩,
  ⟨[32,17,7],0x1,0x0,101⟩,
  ⟨[32,18,6],0x1,0x0,114⟩,
  ⟨[32,19,5],0x1,0x0,129⟩,
  ⟨[32,20,4],0x1,0x0,144⟩,
  ⟨[32,21,3],0x1,0x0,157⟩,
  ⟨[33,12,11],0x1,0x0,51⟩,
  ⟨[33,13,10],0x1,0x0,58⟩,
  ⟨[33,14,9],0x1,0x0,67⟩,
  ⟨[33,15,8],0x1,0x0,77⟩,
  ⟨[33,16,7],0x1,0x0,88⟩,
  ⟨[33,17,6],0x1,0x0,100⟩,
  ⟨[33,18,5],0x1,0x0,113⟩,
  ⟨[33,19,4],0x1,0x0,128⟩,
  ⟨[33,20,3],0x1,0x0,143⟩]
def gateData42 : Array RowGate := #[
  ⟨[34,11,11],0x1,0x0,44⟩,
  ⟨[34,12,10],0x1,0x0,50⟩,
  ⟨[34,13,9],0x1,0x0,57⟩,
  ⟨[34,14,8],0x1,0x0,66⟩,
  ⟨[34,15,7],0x1,0x0,76⟩,
  ⟨[34,16,6],0x1,0x0,87⟩,
  ⟨[34,17,5],0x1,0x0,99⟩,
  ⟨[34,18,4],0x1,0x0,112⟩,
  ⟨[34,19,3],0x1,0x0,127⟩,
  ⟨[35,11,10],0x1,0x0,43⟩,
  ⟨[35,12,9],0x1,0x0,49⟩,
  ⟨[35,13,8],0x1,0x0,56⟩,
  ⟨[35,14,7],0x1,0x0,65⟩,
  ⟨[35,15,6],0x1,0x0,75⟩,
  ⟨[35,16,5],0x1,0x0,86⟩,
  ⟨[35,17,4],0x1,0x0,98⟩]
def gateData43 : Array RowGate := #[
  ⟨[36,10,10],0x1,0x0,38⟩,
  ⟨[36,11,9],0x1,0x0,42⟩,
  ⟨[36,12,8],0x1,0x0,48⟩,
  ⟨[36,13,7],0x1,0x0,55⟩,
  ⟨[36,14,6],0x1,0x0,64⟩,
  ⟨[36,15,5],0x1,0x0,74⟩,
  ⟨[36,16,4],0x1,0x0,85⟩,
  ⟨[37,10,9],0x1,0x0,37⟩,
  ⟨[37,11,8],0x1,0x0,41⟩,
  ⟨[37,12,7],0x1,0x0,47⟩,
  ⟨[37,13,6],0x1,0x0,54⟩,
  ⟨[37,14,5],0x1,0x0,63⟩,
  ⟨[37,15,4],0x1,0x0,73⟩,
  ⟨[38,9,9],0x1,0x0,33⟩,
  ⟨[38,10,8],0x1,0x0,36⟩,
  ⟨[38,11,7],0x1,0x0,40⟩]
def gateData44 : Array RowGate := #[
  ⟨[38,12,6],0x1,0x0,46⟩,
  ⟨[38,13,5],0x1,0x0,53⟩,
  ⟨[38,14,4],0x1,0x0,62⟩,
  ⟨[39,9,8],0x1,0x0,32⟩,
  ⟨[39,10,7],0x1,0x0,35⟩,
  ⟨[39,11,6],0x1,0x0,39⟩,
  ⟨[39,12,5],0x1,0x0,45⟩,
  ⟨[40,8,8],0x1,0x0,30⟩,
  ⟨[40,9,7],0x1,0x0,31⟩,
  ⟨[40,10,6],0x1,0x0,34⟩,
  ⟨[41,8,7],0x1,0x0,29⟩,
  ⟨[8,8,8,7],0x84,0x144c0000000000000000000082000,226⟩,
  ⟨[8,8,8,8],0x84,0x144c0000000000000000000082000,227⟩,
  ⟨[9,8,8,7],0x3,0x2000,226⟩,
  ⟨[9,8,8,8],0x3,0x2000,227⟩,
  ⟨[9,9,8,7],0x3,0x2000,228⟩]
def gateData45 : Array RowGate := #[
  ⟨[9,9,8,8],0x3,0x2000,229⟩,
  ⟨[9,9,9,7],0x3,0x2000,230⟩,
  ⟨[9,9,9,8],0x2,0x0,231⟩,
  ⟨[9,9,9,9],0x2,0x0,232⟩,
  ⟨[10,8,8,7],0x3,0x2000,226⟩,
  ⟨[10,8,8,8],0x3,0x2000,227⟩,
  ⟨[10,9,8,7],0x3,0x2000,228⟩,
  ⟨[10,9,8,8],0x2,0x0,229⟩,
  ⟨[10,9,9,7],0x2,0x0,230⟩,
  ⟨[10,9,9,8],0x2,0x0,231⟩,
  ⟨[10,9,9,9],0x1,0x0,232⟩,
  ⟨[10,10,8,7],0x2,0x0,233⟩,
  ⟨[10,10,8,8],0x2,0x0,234⟩,
  ⟨[10,10,9,7],0x2,0x0,235⟩,
  ⟨[10,10,9,8],0x1,0x0,236⟩,
  ⟨[10,10,9,9],0x1,0x0,237⟩]
def gateData46 : Array RowGate := #[
  ⟨[10,10,10,6],0x2,0x0,238⟩,
  ⟨[10,10,10,7],0x1,0x0,239⟩,
  ⟨[10,10,10,8],0x1,0x0,240⟩,
  ⟨[10,10,10,9],0x1,0x0,241⟩,
  ⟨[10,10,10,10],0x1,0x0,242⟩,
  ⟨[11,8,8,7],0x3,0x2000,226⟩,
  ⟨[11,8,8,8],0x1,0x0,227⟩,
  ⟨[11,9,8,7],0x1,0x0,228⟩,
  ⟨[11,9,8,8],0x1,0x0,229⟩,
  ⟨[11,9,9,7],0x1,0x0,230⟩,
  ⟨[11,9,9,8],0x1,0x0,231⟩,
  ⟨[11,9,9,9],0x1,0x0,232⟩,
  ⟨[11,10,8,7],0x1,0x0,233⟩,
  ⟨[11,10,8,8],0x1,0x0,234⟩,
  ⟨[11,10,9,7],0x1,0x0,235⟩,
  ⟨[11,10,9,8],0x1,0x0,236⟩]
def gateData47 : Array RowGate := #[
  ⟨[11,10,9,9],0x1,0x0,237⟩,
  ⟨[11,10,10,6],0x1,0x0,238⟩,
  ⟨[11,10,10,7],0x1,0x0,239⟩,
  ⟨[11,10,10,8],0x1,0x0,240⟩,
  ⟨[11,10,10,9],0x1,0x0,241⟩,
  ⟨[11,10,10,10],0x1,0x0,242⟩,
  ⟨[11,11,8,7],0x1,0x0,243⟩,
  ⟨[11,11,8,8],0x1,0x0,244⟩,
  ⟨[11,11,9,7],0x1,0x0,245⟩,
  ⟨[11,11,9,8],0x1,0x0,246⟩,
  ⟨[11,11,9,9],0x1,0x0,247⟩,
  ⟨[11,11,10,6],0x1,0x0,248⟩,
  ⟨[11,11,10,7],0x1,0x0,249⟩,
  ⟨[11,11,10,8],0x1,0x0,250⟩,
  ⟨[11,11,10,9],0x1,0x0,251⟩,
  ⟨[11,11,10,10],0x1,0x0,252⟩]
def gateData48 : Array RowGate := #[
  ⟨[11,11,11,6],0x1,0x0,253⟩,
  ⟨[11,11,11,7],0x1,0x0,254⟩,
  ⟨[11,11,11,8],0x1,0x0,255⟩,
  ⟨[11,11,11,9],0x1,0x0,256⟩,
  ⟨[11,11,11,10],0x1,0x0,257⟩,
  ⟨[11,11,11,11],0x1,0x0,258⟩,
  ⟨[12,8,8,7],0x1,0x0,226⟩,
  ⟨[12,8,8,8],0x1,0x0,227⟩,
  ⟨[12,9,8,7],0x1,0x0,228⟩,
  ⟨[12,9,8,8],0x1,0x0,229⟩,
  ⟨[12,9,9,7],0x1,0x0,230⟩,
  ⟨[12,9,9,8],0x1,0x0,231⟩,
  ⟨[12,9,9,9],0x1,0x0,232⟩,
  ⟨[12,10,8,7],0x1,0x0,233⟩,
  ⟨[12,10,8,8],0x1,0x0,234⟩,
  ⟨[12,10,9,7],0x1,0x0,235⟩]
def gateData49 : Array RowGate := #[
  ⟨[12,10,9,8],0x1,0x0,236⟩,
  ⟨[12,10,9,9],0x1,0x0,237⟩,
  ⟨[12,10,10,6],0x1,0x0,238⟩,
  ⟨[12,10,10,7],0x1,0x0,239⟩,
  ⟨[12,10,10,8],0x1,0x0,240⟩,
  ⟨[12,10,10,9],0x1,0x0,241⟩,
  ⟨[12,10,10,10],0x1,0x0,242⟩,
  ⟨[12,11,8,7],0x1,0x0,243⟩,
  ⟨[12,11,8,8],0x1,0x0,244⟩,
  ⟨[12,11,9,7],0x1,0x0,245⟩,
  ⟨[12,11,9,8],0x1,0x0,246⟩,
  ⟨[12,11,9,9],0x1,0x0,247⟩,
  ⟨[12,11,10,6],0x1,0x0,248⟩,
  ⟨[12,11,10,7],0x1,0x0,249⟩,
  ⟨[12,11,10,8],0x1,0x0,250⟩,
  ⟨[12,11,10,9],0x1,0x0,251⟩]
def gateData50 : Array RowGate := #[
  ⟨[12,11,10,10],0x1,0x0,252⟩,
  ⟨[12,11,11,6],0x1,0x0,253⟩,
  ⟨[12,11,11,7],0x1,0x0,254⟩,
  ⟨[12,11,11,8],0x1,0x0,255⟩,
  ⟨[12,11,11,9],0x1,0x0,256⟩,
  ⟨[12,11,11,10],0x1,0x0,257⟩,
  ⟨[12,12,8,7],0x1,0x0,259⟩,
  ⟨[12,12,8,8],0x1,0x0,260⟩,
  ⟨[12,12,9,7],0x1,0x0,261⟩,
  ⟨[12,12,9,8],0x1,0x0,262⟩,
  ⟨[12,12,9,9],0x1,0x0,263⟩,
  ⟨[12,12,10,6],0x1,0x0,264⟩,
  ⟨[12,12,10,7],0x1,0x0,265⟩,
  ⟨[12,12,10,8],0x1,0x0,266⟩,
  ⟨[12,12,10,9],0x1,0x0,267⟩,
  ⟨[12,12,10,10],0x1,0x0,268⟩]
def gateData51 : Array RowGate := #[
  ⟨[12,12,11,6],0x1,0x0,269⟩,
  ⟨[12,12,11,7],0x1,0x0,270⟩,
  ⟨[12,12,11,8],0x1,0x0,271⟩,
  ⟨[12,12,11,9],0x1,0x0,272⟩,
  ⟨[12,12,12,5],0x1,0x0,275⟩,
  ⟨[12,12,12,6],0x1,0x0,276⟩,
  ⟨[12,12,12,7],0x1,0x0,277⟩,
  ⟨[12,12,12,8],0x1,0x0,278⟩,
  ⟨[13,8,8,7],0x1,0x0,226⟩,
  ⟨[13,8,8,8],0x1,0x0,227⟩,
  ⟨[13,9,8,7],0x1,0x0,228⟩,
  ⟨[13,9,8,8],0x1,0x0,229⟩,
  ⟨[13,9,9,7],0x1,0x0,230⟩,
  ⟨[13,9,9,8],0x1,0x0,231⟩,
  ⟨[13,9,9,9],0x1,0x0,232⟩,
  ⟨[13,10,8,7],0x1,0x0,233⟩]
def gateData52 : Array RowGate := #[
  ⟨[13,10,8,8],0x1,0x0,234⟩,
  ⟨[13,10,9,7],0x1,0x0,235⟩,
  ⟨[13,10,9,8],0x1,0x0,236⟩,
  ⟨[13,10,9,9],0x1,0x0,237⟩,
  ⟨[13,10,10,6],0x1,0x0,238⟩,
  ⟨[13,10,10,7],0x1,0x0,239⟩,
  ⟨[13,10,10,8],0x1,0x0,240⟩,
  ⟨[13,10,10,9],0x1,0x0,241⟩,
  ⟨[13,10,10,10],0x1,0x0,242⟩,
  ⟨[13,11,8,7],0x1,0x0,243⟩,
  ⟨[13,11,8,8],0x1,0x0,244⟩,
  ⟨[13,11,9,7],0x1,0x0,245⟩,
  ⟨[13,11,9,8],0x1,0x0,246⟩,
  ⟨[13,11,9,9],0x1,0x0,247⟩,
  ⟨[13,11,10,6],0x1,0x0,248⟩,
  ⟨[13,11,10,7],0x1,0x0,249⟩]
def gateData53 : Array RowGate := #[
  ⟨[13,11,10,8],0x1,0x0,250⟩,
  ⟨[13,11,10,9],0x1,0x0,251⟩,
  ⟨[13,11,11,6],0x1,0x0,253⟩,
  ⟨[13,11,11,7],0x1,0x0,254⟩,
  ⟨[13,11,11,8],0x1,0x0,255⟩,
  ⟨[13,12,8,7],0x1,0x0,259⟩,
  ⟨[13,12,8,8],0x1,0x0,260⟩,
  ⟨[13,12,9,7],0x1,0x0,261⟩,
  ⟨[13,12,9,8],0x1,0x0,262⟩,
  ⟨[13,12,9,9],0x1,0x0,263⟩,
  ⟨[13,12,10,6],0x1,0x0,264⟩,
  ⟨[13,12,10,7],0x1,0x0,265⟩,
  ⟨[13,12,10,8],0x1,0x0,266⟩,
  ⟨[13,12,11,6],0x1,0x0,269⟩,
  ⟨[13,12,11,7],0x1,0x0,270⟩,
  ⟨[13,12,12,5],0x1,0x0,275⟩]
def gateData54 : Array RowGate := #[
  ⟨[13,12,12,6],0x1,0x0,276⟩,
  ⟨[13,13,8,7],0x1,0x0,283⟩,
  ⟨[13,13,8,8],0x1,0x0,284⟩,
  ⟨[13,13,9,7],0x1,0x0,285⟩,
  ⟨[13,13,9,8],0x1,0x0,286⟩,
  ⟨[13,13,10,6],0x1,0x0,288⟩,
  ⟨[13,13,10,7],0x1,0x0,289⟩,
  ⟨[13,13,11,6],0x1,0x0,293⟩,
  ⟨[13,13,12,5],0x1,0x0,299⟩,
  ⟨[14,8,8,7],0x1,0x0,226⟩,
  ⟨[14,8,8,8],0x1,0x0,227⟩,
  ⟨[14,9,8,7],0x1,0x0,228⟩,
  ⟨[14,9,8,8],0x1,0x0,229⟩,
  ⟨[14,9,9,7],0x1,0x0,230⟩,
  ⟨[14,9,9,8],0x1,0x0,231⟩,
  ⟨[14,9,9,9],0x1,0x0,232⟩]
def gateData55 : Array RowGate := #[
  ⟨[14,10,8,7],0x1,0x0,233⟩,
  ⟨[14,10,8,8],0x1,0x0,234⟩,
  ⟨[14,10,9,7],0x1,0x0,235⟩,
  ⟨[14,10,9,8],0x1,0x0,236⟩,
  ⟨[14,10,9,9],0x1,0x0,237⟩,
  ⟨[14,10,10,6],0x1,0x0,238⟩,
  ⟨[14,10,10,7],0x1,0x0,239⟩,
  ⟨[14,10,10,8],0x1,0x0,240⟩,
  ⟨[14,11,8,7],0x1,0x0,243⟩,
  ⟨[14,11,8,8],0x1,0x0,244⟩,
  ⟨[14,11,9,7],0x1,0x0,245⟩,
  ⟨[14,11,9,8],0x1,0x0,246⟩,
  ⟨[14,11,10,6],0x1,0x0,248⟩,
  ⟨[14,11,10,7],0x1,0x0,249⟩,
  ⟨[14,11,11,6],0x1,0x0,253⟩,
  ⟨[14,12,8,7],0x1,0x0,259⟩]
def gateData56 : Array RowGate := #[
  ⟨[14,12,8,8],0x1,0x0,260⟩,
  ⟨[14,12,9,7],0x1,0x0,261⟩,
  ⟨[14,12,10,6],0x1,0x0,264⟩,
  ⟨[14,13,8,7],0x1,0x0,283⟩,
  ⟨[14,14,14,14],0x1,0x0,359⟩,
  ⟨[15,8,8,7],0x1,0x0,226⟩,
  ⟨[15,8,8,8],0x1,0x0,227⟩,
  ⟨[15,9,8,7],0x1,0x0,228⟩,
  ⟨[15,9,8,8],0x1,0x0,229⟩,
  ⟨[15,9,9,7],0x1,0x0,230⟩,
  ⟨[15,9,9,8],0x1,0x0,231⟩,
  ⟨[15,10,8,7],0x1,0x0,233⟩,
  ⟨[15,10,8,8],0x1,0x0,234⟩,
  ⟨[15,10,9,7],0x1,0x0,235⟩,
  ⟨[15,10,10,6],0x1,0x0,238⟩,
  ⟨[15,11,8,7],0x1,0x0,243⟩]
def gateData57 : Array RowGate := #[
  ⟨[15,14,14,13],0x1,0x0,358⟩,
  ⟨[15,15,13,13],0x1,0x0,392⟩,
  ⟨[15,15,14,12],0x1,0x0,401⟩,
  ⟨[15,15,15,11],0x1,0x0,409⟩,
  ⟨[16,8,8,7],0x1,0x0,226⟩,
  ⟨[16,8,8,8],0x1,0x0,227⟩,
  ⟨[16,9,8,7],0x1,0x0,228⟩,
  ⟨[16,14,13,13],0x1,0x0,348⟩,
  ⟨[16,14,14,12],0x1,0x0,357⟩,
  ⟨[16,15,13,12],0x1,0x0,391⟩,
  ⟨[16,15,14,11],0x1,0x0,400⟩,
  ⟨[16,15,15,10],0x1,0x0,408⟩,
  ⟨[16,16,12,12],0x1,0x0,433⟩,
  ⟨[16,16,13,11],0x1,0x0,440⟩,
  ⟨[16,16,14,10],0x1,0x0,447⟩,
  ⟨[16,16,15,9],0x1,0x0,453⟩]
def gateData58 : Array RowGate := #[
  ⟨[16,16,16,8],0x1,0x0,458⟩,
  ⟨[17,13,13,13],0x1,0x0,315⟩,
  ⟨[17,14,13,12],0x1,0x0,347⟩,
  ⟨[17,14,14,11],0x1,0x0,356⟩,
  ⟨[17,15,12,12],0x1,0x0,383⟩,
  ⟨[17,15,13,11],0x1,0x0,390⟩,
  ⟨[17,15,14,10],0x1,0x0,399⟩,
  ⟨[17,15,15,9],0x1,0x0,407⟩,
  ⟨[17,16,12,11],0x1,0x0,432⟩,
  ⟨[17,16,13,10],0x1,0x0,439⟩,
  ⟨[17,16,14,9],0x1,0x0,446⟩,
  ⟨[17,16,15,8],0x1,0x0,452⟩,
  ⟨[17,16,16,7],0x1,0x0,457⟩,
  ⟨[17,17,11,11],0x1,0x0,474⟩,
  ⟨[17,17,12,10],0x1,0x0,480⟩,
  ⟨[17,17,13,9],0x1,0x0,485⟩]
def gateData59 : Array RowGate := #[
  ⟨[17,17,14,8],0x1,0x0,490⟩,
  ⟨[17,17,15,7],0x1,0x0,494⟩,
  ⟨[17,17,16,6],0x1,0x0,497⟩,
  ⟨[17,17,17,5],0x1,0x0,499⟩,
  ⟨[18,13,13,12],0x1,0x0,314⟩,
  ⟨[18,14,12,12],0x1,0x0,339⟩,
  ⟨[18,14,13,11],0x1,0x0,346⟩,
  ⟨[18,14,14,10],0x1,0x0,355⟩,
  ⟨[18,15,12,11],0x1,0x0,382⟩,
  ⟨[18,15,13,10],0x1,0x0,389⟩,
  ⟨[18,15,14,9],0x1,0x0,398⟩,
  ⟨[18,15,15,8],0x1,0x0,406⟩,
  ⟨[18,16,11,11],0x1,0x0,425⟩,
  ⟨[18,16,12,10],0x1,0x0,431⟩,
  ⟨[18,16,13,9],0x1,0x0,438⟩,
  ⟨[18,16,14,8],0x1,0x0,445⟩]
def gateData60 : Array RowGate := #[
  ⟨[18,16,15,7],0x1,0x0,451⟩,
  ⟨[18,16,16,6],0x1,0x0,456⟩,
  ⟨[18,17,11,10],0x1,0x0,473⟩,
  ⟨[18,17,12,9],0x1,0x0,479⟩,
  ⟨[18,17,13,8],0x1,0x0,484⟩,
  ⟨[18,17,14,7],0x1,0x0,489⟩,
  ⟨[18,17,15,6],0x1,0x0,493⟩,
  ⟨[18,17,16,5],0x1,0x0,496⟩,
  ⟨[18,17,17,4],0x1,0x0,498⟩,
  ⟨[18,18,10,10],0x1,0x0,509⟩,
  ⟨[18,18,11,9],0x1,0x0,513⟩,
  ⟨[18,18,12,8],0x1,0x0,517⟩,
  ⟨[18,18,13,7],0x1,0x0,520⟩,
  ⟨[18,18,14,6],0x1,0x0,523⟩,
  ⟨[18,18,15,5],0x1,0x0,525⟩,
  ⟨[18,18,16,4],0x1,0x0,526⟩]
def gateData61 : Array RowGate := #[
  ⟨[19,13,12,12],0x1,0x0,306⟩,
  ⟨[19,13,13,11],0x1,0x0,313⟩,
  ⟨[19,14,12,11],0x1,0x0,338⟩,
  ⟨[19,14,13,10],0x1,0x0,345⟩,
  ⟨[19,14,14,9],0x1,0x0,354⟩,
  ⟨[19,15,11,11],0x1,0x0,375⟩,
  ⟨[19,15,12,10],0x1,0x0,381⟩,
  ⟨[19,15,13,9],0x1,0x0,388⟩,
  ⟨[19,15,14,8],0x1,0x0,397⟩,
  ⟨[19,15,15,7],0x1,0x0,405⟩,
  ⟨[19,16,11,10],0x1,0x0,424⟩,
  ⟨[19,16,12,9],0x1,0x0,430⟩,
  ⟨[19,16,13,8],0x1,0x0,437⟩,
  ⟨[19,16,14,7],0x1,0x0,444⟩,
  ⟨[19,16,15,6],0x1,0x0,450⟩,
  ⟨[19,16,16,5],0x1,0x0,455⟩]
def gateData62 : Array RowGate := #[
  ⟨[19,17,10,10],0x1,0x0,468⟩,
  ⟨[19,17,11,9],0x1,0x0,472⟩,
  ⟨[19,17,12,8],0x1,0x0,478⟩,
  ⟨[19,17,13,7],0x1,0x0,483⟩,
  ⟨[19,17,14,6],0x1,0x0,488⟩,
  ⟨[19,17,15,5],0x1,0x0,492⟩,
  ⟨[19,17,16,4],0x1,0x0,495⟩,
  ⟨[19,18,10,9],0x1,0x0,508⟩,
  ⟨[19,18,11,8],0x1,0x0,512⟩,
  ⟨[19,18,12,7],0x1,0x0,516⟩,
  ⟨[19,18,13,6],0x1,0x0,519⟩,
  ⟨[19,18,14,5],0x1,0x0,522⟩,
  ⟨[19,18,15,4],0x1,0x0,524⟩,
  ⟨[19,19,9,9],0x1,0x0,531⟩,
  ⟨[19,19,10,8],0x1,0x0,534⟩,
  ⟨[19,19,11,7],0x1,0x0,536⟩]
def gateData63 : Array RowGate := #[
  ⟨[19,19,12,6],0x1,0x0,538⟩,
  ⟨[19,19,13,5],0x1,0x0,539⟩,
  ⟨[19,19,14,4],0x1,0x0,540⟩,
  ⟨[20,12,12,12],0x1,0x0,282⟩,
  ⟨[20,13,12,11],0x1,0x0,305⟩,
  ⟨[20,13,13,10],0x1,0x0,312⟩,
  ⟨[20,14,11,11],0x1,0x0,331⟩,
  ⟨[20,14,12,10],0x1,0x0,337⟩,
  ⟨[20,14,13,9],0x1,0x0,344⟩,
  ⟨[20,14,14,8],0x1,0x0,353⟩,
  ⟨[20,15,11,10],0x1,0x0,374⟩,
  ⟨[20,15,12,9],0x1,0x0,380⟩,
  ⟨[20,15,13,8],0x1,0x0,387⟩,
  ⟨[20,15,14,7],0x1,0x0,396⟩,
  ⟨[20,15,15,6],0x1,0x0,404⟩,
  ⟨[20,16,10,10],0x1,0x0,419⟩]
def gateData64 : Array RowGate := #[
  ⟨[20,16,11,9],0x1,0x0,423⟩,
  ⟨[20,16,12,8],0x1,0x0,429⟩,
  ⟨[20,16,13,7],0x1,0x0,436⟩,
  ⟨[20,16,14,6],0x1,0x0,443⟩,
  ⟨[20,16,15,5],0x1,0x0,449⟩,
  ⟨[20,16,16,4],0x1,0x0,454⟩,
  ⟨[20,17,10,9],0x1,0x0,467⟩,
  ⟨[20,17,11,8],0x1,0x0,471⟩,
  ⟨[20,17,12,7],0x1,0x0,477⟩,
  ⟨[20,17,13,6],0x1,0x0,482⟩,
  ⟨[20,17,14,5],0x1,0x0,487⟩,
  ⟨[20,17,15,4],0x1,0x0,491⟩,
  ⟨[20,18,9,9],0x1,0x0,504⟩,
  ⟨[20,18,10,8],0x1,0x0,507⟩,
  ⟨[20,18,11,7],0x1,0x0,511⟩,
  ⟨[20,18,12,6],0x1,0x0,515⟩]
def gateData65 : Array RowGate := #[
  ⟨[20,18,13,5],0x1,0x0,518⟩,
  ⟨[20,18,14,4],0x1,0x0,521⟩,
  ⟨[20,19,9,8],0x1,0x0,530⟩,
  ⟨[20,19,10,7],0x1,0x0,533⟩,
  ⟨[20,19,11,6],0x1,0x0,535⟩,
  ⟨[20,19,12,5],0x1,0x0,537⟩,
  ⟨[20,20,8,8],0x1,0x0,543⟩,
  ⟨[20,20,9,7],0x1,0x0,544⟩,
  ⟨[20,20,10,6],0x1,0x0,545⟩,
  ⟨[21,12,12,11],0x1,0x0,281⟩,
  ⟨[21,13,11,11],0x1,0x0,298⟩,
  ⟨[21,13,12,10],0x1,0x0,304⟩,
  ⟨[21,13,13,9],0x1,0x0,311⟩,
  ⟨[21,14,11,10],0x1,0x0,330⟩,
  ⟨[21,14,12,9],0x1,0x0,336⟩,
  ⟨[21,14,13,8],0x1,0x0,343⟩]
def gateData66 : Array RowGate := #[
  ⟨[21,14,14,7],0x1,0x0,352⟩,
  ⟨[21,15,10,10],0x1,0x0,369⟩,
  ⟨[21,15,11,9],0x1,0x0,373⟩,
  ⟨[21,15,12,8],0x1,0x0,379⟩,
  ⟨[21,15,13,7],0x1,0x0,386⟩,
  ⟨[21,15,14,6],0x1,0x0,395⟩,
  ⟨[21,15,15,5],0x1,0x0,403⟩,
  ⟨[21,16,10,9],0x1,0x0,418⟩,
  ⟨[21,16,11,8],0x1,0x0,422⟩,
  ⟨[21,16,12,7],0x1,0x0,428⟩,
  ⟨[21,16,13,6],0x1,0x0,435⟩,
  ⟨[21,16,14,5],0x1,0x0,442⟩,
  ⟨[21,16,15,4],0x1,0x0,448⟩,
  ⟨[21,17,9,9],0x1,0x0,463⟩,
  ⟨[21,17,10,8],0x1,0x0,466⟩,
  ⟨[21,17,11,7],0x1,0x0,470⟩]
def gateData67 : Array RowGate := #[
  ⟨[21,17,12,6],0x1,0x0,476⟩,
  ⟨[21,17,13,5],0x1,0x0,481⟩,
  ⟨[21,17,14,4],0x1,0x0,486⟩,
  ⟨[21,18,9,8],0x1,0x0,503⟩,
  ⟨[21,18,10,7],0x1,0x0,506⟩,
  ⟨[21,18,11,6],0x1,0x0,510⟩,
  ⟨[21,18,12,5],0x1,0x0,514⟩,
  ⟨[21,19,8,8],0x1,0x0,528⟩,
  ⟨[21,19,9,7],0x1,0x0,529⟩,
  ⟨[21,19,10,6],0x1,0x0,532⟩,
  ⟨[21,20,8,7],0x1,0x0,542⟩,
  ⟨[22,12,11,11],0x1,0x0,274⟩,
  ⟨[22,12,12,10],0x1,0x0,280⟩,
  ⟨[22,13,11,10],0x1,0x0,297⟩,
  ⟨[22,13,12,9],0x1,0x0,303⟩,
  ⟨[22,13,13,8],0x1,0x0,310⟩]
def gateData68 : Array RowGate := #[
  ⟨[22,14,10,10],0x1,0x0,325⟩,
  ⟨[22,14,11,9],0x1,0x0,329⟩,
  ⟨[22,14,12,8],0x1,0x0,335⟩,
  ⟨[22,14,13,7],0x1,0x0,342⟩,
  ⟨[22,14,14,6],0x1,0x0,351⟩,
  ⟨[22,15,10,9],0x1,0x0,368⟩,
  ⟨[22,15,11,8],0x1,0x0,372⟩,
  ⟨[22,15,12,7],0x1,0x0,378⟩,
  ⟨[22,15,13,6],0x1,0x0,385⟩,
  ⟨[22,15,14,5],0x1,0x0,394⟩,
  ⟨[22,15,15,4],0x1,0x0,402⟩,
  ⟨[22,16,9,9],0x1,0x0,414⟩,
  ⟨[22,16,10,8],0x1,0x0,417⟩,
  ⟨[22,16,11,7],0x1,0x0,421⟩,
  ⟨[22,16,12,6],0x1,0x0,427⟩,
  ⟨[22,16,13,5],0x1,0x0,434⟩]
def gateData69 : Array RowGate := #[
  ⟨[22,16,14,4],0x1,0x0,441⟩,
  ⟨[22,17,9,8],0x1,0x0,462⟩,
  ⟨[22,17,10,7],0x1,0x0,465⟩,
  ⟨[22,17,11,6],0x1,0x0,469⟩,
  ⟨[22,17,12,5],0x1,0x0,475⟩,
  ⟨[22,18,8,8],0x1,0x0,501⟩,
  ⟨[22,18,9,7],0x1,0x0,502⟩,
  ⟨[22,18,10,6],0x1,0x0,505⟩,
  ⟨[22,19,8,7],0x1,0x0,527⟩,
  ⟨[23,11,11,11],0x1,0x0,258⟩,
  ⟨[23,12,11,10],0x1,0x0,273⟩,
  ⟨[23,12,12,9],0x1,0x0,279⟩,
  ⟨[23,13,10,10],0x1,0x0,292⟩,
  ⟨[23,13,11,9],0x1,0x0,296⟩,
  ⟨[23,13,12,8],0x1,0x0,302⟩,
  ⟨[23,13,13,7],0x1,0x0,309⟩]
def gateData70 : Array RowGate := #[
  ⟨[23,14,10,9],0x1,0x0,324⟩,
  ⟨[23,14,11,8],0x1,0x0,328⟩,
  ⟨[23,14,12,7],0x1,0x0,334⟩,
  ⟨[23,14,13,6],0x1,0x0,341⟩,
  ⟨[23,14,14,5],0x1,0x0,350⟩,
  ⟨[23,15,9,9],0x1,0x0,364⟩,
  ⟨[23,15,10,8],0x1,0x0,367⟩,
  ⟨[23,15,11,7],0x1,0x0,371⟩,
  ⟨[23,15,12,6],0x1,0x0,377⟩,
  ⟨[23,15,13,5],0x1,0x0,384⟩,
  ⟨[23,15,14,4],0x1,0x0,393⟩,
  ⟨[23,16,9,8],0x1,0x0,413⟩,
  ⟨[23,16,10,7],0x1,0x0,416⟩,
  ⟨[23,16,11,6],0x1,0x0,420⟩,
  ⟨[23,16,12,5],0x1,0x0,426⟩,
  ⟨[23,17,8,8],0x1,0x0,460⟩]
def gateData71 : Array RowGate := #[
  ⟨[23,17,9,7],0x1,0x0,461⟩,
  ⟨[23,17,10,6],0x1,0x0,464⟩,
  ⟨[23,18,8,7],0x1,0x0,500⟩,
  ⟨[24,11,11,10],0x1,0x0,257⟩,
  ⟨[24,12,10,10],0x1,0x0,268⟩,
  ⟨[24,12,11,9],0x1,0x0,272⟩,
  ⟨[24,12,12,8],0x1,0x0,278⟩,
  ⟨[24,13,10,9],0x1,0x0,291⟩,
  ⟨[24,13,11,8],0x1,0x0,295⟩,
  ⟨[24,13,12,7],0x1,0x0,301⟩,
  ⟨[24,13,13,6],0x1,0x0,308⟩,
  ⟨[24,14,9,9],0x1,0x0,320⟩,
  ⟨[24,14,10,8],0x1,0x0,323⟩,
  ⟨[24,14,11,7],0x1,0x0,327⟩,
  ⟨[24,14,12,6],0x1,0x0,333⟩,
  ⟨[24,14,13,5],0x1,0x0,340⟩]
def gateData72 : Array RowGate := #[
  ⟨[24,14,14,4],0x1,0x0,349⟩,
  ⟨[24,15,9,8],0x1,0x0,363⟩,
  ⟨[24,15,10,7],0x1,0x0,366⟩,
  ⟨[24,15,11,6],0x1,0x0,370⟩,
  ⟨[24,15,12,5],0x1,0x0,376⟩,
  ⟨[24,16,8,8],0x1,0x0,411⟩,
  ⟨[24,16,9,7],0x1,0x0,412⟩,
  ⟨[24,16,10,6],0x1,0x0,415⟩,
  ⟨[24,17,8,7],0x1,0x0,459⟩,
  ⟨[25,11,10,10],0x1,0x0,252⟩,
  ⟨[25,11,11,9],0x1,0x0,256⟩,
  ⟨[25,12,10,9],0x1,0x0,267⟩,
  ⟨[25,12,11,8],0x1,0x0,271⟩,
  ⟨[25,12,12,7],0x1,0x0,277⟩,
  ⟨[25,13,9,9],0x1,0x0,287⟩,
  ⟨[25,13,10,8],0x1,0x0,290⟩]
def gateData73 : Array RowGate := #[
  ⟨[25,13,11,7],0x1,0x0,294⟩,
  ⟨[25,13,12,6],0x1,0x0,300⟩,
  ⟨[25,13,13,5],0x1,0x0,307⟩,
  ⟨[25,14,9,8],0x1,0x0,319⟩,
  ⟨[25,14,10,7],0x1,0x0,322⟩,
  ⟨[25,14,11,6],0x1,0x0,326⟩,
  ⟨[25,14,12,5],0x1,0x0,332⟩,
  ⟨[25,15,8,8],0x1,0x0,361⟩,
  ⟨[25,15,9,7],0x1,0x0,362⟩,
  ⟨[25,15,10,6],0x1,0x0,365⟩,
  ⟨[25,16,8,7],0x1,0x0,410⟩,
  ⟨[26,10,10,10],0x1,0x0,242⟩,
  ⟨[26,11,10,9],0x1,0x0,251⟩,
  ⟨[26,11,11,8],0x1,0x0,255⟩,
  ⟨[26,12,9,9],0x1,0x0,263⟩,
  ⟨[26,12,10,8],0x1,0x0,266⟩]
def gateData74 : Array RowGate := #[
  ⟨[26,12,11,7],0x1,0x0,270⟩,
  ⟨[26,12,12,6],0x1,0x0,276⟩,
  ⟨[26,13,9,8],0x1,0x0,286⟩,
  ⟨[26,13,10,7],0x1,0x0,289⟩,
  ⟨[26,13,11,6],0x1,0x0,293⟩,
  ⟨[26,13,12,5],0x1,0x0,299⟩,
  ⟨[26,14,8,8],0x1,0x0,317⟩,
  ⟨[26,14,9,7],0x1,0x0,318⟩,
  ⟨[26,14,10,6],0x1,0x0,321⟩,
  ⟨[26,15,8,7],0x1,0x0,360⟩,
  ⟨[27,10,10,9],0x1,0x0,241⟩,
  ⟨[27,11,9,9],0x1,0x0,247⟩,
  ⟨[27,11,10,8],0x1,0x0,250⟩,
  ⟨[27,11,11,7],0x1,0x0,254⟩,
  ⟨[27,12,9,8],0x1,0x0,262⟩,
  ⟨[27,12,10,7],0x1,0x0,265⟩]
def gateData75 : Array RowGate := #[
  ⟨[27,12,11,6],0x1,0x0,269⟩,
  ⟨[27,12,12,5],0x1,0x0,275⟩,
  ⟨[27,13,8,8],0x1,0x0,284⟩,
  ⟨[27,13,9,7],0x1,0x0,285⟩,
  ⟨[27,13,10,6],0x1,0x0,288⟩,
  ⟨[27,14,8,7],0x1,0x0,316⟩,
  ⟨[28,10,9,9],0x1,0x0,237⟩,
  ⟨[28,10,10,8],0x1,0x0,240⟩,
  ⟨[28,11,9,8],0x1,0x0,246⟩,
  ⟨[28,11,10,7],0x1,0x0,249⟩,
  ⟨[28,11,11,6],0x1,0x0,253⟩,
  ⟨[28,12,8,8],0x1,0x0,260⟩,
  ⟨[28,12,9,7],0x1,0x0,261⟩,
  ⟨[28,12,10,6],0x1,0x0,264⟩,
  ⟨[28,13,8,7],0x1,0x0,283⟩,
  ⟨[29,9,9,9],0x1,0x0,232⟩]
def gateData76 : Array RowGate := #[
  ⟨[29,10,9,8],0x1,0x0,236⟩,
  ⟨[29,10,10,7],0x1,0x0,239⟩,
  ⟨[29,11,8,8],0x1,0x0,244⟩,
  ⟨[29,11,9,7],0x1,0x0,245⟩,
  ⟨[29,11,10,6],0x1,0x0,248⟩,
  ⟨[29,12,8,7],0x1,0x0,259⟩,
  ⟨[30,9,9,8],0x1,0x0,231⟩,
  ⟨[30,10,8,8],0x1,0x0,234⟩,
  ⟨[30,10,9,7],0x1,0x0,235⟩,
  ⟨[30,10,10,6],0x1,0x0,238⟩,
  ⟨[30,11,8,7],0x1,0x0,243⟩,
  ⟨[31,9,8,8],0x1,0x0,229⟩,
  ⟨[31,9,9,7],0x1,0x0,230⟩,
  ⟨[31,10,8,7],0x1,0x0,233⟩,
  ⟨[32,8,8,8],0x1,0x0,227⟩,
  ⟨[32,9,8,7],0x1,0x0,228⟩]
def gateData77 : Array RowGate := #[
  ⟨[33,8,8,7],0x1,0x0,226⟩,
  ⟨[8,8,8,8,7],0x2,0x0,715⟩,
  ⟨[8,8,8,8,8],0x2,0x0,716⟩,
  ⟨[9,8,8,8,7],0x1,0x0,715⟩,
  ⟨[9,8,8,8,8],0x1,0x0,716⟩,
  ⟨[9,9,8,8,7],0x1,0x0,717⟩,
  ⟨[9,9,8,8,8],0x1,0x0,718⟩,
  ⟨[9,9,9,8,7],0x1,0x0,719⟩,
  ⟨[9,9,9,8,8],0x1,0x0,720⟩,
  ⟨[9,9,9,9,7],0x1,0x0,721⟩,
  ⟨[9,9,9,9,8],0x1,0x0,722⟩,
  ⟨[9,9,9,9,9],0x1,0x0,723⟩,
  ⟨[10,8,8,8,7],0x1,0x0,715⟩,
  ⟨[10,8,8,8,8],0x1,0x0,716⟩,
  ⟨[10,9,8,8,7],0x1,0x0,717⟩,
  ⟨[10,9,8,8,8],0x1,0x0,718⟩]
def gateData78 : Array RowGate := #[
  ⟨[10,9,9,8,7],0x1,0x0,719⟩,
  ⟨[10,9,9,8,8],0x1,0x0,720⟩,
  ⟨[10,9,9,9,7],0x1,0x0,721⟩,
  ⟨[10,9,9,9,8],0x1,0x0,722⟩,
  ⟨[10,9,9,9,9],0x1,0x0,723⟩,
  ⟨[10,10,8,8,7],0x1,0x0,724⟩,
  ⟨[10,10,8,8,8],0x1,0x0,725⟩,
  ⟨[10,10,9,8,7],0x1,0x0,726⟩,
  ⟨[10,10,9,8,8],0x1,0x0,727⟩,
  ⟨[10,10,9,9,7],0x1,0x0,728⟩,
  ⟨[10,10,9,9,8],0x1,0x0,729⟩,
  ⟨[10,10,10,8,7],0x1,0x0,731⟩,
  ⟨[10,10,10,8,8],0x1,0x0,732⟩,
  ⟨[10,10,10,9,7],0x1,0x0,733⟩,
  ⟨[10,10,10,10,6],0x1,0x0,736⟩,
  ⟨[11,8,8,8,7],0x1,0x0,715⟩]
def gateData79 : Array RowGate := #[
  ⟨[11,8,8,8,8],0x1,0x0,716⟩,
  ⟨[11,9,8,8,7],0x1,0x0,717⟩,
  ⟨[11,9,8,8,8],0x1,0x0,718⟩,
  ⟨[11,9,9,8,7],0x1,0x0,719⟩,
  ⟨[11,9,9,8,8],0x1,0x0,720⟩,
  ⟨[11,9,9,9,7],0x1,0x0,721⟩,
  ⟨[11,10,8,8,7],0x1,0x0,724⟩,
  ⟨[11,10,8,8,8],0x1,0x0,725⟩,
  ⟨[11,10,9,8,7],0x1,0x0,726⟩,
  ⟨[11,11,8,8,7],0x1,0x0,741⟩,
  ⟨[12,8,8,8,7],0x1,0x0,715⟩,
  ⟨[12,8,8,8,8],0x1,0x0,716⟩,
  ⟨[12,9,8,8,7],0x1,0x0,717⟩,
  ⟨[12,11,11,11,11],0x1,0x0,773⟩,
  ⟨[12,12,11,11,10],0x1,0x0,805⟩,
  ⟨[12,12,12,10,10],0x1,0x0,815⟩]
def gateData80 : Array RowGate := #[
  ⟨[12,12,12,11,9],0x1,0x0,819⟩,
  ⟨[12,12,12,12,8],0x1,0x0,823⟩,
  ⟨[13,11,11,11,10],0x1,0x0,772⟩,
  ⟨[13,12,11,10,10],0x1,0x0,800⟩,
  ⟨[13,12,11,11,9],0x1,0x0,804⟩,
  ⟨[13,12,12,10,9],0x1,0x0,814⟩,
  ⟨[13,12,12,11,8],0x1,0x0,818⟩,
  ⟨[13,12,12,12,7],0x1,0x0,822⟩,
  ⟨[13,13,10,10,10],0x1,0x0,840⟩,
  ⟨[13,13,11,10,9],0x1,0x0,849⟩,
  ⟨[13,13,11,11,8],0x1,0x0,852⟩,
  ⟨[13,13,12,9,9],0x1,0x0,857⟩,
  ⟨[13,13,12,10,8],0x1,0x0,860⟩,
  ⟨[13,13,12,11,7],0x1,0x0,862⟩,
  ⟨[13,13,12,12,6],0x1,0x0,864⟩,
  ⟨[13,13,13,9,8],0x1,0x0,868⟩]
def gateData81 : Array RowGate := #[
  ⟨[13,13,13,10,7],0x1,0x0,870⟩,
  ⟨[13,13,13,11,6],0x1,0x0,871⟩,
  ⟨[13,13,13,12,5],0x1,0x0,872⟩,
  ⟨[14,11,11,10,10],0x1,0x0,767⟩,
  ⟨[14,11,11,11,9],0x1,0x0,771⟩,
  ⟨[14,12,10,10,10],0x1,0x0,790⟩,
  ⟨[14,12,11,10,9],0x1,0x0,799⟩,
  ⟨[14,12,11,11,8],0x1,0x0,803⟩,
  ⟨[14,12,12,9,9],0x1,0x0,810⟩,
  ⟨[14,12,12,10,8],0x1,0x0,813⟩,
  ⟨[14,12,12,11,7],0x1,0x0,817⟩,
  ⟨[14,12,12,12,6],0x1,0x0,821⟩,
  ⟨[14,13,10,10,9],0x1,0x0,839⟩,
  ⟨[14,13,11,9,9],0x1,0x0,845⟩,
  ⟨[14,13,11,10,8],0x1,0x0,848⟩,
  ⟨[14,13,11,11,7],0x1,0x0,851⟩]
def gateData82 : Array RowGate := #[
  ⟨[14,13,12,9,8],0x1,0x0,856⟩,
  ⟨[14,13,12,10,7],0x1,0x0,859⟩,
  ⟨[14,13,12,11,6],0x1,0x0,861⟩,
  ⟨[14,13,12,12,5],0x1,0x0,863⟩,
  ⟨[14,13,13,8,8],0x1,0x0,866⟩,
  ⟨[14,13,13,9,7],0x1,0x0,867⟩,
  ⟨[14,13,13,10,6],0x1,0x0,869⟩,
  ⟨[14,14,10,9,9],0x1,0x0,884⟩,
  ⟨[14,14,10,10,8],0x1,0x0,887⟩,
  ⟨[14,14,11,9,8],0x1,0x0,891⟩,
  ⟨[14,14,11,10,7],0x1,0x0,893⟩,
  ⟨[14,14,11,11,6],0x1,0x0,894⟩,
  ⟨[14,14,12,8,8],0x1,0x0,896⟩,
  ⟨[14,14,12,9,7],0x1,0x0,897⟩,
  ⟨[14,14,12,10,6],0x1,0x0,898⟩,
  ⟨[14,14,13,8,7],0x1,0x0,899⟩]
def gateData83 : Array RowGate := #[
  ⟨[15,11,10,10,10],0x1,0x0,757⟩,
  ⟨[15,11,11,10,9],0x1,0x0,766⟩,
  ⟨[15,11,11,11,8],0x1,0x0,770⟩,
  ⟨[15,12,10,10,9],0x1,0x0,789⟩,
  ⟨[15,12,11,9,9],0x1,0x0,795⟩,
  ⟨[15,12,11,10,8],0x1,0x0,798⟩,
  ⟨[15,12,11,11,7],0x1,0x0,802⟩,
  ⟨[15,12,12,9,8],0x1,0x0,809⟩,
  ⟨[15,12,12,10,7],0x1,0x0,812⟩,
  ⟨[15,12,12,11,6],0x1,0x0,816⟩,
  ⟨[15,12,12,12,5],0x1,0x0,820⟩,
  ⟨[15,13,10,9,9],0x1,0x0,835⟩,
  ⟨[15,13,10,10,8],0x1,0x0,838⟩,
  ⟨[15,13,11,9,8],0x1,0x0,844⟩,
  ⟨[15,13,11,10,7],0x1,0x0,847⟩,
  ⟨[15,13,11,11,6],0x1,0x0,850⟩]
def gateData84 : Array RowGate := #[
  ⟨[15,13,12,8,8],0x1,0x0,854⟩,
  ⟨[15,13,12,9,7],0x1,0x0,855⟩,
  ⟨[15,13,12,10,6],0x1,0x0,858⟩,
  ⟨[15,13,13,8,7],0x1,0x0,865⟩,
  ⟨[15,14,9,9,9],0x1,0x0,879⟩,
  ⟨[15,14,10,9,8],0x1,0x0,883⟩,
  ⟨[15,14,10,10,7],0x1,0x0,886⟩,
  ⟨[15,14,11,8,8],0x1,0x0,889⟩,
  ⟨[15,14,11,9,7],0x1,0x0,890⟩,
  ⟨[15,14,11,10,6],0x1,0x0,892⟩,
  ⟨[15,14,12,8,7],0x1,0x0,895⟩,
  ⟨[15,15,9,9,8],0x1,0x0,906⟩,
  ⟨[15,15,10,8,8],0x1,0x0,908⟩,
  ⟨[15,15,10,9,7],0x1,0x0,909⟩,
  ⟨[15,15,10,10,6],0x1,0x0,910⟩,
  ⟨[15,15,11,8,7],0x1,0x0,911⟩]
def gateData85 : Array RowGate := #[
  ⟨[16,10,10,10,10],0x1,0x0,740⟩,
  ⟨[16,11,10,10,9],0x1,0x0,756⟩,
  ⟨[16,11,11,9,9],0x1,0x0,762⟩,
  ⟨[16,11,11,10,8],0x1,0x0,765⟩,
  ⟨[16,11,11,11,7],0x1,0x0,769⟩,
  ⟨[16,12,10,9,9],0x1,0x0,785⟩,
  ⟨[16,12,10,10,8],0x1,0x0,788⟩,
  ⟨[16,12,11,9,8],0x1,0x0,794⟩,
  ⟨[16,12,11,10,7],0x1,0x0,797⟩,
  ⟨[16,12,11,11,6],0x1,0x0,801⟩,
  ⟨[16,12,12,8,8],0x1,0x0,807⟩,
  ⟨[16,12,12,9,7],0x1,0x0,808⟩,
  ⟨[16,12,12,10,6],0x1,0x0,811⟩,
  ⟨[16,13,9,9,9],0x1,0x0,830⟩,
  ⟨[16,13,10,9,8],0x1,0x0,834⟩,
  ⟨[16,13,10,10,7],0x1,0x0,837⟩]
def gateData86 : Array RowGate := #[
  ⟨[16,13,11,8,8],0x1,0x0,842⟩,
  ⟨[16,13,11,9,7],0x1,0x0,843⟩,
  ⟨[16,13,11,10,6],0x1,0x0,846⟩,
  ⟨[16,13,12,8,7],0x1,0x0,853⟩,
  ⟨[16,14,9,9,8],0x1,0x0,878⟩,
  ⟨[16,14,10,8,8],0x1,0x0,881⟩,
  ⟨[16,14,10,9,7],0x1,0x0,882⟩,
  ⟨[16,14,10,10,6],0x1,0x0,885⟩,
  ⟨[16,14,11,8,7],0x1,0x0,888⟩,
  ⟨[16,15,9,8,8],0x1,0x0,904⟩,
  ⟨[16,15,9,9,7],0x1,0x0,905⟩,
  ⟨[16,15,10,8,7],0x1,0x0,907⟩,
  ⟨[16,16,8,8,8],0x1,0x0,917⟩,
  ⟨[16,16,9,8,7],0x1,0x0,918⟩,
  ⟨[17,10,10,10,9],0x1,0x0,739⟩,
  ⟨[17,11,10,9,9],0x1,0x0,752⟩]
def gateData87 : Array RowGate := #[
  ⟨[17,11,10,10,8],0x1,0x0,755⟩,
  ⟨[17,11,11,9,8],0x1,0x0,761⟩,
  ⟨[17,11,11,10,7],0x1,0x0,764⟩,
  ⟨[17,11,11,11,6],0x1,0x0,768⟩,
  ⟨[17,12,9,9,9],0x1,0x0,780⟩,
  ⟨[17,12,10,9,8],0x1,0x0,784⟩,
  ⟨[17,12,10,10,7],0x1,0x0,787⟩,
  ⟨[17,12,11,8,8],0x1,0x0,792⟩,
  ⟨[17,12,11,9,7],0x1,0x0,793⟩,
  ⟨[17,12,11,10,6],0x1,0x0,796⟩,
  ⟨[17,12,12,8,7],0x1,0x0,806⟩,
  ⟨[17,13,9,9,8],0x1,0x0,829⟩,
  ⟨[17,13,10,8,8],0x1,0x0,832⟩,
  ⟨[17,13,10,9,7],0x1,0x0,833⟩,
  ⟨[17,13,10,10,6],0x1,0x0,836⟩,
  ⟨[17,13,11,8,7],0x1,0x0,841⟩]
def gateData88 : Array RowGate := #[
  ⟨[17,14,9,8,8],0x1,0x0,876⟩,
  ⟨[17,14,9,9,7],0x1,0x0,877⟩,
  ⟨[17,14,10,8,7],0x1,0x0,880⟩,
  ⟨[17,15,8,8,8],0x1,0x0,902⟩,
  ⟨[17,15,9,8,7],0x1,0x0,903⟩,
  ⟨[17,16,8,8,7],0x1,0x0,916⟩,
  ⟨[18,10,10,9,9],0x1,0x0,735⟩,
  ⟨[18,10,10,10,8],0x1,0x0,738⟩,
  ⟨[18,11,9,9,9],0x1,0x0,747⟩,
  ⟨[18,11,10,9,8],0x1,0x0,751⟩,
  ⟨[18,11,10,10,7],0x1,0x0,754⟩,
  ⟨[18,11,11,8,8],0x1,0x0,759⟩,
  ⟨[18,11,11,9,7],0x1,0x0,760⟩,
  ⟨[18,11,11,10,6],0x1,0x0,763⟩,
  ⟨[18,12,9,9,8],0x1,0x0,779⟩,
  ⟨[18,12,10,8,8],0x1,0x0,782⟩]
def gateData89 : Array RowGate := #[
  ⟨[18,12,10,9,7],0x1,0x0,783⟩,
  ⟨[18,12,10,10,6],0x1,0x0,786⟩,
  ⟨[18,12,11,8,7],0x1,0x0,791⟩,
  ⟨[18,13,9,8,8],0x1,0x0,827⟩,
  ⟨[18,13,9,9,7],0x1,0x0,828⟩,
  ⟨[18,13,10,8,7],0x1,0x0,831⟩,
  ⟨[18,14,8,8,8],0x1,0x0,874⟩,
  ⟨[18,14,9,8,7],0x1,0x0,875⟩,
  ⟨[18,15,8,8,7],0x1,0x0,901⟩,
  ⟨[19,10,9,9,9],0x1,0x0,730⟩,
  ⟨[19,10,10,9,8],0x1,0x0,734⟩,
  ⟨[19,10,10,10,7],0x1,0x0,737⟩,
  ⟨[19,11,9,9,8],0x1,0x0,746⟩,
  ⟨[19,11,10,8,8],0x1,0x0,749⟩,
  ⟨[19,11,10,9,7],0x1,0x0,750⟩,
  ⟨[19,11,10,10,6],0x1,0x0,753⟩]
def gateData90 : Array RowGate := #[
  ⟨[19,11,11,8,7],0x1,0x0,758⟩,
  ⟨[19,12,9,8,8],0x1,0x0,777⟩,
  ⟨[19,12,9,9,7],0x1,0x0,778⟩,
  ⟨[19,12,10,8,7],0x1,0x0,781⟩,
  ⟨[19,13,8,8,8],0x1,0x0,825⟩,
  ⟨[19,13,9,8,7],0x1,0x0,826⟩,
  ⟨[19,14,8,8,7],0x1,0x0,873⟩,
  ⟨[20,9,9,9,9],0x1,0x0,723⟩,
  ⟨[20,10,9,9,8],0x1,0x0,729⟩,
  ⟨[20,10,10,8,8],0x1,0x0,732⟩,
  ⟨[20,10,10,9,7],0x1,0x0,733⟩,
  ⟨[20,10,10,10,6],0x1,0x0,736⟩,
  ⟨[20,11,9,8,8],0x1,0x0,744⟩,
  ⟨[20,11,9,9,7],0x1,0x0,745⟩,
  ⟨[20,11,10,8,7],0x1,0x0,748⟩,
  ⟨[20,12,8,8,8],0x1,0x0,775⟩]
def gateData91 : Array RowGate := #[
  ⟨[20,12,9,8,7],0x1,0x0,776⟩,
  ⟨[20,13,8,8,7],0x1,0x0,824⟩,
  ⟨[21,9,9,9,8],0x1,0x0,722⟩,
  ⟨[21,10,9,8,8],0x1,0x0,727⟩,
  ⟨[21,10,9,9,7],0x1,0x0,728⟩,
  ⟨[21,10,10,8,7],0x1,0x0,731⟩,
  ⟨[21,11,8,8,8],0x1,0x0,742⟩,
  ⟨[21,11,9,8,7],0x1,0x0,743⟩,
  ⟨[21,12,8,8,7],0x1,0x0,774⟩,
  ⟨[22,9,9,8,8],0x1,0x0,720⟩,
  ⟨[22,9,9,9,7],0x1,0x0,721⟩,
  ⟨[22,10,8,8,8],0x1,0x0,725⟩,
  ⟨[22,10,9,8,7],0x1,0x0,726⟩,
  ⟨[22,11,8,8,7],0x1,0x0,741⟩,
  ⟨[23,9,8,8,8],0x1,0x0,718⟩,
  ⟨[23,9,9,8,7],0x1,0x0,719⟩]
def gateData92 : Array RowGate := #[
  ⟨[23,10,8,8,7],0x1,0x0,724⟩,
  ⟨[24,8,8,8,8],0x1,0x0,716⟩,
  ⟨[24,9,8,8,7],0x1,0x0,717⟩,
  ⟨[25,8,8,8,7],0x1,0x0,715⟩,
  ⟨[8,8,8,8,8,7],0x1,0x0,1233⟩,
  ⟨[8,8,8,8,8,8],0x1,0x0,1234⟩,
  ⟨[10,10,9,9,9,9],0x1,0x0,1252⟩,
  ⟨[10,10,10,9,9,8],0x1,0x0,1258⟩,
  ⟨[10,10,10,10,8,8],0x1,0x0,1260⟩,
  ⟨[10,10,10,10,9,7],0x1,0x0,1261⟩,
  ⟨[10,10,10,10,10,6],0x1,0x0,1262⟩,
  ⟨[11,9,9,9,9,9],0x1,0x0,1243⟩,
  ⟨[11,10,9,9,9,8],0x1,0x0,1251⟩,
  ⟨[11,10,10,9,8,8],0x1,0x0,1256⟩,
  ⟨[11,10,10,9,9,7],0x1,0x0,1257⟩,
  ⟨[11,10,10,10,8,7],0x1,0x0,1259⟩]
def gateData93 : Array RowGate := #[
  ⟨[11,11,9,9,8,8],0x1,0x0,1268⟩,
  ⟨[11,11,9,9,9,7],0x1,0x0,1269⟩,
  ⟨[11,11,10,8,8,8],0x1,0x0,1271⟩,
  ⟨[11,11,10,9,8,7],0x1,0x0,1272⟩,
  ⟨[11,11,11,8,8,7],0x1,0x0,1273⟩,
  ⟨[12,9,9,9,9,8],0x1,0x0,1242⟩,
  ⟨[12,10,9,9,8,8],0x1,0x0,1249⟩,
  ⟨[12,10,9,9,9,7],0x1,0x0,1250⟩,
  ⟨[12,10,10,8,8,8],0x1,0x0,1254⟩,
  ⟨[12,10,10,9,8,7],0x1,0x0,1255⟩,
  ⟨[12,11,9,8,8,8],0x1,0x0,1266⟩,
  ⟨[12,11,9,9,8,7],0x1,0x0,1267⟩,
  ⟨[12,11,10,8,8,7],0x1,0x0,1270⟩,
  ⟨[12,12,8,8,8,8],0x1,0x0,1275⟩,
  ⟨[12,12,9,8,8,7],0x1,0x0,1276⟩,
  ⟨[13,9,9,9,8,8],0x1,0x0,1240⟩]
def gateData94 : Array RowGate := #[
  ⟨[13,9,9,9,9,7],0x1,0x0,1241⟩,
  ⟨[13,10,9,8,8,8],0x1,0x0,1247⟩,
  ⟨[13,10,9,9,8,7],0x1,0x0,1248⟩,
  ⟨[13,10,10,8,8,7],0x1,0x0,1253⟩,
  ⟨[13,11,8,8,8,8],0x1,0x0,1264⟩,
  ⟨[13,11,9,8,8,7],0x1,0x0,1265⟩,
  ⟨[13,12,8,8,8,7],0x1,0x0,1274⟩,
  ⟨[14,9,9,8,8,8],0x1,0x0,1238⟩,
  ⟨[14,9,9,9,8,7],0x1,0x0,1239⟩,
  ⟨[14,10,8,8,8,8],0x1,0x0,1245⟩,
  ⟨[14,10,9,8,8,7],0x1,0x0,1246⟩,
  ⟨[14,11,8,8,8,7],0x1,0x0,1263⟩,
  ⟨[15,9,8,8,8,8],0x1,0x0,1236⟩,
  ⟨[15,9,9,8,8,7],0x1,0x0,1237⟩,
  ⟨[15,10,8,8,8,7],0x1,0x0,1244⟩,
  ⟨[16,8,8,8,8,8],0x1,0x0,1234⟩]
def gateData95 : Array RowGate := #[
  ⟨[16,9,8,8,8,7],0x1,0x0,1235⟩,
  ⟨[17,8,8,8,8,7],0x1,0x0,1233⟩,
  ⟨[8,8,8,8,8,8,8],0x1,0x0,1477⟩,
  ⟨[9,8,8,8,8,8,7],0x1,0x0,1476⟩]
def gateData (i : ℕ) : RowGate :=
  match i/16 with
  | 0 => gateData0[i%16]?.getD default
  | 1 => gateData1[i%16]?.getD default
  | 2 => gateData2[i%16]?.getD default
  | 3 => gateData3[i%16]?.getD default
  | 4 => gateData4[i%16]?.getD default
  | 5 => gateData5[i%16]?.getD default
  | 6 => gateData6[i%16]?.getD default
  | 7 => gateData7[i%16]?.getD default
  | 8 => gateData8[i%16]?.getD default
  | 9 => gateData9[i%16]?.getD default
  | 10 => gateData10[i%16]?.getD default
  | 11 => gateData11[i%16]?.getD default
  | 12 => gateData12[i%16]?.getD default
  | 13 => gateData13[i%16]?.getD default
  | 14 => gateData14[i%16]?.getD default
  | 15 => gateData15[i%16]?.getD default
  | 16 => gateData16[i%16]?.getD default
  | 17 => gateData17[i%16]?.getD default
  | 18 => gateData18[i%16]?.getD default
  | 19 => gateData19[i%16]?.getD default
  | 20 => gateData20[i%16]?.getD default
  | 21 => gateData21[i%16]?.getD default
  | 22 => gateData22[i%16]?.getD default
  | 23 => gateData23[i%16]?.getD default
  | 24 => gateData24[i%16]?.getD default
  | 25 => gateData25[i%16]?.getD default
  | 26 => gateData26[i%16]?.getD default
  | 27 => gateData27[i%16]?.getD default
  | 28 => gateData28[i%16]?.getD default
  | 29 => gateData29[i%16]?.getD default
  | 30 => gateData30[i%16]?.getD default
  | 31 => gateData31[i%16]?.getD default
  | 32 => gateData32[i%16]?.getD default
  | 33 => gateData33[i%16]?.getD default
  | 34 => gateData34[i%16]?.getD default
  | 35 => gateData35[i%16]?.getD default
  | 36 => gateData36[i%16]?.getD default
  | 37 => gateData37[i%16]?.getD default
  | 38 => gateData38[i%16]?.getD default
  | 39 => gateData39[i%16]?.getD default
  | 40 => gateData40[i%16]?.getD default
  | 41 => gateData41[i%16]?.getD default
  | 42 => gateData42[i%16]?.getD default
  | 43 => gateData43[i%16]?.getD default
  | 44 => gateData44[i%16]?.getD default
  | 45 => gateData45[i%16]?.getD default
  | 46 => gateData46[i%16]?.getD default
  | 47 => gateData47[i%16]?.getD default
  | 48 => gateData48[i%16]?.getD default
  | 49 => gateData49[i%16]?.getD default
  | 50 => gateData50[i%16]?.getD default
  | 51 => gateData51[i%16]?.getD default
  | 52 => gateData52[i%16]?.getD default
  | 53 => gateData53[i%16]?.getD default
  | 54 => gateData54[i%16]?.getD default
  | 55 => gateData55[i%16]?.getD default
  | 56 => gateData56[i%16]?.getD default
  | 57 => gateData57[i%16]?.getD default
  | 58 => gateData58[i%16]?.getD default
  | 59 => gateData59[i%16]?.getD default
  | 60 => gateData60[i%16]?.getD default
  | 61 => gateData61[i%16]?.getD default
  | 62 => gateData62[i%16]?.getD default
  | 63 => gateData63[i%16]?.getD default
  | 64 => gateData64[i%16]?.getD default
  | 65 => gateData65[i%16]?.getD default
  | 66 => gateData66[i%16]?.getD default
  | 67 => gateData67[i%16]?.getD default
  | 68 => gateData68[i%16]?.getD default
  | 69 => gateData69[i%16]?.getD default
  | 70 => gateData70[i%16]?.getD default
  | 71 => gateData71[i%16]?.getD default
  | 72 => gateData72[i%16]?.getD default
  | 73 => gateData73[i%16]?.getD default
  | 74 => gateData74[i%16]?.getD default
  | 75 => gateData75[i%16]?.getD default
  | 76 => gateData76[i%16]?.getD default
  | 77 => gateData77[i%16]?.getD default
  | 78 => gateData78[i%16]?.getD default
  | 79 => gateData79[i%16]?.getD default
  | 80 => gateData80[i%16]?.getD default
  | 81 => gateData81[i%16]?.getD default
  | 82 => gateData82[i%16]?.getD default
  | 83 => gateData83[i%16]?.getD default
  | 84 => gateData84[i%16]?.getD default
  | 85 => gateData85[i%16]?.getD default
  | 86 => gateData86[i%16]?.getD default
  | 87 => gateData87[i%16]?.getD default
  | 88 => gateData88[i%16]?.getD default
  | 89 => gateData89[i%16]?.getD default
  | 90 => gateData90[i%16]?.getD default
  | 91 => gateData91[i%16]?.getD default
  | 92 => gateData92[i%16]?.getD default
  | 93 => gateData93[i%16]?.getD default
  | 94 => gateData94[i%16]?.getD default
  | 95 => gateData95[i%16]?.getD default
  | _ => default
def gateCount : ℕ := 1524
def rootIDs : List ℕ := [225,680,671,662,652,642,631,620,608,224,1152,1130,1104,1074,1041,1010,706,1098,1068,1035,1004,700,1029,998,975,694,968,687,679,670,661,651,641,630,619,607,596,223,1338,1315,1201,1298,1189,1174,1156,1134,1108,1078,1045,710,1170,1151,1129,1103,1073,1040,1009,705,1124,1097,1067,1034,1003,699,1062,1028,997,974,693,991,967,686,947,678,669,660,650,640,629,618,606,595,222,1482,1451,1439,1425,1406,1383,1358,1225,1421,1401,1378,1353,1220,1372,1346,1326,1213,1318,1204,1192,1177,1159,1137,1111,1081,1048,713,1395,1369,1343,1323,1210,1337,1314,1200,1297,1188,1173,1155,1133,1107,1077,1044,709,1307,1294,1185,1169,1150,1128,1102,1072,1039,1008,704,1146,1123,1096,1066,1033,1002,698,1092,1061,1027,996,973,692,1022,990,966,685,961,946,677,668,659,649,639,628,617,605,594,584,221,1523,1521,1520,1518,1515,1510,1475,1517,1514,1509,1502,1474,1507,1500,1472,1492,1469,1464,1457,1446,1432,1413,1232,1512,1506,1499,1471,1497,1491,1468,1463,1456,1445,1431,1412,1389,1231,1487,1461,1454,1443,1429,1410,1387,1229,1440,1426,1407,1384,1359,1226,1402,1379,1354,1221,1347,1327,1214,1205,1193,1178,1160,1138,1112,1082,714,1504,1495,1489,1466,1486,1460,1453,1442,1428,1409,1386,1228,1481,1450,1438,1424,1405,1382,1357,1224,1420,1400,1377,1352,1219,1371,1345,1325,1212,1317,1203,1191,1176,1158,1136,1110,1080,1047,712,1435,1418,1398,1375,1350,1217,1394,1368,1342,1322,1209,1336,1313,1199,1296,1187,1172,1154,1132,1106,1076,1043,708,1364,1334,1311,1197,1306,1293,1184,1168,1149,1127,1101,1071,1038,1007,703,1287,1165,1145,1122,1095,1065,1032,1001,697,1119,1091,1060,1026,995,972,691,1056,1021,989,965,684,985,960,945,676,940,667,658,648,638,627,616,604,593,583,220,1522,1519,1516,1513,1508,1501,1473,1511,1505,1498,1470,1496,1490,1467,1462,1455,1444,1430,1411,1388,1230,1503,1494,1488,1465,1485,1459,1452,1441,1427,1408,1385,1227,1480,1449,1437,1423,1404,1381,1356,1223,1419,1399,1376,1351,1218,1370,1344,1324,1211,1316,1202,1190,1175,1157,1135,1109,1079,1046,711,1493,1484,1458,1479,1448,1436,1422,1403,1380,1355,1222,1434,1417,1397,1374,1349,1216,1393,1367,1341,1321,1208,1335,1312,1198,1295,1186,1171,1153,1131,1105,1075,1042,707,1415,1392,1366,1340,1320,1207,1363,1333,1310,1196,1305,1292,1183,1167,1148,1126,1100,1070,1037,1006,702,1330,1303,1290,1181,1286,1164,1144,1121,1094,1064,1031,1000,696,1281,1142,1118,1090,1059,1025,994,971,690,1087,1055,1020,988,964,683,1017,984,959,944,675,955,939,666,928,657,647,637,626,615,603,592,582,574,219,1483,1478,1447,1433,1416,1396,1373,1348,1215,1414,1391,1365,1339,1319,1206,1362,1332,1309,1195,1304,1291,1182,1166,1147,1125,1099,1069,1036,1005,701,1390,1361,1331,1308,1194,1329,1302,1289,1180,1285,1163,1143,1120,1093,1063,1030,999,695,1300,1284,1162,1280,1141,1117,1089,1058,1024,993,970,689,1115,1086,1054,1019,987,963,682,1052,1016,983,958,943,674,980,954,938,665,935,927,656,646,636,625,614,602,591,581,573,218,1360,1328,1301,1288,1179,1299,1283,1161,1279,1140,1116,1088,1057,1023,992,969,688,1282,1278,1139,1114,1085,1053,1018,986,962,681,1084,1051,1015,982,957,942,673,1013,979,953,937,664,951,934,926,655,923,645,635,624,613,601,590,580,572,565,217,1277,1113,1083,1050,1014,981,956,941,672,1049,1012,978,952,936,663,977,950,933,925,654,931,922,644,915,634,623,612,600,589,579,571,564,216,1011,976,949,932,924,653,948,930,921,643,920,914,633,622,611,599,588,578,570,563,558,215,929,919,913,632,912,621,610,598,587,577,569,562,557,214,900,609,597,586,576,568,561,556,552,213,585,575,567,560,555,551,212,566,559,554,550,548,211,553,549,547,210,546,541,209,208,207,206,205,204,203,202,201,200,199,28]

end ToroidalSide56Irreducible
end

section
namespace ToroidalSide56Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide56Irreducible
end

section
namespace ToroidalSide56Irreducible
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
end ToroidalSide56Irreducible
end

section
namespace ToroidalSide56Irreducible
set_option maxRecDepth 16000 in
theorem gateBlocks (b:ℕ) (h:b < 96) : gateBlock b=true := by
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
  · exact gateBlock91
  · exact gateBlock92
  · exact gateBlock93
  · exact gateBlock94
  · exact gateBlock95
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 1524:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide56Irreducible
end

section
namespace ToroidalSide56Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 56 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 28 2 0 56

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 56 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 56 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=56) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 56 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 28 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide56Irreducible
end

section
namespace ToroidalSide56Irreducible
open ToroidalSide56Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=56 ∧ 0 < width (gateData id).cap 0)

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

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem covered : cover profiles rootIDs=true := by decide +kernel

theorem winner (s : List ℕ) (mem : s∈profiles) :
    ∃w,w.Perm s ∧ Wins w [56,0,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=56 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide56Irreducible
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
namespace ToroidalSide56Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 56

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

end ToroidalSide56Strong
end

section
namespace ToroidalSide56Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 56 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [56,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[56,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [56,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide56Strong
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
namespace ToroidalSide56Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide56Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→56 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 56 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [56,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=56)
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
  change c.sum=56 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 56 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=56)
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

end ToroidalSide56Irreducible
end

section
namespace ToroidalSide56Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide56Strong
theorem shape56 (A : K→Finset K) (mass : (∑i,(A i).card)=56)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide56Irreducible
end
end ToroidalR8Vertical56

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H2 :=
  ToroidalR8Vertical56.ToroidalSide56Irreducible.shape56
