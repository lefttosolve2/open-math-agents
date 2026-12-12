import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-! Rotate columns of a 64 by 64 board to meet the bounds for rows of size two to four.
The last columns may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical64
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
namespace ToroidalSide64Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (64*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 64+15 ∧ 3*(3*t+4*q) ≤ 64+8 ∧ 3*p+2*(3*t+4*q) ≤ 64+1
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

end ToroidalSide64Strong
end

section
namespace ToroidalSide64Irreducible
open ToroidalSide64Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 64 then 1 else if word < 18014398509481984 then 9 else 45

def width (word t q : ℕ) : ℕ :=
  if t < 9 ∧ t+9*q < spanCells word then (word >>> (6*(t+9*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=64-r-2*p-3*t-4*q
  [64-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=64-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 64 ∧ (q=0 ∨ bound < 64*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 64*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 64*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((64*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(64*(e:ℤ)-a*x)+(b:ℤ)*(64*f-a*y)+(c:ℤ)*(64*g-a*p)+(d:ℤ)*(64*k-a*t)+(u:ℤ)*(64*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=64-(a+rest.sum)-2*p-3*t-4*q
  let x:=64-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 64 ∧ (q=0 ∨ bound < 64*u) := of_decide_eq_true ok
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
  have sc : 64*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((64*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 64*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 64*(d*k) := of_decide_eq_true high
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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (8*(p+22*(t+9*q))))%256)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (8*(p+22*(t+9*q))))%256)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide64Irreducible

end

section
namespace ToroidalSide64Irreducible
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,0,0),(1,1,1,0),(1,1,2,0),(1,1,1,5),(1,2,1,0),(1,1,1,6),(1,1,7,0),(1,1,1,7),(1,1,1,4),(1,1,1,9),(1,1,1,8),(1,1,6,0),(1,1,1,10),(1,2,2,0),(1,2,0,0),(1,1,1,11),(1,2,1,7),(1,2,1,9),(1,1,8,0),(1,2,1,8),(1,1,5,0),(1,1,1,12),(1,2,1,6),(1,1,1,13),(1,1,2,6),(1,2,1,10),(1,2,1,5),(1,1,2,5),(1,3,2,0),(1,1,2,7),(1,2,2,6),(1,2,3,5),(1,2,3,0),(1,2,1,4),(1,2,1,11),(1,1,2,8),(1,2,3,9),(1,3,2,7),(1,2,3,7),(1,2,7,0),(1,2,6,0),(1,2,3,10),(1,3,2,6),(1,2,2,8),(1,2,2,5),(1,1,4,0),(1,2,5,0),(2,3,14,0),(1,2,1,12),(1,1,1,14),(1,1,2,9),(1,2,3,11),(1,1,1,15),(1,3,2,8),(1,1,0,5),(1,3,2,5),(1,3,5,0),(1,1,10,0),(1,2,8,0),(1,1,9,0),(2,3,12,0),(2,3,10,0),(660,800,620,0),(446,520,510,0),(668,1008,1012,0),(851,1192,1229,0),(726,918,853,0),(116,184,184,0),(253,337,506,0),(199,252,231,0),(37,49,64,0),(234,310,235,0),(153,189,216,0),(420,510,755,0),(196,268,392,0),(344,414,508,0),(110,160,220,0),(56,72,64,0),(29,40,44,0),(14,16,1,0),(36,44,1,0),(58,82,64,0),(71,120,70,0),(749,1079,997,0),(161,212,152,0),(71,171,126,0),(3068,5096,52,31825),(3380,7436,3380,35101),(1,2,2,11),(1,2,3,12),(1300,2080,3640,14041),(1,1,1,18),(1,1,1,17),(1113,1515,804,0),(888,1087,627,0),(6307,11766,53,62382),(19663,25281,53,167905),(44732,107166,35404,408101),(33496,33549,84694,313655),(11236,53,28090,108439),(182,230,168,0),(682,1064,364,0),(1,3,2,10),(4576,7568,44,45321),(2244,44,8184,24451),(536,653,468,0),(351,637,649,0),(428,1234,617,0),(173,912,304,0),(11495,18975,8690,85141),(1,3,3,9),(3496,4968,46,28981),(1,2,2,9),(14260,30958,14904,122131),(1702,46,5290,15760),(1702,1702,5152,15346),(2072,37,12358,24661),(48,62,30,0),(134,213,156,0),(27,66,33,0),(9,65,18,0),(1,1,0,6),(1680,1960,1680,9521),(2912,6832,5096,20273),(1232,4648,2240,8737),(1,2,3,8),(480,576,48,3265),(864,1008,48,5713),(1152,1584,1152,7873),(160,40,800,1537),(80,320,440,817),(96,32,1216,1193),(891,1097,937,0),(103,447,149,0),(228,979,342,0),(28614,55005,41439,162793),(9405,38532,15504,58255),(9861,31236,15618,59851),(12500,15000,12500,69651),(26100,37900,20150,148751),(1,3,3,8),(6100,13900,13900,40951),(7439,9847,43,48763),(3010,5203,5246,20770),(1032,43,3956,7841),(3096,3096,11481,22891),(2365,3655,15093,19580),(2795,43,10879,21694),(1,3,2,9),(1044,36,9612,9584),(1044,1044,9360,9332),(107,172,86,0),(122,461,149,0),(580,4814,1798,3655),(1,2,3,6),(46,46,184,289),(920,1840,2806,5533),(2484,3404,10120,15193),(46,1978,1012,1243),(46,46,184,295),(1656,6532,5704,10645),(680,40,4720,4687),(680,680,4600,4567),(160,1400,2800,1681),(280,40,2200,2173),(24,1,176,0),(7788,39943,11151,32156),(2301,20178,6726,13276),(3942,24192,12096,20251),(1,3,3,6),(1421,49,8624,8596),(1716,44,8844,8806),(1716,1716,8624,8586),(748,3916,7832,4841),(2772,8272,18392,15621),(1496,44,8184,8151),(1276,9636,9636,8361)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x724c00000018828c3800001c92cd3d100020a30e41250620a30e412516,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0xf,0x10101010101010101010101010101,0⟩,
  ⟨[4],0xc51c92cd3d1,0x4040100000000000000000000000000000000000101010101000000000000000000000000000000010101010101010000000000000000000000000001010101010101010100000000000000000000000101010101010101010101000000000000000000010101010101010101010101010000000000000001010101010101010101010101010100000000000101010101010101010101010101010101,0⟩,
  ⟨[5],0x210600000004314724000008418828d0000c51c92ce40110620a30f452,0xb0af000000000000000000000000000000000000aeadacab000000000000000000000000000000001a1a1a03030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa00000000000000000000000000000000000000a91f1f00000000000000000000000000000000001f1f1f1f1f000000000000000000000000000000081a1a1b030303000000000000000000000000000803030303030303030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a81f00000000000000000000000000000000000037371b1b000000000000000000000000000000002c2c2c1b1b1b000000000000000000000000000008080808030303030000000000000000000000000808080803030303030300000000000000000008080808080303030303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7a61b000000000000000000000000000000000021212108080000000000000000000000000000002121212108080800000000000000000000000000080808080808080303000000000000000000000008080808080808030303030000000000000000080808080808080803030303030300000000000008080808080808080303030303030303000000000000000000000000000000000000000000a50000000000000000000000000000000000001c1c200100000000000000000000000000000000040404020101000000000000000000000000000001010101010101010000000000000000000000000101010101010101010100000000000000000000010101010101010101010101000000000000000101010101010101010101010101010000000000010101010101010101010101010101010100000000010101010101010101010101010101010101,0⟩,
  ⟨[6],0x10c50000000021072800000431882cd0000851c930e3c010724b34f412,0xa400000000000000000000000000000000000000a3a2a10000000000000000000000000000000000252507070700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a09f0000000000000000000000000000000000009e9d9c9b00000000000000000000000000000016161616050505000000000000000000000000030310101005050505070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a000000000000000000000000000000000000002a1e18000000000000000000000000000000001e1e1e18181800000000000000000000000000001616161603050505000000000000000000000003030303030305050505050000000000000000000303030303030505050505050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000991b00000000000000000000000000000000002a2a2a1b180000000000000000000000000000001e1e1e1e1b1818000000000000000000000000001a1a1a1a1a0303030300000000000000000000030303030303030303030505000000000000000003030303030303030303050505050000000000000003030303030303030305050505050500000000000000000000000000000000000000000000000000000000000000000000000000000000981c1c0200000000000000000000000000000097040404040101000000000000000000000000000101010404020101010000000000000000000000010101010101010101010100000000000000000001010101010101010101010101000000000000000101010101010101010101010101010000000000000101010101010101010101010101010100000000010101010101010101010101010101010101,0⟩,
  ⟨[7],0x840000000010c620000000214828c0000441c92cd3c00c620a30e411,0x9695000000000000000000000000000000000000940a0a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009300000000000000000000000000000000000000929190000000000000000000000000000000008f2b2b07070a00000000000000000000000000008e131307070a0a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000262600000000000000000000000000000000008d8c26262600000000000000000000000000008b1010101d0707070000000000000000000000008a10101010070707070700000000000000000000050505050510070707070707000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000898818180000000000000000000000000000008725252518181d000000000000000000000000001616161616050505050000000000000000000000030336361010050505050700000000000000000003030505050505050505070707000000000000000303050505050505050507070707070000000000000000000000000000000000000000000000000000000000000000000000000000000000868502000000000000000000000000000000000404040401010000000000000000000000000000840d0d0d0d0102020000000000000000000000000101010101010101010100000000000000000000010101010101010101010101000000000000000001010101010101010101010101010000000000000101010101010101010101010101010100000000000101010101010101010101010101010101,0⟩,
  ⟨[8],0x430000000000841800000010c624b0000431882cd3c00851ca30e411,0x83000000000000000000000000000000000000000c0c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082810000000000000000000000000000000000002409090900000000000000000000000000000000110909090909000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000000242424000000000000000000000000000000001313130a0a0a00000000000000000000000000801313130a0a0a0a0a00000000000000000000007f7e1111110a0a0a0a0a0900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d000000000000000000000000000000000000007c1d1d000000000000000000000000000000007b35351d1d1d0000000000000000000000000000101010101d07070700000000000000000000007a1010101010070707070700000000000000000005050505791313070707070a0a0000000000000005050505070707070707070a0a0a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000078020000000000000000000000000000000000771c1c0202000000000000000000000000000000760d0d0d0202020000000000000000000000000175040404040101010100000000000000000000010101010101010101010101000000000000000001010101010101010101010101010000000000000101010101010101010101010101010100000000000101010101010101010101010101010101,0⟩,
  ⟨[9],0x20000000000431400000000851c900000210724b3400841892cd390,0x171700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074000000000000000000000000000000000000000c0c0c00000000000000000000000000000000000c0c0c0f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073720000000000000000000000000000000000717009090900000000000000000000000000000011110909090909000000000000000000000000006f1919090909090c0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b230000000000000000000000000000000000006e232323000000000000000000000000000000131313230a0a0a00000000000000000000000000131313130a0a0a0a0a00000000000000000000006d111111110a0a0a0a0a090000000000000000000707070711110a0a0a0a0909090000000000000000000000000000000000000000000000000000000000000000000000000000000000006c020000000000000000000000000000000000006b1c0202000000000000000000000000000000006a0d0d0202020000000000000000000000000069040404040101010100000000000000000000000101010104020101010101000000000000000000010101010101010101010101010000000000000000010101010101010101010101010100000000000001010101010101010101010101010101,0⟩,
  ⟨[10],0x21000000000431480000010c520a2c00431482cc34f,0x151500000000000000000000000000000000000015151717000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068000000000000000000000000000000000000000c0c0c00000000000000000000000000000000000c0c0c0c0f000000000000000000000000000067220c0c0c0f0f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002900000000000000000000000000000000000000292929000000000000000000000000000000000066320a0a0900000000000000000000000000001111110a0a090909000000000000000000000000111111110a090909090900000000000000000000001919191909090909090c0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000001c020200000000000000000000000000000000000d0d0202020000000000000000000000000000650404040101010100000000000000000000000164040404040101010101000000000000000000000101010101010101010101010000000000000000000101010101010101010101010100000000000000010101010101010101010101010101,0⟩,
  ⟨[11],0xc00000000021460000010c51c930000210728c390,0x31343400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f00000000000000000000000000000000000f0f0f1515000000000000000000000000000000000f0f1515151500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063000000000000000000000000000000000000006233330000000000000000000000000000000000613209090900000000000000000000000000000019190909090c0c0000000000000000000000000019191909090c0c0c0c00000000000000000000605f222222090c0c0c0c0c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020000000000000000000000000000000000001c020202000000000000000000000000000000040404020101010000000000000000000000005e5d0404040101010101000000000000000000000101010404020101010101010000000000000000010101010101010101010101010100000000000001010101010101010101010101010101,0⟩,
  ⟨[12],0x8000000000210600000008418828000210620a30e,0x5c5b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000151700000000000000000000000000000000000015171717000000000000000000000000000000001517171717310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a59000000000000000000000000000000000000580c0c0c00000000000000000000000000000000570c0c0c0c0f000000000000000000000000000022220c0c0c0f0f0f0000000000000000000000005630300c0c0f0f0f0f15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000000000000000000000000000000000000550202020000000000000000000000000000000004040201010100000000000000000000000000000404040101010101000000000000000000000000540404040101010101010000000000000000000001010101020101010101010100000000000000000101010101010101010101010101,0⟩,
  ⟨[13],0xc51c92cd,0x202020000000000000000000000000000000000040201010100000000000000000000000000000004040101010101000000000000000000000000000404040101010101010000000000000000000000010404020101010101010100000000000000000001010101010101010101010101,0⟩,
  ⟨[14],0x8418828c,0x2020000000000000000000000000000000000000201010100000000000000000000000000000000040101010101000000000000000000000000000004040101010101010000000000000000000000000404040101010101010100000000000000000000010101010101010101010101,0⟩,
  ⟨[15],0x418828c,0x201010100000000000000000000000000000000040101010101000000000000000000000000000004040101010101010000000000000000000000005304040101010101010100000000000000000000010404010101010101010101,0⟩,
  ⟨[16],0x418828c,0x201010100000000000000000000000000000000040101010101000000000000000000000000000052040101010101010000000000000000000000005104040101010101010100000000000000000000504f04010101010101010101,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x9,0x10101010101010101,0⟩,
  ⟨[18],0x9,0x10101010101010101,0⟩,
  ⟨[19],0x8,0x101010101010101,0⟩,
  ⟨[20],0x8,0x101010101010101,0⟩,
  ⟨[21],0x8,0x101010101010101,0⟩,
  ⟨[22],0x1,0x1,0⟩,
  ⟨[23],0x1,0x1,0⟩,
  ⟨[24],0x1,0x1,0⟩,
  ⟨[25],0x1,0x1,0⟩,
  ⟨[26],0x1,0x1,0⟩,
  ⟨[27],0x1,0x1,0⟩,
  ⟨[28],0x1,0x1,0⟩,
  ⟨[29],0x1,0x1,0⟩,
  ⟨[30],0x1,0x1,0⟩,
  ⟨[31],0x1,0x1,0⟩,
  ⟨[32],0x1,0x1,0⟩]
def gateData2 : Array RowGate := #[
  ⟨[64],0x1,0x1,0⟩,
  ⟨[8,8],0x851ca30d,0x20100000000000000000000000000000000000d0d0101010000000000000000000000000000000d0d01010101010000000000000000000000004e020101010101010101000000000000000000004d010101010101010101010100000000000000000001010101010101010101010101,7⟩,
  ⟨[9,8],0x841c928c,0x2020000000000000000000000000000000000000d0201010000000000000000000000000000004c0d0201010101000000000000000000000000004b0d020101010101010000000000000000000000000101010101010101010100000000000000000000010101010101010101010101,7⟩,
  ⟨[9,9],0x4418828b,0x20000000000000000000000000000000000000d020201000000000000000000000000000000004a0202010101000000000000000000000000000049020201010101010000000000000000000000000102010101010101010100000000000000000000000101010101010101010101,8⟩,
  ⟨[10,7],0x841c928c,0x2020000000000000000000000000000000000000d010101000000000000000000000000000000480d0101010101000000000000000000000000004701010101010101010000000000000000000000000101010101010101010100000000000000000000010101010101010101010101,6⟩,
  ⟨[10,8],0x441892cb,0x20000000000000000000000000000000000000d020101000000000000000000000000000000000d0d0101010100000000000000000000000000460d020101010101010000000000000000000000450101010101010101010100000000000000000000000101010101010101010101,7⟩,
  ⟨[10,9],0x314824a,0xd020100000000000000000000000000000000000202010101000000000000000000000000000044020201010101010000000000000000000000000002010101010101010100000000000000000000000001010101010101010101,8⟩,
  ⟨[10,10],0x210620a,0x200200000000000000000000000000000000000002020101000000000000000000000000000000000202010101010000000000000000000000000000020101010101010100000000000000000000000001010101010101010101,9⟩,
  ⟨[11,6],0x841c928c,0x2020000000000000000000000000000000000000201010100000000000000000000000000000043040101010101000000000000000000000000004204040101010101010000000000000000000000000101010101010101010100000000000000000000010101010101010101010101,5⟩,
  ⟨[11,7],0x4418828b,0x2000000000000000000000000000000000000410201010000000000000000000000000000000040020101010100000000000000000000000000003f040101010101010000000000000000000000003e01010101010101010100000000000000000000000101010101010101010101,6⟩,
  ⟨[11,8],0x214724a,0x20100000000000000000000000000000000000d020101010000000000000000000000000000000d0201010101010000000000000000000000000004010101010101010100000000000000000000000001010101010101010101,7⟩,
  ⟨[11,9],0x210620a,0x20200000000000000000000000000000000000002020101000000000000000000000000000000000202010101010000000000000000000000000000020101010101010100000000000000000000000001010101010101010101,8⟩,
  ⟨[11,10],0x10c51c9,0x200000000000000000000000000000000000000020201000000000000000000000000000000000002020101010000000000000000000000000000000201010101010100000000000000000000000000010101010101010101,9⟩,
  ⟨[11,11],0xc51c9,0xd0202000000000000000000000000000000000020020201010000000000000000000000000000000101010101010100000000000000000000000000010101010101010101,10⟩,
  ⟨[12,6],0x314724b,0x1010100000000000000000000000000000000000101010101000000000000000000000000000000040101010101010000000000000000000000000001010101010101010100000000000000000000000101010101010101010101,5⟩,
  ⟨[12,7],0x210620a,0x10100000000000000000000000000000000000001010101000000000000000000000000000000000101010101010000000000000000000000000000010101010101010100000000000000000000000001010101010101010101,6⟩]
def gateData3 : Array RowGate := #[
  ⟨[12,8],0x210620a,0x20100000000000000000000000000000000000002010101000000000000000000000000000000000201010101010000000000000000000000000000010101010101010100000000000000000000000001010101010101010101,7⟩,
  ⟨[12,9],0xc51c9,0x20101000000000000000000000000000000000002010101010000000000000000000000000000000101010101010100000000000000000000000000010101010101010101,8⟩,
  ⟨[12,10],0xc51c9,0x20201000000000000000000000000000000000002020101010000000000000000000000000000000201010101010100000000000000000000000000010101010101010101,9⟩,
  ⟨[12,11],0xc51c9,0x200202000000000000000000000000000000000020020201010000000000000000000000000000000d01010101010100000000000000000000000000040101010101010101,10⟩,
  ⟨[12,12],0x84188,0x202000000000000000000000000000000000000020201010000000000000000000000000000000002010101010100000000000000000000000000000101010101010101,11⟩,
  ⟨[13,5],0x314724b,0x1010100000000000000000000000000000000000101010101000000000000000000000000000000040101010101010000000000000000000000000004010101010101010100000000000000000000000101010101010101010101,4⟩,
  ⟨[13,6],0x210620a,0x10100000000000000000000000000000000000001010101000000000000000000000000000000000101010101010000000000000000000000000000040101010101010100000000000000000000000001010101010101010101,5⟩,
  ⟨[13,7],0xc51c9,0x10101000000000000000000000000000000000001010101010000000000000000000000000000000101010101010100000000000000000000000000010101010101010101,6⟩,
  ⟨[13,8],0xc51c9,0x20101000000000000000000000000000000000002010101010000000000000000000000000000000101010101010100000000000000000000000000010101010101010101,7⟩,
  ⟨[13,9],0xc51c9,0x20201000000000000000000000000000000000002020101010000000000000000000000000000000101010101010100000000000000000000000000010101010101010101,8⟩,
  ⟨[13,10],0xc51c9,0x20020200000000000000000000000000000000000d020201010000000000000000000000000000000201010101010100000000000000000000000000010101010101010101,9⟩,
  ⟨[13,11],0x4188,0x200202010000000000000000000000000000000001010101010100000000000000000000000000000101010101010101,10⟩,
  ⟨[13,12],0x3147,0x201010000000000000000000000000000000000010101010100000000000000000000000000000001010101010101,11⟩,
  ⟨[13,13],0x6,0x10101010101,12⟩,
  ⟨[14,5],0x10620a,0x1010101000000000000000000000000000000000101010101010000000000000000000000000000010101010101010100000000000000000000000001010101010101010101,4⟩,
  ⟨[14,6],0xc51c9,0x10101000000000000000000000000000000000001010101010000000000000000000000000000000101010101010100000000000000000000000000010101010101010101,5⟩]
def gateData4 : Array RowGate := #[
  ⟨[14,7],0xc51c9,0x10101000000000000000000000000000000000001010101010000000000000000000000000000000101010101010100000000000000000000000000010101010101010101,6⟩,
  ⟨[14,8],0xc51c9,0x20101000000000000000000000000000000000002010101010000000000000000000000000000000101010101010100000000000000000000000000010101010101010101,7⟩,
  ⟨[14,9],0x7,0x1010101010101,8⟩,
  ⟨[14,10],0x7,0x1010101010101,9⟩,
  ⟨[14,11],0x6,0x10101010101,10⟩,
  ⟨[14,12],0x6,0x10101010101,11⟩,
  ⟨[14,13],0x6,0x10101010101,12⟩,
  ⟨[14,14],0x6,0x10101010101,13⟩,
  ⟨[15,5],0x8,0x101010101010101,4⟩,
  ⟨[15,6],0x8,0x101010101010101,5⟩,
  ⟨[15,7],0x7,0x1010101010101,6⟩,
  ⟨[15,8],0x7,0x1010101010101,7⟩,
  ⟨[15,9],0x7,0x1010101010101,8⟩,
  ⟨[15,10],0x6,0x10101010101,9⟩,
  ⟨[15,11],0x6,0x10101010101,10⟩,
  ⟨[15,12],0x6,0x10101010101,11⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,13],0x6,0x10101010101,12⟩,
  ⟨[15,14],0x5,0x101010101,13⟩,
  ⟨[15,15],0x5,0x101010101,14⟩,
  ⟨[16,4],0x8,0x101010101010101,3⟩,
  ⟨[16,5],0x8,0x101010101010101,4⟩,
  ⟨[16,6],0x7,0x1010101010101,5⟩,
  ⟨[16,7],0x7,0x1010101010101,6⟩,
  ⟨[16,8],0x7,0x1010101010101,7⟩,
  ⟨[16,9],0x6,0x10101010101,8⟩,
  ⟨[16,10],0x6,0x10101010101,9⟩,
  ⟨[16,11],0x6,0x10101010101,10⟩,
  ⟨[16,12],0x6,0x10101010101,11⟩,
  ⟨[16,13],0x5,0x101010101,12⟩,
  ⟨[16,14],0x5,0x101010101,13⟩,
  ⟨[16,15],0x5,0x101010101,14⟩,
  ⟨[16,16],0x5,0x101010101,15⟩]
def gateData6 : Array RowGate := #[
  ⟨[17,4],0x8,0x101010101010101,3⟩,
  ⟨[17,5],0x7,0x1010101010101,4⟩,
  ⟨[17,6],0x7,0x1010101010101,5⟩,
  ⟨[17,7],0x7,0x1010101010101,6⟩,
  ⟨[17,8],0x6,0x10101010101,7⟩,
  ⟨[17,9],0x6,0x10101010101,8⟩,
  ⟨[17,10],0x6,0x10101010101,9⟩,
  ⟨[17,11],0x6,0x10101010101,10⟩,
  ⟨[17,12],0x5,0x101010101,11⟩,
  ⟨[17,13],0x5,0x101010101,12⟩,
  ⟨[17,14],0x1,0x1,13⟩,
  ⟨[17,15],0x1,0x1,14⟩,
  ⟨[17,16],0x1,0x1,15⟩,
  ⟨[17,17],0x1,0x1,16⟩,
  ⟨[18,4],0x7,0x1010101010101,3⟩,
  ⟨[18,5],0x7,0x1010101010101,4⟩]
def gateData7 : Array RowGate := #[
  ⟨[18,6],0x7,0x1010101010101,5⟩,
  ⟨[18,7],0x6,0x10101010101,6⟩,
  ⟨[18,8],0x6,0x10101010101,7⟩,
  ⟨[18,9],0x6,0x10101010101,8⟩,
  ⟨[18,10],0x6,0x10101010101,9⟩,
  ⟨[18,11],0x1,0x1,10⟩,
  ⟨[18,12],0x1,0x1,11⟩,
  ⟨[18,13],0x1,0x1,12⟩,
  ⟨[18,14],0x1,0x1,13⟩,
  ⟨[18,15],0x1,0x1,14⟩,
  ⟨[18,16],0x1,0x1,15⟩,
  ⟨[18,17],0x1,0x1,16⟩,
  ⟨[18,18],0x1,0x1,17⟩,
  ⟨[19,4],0x7,0x1010101010101,3⟩,
  ⟨[19,5],0x7,0x1010101010101,4⟩,
  ⟨[19,6],0x6,0x10101010101,5⟩]
def gateData8 : Array RowGate := #[
  ⟨[19,7],0x6,0x10101010101,6⟩,
  ⟨[19,8],0x1,0x1,7⟩,
  ⟨[19,9],0x1,0x1,8⟩,
  ⟨[19,10],0x1,0x1,9⟩,
  ⟨[19,11],0x1,0x1,10⟩,
  ⟨[19,12],0x1,0x1,11⟩,
  ⟨[19,13],0x1,0x1,12⟩,
  ⟨[19,14],0x1,0x1,13⟩,
  ⟨[19,15],0x1,0x1,14⟩,
  ⟨[19,16],0x1,0x1,15⟩,
  ⟨[19,17],0x1,0x1,16⟩,
  ⟨[19,18],0x1,0x1,17⟩,
  ⟨[19,19],0x1,0x1,18⟩,
  ⟨[20,4],0x7,0x1010101010101,3⟩,
  ⟨[20,5],0x1,0x1,4⟩,
  ⟨[20,6],0x1,0x1,5⟩]
def gateData9 : Array RowGate := #[
  ⟨[20,7],0x1,0x1,6⟩,
  ⟨[20,8],0x1,0x1,7⟩,
  ⟨[20,9],0x1,0x1,8⟩,
  ⟨[20,10],0x1,0x1,9⟩,
  ⟨[20,11],0x1,0x1,10⟩,
  ⟨[20,12],0x1,0x1,11⟩,
  ⟨[20,13],0x1,0x1,12⟩,
  ⟨[20,14],0x1,0x1,13⟩,
  ⟨[20,15],0x1,0x1,14⟩,
  ⟨[20,16],0x1,0x1,15⟩,
  ⟨[20,17],0x1,0x1,16⟩,
  ⟨[20,18],0x1,0x1,17⟩,
  ⟨[20,19],0x1,0x1,18⟩,
  ⟨[20,20],0x1,0x1,19⟩,
  ⟨[21,4],0x1,0x1,3⟩,
  ⟨[21,5],0x1,0x1,4⟩]
def gateData10 : Array RowGate := #[
  ⟨[21,6],0x1,0x1,5⟩,
  ⟨[21,7],0x1,0x1,6⟩,
  ⟨[21,8],0x1,0x1,7⟩,
  ⟨[21,9],0x1,0x1,8⟩,
  ⟨[21,10],0x1,0x1,9⟩,
  ⟨[21,11],0x1,0x1,10⟩,
  ⟨[21,12],0x1,0x1,11⟩,
  ⟨[21,13],0x1,0x1,12⟩,
  ⟨[21,14],0x1,0x1,13⟩,
  ⟨[21,15],0x1,0x1,14⟩,
  ⟨[21,16],0x1,0x1,15⟩,
  ⟨[21,17],0x1,0x1,16⟩,
  ⟨[21,18],0x1,0x1,17⟩,
  ⟨[21,19],0x1,0x1,18⟩,
  ⟨[21,20],0x1,0x1,19⟩,
  ⟨[21,21],0x1,0x1,20⟩]
def gateData11 : Array RowGate := #[
  ⟨[22,3],0x1,0x1,2⟩,
  ⟨[22,4],0x1,0x1,3⟩,
  ⟨[22,5],0x1,0x1,4⟩,
  ⟨[22,6],0x1,0x1,5⟩,
  ⟨[22,7],0x1,0x1,6⟩,
  ⟨[22,8],0x1,0x1,7⟩,
  ⟨[22,9],0x1,0x1,8⟩,
  ⟨[22,10],0x1,0x1,9⟩,
  ⟨[22,11],0x1,0x1,10⟩,
  ⟨[22,12],0x1,0x1,11⟩,
  ⟨[22,13],0x1,0x1,12⟩,
  ⟨[22,14],0x1,0x1,13⟩,
  ⟨[22,15],0x1,0x1,14⟩,
  ⟨[22,16],0x1,0x1,15⟩,
  ⟨[22,17],0x1,0x1,16⟩,
  ⟨[22,18],0x1,0x1,17⟩]
def gateData12 : Array RowGate := #[
  ⟨[22,19],0x1,0x1,18⟩,
  ⟨[22,20],0x1,0x1,19⟩,
  ⟨[23,3],0x1,0x1,2⟩,
  ⟨[23,4],0x1,0x1,3⟩,
  ⟨[23,5],0x1,0x1,4⟩,
  ⟨[23,6],0x1,0x1,5⟩,
  ⟨[23,7],0x1,0x1,6⟩,
  ⟨[23,8],0x1,0x1,7⟩,
  ⟨[23,9],0x1,0x1,8⟩,
  ⟨[23,10],0x1,0x1,9⟩,
  ⟨[23,11],0x1,0x1,10⟩,
  ⟨[23,12],0x1,0x1,11⟩,
  ⟨[23,13],0x1,0x1,12⟩,
  ⟨[23,14],0x1,0x1,13⟩,
  ⟨[23,15],0x1,0x1,14⟩,
  ⟨[23,16],0x1,0x1,15⟩]
def gateData13 : Array RowGate := #[
  ⟨[23,17],0x1,0x1,16⟩,
  ⟨[23,18],0x1,0x1,17⟩,
  ⟨[24,3],0x1,0x1,2⟩,
  ⟨[24,4],0x1,0x1,3⟩,
  ⟨[24,5],0x1,0x1,4⟩,
  ⟨[24,6],0x1,0x1,5⟩,
  ⟨[24,7],0x1,0x1,6⟩,
  ⟨[24,8],0x1,0x1,7⟩,
  ⟨[24,9],0x1,0x1,8⟩,
  ⟨[24,10],0x1,0x1,9⟩,
  ⟨[24,11],0x1,0x1,10⟩,
  ⟨[24,12],0x1,0x1,11⟩,
  ⟨[24,13],0x1,0x1,12⟩,
  ⟨[24,14],0x1,0x1,13⟩,
  ⟨[24,15],0x1,0x1,14⟩,
  ⟨[24,16],0x1,0x1,15⟩]
def gateData14 : Array RowGate := #[
  ⟨[25,3],0x1,0x1,2⟩,
  ⟨[25,4],0x1,0x1,3⟩,
  ⟨[25,5],0x1,0x1,4⟩,
  ⟨[25,6],0x1,0x1,5⟩,
  ⟨[25,7],0x1,0x1,6⟩,
  ⟨[25,8],0x1,0x1,7⟩,
  ⟨[25,9],0x1,0x1,8⟩,
  ⟨[25,10],0x1,0x1,9⟩,
  ⟨[25,11],0x1,0x1,10⟩,
  ⟨[25,12],0x1,0x1,11⟩,
  ⟨[25,13],0x1,0x1,12⟩,
  ⟨[25,14],0x1,0x1,13⟩,
  ⟨[26,3],0x1,0x1,2⟩,
  ⟨[26,4],0x1,0x1,3⟩,
  ⟨[26,5],0x1,0x1,4⟩,
  ⟨[26,6],0x1,0x1,5⟩]
def gateData15 : Array RowGate := #[
  ⟨[26,7],0x1,0x1,6⟩,
  ⟨[26,8],0x1,0x1,7⟩,
  ⟨[26,9],0x1,0x1,8⟩,
  ⟨[26,10],0x1,0x1,9⟩,
  ⟨[26,11],0x1,0x1,10⟩,
  ⟨[26,12],0x1,0x1,11⟩,
  ⟨[27,3],0x1,0x1,2⟩,
  ⟨[27,4],0x1,0x1,3⟩,
  ⟨[27,5],0x1,0x1,4⟩,
  ⟨[27,6],0x1,0x1,5⟩,
  ⟨[27,7],0x1,0x1,6⟩,
  ⟨[27,8],0x1,0x1,7⟩,
  ⟨[27,9],0x1,0x1,8⟩,
  ⟨[27,10],0x1,0x1,9⟩,
  ⟨[28,3],0x1,0x1,2⟩,
  ⟨[28,4],0x1,0x1,3⟩]
def gateData16 : Array RowGate := #[
  ⟨[28,5],0x1,0x1,4⟩,
  ⟨[28,6],0x1,0x1,5⟩,
  ⟨[28,7],0x1,0x1,6⟩,
  ⟨[28,8],0x1,0x1,7⟩,
  ⟨[29,3],0x1,0x1,2⟩,
  ⟨[29,4],0x1,0x1,3⟩,
  ⟨[29,5],0x1,0x1,4⟩,
  ⟨[29,6],0x1,0x1,5⟩,
  ⟨[30,3],0x1,0x1,2⟩,
  ⟨[30,4],0x1,0x1,3⟩,
  ⟨[32,32],0x1,0x1,31⟩,
  ⟨[33,31],0x1,0x1,30⟩,
  ⟨[34,30],0x1,0x1,29⟩,
  ⟨[35,29],0x1,0x1,28⟩,
  ⟨[36,28],0x1,0x1,27⟩,
  ⟨[37,27],0x1,0x1,26⟩]
def gateData17 : Array RowGate := #[
  ⟨[38,26],0x1,0x1,25⟩,
  ⟨[39,25],0x1,0x1,24⟩,
  ⟨[40,24],0x1,0x1,23⟩,
  ⟨[41,23],0x1,0x1,22⟩,
  ⟨[42,22],0x1,0x1,21⟩,
  ⟨[43,21],0x1,0x1,20⟩,
  ⟨[44,20],0x1,0x1,19⟩,
  ⟨[45,19],0x1,0x1,18⟩,
  ⟨[46,18],0x1,0x1,17⟩,
  ⟨[47,17],0x1,0x1,16⟩,
  ⟨[48,16],0x1,0x1,15⟩,
  ⟨[49,15],0x1,0x1,14⟩,
  ⟨[50,14],0x1,0x1,13⟩,
  ⟨[51,13],0x1,0x1,12⟩,
  ⟨[52,12],0x1,0x1,11⟩,
  ⟨[53,11],0x1,0x1,10⟩]
def gateData18 : Array RowGate := #[
  ⟨[54,10],0x1,0x1,9⟩,
  ⟨[55,9],0x1,0x1,8⟩,
  ⟨[56,8],0x1,0x1,7⟩,
  ⟨[57,7],0x1,0x1,6⟩,
  ⟨[58,6],0x1,0x1,5⟩,
  ⟨[59,5],0x1,0x1,4⟩,
  ⟨[60,4],0x1,0x1,3⟩,
  ⟨[61,3],0x1,0x1,2⟩,
  ⟨[62,2],0x1,0x1,1⟩,
  ⟨[8,8,8],0x45209,0x6000000000000000000000000000000000028280b0b0b00000000000000000000000000003d281414140b0b0b00000000000000000000000000000000000000000000,33⟩,
  ⟨[9,8,8],0x4188,0x2706060600000000000000000000000000000000280b0b0b0b0b00000000000000000000000000000000000000000000,33⟩,
  ⟨[9,9,8],0x4188,0x3c0b060600000000000000000000000000000000140b0b0b0b0b00000000000000000000000000000000000000000000,34⟩,
  ⟨[9,9,9],0x3147,0xb0b060000000000000000000000000000000000140b0b0b0b00000000000000000000000000000000000000000000,35⟩,
  ⟨[10,8,8],0x3148,0x6121200000000000000000000000000000000000b0b06060600000000000000000000000000000000000000000000,33⟩,
  ⟨[10,9,8],0x3147,0x2f061200000000000000000000000000000000000b0b0b060600000000000000000000000000000000000000000000,34⟩,
  ⟨[10,9,9],0x2107,0x6060000000000000000000000000000000000000b0b0b0600000000000000000000000000000000000000000000,35⟩]
def gateData19 : Array RowGate := #[
  ⟨[10,10,7],0x3147,0x2f061200000000000000000000000000000000000b0b0b060600000000000000000000000000000000000000000000,36⟩,
  ⟨[10,10,8],0x3147,0x2706060000000000000000000000000000000000270b0b0b0600000000000000000000000000000000000000000000,37⟩,
  ⟨[10,10,9],0x2106,0x27060000000000000000000000000000000000000b0b0b0b00000000000000000000000000000000000000000000,38⟩,
  ⟨[10,10,10],0xc6,0xb0b0b00000000000000000000000000000000000000000000,39⟩,
  ⟨[11,8,8],0x1107,0x3b0000000000000000000000000000000000000606061200000000000000000000000000000000000000000000,33⟩,
  ⟨[11,9,8],0x2107,0x12120000000000000000000000000000000000000606060600000000000000000000000000000000000000000000,34⟩,
  ⟨[11,9,9],0x1107,0x120000000000000000000000000000000000000606060600000000000000000000000000000000000000000000,35⟩,
  ⟨[11,10,7],0x2107,0x12120000000000000000000000000000000000000606060600000000000000000000000000000000000000000000,36⟩,
  ⟨[11,10,8],0x2106,0x3a120000000000000000000000000000000000000606060600000000000000000000000000000000000000000000,37⟩,
  ⟨[11,10,9],0xc6,0x6060600000000000000000000000000000000000000000000,38⟩,
  ⟨[11,10,10],0xc5,0xb060600000000000000000000000000000000000000000000,39⟩,
  ⟨[11,11,6],0x2107,0x12120000000000000000000000000000000000000606060600000000000000000000000000000000000000000000,40⟩,
  ⟨[11,11,7],0x1107,0x120000000000000000000000000000000000000606060600000000000000000000000000000000000000000000,41⟩,
  ⟨[11,11,8],0xc6,0x6060600000000000000000000000000000000000000000000,42⟩,
  ⟨[11,11,9],0xc5,0xb060600000000000000000000000000000000000000000000,43⟩,
  ⟨[11,11,10],0x5,0x0,44⟩]
def gateData20 : Array RowGate := #[
  ⟨[11,11,11],0x4,0x0,45⟩,
  ⟨[12,8,8],0x1107,0x390000000000000000000000000000000000000612121200000000000000000000000000000000000000000000,33⟩,
  ⟨[12,9,8],0x5,0x0,34⟩,
  ⟨[12,9,9],0x5,0x0,35⟩,
  ⟨[12,10,7],0x5,0x0,36⟩,
  ⟨[12,10,8],0x5,0x0,37⟩,
  ⟨[12,10,9],0x5,0x0,38⟩,
  ⟨[12,10,10],0x5,0x0,39⟩,
  ⟨[12,11,6],0x5,0x0,40⟩,
  ⟨[12,11,7],0x5,0x0,41⟩,
  ⟨[12,11,8],0x5,0x0,42⟩,
  ⟨[12,11,9],0x5,0x0,43⟩,
  ⟨[12,11,10],0x4,0x0,44⟩,
  ⟨[12,11,11],0x4,0x0,45⟩,
  ⟨[12,12,6],0x5,0x0,46⟩,
  ⟨[12,12,7],0x5,0x0,47⟩]
def gateData21 : Array RowGate := #[
  ⟨[12,12,8],0x5,0x0,48⟩,
  ⟨[12,12,9],0x4,0x0,49⟩,
  ⟨[12,12,10],0x4,0x0,50⟩,
  ⟨[12,12,11],0x4,0x0,51⟩,
  ⟨[12,12,12],0x4,0x0,52⟩,
  ⟨[13,8,8],0x5,0x0,33⟩,
  ⟨[13,9,8],0x5,0x0,34⟩,
  ⟨[13,9,9],0x5,0x0,35⟩,
  ⟨[13,10,7],0x5,0x0,36⟩,
  ⟨[13,10,8],0x5,0x0,37⟩,
  ⟨[13,10,9],0x5,0x0,38⟩,
  ⟨[13,10,10],0x4,0x0,39⟩,
  ⟨[13,11,6],0x5,0x0,40⟩,
  ⟨[13,11,7],0x5,0x0,41⟩,
  ⟨[13,11,8],0x5,0x0,42⟩,
  ⟨[13,11,9],0x4,0x0,43⟩]
def gateData22 : Array RowGate := #[
  ⟨[13,11,10],0x4,0x0,44⟩,
  ⟨[13,11,11],0x4,0x0,45⟩,
  ⟨[13,12,6],0x5,0x0,46⟩,
  ⟨[13,12,7],0x5,0x0,47⟩,
  ⟨[13,12,8],0x4,0x0,48⟩,
  ⟨[13,12,9],0x4,0x0,49⟩,
  ⟨[13,12,10],0x4,0x0,50⟩,
  ⟨[13,12,11],0x4,0x0,51⟩,
  ⟨[13,12,12],0x3,0x0,52⟩,
  ⟨[13,13,5],0x5,0x0,53⟩,
  ⟨[13,13,6],0x5,0x0,54⟩,
  ⟨[13,13,7],0x4,0x0,55⟩,
  ⟨[13,13,8],0x4,0x0,56⟩,
  ⟨[13,13,9],0x4,0x0,57⟩,
  ⟨[13,13,10],0x4,0x0,58⟩,
  ⟨[13,13,11],0x3,0x0,59⟩]
def gateData23 : Array RowGate := #[
  ⟨[13,13,12],0x3,0x0,60⟩,
  ⟨[13,13,13],0x1,0x0,61⟩,
  ⟨[14,8,8],0x5,0x0,33⟩,
  ⟨[14,9,8],0x5,0x0,34⟩,
  ⟨[14,9,9],0x5,0x0,35⟩,
  ⟨[14,10,7],0x5,0x0,36⟩,
  ⟨[14,10,8],0x5,0x0,37⟩,
  ⟨[14,10,9],0x4,0x0,38⟩,
  ⟨[14,10,10],0x4,0x0,39⟩,
  ⟨[14,11,6],0x5,0x0,40⟩,
  ⟨[14,11,7],0x5,0x0,41⟩,
  ⟨[14,11,8],0x4,0x0,42⟩,
  ⟨[14,11,9],0x4,0x0,43⟩,
  ⟨[14,11,10],0x4,0x0,44⟩,
  ⟨[14,11,11],0x4,0x0,45⟩,
  ⟨[14,12,6],0x5,0x0,46⟩]
def gateData24 : Array RowGate := #[
  ⟨[14,12,7],0x4,0x0,47⟩,
  ⟨[14,12,8],0x4,0x0,48⟩,
  ⟨[14,12,9],0x4,0x0,49⟩,
  ⟨[14,12,10],0x4,0x0,50⟩,
  ⟨[14,12,11],0x1,0x0,51⟩,
  ⟨[14,12,12],0x1,0x0,52⟩,
  ⟨[14,13,5],0x5,0x0,53⟩,
  ⟨[14,13,6],0x4,0x0,54⟩,
  ⟨[14,13,7],0x4,0x0,55⟩,
  ⟨[14,13,8],0x4,0x0,56⟩,
  ⟨[14,13,9],0x4,0x0,57⟩,
  ⟨[14,13,10],0x1,0x0,58⟩,
  ⟨[14,13,11],0x1,0x0,59⟩,
  ⟨[14,13,12],0x1,0x0,60⟩,
  ⟨[14,13,13],0x1,0x0,61⟩,
  ⟨[14,14,5],0x4,0x0,62⟩]
def gateData25 : Array RowGate := #[
  ⟨[14,14,6],0x4,0x0,63⟩,
  ⟨[14,14,7],0x4,0x0,64⟩,
  ⟨[14,14,8],0x4,0x0,65⟩,
  ⟨[14,14,9],0x1,0x0,66⟩,
  ⟨[14,14,10],0x1,0x0,67⟩,
  ⟨[14,14,11],0x1,0x0,68⟩,
  ⟨[14,14,12],0x1,0x0,69⟩,
  ⟨[14,14,13],0x1,0x0,70⟩,
  ⟨[14,14,14],0x1,0x0,71⟩,
  ⟨[15,8,8],0x5,0x0,33⟩,
  ⟨[15,9,8],0x5,0x0,34⟩,
  ⟨[15,9,9],0x4,0x0,35⟩,
  ⟨[15,10,7],0x5,0x0,36⟩,
  ⟨[15,10,8],0x4,0x0,37⟩,
  ⟨[15,10,9],0x4,0x0,38⟩,
  ⟨[15,10,10],0x1,0x0,39⟩]
def gateData26 : Array RowGate := #[
  ⟨[15,11,6],0x5,0x0,40⟩,
  ⟨[15,11,7],0x4,0x0,41⟩,
  ⟨[15,11,8],0x4,0x0,42⟩,
  ⟨[15,11,9],0x1,0x0,43⟩,
  ⟨[15,11,10],0x1,0x0,44⟩,
  ⟨[15,11,11],0x1,0x0,45⟩,
  ⟨[15,12,6],0x4,0x0,46⟩,
  ⟨[15,12,7],0x4,0x0,47⟩,
  ⟨[15,12,8],0x1,0x0,48⟩,
  ⟨[15,12,9],0x1,0x0,49⟩,
  ⟨[15,12,10],0x1,0x0,50⟩,
  ⟨[15,12,11],0x1,0x0,51⟩,
  ⟨[15,12,12],0x1,0x0,52⟩,
  ⟨[15,13,5],0x4,0x0,53⟩,
  ⟨[15,13,6],0x4,0x0,54⟩,
  ⟨[15,13,7],0x1,0x0,55⟩]
def gateData27 : Array RowGate := #[
  ⟨[15,13,8],0x1,0x0,56⟩,
  ⟨[15,13,9],0x1,0x0,57⟩,
  ⟨[15,13,10],0x1,0x0,58⟩,
  ⟨[15,13,11],0x1,0x0,59⟩,
  ⟨[15,13,12],0x1,0x0,60⟩,
  ⟨[15,13,13],0x1,0x0,61⟩,
  ⟨[15,14,5],0x4,0x0,62⟩,
  ⟨[15,14,6],0x1,0x0,63⟩,
  ⟨[15,14,7],0x1,0x0,64⟩,
  ⟨[15,14,8],0x1,0x0,65⟩,
  ⟨[15,14,9],0x1,0x0,66⟩,
  ⟨[15,14,10],0x1,0x0,67⟩,
  ⟨[15,14,11],0x1,0x0,68⟩,
  ⟨[15,14,12],0x1,0x0,69⟩,
  ⟨[15,14,13],0x1,0x0,70⟩,
  ⟨[15,14,14],0x1,0x0,71⟩]
def gateData28 : Array RowGate := #[
  ⟨[15,15,5],0x1,0x0,72⟩,
  ⟨[15,15,6],0x1,0x0,73⟩,
  ⟨[15,15,7],0x1,0x0,74⟩,
  ⟨[15,15,8],0x1,0x0,75⟩,
  ⟨[15,15,9],0x1,0x0,76⟩,
  ⟨[15,15,10],0x1,0x0,77⟩,
  ⟨[15,15,11],0x1,0x0,78⟩,
  ⟨[15,15,12],0x1,0x0,79⟩,
  ⟨[15,15,13],0x1,0x0,80⟩,
  ⟨[15,15,14],0x1,0x0,81⟩,
  ⟨[15,15,15],0x1,0x0,82⟩,
  ⟨[16,8,8],0x5,0x0,33⟩,
  ⟨[16,9,8],0x1,0x0,34⟩,
  ⟨[16,9,9],0x1,0x0,35⟩,
  ⟨[16,10,7],0x1,0x0,36⟩,
  ⟨[16,10,8],0x1,0x0,37⟩]
def gateData29 : Array RowGate := #[
  ⟨[16,10,9],0x1,0x0,38⟩,
  ⟨[16,10,10],0x1,0x0,39⟩,
  ⟨[16,11,6],0x1,0x0,40⟩,
  ⟨[16,11,7],0x1,0x0,41⟩,
  ⟨[16,11,8],0x1,0x0,42⟩,
  ⟨[16,11,9],0x1,0x0,43⟩,
  ⟨[16,11,10],0x1,0x0,44⟩,
  ⟨[16,11,11],0x1,0x0,45⟩,
  ⟨[16,12,6],0x1,0x0,46⟩,
  ⟨[16,12,7],0x1,0x0,47⟩,
  ⟨[16,12,8],0x1,0x0,48⟩,
  ⟨[16,12,9],0x1,0x0,49⟩,
  ⟨[16,12,10],0x1,0x0,50⟩,
  ⟨[16,12,11],0x1,0x0,51⟩,
  ⟨[16,12,12],0x1,0x0,52⟩,
  ⟨[16,13,5],0x1,0x0,53⟩]
def gateData30 : Array RowGate := #[
  ⟨[16,13,6],0x1,0x0,54⟩,
  ⟨[16,13,7],0x1,0x0,55⟩,
  ⟨[16,13,8],0x1,0x0,56⟩,
  ⟨[16,13,9],0x1,0x0,57⟩,
  ⟨[16,13,10],0x1,0x0,58⟩,
  ⟨[16,13,11],0x1,0x0,59⟩,
  ⟨[16,13,12],0x1,0x0,60⟩,
  ⟨[16,13,13],0x1,0x0,61⟩,
  ⟨[16,14,5],0x1,0x0,62⟩,
  ⟨[16,14,6],0x1,0x0,63⟩,
  ⟨[16,14,7],0x1,0x0,64⟩,
  ⟨[16,14,8],0x1,0x0,65⟩,
  ⟨[16,14,9],0x1,0x0,66⟩,
  ⟨[16,14,10],0x1,0x0,67⟩,
  ⟨[16,14,11],0x1,0x0,68⟩,
  ⟨[16,14,12],0x1,0x0,69⟩]
def gateData31 : Array RowGate := #[
  ⟨[16,14,13],0x1,0x0,70⟩,
  ⟨[16,14,14],0x1,0x0,71⟩,
  ⟨[16,15,5],0x1,0x0,72⟩,
  ⟨[16,15,6],0x1,0x0,73⟩,
  ⟨[16,15,7],0x1,0x0,74⟩,
  ⟨[16,15,8],0x1,0x0,75⟩,
  ⟨[16,15,9],0x1,0x0,76⟩,
  ⟨[16,15,10],0x1,0x0,77⟩,
  ⟨[16,15,11],0x1,0x0,78⟩,
  ⟨[16,15,12],0x1,0x0,79⟩,
  ⟨[16,15,13],0x1,0x0,80⟩,
  ⟨[16,15,14],0x1,0x0,81⟩,
  ⟨[16,15,15],0x1,0x0,82⟩,
  ⟨[16,16,4],0x1,0x0,83⟩,
  ⟨[16,16,5],0x1,0x0,84⟩,
  ⟨[16,16,6],0x1,0x0,85⟩]
def gateData32 : Array RowGate := #[
  ⟨[16,16,7],0x1,0x0,86⟩,
  ⟨[16,16,8],0x1,0x0,87⟩,
  ⟨[16,16,9],0x1,0x0,88⟩,
  ⟨[16,16,10],0x1,0x0,89⟩,
  ⟨[16,16,11],0x1,0x0,90⟩,
  ⟨[16,16,12],0x1,0x0,91⟩,
  ⟨[16,16,13],0x1,0x0,92⟩,
  ⟨[16,16,14],0x1,0x0,93⟩,
  ⟨[16,16,15],0x1,0x0,94⟩,
  ⟨[16,16,16],0x1,0x0,95⟩,
  ⟨[17,8,8],0x1,0x0,33⟩,
  ⟨[17,9,8],0x1,0x0,34⟩,
  ⟨[17,9,9],0x1,0x0,35⟩,
  ⟨[17,10,7],0x1,0x0,36⟩,
  ⟨[17,10,8],0x1,0x0,37⟩,
  ⟨[17,10,9],0x1,0x0,38⟩]
def gateData33 : Array RowGate := #[
  ⟨[17,10,10],0x1,0x0,39⟩,
  ⟨[17,11,6],0x1,0x0,40⟩,
  ⟨[17,11,7],0x1,0x0,41⟩,
  ⟨[17,11,8],0x1,0x0,42⟩,
  ⟨[17,11,9],0x1,0x0,43⟩,
  ⟨[17,11,10],0x1,0x0,44⟩,
  ⟨[17,11,11],0x1,0x0,45⟩,
  ⟨[17,12,6],0x1,0x0,46⟩,
  ⟨[17,12,7],0x1,0x0,47⟩,
  ⟨[17,12,8],0x1,0x0,48⟩,
  ⟨[17,12,9],0x1,0x0,49⟩,
  ⟨[17,12,10],0x1,0x0,50⟩,
  ⟨[17,12,11],0x1,0x0,51⟩,
  ⟨[17,12,12],0x1,0x0,52⟩,
  ⟨[17,13,5],0x1,0x0,53⟩,
  ⟨[17,13,6],0x1,0x0,54⟩]
def gateData34 : Array RowGate := #[
  ⟨[17,13,7],0x1,0x0,55⟩,
  ⟨[17,13,8],0x1,0x0,56⟩,
  ⟨[17,13,9],0x1,0x0,57⟩,
  ⟨[17,13,10],0x1,0x0,58⟩,
  ⟨[17,13,11],0x1,0x0,59⟩,
  ⟨[17,13,12],0x1,0x0,60⟩,
  ⟨[17,13,13],0x1,0x0,61⟩,
  ⟨[17,14,5],0x1,0x0,62⟩,
  ⟨[17,14,6],0x1,0x0,63⟩,
  ⟨[17,14,7],0x1,0x0,64⟩,
  ⟨[17,14,8],0x1,0x0,65⟩,
  ⟨[17,14,9],0x1,0x0,66⟩,
  ⟨[17,14,10],0x1,0x0,67⟩,
  ⟨[17,14,11],0x1,0x0,68⟩,
  ⟨[17,14,12],0x1,0x0,69⟩,
  ⟨[17,14,13],0x1,0x0,70⟩]
def gateData35 : Array RowGate := #[
  ⟨[17,14,14],0x1,0x0,71⟩,
  ⟨[17,15,5],0x1,0x0,72⟩,
  ⟨[17,15,6],0x1,0x0,73⟩,
  ⟨[17,15,7],0x1,0x0,74⟩,
  ⟨[17,15,8],0x1,0x0,75⟩,
  ⟨[17,15,9],0x1,0x0,76⟩,
  ⟨[17,15,10],0x1,0x0,77⟩,
  ⟨[17,15,11],0x1,0x0,78⟩,
  ⟨[17,15,12],0x1,0x0,79⟩,
  ⟨[17,15,13],0x1,0x0,80⟩,
  ⟨[17,15,14],0x1,0x0,81⟩,
  ⟨[17,15,15],0x1,0x0,82⟩,
  ⟨[17,16,4],0x1,0x0,83⟩,
  ⟨[17,16,5],0x1,0x0,84⟩,
  ⟨[17,16,6],0x1,0x0,85⟩,
  ⟨[17,16,7],0x1,0x0,86⟩]
def gateData36 : Array RowGate := #[
  ⟨[17,16,8],0x1,0x0,87⟩,
  ⟨[17,16,9],0x1,0x0,88⟩,
  ⟨[17,16,10],0x1,0x0,89⟩,
  ⟨[17,16,11],0x1,0x0,90⟩,
  ⟨[17,16,12],0x1,0x0,91⟩,
  ⟨[17,16,13],0x1,0x0,92⟩,
  ⟨[17,16,14],0x1,0x0,93⟩,
  ⟨[17,17,4],0x1,0x0,96⟩,
  ⟨[17,17,5],0x1,0x0,97⟩,
  ⟨[17,17,6],0x1,0x0,98⟩,
  ⟨[17,17,7],0x1,0x0,99⟩,
  ⟨[17,17,8],0x1,0x0,100⟩,
  ⟨[17,17,9],0x1,0x0,101⟩,
  ⟨[17,17,10],0x1,0x0,102⟩,
  ⟨[17,17,11],0x1,0x0,103⟩,
  ⟨[17,17,12],0x1,0x0,104⟩]
def gateData37 : Array RowGate := #[
  ⟨[17,17,13],0x1,0x0,105⟩,
  ⟨[18,8,8],0x1,0x0,33⟩,
  ⟨[18,9,8],0x1,0x0,34⟩,
  ⟨[18,9,9],0x1,0x0,35⟩,
  ⟨[18,10,7],0x1,0x0,36⟩,
  ⟨[18,10,8],0x1,0x0,37⟩,
  ⟨[18,10,9],0x1,0x0,38⟩,
  ⟨[18,10,10],0x1,0x0,39⟩,
  ⟨[18,11,6],0x1,0x0,40⟩,
  ⟨[18,11,7],0x1,0x0,41⟩,
  ⟨[18,11,8],0x1,0x0,42⟩,
  ⟨[18,11,9],0x1,0x0,43⟩,
  ⟨[18,11,10],0x1,0x0,44⟩,
  ⟨[18,11,11],0x1,0x0,45⟩,
  ⟨[18,12,6],0x1,0x0,46⟩,
  ⟨[18,12,7],0x1,0x0,47⟩]
def gateData38 : Array RowGate := #[
  ⟨[18,12,8],0x1,0x0,48⟩,
  ⟨[18,12,9],0x1,0x0,49⟩,
  ⟨[18,12,10],0x1,0x0,50⟩,
  ⟨[18,12,11],0x1,0x0,51⟩,
  ⟨[18,12,12],0x1,0x0,52⟩,
  ⟨[18,13,5],0x1,0x0,53⟩,
  ⟨[18,13,6],0x1,0x0,54⟩,
  ⟨[18,13,7],0x1,0x0,55⟩,
  ⟨[18,13,8],0x1,0x0,56⟩,
  ⟨[18,13,9],0x1,0x0,57⟩,
  ⟨[18,13,10],0x1,0x0,58⟩,
  ⟨[18,13,11],0x1,0x0,59⟩,
  ⟨[18,13,12],0x1,0x0,60⟩,
  ⟨[18,13,13],0x1,0x0,61⟩,
  ⟨[18,14,5],0x1,0x0,62⟩,
  ⟨[18,14,6],0x1,0x0,63⟩]
def gateData39 : Array RowGate := #[
  ⟨[18,14,7],0x1,0x0,64⟩,
  ⟨[18,14,8],0x1,0x0,65⟩,
  ⟨[18,14,9],0x1,0x0,66⟩,
  ⟨[18,14,10],0x1,0x0,67⟩,
  ⟨[18,14,11],0x1,0x0,68⟩,
  ⟨[18,14,12],0x1,0x0,69⟩,
  ⟨[18,14,13],0x1,0x0,70⟩,
  ⟨[18,14,14],0x1,0x0,71⟩,
  ⟨[18,15,5],0x1,0x0,72⟩,
  ⟨[18,15,6],0x1,0x0,73⟩,
  ⟨[18,15,7],0x1,0x0,74⟩,
  ⟨[18,15,8],0x1,0x0,75⟩,
  ⟨[18,15,9],0x1,0x0,76⟩,
  ⟨[18,15,10],0x1,0x0,77⟩,
  ⟨[18,15,11],0x1,0x0,78⟩,
  ⟨[18,15,12],0x1,0x0,79⟩]
def gateData40 : Array RowGate := #[
  ⟨[18,15,13],0x1,0x0,80⟩,
  ⟨[18,16,4],0x1,0x0,83⟩,
  ⟨[18,16,5],0x1,0x0,84⟩,
  ⟨[18,16,6],0x1,0x0,85⟩,
  ⟨[18,16,7],0x1,0x0,86⟩,
  ⟨[18,16,8],0x1,0x0,87⟩,
  ⟨[18,16,9],0x1,0x0,88⟩,
  ⟨[18,16,10],0x1,0x0,89⟩,
  ⟨[18,16,11],0x1,0x0,90⟩,
  ⟨[18,16,12],0x1,0x0,91⟩,
  ⟨[18,17,4],0x1,0x0,96⟩,
  ⟨[18,17,5],0x1,0x0,97⟩,
  ⟨[18,17,6],0x1,0x0,98⟩,
  ⟨[18,17,7],0x1,0x0,99⟩,
  ⟨[18,17,8],0x1,0x0,100⟩,
  ⟨[18,17,9],0x1,0x0,101⟩]
def gateData41 : Array RowGate := #[
  ⟨[18,17,10],0x1,0x0,102⟩,
  ⟨[18,17,11],0x1,0x0,103⟩,
  ⟨[18,18,4],0x1,0x0,110⟩,
  ⟨[18,18,5],0x1,0x0,111⟩,
  ⟨[18,18,6],0x1,0x0,112⟩,
  ⟨[18,18,7],0x1,0x0,113⟩,
  ⟨[18,18,8],0x1,0x0,114⟩,
  ⟨[18,18,9],0x1,0x0,115⟩,
  ⟨[18,18,10],0x1,0x0,116⟩,
  ⟨[19,8,8],0x1,0x0,33⟩,
  ⟨[19,9,8],0x1,0x0,34⟩,
  ⟨[19,9,9],0x1,0x0,35⟩,
  ⟨[19,10,7],0x1,0x0,36⟩,
  ⟨[19,10,8],0x1,0x0,37⟩,
  ⟨[19,10,9],0x1,0x0,38⟩,
  ⟨[19,10,10],0x1,0x0,39⟩]
def gateData42 : Array RowGate := #[
  ⟨[19,11,6],0x1,0x0,40⟩,
  ⟨[19,11,7],0x1,0x0,41⟩,
  ⟨[19,11,8],0x1,0x0,42⟩,
  ⟨[19,11,9],0x1,0x0,43⟩,
  ⟨[19,11,10],0x1,0x0,44⟩,
  ⟨[19,11,11],0x1,0x0,45⟩,
  ⟨[19,12,6],0x1,0x0,46⟩,
  ⟨[19,12,7],0x1,0x0,47⟩,
  ⟨[19,12,8],0x1,0x0,48⟩,
  ⟨[19,12,9],0x1,0x0,49⟩,
  ⟨[19,12,10],0x1,0x0,50⟩,
  ⟨[19,12,11],0x1,0x0,51⟩,
  ⟨[19,12,12],0x1,0x0,52⟩,
  ⟨[19,13,5],0x1,0x0,53⟩,
  ⟨[19,13,6],0x1,0x0,54⟩,
  ⟨[19,13,7],0x1,0x0,55⟩]
def gateData43 : Array RowGate := #[
  ⟨[19,13,8],0x1,0x0,56⟩,
  ⟨[19,13,9],0x1,0x0,57⟩,
  ⟨[19,13,10],0x1,0x0,58⟩,
  ⟨[19,13,11],0x1,0x0,59⟩,
  ⟨[19,13,12],0x1,0x0,60⟩,
  ⟨[19,13,13],0x1,0x0,61⟩,
  ⟨[19,14,5],0x1,0x0,62⟩,
  ⟨[19,14,6],0x1,0x0,63⟩,
  ⟨[19,14,7],0x1,0x0,64⟩,
  ⟨[19,14,8],0x1,0x0,65⟩,
  ⟨[19,14,9],0x1,0x0,66⟩,
  ⟨[19,14,10],0x1,0x0,67⟩,
  ⟨[19,14,11],0x1,0x0,68⟩,
  ⟨[19,14,12],0x1,0x0,69⟩,
  ⟨[19,15,5],0x1,0x0,72⟩,
  ⟨[19,15,6],0x1,0x0,73⟩]
def gateData44 : Array RowGate := #[
  ⟨[19,15,7],0x1,0x0,74⟩,
  ⟨[19,15,8],0x1,0x0,75⟩,
  ⟨[19,15,9],0x1,0x0,76⟩,
  ⟨[19,15,10],0x1,0x0,77⟩,
  ⟨[19,15,11],0x1,0x0,78⟩,
  ⟨[19,16,4],0x1,0x0,83⟩,
  ⟨[19,16,5],0x1,0x0,84⟩,
  ⟨[19,16,6],0x1,0x0,85⟩,
  ⟨[19,16,7],0x1,0x0,86⟩,
  ⟨[19,16,8],0x1,0x0,87⟩,
  ⟨[19,16,9],0x1,0x0,88⟩,
  ⟨[19,16,10],0x1,0x0,89⟩,
  ⟨[19,17,4],0x1,0x0,96⟩,
  ⟨[19,17,5],0x1,0x0,97⟩,
  ⟨[19,17,6],0x1,0x0,98⟩,
  ⟨[19,17,7],0x1,0x0,99⟩]
def gateData45 : Array RowGate := #[
  ⟨[19,17,8],0x1,0x0,100⟩,
  ⟨[19,17,9],0x1,0x0,101⟩,
  ⟨[19,18,4],0x1,0x0,110⟩,
  ⟨[19,18,5],0x1,0x0,111⟩,
  ⟨[19,18,6],0x1,0x0,112⟩,
  ⟨[19,18,7],0x1,0x0,113⟩,
  ⟨[19,18,8],0x1,0x0,114⟩,
  ⟨[19,19,4],0x1,0x0,125⟩,
  ⟨[19,19,5],0x1,0x0,126⟩,
  ⟨[19,19,6],0x1,0x0,127⟩,
  ⟨[19,19,7],0x1,0x0,128⟩,
  ⟨[20,8,8],0x1,0x0,33⟩,
  ⟨[20,9,8],0x1,0x0,34⟩,
  ⟨[20,9,9],0x1,0x0,35⟩,
  ⟨[20,10,7],0x1,0x0,36⟩,
  ⟨[20,10,8],0x1,0x0,37⟩]
def gateData46 : Array RowGate := #[
  ⟨[20,10,9],0x1,0x0,38⟩,
  ⟨[20,10,10],0x1,0x0,39⟩,
  ⟨[20,11,6],0x1,0x0,40⟩,
  ⟨[20,11,7],0x1,0x0,41⟩,
  ⟨[20,11,8],0x1,0x0,42⟩,
  ⟨[20,11,9],0x1,0x0,43⟩,
  ⟨[20,11,10],0x1,0x0,44⟩,
  ⟨[20,11,11],0x1,0x0,45⟩,
  ⟨[20,12,6],0x1,0x0,46⟩,
  ⟨[20,12,7],0x1,0x0,47⟩,
  ⟨[20,12,8],0x1,0x0,48⟩,
  ⟨[20,12,9],0x1,0x0,49⟩,
  ⟨[20,12,10],0x1,0x0,50⟩,
  ⟨[20,12,11],0x1,0x0,51⟩,
  ⟨[20,12,12],0x1,0x0,52⟩,
  ⟨[20,13,5],0x1,0x0,53⟩]
def gateData47 : Array RowGate := #[
  ⟨[20,13,6],0x1,0x0,54⟩,
  ⟨[20,13,7],0x1,0x0,55⟩,
  ⟨[20,13,8],0x1,0x0,56⟩,
  ⟨[20,13,9],0x1,0x0,57⟩,
  ⟨[20,13,10],0x1,0x0,58⟩,
  ⟨[20,13,11],0x1,0x0,59⟩,
  ⟨[20,14,5],0x1,0x0,62⟩,
  ⟨[20,14,6],0x1,0x0,63⟩,
  ⟨[20,14,7],0x1,0x0,64⟩,
  ⟨[20,14,8],0x1,0x0,65⟩,
  ⟨[20,14,9],0x1,0x0,66⟩,
  ⟨[20,14,10],0x1,0x0,67⟩,
  ⟨[20,15,5],0x1,0x0,72⟩,
  ⟨[20,15,6],0x1,0x0,73⟩,
  ⟨[20,15,7],0x1,0x0,74⟩,
  ⟨[20,15,8],0x1,0x0,75⟩]
def gateData48 : Array RowGate := #[
  ⟨[20,15,9],0x1,0x0,76⟩,
  ⟨[20,16,4],0x1,0x0,83⟩,
  ⟨[20,16,5],0x1,0x0,84⟩,
  ⟨[20,16,6],0x1,0x0,85⟩,
  ⟨[20,16,7],0x1,0x0,86⟩,
  ⟨[20,16,8],0x1,0x0,87⟩,
  ⟨[20,17,4],0x1,0x0,96⟩,
  ⟨[20,17,5],0x1,0x0,97⟩,
  ⟨[20,17,6],0x1,0x0,98⟩,
  ⟨[20,17,7],0x1,0x0,99⟩,
  ⟨[20,18,4],0x1,0x0,110⟩,
  ⟨[20,18,5],0x1,0x0,111⟩,
  ⟨[20,18,6],0x1,0x0,112⟩,
  ⟨[20,19,4],0x1,0x0,125⟩,
  ⟨[20,19,5],0x1,0x0,126⟩,
  ⟨[20,20,4],0x1,0x0,141⟩]
def gateData49 : Array RowGate := #[
  ⟨[21,8,8],0x1,0x0,33⟩,
  ⟨[21,9,8],0x1,0x0,34⟩,
  ⟨[21,9,9],0x1,0x0,35⟩,
  ⟨[21,10,7],0x1,0x0,36⟩,
  ⟨[21,10,8],0x1,0x0,37⟩,
  ⟨[21,10,9],0x1,0x0,38⟩,
  ⟨[21,10,10],0x1,0x0,39⟩,
  ⟨[21,11,6],0x1,0x0,40⟩,
  ⟨[21,11,7],0x1,0x0,41⟩,
  ⟨[21,11,8],0x1,0x0,42⟩,
  ⟨[21,11,9],0x1,0x0,43⟩,
  ⟨[21,11,10],0x1,0x0,44⟩,
  ⟨[21,11,11],0x1,0x0,45⟩,
  ⟨[21,12,6],0x1,0x0,46⟩,
  ⟨[21,12,7],0x1,0x0,47⟩,
  ⟨[21,12,8],0x1,0x0,48⟩]
def gateData50 : Array RowGate := #[
  ⟨[21,12,9],0x1,0x0,49⟩,
  ⟨[21,12,10],0x1,0x0,50⟩,
  ⟨[21,13,5],0x1,0x0,53⟩,
  ⟨[21,13,6],0x1,0x0,54⟩,
  ⟨[21,13,7],0x1,0x0,55⟩,
  ⟨[21,13,8],0x1,0x0,56⟩,
  ⟨[21,13,9],0x1,0x0,57⟩,
  ⟨[21,14,5],0x1,0x0,62⟩,
  ⟨[21,14,6],0x1,0x0,63⟩,
  ⟨[21,14,7],0x1,0x0,64⟩,
  ⟨[21,14,8],0x1,0x0,65⟩,
  ⟨[21,15,5],0x1,0x0,72⟩,
  ⟨[21,15,6],0x1,0x0,73⟩,
  ⟨[21,15,7],0x1,0x0,74⟩,
  ⟨[21,16,4],0x1,0x0,83⟩,
  ⟨[21,16,5],0x1,0x0,84⟩]
def gateData51 : Array RowGate := #[
  ⟨[21,16,6],0x1,0x0,85⟩,
  ⟨[21,17,4],0x1,0x0,96⟩,
  ⟨[21,17,5],0x1,0x0,97⟩,
  ⟨[21,18,4],0x1,0x0,110⟩,
  ⟨[22,8,8],0x1,0x0,33⟩,
  ⟨[22,9,8],0x1,0x0,34⟩,
  ⟨[22,9,9],0x1,0x0,35⟩,
  ⟨[22,10,7],0x1,0x0,36⟩,
  ⟨[22,10,8],0x1,0x0,37⟩,
  ⟨[22,10,9],0x1,0x0,38⟩,
  ⟨[22,10,10],0x1,0x0,39⟩,
  ⟨[22,11,6],0x1,0x0,40⟩,
  ⟨[22,11,7],0x1,0x0,41⟩,
  ⟨[22,11,8],0x1,0x0,42⟩,
  ⟨[22,11,9],0x1,0x0,43⟩,
  ⟨[22,12,6],0x1,0x0,46⟩]
def gateData52 : Array RowGate := #[
  ⟨[22,12,7],0x1,0x0,47⟩,
  ⟨[22,12,8],0x1,0x0,48⟩,
  ⟨[22,13,5],0x1,0x0,53⟩,
  ⟨[22,13,6],0x1,0x0,54⟩,
  ⟨[22,13,7],0x1,0x0,55⟩,
  ⟨[22,14,5],0x1,0x0,62⟩,
  ⟨[22,14,6],0x1,0x0,63⟩,
  ⟨[22,15,5],0x1,0x0,72⟩,
  ⟨[22,16,4],0x1,0x0,83⟩,
  ⟨[22,21,21],0x1,0x0,175⟩,
  ⟨[22,22,20],0x1,0x0,193⟩,
  ⟨[23,8,8],0x1,0x0,33⟩,
  ⟨[23,9,8],0x1,0x0,34⟩,
  ⟨[23,9,9],0x1,0x0,35⟩,
  ⟨[23,10,7],0x1,0x0,36⟩,
  ⟨[23,10,8],0x1,0x0,37⟩]
def gateData53 : Array RowGate := #[
  ⟨[23,11,6],0x1,0x0,40⟩,
  ⟨[23,11,7],0x1,0x0,41⟩,
  ⟨[23,12,6],0x1,0x0,46⟩,
  ⟨[23,13,5],0x1,0x0,53⟩,
  ⟨[23,21,20],0x1,0x0,174⟩,
  ⟨[23,22,19],0x1,0x0,192⟩,
  ⟨[23,23,18],0x1,0x0,209⟩,
  ⟨[24,8,8],0x1,0x0,33⟩,
  ⟨[24,20,20],0x1,0x0,157⟩,
  ⟨[24,21,19],0x1,0x0,173⟩,
  ⟨[24,22,18],0x1,0x0,191⟩,
  ⟨[24,23,17],0x1,0x0,208⟩,
  ⟨[24,24,16],0x1,0x0,223⟩,
  ⟨[25,20,19],0x1,0x0,156⟩,
  ⟨[25,21,18],0x1,0x0,172⟩,
  ⟨[25,22,17],0x1,0x0,190⟩]
def gateData54 : Array RowGate := #[
  ⟨[25,23,16],0x1,0x0,207⟩,
  ⟨[25,24,15],0x1,0x0,222⟩,
  ⟨[25,25,14],0x1,0x0,235⟩,
  ⟨[26,19,19],0x1,0x0,140⟩,
  ⟨[26,20,18],0x1,0x0,155⟩,
  ⟨[26,21,17],0x1,0x0,171⟩,
  ⟨[26,22,16],0x1,0x0,189⟩,
  ⟨[26,23,15],0x1,0x0,206⟩,
  ⟨[26,24,14],0x1,0x0,221⟩,
  ⟨[26,25,13],0x1,0x0,234⟩,
  ⟨[26,26,12],0x1,0x0,245⟩,
  ⟨[27,19,18],0x1,0x0,139⟩,
  ⟨[27,20,17],0x1,0x0,154⟩,
  ⟨[27,21,16],0x1,0x0,170⟩,
  ⟨[27,22,15],0x1,0x0,188⟩,
  ⟨[27,23,14],0x1,0x0,205⟩]
def gateData55 : Array RowGate := #[
  ⟨[27,24,13],0x1,0x0,220⟩,
  ⟨[27,25,12],0x1,0x0,233⟩,
  ⟨[27,26,11],0x1,0x0,244⟩,
  ⟨[27,27,10],0x1,0x0,253⟩,
  ⟨[28,18,18],0x1,0x0,124⟩,
  ⟨[28,19,17],0x1,0x0,138⟩,
  ⟨[28,20,16],0x1,0x0,153⟩,
  ⟨[28,21,15],0x1,0x0,169⟩,
  ⟨[28,22,14],0x1,0x0,187⟩,
  ⟨[28,23,13],0x1,0x0,204⟩,
  ⟨[28,24,12],0x1,0x0,219⟩,
  ⟨[28,25,11],0x1,0x0,232⟩,
  ⟨[28,26,10],0x1,0x0,243⟩,
  ⟨[28,27,9],0x1,0x0,252⟩,
  ⟨[28,28,8],0x1,0x0,259⟩,
  ⟨[29,18,17],0x1,0x0,123⟩]
def gateData56 : Array RowGate := #[
  ⟨[29,19,16],0x1,0x0,137⟩,
  ⟨[29,20,15],0x1,0x0,152⟩,
  ⟨[29,21,14],0x1,0x0,168⟩,
  ⟨[29,22,13],0x1,0x0,186⟩,
  ⟨[29,23,12],0x1,0x0,203⟩,
  ⟨[29,24,11],0x1,0x0,218⟩,
  ⟨[29,25,10],0x1,0x0,231⟩,
  ⟨[29,26,9],0x1,0x0,242⟩,
  ⟨[29,27,8],0x1,0x0,251⟩,
  ⟨[29,28,7],0x1,0x0,258⟩,
  ⟨[29,29,6],0x1,0x0,263⟩,
  ⟨[30,17,17],0x1,0x0,109⟩,
  ⟨[30,18,16],0x1,0x0,122⟩,
  ⟨[30,19,15],0x1,0x0,136⟩,
  ⟨[30,20,14],0x1,0x0,151⟩,
  ⟨[30,21,13],0x1,0x0,167⟩]
def gateData57 : Array RowGate := #[
  ⟨[30,22,12],0x1,0x0,185⟩,
  ⟨[30,23,11],0x1,0x0,202⟩,
  ⟨[30,24,10],0x1,0x0,217⟩,
  ⟨[30,25,9],0x1,0x0,230⟩,
  ⟨[30,26,8],0x1,0x0,241⟩,
  ⟨[30,27,7],0x1,0x0,250⟩,
  ⟨[30,28,6],0x1,0x0,257⟩,
  ⟨[30,29,5],0x1,0x0,262⟩,
  ⟨[30,30,4],0x1,0x0,265⟩,
  ⟨[31,17,16],0x1,0x0,108⟩,
  ⟨[31,18,15],0x1,0x0,121⟩,
  ⟨[31,19,14],0x1,0x0,135⟩,
  ⟨[31,20,13],0x1,0x0,150⟩,
  ⟨[31,21,12],0x1,0x0,166⟩,
  ⟨[31,22,11],0x1,0x0,184⟩,
  ⟨[31,23,10],0x1,0x0,201⟩]
def gateData58 : Array RowGate := #[
  ⟨[31,24,9],0x1,0x0,216⟩,
  ⟨[31,25,8],0x1,0x0,229⟩,
  ⟨[31,26,7],0x1,0x0,240⟩,
  ⟨[31,27,6],0x1,0x0,249⟩,
  ⟨[31,28,5],0x1,0x0,256⟩,
  ⟨[31,29,4],0x1,0x0,261⟩,
  ⟨[31,30,3],0x1,0x0,264⟩,
  ⟨[32,16,16],0x1,0x0,95⟩,
  ⟨[32,17,15],0x1,0x0,107⟩,
  ⟨[32,18,14],0x1,0x0,120⟩,
  ⟨[32,19,13],0x1,0x0,134⟩,
  ⟨[32,20,12],0x1,0x0,149⟩,
  ⟨[32,21,11],0x1,0x0,165⟩,
  ⟨[32,22,10],0x1,0x0,183⟩,
  ⟨[32,23,9],0x1,0x0,200⟩,
  ⟨[32,24,8],0x1,0x0,215⟩]
def gateData59 : Array RowGate := #[
  ⟨[32,25,7],0x1,0x0,228⟩,
  ⟨[32,26,6],0x1,0x0,239⟩,
  ⟨[32,27,5],0x1,0x0,248⟩,
  ⟨[32,28,4],0x1,0x0,255⟩,
  ⟨[32,29,3],0x1,0x0,260⟩,
  ⟨[33,16,15],0x1,0x0,94⟩,
  ⟨[33,17,14],0x1,0x0,106⟩,
  ⟨[33,18,13],0x1,0x0,119⟩,
  ⟨[33,19,12],0x1,0x0,133⟩,
  ⟨[33,20,11],0x1,0x0,148⟩,
  ⟨[33,21,10],0x1,0x0,164⟩,
  ⟨[33,22,9],0x1,0x0,182⟩,
  ⟨[33,23,8],0x1,0x0,199⟩,
  ⟨[33,24,7],0x1,0x0,214⟩,
  ⟨[33,25,6],0x1,0x0,227⟩,
  ⟨[33,26,5],0x1,0x0,238⟩]
def gateData60 : Array RowGate := #[
  ⟨[33,27,4],0x1,0x0,247⟩,
  ⟨[33,28,3],0x1,0x0,254⟩,
  ⟨[34,15,15],0x1,0x0,82⟩,
  ⟨[34,16,14],0x1,0x0,93⟩,
  ⟨[34,17,13],0x1,0x0,105⟩,
  ⟨[34,18,12],0x1,0x0,118⟩,
  ⟨[34,19,11],0x1,0x0,132⟩,
  ⟨[34,20,10],0x1,0x0,147⟩,
  ⟨[34,21,9],0x1,0x0,163⟩,
  ⟨[34,22,8],0x1,0x0,181⟩,
  ⟨[34,23,7],0x1,0x0,198⟩,
  ⟨[34,24,6],0x1,0x0,213⟩,
  ⟨[34,25,5],0x1,0x0,226⟩,
  ⟨[34,26,4],0x1,0x0,237⟩,
  ⟨[34,27,3],0x1,0x0,246⟩,
  ⟨[35,15,14],0x1,0x0,81⟩]
def gateData61 : Array RowGate := #[
  ⟨[35,16,13],0x1,0x0,92⟩,
  ⟨[35,17,12],0x1,0x0,104⟩,
  ⟨[35,18,11],0x1,0x0,117⟩,
  ⟨[35,19,10],0x1,0x0,131⟩,
  ⟨[35,20,9],0x1,0x0,146⟩,
  ⟨[35,21,8],0x1,0x0,162⟩,
  ⟨[35,22,7],0x1,0x0,180⟩,
  ⟨[35,23,6],0x1,0x0,197⟩,
  ⟨[35,24,5],0x1,0x0,212⟩,
  ⟨[35,25,4],0x1,0x0,225⟩,
  ⟨[35,26,3],0x1,0x0,236⟩,
  ⟨[36,14,14],0x1,0x0,71⟩,
  ⟨[36,15,13],0x1,0x0,80⟩,
  ⟨[36,16,12],0x1,0x0,91⟩,
  ⟨[36,17,11],0x1,0x0,103⟩,
  ⟨[36,18,10],0x1,0x0,116⟩]
def gateData62 : Array RowGate := #[
  ⟨[36,19,9],0x1,0x0,130⟩,
  ⟨[36,20,8],0x1,0x0,145⟩,
  ⟨[36,21,7],0x1,0x0,161⟩,
  ⟨[36,22,6],0x1,0x0,179⟩,
  ⟨[36,23,5],0x1,0x0,196⟩,
  ⟨[36,24,4],0x1,0x0,211⟩,
  ⟨[36,25,3],0x1,0x0,224⟩,
  ⟨[37,14,13],0x1,0x0,70⟩,
  ⟨[37,15,12],0x1,0x0,79⟩,
  ⟨[37,16,11],0x1,0x0,90⟩,
  ⟨[37,17,10],0x1,0x0,102⟩,
  ⟨[37,18,9],0x1,0x0,115⟩,
  ⟨[37,19,8],0x1,0x0,129⟩,
  ⟨[37,20,7],0x1,0x0,144⟩,
  ⟨[37,21,6],0x1,0x0,160⟩,
  ⟨[37,22,5],0x1,0x0,178⟩]
def gateData63 : Array RowGate := #[
  ⟨[37,23,4],0x1,0x0,195⟩,
  ⟨[37,24,3],0x1,0x0,210⟩,
  ⟨[38,13,13],0x1,0x0,61⟩,
  ⟨[38,14,12],0x1,0x0,69⟩,
  ⟨[38,15,11],0x1,0x0,78⟩,
  ⟨[38,16,10],0x1,0x0,89⟩,
  ⟨[38,17,9],0x1,0x0,101⟩,
  ⟨[38,18,8],0x1,0x0,114⟩,
  ⟨[38,19,7],0x1,0x0,128⟩,
  ⟨[38,20,6],0x1,0x0,143⟩,
  ⟨[38,21,5],0x1,0x0,159⟩,
  ⟨[38,22,4],0x1,0x0,177⟩,
  ⟨[38,23,3],0x1,0x0,194⟩,
  ⟨[39,13,12],0x1,0x0,60⟩,
  ⟨[39,14,11],0x1,0x0,68⟩,
  ⟨[39,15,10],0x1,0x0,77⟩]
def gateData64 : Array RowGate := #[
  ⟨[39,16,9],0x1,0x0,88⟩,
  ⟨[39,17,8],0x1,0x0,100⟩,
  ⟨[39,18,7],0x1,0x0,113⟩,
  ⟨[39,19,6],0x1,0x0,127⟩,
  ⟨[39,20,5],0x1,0x0,142⟩,
  ⟨[39,21,4],0x1,0x0,158⟩,
  ⟨[39,22,3],0x1,0x0,176⟩,
  ⟨[40,12,12],0x1,0x0,52⟩,
  ⟨[40,13,11],0x1,0x0,59⟩,
  ⟨[40,14,10],0x1,0x0,67⟩,
  ⟨[40,15,9],0x1,0x0,76⟩,
  ⟨[40,16,8],0x1,0x0,87⟩,
  ⟨[40,17,7],0x1,0x0,99⟩,
  ⟨[40,18,6],0x1,0x0,112⟩,
  ⟨[40,19,5],0x1,0x0,126⟩,
  ⟨[40,20,4],0x1,0x0,141⟩]
def gateData65 : Array RowGate := #[
  ⟨[41,12,11],0x1,0x0,51⟩,
  ⟨[41,13,10],0x1,0x0,58⟩,
  ⟨[41,14,9],0x1,0x0,66⟩,
  ⟨[41,15,8],0x1,0x0,75⟩,
  ⟨[41,16,7],0x1,0x0,86⟩,
  ⟨[41,17,6],0x1,0x0,98⟩,
  ⟨[41,18,5],0x1,0x0,111⟩,
  ⟨[41,19,4],0x1,0x0,125⟩,
  ⟨[42,11,11],0x1,0x0,45⟩,
  ⟨[42,12,10],0x1,0x0,50⟩,
  ⟨[42,13,9],0x1,0x0,57⟩,
  ⟨[42,14,8],0x1,0x0,65⟩,
  ⟨[42,15,7],0x1,0x0,74⟩,
  ⟨[42,16,6],0x1,0x0,85⟩,
  ⟨[42,17,5],0x1,0x0,97⟩,
  ⟨[42,18,4],0x1,0x0,110⟩]
def gateData66 : Array RowGate := #[
  ⟨[43,11,10],0x1,0x0,44⟩,
  ⟨[43,12,9],0x1,0x0,49⟩,
  ⟨[43,13,8],0x1,0x0,56⟩,
  ⟨[43,14,7],0x1,0x0,64⟩,
  ⟨[43,15,6],0x1,0x0,73⟩,
  ⟨[43,16,5],0x1,0x0,84⟩,
  ⟨[43,17,4],0x1,0x0,96⟩,
  ⟨[44,10,10],0x1,0x0,39⟩,
  ⟨[44,11,9],0x1,0x0,43⟩,
  ⟨[44,12,8],0x1,0x0,48⟩,
  ⟨[44,13,7],0x1,0x0,55⟩,
  ⟨[44,14,6],0x1,0x0,63⟩,
  ⟨[44,15,5],0x1,0x0,72⟩,
  ⟨[44,16,4],0x1,0x0,83⟩,
  ⟨[45,10,9],0x1,0x0,38⟩,
  ⟨[45,11,8],0x1,0x0,42⟩]
def gateData67 : Array RowGate := #[
  ⟨[45,12,7],0x1,0x0,47⟩,
  ⟨[45,13,6],0x1,0x0,54⟩,
  ⟨[45,14,5],0x1,0x0,62⟩,
  ⟨[46,9,9],0x1,0x0,35⟩,
  ⟨[46,10,8],0x1,0x0,37⟩,
  ⟨[46,11,7],0x1,0x0,41⟩,
  ⟨[46,12,6],0x1,0x0,46⟩,
  ⟨[46,13,5],0x1,0x0,53⟩,
  ⟨[47,9,8],0x1,0x0,34⟩,
  ⟨[47,10,7],0x1,0x0,36⟩,
  ⟨[47,11,6],0x1,0x0,40⟩,
  ⟨[48,8,8],0x1,0x0,33⟩,
  ⟨[8,8,8,8],0x1105,0x14000000000000000000000000000000000000382e141400000000000000000000000000000000000e00000000,297⟩,
  ⟨[9,8,8,8],0xc5,0x2e141400000000000000000000000000000000000e00000000,297⟩,
  ⟨[9,9,8,8],0x84,0x14140000000000000000000000000000000000000e000000,298⟩,
  ⟨[9,9,9,8],0x84,0x14140000000000000000000000000000000000000e000000,299⟩]
def gateData68 : Array RowGate := #[
  ⟨[9,9,9,9],0x84,0x2d140000000000000000000000000000000000000e000000,300⟩,
  ⟨[10,8,8,8],0x84,0x140b0000000000000000000000000000000000000e000000,297⟩,
  ⟨[10,9,8,8],0x4,0xe000000,298⟩,
  ⟨[10,9,9,8],0x4,0xe000000,299⟩,
  ⟨[10,9,9,9],0x3,0x0,300⟩,
  ⟨[10,10,8,8],0x4,0xe000000,301⟩,
  ⟨[10,10,9,8],0x3,0x0,302⟩,
  ⟨[10,10,9,9],0x3,0x0,303⟩,
  ⟨[10,10,10,7],0x3,0x0,304⟩,
  ⟨[10,10,10,8],0x3,0x0,305⟩,
  ⟨[10,10,10,9],0x3,0x0,306⟩,
  ⟨[10,10,10,10],0x3,0xe0000,307⟩,
  ⟨[11,8,8,8],0x4,0xe000000,297⟩,
  ⟨[11,9,8,8],0x4,0xe000000,298⟩,
  ⟨[11,9,9,8],0x3,0x0,299⟩,
  ⟨[11,9,9,9],0x3,0x0,300⟩]
def gateData69 : Array RowGate := #[
  ⟨[11,10,8,8],0x3,0x0,301⟩,
  ⟨[11,10,9,8],0x3,0x0,302⟩,
  ⟨[11,10,9,9],0x3,0x0,303⟩,
  ⟨[11,10,10,7],0x3,0x0,304⟩,
  ⟨[11,10,10,8],0x3,0x0,305⟩,
  ⟨[11,10,10,9],0x3,0x0,306⟩,
  ⟨[11,10,10,10],0x3,0xe0000,307⟩,
  ⟨[11,11,8,8],0x3,0xe0000,308⟩,
  ⟨[11,11,9,8],0x3,0x0,309⟩,
  ⟨[11,11,9,9],0x3,0xe0000,310⟩,
  ⟨[11,11,10,7],0x3,0x0,311⟩,
  ⟨[11,11,10,8],0x3,0x0,312⟩,
  ⟨[11,11,10,9],0x3,0xe0000,313⟩,
  ⟨[11,11,10,10],0x2,0x0,314⟩,
  ⟨[11,11,11,6],0x3,0x0,315⟩,
  ⟨[11,11,11,7],0x3,0xe0000,316⟩]
def gateData70 : Array RowGate := #[
  ⟨[11,11,11,8],0x3,0xe0000,317⟩,
  ⟨[11,11,11,9],0x2,0x0,318⟩,
  ⟨[11,11,11,10],0x1,0x0,319⟩,
  ⟨[11,11,11,11],0x1,0x0,320⟩,
  ⟨[12,8,8,8],0x4,0xe000000,297⟩,
  ⟨[12,9,8,8],0x3,0x0,298⟩,
  ⟨[12,9,9,8],0x3,0x0,299⟩,
  ⟨[12,9,9,9],0x3,0x0,300⟩,
  ⟨[12,10,8,8],0x3,0x0,301⟩,
  ⟨[12,10,9,8],0x3,0x0,302⟩,
  ⟨[12,10,9,9],0x3,0xe0000,303⟩,
  ⟨[12,10,10,7],0x3,0x0,304⟩,
  ⟨[12,10,10,8],0x3,0x0,305⟩,
  ⟨[12,10,10,9],0x1,0x0,306⟩,
  ⟨[12,10,10,10],0x1,0x0,307⟩,
  ⟨[12,11,8,8],0x3,0xe0000,308⟩]
def gateData71 : Array RowGate := #[
  ⟨[12,11,9,8],0x3,0xe0000,309⟩,
  ⟨[12,11,9,9],0x1,0x0,310⟩,
  ⟨[12,11,10,7],0x3,0xe0000,311⟩,
  ⟨[12,11,10,8],0x1,0x0,312⟩,
  ⟨[12,11,10,9],0x1,0x0,313⟩,
  ⟨[12,11,10,10],0x1,0x0,314⟩,
  ⟨[12,11,11,6],0x3,0xe0000,315⟩,
  ⟨[12,11,11,7],0x1,0x0,316⟩,
  ⟨[12,11,11,8],0x1,0x0,317⟩,
  ⟨[12,11,11,9],0x1,0x0,318⟩,
  ⟨[12,11,11,10],0x1,0x0,319⟩,
  ⟨[12,11,11,11],0x1,0x0,320⟩,
  ⟨[12,12,8,8],0x3,0xe0000,321⟩,
  ⟨[12,12,9,8],0x1,0x0,322⟩,
  ⟨[12,12,9,9],0x1,0x0,323⟩,
  ⟨[12,12,10,7],0x1,0x0,324⟩]
def gateData72 : Array RowGate := #[
  ⟨[12,12,10,8],0x1,0x0,325⟩,
  ⟨[12,12,10,9],0x1,0x0,326⟩,
  ⟨[12,12,10,10],0x1,0x0,327⟩,
  ⟨[12,12,11,6],0x1,0x0,328⟩,
  ⟨[12,12,11,7],0x1,0x0,329⟩,
  ⟨[12,12,11,8],0x1,0x0,330⟩,
  ⟨[12,12,11,9],0x1,0x0,331⟩,
  ⟨[12,12,11,10],0x1,0x0,332⟩,
  ⟨[12,12,11,11],0x1,0x0,333⟩,
  ⟨[12,12,12,6],0x1,0x0,334⟩,
  ⟨[12,12,12,7],0x1,0x0,335⟩,
  ⟨[12,12,12,8],0x1,0x0,336⟩,
  ⟨[12,12,12,9],0x1,0x0,337⟩,
  ⟨[12,12,12,10],0x1,0x0,338⟩,
  ⟨[12,12,12,11],0x1,0x0,339⟩,
  ⟨[12,12,12,12],0x1,0x0,340⟩]
def gateData73 : Array RowGate := #[
  ⟨[13,8,8,8],0x3,0x0,297⟩,
  ⟨[13,9,8,8],0x3,0x0,298⟩,
  ⟨[13,9,9,8],0x1,0x0,299⟩,
  ⟨[13,9,9,9],0x1,0x0,300⟩,
  ⟨[13,10,8,8],0x1,0x0,301⟩,
  ⟨[13,10,9,8],0x1,0x0,302⟩,
  ⟨[13,10,9,9],0x1,0x0,303⟩,
  ⟨[13,10,10,7],0x1,0x0,304⟩,
  ⟨[13,10,10,8],0x1,0x0,305⟩,
  ⟨[13,10,10,9],0x1,0x0,306⟩,
  ⟨[13,10,10,10],0x1,0x0,307⟩,
  ⟨[13,11,8,8],0x1,0x0,308⟩,
  ⟨[13,11,9,8],0x1,0x0,309⟩,
  ⟨[13,11,9,9],0x1,0x0,310⟩,
  ⟨[13,11,10,7],0x1,0x0,311⟩,
  ⟨[13,11,10,8],0x1,0x0,312⟩]
def gateData74 : Array RowGate := #[
  ⟨[13,11,10,9],0x1,0x0,313⟩,
  ⟨[13,11,10,10],0x1,0x0,314⟩,
  ⟨[13,11,11,6],0x1,0x0,315⟩,
  ⟨[13,11,11,7],0x1,0x0,316⟩,
  ⟨[13,11,11,8],0x1,0x0,317⟩,
  ⟨[13,11,11,9],0x1,0x0,318⟩,
  ⟨[13,11,11,10],0x1,0x0,319⟩,
  ⟨[13,11,11,11],0x1,0x0,320⟩,
  ⟨[13,12,8,8],0x1,0x0,321⟩,
  ⟨[13,12,9,8],0x1,0x0,322⟩,
  ⟨[13,12,9,9],0x1,0x0,323⟩,
  ⟨[13,12,10,7],0x1,0x0,324⟩,
  ⟨[13,12,10,8],0x1,0x0,325⟩,
  ⟨[13,12,10,9],0x1,0x0,326⟩,
  ⟨[13,12,10,10],0x1,0x0,327⟩,
  ⟨[13,12,11,6],0x1,0x0,328⟩]
def gateData75 : Array RowGate := #[
  ⟨[13,12,11,7],0x1,0x0,329⟩,
  ⟨[13,12,11,8],0x1,0x0,330⟩,
  ⟨[13,12,11,9],0x1,0x0,331⟩,
  ⟨[13,12,11,10],0x1,0x0,332⟩,
  ⟨[13,12,11,11],0x1,0x0,333⟩,
  ⟨[13,12,12,6],0x1,0x0,334⟩,
  ⟨[13,12,12,7],0x1,0x0,335⟩,
  ⟨[13,12,12,8],0x1,0x0,336⟩,
  ⟨[13,12,12,9],0x1,0x0,337⟩,
  ⟨[13,12,12,10],0x1,0x0,338⟩,
  ⟨[13,12,12,11],0x1,0x0,339⟩,
  ⟨[13,12,12,12],0x1,0x0,340⟩,
  ⟨[13,13,8,8],0x1,0x0,341⟩,
  ⟨[13,13,9,8],0x1,0x0,342⟩,
  ⟨[13,13,9,9],0x1,0x0,343⟩,
  ⟨[13,13,10,7],0x1,0x0,344⟩]
def gateData76 : Array RowGate := #[
  ⟨[13,13,10,8],0x1,0x0,345⟩,
  ⟨[13,13,10,9],0x1,0x0,346⟩,
  ⟨[13,13,10,10],0x1,0x0,347⟩,
  ⟨[13,13,11,6],0x1,0x0,348⟩,
  ⟨[13,13,11,7],0x1,0x0,349⟩,
  ⟨[13,13,11,8],0x1,0x0,350⟩,
  ⟨[13,13,11,9],0x1,0x0,351⟩,
  ⟨[13,13,11,10],0x1,0x0,352⟩,
  ⟨[13,13,11,11],0x1,0x0,353⟩,
  ⟨[13,13,12,6],0x1,0x0,354⟩,
  ⟨[13,13,12,7],0x1,0x0,355⟩,
  ⟨[13,13,12,8],0x1,0x0,356⟩,
  ⟨[13,13,12,9],0x1,0x0,357⟩,
  ⟨[13,13,12,10],0x1,0x0,358⟩,
  ⟨[13,13,12,11],0x1,0x0,359⟩,
  ⟨[13,13,12,12],0x1,0x0,360⟩]
def gateData77 : Array RowGate := #[
  ⟨[13,13,13,5],0x1,0x0,361⟩,
  ⟨[13,13,13,6],0x1,0x0,362⟩,
  ⟨[13,13,13,7],0x1,0x0,363⟩,
  ⟨[13,13,13,8],0x1,0x0,364⟩,
  ⟨[13,13,13,9],0x1,0x0,365⟩,
  ⟨[13,13,13,10],0x1,0x0,366⟩,
  ⟨[13,13,13,11],0x1,0x0,367⟩,
  ⟨[13,13,13,12],0x1,0x0,368⟩,
  ⟨[14,8,8,8],0x1,0x0,297⟩,
  ⟨[14,9,8,8],0x1,0x0,298⟩,
  ⟨[14,9,9,8],0x1,0x0,299⟩,
  ⟨[14,9,9,9],0x1,0x0,300⟩,
  ⟨[14,10,8,8],0x1,0x0,301⟩,
  ⟨[14,10,9,8],0x1,0x0,302⟩,
  ⟨[14,10,9,9],0x1,0x0,303⟩,
  ⟨[14,10,10,7],0x1,0x0,304⟩]
def gateData78 : Array RowGate := #[
  ⟨[14,10,10,8],0x1,0x0,305⟩,
  ⟨[14,10,10,9],0x1,0x0,306⟩,
  ⟨[14,10,10,10],0x1,0x0,307⟩,
  ⟨[14,11,8,8],0x1,0x0,308⟩,
  ⟨[14,11,9,8],0x1,0x0,309⟩,
  ⟨[14,11,9,9],0x1,0x0,310⟩,
  ⟨[14,11,10,7],0x1,0x0,311⟩,
  ⟨[14,11,10,8],0x1,0x0,312⟩,
  ⟨[14,11,10,9],0x1,0x0,313⟩,
  ⟨[14,11,10,10],0x1,0x0,314⟩,
  ⟨[14,11,11,6],0x1,0x0,315⟩,
  ⟨[14,11,11,7],0x1,0x0,316⟩,
  ⟨[14,11,11,8],0x1,0x0,317⟩,
  ⟨[14,11,11,9],0x1,0x0,318⟩,
  ⟨[14,11,11,10],0x1,0x0,319⟩,
  ⟨[14,11,11,11],0x1,0x0,320⟩]
def gateData79 : Array RowGate := #[
  ⟨[14,12,8,8],0x1,0x0,321⟩,
  ⟨[14,12,9,8],0x1,0x0,322⟩,
  ⟨[14,12,9,9],0x1,0x0,323⟩,
  ⟨[14,12,10,7],0x1,0x0,324⟩,
  ⟨[14,12,10,8],0x1,0x0,325⟩,
  ⟨[14,12,10,9],0x1,0x0,326⟩,
  ⟨[14,12,10,10],0x1,0x0,327⟩,
  ⟨[14,12,11,6],0x1,0x0,328⟩,
  ⟨[14,12,11,7],0x1,0x0,329⟩,
  ⟨[14,12,11,8],0x1,0x0,330⟩,
  ⟨[14,12,11,9],0x1,0x0,331⟩,
  ⟨[14,12,11,10],0x1,0x0,332⟩,
  ⟨[14,12,11,11],0x1,0x0,333⟩,
  ⟨[14,12,12,6],0x1,0x0,334⟩,
  ⟨[14,12,12,7],0x1,0x0,335⟩,
  ⟨[14,12,12,8],0x1,0x0,336⟩]
def gateData80 : Array RowGate := #[
  ⟨[14,12,12,9],0x1,0x0,337⟩,
  ⟨[14,12,12,10],0x1,0x0,338⟩,
  ⟨[14,12,12,11],0x1,0x0,339⟩,
  ⟨[14,12,12,12],0x1,0x0,340⟩,
  ⟨[14,13,8,8],0x1,0x0,341⟩,
  ⟨[14,13,9,8],0x1,0x0,342⟩,
  ⟨[14,13,9,9],0x1,0x0,343⟩,
  ⟨[14,13,10,7],0x1,0x0,344⟩,
  ⟨[14,13,10,8],0x1,0x0,345⟩,
  ⟨[14,13,10,9],0x1,0x0,346⟩,
  ⟨[14,13,10,10],0x1,0x0,347⟩,
  ⟨[14,13,11,6],0x1,0x0,348⟩,
  ⟨[14,13,11,7],0x1,0x0,349⟩,
  ⟨[14,13,11,8],0x1,0x0,350⟩,
  ⟨[14,13,11,9],0x1,0x0,351⟩,
  ⟨[14,13,11,10],0x1,0x0,352⟩]
def gateData81 : Array RowGate := #[
  ⟨[14,13,11,11],0x1,0x0,353⟩,
  ⟨[14,13,12,6],0x1,0x0,354⟩,
  ⟨[14,13,12,7],0x1,0x0,355⟩,
  ⟨[14,13,12,8],0x1,0x0,356⟩,
  ⟨[14,13,12,9],0x1,0x0,357⟩,
  ⟨[14,13,12,10],0x1,0x0,358⟩,
  ⟨[14,13,12,11],0x1,0x0,359⟩,
  ⟨[14,13,13,5],0x1,0x0,361⟩,
  ⟨[14,13,13,6],0x1,0x0,362⟩,
  ⟨[14,13,13,7],0x1,0x0,363⟩,
  ⟨[14,13,13,8],0x1,0x0,364⟩,
  ⟨[14,13,13,9],0x1,0x0,365⟩,
  ⟨[14,13,13,10],0x1,0x0,366⟩,
  ⟨[14,14,8,8],0x1,0x0,370⟩,
  ⟨[14,14,9,8],0x1,0x0,371⟩,
  ⟨[14,14,9,9],0x1,0x0,372⟩]
def gateData82 : Array RowGate := #[
  ⟨[14,14,10,7],0x1,0x0,373⟩,
  ⟨[14,14,10,8],0x1,0x0,374⟩,
  ⟨[14,14,10,9],0x1,0x0,375⟩,
  ⟨[14,14,10,10],0x1,0x0,376⟩,
  ⟨[14,14,11,6],0x1,0x0,377⟩,
  ⟨[14,14,11,7],0x1,0x0,378⟩,
  ⟨[14,14,11,8],0x1,0x0,379⟩,
  ⟨[14,14,11,9],0x1,0x0,380⟩,
  ⟨[14,14,11,10],0x1,0x0,381⟩,
  ⟨[14,14,11,11],0x1,0x0,382⟩,
  ⟨[14,14,12,6],0x1,0x0,383⟩,
  ⟨[14,14,12,7],0x1,0x0,384⟩,
  ⟨[14,14,12,8],0x1,0x0,385⟩,
  ⟨[14,14,12,9],0x1,0x0,386⟩,
  ⟨[14,14,12,10],0x1,0x0,387⟩,
  ⟨[14,14,13,5],0x1,0x0,390⟩]
def gateData83 : Array RowGate := #[
  ⟨[14,14,13,6],0x1,0x0,391⟩,
  ⟨[14,14,13,7],0x1,0x0,392⟩,
  ⟨[14,14,13,8],0x1,0x0,393⟩,
  ⟨[14,14,13,9],0x1,0x0,394⟩,
  ⟨[14,14,14,5],0x1,0x0,399⟩,
  ⟨[14,14,14,6],0x1,0x0,400⟩,
  ⟨[14,14,14,7],0x1,0x0,401⟩,
  ⟨[14,14,14,8],0x1,0x0,402⟩,
  ⟨[15,8,8,8],0x1,0x0,297⟩,
  ⟨[15,9,8,8],0x1,0x0,298⟩,
  ⟨[15,9,9,8],0x1,0x0,299⟩,
  ⟨[15,9,9,9],0x1,0x0,300⟩,
  ⟨[15,10,8,8],0x1,0x0,301⟩,
  ⟨[15,10,9,8],0x1,0x0,302⟩,
  ⟨[15,10,9,9],0x1,0x0,303⟩,
  ⟨[15,10,10,7],0x1,0x0,304⟩]
def gateData84 : Array RowGate := #[
  ⟨[15,10,10,8],0x1,0x0,305⟩,
  ⟨[15,10,10,9],0x1,0x0,306⟩,
  ⟨[15,10,10,10],0x1,0x0,307⟩,
  ⟨[15,11,8,8],0x1,0x0,308⟩,
  ⟨[15,11,9,8],0x1,0x0,309⟩,
  ⟨[15,11,9,9],0x1,0x0,310⟩,
  ⟨[15,11,10,7],0x1,0x0,311⟩,
  ⟨[15,11,10,8],0x1,0x0,312⟩,
  ⟨[15,11,10,9],0x1,0x0,313⟩,
  ⟨[15,11,10,10],0x1,0x0,314⟩,
  ⟨[15,11,11,6],0x1,0x0,315⟩,
  ⟨[15,11,11,7],0x1,0x0,316⟩,
  ⟨[15,11,11,8],0x1,0x0,317⟩,
  ⟨[15,11,11,9],0x1,0x0,318⟩,
  ⟨[15,11,11,10],0x1,0x0,319⟩,
  ⟨[15,11,11,11],0x1,0x0,320⟩]
def gateData85 : Array RowGate := #[
  ⟨[15,12,8,8],0x1,0x0,321⟩,
  ⟨[15,12,9,8],0x1,0x0,322⟩,
  ⟨[15,12,9,9],0x1,0x0,323⟩,
  ⟨[15,12,10,7],0x1,0x0,324⟩,
  ⟨[15,12,10,8],0x1,0x0,325⟩,
  ⟨[15,12,10,9],0x1,0x0,326⟩,
  ⟨[15,12,10,10],0x1,0x0,327⟩,
  ⟨[15,12,11,6],0x1,0x0,328⟩,
  ⟨[15,12,11,7],0x1,0x0,329⟩,
  ⟨[15,12,11,8],0x1,0x0,330⟩,
  ⟨[15,12,11,9],0x1,0x0,331⟩,
  ⟨[15,12,11,10],0x1,0x0,332⟩,
  ⟨[15,12,11,11],0x1,0x0,333⟩,
  ⟨[15,12,12,6],0x1,0x0,334⟩,
  ⟨[15,12,12,7],0x1,0x0,335⟩,
  ⟨[15,12,12,8],0x1,0x0,336⟩]
def gateData86 : Array RowGate := #[
  ⟨[15,12,12,9],0x1,0x0,337⟩,
  ⟨[15,12,12,10],0x1,0x0,338⟩,
  ⟨[15,13,8,8],0x1,0x0,341⟩,
  ⟨[15,13,9,8],0x1,0x0,342⟩,
  ⟨[15,13,9,9],0x1,0x0,343⟩,
  ⟨[15,13,10,7],0x1,0x0,344⟩,
  ⟨[15,13,10,8],0x1,0x0,345⟩,
  ⟨[15,13,10,9],0x1,0x0,346⟩,
  ⟨[15,13,10,10],0x1,0x0,347⟩,
  ⟨[15,13,11,6],0x1,0x0,348⟩,
  ⟨[15,13,11,7],0x1,0x0,349⟩,
  ⟨[15,13,11,8],0x1,0x0,350⟩,
  ⟨[15,13,11,9],0x1,0x0,351⟩,
  ⟨[15,13,11,10],0x1,0x0,352⟩,
  ⟨[15,13,12,6],0x1,0x0,354⟩,
  ⟨[15,13,12,7],0x1,0x0,355⟩]
def gateData87 : Array RowGate := #[
  ⟨[15,13,12,8],0x1,0x0,356⟩,
  ⟨[15,13,12,9],0x1,0x0,357⟩,
  ⟨[15,13,13,5],0x1,0x0,361⟩,
  ⟨[15,13,13,6],0x1,0x0,362⟩,
  ⟨[15,13,13,7],0x1,0x0,363⟩,
  ⟨[15,13,13,8],0x1,0x0,364⟩,
  ⟨[15,14,8,8],0x1,0x0,370⟩,
  ⟨[15,14,9,8],0x1,0x0,371⟩,
  ⟨[15,14,9,9],0x1,0x0,372⟩,
  ⟨[15,14,10,7],0x1,0x0,373⟩,
  ⟨[15,14,10,8],0x1,0x0,374⟩,
  ⟨[15,14,10,9],0x1,0x0,375⟩,
  ⟨[15,14,10,10],0x1,0x0,376⟩,
  ⟨[15,14,11,6],0x1,0x0,377⟩,
  ⟨[15,14,11,7],0x1,0x0,378⟩,
  ⟨[15,14,11,8],0x1,0x0,379⟩]
def gateData88 : Array RowGate := #[
  ⟨[15,14,11,9],0x1,0x0,380⟩,
  ⟨[15,14,12,6],0x1,0x0,383⟩,
  ⟨[15,14,12,7],0x1,0x0,384⟩,
  ⟨[15,14,12,8],0x1,0x0,385⟩,
  ⟨[15,14,13,5],0x1,0x0,390⟩,
  ⟨[15,14,13,6],0x1,0x0,391⟩,
  ⟨[15,14,13,7],0x1,0x0,392⟩,
  ⟨[15,14,14,5],0x1,0x0,399⟩,
  ⟨[15,14,14,6],0x1,0x0,400⟩,
  ⟨[15,15,8,8],0x1,0x0,409⟩,
  ⟨[15,15,9,8],0x1,0x0,410⟩,
  ⟨[15,15,9,9],0x1,0x0,411⟩,
  ⟨[15,15,10,7],0x1,0x0,412⟩,
  ⟨[15,15,10,8],0x1,0x0,413⟩,
  ⟨[15,15,10,9],0x1,0x0,414⟩,
  ⟨[15,15,11,6],0x1,0x0,416⟩]
def gateData89 : Array RowGate := #[
  ⟨[15,15,11,7],0x1,0x0,417⟩,
  ⟨[15,15,11,8],0x1,0x0,418⟩,
  ⟨[15,15,12,6],0x1,0x0,422⟩,
  ⟨[15,15,12,7],0x1,0x0,423⟩,
  ⟨[15,15,13,5],0x1,0x0,429⟩,
  ⟨[15,15,13,6],0x1,0x0,430⟩,
  ⟨[15,15,14,5],0x1,0x0,438⟩,
  ⟨[16,8,8,8],0x1,0x0,297⟩,
  ⟨[16,9,8,8],0x1,0x0,298⟩,
  ⟨[16,9,9,8],0x1,0x0,299⟩,
  ⟨[16,9,9,9],0x1,0x0,300⟩,
  ⟨[16,10,8,8],0x1,0x0,301⟩,
  ⟨[16,10,9,8],0x1,0x0,302⟩,
  ⟨[16,10,9,9],0x1,0x0,303⟩,
  ⟨[16,10,10,7],0x1,0x0,304⟩,
  ⟨[16,10,10,8],0x1,0x0,305⟩]
def gateData90 : Array RowGate := #[
  ⟨[16,10,10,9],0x1,0x0,306⟩,
  ⟨[16,10,10,10],0x1,0x0,307⟩,
  ⟨[16,11,8,8],0x1,0x0,308⟩,
  ⟨[16,11,9,8],0x1,0x0,309⟩,
  ⟨[16,11,9,9],0x1,0x0,310⟩,
  ⟨[16,11,10,7],0x1,0x0,311⟩,
  ⟨[16,11,10,8],0x1,0x0,312⟩,
  ⟨[16,11,10,9],0x1,0x0,313⟩,
  ⟨[16,11,10,10],0x1,0x0,314⟩,
  ⟨[16,11,11,6],0x1,0x0,315⟩,
  ⟨[16,11,11,7],0x1,0x0,316⟩,
  ⟨[16,11,11,8],0x1,0x0,317⟩,
  ⟨[16,11,11,9],0x1,0x0,318⟩,
  ⟨[16,11,11,10],0x1,0x0,319⟩,
  ⟨[16,12,8,8],0x1,0x0,321⟩,
  ⟨[16,12,9,8],0x1,0x0,322⟩]
def gateData91 : Array RowGate := #[
  ⟨[16,12,9,9],0x1,0x0,323⟩,
  ⟨[16,12,10,7],0x1,0x0,324⟩,
  ⟨[16,12,10,8],0x1,0x0,325⟩,
  ⟨[16,12,10,9],0x1,0x0,326⟩,
  ⟨[16,12,10,10],0x1,0x0,327⟩,
  ⟨[16,12,11,6],0x1,0x0,328⟩,
  ⟨[16,12,11,7],0x1,0x0,329⟩,
  ⟨[16,12,11,8],0x1,0x0,330⟩,
  ⟨[16,12,11,9],0x1,0x0,331⟩,
  ⟨[16,12,12,6],0x1,0x0,334⟩,
  ⟨[16,12,12,7],0x1,0x0,335⟩,
  ⟨[16,12,12,8],0x1,0x0,336⟩,
  ⟨[16,13,8,8],0x1,0x0,341⟩,
  ⟨[16,13,9,8],0x1,0x0,342⟩,
  ⟨[16,13,9,9],0x1,0x0,343⟩,
  ⟨[16,13,10,7],0x1,0x0,344⟩]
def gateData92 : Array RowGate := #[
  ⟨[16,13,10,8],0x1,0x0,345⟩,
  ⟨[16,13,10,9],0x1,0x0,346⟩,
  ⟨[16,13,11,6],0x1,0x0,348⟩,
  ⟨[16,13,11,7],0x1,0x0,349⟩,
  ⟨[16,13,11,8],0x1,0x0,350⟩,
  ⟨[16,13,12,6],0x1,0x0,354⟩,
  ⟨[16,13,12,7],0x1,0x0,355⟩,
  ⟨[16,13,13,5],0x1,0x0,361⟩,
  ⟨[16,13,13,6],0x1,0x0,362⟩,
  ⟨[16,14,8,8],0x1,0x0,370⟩,
  ⟨[16,14,9,8],0x1,0x0,371⟩,
  ⟨[16,14,9,9],0x1,0x0,372⟩,
  ⟨[16,14,10,7],0x1,0x0,373⟩,
  ⟨[16,14,10,8],0x1,0x0,374⟩,
  ⟨[16,14,11,6],0x1,0x0,377⟩,
  ⟨[16,14,11,7],0x1,0x0,378⟩]
def gateData93 : Array RowGate := #[
  ⟨[16,14,12,6],0x1,0x0,383⟩,
  ⟨[16,14,13,5],0x1,0x0,390⟩,
  ⟨[16,15,8,8],0x1,0x0,409⟩,
  ⟨[16,15,9,8],0x1,0x0,410⟩,
  ⟨[16,15,10,7],0x1,0x0,412⟩,
  ⟨[16,15,11,6],0x1,0x0,416⟩,
  ⟨[16,16,8,8],0x1,0x0,459⟩,
  ⟨[16,16,16,16],0x1,0x0,521⟩,
  ⟨[17,8,8,8],0x1,0x0,297⟩,
  ⟨[17,9,8,8],0x1,0x0,298⟩,
  ⟨[17,9,9,8],0x1,0x0,299⟩,
  ⟨[17,9,9,9],0x1,0x0,300⟩,
  ⟨[17,10,8,8],0x1,0x0,301⟩,
  ⟨[17,10,9,8],0x1,0x0,302⟩,
  ⟨[17,10,9,9],0x1,0x0,303⟩,
  ⟨[17,10,10,7],0x1,0x0,304⟩]
def gateData94 : Array RowGate := #[
  ⟨[17,10,10,8],0x1,0x0,305⟩,
  ⟨[17,10,10,9],0x1,0x0,306⟩,
  ⟨[17,10,10,10],0x1,0x0,307⟩,
  ⟨[17,11,8,8],0x1,0x0,308⟩,
  ⟨[17,11,9,8],0x1,0x0,309⟩,
  ⟨[17,11,9,9],0x1,0x0,310⟩,
  ⟨[17,11,10,7],0x1,0x0,311⟩,
  ⟨[17,11,10,8],0x1,0x0,312⟩,
  ⟨[17,11,10,9],0x1,0x0,313⟩,
  ⟨[17,11,11,6],0x1,0x0,315⟩,
  ⟨[17,11,11,7],0x1,0x0,316⟩,
  ⟨[17,11,11,8],0x1,0x0,317⟩,
  ⟨[17,12,8,8],0x1,0x0,321⟩,
  ⟨[17,12,9,8],0x1,0x0,322⟩,
  ⟨[17,12,9,9],0x1,0x0,323⟩,
  ⟨[17,12,10,7],0x1,0x0,324⟩]
def gateData95 : Array RowGate := #[
  ⟨[17,12,10,8],0x1,0x0,325⟩,
  ⟨[17,12,11,6],0x1,0x0,328⟩,
  ⟨[17,12,11,7],0x1,0x0,329⟩,
  ⟨[17,12,12,6],0x1,0x0,334⟩,
  ⟨[17,13,8,8],0x1,0x0,341⟩,
  ⟨[17,13,9,8],0x1,0x0,342⟩,
  ⟨[17,13,10,7],0x1,0x0,344⟩,
  ⟨[17,13,11,6],0x1,0x0,348⟩,
  ⟨[17,14,8,8],0x1,0x0,370⟩,
  ⟨[17,16,16,15],0x1,0x0,520⟩,
  ⟨[17,17,15,15],0x1,0x0,571⟩,
  ⟨[17,17,16,14],0x1,0x0,582⟩,
  ⟨[17,17,17,13],0x1,0x0,592⟩,
  ⟨[18,8,8,8],0x1,0x0,297⟩,
  ⟨[18,9,8,8],0x1,0x0,298⟩,
  ⟨[18,9,9,8],0x1,0x0,299⟩]
def gateData96 : Array RowGate := #[
  ⟨[18,9,9,9],0x1,0x0,300⟩,
  ⟨[18,10,8,8],0x1,0x0,301⟩,
  ⟨[18,10,9,8],0x1,0x0,302⟩,
  ⟨[18,10,9,9],0x1,0x0,303⟩,
  ⟨[18,10,10,7],0x1,0x0,304⟩,
  ⟨[18,10,10,8],0x1,0x0,305⟩,
  ⟨[18,11,8,8],0x1,0x0,308⟩,
  ⟨[18,11,9,8],0x1,0x0,309⟩,
  ⟨[18,11,10,7],0x1,0x0,311⟩,
  ⟨[18,11,11,6],0x1,0x0,315⟩,
  ⟨[18,12,8,8],0x1,0x0,321⟩,
  ⟨[18,16,15,15],0x1,0x0,508⟩,
  ⟨[18,16,16,14],0x1,0x0,519⟩,
  ⟨[18,17,15,14],0x1,0x0,570⟩,
  ⟨[18,17,16,13],0x1,0x0,581⟩,
  ⟨[18,17,17,12],0x1,0x0,591⟩]
def gateData97 : Array RowGate := #[
  ⟨[18,18,14,14],0x1,0x0,631⟩,
  ⟨[18,18,15,13],0x1,0x0,640⟩,
  ⟨[18,18,16,12],0x1,0x0,649⟩,
  ⟨[18,18,17,11],0x1,0x0,657⟩,
  ⟨[18,18,18,10],0x1,0x0,664⟩,
  ⟨[19,8,8,8],0x1,0x0,297⟩,
  ⟨[19,9,8,8],0x1,0x0,298⟩,
  ⟨[19,9,9,8],0x1,0x0,299⟩,
  ⟨[19,10,8,8],0x1,0x0,301⟩,
  ⟨[19,15,15,15],0x1,0x0,458⟩,
  ⟨[19,16,15,14],0x1,0x0,507⟩,
  ⟨[19,16,16,13],0x1,0x0,518⟩,
  ⟨[19,17,14,14],0x1,0x0,560⟩,
  ⟨[19,17,15,13],0x1,0x0,569⟩,
  ⟨[19,17,16,12],0x1,0x0,580⟩,
  ⟨[19,17,17,11],0x1,0x0,590⟩]
def gateData98 : Array RowGate := #[
  ⟨[19,18,14,13],0x1,0x0,630⟩,
  ⟨[19,18,15,12],0x1,0x0,639⟩,
  ⟨[19,18,16,11],0x1,0x0,648⟩,
  ⟨[19,18,17,10],0x1,0x0,656⟩,
  ⟨[19,18,18,9],0x1,0x0,663⟩,
  ⟨[19,19,13,13],0x1,0x0,693⟩,
  ⟨[19,19,14,12],0x1,0x0,701⟩,
  ⟨[19,19,15,11],0x1,0x0,708⟩,
  ⟨[19,19,16,10],0x1,0x0,715⟩,
  ⟨[19,19,17,9],0x1,0x0,721⟩,
  ⟨[19,19,18,8],0x1,0x0,726⟩,
  ⟨[19,19,19,7],0x1,0x0,730⟩,
  ⟨[20,8,8,8],0x1,0x0,297⟩,
  ⟨[20,15,15,14],0x1,0x0,457⟩,
  ⟨[20,16,14,14],0x1,0x0,497⟩,
  ⟨[20,16,15,13],0x1,0x0,506⟩]
def gateData99 : Array RowGate := #[
  ⟨[20,16,16,12],0x1,0x0,517⟩,
  ⟨[20,17,14,13],0x1,0x0,559⟩,
  ⟨[20,17,15,12],0x1,0x0,568⟩,
  ⟨[20,17,16,11],0x1,0x0,579⟩,
  ⟨[20,17,17,10],0x1,0x0,589⟩,
  ⟨[20,18,13,13],0x1,0x0,621⟩,
  ⟨[20,18,14,12],0x1,0x0,629⟩,
  ⟨[20,18,15,11],0x1,0x0,638⟩,
  ⟨[20,18,16,10],0x1,0x0,647⟩,
  ⟨[20,18,17,9],0x1,0x0,655⟩,
  ⟨[20,18,18,8],0x1,0x0,662⟩,
  ⟨[20,19,13,12],0x1,0x0,692⟩,
  ⟨[20,19,14,11],0x1,0x0,700⟩,
  ⟨[20,19,15,10],0x1,0x0,707⟩,
  ⟨[20,19,16,9],0x1,0x0,714⟩,
  ⟨[20,19,17,8],0x1,0x0,720⟩]
def gateData100 : Array RowGate := #[
  ⟨[20,19,18,7],0x1,0x0,725⟩,
  ⟨[20,19,19,6],0x1,0x0,729⟩,
  ⟨[20,20,12,12],0x1,0x0,750⟩,
  ⟨[20,20,13,11],0x1,0x0,757⟩,
  ⟨[20,20,14,10],0x1,0x0,763⟩,
  ⟨[20,20,15,9],0x1,0x0,768⟩,
  ⟨[20,20,16,8],0x1,0x0,773⟩,
  ⟨[20,20,17,7],0x1,0x0,777⟩,
  ⟨[20,20,18,6],0x1,0x0,780⟩,
  ⟨[20,20,19,5],0x1,0x0,782⟩,
  ⟨[20,20,20,4],0x1,0x0,783⟩,
  ⟨[21,15,14,14],0x1,0x0,447⟩,
  ⟨[21,15,15,13],0x1,0x0,456⟩,
  ⟨[21,16,14,13],0x1,0x0,496⟩,
  ⟨[21,16,15,12],0x1,0x0,505⟩,
  ⟨[21,16,16,11],0x1,0x0,516⟩]
def gateData101 : Array RowGate := #[
  ⟨[21,17,13,13],0x1,0x0,550⟩,
  ⟨[21,17,14,12],0x1,0x0,558⟩,
  ⟨[21,17,15,11],0x1,0x0,567⟩,
  ⟨[21,17,16,10],0x1,0x0,578⟩,
  ⟨[21,17,17,9],0x1,0x0,588⟩,
  ⟨[21,18,13,12],0x1,0x0,620⟩,
  ⟨[21,18,14,11],0x1,0x0,628⟩,
  ⟨[21,18,15,10],0x1,0x0,637⟩,
  ⟨[21,18,16,9],0x1,0x0,646⟩,
  ⟨[21,18,17,8],0x1,0x0,654⟩,
  ⟨[21,18,18,7],0x1,0x0,661⟩,
  ⟨[21,19,12,12],0x1,0x0,684⟩,
  ⟨[21,19,13,11],0x1,0x0,691⟩,
  ⟨[21,19,14,10],0x1,0x0,699⟩,
  ⟨[21,19,15,9],0x1,0x0,706⟩,
  ⟨[21,19,16,8],0x1,0x0,713⟩]
def gateData102 : Array RowGate := #[
  ⟨[21,19,17,7],0x1,0x0,719⟩,
  ⟨[21,19,18,6],0x1,0x0,724⟩,
  ⟨[21,19,19,5],0x1,0x0,728⟩,
  ⟨[21,20,12,11],0x1,0x0,749⟩,
  ⟨[21,20,13,10],0x1,0x0,756⟩,
  ⟨[21,20,14,9],0x1,0x0,762⟩,
  ⟨[21,20,15,8],0x1,0x0,767⟩,
  ⟨[21,20,16,7],0x1,0x0,772⟩,
  ⟨[21,20,17,6],0x1,0x0,776⟩,
  ⟨[21,20,18,5],0x1,0x0,779⟩,
  ⟨[21,20,19,4],0x1,0x0,781⟩,
  ⟨[21,21,11,11],0x1,0x0,796⟩,
  ⟨[21,21,12,10],0x1,0x0,801⟩,
  ⟨[21,21,13,9],0x1,0x0,806⟩,
  ⟨[21,21,14,8],0x1,0x0,810⟩,
  ⟨[21,21,15,7],0x1,0x0,813⟩]
def gateData103 : Array RowGate := #[
  ⟨[21,21,16,6],0x1,0x0,816⟩,
  ⟨[21,21,17,5],0x1,0x0,818⟩,
  ⟨[21,21,18,4],0x1,0x0,819⟩,
  ⟨[22,14,14,14],0x1,0x0,408⟩,
  ⟨[22,15,14,13],0x1,0x0,446⟩,
  ⟨[22,15,15,12],0x1,0x0,455⟩,
  ⟨[22,16,13,13],0x1,0x0,487⟩,
  ⟨[22,16,14,12],0x1,0x0,495⟩,
  ⟨[22,16,15,11],0x1,0x0,504⟩,
  ⟨[22,16,16,10],0x1,0x0,515⟩,
  ⟨[22,17,13,12],0x1,0x0,549⟩,
  ⟨[22,17,14,11],0x1,0x0,557⟩,
  ⟨[22,17,15,10],0x1,0x0,566⟩,
  ⟨[22,17,16,9],0x1,0x0,577⟩,
  ⟨[22,17,17,8],0x1,0x0,587⟩,
  ⟨[22,18,12,12],0x1,0x0,612⟩]
def gateData104 : Array RowGate := #[
  ⟨[22,18,13,11],0x1,0x0,619⟩,
  ⟨[22,18,14,10],0x1,0x0,627⟩,
  ⟨[22,18,15,9],0x1,0x0,636⟩,
  ⟨[22,18,16,8],0x1,0x0,645⟩,
  ⟨[22,18,17,7],0x1,0x0,653⟩,
  ⟨[22,18,18,6],0x1,0x0,660⟩,
  ⟨[22,19,12,11],0x1,0x0,683⟩,
  ⟨[22,19,13,10],0x1,0x0,690⟩,
  ⟨[22,19,14,9],0x1,0x0,698⟩,
  ⟨[22,19,15,8],0x1,0x0,705⟩,
  ⟨[22,19,16,7],0x1,0x0,712⟩,
  ⟨[22,19,17,6],0x1,0x0,718⟩,
  ⟨[22,19,18,5],0x1,0x0,723⟩,
  ⟨[22,19,19,4],0x1,0x0,727⟩,
  ⟨[22,20,11,11],0x1,0x0,743⟩,
  ⟨[22,20,12,10],0x1,0x0,748⟩]
def gateData105 : Array RowGate := #[
  ⟨[22,20,13,9],0x1,0x0,755⟩,
  ⟨[22,20,14,8],0x1,0x0,761⟩,
  ⟨[22,20,15,7],0x1,0x0,766⟩,
  ⟨[22,20,16,6],0x1,0x0,771⟩,
  ⟨[22,20,17,5],0x1,0x0,775⟩,
  ⟨[22,20,18,4],0x1,0x0,778⟩,
  ⟨[22,21,11,10],0x1,0x0,795⟩,
  ⟨[22,21,12,9],0x1,0x0,800⟩,
  ⟨[22,21,13,8],0x1,0x0,805⟩,
  ⟨[22,21,14,7],0x1,0x0,809⟩,
  ⟨[22,21,15,6],0x1,0x0,812⟩,
  ⟨[22,21,16,5],0x1,0x0,815⟩,
  ⟨[22,21,17,4],0x1,0x0,817⟩,
  ⟨[22,22,10,10],0x1,0x0,826⟩,
  ⟨[22,22,11,9],0x1,0x0,830⟩,
  ⟨[22,22,12,8],0x1,0x0,833⟩]
def gateData106 : Array RowGate := #[
  ⟨[22,22,13,7],0x1,0x0,836⟩,
  ⟨[22,22,14,6],0x1,0x0,838⟩,
  ⟨[22,22,15,5],0x1,0x0,839⟩,
  ⟨[22,22,16,4],0x1,0x0,840⟩,
  ⟨[23,14,14,13],0x1,0x0,407⟩,
  ⟨[23,15,13,13],0x1,0x0,437⟩,
  ⟨[23,15,14,12],0x1,0x0,445⟩,
  ⟨[23,15,15,11],0x1,0x0,454⟩,
  ⟨[23,16,13,12],0x1,0x0,486⟩,
  ⟨[23,16,14,11],0x1,0x0,494⟩,
  ⟨[23,16,15,10],0x1,0x0,503⟩,
  ⟨[23,16,16,9],0x1,0x0,514⟩,
  ⟨[23,17,12,12],0x1,0x0,541⟩,
  ⟨[23,17,13,11],0x1,0x0,548⟩,
  ⟨[23,17,14,10],0x1,0x0,556⟩,
  ⟨[23,17,15,9],0x1,0x0,565⟩]
def gateData107 : Array RowGate := #[
  ⟨[23,17,16,8],0x1,0x0,576⟩,
  ⟨[23,17,17,7],0x1,0x0,586⟩,
  ⟨[23,18,12,11],0x1,0x0,611⟩,
  ⟨[23,18,13,10],0x1,0x0,618⟩,
  ⟨[23,18,14,9],0x1,0x0,626⟩,
  ⟨[23,18,15,8],0x1,0x0,635⟩,
  ⟨[23,18,16,7],0x1,0x0,644⟩,
  ⟨[23,18,17,6],0x1,0x0,652⟩,
  ⟨[23,18,18,5],0x1,0x0,659⟩,
  ⟨[23,19,11,11],0x1,0x0,677⟩,
  ⟨[23,19,12,10],0x1,0x0,682⟩,
  ⟨[23,19,13,9],0x1,0x0,689⟩,
  ⟨[23,19,14,8],0x1,0x0,697⟩,
  ⟨[23,19,15,7],0x1,0x0,704⟩,
  ⟨[23,19,16,6],0x1,0x0,711⟩,
  ⟨[23,19,17,5],0x1,0x0,717⟩]
def gateData108 : Array RowGate := #[
  ⟨[23,19,18,4],0x1,0x0,722⟩,
  ⟨[23,20,11,10],0x1,0x0,742⟩,
  ⟨[23,20,12,9],0x1,0x0,747⟩,
  ⟨[23,20,13,8],0x1,0x0,754⟩,
  ⟨[23,20,14,7],0x1,0x0,760⟩,
  ⟨[23,20,15,6],0x1,0x0,765⟩,
  ⟨[23,20,16,5],0x1,0x0,770⟩,
  ⟨[23,20,17,4],0x1,0x0,774⟩,
  ⟨[23,21,10,10],0x1,0x0,790⟩,
  ⟨[23,21,11,9],0x1,0x0,794⟩,
  ⟨[23,21,12,8],0x1,0x0,799⟩,
  ⟨[23,21,13,7],0x1,0x0,804⟩,
  ⟨[23,21,14,6],0x1,0x0,808⟩,
  ⟨[23,21,15,5],0x1,0x0,811⟩,
  ⟨[23,21,16,4],0x1,0x0,814⟩,
  ⟨[23,22,10,9],0x1,0x0,825⟩]
def gateData109 : Array RowGate := #[
  ⟨[23,22,11,8],0x1,0x0,829⟩,
  ⟨[23,22,12,7],0x1,0x0,832⟩,
  ⟨[23,22,13,6],0x1,0x0,835⟩,
  ⟨[23,22,14,5],0x1,0x0,837⟩,
  ⟨[23,23,9,9],0x1,0x0,845⟩,
  ⟨[23,23,10,8],0x1,0x0,847⟩,
  ⟨[23,23,11,7],0x1,0x0,849⟩,
  ⟨[23,23,12,6],0x1,0x0,850⟩,
  ⟨[23,23,13,5],0x1,0x0,851⟩,
  ⟨[24,14,13,13],0x1,0x0,398⟩,
  ⟨[24,14,14,12],0x1,0x0,406⟩,
  ⟨[24,15,13,12],0x1,0x0,436⟩,
  ⟨[24,15,14,11],0x1,0x0,444⟩,
  ⟨[24,15,15,10],0x1,0x0,453⟩,
  ⟨[24,16,12,12],0x1,0x0,478⟩,
  ⟨[24,16,13,11],0x1,0x0,485⟩]
def gateData110 : Array RowGate := #[
  ⟨[24,16,14,10],0x1,0x0,493⟩,
  ⟨[24,16,15,9],0x1,0x0,502⟩,
  ⟨[24,16,16,8],0x1,0x0,513⟩,
  ⟨[24,17,12,11],0x1,0x0,540⟩,
  ⟨[24,17,13,10],0x1,0x0,547⟩,
  ⟨[24,17,14,9],0x1,0x0,555⟩,
  ⟨[24,17,15,8],0x1,0x0,564⟩,
  ⟨[24,17,16,7],0x1,0x0,575⟩,
  ⟨[24,17,17,6],0x1,0x0,585⟩,
  ⟨[24,18,11,11],0x1,0x0,605⟩,
  ⟨[24,18,12,10],0x1,0x0,610⟩,
  ⟨[24,18,13,9],0x1,0x0,617⟩,
  ⟨[24,18,14,8],0x1,0x0,625⟩,
  ⟨[24,18,15,7],0x1,0x0,634⟩,
  ⟨[24,18,16,6],0x1,0x0,643⟩,
  ⟨[24,18,17,5],0x1,0x0,651⟩]
def gateData111 : Array RowGate := #[
  ⟨[24,18,18,4],0x1,0x0,658⟩,
  ⟨[24,19,11,10],0x1,0x0,676⟩,
  ⟨[24,19,12,9],0x1,0x0,681⟩,
  ⟨[24,19,13,8],0x1,0x0,688⟩,
  ⟨[24,19,14,7],0x1,0x0,696⟩,
  ⟨[24,19,15,6],0x1,0x0,703⟩,
  ⟨[24,19,16,5],0x1,0x0,710⟩,
  ⟨[24,19,17,4],0x1,0x0,716⟩,
  ⟨[24,20,10,10],0x1,0x0,737⟩,
  ⟨[24,20,11,9],0x1,0x0,741⟩,
  ⟨[24,20,12,8],0x1,0x0,746⟩,
  ⟨[24,20,13,7],0x1,0x0,753⟩,
  ⟨[24,20,14,6],0x1,0x0,759⟩,
  ⟨[24,20,15,5],0x1,0x0,764⟩,
  ⟨[24,20,16,4],0x1,0x0,769⟩,
  ⟨[24,21,10,9],0x1,0x0,789⟩]
def gateData112 : Array RowGate := #[
  ⟨[24,21,11,8],0x1,0x0,793⟩,
  ⟨[24,21,12,7],0x1,0x0,798⟩,
  ⟨[24,21,13,6],0x1,0x0,803⟩,
  ⟨[24,21,14,5],0x1,0x0,807⟩,
  ⟨[24,22,9,9],0x1,0x0,822⟩,
  ⟨[24,22,10,8],0x1,0x0,824⟩,
  ⟨[24,22,11,7],0x1,0x0,828⟩,
  ⟨[24,22,12,6],0x1,0x0,831⟩,
  ⟨[24,22,13,5],0x1,0x0,834⟩,
  ⟨[24,23,9,8],0x1,0x0,844⟩,
  ⟨[24,23,10,7],0x1,0x0,846⟩,
  ⟨[24,23,11,6],0x1,0x0,848⟩,
  ⟨[24,24,8,8],0x1,0x0,855⟩,
  ⟨[25,13,13,13],0x1,0x0,369⟩,
  ⟨[25,14,13,12],0x1,0x0,397⟩,
  ⟨[25,14,14,11],0x1,0x0,405⟩]
def gateData113 : Array RowGate := #[
  ⟨[25,15,12,12],0x1,0x0,428⟩,
  ⟨[25,15,13,11],0x1,0x0,435⟩,
  ⟨[25,15,14,10],0x1,0x0,443⟩,
  ⟨[25,15,15,9],0x1,0x0,452⟩,
  ⟨[25,16,12,11],0x1,0x0,477⟩,
  ⟨[25,16,13,10],0x1,0x0,484⟩,
  ⟨[25,16,14,9],0x1,0x0,492⟩,
  ⟨[25,16,15,8],0x1,0x0,501⟩,
  ⟨[25,16,16,7],0x1,0x0,512⟩,
  ⟨[25,17,11,11],0x1,0x0,534⟩,
  ⟨[25,17,12,10],0x1,0x0,539⟩,
  ⟨[25,17,13,9],0x1,0x0,546⟩,
  ⟨[25,17,14,8],0x1,0x0,554⟩,
  ⟨[25,17,15,7],0x1,0x0,563⟩,
  ⟨[25,17,16,6],0x1,0x0,574⟩,
  ⟨[25,17,17,5],0x1,0x0,584⟩]
def gateData114 : Array RowGate := #[
  ⟨[25,18,11,10],0x1,0x0,604⟩,
  ⟨[25,18,12,9],0x1,0x0,609⟩,
  ⟨[25,18,13,8],0x1,0x0,616⟩,
  ⟨[25,18,14,7],0x1,0x0,624⟩,
  ⟨[25,18,15,6],0x1,0x0,633⟩,
  ⟨[25,18,16,5],0x1,0x0,642⟩,
  ⟨[25,18,17,4],0x1,0x0,650⟩,
  ⟨[25,19,10,10],0x1,0x0,671⟩,
  ⟨[25,19,11,9],0x1,0x0,675⟩,
  ⟨[25,19,12,8],0x1,0x0,680⟩,
  ⟨[25,19,13,7],0x1,0x0,687⟩,
  ⟨[25,19,14,6],0x1,0x0,695⟩,
  ⟨[25,19,15,5],0x1,0x0,702⟩,
  ⟨[25,19,16,4],0x1,0x0,709⟩,
  ⟨[25,20,10,9],0x1,0x0,736⟩,
  ⟨[25,20,11,8],0x1,0x0,740⟩]
def gateData115 : Array RowGate := #[
  ⟨[25,20,12,7],0x1,0x0,745⟩,
  ⟨[25,20,13,6],0x1,0x0,752⟩,
  ⟨[25,20,14,5],0x1,0x0,758⟩,
  ⟨[25,21,9,9],0x1,0x0,786⟩,
  ⟨[25,21,10,8],0x1,0x0,788⟩,
  ⟨[25,21,11,7],0x1,0x0,792⟩,
  ⟨[25,21,12,6],0x1,0x0,797⟩,
  ⟨[25,21,13,5],0x1,0x0,802⟩,
  ⟨[25,22,9,8],0x1,0x0,821⟩,
  ⟨[25,22,10,7],0x1,0x0,823⟩,
  ⟨[25,22,11,6],0x1,0x0,827⟩,
  ⟨[25,23,8,8],0x1,0x0,843⟩,
  ⟨[26,13,13,12],0x1,0x0,368⟩,
  ⟨[26,14,12,12],0x1,0x0,389⟩,
  ⟨[26,14,13,11],0x1,0x0,396⟩,
  ⟨[26,14,14,10],0x1,0x0,404⟩]
def gateData116 : Array RowGate := #[
  ⟨[26,15,12,11],0x1,0x0,427⟩,
  ⟨[26,15,13,10],0x1,0x0,434⟩,
  ⟨[26,15,14,9],0x1,0x0,442⟩,
  ⟨[26,15,15,8],0x1,0x0,451⟩,
  ⟨[26,16,11,11],0x1,0x0,471⟩,
  ⟨[26,16,12,10],0x1,0x0,476⟩,
  ⟨[26,16,13,9],0x1,0x0,483⟩,
  ⟨[26,16,14,8],0x1,0x0,491⟩,
  ⟨[26,16,15,7],0x1,0x0,500⟩,
  ⟨[26,16,16,6],0x1,0x0,511⟩,
  ⟨[26,17,11,10],0x1,0x0,533⟩,
  ⟨[26,17,12,9],0x1,0x0,538⟩,
  ⟨[26,17,13,8],0x1,0x0,545⟩,
  ⟨[26,17,14,7],0x1,0x0,553⟩,
  ⟨[26,17,15,6],0x1,0x0,562⟩,
  ⟨[26,17,16,5],0x1,0x0,573⟩]
def gateData117 : Array RowGate := #[
  ⟨[26,17,17,4],0x1,0x0,583⟩,
  ⟨[26,18,10,10],0x1,0x0,599⟩,
  ⟨[26,18,11,9],0x1,0x0,603⟩,
  ⟨[26,18,12,8],0x1,0x0,608⟩,
  ⟨[26,18,13,7],0x1,0x0,615⟩,
  ⟨[26,18,14,6],0x1,0x0,623⟩,
  ⟨[26,18,15,5],0x1,0x0,632⟩,
  ⟨[26,18,16,4],0x1,0x0,641⟩,
  ⟨[26,19,10,9],0x1,0x0,670⟩,
  ⟨[26,19,11,8],0x1,0x0,674⟩,
  ⟨[26,19,12,7],0x1,0x0,679⟩,
  ⟨[26,19,13,6],0x1,0x0,686⟩,
  ⟨[26,19,14,5],0x1,0x0,694⟩,
  ⟨[26,20,9,9],0x1,0x0,733⟩,
  ⟨[26,20,10,8],0x1,0x0,735⟩,
  ⟨[26,20,11,7],0x1,0x0,739⟩]
def gateData118 : Array RowGate := #[
  ⟨[26,20,12,6],0x1,0x0,744⟩,
  ⟨[26,20,13,5],0x1,0x0,751⟩,
  ⟨[26,21,9,8],0x1,0x0,785⟩,
  ⟨[26,21,10,7],0x1,0x0,787⟩,
  ⟨[26,21,11,6],0x1,0x0,791⟩,
  ⟨[26,22,8,8],0x1,0x0,820⟩,
  ⟨[27,13,12,12],0x1,0x0,360⟩,
  ⟨[27,13,13,11],0x1,0x0,367⟩,
  ⟨[27,14,12,11],0x1,0x0,388⟩,
  ⟨[27,14,13,10],0x1,0x0,395⟩,
  ⟨[27,14,14,9],0x1,0x0,403⟩,
  ⟨[27,15,11,11],0x1,0x0,421⟩,
  ⟨[27,15,12,10],0x1,0x0,426⟩,
  ⟨[27,15,13,9],0x1,0x0,433⟩,
  ⟨[27,15,14,8],0x1,0x0,441⟩,
  ⟨[27,15,15,7],0x1,0x0,450⟩]
def gateData119 : Array RowGate := #[
  ⟨[27,16,11,10],0x1,0x0,470⟩,
  ⟨[27,16,12,9],0x1,0x0,475⟩,
  ⟨[27,16,13,8],0x1,0x0,482⟩,
  ⟨[27,16,14,7],0x1,0x0,490⟩,
  ⟨[27,16,15,6],0x1,0x0,499⟩,
  ⟨[27,16,16,5],0x1,0x0,510⟩,
  ⟨[27,17,10,10],0x1,0x0,528⟩,
  ⟨[27,17,11,9],0x1,0x0,532⟩,
  ⟨[27,17,12,8],0x1,0x0,537⟩,
  ⟨[27,17,13,7],0x1,0x0,544⟩,
  ⟨[27,17,14,6],0x1,0x0,552⟩,
  ⟨[27,17,15,5],0x1,0x0,561⟩,
  ⟨[27,17,16,4],0x1,0x0,572⟩,
  ⟨[27,18,10,9],0x1,0x0,598⟩,
  ⟨[27,18,11,8],0x1,0x0,602⟩,
  ⟨[27,18,12,7],0x1,0x0,607⟩]
def gateData120 : Array RowGate := #[
  ⟨[27,18,13,6],0x1,0x0,614⟩,
  ⟨[27,18,14,5],0x1,0x0,622⟩,
  ⟨[27,19,9,9],0x1,0x0,667⟩,
  ⟨[27,19,10,8],0x1,0x0,669⟩,
  ⟨[27,19,11,7],0x1,0x0,673⟩,
  ⟨[27,19,12,6],0x1,0x0,678⟩,
  ⟨[27,19,13,5],0x1,0x0,685⟩,
  ⟨[27,20,9,8],0x1,0x0,732⟩,
  ⟨[27,20,10,7],0x1,0x0,734⟩,
  ⟨[27,20,11,6],0x1,0x0,738⟩,
  ⟨[27,21,8,8],0x1,0x0,784⟩,
  ⟨[28,12,12,12],0x1,0x0,340⟩,
  ⟨[28,13,12,11],0x1,0x0,359⟩,
  ⟨[28,13,13,10],0x1,0x0,366⟩,
  ⟨[28,14,11,11],0x1,0x0,382⟩,
  ⟨[28,14,12,10],0x1,0x0,387⟩]
def gateData121 : Array RowGate := #[
  ⟨[28,14,13,9],0x1,0x0,394⟩,
  ⟨[28,14,14,8],0x1,0x0,402⟩,
  ⟨[28,15,11,10],0x1,0x0,420⟩,
  ⟨[28,15,12,9],0x1,0x0,425⟩,
  ⟨[28,15,13,8],0x1,0x0,432⟩,
  ⟨[28,15,14,7],0x1,0x0,440⟩,
  ⟨[28,15,15,6],0x1,0x0,449⟩,
  ⟨[28,16,10,10],0x1,0x0,465⟩,
  ⟨[28,16,11,9],0x1,0x0,469⟩,
  ⟨[28,16,12,8],0x1,0x0,474⟩,
  ⟨[28,16,13,7],0x1,0x0,481⟩,
  ⟨[28,16,14,6],0x1,0x0,489⟩,
  ⟨[28,16,15,5],0x1,0x0,498⟩,
  ⟨[28,16,16,4],0x1,0x0,509⟩,
  ⟨[28,17,10,9],0x1,0x0,527⟩,
  ⟨[28,17,11,8],0x1,0x0,531⟩]
def gateData122 : Array RowGate := #[
  ⟨[28,17,12,7],0x1,0x0,536⟩,
  ⟨[28,17,13,6],0x1,0x0,543⟩,
  ⟨[28,17,14,5],0x1,0x0,551⟩,
  ⟨[28,18,9,9],0x1,0x0,595⟩,
  ⟨[28,18,10,8],0x1,0x0,597⟩,
  ⟨[28,18,11,7],0x1,0x0,601⟩,
  ⟨[28,18,12,6],0x1,0x0,606⟩,
  ⟨[28,18,13,5],0x1,0x0,613⟩,
  ⟨[28,19,9,8],0x1,0x0,666⟩,
  ⟨[28,19,10,7],0x1,0x0,668⟩,
  ⟨[28,19,11,6],0x1,0x0,672⟩,
  ⟨[28,20,8,8],0x1,0x0,731⟩,
  ⟨[29,12,12,11],0x1,0x0,339⟩,
  ⟨[29,13,11,11],0x1,0x0,353⟩,
  ⟨[29,13,12,10],0x1,0x0,358⟩,
  ⟨[29,13,13,9],0x1,0x0,365⟩]
def gateData123 : Array RowGate := #[
  ⟨[29,14,11,10],0x1,0x0,381⟩,
  ⟨[29,14,12,9],0x1,0x0,386⟩,
  ⟨[29,14,13,8],0x1,0x0,393⟩,
  ⟨[29,14,14,7],0x1,0x0,401⟩,
  ⟨[29,15,10,10],0x1,0x0,415⟩,
  ⟨[29,15,11,9],0x1,0x0,419⟩,
  ⟨[29,15,12,8],0x1,0x0,424⟩,
  ⟨[29,15,13,7],0x1,0x0,431⟩,
  ⟨[29,15,14,6],0x1,0x0,439⟩,
  ⟨[29,15,15,5],0x1,0x0,448⟩,
  ⟨[29,16,10,9],0x1,0x0,464⟩,
  ⟨[29,16,11,8],0x1,0x0,468⟩,
  ⟨[29,16,12,7],0x1,0x0,473⟩,
  ⟨[29,16,13,6],0x1,0x0,480⟩,
  ⟨[29,16,14,5],0x1,0x0,488⟩,
  ⟨[29,17,9,9],0x1,0x0,524⟩]
def gateData124 : Array RowGate := #[
  ⟨[29,17,10,8],0x1,0x0,526⟩,
  ⟨[29,17,11,7],0x1,0x0,530⟩,
  ⟨[29,17,12,6],0x1,0x0,535⟩,
  ⟨[29,17,13,5],0x1,0x0,542⟩,
  ⟨[29,18,9,8],0x1,0x0,594⟩,
  ⟨[29,18,10,7],0x1,0x0,596⟩,
  ⟨[29,18,11,6],0x1,0x0,600⟩,
  ⟨[29,19,8,8],0x1,0x0,665⟩,
  ⟨[30,12,11,11],0x1,0x0,333⟩,
  ⟨[30,12,12,10],0x1,0x0,338⟩,
  ⟨[30,13,11,10],0x1,0x0,352⟩,
  ⟨[30,13,12,9],0x1,0x0,357⟩,
  ⟨[30,13,13,8],0x1,0x0,364⟩,
  ⟨[30,14,10,10],0x1,0x0,376⟩,
  ⟨[30,14,11,9],0x1,0x0,380⟩,
  ⟨[30,14,12,8],0x1,0x0,385⟩]
def gateData125 : Array RowGate := #[
  ⟨[30,14,13,7],0x1,0x0,392⟩,
  ⟨[30,14,14,6],0x1,0x0,400⟩,
  ⟨[30,15,10,9],0x1,0x0,414⟩,
  ⟨[30,15,11,8],0x1,0x0,418⟩,
  ⟨[30,15,12,7],0x1,0x0,423⟩,
  ⟨[30,15,13,6],0x1,0x0,430⟩,
  ⟨[30,15,14,5],0x1,0x0,438⟩,
  ⟨[30,16,9,9],0x1,0x0,461⟩,
  ⟨[30,16,10,8],0x1,0x0,463⟩,
  ⟨[30,16,11,7],0x1,0x0,467⟩,
  ⟨[30,16,12,6],0x1,0x0,472⟩,
  ⟨[30,16,13,5],0x1,0x0,479⟩,
  ⟨[30,17,9,8],0x1,0x0,523⟩,
  ⟨[30,17,10,7],0x1,0x0,525⟩,
  ⟨[30,17,11,6],0x1,0x0,529⟩,
  ⟨[30,18,8,8],0x1,0x0,593⟩]
def gateData126 : Array RowGate := #[
  ⟨[31,11,11,11],0x1,0x0,320⟩,
  ⟨[31,12,11,10],0x1,0x0,332⟩,
  ⟨[31,12,12,9],0x1,0x0,337⟩,
  ⟨[31,13,10,10],0x1,0x0,347⟩,
  ⟨[31,13,11,9],0x1,0x0,351⟩,
  ⟨[31,13,12,8],0x1,0x0,356⟩,
  ⟨[31,13,13,7],0x1,0x0,363⟩,
  ⟨[31,14,10,9],0x1,0x0,375⟩,
  ⟨[31,14,11,8],0x1,0x0,379⟩,
  ⟨[31,14,12,7],0x1,0x0,384⟩,
  ⟨[31,14,13,6],0x1,0x0,391⟩,
  ⟨[31,14,14,5],0x1,0x0,399⟩,
  ⟨[31,15,9,9],0x1,0x0,411⟩,
  ⟨[31,15,10,8],0x1,0x0,413⟩,
  ⟨[31,15,11,7],0x1,0x0,417⟩,
  ⟨[31,15,12,6],0x1,0x0,422⟩]
def gateData127 : Array RowGate := #[
  ⟨[31,15,13,5],0x1,0x0,429⟩,
  ⟨[31,16,9,8],0x1,0x0,460⟩,
  ⟨[31,16,10,7],0x1,0x0,462⟩,
  ⟨[31,16,11,6],0x1,0x0,466⟩,
  ⟨[31,17,8,8],0x1,0x0,522⟩,
  ⟨[32,11,11,10],0x1,0x0,319⟩,
  ⟨[32,12,10,10],0x1,0x0,327⟩,
  ⟨[32,12,11,9],0x1,0x0,331⟩,
  ⟨[32,12,12,8],0x1,0x0,336⟩,
  ⟨[32,13,10,9],0x1,0x0,346⟩,
  ⟨[32,13,11,8],0x1,0x0,350⟩,
  ⟨[32,13,12,7],0x1,0x0,355⟩,
  ⟨[32,13,13,6],0x1,0x0,362⟩,
  ⟨[32,14,9,9],0x1,0x0,372⟩,
  ⟨[32,14,10,8],0x1,0x0,374⟩,
  ⟨[32,14,11,7],0x1,0x0,378⟩]
def gateData128 : Array RowGate := #[
  ⟨[32,14,12,6],0x1,0x0,383⟩,
  ⟨[32,14,13,5],0x1,0x0,390⟩,
  ⟨[32,15,9,8],0x1,0x0,410⟩,
  ⟨[32,15,10,7],0x1,0x0,412⟩,
  ⟨[32,15,11,6],0x1,0x0,416⟩,
  ⟨[32,16,8,8],0x1,0x0,459⟩,
  ⟨[33,11,10,10],0x1,0x0,314⟩,
  ⟨[33,11,11,9],0x1,0x0,318⟩,
  ⟨[33,12,10,9],0x1,0x0,326⟩,
  ⟨[33,12,11,8],0x1,0x0,330⟩,
  ⟨[33,12,12,7],0x1,0x0,335⟩,
  ⟨[33,13,9,9],0x1,0x0,343⟩,
  ⟨[33,13,10,8],0x1,0x0,345⟩,
  ⟨[33,13,11,7],0x1,0x0,349⟩,
  ⟨[33,13,12,6],0x1,0x0,354⟩,
  ⟨[33,13,13,5],0x1,0x0,361⟩]
def gateData129 : Array RowGate := #[
  ⟨[33,14,9,8],0x1,0x0,371⟩,
  ⟨[33,14,10,7],0x1,0x0,373⟩,
  ⟨[33,14,11,6],0x1,0x0,377⟩,
  ⟨[33,15,8,8],0x1,0x0,409⟩,
  ⟨[34,10,10,10],0x1,0x0,307⟩,
  ⟨[34,11,10,9],0x1,0x0,313⟩,
  ⟨[34,11,11,8],0x1,0x0,317⟩,
  ⟨[34,12,9,9],0x1,0x0,323⟩,
  ⟨[34,12,10,8],0x1,0x0,325⟩,
  ⟨[34,12,11,7],0x1,0x0,329⟩,
  ⟨[34,12,12,6],0x1,0x0,334⟩,
  ⟨[34,13,9,8],0x1,0x0,342⟩,
  ⟨[34,13,10,7],0x1,0x0,344⟩,
  ⟨[34,13,11,6],0x1,0x0,348⟩,
  ⟨[34,14,8,8],0x1,0x0,370⟩,
  ⟨[35,10,10,9],0x1,0x0,306⟩]
def gateData130 : Array RowGate := #[
  ⟨[35,11,9,9],0x1,0x0,310⟩,
  ⟨[35,11,10,8],0x1,0x0,312⟩,
  ⟨[35,11,11,7],0x1,0x0,316⟩,
  ⟨[35,12,9,8],0x1,0x0,322⟩,
  ⟨[35,12,10,7],0x1,0x0,324⟩,
  ⟨[35,12,11,6],0x1,0x0,328⟩,
  ⟨[35,13,8,8],0x1,0x0,341⟩,
  ⟨[36,10,9,9],0x1,0x0,303⟩,
  ⟨[36,10,10,8],0x1,0x0,305⟩,
  ⟨[36,11,9,8],0x1,0x0,309⟩,
  ⟨[36,11,10,7],0x1,0x0,311⟩,
  ⟨[36,11,11,6],0x1,0x0,315⟩,
  ⟨[36,12,8,8],0x1,0x0,321⟩,
  ⟨[37,9,9,9],0x1,0x0,300⟩,
  ⟨[37,10,9,8],0x1,0x0,302⟩,
  ⟨[37,10,10,7],0x1,0x0,304⟩]
def gateData131 : Array RowGate := #[
  ⟨[37,11,8,8],0x1,0x0,308⟩,
  ⟨[38,9,9,8],0x1,0x0,299⟩,
  ⟨[38,10,8,8],0x1,0x0,301⟩,
  ⟨[39,9,8,8],0x1,0x0,298⟩,
  ⟨[40,8,8,8],0x1,0x0,297⟩,
  ⟨[8,8,8,8,8],0x43,0x2d00000000000000000000000000000000000000000000,1084⟩,
  ⟨[9,8,8,8,8],0x3,0x0,1084⟩,
  ⟨[9,9,8,8,8],0x2,0x0,1085⟩,
  ⟨[9,9,9,8,8],0x2,0x0,1086⟩,
  ⟨[9,9,9,9,8],0x2,0x0,1087⟩,
  ⟨[9,9,9,9,9],0x2,0x0,1088⟩,
  ⟨[10,8,8,8,8],0x2,0x0,1084⟩,
  ⟨[10,9,8,8,8],0x2,0x0,1085⟩,
  ⟨[10,9,9,8,8],0x2,0x0,1086⟩,
  ⟨[10,9,9,9,8],0x1,0x0,1087⟩,
  ⟨[10,9,9,9,9],0x1,0x0,1088⟩]
def gateData132 : Array RowGate := #[
  ⟨[10,10,8,8,8],0x2,0x0,1089⟩,
  ⟨[10,10,9,8,8],0x1,0x0,1090⟩,
  ⟨[10,10,9,9,8],0x1,0x0,1091⟩,
  ⟨[10,10,9,9,9],0x1,0x0,1092⟩,
  ⟨[10,10,10,8,8],0x1,0x0,1093⟩,
  ⟨[10,10,10,9,8],0x1,0x0,1094⟩,
  ⟨[10,10,10,9,9],0x1,0x0,1095⟩,
  ⟨[10,10,10,10,7],0x1,0x0,1096⟩,
  ⟨[10,10,10,10,8],0x1,0x0,1097⟩,
  ⟨[10,10,10,10,9],0x1,0x0,1098⟩,
  ⟨[10,10,10,10,10],0x1,0x0,1099⟩,
  ⟨[11,8,8,8,8],0x1,0x0,1084⟩,
  ⟨[11,9,8,8,8],0x1,0x0,1085⟩,
  ⟨[11,9,9,8,8],0x1,0x0,1086⟩,
  ⟨[11,9,9,9,8],0x1,0x0,1087⟩,
  ⟨[11,9,9,9,9],0x1,0x0,1088⟩]
def gateData133 : Array RowGate := #[
  ⟨[11,10,8,8,8],0x1,0x0,1089⟩,
  ⟨[11,10,9,8,8],0x1,0x0,1090⟩,
  ⟨[11,10,9,9,8],0x1,0x0,1091⟩,
  ⟨[11,10,9,9,9],0x1,0x0,1092⟩,
  ⟨[11,10,10,8,8],0x1,0x0,1093⟩,
  ⟨[11,10,10,9,8],0x1,0x0,1094⟩,
  ⟨[11,10,10,9,9],0x1,0x0,1095⟩,
  ⟨[11,10,10,10,7],0x1,0x0,1096⟩,
  ⟨[11,10,10,10,8],0x1,0x0,1097⟩,
  ⟨[11,10,10,10,9],0x1,0x0,1098⟩,
  ⟨[11,10,10,10,10],0x1,0x0,1099⟩,
  ⟨[11,11,8,8,8],0x1,0x0,1100⟩,
  ⟨[11,11,9,8,8],0x1,0x0,1101⟩,
  ⟨[11,11,9,9,8],0x1,0x0,1102⟩,
  ⟨[11,11,9,9,9],0x1,0x0,1103⟩,
  ⟨[11,11,10,8,8],0x1,0x0,1104⟩]
def gateData134 : Array RowGate := #[
  ⟨[11,11,10,9,8],0x1,0x0,1105⟩,
  ⟨[11,11,10,9,9],0x1,0x0,1106⟩,
  ⟨[11,11,10,10,7],0x1,0x0,1107⟩,
  ⟨[11,11,10,10,8],0x1,0x0,1108⟩,
  ⟨[11,11,10,10,9],0x1,0x0,1109⟩,
  ⟨[11,11,10,10,10],0x1,0x0,1110⟩,
  ⟨[11,11,11,8,8],0x1,0x0,1111⟩,
  ⟨[11,11,11,9,8],0x1,0x0,1112⟩,
  ⟨[11,11,11,9,9],0x1,0x0,1113⟩,
  ⟨[11,11,11,10,7],0x1,0x0,1114⟩,
  ⟨[11,11,11,10,8],0x1,0x0,1115⟩,
  ⟨[11,11,11,10,9],0x1,0x0,1116⟩,
  ⟨[11,11,11,10,10],0x1,0x0,1117⟩,
  ⟨[11,11,11,11,6],0x1,0x0,1118⟩,
  ⟨[11,11,11,11,7],0x1,0x0,1119⟩,
  ⟨[11,11,11,11,8],0x1,0x0,1120⟩]
def gateData135 : Array RowGate := #[
  ⟨[11,11,11,11,9],0x1,0x0,1121⟩,
  ⟨[12,8,8,8,8],0x1,0x0,1084⟩,
  ⟨[12,9,8,8,8],0x1,0x0,1085⟩,
  ⟨[12,9,9,8,8],0x1,0x0,1086⟩,
  ⟨[12,9,9,9,8],0x1,0x0,1087⟩,
  ⟨[12,9,9,9,9],0x1,0x0,1088⟩,
  ⟨[12,10,8,8,8],0x1,0x0,1089⟩,
  ⟨[12,10,9,8,8],0x1,0x0,1090⟩,
  ⟨[12,10,9,9,8],0x1,0x0,1091⟩,
  ⟨[12,10,9,9,9],0x1,0x0,1092⟩,
  ⟨[12,10,10,8,8],0x1,0x0,1093⟩,
  ⟨[12,10,10,9,8],0x1,0x0,1094⟩,
  ⟨[12,10,10,9,9],0x1,0x0,1095⟩,
  ⟨[12,10,10,10,7],0x1,0x0,1096⟩,
  ⟨[12,10,10,10,8],0x1,0x0,1097⟩,
  ⟨[12,10,10,10,9],0x1,0x0,1098⟩]
def gateData136 : Array RowGate := #[
  ⟨[12,10,10,10,10],0x1,0x0,1099⟩,
  ⟨[12,11,8,8,8],0x1,0x0,1100⟩,
  ⟨[12,11,9,8,8],0x1,0x0,1101⟩,
  ⟨[12,11,9,9,8],0x1,0x0,1102⟩,
  ⟨[12,11,9,9,9],0x1,0x0,1103⟩,
  ⟨[12,11,10,8,8],0x1,0x0,1104⟩,
  ⟨[12,11,10,9,8],0x1,0x0,1105⟩,
  ⟨[12,11,10,9,9],0x1,0x0,1106⟩,
  ⟨[12,11,10,10,7],0x1,0x0,1107⟩,
  ⟨[12,11,10,10,8],0x1,0x0,1108⟩,
  ⟨[12,11,10,10,9],0x1,0x0,1109⟩,
  ⟨[12,11,11,8,8],0x1,0x0,1111⟩,
  ⟨[12,11,11,9,8],0x1,0x0,1112⟩,
  ⟨[12,11,11,9,9],0x1,0x0,1113⟩,
  ⟨[12,11,11,10,7],0x1,0x0,1114⟩,
  ⟨[12,11,11,10,8],0x1,0x0,1115⟩]
def gateData137 : Array RowGate := #[
  ⟨[12,11,11,11,6],0x1,0x0,1118⟩,
  ⟨[12,11,11,11,7],0x1,0x0,1119⟩,
  ⟨[12,12,8,8,8],0x1,0x0,1124⟩,
  ⟨[12,12,9,8,8],0x1,0x0,1125⟩,
  ⟨[12,12,9,9,8],0x1,0x0,1126⟩,
  ⟨[12,12,9,9,9],0x1,0x0,1127⟩,
  ⟨[12,12,10,8,8],0x1,0x0,1128⟩,
  ⟨[12,12,10,9,8],0x1,0x0,1129⟩,
  ⟨[12,12,10,9,9],0x1,0x0,1130⟩,
  ⟨[12,12,10,10,7],0x1,0x0,1131⟩,
  ⟨[12,12,10,10,8],0x1,0x0,1132⟩,
  ⟨[12,12,11,8,8],0x1,0x0,1135⟩,
  ⟨[12,12,11,9,8],0x1,0x0,1136⟩,
  ⟨[12,12,11,10,7],0x1,0x0,1138⟩,
  ⟨[12,12,11,11,6],0x1,0x0,1142⟩,
  ⟨[12,12,12,8,8],0x1,0x0,1148⟩]
def gateData138 : Array RowGate := #[
  ⟨[13,8,8,8,8],0x1,0x0,1084⟩,
  ⟨[13,9,8,8,8],0x1,0x0,1085⟩,
  ⟨[13,9,9,8,8],0x1,0x0,1086⟩,
  ⟨[13,9,9,9,8],0x1,0x0,1087⟩,
  ⟨[13,9,9,9,9],0x1,0x0,1088⟩,
  ⟨[13,10,8,8,8],0x1,0x0,1089⟩,
  ⟨[13,10,9,8,8],0x1,0x0,1090⟩,
  ⟨[13,10,9,9,8],0x1,0x0,1091⟩,
  ⟨[13,10,9,9,9],0x1,0x0,1092⟩,
  ⟨[13,10,10,8,8],0x1,0x0,1093⟩,
  ⟨[13,10,10,9,8],0x1,0x0,1094⟩,
  ⟨[13,10,10,9,9],0x1,0x0,1095⟩,
  ⟨[13,10,10,10,7],0x1,0x0,1096⟩,
  ⟨[13,10,10,10,8],0x1,0x0,1097⟩,
  ⟨[13,11,8,8,8],0x1,0x0,1100⟩,
  ⟨[13,11,9,8,8],0x1,0x0,1101⟩]
def gateData139 : Array RowGate := #[
  ⟨[13,11,9,9,8],0x1,0x0,1102⟩,
  ⟨[13,11,9,9,9],0x1,0x0,1103⟩,
  ⟨[13,11,10,8,8],0x1,0x0,1104⟩,
  ⟨[13,11,10,9,8],0x1,0x0,1105⟩,
  ⟨[13,11,10,10,7],0x1,0x0,1107⟩,
  ⟨[13,11,11,8,8],0x1,0x0,1111⟩,
  ⟨[13,12,8,8,8],0x1,0x0,1124⟩,
  ⟨[13,12,9,8,8],0x1,0x0,1125⟩,
  ⟨[13,12,9,9,8],0x1,0x0,1126⟩,
  ⟨[13,12,10,8,8],0x1,0x0,1128⟩,
  ⟨[13,13,8,8,8],0x1,0x0,1168⟩,
  ⟨[13,13,9,8,8],0x1,0x0,1169⟩,
  ⟨[13,13,13,13,12],0x1,0x0,1239⟩,
  ⟨[14,8,8,8,8],0x1,0x0,1084⟩,
  ⟨[14,9,8,8,8],0x1,0x0,1085⟩,
  ⟨[14,9,9,8,8],0x1,0x0,1086⟩]
def gateData140 : Array RowGate := #[
  ⟨[14,9,9,9,8],0x1,0x0,1087⟩,
  ⟨[14,9,9,9,9],0x1,0x0,1088⟩,
  ⟨[14,10,8,8,8],0x1,0x0,1089⟩,
  ⟨[14,10,9,8,8],0x1,0x0,1090⟩,
  ⟨[14,10,9,9,8],0x1,0x0,1091⟩,
  ⟨[14,10,10,8,8],0x1,0x0,1093⟩,
  ⟨[14,11,8,8,8],0x1,0x0,1100⟩,
  ⟨[14,11,9,8,8],0x1,0x0,1101⟩,
  ⟨[14,12,8,8,8],0x1,0x0,1124⟩,
  ⟨[14,13,13,12,12],0x1,0x0,1231⟩,
  ⟨[14,13,13,13,11],0x1,0x0,1238⟩,
  ⟨[14,14,12,12,12],0x1,0x0,1283⟩,
  ⟨[14,14,13,12,11],0x1,0x0,1302⟩,
  ⟨[14,14,13,13,10],0x1,0x0,1308⟩,
  ⟨[14,14,14,11,11],0x1,0x0,1321⟩,
  ⟨[14,14,14,12,10],0x1,0x0,1326⟩]
def gateData141 : Array RowGate := #[
  ⟨[14,14,14,13,9],0x1,0x0,1331⟩,
  ⟨[14,14,14,14,8],0x1,0x0,1335⟩,
  ⟨[15,8,8,8,8],0x1,0x0,1084⟩,
  ⟨[15,9,8,8,8],0x1,0x0,1085⟩,
  ⟨[15,9,9,8,8],0x1,0x0,1086⟩,
  ⟨[15,10,8,8,8],0x1,0x0,1089⟩,
  ⟨[15,13,12,12,12],0x1,0x0,1211⟩,
  ⟨[15,13,13,12,11],0x1,0x0,1230⟩,
  ⟨[15,13,13,13,10],0x1,0x0,1237⟩,
  ⟨[15,14,12,12,11],0x1,0x0,1282⟩,
  ⟨[15,14,13,11,11],0x1,0x0,1296⟩,
  ⟨[15,14,13,12,10],0x1,0x0,1301⟩,
  ⟨[15,14,13,13,9],0x1,0x0,1307⟩,
  ⟨[15,14,14,11,10],0x1,0x0,1320⟩,
  ⟨[15,14,14,12,9],0x1,0x0,1325⟩,
  ⟨[15,14,14,13,8],0x1,0x0,1330⟩]
def gateData142 : Array RowGate := #[
  ⟨[15,14,14,14,7],0x1,0x0,1334⟩,
  ⟨[15,15,12,11,11],0x1,0x0,1372⟩,
  ⟨[15,15,12,12,10],0x1,0x0,1377⟩,
  ⟨[15,15,13,11,10],0x1,0x0,1389⟩,
  ⟨[15,15,13,12,9],0x1,0x0,1393⟩,
  ⟨[15,15,13,13,8],0x1,0x0,1397⟩,
  ⟨[15,15,14,10,10],0x1,0x0,1404⟩,
  ⟨[15,15,14,11,9],0x1,0x0,1408⟩,
  ⟨[15,15,14,12,8],0x1,0x0,1411⟩,
  ⟨[15,15,14,13,7],0x1,0x0,1414⟩,
  ⟨[15,15,14,14,6],0x1,0x0,1416⟩,
  ⟨[15,15,15,10,9],0x1,0x0,1422⟩,
  ⟨[15,15,15,11,8],0x1,0x0,1425⟩,
  ⟨[15,15,15,12,7],0x1,0x0,1427⟩,
  ⟨[15,15,15,13,6],0x1,0x0,1429⟩,
  ⟨[15,15,15,14,5],0x1,0x0,1430⟩]
def gateData143 : Array RowGate := #[
  ⟨[16,8,8,8,8],0x1,0x0,1084⟩,
  ⟨[16,12,12,12,12],0x1,0x0,1167⟩,
  ⟨[16,13,12,12,11],0x1,0x0,1210⟩,
  ⟨[16,13,13,11,11],0x1,0x0,1224⟩,
  ⟨[16,13,13,12,10],0x1,0x0,1229⟩,
  ⟨[16,13,13,13,9],0x1,0x0,1236⟩,
  ⟨[16,14,12,11,11],0x1,0x0,1276⟩,
  ⟨[16,14,12,12,10],0x1,0x0,1281⟩,
  ⟨[16,14,13,11,10],0x1,0x0,1295⟩,
  ⟨[16,14,13,12,9],0x1,0x0,1300⟩,
  ⟨[16,14,13,13,8],0x1,0x0,1306⟩,
  ⟨[16,14,14,10,10],0x1,0x0,1315⟩,
  ⟨[16,14,14,11,9],0x1,0x0,1319⟩,
  ⟨[16,14,14,12,8],0x1,0x0,1324⟩,
  ⟨[16,14,14,13,7],0x1,0x0,1329⟩,
  ⟨[16,14,14,14,6],0x1,0x0,1333⟩]
def gateData144 : Array RowGate := #[
  ⟨[16,15,11,11,11],0x1,0x0,1359⟩,
  ⟨[16,15,12,11,10],0x1,0x0,1371⟩,
  ⟨[16,15,12,12,9],0x1,0x0,1376⟩,
  ⟨[16,15,13,10,10],0x1,0x0,1384⟩,
  ⟨[16,15,13,11,9],0x1,0x0,1388⟩,
  ⟨[16,15,13,12,8],0x1,0x0,1392⟩,
  ⟨[16,15,13,13,7],0x1,0x0,1396⟩,
  ⟨[16,15,14,10,9],0x1,0x0,1403⟩,
  ⟨[16,15,14,11,8],0x1,0x0,1407⟩,
  ⟨[16,15,14,12,7],0x1,0x0,1410⟩,
  ⟨[16,15,14,13,6],0x1,0x0,1413⟩,
  ⟨[16,15,14,14,5],0x1,0x0,1415⟩,
  ⟨[16,15,15,9,9],0x1,0x0,1419⟩,
  ⟨[16,15,15,10,8],0x1,0x0,1421⟩,
  ⟨[16,15,15,11,7],0x1,0x0,1424⟩,
  ⟨[16,15,15,12,6],0x1,0x0,1426⟩]
def gateData145 : Array RowGate := #[
  ⟨[16,15,15,13,5],0x1,0x0,1428⟩,
  ⟨[16,16,11,11,10],0x1,0x0,1453⟩,
  ⟨[16,16,12,10,10],0x1,0x0,1460⟩,
  ⟨[16,16,12,11,9],0x1,0x0,1464⟩,
  ⟨[16,16,12,12,8],0x1,0x0,1467⟩,
  ⟨[16,16,13,10,9],0x1,0x0,1473⟩,
  ⟨[16,16,13,11,8],0x1,0x0,1476⟩,
  ⟨[16,16,13,12,7],0x1,0x0,1478⟩,
  ⟨[16,16,13,13,6],0x1,0x0,1480⟩,
  ⟨[16,16,14,9,9],0x1,0x0,1483⟩,
  ⟨[16,16,14,10,8],0x1,0x0,1485⟩,
  ⟨[16,16,14,11,7],0x1,0x0,1487⟩,
  ⟨[16,16,14,12,6],0x1,0x0,1488⟩,
  ⟨[16,16,14,13,5],0x1,0x0,1489⟩,
  ⟨[16,16,15,9,8],0x1,0x0,1491⟩,
  ⟨[16,16,15,10,7],0x1,0x0,1492⟩]
def gateData146 : Array RowGate := #[
  ⟨[16,16,15,11,6],0x1,0x0,1493⟩,
  ⟨[16,16,16,8,8],0x1,0x0,1494⟩,
  ⟨[17,12,12,12,11],0x1,0x0,1166⟩,
  ⟨[17,13,12,11,11],0x1,0x0,1204⟩,
  ⟨[17,13,12,12,10],0x1,0x0,1209⟩,
  ⟨[17,13,13,11,10],0x1,0x0,1223⟩,
  ⟨[17,13,13,12,9],0x1,0x0,1228⟩,
  ⟨[17,13,13,13,8],0x1,0x0,1235⟩,
  ⟨[17,14,11,11,11],0x1,0x0,1263⟩,
  ⟨[17,14,12,11,10],0x1,0x0,1275⟩,
  ⟨[17,14,12,12,9],0x1,0x0,1280⟩,
  ⟨[17,14,13,10,10],0x1,0x0,1290⟩,
  ⟨[17,14,13,11,9],0x1,0x0,1294⟩,
  ⟨[17,14,13,12,8],0x1,0x0,1299⟩,
  ⟨[17,14,13,13,7],0x1,0x0,1305⟩,
  ⟨[17,14,14,10,9],0x1,0x0,1314⟩]
def gateData147 : Array RowGate := #[
  ⟨[17,14,14,11,8],0x1,0x0,1318⟩,
  ⟨[17,14,14,12,7],0x1,0x0,1323⟩,
  ⟨[17,14,14,13,6],0x1,0x0,1328⟩,
  ⟨[17,14,14,14,5],0x1,0x0,1332⟩,
  ⟨[17,15,11,11,10],0x1,0x0,1358⟩,
  ⟨[17,15,12,10,10],0x1,0x0,1366⟩,
  ⟨[17,15,12,11,9],0x1,0x0,1370⟩,
  ⟨[17,15,12,12,8],0x1,0x0,1375⟩,
  ⟨[17,15,13,10,9],0x1,0x0,1383⟩,
  ⟨[17,15,13,11,8],0x1,0x0,1387⟩,
  ⟨[17,15,13,12,7],0x1,0x0,1391⟩,
  ⟨[17,15,13,13,6],0x1,0x0,1395⟩,
  ⟨[17,15,14,9,9],0x1,0x0,1400⟩,
  ⟨[17,15,14,10,8],0x1,0x0,1402⟩,
  ⟨[17,15,14,11,7],0x1,0x0,1406⟩,
  ⟨[17,15,14,12,6],0x1,0x0,1409⟩]
def gateData148 : Array RowGate := #[
  ⟨[17,15,14,13,5],0x1,0x0,1412⟩,
  ⟨[17,15,15,9,8],0x1,0x0,1418⟩,
  ⟨[17,15,15,10,7],0x1,0x0,1420⟩,
  ⟨[17,15,15,11,6],0x1,0x0,1423⟩,
  ⟨[17,16,11,10,10],0x1,0x0,1448⟩,
  ⟨[17,16,11,11,9],0x1,0x0,1452⟩,
  ⟨[17,16,12,10,9],0x1,0x0,1459⟩,
  ⟨[17,16,12,11,8],0x1,0x0,1463⟩,
  ⟨[17,16,12,12,7],0x1,0x0,1466⟩,
  ⟨[17,16,13,9,9],0x1,0x0,1470⟩,
  ⟨[17,16,13,10,8],0x1,0x0,1472⟩,
  ⟨[17,16,13,11,7],0x1,0x0,1475⟩,
  ⟨[17,16,13,12,6],0x1,0x0,1477⟩,
  ⟨[17,16,13,13,5],0x1,0x0,1479⟩,
  ⟨[17,16,14,9,8],0x1,0x0,1482⟩,
  ⟨[17,16,14,10,7],0x1,0x0,1484⟩]
def gateData149 : Array RowGate := #[
  ⟨[17,16,14,11,6],0x1,0x0,1486⟩,
  ⟨[17,16,15,8,8],0x1,0x0,1490⟩,
  ⟨[17,17,10,10,10],0x1,0x0,1506⟩,
  ⟨[17,17,11,10,9],0x1,0x0,1512⟩,
  ⟨[17,17,11,11,8],0x1,0x0,1515⟩,
  ⟨[17,17,12,9,9],0x1,0x0,1518⟩,
  ⟨[17,17,12,10,8],0x1,0x0,1520⟩,
  ⟨[17,17,12,11,7],0x1,0x0,1522⟩,
  ⟨[17,17,12,12,6],0x1,0x0,1523⟩,
  ⟨[17,17,13,9,8],0x1,0x0,1525⟩,
  ⟨[17,17,13,10,7],0x1,0x0,1526⟩,
  ⟨[17,17,13,11,6],0x1,0x0,1527⟩,
  ⟨[17,17,14,8,8],0x1,0x0,1528⟩,
  ⟨[18,12,12,11,11],0x1,0x0,1160⟩,
  ⟨[18,12,12,12,10],0x1,0x0,1165⟩,
  ⟨[18,13,11,11,11],0x1,0x0,1191⟩]
def gateData150 : Array RowGate := #[
  ⟨[18,13,12,11,10],0x1,0x0,1203⟩,
  ⟨[18,13,12,12,9],0x1,0x0,1208⟩,
  ⟨[18,13,13,10,10],0x1,0x0,1218⟩,
  ⟨[18,13,13,11,9],0x1,0x0,1222⟩,
  ⟨[18,13,13,12,8],0x1,0x0,1227⟩,
  ⟨[18,13,13,13,7],0x1,0x0,1234⟩,
  ⟨[18,14,11,11,10],0x1,0x0,1262⟩,
  ⟨[18,14,12,10,10],0x1,0x0,1270⟩,
  ⟨[18,14,12,11,9],0x1,0x0,1274⟩,
  ⟨[18,14,12,12,8],0x1,0x0,1279⟩,
  ⟨[18,14,13,10,9],0x1,0x0,1289⟩,
  ⟨[18,14,13,11,8],0x1,0x0,1293⟩,
  ⟨[18,14,13,12,7],0x1,0x0,1298⟩,
  ⟨[18,14,13,13,6],0x1,0x0,1304⟩,
  ⟨[18,14,14,9,9],0x1,0x0,1311⟩,
  ⟨[18,14,14,10,8],0x1,0x0,1313⟩]
def gateData151 : Array RowGate := #[
  ⟨[18,14,14,11,7],0x1,0x0,1317⟩,
  ⟨[18,14,14,12,6],0x1,0x0,1322⟩,
  ⟨[18,14,14,13,5],0x1,0x0,1327⟩,
  ⟨[18,15,11,10,10],0x1,0x0,1353⟩,
  ⟨[18,15,11,11,9],0x1,0x0,1357⟩,
  ⟨[18,15,12,10,9],0x1,0x0,1365⟩,
  ⟨[18,15,12,11,8],0x1,0x0,1369⟩,
  ⟨[18,15,12,12,7],0x1,0x0,1374⟩,
  ⟨[18,15,13,9,9],0x1,0x0,1380⟩,
  ⟨[18,15,13,10,8],0x1,0x0,1382⟩,
  ⟨[18,15,13,11,7],0x1,0x0,1386⟩,
  ⟨[18,15,13,12,6],0x1,0x0,1390⟩,
  ⟨[18,15,13,13,5],0x1,0x0,1394⟩,
  ⟨[18,15,14,9,8],0x1,0x0,1399⟩,
  ⟨[18,15,14,10,7],0x1,0x0,1401⟩,
  ⟨[18,15,14,11,6],0x1,0x0,1405⟩]
def gateData152 : Array RowGate := #[
  ⟨[18,15,15,8,8],0x1,0x0,1417⟩,
  ⟨[18,16,10,10,10],0x1,0x0,1441⟩,
  ⟨[18,16,11,10,9],0x1,0x0,1447⟩,
  ⟨[18,16,11,11,8],0x1,0x0,1451⟩,
  ⟨[18,16,12,9,9],0x1,0x0,1456⟩,
  ⟨[18,16,12,10,8],0x1,0x0,1458⟩,
  ⟨[18,16,12,11,7],0x1,0x0,1462⟩,
  ⟨[18,16,12,12,6],0x1,0x0,1465⟩,
  ⟨[18,16,13,9,8],0x1,0x0,1469⟩,
  ⟨[18,16,13,10,7],0x1,0x0,1471⟩,
  ⟨[18,16,13,11,6],0x1,0x0,1474⟩,
  ⟨[18,16,14,8,8],0x1,0x0,1481⟩,
  ⟨[18,17,10,10,9],0x1,0x0,1505⟩,
  ⟨[18,17,11,9,9],0x1,0x0,1509⟩,
  ⟨[18,17,11,10,8],0x1,0x0,1511⟩,
  ⟨[18,17,11,11,7],0x1,0x0,1514⟩]
def gateData153 : Array RowGate := #[
  ⟨[18,17,12,9,8],0x1,0x0,1517⟩,
  ⟨[18,17,12,10,7],0x1,0x0,1519⟩,
  ⟨[18,17,12,11,6],0x1,0x0,1521⟩,
  ⟨[18,17,13,8,8],0x1,0x0,1524⟩,
  ⟨[18,18,10,9,9],0x1,0x0,1539⟩,
  ⟨[18,18,10,10,8],0x1,0x0,1541⟩,
  ⟨[18,18,11,9,8],0x1,0x0,1543⟩,
  ⟨[18,18,11,10,7],0x1,0x0,1544⟩,
  ⟨[18,18,11,11,6],0x1,0x0,1545⟩,
  ⟨[18,18,12,8,8],0x1,0x0,1546⟩,
  ⟨[19,12,11,11,11],0x1,0x0,1147⟩,
  ⟨[19,12,12,11,10],0x1,0x0,1159⟩,
  ⟨[19,12,12,12,9],0x1,0x0,1164⟩,
  ⟨[19,13,11,11,10],0x1,0x0,1190⟩,
  ⟨[19,13,12,10,10],0x1,0x0,1198⟩,
  ⟨[19,13,12,11,9],0x1,0x0,1202⟩]
def gateData154 : Array RowGate := #[
  ⟨[19,13,12,12,8],0x1,0x0,1207⟩,
  ⟨[19,13,13,10,9],0x1,0x0,1217⟩,
  ⟨[19,13,13,11,8],0x1,0x0,1221⟩,
  ⟨[19,13,13,12,7],0x1,0x0,1226⟩,
  ⟨[19,13,13,13,6],0x1,0x0,1233⟩,
  ⟨[19,14,11,10,10],0x1,0x0,1257⟩,
  ⟨[19,14,11,11,9],0x1,0x0,1261⟩,
  ⟨[19,14,12,10,9],0x1,0x0,1269⟩,
  ⟨[19,14,12,11,8],0x1,0x0,1273⟩,
  ⟨[19,14,12,12,7],0x1,0x0,1278⟩,
  ⟨[19,14,13,9,9],0x1,0x0,1286⟩,
  ⟨[19,14,13,10,8],0x1,0x0,1288⟩,
  ⟨[19,14,13,11,7],0x1,0x0,1292⟩,
  ⟨[19,14,13,12,6],0x1,0x0,1297⟩,
  ⟨[19,14,13,13,5],0x1,0x0,1303⟩,
  ⟨[19,14,14,9,8],0x1,0x0,1310⟩]
def gateData155 : Array RowGate := #[
  ⟨[19,14,14,10,7],0x1,0x0,1312⟩,
  ⟨[19,14,14,11,6],0x1,0x0,1316⟩,
  ⟨[19,15,10,10,10],0x1,0x0,1346⟩,
  ⟨[19,15,11,10,9],0x1,0x0,1352⟩,
  ⟨[19,15,11,11,8],0x1,0x0,1356⟩,
  ⟨[19,15,12,9,9],0x1,0x0,1362⟩,
  ⟨[19,15,12,10,8],0x1,0x0,1364⟩,
  ⟨[19,15,12,11,7],0x1,0x0,1368⟩,
  ⟨[19,15,12,12,6],0x1,0x0,1373⟩,
  ⟨[19,15,13,9,8],0x1,0x0,1379⟩,
  ⟨[19,15,13,10,7],0x1,0x0,1381⟩,
  ⟨[19,15,13,11,6],0x1,0x0,1385⟩,
  ⟨[19,15,14,8,8],0x1,0x0,1398⟩,
  ⟨[19,16,10,10,9],0x1,0x0,1440⟩,
  ⟨[19,16,11,9,9],0x1,0x0,1444⟩,
  ⟨[19,16,11,10,8],0x1,0x0,1446⟩]
def gateData156 : Array RowGate := #[
  ⟨[19,16,11,11,7],0x1,0x0,1450⟩,
  ⟨[19,16,12,9,8],0x1,0x0,1455⟩,
  ⟨[19,16,12,10,7],0x1,0x0,1457⟩,
  ⟨[19,16,12,11,6],0x1,0x0,1461⟩,
  ⟨[19,16,13,8,8],0x1,0x0,1468⟩,
  ⟨[19,17,10,9,9],0x1,0x0,1502⟩,
  ⟨[19,17,10,10,8],0x1,0x0,1504⟩,
  ⟨[19,17,11,9,8],0x1,0x0,1508⟩,
  ⟨[19,17,11,10,7],0x1,0x0,1510⟩,
  ⟨[19,17,11,11,6],0x1,0x0,1513⟩,
  ⟨[19,17,12,8,8],0x1,0x0,1516⟩,
  ⟨[19,18,9,9,9],0x1,0x0,1536⟩,
  ⟨[19,18,10,9,8],0x1,0x0,1538⟩,
  ⟨[19,18,10,10,7],0x1,0x0,1540⟩,
  ⟨[19,18,11,8,8],0x1,0x0,1542⟩,
  ⟨[19,19,9,9,8],0x1,0x0,1559⟩]
def gateData157 : Array RowGate := #[
  ⟨[19,19,10,8,8],0x1,0x0,1560⟩,
  ⟨[20,11,11,11,11],0x1,0x0,1123⟩,
  ⟨[20,12,11,11,10],0x1,0x0,1146⟩,
  ⟨[20,12,12,10,10],0x1,0x0,1154⟩,
  ⟨[20,12,12,11,9],0x1,0x0,1158⟩,
  ⟨[20,12,12,12,8],0x1,0x0,1163⟩,
  ⟨[20,13,11,10,10],0x1,0x0,1185⟩,
  ⟨[20,13,11,11,9],0x1,0x0,1189⟩,
  ⟨[20,13,12,10,9],0x1,0x0,1197⟩,
  ⟨[20,13,12,11,8],0x1,0x0,1201⟩,
  ⟨[20,13,12,12,7],0x1,0x0,1206⟩,
  ⟨[20,13,13,9,9],0x1,0x0,1214⟩,
  ⟨[20,13,13,10,8],0x1,0x0,1216⟩,
  ⟨[20,13,13,11,7],0x1,0x0,1220⟩,
  ⟨[20,13,13,12,6],0x1,0x0,1225⟩,
  ⟨[20,13,13,13,5],0x1,0x0,1232⟩]
def gateData158 : Array RowGate := #[
  ⟨[20,14,10,10,10],0x1,0x0,1250⟩,
  ⟨[20,14,11,10,9],0x1,0x0,1256⟩,
  ⟨[20,14,11,11,8],0x1,0x0,1260⟩,
  ⟨[20,14,12,9,9],0x1,0x0,1266⟩,
  ⟨[20,14,12,10,8],0x1,0x0,1268⟩,
  ⟨[20,14,12,11,7],0x1,0x0,1272⟩,
  ⟨[20,14,12,12,6],0x1,0x0,1277⟩,
  ⟨[20,14,13,9,8],0x1,0x0,1285⟩,
  ⟨[20,14,13,10,7],0x1,0x0,1287⟩,
  ⟨[20,14,13,11,6],0x1,0x0,1291⟩,
  ⟨[20,14,14,8,8],0x1,0x0,1309⟩,
  ⟨[20,15,10,10,9],0x1,0x0,1345⟩,
  ⟨[20,15,11,9,9],0x1,0x0,1349⟩,
  ⟨[20,15,11,10,8],0x1,0x0,1351⟩,
  ⟨[20,15,11,11,7],0x1,0x0,1355⟩,
  ⟨[20,15,12,9,8],0x1,0x0,1361⟩]
def gateData159 : Array RowGate := #[
  ⟨[20,15,12,10,7],0x1,0x0,1363⟩,
  ⟨[20,15,12,11,6],0x1,0x0,1367⟩,
  ⟨[20,15,13,8,8],0x1,0x0,1378⟩,
  ⟨[20,16,10,9,9],0x1,0x0,1437⟩,
  ⟨[20,16,10,10,8],0x1,0x0,1439⟩,
  ⟨[20,16,11,9,8],0x1,0x0,1443⟩,
  ⟨[20,16,11,10,7],0x1,0x0,1445⟩,
  ⟨[20,16,11,11,6],0x1,0x0,1449⟩,
  ⟨[20,16,12,8,8],0x1,0x0,1454⟩,
  ⟨[20,17,9,9,9],0x1,0x0,1499⟩,
  ⟨[20,17,10,9,8],0x1,0x0,1501⟩,
  ⟨[20,17,10,10,7],0x1,0x0,1503⟩,
  ⟨[20,17,11,8,8],0x1,0x0,1507⟩,
  ⟨[20,18,9,9,8],0x1,0x0,1535⟩,
  ⟨[20,18,10,8,8],0x1,0x0,1537⟩,
  ⟨[20,19,9,8,8],0x1,0x0,1558⟩]
def gateData160 : Array RowGate := #[
  ⟨[20,20,8,8,8],0x1,0x0,1580⟩,
  ⟨[21,11,11,11,10],0x1,0x0,1122⟩,
  ⟨[21,12,11,10,10],0x1,0x0,1141⟩,
  ⟨[21,12,11,11,9],0x1,0x0,1145⟩,
  ⟨[21,12,12,10,9],0x1,0x0,1153⟩,
  ⟨[21,12,12,11,8],0x1,0x0,1157⟩,
  ⟨[21,12,12,12,7],0x1,0x0,1162⟩,
  ⟨[21,13,10,10,10],0x1,0x0,1178⟩,
  ⟨[21,13,11,10,9],0x1,0x0,1184⟩,
  ⟨[21,13,11,11,8],0x1,0x0,1188⟩,
  ⟨[21,13,12,9,9],0x1,0x0,1194⟩,
  ⟨[21,13,12,10,8],0x1,0x0,1196⟩,
  ⟨[21,13,12,11,7],0x1,0x0,1200⟩,
  ⟨[21,13,12,12,6],0x1,0x0,1205⟩,
  ⟨[21,13,13,9,8],0x1,0x0,1213⟩,
  ⟨[21,13,13,10,7],0x1,0x0,1215⟩]
def gateData161 : Array RowGate := #[
  ⟨[21,13,13,11,6],0x1,0x0,1219⟩,
  ⟨[21,14,10,10,9],0x1,0x0,1249⟩,
  ⟨[21,14,11,9,9],0x1,0x0,1253⟩,
  ⟨[21,14,11,10,8],0x1,0x0,1255⟩,
  ⟨[21,14,11,11,7],0x1,0x0,1259⟩,
  ⟨[21,14,12,9,8],0x1,0x0,1265⟩,
  ⟨[21,14,12,10,7],0x1,0x0,1267⟩,
  ⟨[21,14,12,11,6],0x1,0x0,1271⟩,
  ⟨[21,14,13,8,8],0x1,0x0,1284⟩,
  ⟨[21,15,10,9,9],0x1,0x0,1342⟩,
  ⟨[21,15,10,10,8],0x1,0x0,1344⟩,
  ⟨[21,15,11,9,8],0x1,0x0,1348⟩,
  ⟨[21,15,11,10,7],0x1,0x0,1350⟩,
  ⟨[21,15,11,11,6],0x1,0x0,1354⟩,
  ⟨[21,15,12,8,8],0x1,0x0,1360⟩,
  ⟨[21,16,9,9,9],0x1,0x0,1434⟩]
def gateData162 : Array RowGate := #[
  ⟨[21,16,10,9,8],0x1,0x0,1436⟩,
  ⟨[21,16,10,10,7],0x1,0x0,1438⟩,
  ⟨[21,16,11,8,8],0x1,0x0,1442⟩,
  ⟨[21,17,9,9,8],0x1,0x0,1498⟩,
  ⟨[21,17,10,8,8],0x1,0x0,1500⟩,
  ⟨[21,18,9,8,8],0x1,0x0,1534⟩,
  ⟨[21,19,8,8,8],0x1,0x0,1557⟩,
  ⟨[22,11,11,10,10],0x1,0x0,1117⟩,
  ⟨[22,11,11,11,9],0x1,0x0,1121⟩,
  ⟨[22,12,10,10,10],0x1,0x0,1134⟩,
  ⟨[22,12,11,10,9],0x1,0x0,1140⟩,
  ⟨[22,12,11,11,8],0x1,0x0,1144⟩,
  ⟨[22,12,12,9,9],0x1,0x0,1150⟩,
  ⟨[22,12,12,10,8],0x1,0x0,1152⟩,
  ⟨[22,12,12,11,7],0x1,0x0,1156⟩,
  ⟨[22,12,12,12,6],0x1,0x0,1161⟩]
def gateData163 : Array RowGate := #[
  ⟨[22,13,10,10,9],0x1,0x0,1177⟩,
  ⟨[22,13,11,9,9],0x1,0x0,1181⟩,
  ⟨[22,13,11,10,8],0x1,0x0,1183⟩,
  ⟨[22,13,11,11,7],0x1,0x0,1187⟩,
  ⟨[22,13,12,9,8],0x1,0x0,1193⟩,
  ⟨[22,13,12,10,7],0x1,0x0,1195⟩,
  ⟨[22,13,12,11,6],0x1,0x0,1199⟩,
  ⟨[22,13,13,8,8],0x1,0x0,1212⟩,
  ⟨[22,14,10,9,9],0x1,0x0,1246⟩,
  ⟨[22,14,10,10,8],0x1,0x0,1248⟩,
  ⟨[22,14,11,9,8],0x1,0x0,1252⟩,
  ⟨[22,14,11,10,7],0x1,0x0,1254⟩,
  ⟨[22,14,11,11,6],0x1,0x0,1258⟩,
  ⟨[22,14,12,8,8],0x1,0x0,1264⟩,
  ⟨[22,15,9,9,9],0x1,0x0,1339⟩,
  ⟨[22,15,10,9,8],0x1,0x0,1341⟩]
def gateData164 : Array RowGate := #[
  ⟨[22,15,10,10,7],0x1,0x0,1343⟩,
  ⟨[22,15,11,8,8],0x1,0x0,1347⟩,
  ⟨[22,16,9,9,8],0x1,0x0,1433⟩,
  ⟨[22,16,10,8,8],0x1,0x0,1435⟩,
  ⟨[22,17,9,8,8],0x1,0x0,1497⟩,
  ⟨[22,18,8,8,8],0x1,0x0,1533⟩,
  ⟨[23,11,10,10,10],0x1,0x0,1110⟩,
  ⟨[23,11,11,10,9],0x1,0x0,1116⟩,
  ⟨[23,11,11,11,8],0x1,0x0,1120⟩,
  ⟨[23,12,10,10,9],0x1,0x0,1133⟩,
  ⟨[23,12,11,9,9],0x1,0x0,1137⟩,
  ⟨[23,12,11,10,8],0x1,0x0,1139⟩,
  ⟨[23,12,11,11,7],0x1,0x0,1143⟩,
  ⟨[23,12,12,9,8],0x1,0x0,1149⟩,
  ⟨[23,12,12,10,7],0x1,0x0,1151⟩,
  ⟨[23,12,12,11,6],0x1,0x0,1155⟩]
def gateData165 : Array RowGate := #[
  ⟨[23,13,10,9,9],0x1,0x0,1174⟩,
  ⟨[23,13,10,10,8],0x1,0x0,1176⟩,
  ⟨[23,13,11,9,8],0x1,0x0,1180⟩,
  ⟨[23,13,11,10,7],0x1,0x0,1182⟩,
  ⟨[23,13,11,11,6],0x1,0x0,1186⟩,
  ⟨[23,13,12,8,8],0x1,0x0,1192⟩,
  ⟨[23,14,9,9,9],0x1,0x0,1243⟩,
  ⟨[23,14,10,9,8],0x1,0x0,1245⟩,
  ⟨[23,14,10,10,7],0x1,0x0,1247⟩,
  ⟨[23,14,11,8,8],0x1,0x0,1251⟩,
  ⟨[23,15,9,9,8],0x1,0x0,1338⟩,
  ⟨[23,15,10,8,8],0x1,0x0,1340⟩,
  ⟨[23,16,9,8,8],0x1,0x0,1432⟩,
  ⟨[23,17,8,8,8],0x1,0x0,1496⟩,
  ⟨[24,10,10,10,10],0x1,0x0,1099⟩,
  ⟨[24,11,10,10,9],0x1,0x0,1109⟩]
def gateData166 : Array RowGate := #[
  ⟨[24,11,11,9,9],0x1,0x0,1113⟩,
  ⟨[24,11,11,10,8],0x1,0x0,1115⟩,
  ⟨[24,11,11,11,7],0x1,0x0,1119⟩,
  ⟨[24,12,10,9,9],0x1,0x0,1130⟩,
  ⟨[24,12,10,10,8],0x1,0x0,1132⟩,
  ⟨[24,12,11,9,8],0x1,0x0,1136⟩,
  ⟨[24,12,11,10,7],0x1,0x0,1138⟩,
  ⟨[24,12,11,11,6],0x1,0x0,1142⟩,
  ⟨[24,12,12,8,8],0x1,0x0,1148⟩,
  ⟨[24,13,9,9,9],0x1,0x0,1171⟩,
  ⟨[24,13,10,9,8],0x1,0x0,1173⟩,
  ⟨[24,13,10,10,7],0x1,0x0,1175⟩,
  ⟨[24,13,11,8,8],0x1,0x0,1179⟩,
  ⟨[24,14,9,9,8],0x1,0x0,1242⟩,
  ⟨[24,14,10,8,8],0x1,0x0,1244⟩,
  ⟨[24,15,9,8,8],0x1,0x0,1337⟩]
def gateData167 : Array RowGate := #[
  ⟨[24,16,8,8,8],0x1,0x0,1431⟩,
  ⟨[25,10,10,10,9],0x1,0x0,1098⟩,
  ⟨[25,11,10,9,9],0x1,0x0,1106⟩,
  ⟨[25,11,10,10,8],0x1,0x0,1108⟩,
  ⟨[25,11,11,9,8],0x1,0x0,1112⟩,
  ⟨[25,11,11,10,7],0x1,0x0,1114⟩,
  ⟨[25,11,11,11,6],0x1,0x0,1118⟩,
  ⟨[25,12,9,9,9],0x1,0x0,1127⟩,
  ⟨[25,12,10,9,8],0x1,0x0,1129⟩,
  ⟨[25,12,10,10,7],0x1,0x0,1131⟩,
  ⟨[25,12,11,8,8],0x1,0x0,1135⟩,
  ⟨[25,13,9,9,8],0x1,0x0,1170⟩,
  ⟨[25,13,10,8,8],0x1,0x0,1172⟩,
  ⟨[25,14,9,8,8],0x1,0x0,1241⟩,
  ⟨[25,15,8,8,8],0x1,0x0,1336⟩,
  ⟨[26,10,10,9,9],0x1,0x0,1095⟩]
def gateData168 : Array RowGate := #[
  ⟨[26,10,10,10,8],0x1,0x0,1097⟩,
  ⟨[26,11,9,9,9],0x1,0x0,1103⟩,
  ⟨[26,11,10,9,8],0x1,0x0,1105⟩,
  ⟨[26,11,10,10,7],0x1,0x0,1107⟩,
  ⟨[26,11,11,8,8],0x1,0x0,1111⟩,
  ⟨[26,12,9,9,8],0x1,0x0,1126⟩,
  ⟨[26,12,10,8,8],0x1,0x0,1128⟩,
  ⟨[26,13,9,8,8],0x1,0x0,1169⟩,
  ⟨[26,14,8,8,8],0x1,0x0,1240⟩,
  ⟨[27,10,9,9,9],0x1,0x0,1092⟩,
  ⟨[27,10,10,9,8],0x1,0x0,1094⟩,
  ⟨[27,10,10,10,7],0x1,0x0,1096⟩,
  ⟨[27,11,9,9,8],0x1,0x0,1102⟩,
  ⟨[27,11,10,8,8],0x1,0x0,1104⟩,
  ⟨[27,12,9,8,8],0x1,0x0,1125⟩,
  ⟨[27,13,8,8,8],0x1,0x0,1168⟩]
def gateData169 : Array RowGate := #[
  ⟨[28,9,9,9,9],0x1,0x0,1088⟩,
  ⟨[28,10,9,9,8],0x1,0x0,1091⟩,
  ⟨[28,10,10,8,8],0x1,0x0,1093⟩,
  ⟨[28,11,9,8,8],0x1,0x0,1101⟩,
  ⟨[28,12,8,8,8],0x1,0x0,1124⟩,
  ⟨[29,9,9,9,8],0x1,0x0,1087⟩,
  ⟨[29,10,9,8,8],0x1,0x0,1090⟩,
  ⟨[29,11,8,8,8],0x1,0x0,1100⟩,
  ⟨[30,9,9,8,8],0x1,0x0,1086⟩,
  ⟨[30,10,8,8,8],0x1,0x0,1089⟩,
  ⟨[31,9,8,8,8],0x1,0x0,1085⟩,
  ⟨[32,8,8,8,8],0x1,0x0,1084⟩,
  ⟨[8,8,8,8,8,8],0x2,0x0,2101⟩,
  ⟨[9,8,8,8,8,8],0x1,0x0,2101⟩,
  ⟨[9,9,8,8,8,8],0x1,0x0,2102⟩,
  ⟨[9,9,9,8,8,8],0x1,0x0,2103⟩]
def gateData170 : Array RowGate := #[
  ⟨[9,9,9,9,8,8],0x1,0x0,2104⟩,
  ⟨[9,9,9,9,9,8],0x1,0x0,2105⟩,
  ⟨[9,9,9,9,9,9],0x1,0x0,2106⟩,
  ⟨[10,8,8,8,8,8],0x1,0x0,2101⟩,
  ⟨[10,9,8,8,8,8],0x1,0x0,2102⟩,
  ⟨[10,9,9,8,8,8],0x1,0x0,2103⟩,
  ⟨[10,9,9,9,8,8],0x1,0x0,2104⟩,
  ⟨[10,9,9,9,9,8],0x1,0x0,2105⟩,
  ⟨[10,10,8,8,8,8],0x1,0x0,2107⟩,
  ⟨[10,10,9,8,8,8],0x1,0x0,2108⟩,
  ⟨[10,10,9,9,8,8],0x1,0x0,2109⟩,
  ⟨[10,10,10,8,8,8],0x1,0x0,2112⟩,
  ⟨[11,8,8,8,8,8],0x1,0x0,2101⟩,
  ⟨[11,9,8,8,8,8],0x1,0x0,2102⟩,
  ⟨[11,9,9,8,8,8],0x1,0x0,2103⟩,
  ⟨[11,10,8,8,8,8],0x1,0x0,2107⟩]
def gateData171 : Array RowGate := #[
  ⟨[11,11,11,11,10,10],0x1,0x0,2156⟩,
  ⟨[11,11,11,11,11,9],0x1,0x0,2160⟩,
  ⟨[12,8,8,8,8,8],0x1,0x0,2101⟩,
  ⟨[12,11,11,10,10,10],0x1,0x0,2149⟩,
  ⟨[12,11,11,11,10,9],0x1,0x0,2155⟩,
  ⟨[12,11,11,11,11,8],0x1,0x0,2159⟩,
  ⟨[12,12,10,10,10,10],0x1,0x0,2176⟩,
  ⟨[12,12,11,10,10,9],0x1,0x0,2186⟩,
  ⟨[12,12,11,11,9,9],0x1,0x0,2189⟩,
  ⟨[12,12,11,11,10,8],0x1,0x0,2191⟩,
  ⟨[12,12,11,11,11,7],0x1,0x0,2193⟩,
  ⟨[12,12,12,10,9,9],0x1,0x0,2200⟩,
  ⟨[12,12,12,10,10,8],0x1,0x0,2202⟩,
  ⟨[12,12,12,11,9,8],0x1,0x0,2204⟩,
  ⟨[12,12,12,11,10,7],0x1,0x0,2205⟩,
  ⟨[12,12,12,11,11,6],0x1,0x0,2206⟩]
def gateData172 : Array RowGate := #[
  ⟨[12,12,12,12,8,8],0x1,0x0,2207⟩,
  ⟨[13,11,10,10,10,10],0x1,0x0,2138⟩,
  ⟨[13,11,11,10,10,9],0x1,0x0,2148⟩,
  ⟨[13,11,11,11,9,9],0x1,0x0,2152⟩,
  ⟨[13,11,11,11,10,8],0x1,0x0,2154⟩,
  ⟨[13,11,11,11,11,7],0x1,0x0,2158⟩,
  ⟨[13,12,10,10,10,9],0x1,0x0,2175⟩,
  ⟨[13,12,11,10,9,9],0x1,0x0,2183⟩,
  ⟨[13,12,11,10,10,8],0x1,0x0,2185⟩,
  ⟨[13,12,11,11,9,8],0x1,0x0,2188⟩,
  ⟨[13,12,11,11,10,7],0x1,0x0,2190⟩,
  ⟨[13,12,11,11,11,6],0x1,0x0,2192⟩,
  ⟨[13,12,12,9,9,9],0x1,0x0,2197⟩,
  ⟨[13,12,12,10,9,8],0x1,0x0,2199⟩,
  ⟨[13,12,12,10,10,7],0x1,0x0,2201⟩,
  ⟨[13,12,12,11,8,8],0x1,0x0,2203⟩]
def gateData173 : Array RowGate := #[
  ⟨[13,13,10,10,9,9],0x1,0x0,2219⟩,
  ⟨[13,13,10,10,10,8],0x1,0x0,2221⟩,
  ⟨[13,13,11,9,9,9],0x1,0x0,2225⟩,
  ⟨[13,13,11,10,9,8],0x1,0x0,2227⟩,
  ⟨[13,13,11,10,10,7],0x1,0x0,2228⟩,
  ⟨[13,13,11,11,8,8],0x1,0x0,2229⟩,
  ⟨[13,13,12,9,9,8],0x1,0x0,2232⟩,
  ⟨[13,13,12,10,8,8],0x1,0x0,2233⟩,
  ⟨[13,13,13,9,8,8],0x1,0x0,2235⟩,
  ⟨[14,10,10,10,10,10],0x1,0x0,2122⟩,
  ⟨[14,11,10,10,10,9],0x1,0x0,2137⟩,
  ⟨[14,11,11,10,9,9],0x1,0x0,2145⟩,
  ⟨[14,11,11,10,10,8],0x1,0x0,2147⟩,
  ⟨[14,11,11,11,9,8],0x1,0x0,2151⟩,
  ⟨[14,11,11,11,10,7],0x1,0x0,2153⟩,
  ⟨[14,11,11,11,11,6],0x1,0x0,2157⟩]
def gateData174 : Array RowGate := #[
  ⟨[14,12,10,10,9,9],0x1,0x0,2172⟩,
  ⟨[14,12,10,10,10,8],0x1,0x0,2174⟩,
  ⟨[14,12,11,9,9,9],0x1,0x0,2180⟩,
  ⟨[14,12,11,10,9,8],0x1,0x0,2182⟩,
  ⟨[14,12,11,10,10,7],0x1,0x0,2184⟩,
  ⟨[14,12,11,11,8,8],0x1,0x0,2187⟩,
  ⟨[14,12,12,9,9,8],0x1,0x0,2196⟩,
  ⟨[14,12,12,10,8,8],0x1,0x0,2198⟩,
  ⟨[14,13,10,9,9,9],0x1,0x0,2216⟩,
  ⟨[14,13,10,10,9,8],0x1,0x0,2218⟩,
  ⟨[14,13,10,10,10,7],0x1,0x0,2220⟩,
  ⟨[14,13,11,9,9,8],0x1,0x0,2224⟩,
  ⟨[14,13,11,10,8,8],0x1,0x0,2226⟩,
  ⟨[14,13,12,9,8,8],0x1,0x0,2231⟩,
  ⟨[14,13,13,8,8,8],0x1,0x0,2234⟩,
  ⟨[14,14,9,9,9,9],0x1,0x0,2241⟩]
def gateData175 : Array RowGate := #[
  ⟨[14,14,10,9,9,8],0x1,0x0,2244⟩,
  ⟨[14,14,10,10,8,8],0x1,0x0,2245⟩,
  ⟨[14,14,11,9,8,8],0x1,0x0,2247⟩,
  ⟨[14,14,12,8,8,8],0x1,0x0,2248⟩,
  ⟨[15,10,10,10,10,9],0x1,0x0,2121⟩,
  ⟨[15,11,10,10,9,9],0x1,0x0,2134⟩,
  ⟨[15,11,10,10,10,8],0x1,0x0,2136⟩,
  ⟨[15,11,11,9,9,9],0x1,0x0,2142⟩,
  ⟨[15,11,11,10,9,8],0x1,0x0,2144⟩,
  ⟨[15,11,11,10,10,7],0x1,0x0,2146⟩,
  ⟨[15,11,11,11,8,8],0x1,0x0,2150⟩,
  ⟨[15,12,10,9,9,9],0x1,0x0,2169⟩,
  ⟨[15,12,10,10,9,8],0x1,0x0,2171⟩,
  ⟨[15,12,10,10,10,7],0x1,0x0,2173⟩,
  ⟨[15,12,11,9,9,8],0x1,0x0,2179⟩,
  ⟨[15,12,11,10,8,8],0x1,0x0,2181⟩]
def gateData176 : Array RowGate := #[
  ⟨[15,12,12,9,8,8],0x1,0x0,2195⟩,
  ⟨[15,13,9,9,9,9],0x1,0x0,2212⟩,
  ⟨[15,13,10,9,9,8],0x1,0x0,2215⟩,
  ⟨[15,13,10,10,8,8],0x1,0x0,2217⟩,
  ⟨[15,13,11,9,8,8],0x1,0x0,2223⟩,
  ⟨[15,13,12,8,8,8],0x1,0x0,2230⟩,
  ⟨[15,14,9,9,9,8],0x1,0x0,2240⟩,
  ⟨[15,14,10,9,8,8],0x1,0x0,2243⟩,
  ⟨[15,14,11,8,8,8],0x1,0x0,2246⟩,
  ⟨[15,15,9,9,8,8],0x1,0x0,2260⟩,
  ⟨[15,15,10,8,8,8],0x1,0x0,2261⟩,
  ⟨[16,10,10,10,9,9],0x1,0x0,2118⟩,
  ⟨[16,10,10,10,10,8],0x1,0x0,2120⟩,
  ⟨[16,11,10,9,9,9],0x1,0x0,2131⟩,
  ⟨[16,11,10,10,9,8],0x1,0x0,2133⟩,
  ⟨[16,11,10,10,10,7],0x1,0x0,2135⟩]
def gateData177 : Array RowGate := #[
  ⟨[16,11,11,9,9,8],0x1,0x0,2141⟩,
  ⟨[16,11,11,10,8,8],0x1,0x0,2143⟩,
  ⟨[16,12,9,9,9,9],0x1,0x0,2165⟩,
  ⟨[16,12,10,9,9,8],0x1,0x0,2168⟩,
  ⟨[16,12,10,10,8,8],0x1,0x0,2170⟩,
  ⟨[16,12,11,9,8,8],0x1,0x0,2178⟩,
  ⟨[16,12,12,8,8,8],0x1,0x0,2194⟩,
  ⟨[16,13,9,9,9,8],0x1,0x0,2211⟩,
  ⟨[16,13,10,9,8,8],0x1,0x0,2214⟩,
  ⟨[16,13,11,8,8,8],0x1,0x0,2222⟩,
  ⟨[16,14,9,9,8,8],0x1,0x0,2239⟩,
  ⟨[16,14,10,8,8,8],0x1,0x0,2242⟩,
  ⟨[16,15,9,8,8,8],0x1,0x0,2259⟩,
  ⟨[16,16,8,8,8,8],0x1,0x0,2288⟩,
  ⟨[17,10,10,9,9,9],0x1,0x0,2115⟩,
  ⟨[17,10,10,10,9,8],0x1,0x0,2117⟩]
def gateData178 : Array RowGate := #[
  ⟨[17,10,10,10,10,7],0x1,0x0,2119⟩,
  ⟨[17,11,9,9,9,9],0x1,0x0,2127⟩,
  ⟨[17,11,10,9,9,8],0x1,0x0,2130⟩,
  ⟨[17,11,10,10,8,8],0x1,0x0,2132⟩,
  ⟨[17,11,11,9,8,8],0x1,0x0,2140⟩,
  ⟨[17,12,9,9,9,8],0x1,0x0,2164⟩,
  ⟨[17,12,10,9,8,8],0x1,0x0,2167⟩,
  ⟨[17,12,11,8,8,8],0x1,0x0,2177⟩,
  ⟨[17,13,9,9,8,8],0x1,0x0,2210⟩,
  ⟨[17,13,10,8,8,8],0x1,0x0,2213⟩,
  ⟨[17,14,9,8,8,8],0x1,0x0,2238⟩,
  ⟨[17,15,8,8,8,8],0x1,0x0,2258⟩,
  ⟨[18,10,9,9,9,9],0x1,0x0,2111⟩,
  ⟨[18,10,10,9,9,8],0x1,0x0,2114⟩,
  ⟨[18,10,10,10,8,8],0x1,0x0,2116⟩,
  ⟨[18,11,9,9,9,8],0x1,0x0,2126⟩]
def gateData179 : Array RowGate := #[
  ⟨[18,11,10,9,8,8],0x1,0x0,2129⟩,
  ⟨[18,11,11,8,8,8],0x1,0x0,2139⟩,
  ⟨[18,12,9,9,8,8],0x1,0x0,2163⟩,
  ⟨[18,12,10,8,8,8],0x1,0x0,2166⟩,
  ⟨[18,13,9,8,8,8],0x1,0x0,2209⟩,
  ⟨[18,14,8,8,8,8],0x1,0x0,2237⟩,
  ⟨[19,9,9,9,9,9],0x1,0x0,2106⟩,
  ⟨[19,10,9,9,9,8],0x1,0x0,2110⟩,
  ⟨[19,10,10,9,8,8],0x1,0x0,2113⟩,
  ⟨[19,11,9,9,8,8],0x1,0x0,2125⟩,
  ⟨[19,11,10,8,8,8],0x1,0x0,2128⟩,
  ⟨[19,12,9,8,8,8],0x1,0x0,2162⟩,
  ⟨[19,13,8,8,8,8],0x1,0x0,2208⟩,
  ⟨[20,9,9,9,9,8],0x1,0x0,2105⟩,
  ⟨[20,10,9,9,8,8],0x1,0x0,2109⟩,
  ⟨[20,10,10,8,8,8],0x1,0x0,2112⟩]
def gateData180 : Array RowGate := #[
  ⟨[20,11,9,8,8,8],0x1,0x0,2124⟩,
  ⟨[20,12,8,8,8,8],0x1,0x0,2161⟩,
  ⟨[21,9,9,9,8,8],0x1,0x0,2104⟩,
  ⟨[21,10,9,8,8,8],0x1,0x0,2108⟩,
  ⟨[21,11,8,8,8,8],0x1,0x0,2123⟩,
  ⟨[22,9,9,8,8,8],0x1,0x0,2103⟩,
  ⟨[22,10,8,8,8,8],0x1,0x0,2107⟩,
  ⟨[23,9,8,8,8,8],0x1,0x0,2102⟩,
  ⟨[24,8,8,8,8,8],0x1,0x0,2101⟩,
  ⟨[8,8,8,8,8,8,8],0x1,0x0,2716⟩,
  ⟨[10,9,9,9,9,9,9],0x1,0x0,2722⟩,
  ⟨[10,10,9,9,9,9,8],0x1,0x0,2727⟩,
  ⟨[10,10,10,9,9,8,8],0x1,0x0,2730⟩,
  ⟨[10,10,10,10,8,8,8],0x1,0x0,2731⟩,
  ⟨[11,9,9,9,9,9,8],0x1,0x0,2721⟩,
  ⟨[11,10,9,9,9,8,8],0x1,0x0,2726⟩]
def gateData181 : Array RowGate := #[
  ⟨[11,10,10,9,8,8,8],0x1,0x0,2729⟩,
  ⟨[11,11,9,9,8,8,8],0x1,0x0,2734⟩,
  ⟨[11,11,10,8,8,8,8],0x1,0x0,2735⟩,
  ⟨[12,9,9,9,9,8,8],0x1,0x0,2720⟩,
  ⟨[12,10,9,9,8,8,8],0x1,0x0,2725⟩,
  ⟨[12,10,10,8,8,8,8],0x1,0x0,2728⟩,
  ⟨[12,11,9,8,8,8,8],0x1,0x0,2733⟩,
  ⟨[12,12,8,8,8,8,8],0x1,0x0,2738⟩,
  ⟨[13,9,9,9,8,8,8],0x1,0x0,2719⟩,
  ⟨[13,10,9,8,8,8,8],0x1,0x0,2724⟩,
  ⟨[13,11,8,8,8,8,8],0x1,0x0,2732⟩,
  ⟨[14,9,9,8,8,8,8],0x1,0x0,2718⟩,
  ⟨[14,10,8,8,8,8,8],0x1,0x0,2723⟩,
  ⟨[15,9,8,8,8,8,8],0x1,0x0,2717⟩,
  ⟨[16,8,8,8,8,8,8],0x1,0x0,2716⟩,
  ⟨[8,8,8,8,8,8,8,8],0x1,0x0,2889⟩]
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
  | 96 => gateData96[i%16]?.getD default
  | 97 => gateData97[i%16]?.getD default
  | 98 => gateData98[i%16]?.getD default
  | 99 => gateData99[i%16]?.getD default
  | 100 => gateData100[i%16]?.getD default
  | 101 => gateData101[i%16]?.getD default
  | 102 => gateData102[i%16]?.getD default
  | 103 => gateData103[i%16]?.getD default
  | 104 => gateData104[i%16]?.getD default
  | 105 => gateData105[i%16]?.getD default
  | 106 => gateData106[i%16]?.getD default
  | 107 => gateData107[i%16]?.getD default
  | 108 => gateData108[i%16]?.getD default
  | 109 => gateData109[i%16]?.getD default
  | 110 => gateData110[i%16]?.getD default
  | 111 => gateData111[i%16]?.getD default
  | 112 => gateData112[i%16]?.getD default
  | 113 => gateData113[i%16]?.getD default
  | 114 => gateData114[i%16]?.getD default
  | 115 => gateData115[i%16]?.getD default
  | 116 => gateData116[i%16]?.getD default
  | 117 => gateData117[i%16]?.getD default
  | 118 => gateData118[i%16]?.getD default
  | 119 => gateData119[i%16]?.getD default
  | 120 => gateData120[i%16]?.getD default
  | 121 => gateData121[i%16]?.getD default
  | 122 => gateData122[i%16]?.getD default
  | 123 => gateData123[i%16]?.getD default
  | 124 => gateData124[i%16]?.getD default
  | 125 => gateData125[i%16]?.getD default
  | 126 => gateData126[i%16]?.getD default
  | 127 => gateData127[i%16]?.getD default
  | 128 => gateData128[i%16]?.getD default
  | 129 => gateData129[i%16]?.getD default
  | 130 => gateData130[i%16]?.getD default
  | 131 => gateData131[i%16]?.getD default
  | 132 => gateData132[i%16]?.getD default
  | 133 => gateData133[i%16]?.getD default
  | 134 => gateData134[i%16]?.getD default
  | 135 => gateData135[i%16]?.getD default
  | 136 => gateData136[i%16]?.getD default
  | 137 => gateData137[i%16]?.getD default
  | 138 => gateData138[i%16]?.getD default
  | 139 => gateData139[i%16]?.getD default
  | 140 => gateData140[i%16]?.getD default
  | 141 => gateData141[i%16]?.getD default
  | 142 => gateData142[i%16]?.getD default
  | 143 => gateData143[i%16]?.getD default
  | 144 => gateData144[i%16]?.getD default
  | 145 => gateData145[i%16]?.getD default
  | 146 => gateData146[i%16]?.getD default
  | 147 => gateData147[i%16]?.getD default
  | 148 => gateData148[i%16]?.getD default
  | 149 => gateData149[i%16]?.getD default
  | 150 => gateData150[i%16]?.getD default
  | 151 => gateData151[i%16]?.getD default
  | 152 => gateData152[i%16]?.getD default
  | 153 => gateData153[i%16]?.getD default
  | 154 => gateData154[i%16]?.getD default
  | 155 => gateData155[i%16]?.getD default
  | 156 => gateData156[i%16]?.getD default
  | 157 => gateData157[i%16]?.getD default
  | 158 => gateData158[i%16]?.getD default
  | 159 => gateData159[i%16]?.getD default
  | 160 => gateData160[i%16]?.getD default
  | 161 => gateData161[i%16]?.getD default
  | 162 => gateData162[i%16]?.getD default
  | 163 => gateData163[i%16]?.getD default
  | 164 => gateData164[i%16]?.getD default
  | 165 => gateData165[i%16]?.getD default
  | 166 => gateData166[i%16]?.getD default
  | 167 => gateData167[i%16]?.getD default
  | 168 => gateData168[i%16]?.getD default
  | 169 => gateData169[i%16]?.getD default
  | 170 => gateData170[i%16]?.getD default
  | 171 => gateData171[i%16]?.getD default
  | 172 => gateData172[i%16]?.getD default
  | 173 => gateData173[i%16]?.getD default
  | 174 => gateData174[i%16]?.getD default
  | 175 => gateData175[i%16]?.getD default
  | 176 => gateData176[i%16]?.getD default
  | 177 => gateData177[i%16]?.getD default
  | 178 => gateData178[i%16]?.getD default
  | 179 => gateData179[i%16]?.getD default
  | 180 => gateData180[i%16]?.getD default
  | 181 => gateData181[i%16]?.getD default
  | _ => default
def gateCount : ℕ := 2912
def rootIDs : List ℕ := [296,1030,1020,1009,998,986,974,961,948,934,295,1949,1916,1879,1837,1790,1742,1699,1069,1872,1830,1783,1735,1692,1062,1776,1728,1685,1650,1055,1677,1642,1047,1610,1039,1029,1019,1008,997,985,973,960,947,933,920,294,2527,2478,2428,2381,2063,2418,2368,2333,2049,2320,2032,2011,1987,1959,1926,1889,1847,1800,1752,1079,2355,2315,2027,2287,2006,1982,1954,1921,1884,1842,1795,1747,1074,1977,1948,1915,1878,1836,1789,1741,1698,1068,1909,1871,1829,1782,1734,1691,1061,1823,1775,1727,1684,1649,1054,1720,1676,1641,1046,1634,1609,1038,1028,1018,1007,996,984,972,959,946,932,919,293,2783,2763,2678,2751,2663,2644,2620,2589,2551,2505,2456,2091,2639,2614,2583,2545,2499,2450,2085,2576,2537,2491,2442,2395,2077,2481,2431,2384,2066,2371,2336,2052,2035,2014,1990,1962,1929,1892,1850,1803,1082,2607,2573,2534,2488,2439,2392,2074,2526,2477,2427,2380,2062,2417,2367,2332,2048,2319,2031,2010,1986,1958,1925,1888,1846,1799,1751,1078,2468,2413,2363,2328,2044,2354,2314,2026,2286,2005,1981,1953,1920,1883,1841,1794,1746,1073,2303,2282,2001,1976,1947,1914,1877,1835,1788,1740,1697,1067,1942,1908,1870,1828,1781,1733,1690,1060,1865,1822,1774,1726,1683,1648,1053,1768,1719,1675,1640,1045,1669,1633,1608,1037,1601,1027,1017,1006,995,983,971,958,945,931,918,906,292,2848,2831,2813,2794,2699,2809,2788,2772,2691,2766,2681,2667,2648,2624,2593,2555,2509,2095,2782,2762,2677,2750,2662,2643,2619,2588,2550,2504,2455,2090,2638,2613,2582,2544,2498,2449,2084,2575,2536,2490,2441,2394,2076,2480,2430,2383,2065,2370,2335,2051,2034,2013,1989,1961,1928,1891,1849,1802,1081,2757,2746,2658,2636,2611,2580,2542,2496,2447,2082,2606,2572,2533,2487,2438,2391,2073,2525,2476,2426,2379,2061,2416,2366,2331,2047,2318,2030,2009,1985,1957,1924,1887,1845,1798,1750,1077,2566,2522,2473,2423,2376,2058,2467,2412,2362,2327,2043,2353,2313,2025,2285,2004,1980,1952,1919,1882,1840,1793,1745,1072,2405,2350,2310,2022,2302,2281,2000,1975,1946,1913,1876,1834,1787,1739,1696,1066,2272,1971,1941,1907,1869,1827,1780,1732,1689,1059,1903,1864,1821,1773,1725,1682,1647,1052,1816,1767,1718,1674,1639,1044,1713,1668,1632,1607,1036,1626,1600,1026,1579,1016,1005,994,982,970,957,944,930,917,905,291,2911,2910,2909,2908,2906,2903,2888,2907,2905,2902,2887,2901,2898,2886,2884,2881,2876,2869,2859,2845,2715,2904,2900,2897,2885,2896,2883,2880,2875,2868,2858,2844,2714,2893,2879,2874,2867,2857,2843,2826,2713,2865,2855,2841,2824,2711,2838,2821,2803,2708,2798,2703,2696,2686,2672,2653,2629,2598,2560,2100,2899,2895,2882,2892,2878,2873,2866,2856,2842,2825,2712,2872,2864,2854,2840,2823,2710,2852,2837,2820,2802,2707,2816,2797,2702,2776,2695,2685,2671,2652,2628,2597,2559,2099,2862,2851,2836,2819,2801,2706,2833,2815,2796,2701,2791,2775,2694,2684,2670,2651,2627,2596,2558,2512,2098,2810,2789,2773,2692,2767,2682,2668,2649,2625,2594,2556,2510,2096,2752,2664,2645,2621,2590,2552,2506,2457,2092,2615,2584,2546,2500,2451,2086,2538,2492,2443,2396,2078,2432,2385,2067,2337,2053,2036,2015,1991,1963,1930,1893,1851,1804,1083,2894,2891,2877,2871,2863,2853,2839,2822,2709,2861,2850,2835,2818,2800,2705,2832,2814,2795,2700,2790,2774,2693,2683,2669,2650,2626,2595,2557,2511,2097,2847,2830,2812,2793,2698,2808,2787,2771,2690,2765,2680,2666,2647,2623,2592,2554,2508,2094,2781,2761,2676,2749,2661,2642,2618,2587,2549,2503,2454,2089,2637,2612,2581,2543,2497,2448,2083,2574,2535,2489,2440,2393,2075,2479,2429,2382,2064,2369,2334,2050,2033,2012,1988,1960,1927,1890,1848,1801,1080,2828,2806,2785,2769,2688,2780,2760,2675,2748,2660,2641,2617,2586,2548,2502,2453,2088,2756,2745,2657,2635,2610,2579,2541,2495,2446,2081,2605,2571,2532,2486,2437,2390,2072,2524,2475,2425,2378,2060,2415,2365,2330,2046,2317,2029,2008,1984,1956,1923,1886,1844,1797,1749,1076,2741,2632,2603,2569,2530,2484,2435,2388,2070,2565,2521,2472,2422,2375,2057,2466,2411,2361,2326,2042,2352,2312,2024,2284,2003,1979,1951,1918,1881,1839,1792,1744,1071,2517,2464,2409,2359,2324,2040,2404,2349,2309,2021,2301,2280,1999,1974,1945,1912,1875,1833,1786,1738,1695,1065,2343,2298,2277,1996,2271,1970,1940,1906,1868,1826,1779,1731,1688,1058,2257,1937,1902,1863,1820,1772,1724,1681,1646,1051,1859,1815,1766,1717,1673,1638,1043,1762,1712,1667,1631,1606,1035,1662,1625,1599,1025,1594,1578,1015,1004,993,981,969,956,943,929,916,904,894,290,2890,2870,2860,2849,2834,2817,2799,2704,2846,2829,2811,2792,2697,2807,2786,2770,2689,2764,2679,2665,2646,2622,2591,2553,2507,2093,2827,2805,2784,2768,2687,2779,2759,2674,2747,2659,2640,2616,2585,2547,2501,2452,2087,2755,2744,2656,2634,2609,2578,2540,2494,2445,2080,2604,2570,2531,2485,2436,2389,2071,2523,2474,2424,2377,2059,2414,2364,2329,2045,2316,2028,2007,1983,1955,1922,1885,1843,1796,1748,1075,2804,2778,2758,2673,2754,2743,2655,2633,2608,2577,2539,2493,2444,2079,2740,2631,2602,2568,2529,2483,2434,2387,2069,2564,2520,2471,2421,2374,2056,2465,2410,2360,2325,2041,2351,2311,2023,2283,2002,1978,1950,1917,1880,1838,1791,1743,1070,2737,2600,2563,2519,2470,2420,2373,2055,2516,2463,2408,2358,2323,2039,2403,2348,2308,2020,2300,2279,1998,1973,1944,1911,1874,1832,1785,1737,1694,1064,2460,2401,2346,2306,2018,2342,2297,2276,1995,2270,1969,1939,1905,1867,1825,1778,1730,1687,1057,2293,2268,1967,2256,1936,1901,1862,1819,1771,1723,1680,1645,1050,1898,1858,1814,1765,1716,1672,1637,1042,1811,1761,1711,1666,1630,1605,1034,1707,1661,1624,1598,1024,1620,1593,1577,1014,1572,1003,992,980,968,955,942,928,915,903,893,289,2777,2753,2742,2654,2739,2630,2601,2567,2528,2482,2433,2386,2068,2736,2599,2562,2518,2469,2419,2372,2054,2515,2462,2407,2357,2322,2038,2402,2347,2307,2019,2299,2278,1997,1972,1943,1910,1873,1831,1784,1736,1693,1063,2561,2514,2461,2406,2356,2321,2037,2459,2400,2345,2305,2017,2341,2296,2275,1994,2269,1968,1938,1904,1866,1824,1777,1729,1686,1056,2398,2340,2295,2274,1993,2292,2267,1966,2255,1935,1900,1861,1818,1770,1722,1679,1644,1049,2264,2253,1933,1897,1857,1813,1764,1715,1671,1636,1041,1855,1810,1760,1710,1665,1629,1604,1033,1757,1706,1660,1623,1597,1023,1657,1619,1592,1576,1013,1588,1571,1002,1556,991,979,967,954,941,927,914,902,892,883,288,2513,2458,2399,2344,2304,2016,2397,2339,2294,2273,1992,2291,2266,1965,2254,1934,1899,1860,1817,1769,1721,1678,1643,1048,2338,2290,2265,1964,2263,2252,1932,1896,1856,1812,1763,1714,1670,1635,1040,2250,1895,1854,1809,1759,1709,1664,1628,1603,1032,1807,1756,1705,1659,1622,1596,1022,1703,1656,1618,1591,1575,1012,1615,1587,1570,1001,1567,1555,990,978,966,953,940,926,913,901,891,882,287,2289,2262,2251,1931,2249,1894,1853,1808,1758,1708,1663,1627,1602,1031,2236,1852,1806,1755,1704,1658,1621,1595,1021,1754,1702,1655,1617,1590,1574,1011,1653,1614,1586,1569,1000,1584,1566,1554,989,1551,977,965,952,939,925,912,900,890,881,874,286,1805,1753,1701,1654,1616,1589,1573,1010,1700,1652,1613,1585,1568,999,1612,1583,1565,1553,988,1563,1550,976,1532,964,951,938,924,911,899,889,880,873,285,1651,1611,1582,1564,1552,987,1581,1562,1549,975,1548,1531,963,950,937,923,910,898,888,879,872,866,284,1561,1547,1530,962,1529,949,936,922,909,897,887,878,871,865,283,1495,935,921,908,896,886,877,870,864,860,282,907,895,885,876,869,863,859,281,884,875,868,862,858,854,280,867,861,857,853,279,856,852,842,278,841,277,276,275,274,273,272,271,270,269,268,267,266,32]

end ToroidalSide64Irreducible
end

section
namespace ToroidalSide64Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide64Irreducible
end

section
namespace ToroidalSide64Irreducible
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
end ToroidalSide64Irreducible
end

section
namespace ToroidalSide64Irreducible
set_option maxRecDepth 16000 in
theorem gateBlocks (b:ℕ) (h:b < 182) : gateBlock b=true := by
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
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 2912:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide64Irreducible
end

section
namespace ToroidalSide64Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 64 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 32 2 0 64

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 64 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 64 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=64) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 64 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 32 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide64Irreducible
end

section
namespace ToroidalSide64Irreducible
open ToroidalSide64Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=64 ∧ 0 < width (gateData id).cap 0 0)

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
    ∃w,w.Perm s ∧ Wins w [64,0,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=64 ∧
        0 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide64Irreducible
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
namespace ToroidalSide64Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 64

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

end ToroidalSide64Strong
end

section
namespace ToroidalSide64Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 64 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [64,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[64,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [64,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide64Strong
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
namespace ToroidalSide64Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide64Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→64 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 64 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [64,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=64)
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
  change c.sum=64 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 64 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=64)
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

end ToroidalSide64Irreducible
end

section
namespace ToroidalSide64Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide64Strong
theorem shape64 (A : K→Finset K) (mass : (∑i,(A i).card)=64)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide64Irreducible
end
end ToroidalR8Vertical64

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H4 :=
  ToroidalR8Vertical64.ToroidalSide64Irreducible.shape64
