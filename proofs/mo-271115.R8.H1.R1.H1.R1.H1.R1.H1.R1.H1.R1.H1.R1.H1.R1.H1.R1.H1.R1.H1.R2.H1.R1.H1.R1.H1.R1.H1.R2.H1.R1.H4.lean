import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-! Rotate columns of a 75 by 75 board to meet the bounds for rows of size two to four.
The last columns may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical75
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
namespace ToroidalSide75Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (75*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 75+15 ∧ 3*(3*t+4*q) ≤ 75+8 ∧ 3*p+2*(3*t+4*q) ≤ 75+1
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

end ToroidalSide75Strong
end

section
namespace ToroidalSide75Irreducible
open ToroidalSide75Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 64 then 1 else if word < 1152921504606846976 then 10 else 75

def width (word t q : ℕ) : ℕ :=
  if t < 10 ∧ t+10*q < spanCells word then (word >>> (6*(t+10*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=75-r-2*p-3*t-4*q
  [75-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=75-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 75 ∧ (q=0 ∨ bound < 75*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 75*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 75*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((75*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(75*(e:ℤ)-a*x)+(b:ℤ)*(75*f-a*y)+(c:ℤ)*(75*g-a*p)+(d:ℤ)*(75*k-a*t)+(u:ℤ)*(75*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=75-(a+rest.sum)-2*p-3*t-4*q
  let x:=75-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 75 ∧ (q=0 ∨ bound < 75*u) := of_decide_eq_true ok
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
  have sc : 75*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((75*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 75*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 75*(d*k) := of_decide_eq_true high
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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (9*(p+26*(t+10*q))))%512)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (9*(p+26*(t+10*q))))%512)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide75Irreducible

end

section
namespace ToroidalSide75Irreducible
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,0,0),(1,1,1,0),(1,2,1,0),(1,2,0,0),(1,1,1,5),(1,1,2,0),(1,1,8,0),(1,1,1,6),(1,2,2,0),(1,1,9,0),(1,1,1,7),(1,1,7,0),(1,1,1,8),(1,1,1,9),(1,1,1,10),(1,1,1,4),(1,1,1,11),(1,1,1,12),(1,1,1,13),(1,2,1,8),(1,1,6,0),(1,2,3,0),(1,1,10,0),(1,1,1,14),(1,2,1,7),(1,2,1,5),(1,2,1,9),(1,2,1,6),(1,2,1,10),(1,1,1,15),(1,2,1,11),(1,3,2,0),(1,2,1,12),(1,3,0,0),(1,1,2,6),(1,2,7,0),(1,2,8,0),(1,1,1,17),(1,1,1,16),(1,1,11,0),(1,1,2,7),(1,3,2,7),(1,2,2,6),(1,1,2,8),(1,1,2,5),(1,2,6,0),(1,2,9,0),(1,3,2,8),(1,3,2,6),(1,2,2,5),(1,1,5,0),(1,3,6,0),(1,1,1,18),(1,2,1,13),(1,3,2,11),(1,3,2,9),(2,3,14,0),(1,1,1,21),(1,1,2,10),(1,2,3,12),(1,2,2,10),(1,1,2,9),(1,3,2,10),(1,2,3,10),(1,2,3,9),(1,3,2,5),(1,2,3,5),(2,3,16,0),(1,3,3,0),(1,2,3,8),(1,2,1,4),(1,1,12,0),(1,2,10,0),(1,2,1,14),(1,1,1,20),(1,3,2,13),(1,2,3,11),(1,1,0,6),(1,3,3,9),(1,3,3,8),(1,3,3,6),(1,2,5,0),(2,3,18,0),(450,525,1,0),(1,2,2,12),(1,2,3,13),(1,1,1,19),(1,1,0,7),(1,2,2,9),(1,2,2,8),(1,1,4,0),(1,3,4,0),(1,2,11,0),(15125,21175,104501,0),(2,3,12,0),(8,11,1,0),(21,19,130,0),(11,26,103,0),(15,24,96,0),(18,22,75,0),(4,1,22,0),(20,29,91,0),(26,39,86,0),(10,20,40,0),(2,3,1,0),(522,799,974,0),(900,1125,1575,0),(568,719,941,0),(721,1044,987,0),(495,720,855,0),(498,663,489,0),(1125,1575,1425,0),(269,328,788,0),(1517,1887,960,0),(411,548,382,0),(1266,1732,1266,0),(1621,2540,2122,0),(64,79,1,0),(125,150,1,0),(154,192,327,0),(39,56,112,0),(57,67,1,0),(34,52,82,0),(101,121,1,0),(76,99,176,0),(130,185,310,0),(187,238,224,0),(205,282,432,0),(120,150,160,0),(142,217,218,0),(58,99,102,0),(146,173,159,0),(194,234,120,0),(117,140,142,0),(280,427,268,0),(141,215,212,0),(172,296,258,0),(478,719,1196,0),(525,675,750,0),(423,513,909,0),(373,411,1,0),(287,320,574,0),(501,614,953,0),(277,393,582,0),(375,450,750,0),(600,750,1200,0),(375,525,750,0),(363,456,558,0),(925,1142,894,0),(437,606,462,0),(421,634,634,0),(225,1,300,0),(60,71,93,0),(57,68,112,0),(193,253,386,0),(56,67,111,0),(42,61,82,0),(70,123,131,0),(89,98,134,0),(62,71,98,0),(44,57,89,0),(78,116,155,0),(164,232,1,0),(213,331,243,0),(384,929,385,0),(750,975,1,0),(1868,4454,1658,0),(63,85,87,0),(68,97,106,0),(26,32,28,0),(36,52,48,0),(25,64,20,0),(1,2,1,15),(1440,2400,60,19081),(2100,3900,60,27241),(456,567,330,0),(752,1154,332,0),(314,423,309,0),(1520,3715,1451,0),(12322,19154,61,148597),(10614,15616,61,124685),(4331,7442,366,51241),(13969,32757,14457,176779),(9638,19459,4758,115291),(1,2,2,13),(15189,61,38369,190443),(1875,2475,1575,0),(552,839,690,0),(344,948,579,0),(783,3222,1305,0),(30752,46128,62,338521),(1426,2046,62,15315),(32550,51150,9858,348193),(17174,31806,9548,186993),(36580,95542,28954,417509),(45570,100130,33418,500527),(27280,21080,64232,306281),(1,3,2,17),(625,825,525,0),(135,159,114,0),(281,391,226,0),(87,358,154,0),(33,1,86,0),(3402,6174,63,36793),(1953,2268,63,17893),(5292,6048,63,47377),(8757,12159,2457,82657),(5292,8505,2079,50653),(1,3,2,12),(20601,43218,19089,209413),(10836,21735,7119,107353),(1,2,2,11),(9954,31185,7371,103321),(10773,21798,26019,115165),(6615,63,14553,68293),(1,3,2,15),(663,51,2244,8821),(1405,1982,830,0),(559,667,592,0),(1166,2646,1824,0),(377,1453,763,0),(768,2765,1152,0),(32768,40960,64,283009),(27968,34112,19392,232321),(33600,38400,3392,265409),(8960,15040,5952,80257),(110592,196608,69632,971521),(66176,169216,49664,611777),(2067,3233,53,22155),(9434,17119,8374,102609),(1,3,2,16),(1,3,3,15),(3906,42,19908,59632),(188,229,137,0),(215,315,223,0),(89,295,149,0),(22,72,30,0),(37,246,87,0),(6825,8775,8255,53171),(3250,4550,1625,24701),(8125,12480,4550,61881),(12285,29250,6630,101011),(7085,14170,4680,56291),(2015,6175,3835,18201),(1210,1870,55,11441),(3355,4235,55,29371),(330,550,715,3191),(2750,6985,3135,27061),(1,3,3,11),(1170,3735,3735,14811),(945,45,4005,11911),(45,945,315,841),(350,1470,35,5781),(175,35,1540,3031),(385,473,297,0),(272,502,398,0),(118,343,140,0),(78,465,155,0),(41,243,82,0),(2838,4158,2244,19801),(17820,24024,11880,117811),(5940,10230,3828,40789),(5808,15444,9240,46135),(5808,24090,9636,46135),(6213,7125,57,46855),(4902,5928,57,36937),(3249,4560,2907,25309),(5415,8664,5415,43093),(12084,26733,11571,101404),(741,5985,2451,9064),(4446,17499,14250,42796),(624,48,2208,6508),(624,624,2160,6364),(864,2592,8016,12124),(96,48,384,1045),(780,2496,39,9865),(1443,4719,39,18766),(390,1677,390,4942),(195,39,1326,2593),(390,780,2613,5167),(210,30,3900,3880),(1355,1657,869,0),(193,480,194,0),(64,305,413,0),(51,258,90,0),(54471,62913,32227,302305),(16013,24455,10385,94337),(38525,92795,55677,265321),(16549,75777,27001,118457),(16415,59228,23048,114169),(8777,69747,23249,69681),(12390,18231,17700,84961),(2419,13511,7965,22185),(2065,59,9735,19401),(6018,7548,51,44881),(3570,5661,5661,28153),(1071,5865,5865,12241),(6324,39627,33915,68169),(215,1075,4515,3121),(4171,14147,4171,42345),(301,43,1591,3113),(1505,1505,7611,15153),(1161,8901,8901,15481),(1333,43,7267,14473),(2835,11515,35,34465),(945,35,12355,12329),(315,945,4235,4209),(1650,2175,1500,0),(242,1126,596,0),(103,556,171,0),(198,909,303,0),(12,1,288,0),(27744,34680,18496,134709),(26248,58752,30872,152797),(17884,61540,24616,105197),(33388,118320,47328,203253),(1564,5644,2516,9997),(41480,124440,49708,248473),(9112,72420,24140,63309),(18605,22326,18605,100773),(10614,15128,9028,58927),(1,2,2,7),(3416,7564,6283,22205),(1,2,3,7),(11041,49898,24949,77715),(10187,48190,24095,76007),(2440,61,9028,17977),(7560,10746,6102,47629),(13068,15660,15768,78247),(1782,12528,11016,17039),(4644,27054,18036,40447),(1880,47,7614,15149),(940,3760,3995,7911),(517,4512,4512,5923),(2773,17578,17578,29611),(3431,47,14194,28316),(2773,31396,15698,28624),(920,2840,40,8429),(440,40,4240,4208),(1320,1320,12360,12328),(2080,13080,26160,24081),(520,40,5920,5895),(1,1,13,0),(1,41,41,0),(1,1,0,4),(9177,9177,4416,35881),(9246,9384,6003,36295),(5589,13524,5451,26911),(483,6417,1173,3037),(2967,21321,7107,18355),(1,2,3,6),(819,6867,3843,6049),(3192,12597,9975,19975),(798,5586,3648,6157),(2337,12483,5757,15961),(171,57,1653,1627),(714,1173,51,4183),(2295,4539,51,13465),(765,51,2448,4807),(51,765,255,421),(663,3060,3060,4795),(612,2397,2499,4387),(561,2856,2856,4591),(357,51,1173,2263),(102,1530,663,919),(51,1071,918,817),(585,45,4185,4147),(585,585,4095,4057),(495,2520,4545,4051),(45,810,1170,721),(495,45,3915,3883),(405,4365,4365,3961),(6,1,44,0),(5,56,56,0),(4,51,53,0),(2240,11970,3990,9731),(2030,11550,3850,9521),(140,3570,1190,1751),(195,2275,650,1106),(130,1690,1105,1171),(420,60,2640,2606),(360,3180,3180,2821),(935,5940,2970,5006),(825,5610,2530,4786),(450,50,2400,2356),(50,450,350,306),(800,2650,5300,4501),(750,2250,5000,4251),(100,50,600,561),(50,800,800,451),(39,1,177,0),(5,99,99,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x828d00000000024b34f00000020a30e4120000092cd3d14d500024b34f45355720a30e41251661a,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0x12,0x201008040201008040201008040201008040201,0⟩,
  ⟨[4],0x851c92cd3d14d5,0xc3e180000000000000000000000000000000000000000000000002010080401000000000000000000000000000000000000000000001008040201008040000000000000000000000000000000000000001008040201008040201000000000000000000000000000000000001008040201008040201008040000000000000000000000000000001008040201008040201008040201000000000000000000000000001008040201008040201008040201008040000000000000000000001008040201008040201008040201008040201000000000000000001008040201008040201008040201008040201008040000000000001008040201008040201008040201008040201008040201,0⟩,
  ⟨[5],0x21060000000000c51c900000008418828d00000314724b39100010620a30f4940c620a30e413555,0x30b84000000000000000000000000000000000000000000000000030782c0e00000000000000000000000000000000000000000000000361b0d810080700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017fbf10800000000000000000000000000000000000000000000000502814084420000000000000000000000000000000000000000000190c86432040201000000000000000000000000000000000000000190c8643219020100804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bedf0000000000000000000000000000000000000000000000000020904842c000000000000000000000000000000000000000000000188c46231160b0000000000000000000000000000000000000000007864321916010080400000000000000000000000000000000000007810080402010080402010000000000000000000000000000000f078100804020100804020100804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005eef442000000000000000000000000000000000000000000000001048241160b00000000000000000000000000000000000000000000c46231188b0582c0000000000000000000000000000000000000003c1e0f0786408040201000000000000000000000000000000000003c1e0f0781008040201008040000000000000000000000000000783c1e0f07810080402010080402010000000000000000000000f0783c1e0f07810080402010080402010080400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f378bb8b00000000000000000000000000000000000000000000008c46231181e0f0000000000000000000000000000000000000000032190c864320f078100000000000000000000000000000000000001e0f0783c1e0f078100804000000000000000000000000000000001e0f0783c1e0f0781008040201000000000000000000000000003c1e0f0783c1e0f0781008040201008040000000000000000000783c1e0f0783c1e0f0781008040201008040201000000000000000783c1e0f0783c1e0f078100804020100804020100804000000000000000000000000000000000000000000000000000176badd00000000000000000000000000000000000000000000003e1f0f87c2a01000000000000000000000000000000000000000000402010080402008040000000000000000000000000000000000000201008040201008040201000000000000000000000000000000000201008040201008040201008040000000000000000000000000000201008040201008040201008040201000000000000000000000000201008040201008040201008040201008040000000000000000040201008040201008040201008040201008040201000000000000040201008040201008040201008040201008040201008040000000000001008040201008040201008040201008040201008040201,0⟩,
  ⟨[6],0x21070000000000c520a0000000441c930e00000218828d3d10000c724b39049308520b30f453557,0x2e77200000000000000000000000000000000000000000000000002e370b7db80000000000000000000000000000000000000000000bc5e2f14828140a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016db65ac000000000000000000000000000000000000000000000016ab4da2cf6600000000000000000000000000000000000000002ca29148a4520703828000000000000000000000000000000000002c8180c060301803828140a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058c0000000000000000000000000000000000000000000000000b1586c02200000000000000000000000000000000000000000002a150a8542a11088000000000000000000000000000000000000001b0d86c361b0d81c0e0700000000000000000000000000000000080402010361b0d8880e070381c0000000000000000000000000000804020100e070381c0e070381c0e0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bf5e000000000000000000000000000000000000000000000180c06030150880000000000000000000000000000000000000000150a8542a1508844220000000000000000000000000000000000000d86c361b0d86c08070381c00000000000000000000000000000040201008040201008070381c0e070000000000000000000000000040201008040201008070381c0e070381c00000000000000000000040201008040201008070381c0e070381c0e0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015dae08800000000000000000000000000000000000000000056c6030180c044040000000000000000000000000000000000000006432190c86432040201000000000000000000000000000000000006432190c8643219020100804000000000000000000000000000ad01008040201008040201008040381c0000000000000000000000ac81008040201008040201008040381c0e07000000000000000000ac01008040201008040201008040381c0e070381c00000000000000001008040201008040201008040381c0e070381c0e07000000000000000000000000000000000000000000000000000000abd580000000000000000000000000000000000000000000000044221103e05000000000000000000000000000000000000000000402010080402008040000000000000000000000000000000000040201010080402028040201000000000000000000000000000000000201008040201008040201008040000000000000000000000000040201008040201008040201008040201000000000000000000000040201008040201008040201008040201008040000000000000000040201008040201008040201008040201008040201000000000000040201008040201008040201008040201008040201008040000000040201008040201008040201008040201008040201008040201,0⟩,
  ⟨[7],0x10c50000000000841880000000031482cd00000110728c39000008620b34f4530441ca30e412516,0x155000000000000000000000000000000000000000000000000000154a9d4800000000000000000000000000000000000000000000001511b8341a0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a853c0000000000000000000000000000000000000000000000000a7536994b0000000000000000000000000000000000000000000001b8dc6e0c0603000000000000000000000000000000000000000000984c261306030180c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052a92450000000000000000000000000000000000000000000000013c9e4f2291400000000000000000000000000000000000000000c06030180c028140a000000000000000000000000000000000148a384c26130984c140a0503000000000000000000000000000000070381c26130984c140a05030180c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146000000000000000000000000000000000000000000000000028b44a18a00000000000000000000000000000000000000000005085e2914d045028000000000000000000000000000000000000a006030180c06050070502800000000000000000000000000000009f86030180c060300705028140a0000000000000000000000000000381c0e070381c0e0705028140a0502800000000000000000000000381c0e070381c0e0705028140a05028140a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f0880000000000000000000000000000000000000000000027b3c9dce84422000000000000000000000000000000000000000027229148a45222110a00000000000000000000000000000000004e0361b0d86c361b0381c0e070000000000000000000000000000001008040d86c361b0d81c0e070381c00000000000000000000000001008040381c0e070381c0e070381c140a0000000000000000000001008040381c0e070381c0e070381c140a0502800000000000000001008040381c0e070381c0e070381c140a05028140a000000000000000000000000000000000000000000000000000000004dc00000000000000000000000000000000000000000000000009b4d66805000000000000000000000000000000000000000000008040201008008040000000000000000000000000000000000026602010080402010040201000000000000000000000000000000000201008040201008140201008040000000000000000000000000000201008040201008040201008040201000000000000000000000000201008040201008040201008040201008040000000000000000000201008040201008040201008040201008040201000000000000000201008040201008040201008040201008040201008040000000000201008040201008040201008040201008040201008040201,0⟩,
  ⟨[8],0x8400000000004314700000000210624b0000010c520b34f0000841ca30e4120031c930e412516,0x994c40000000000000000000000000000000000000000000000000980402010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bc0000000000000000000000000000000000000000000000000004ba5b2c000000000000000000000000000000000000000000000004ae540d068380000000000000000000000000000000000000000000d86c36068381c0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002524000000000000000000000000000000000000000000000000002504e201000000000000000000000000000000000000000000000007c3720030180d0000000000000000000000000000000000000049c341a0d068180d06834000000000000000000000000000000000498341a0d068180d068341a0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125000000000000000000000000000000000000000000000000000124270ac000000000000000000000000000000000000000000000004e17964562b0000000000000000000000000000000000000000026130984c260a0603000000000000000000000000000000000048c26130984c262b06030180c0000000000000000000000000000013426130984c261306030180c06030000000000000000000000000028140a05028140a0d030180c06030180d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091114000000000000000000000000000000000000000000000000090c80502800000000000000000000000000000000000000000011f178bc5e28140a00000000000000000000000000000000000023c180c060301814028140a000000000000000000000000000000023a180c06030180c028140a050280000000000000000000000000000e070381c0e4d2684c140a05028140c000000000000000000000000e070381c0e0a05028140a05028140c060300000000000000000000e070381c0e0a05028140a05028140c06030180c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000472360500000000000000000000000000000000000000000011a0f87c3e1f028040000000000000000000000000000000000000002010080402010040201000000000000000000000000000000000319010080402010080201008040000000000000000000000000000201008040201008040201008040201000000000000000000000000201008040201008040201008040201008040000000000000000000201008040201008040201008040201008040201000000000000000201008040201008040201008040201008040201008040000000000201008040201008040201008040201008040201008040201,0⟩,
  ⟨[9],0x430000000000021060000000010c51c90000000841ca30e0000431892cd3d10031882cd3d14d5,0x46000000000000000000000000000000000000000000000000000005c2e17000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f16000000000000000000000000000000000000000000000000022a100804400000000000000000000000000000000000000000000229130804422110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001120000000000000000000000000000000000000000000000000001118843c00000000000000000000000000000000000000000000000361b0381c0e00000000000000000000000000000000000000000003c1e0f01c0e07038000000000000000000000000000000000000001e0f0781c0e070381c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000870fc0000000000000000000000000000000000000000000000000868fc7e3f00000000000000000000000000000000000000000010c1f0f8b00c06834000000000000000000000000000000000002161a0d068341a068341a0d00000000000000000000000000000002141a0d068341a068341a0d0683400000000000000000000000000213080e070381c0e0341a0d068341c0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000041cb22b000000000000000000000000000000000000000000000830dc6e2b158ac00000000000000000000000000000000000001050984c261315830180c0000000000000000000000000000000001040984c2613098ac180c0603000000000000000000000000000001030984c26130984c180c06030180c00000000000000000000000000a05028140a0515c340c06030180c06834000000000000000000000a05028140a05030180c06030180c068341a0d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a02050000000000000000000000000000000000000000000008007c3e1f0281400000000000000000000000000000000000000007f8201008040140a050000000000000000000000000000000000fe010080402010080201008040000000000000000000000000000001008040202010080a01008040201000000000000000000000000001008040201008040201008040201008040000000000000000000001008040201008040201008040201008040201000000000000000001008040201008040201008040201008040201008040000000000001008040201008040201008040201008040201008040201,0⟩,
  ⟨[10],0x20000000000010c500000000008418800000004318828d00000210828c3d100214728c390494,0x68560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd0000000000000000000000000000000000000000000000000000120b85c00000000000000000000000000000000000000000000000fc0b85c2e1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dbe800000000000000000000000000000000000000000000000007c84020100000000000000000000000000000000000000000000002592c2010088440000000000000000000000000000000000000000100802010088442211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001300000000000000000000000000000000000000000000000000003e0984c0000000000000000000000000000000000000000000007b8d8780d0703800000000000000000000000000000000000000000e070381c070381c0e0000000000000000000000000000000000007b0783c1e070381c0e0704000000000000000000000000000000f57a0783c1e0f0381c0e070402010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e3d00000000000000000000000000000000000000000000000001e6581e8f40000000000000000000000000000000000000000793c47c3e1e8301a0d00000000000000000000000000000000000078068341a0d0f41a0d06834000000000000000000000000000000077868341a0d0681a0d068341a0d00000000000000000000000000a2bbb8381c0e070380d068341a0d06838000000000000000000000a06030180c06030381c068341a0d068381c0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da05000000000000000000000000000000000000000000000003b1d644028140000000000000000000000000000000000000000000201008040140a05000000000000000000000000000000000000750080402010080201008040000000000000000000000000000000748080402010080401008040201000000000000000000000000000008040201008040205008040201008040000000000000000000000008040201008040201008040201008040201000000000000000000008040201008040201008040201008040201008040000000000000008040201008040201008040201008040201008040201,0⟩,
  ⟨[11],0x8400000000004314700000000210624b0000010c624b39000110624c390494,0x130940000000000000000000000000000000000000000000000000130944a34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000000000000000000000000000000000000000000000000000004824120000000000000000000000000000000000000000000000039c24120905c00000000000000000000000000000000000000000039824120905c2e1700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000763b00000000000000000000000000000000000000000000000000760e08040000000000000000000000000000000000000000000000965408040201000000000000000000000000000000000000000394402008040201008844000000000000000000000000000000000390402010040201008844221100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a00000000000000000000000000000000000000000000000000003c1d0e8000000000000000000000000000000000000000000001c6360d0341a0d00000000000000000000000000000000000000388381c0e0e81a0d07038000000000000000000000000000000000384381c0e0701a0d070381c0e0000000000000000000000000007037c381c0e070380d070381c0e07038000000000000000000000006031bc1e0f0783c1e070381c0e07038201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000000000000000000000000000001badc02814000000000000000000000000000000000000000000001b61f0f8140a05000000000000000000000000000000000000000080402010080a010080400000000000000000000000000000006d3640402010080401008040201000000000000000000000000000008040202010080402008040201008040000000000000000000000008040201008040201008040201008040201000000000000000000008040201008040201008040201008040201008040000000000000008040201008040201008040201008040201008040201,0⟩,
  ⟨[12],0x30000000000021060000000010c51c90000010c520a30f0010c520b34f453,0xe47239000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a1d000000000000000000000000000000000000000000000000003a1d0e8980000000000000000000000000000000000000000000003a1d0e8984c260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d80000000000000000000000000000000000000000000000000000110884400000000000000000000000000000000000000000000000550884422120000000000000000000000000000000000000000000d70884422120904800000000000000000000000000000000000000351a84422120904824120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d60000000000000000000000000000000000000000000000000000d51d8ec00000000000000000000000000000000000000000000000d4698381c0e00000000000000000000000000000000000000001a4d1680e81c0e070400000000000000000000000000000000000019e1e0f0781c0e070402010000000000000000000000000000000019c1e0f0783c0e0704020100804000000000000000000000000033598cb1008040200704020100804022110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca0000000000000000000000000000000000000000000000000000c902814000000000000000000000000000000000000000000000001f0f8140a05000000000000000000000000000000000000000000402010080a010080400000000000000000000000000000000032004020100804050080402010000000000000000000000000000031d8c02010080402008040201008040000000000000000000000000040201008040402028040201008040201000000000000000000000040201008040201008040201008040201008040000000000000000040201008040201008040201008040201008040201,0⟩,
  ⟨[13],0x850000000000841880000000841c92cd0000c51ca30e411,0x128d00000000000000000000000000000000000000000000000025128d06856000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090480000000000000000000000000000000000000000000000000090482e17000000000000000000000000000000000000000000000090482e170b85c0000000000000000000000000000000000000000628482e170b85c3a1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006215400000000000000000000000000000000000000000000000002a04020100000000000000000000000000000000000000000000c36107820100804000000000000000000000000000000000000000c11008020100804022110000000000000000000000000000000000c01008040100804022110884400000000000000000000000000000bf5f0d46a350804022110884422120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd0401400000000000000000000000000000000000000000000000bc0f8140a05000000000000000000000000000000000000000000008040200a01008040000000000000000000000000000000000017602010080405008040201000000000000000000000000000000017402010080402008040201008040000000000000000000000000000201010080402010040201008040201000000000000000000000000201008040201008140201008040201008040000000000000000000001008040201008040201008040201008040201,0⟩,
  ⟨[14],0x4400000000004318700000004314828c00008418930d3d0,0x1280000000000000000000000000000000000000000000000000251287239000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000740000000000000000000000000000000000000000000000000000743a1d0000000000000000000000000000000000000000000000b8743a1d0e8980000000000000000000000000000000000000000000743a1d0e8984c26000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e40000000000000000000000000000000000000000000000000000402211000000000000000000000000000000000000000000000002e022110884400000000000000000000000000000000000000005bad822110884422120000000000000000000000000000000000005a8d46a110884422120904800000000000000000000000000000005a2cc92490884422120904824170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f81400000000000000000000000000000000000000000000000000f8140a050000000000000000000000000000000000000000000005907c0a010080400000000000000000000000000000000000000020100804050080402010000000000000000000000000000000162b00100804020080402010080400000000000000000000000000000af010080402010040201008040201000000000000000000000000001008040202010140201008040201008040000000000000000000000008040201008040201008040201008040201,0⟩,
  ⟨[15],0x10600000000210624a0000431882cd412,0x4c25128940000000000000000000000000000000000000000000004c25128946834000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002212000000000000000000000000000000000000000000000000002212090480000000000000000000000000000000000000000000002212090482417000000000000000000000000000000000000002b892120904824170b85c0000000000000000000000000000000000015aac0904824170b85c2e1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000200a050000000000000000000000000000000000000000000005587c0a010080400000000000000000000000000000000000000000100804050080402010000000000000000000000000000000000aa0100804020080402010080400000000000000000000000000000a9540080402010040201008040201000000000000000000000000201538080402010080201008040201008040000000000000000000201008040201008080201008040201008040201,0⟩,
  ⟨[16],0x210620a30e,0xa05000000000000000000000000000000000000000000000000000a01008040000000000000000000000000000000000000000000000405008040201000000000000000000000000000000000000000000402008040201008040000000000000000000000000000000000000402010040201008040201000000000000000000000000000000000402010080201008040201008040000000000000000000000000000202010080201008040201008040201,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x10620a30e,0x1001008040000000000000000000000000000000000000000000014c05008040201000000000000000000000000000000000000000000402008040201008040000000000000000000000000000000000000402010040201008040201000000000000000000000000000000000402010080201008040201008040000000000000000000000000014a02010080201008040201008040201,0⟩,
  ⟨[18],0x10620a30e,0x1001008040000000000000000000000000000000000000000000014805008040201000000000000000000000000000000000000000000402008040201008040000000000000000000000000000000000000402010040201008040201000000000000000000000000000000014602010080201008040201008040000000000000000000000000014402010080201008040201008040201,0⟩,
  ⟨[19],0xb,0x80201008040201008040201,0⟩,
  ⟨[20],0xb,0x80201008040201008040201,0⟩,
  ⟨[21],0xa,0x201008040201008040201,0⟩,
  ⟨[22],0xa,0x201008040201008040201,0⟩,
  ⟨[23],0xa,0x201008040201008040201,0⟩,
  ⟨[24],0x9,0x1008040201008040201,0⟩,
  ⟨[25],0x9,0x1008040201008040201,0⟩,
  ⟨[26],0x1,0x1,0⟩,
  ⟨[27],0x1,0x1,0⟩,
  ⟨[28],0x1,0x1,0⟩,
  ⟨[29],0x1,0x1,0⟩,
  ⟨[30],0x1,0x1,0⟩,
  ⟨[31],0x1,0x1,0⟩,
  ⟨[32],0x1,0x1,0⟩]
def gateData2 : Array RowGate := #[
  ⟨[33],0x1,0x1,0⟩,
  ⟨[34],0x1,0x1,0⟩,
  ⟨[35],0x1,0x1,0⟩,
  ⟨[36],0x1,0x1,0⟩,
  ⟨[37],0x1,0x1,0⟩,
  ⟨[75],0x1,0x1,0⟩,
  ⟨[9,9],0x214828c390,0x1001000000000000000000000000000000000000000000000000200a01008040000000000000000000000000000000000000000508201001008040201000000000000000000000000000000000000500200a010080402010080400000000000000000000000000000004f81402010080402010080402010000000000000000000000000004f0040201008040201008040201008040000000000000000000000008040201008040201008040201008040201,8⟩,
  ⟨[10,8],0x318828c3cf,0x2002050000000000000000000000000000000000000000000000402002010080400000000000000000000000000000000000000004e82010010080402010000000000000000000000000000000000004e020020200804020100804000000000000000000000000000000002804020100804020100804020100000000000000000000000009b008040201008040201008040201008040000000000000000000000000040201008040201008040201008040201,7⟩,
  ⟨[10,9],0x214724b390,0x10010000000000000000000000000000000000000000000000002010010080400000000000000000000000000000000000000000002010010080402010000000000000000000000000000000000000026810010080402010080400000000000000000000000000000000001402010080402010080402010000000000000000000000000004c8040201008040201008040201008040000000000000000000000008040201008040201008040201008040201,8⟩,
  ⟨[10,10],0xc620a34f,0x8008040000000000000000000000000000000000000000000001008008040201000000000000000000000000000000000000000001008008040201008040000000000000000000000000000000000000a02008040201008040201000000000000000000000000000002600201008040201008040201008040000000000000000000000000040201008040201008040201008040201,9⟩,
  ⟨[11,7],0x4314828c38f,0x25c0000000000000000000000000000000000000000000000000000200a050000000000000000000000000000000000000000000000002004010080400000000000000000000000000000000000000004b02010010080402010000000000000000000000000000000000004a80804010080402010080400000000000000000000000000000004a0080201008040201008040201000000000000000000000000000498040201008040201008040201008040000000000000000000000000040201008040201008040201008040201,6⟩,
  ⟨[11,8],0x214728c390,0x1005000000000000000000000000000000000000000000000000201001008040000000000000000000000000000000000000000000201001008040201000000000000000000000000000000000000490201002008040201008040000000000000000000000000000000488200401008040201008040201000000000000000000000000000480140201008040201008040201008040000000000000000000000298040201008040201008040201008040201,7⟩,
  ⟨[11,9],0x110624b34f,0x50000000000000000000000000000000000000000000000000010080080400000000000000000000000000000000000000000000010050080402010000000000000000000000000000000000000023c1008008040201008040000000000000000000000000000000002381005008040201008040201000000000000000000000000000002340a01008040201008040201008040000000000000000000000002300201008040201008040201008040201,8⟩,
  ⟨[11,10],0xc51ca30f,0x1504004000000000000000000000000000000000000000000000000802804020100000000000000000000000000000000000000000000802804020100804000000000000000000000000000000000001160802804020100804020100000000000000000000000000000001140502804020100804020100804000000000000000000000000004a601008040201008040201008040201,9⟩,
  ⟨[11,11],0x851ca2ce,0xa81400000000000000000000000000000000000000000000000150a8140201000000000000000000000000000000000000000000015040140201008040000000000000000000000000000000000011215040140201008040201000000000000000000000000000000000008028140201008040201008040000000000000000000000000000202008040201008040201008040201,10⟩,
  ⟨[12,7],0x214724c390,0xa050000000000000000000000000000000000000000000000022010010080400000000000000000000000000000000000000000021c100500804020100000000000000000000000000000000000000218040200804020100804000000000000000000000000000000042a100202008040201008040201000000000000000000000000000418040201008040201008040201008040000000000000000000000008040201008040201008040201008040201,6⟩]
def gateData3 : Array RowGate := #[
  ⟨[12,8],0x210724b30e,0x1005000000000000000000000000000000000000000000000000001001008040000000000000000000000000000000000000000002081001008040201000000000000000000000000000000000000002041002008040201008040000000000000000000000000000000002001001010040201008040201000000000000000000000000000000000201008040201008040201008040000000000000000000000000000201008040201008040201008040201,7⟩,
  ⟨[12,9],0x10c520a2cd,0x500000000000000000000000000000000000000000000000000000800804000000000000000000000000000000000000000000000000800804020100000000000000000000000000000000000000000fe0800804020100804000000000000000000000000000000000000fc08008040201008040201000000000000000000000000000000000001008040201008040201008040000000000000000000000000000001008040201008040201008040201,8⟩,
  ⟨[12,10],0x851c92ce,0x4004000000000000000000000000000000000000000000000000804004020100000000000000000000000000000000000000000007d04004020100804000000000000000000000000000000000000007c01004020100804020100000000000000000000000000000000000502804020100804020100804000000000000000000000000000f601008040201008040201008040201,9⟩,
  ⟨[12,11],0x4418928d,0x1400000000000000000000000000000000000000000000000000a820020100000000000000000000000000000000000000000000004020020100804000000000000000000000000000000000000007a0a8200201008040201000000000000000000000000000000000000028140201008040201008040000000000000000000000000000079008040201008040201008040201,10⟩,
  ⟨[12,12],0x314828d,0x540a01000000000000000000000000000000000000000000000000540a010080400000000000000000000000000000000000000003c0140a010080402010000000000000000000000000000000000003b81402010080402010080400000000000000000000000000000763a8040201008040201008040201,11⟩,
  ⟨[13,6],0x314728c34f,0x200a05000000000000000000000000000000000000000000000000080401008040000000000000000000000000000000000000000001d00401008040201000000000000000000000000000000000000398080402008040201008040000000000000000000000000000000391c40401008040201008040201000000000000000000000000000001c00201008040201008040201008040000000000000000000000000040201008040201008040201008040201,5⟩,
  ⟨[13,7],0x210624b30e,0x1005000000000000000000000000000000000000000000000000001001008040000000000000000000000000000000000000000000001008008040201000000000000000000000000000000000000001bc0402008040201008040000000000000000000000000000000001b8040200804020100804020100000000000000000000000000000000da01008040201008040201008040000000000000000000000000000201008040201008040201008040201,6⟩,
  ⟨[13,8],0x10c51ca2cd,0x500000000000000000000000000000000000000000000000000000800804000000000000000000000000000000000000000000000000800804020100000000000000000000000000000000000000000000800804020100804000000000000000000000000000000000000d802010040201008040201000000000000000000000000000000000008008040201008040201008040000000000000000000000000000001008040201008040201008040201,7⟩,
  ⟨[13,9],0x851ca2cc,0x2804000000000000000000000000000000000000000000000000802804020100000000000000000000000000000000000000000000802804020100804000000000000000000000000000000000000d60801004020100804020100000000000000000000000000000000006a028040201008040201008040000000000000000000000000000000008040201008040201008040201,8⟩,
  ⟨[13,10],0x8418928c,0xf8140000000000000000000000000000000000000000000000000040140201000000000000000000000000000000000000000000000040140201008040000000000000000000000000000000000000069040140201008040201000000000000000000000000000000000000010140201008040201008040000000000000000000000000000000008040201008040201008040201,9⟩,
  ⟨[13,11],0x314724b,0x540a01000000000000000000000000000000000000000000000000200a01008040000000000000000000000000000000000000000000200a01008040201000000000000000000000000000000000000000080a01008040201008040000000000000000000000000000000000040201008040201008040201,10⟩,
  ⟨[13,12],0x314724b,0x540a05000000000000000000000000000000000000000000000000540a05008040000000000000000000000000000000000000000000540a05008040201000000000000000000000000000000000000000200a01008040201008040000000000000000000000000000000000040201008040201008040201,11⟩,
  ⟨[13,13],0x210620a,0x2a05000000000000000000000000000000000000000000000000002a05028040000000000000000000000000000000000000000000002a05028040201000000000000000000000000000000000000000002a05008040201008040000000000000000000000000000000000000201008040201008040201,12⟩,
  ⟨[14,6],0xc51c92cd,0x1008040000000000000000000000000000000000000000000000005008040201000000000000000000000000000000000000000000002008040201008040000000000000000000000000000000000000002028040201008040201000000000000000000000000000000000002008040201008040201008040000000000000000000000000000001008040201008040201008040201,5⟩,
  ⟨[14,7],0x8418828c,0x8040000000000000000000000000000000000000000000000000008040201000000000000000000000000000000000000000000000028040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000010040201008040201008040000000000000000000000000000000008040201008040201008040201,6⟩,
  ⟨[14,8],0x8418828c,0x8040000000000000000000000000000000000000000000000000008040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000008000201008040201008040000000000000000000000000000000008040201008040201008040201,7⟩]
def gateData4 : Array RowGate := #[
  ⟨[14,9],0x418828c,0x40040201000000000000000000000000000000000000000000000040040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000028040201008040201008040000000000000000000000000000000008040201008040201008040201,8⟩,
  ⟨[14,10],0x314724b,0x200201000000000000000000000000000000000000000000000000200201008040000000000000000000000000000000000000000000080201008040201000000000000000000000000000000000000000140201008040201008040000000000000000000000000000000000040201008040201008040201,9⟩,
  ⟨[14,11],0x314724b,0x540a01000000000000000000000000000000000000000000000000201001008040000000000000000000000000000000000000000000201001008040201000000000000000000000000000000000000000080a01008040201008040000000000000000000000000000000000040201008040201008040201,10⟩,
  ⟨[14,12],0x210620a,0x2a05000000000000000000000000000000000000000000000000002a05008040000000000000000000000000000000000000000000000a05008040201000000000000000000000000000000000000000000a01008040201008040000000000000000000000000000000000000201008040201008040201,11⟩,
  ⟨[14,13],0x10620a,0x2a15028040000000000000000000000000000000000000000000002a05028040201000000000000000000000000000000000000000002a05008040201008040000000000000000000000000000000000000201008040201008040201,12⟩,
  ⟨[14,14],0xc51c9,0x15040140000000000000000000000000000000000000000000000015028140201000000000000000000000000000000000000000000015028040201008040000000000000000000000000000000000000001008040201008040201,13⟩,
  ⟨[15,5],0xc51c92cd,0x1008040000000000000000000000000000000000000000000000005008040201000000000000000000000000000000000000000000002008040201008040000000000000000000000000000000000000002010040201008040201000000000000000000000000000000000001008140201008040201008040000000000000000000000000000001008040201008040201008040201,4⟩,
  ⟨[15,6],0x8418828c,0x8040000000000000000000000000000000000000000000000000008040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000008040201008040201008040000000000000000000000000000000008040201008040201008040201,5⟩,
  ⟨[15,7],0x418828c,0x8040201000000000000000000000000000000000000000000000010040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000010040201008040201008040000000000000000000000000000000008040201008040201008040201,6⟩,
  ⟨[15,8],0x418828c,0x40040201000000000000000000000000000000000000000000000040040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000040080201008040201008040000000000000000000000000000000010040201008040201008040201,7⟩,
  ⟨[15,9],0x314724b,0x140201000000000000000000000000000000000000000000000000140201008040000000000000000000000000000000000000000000140201008040201000000000000000000000000000000000000000080201008040201008040000000000000000000000000000000000040201008040201008040201,8⟩,
  ⟨[15,10],0x314724b,0x200a01000000000000000000000000000000000000000000000000200a01008040000000000000000000000000000000000000000000200a01008040201000000000000000000000000000000000000000080a01008040201008040000000000000000000000000000000001a00201008040201008040201,9⟩,
  ⟨[15,11],0x10620a,0x1005008040000000000000000000000000000000000000000000001005008040201000000000000000000000000000000000000000000405008040201008040000000000000000000000000000000000000401008040201008040201,10⟩,
  ⟨[15,12],0x10620a,0x2a05028040000000000000000000000000000000000000000000002a05028040201000000000000000000000000000000000000000001005008040201008040000000000000000000000000000000000000201008040201008040201,11⟩,
  ⟨[15,13],0xc51c9,0x15028140000000000000000000000000000000000000000000000015028140201000000000000000000000000000000000000000000015028040201008040000000000000000000000000000000000000001008040201008040201,12⟩,
  ⟨[15,14],0xc51c9,0x670401400000000000000000000000000000000000000000000000660a8140a010000000000000000000000000000000000000000000650a8140201008040000000000000000000000000000000000000001008040201008040201,13⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,15],0x441ca,0x1900000000000000000000000000000000000000000000000000318540a05000000000000000000000000000000000000000000062309800a0100804000000000000000000000000000000000000be02008040201008040201,14⟩,
  ⟨[16,5],0x418828c,0x8040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000010140201008040201008040000000000000000000000000000000008040201008040201008040201,4⟩,
  ⟨[16,6],0x418828c,0x8040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000008140201008040201008040000000000000000000000000000000008040201008040201008040201,5⟩,
  ⟨[16,7],0x418828c,0x8040201000000000000000000000000000000000000000000000010040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000010040201008040201008040000000000000000000000000000000008040201008040201008040201,6⟩,
  ⟨[16,8],0x314724b,0x40201000000000000000000000000000000000000000000000000040201008040000000000000000000000000000000000000000000040201008040201000000000000000000000000000000000000000080201008040201008040000000000000000000000000000000000040201008040201008040201,7⟩,
  ⟨[16,9],0x10620a,0x201008040000000000000000000000000000000000000000000000201008040201000000000000000000000000000000000000000000201008040201008040000000000000000000000000000000000000201008040201008040201,8⟩,
  ⟨[16,10],0x10620a,0x1001008040000000000000000000000000000000000000000000000a01008040201000000000000000000000000000000000000000000a01008040201008040000000000000000000000000000000000000201008040201008040201,9⟩,
  ⟨[16,11],0x10620a,0x1005008040000000000000000000000000000000000000000000001005008040201000000000000000000000000000000000000000000405008040201008040000000000000000000000000000000000000401008040201008040201,10⟩,
  ⟨[16,12],0x8,0x8040201008040201,11⟩,
  ⟨[16,13],0x8,0x8040201008040201,12⟩,
  ⟨[16,14],0x7,0x40201008040201,13⟩,
  ⟨[16,15],0x7,0x40201008040201,14⟩,
  ⟨[16,16],0x7,0x40201008040201,15⟩,
  ⟨[17,5],0x418828c,0x8040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000010140201008040201008040000000000000000000000000000000008040201008040201008040201,4⟩,
  ⟨[17,6],0x418828c,0x8040201000000000000000000000000000000000000000000000028040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000040140201008040201008040000000000000000000000000000000010040201008040201008040201,5⟩,
  ⟨[17,7],0x14724b,0x40201008040000000000000000000000000000000000000000000140201008040201000000000000000000000000000000000000000080201008040201008040000000000000000000000000000000000080201008040201008040201,6⟩]
def gateData6 : Array RowGate := #[
  ⟨[17,8],0x9,0x1008040201008040201,7⟩,
  ⟨[17,9],0x9,0x1008040201008040201,8⟩,
  ⟨[17,10],0x8,0x8040201008040201,9⟩,
  ⟨[17,11],0x8,0x8040201008040201,10⟩,
  ⟨[17,12],0x8,0x8040201008040201,11⟩,
  ⟨[17,13],0x7,0x40201008040201,12⟩,
  ⟨[17,14],0x7,0x40201008040201,13⟩,
  ⟨[17,15],0x7,0x40201008040201,14⟩,
  ⟨[17,16],0x6,0x201008040201,15⟩,
  ⟨[17,17],0x6,0x201008040201,16⟩,
  ⟨[18,5],0xa,0x201008040201008040201,4⟩,
  ⟨[18,6],0x9,0x1008040201008040201,5⟩,
  ⟨[18,7],0x9,0x1008040201008040201,6⟩,
  ⟨[18,8],0x9,0x1008040201008040201,7⟩,
  ⟨[18,9],0x8,0x8040201008040201,8⟩,
  ⟨[18,10],0x8,0x8040201008040201,9⟩]
def gateData7 : Array RowGate := #[
  ⟨[18,11],0x8,0x8040201008040201,10⟩,
  ⟨[18,12],0x7,0x40201008040201,11⟩,
  ⟨[18,13],0x7,0x40201008040201,12⟩,
  ⟨[18,14],0x7,0x40201008040201,13⟩,
  ⟨[18,15],0x6,0x201008040201,14⟩,
  ⟨[18,16],0x6,0x201008040201,15⟩,
  ⟨[18,17],0x6,0x201008040201,16⟩,
  ⟨[18,18],0x6,0x201008040201,17⟩,
  ⟨[19,4],0xa,0x201008040201008040201,3⟩,
  ⟨[19,5],0x9,0x1008040201008040201,4⟩,
  ⟨[19,6],0x9,0x1008040201008040201,5⟩,
  ⟨[19,7],0x9,0x1008040201008040201,6⟩,
  ⟨[19,8],0x8,0x8040201008040201,7⟩,
  ⟨[19,9],0x8,0x8040201008040201,8⟩,
  ⟨[19,10],0x8,0x8040201008040201,9⟩,
  ⟨[19,11],0x7,0x40201008040201,10⟩]
def gateData8 : Array RowGate := #[
  ⟨[19,12],0x7,0x40201008040201,11⟩,
  ⟨[19,13],0x7,0x40201008040201,12⟩,
  ⟨[19,14],0x6,0x201008040201,13⟩,
  ⟨[19,15],0x6,0x201008040201,14⟩,
  ⟨[19,16],0x6,0x201008040201,15⟩,
  ⟨[19,17],0x6,0x201008040201,16⟩,
  ⟨[19,18],0x5,0x1008040201,17⟩,
  ⟨[19,19],0x1,0x1,18⟩,
  ⟨[20,4],0x9,0x1008040201008040201,3⟩,
  ⟨[20,5],0x9,0x1008040201008040201,4⟩,
  ⟨[20,6],0x9,0x1008040201008040201,5⟩,
  ⟨[20,7],0x8,0x8040201008040201,6⟩,
  ⟨[20,8],0x8,0x8040201008040201,7⟩,
  ⟨[20,9],0x8,0x8040201008040201,8⟩,
  ⟨[20,10],0x7,0x40201008040201,9⟩,
  ⟨[20,11],0x7,0x40201008040201,10⟩]
def gateData9 : Array RowGate := #[
  ⟨[20,12],0x7,0x40201008040201,11⟩,
  ⟨[20,13],0x6,0x201008040201,12⟩,
  ⟨[20,14],0x6,0x201008040201,13⟩,
  ⟨[20,15],0x6,0x201008040201,14⟩,
  ⟨[20,16],0x1,0x1,15⟩,
  ⟨[20,17],0x1,0x1,16⟩,
  ⟨[20,18],0x1,0x1,17⟩,
  ⟨[20,19],0x1,0x1,18⟩,
  ⟨[20,20],0x1,0x1,19⟩,
  ⟨[21,4],0x9,0x1008040201008040201,3⟩,
  ⟨[21,5],0x9,0x1008040201008040201,4⟩,
  ⟨[21,6],0x8,0x8040201008040201,5⟩,
  ⟨[21,7],0x8,0x8040201008040201,6⟩,
  ⟨[21,8],0x8,0x8040201008040201,7⟩,
  ⟨[21,9],0x7,0x40201008040201,8⟩,
  ⟨[21,10],0x7,0x40201008040201,9⟩]
def gateData10 : Array RowGate := #[
  ⟨[21,11],0x7,0x40201008040201,10⟩,
  ⟨[21,12],0x6,0x201008040201,11⟩,
  ⟨[21,13],0x1,0x1,12⟩,
  ⟨[21,14],0x1,0x1,13⟩,
  ⟨[21,15],0x1,0x1,14⟩,
  ⟨[21,16],0x1,0x1,15⟩,
  ⟨[21,17],0x1,0x1,16⟩,
  ⟨[21,18],0x1,0x1,17⟩,
  ⟨[21,19],0x1,0x1,18⟩,
  ⟨[21,20],0x1,0x1,19⟩,
  ⟨[21,21],0x1,0x1,20⟩,
  ⟨[22,4],0x9,0x1008040201008040201,3⟩,
  ⟨[22,5],0x8,0x8040201008040201,4⟩,
  ⟨[22,6],0x8,0x8040201008040201,5⟩,
  ⟨[22,7],0x8,0x8040201008040201,6⟩,
  ⟨[22,8],0x7,0x40201008040201,7⟩]
def gateData11 : Array RowGate := #[
  ⟨[22,9],0x7,0x40201008040201,8⟩,
  ⟨[22,10],0x1,0x1,9⟩,
  ⟨[22,11],0x1,0x1,10⟩,
  ⟨[22,12],0x1,0x1,11⟩,
  ⟨[22,13],0x1,0x1,12⟩,
  ⟨[22,14],0x1,0x1,13⟩,
  ⟨[22,15],0x1,0x1,14⟩,
  ⟨[22,16],0x1,0x1,15⟩,
  ⟨[22,17],0x1,0x1,16⟩,
  ⟨[22,18],0x1,0x1,17⟩,
  ⟨[22,19],0x1,0x1,18⟩,
  ⟨[22,20],0x1,0x1,19⟩,
  ⟨[22,21],0x1,0x1,20⟩,
  ⟨[22,22],0x1,0x1,21⟩,
  ⟨[23,4],0x8,0x8040201008040201,3⟩,
  ⟨[23,5],0x8,0x8040201008040201,4⟩]
def gateData12 : Array RowGate := #[
  ⟨[23,6],0x8,0x8040201008040201,5⟩,
  ⟨[23,7],0x1,0x1,6⟩,
  ⟨[23,8],0x1,0x1,7⟩,
  ⟨[23,9],0x1,0x1,8⟩,
  ⟨[23,10],0x1,0x1,9⟩,
  ⟨[23,11],0x1,0x1,10⟩,
  ⟨[23,12],0x1,0x1,11⟩,
  ⟨[23,13],0x1,0x1,12⟩,
  ⟨[23,14],0x1,0x1,13⟩,
  ⟨[23,15],0x1,0x1,14⟩,
  ⟨[23,16],0x1,0x1,15⟩,
  ⟨[23,17],0x1,0x1,16⟩,
  ⟨[23,18],0x1,0x1,17⟩,
  ⟨[23,19],0x1,0x1,18⟩,
  ⟨[23,20],0x1,0x1,19⟩,
  ⟨[23,21],0x1,0x1,20⟩]
def gateData13 : Array RowGate := #[
  ⟨[23,22],0x1,0x1,21⟩,
  ⟨[23,23],0x1,0x1,22⟩,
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
  ⟨[24,16],0x1,0x1,15⟩,
  ⟨[24,17],0x1,0x1,16⟩]
def gateData14 : Array RowGate := #[
  ⟨[24,18],0x1,0x1,17⟩,
  ⟨[24,19],0x1,0x1,18⟩,
  ⟨[24,20],0x1,0x1,19⟩,
  ⟨[24,21],0x1,0x1,20⟩,
  ⟨[24,22],0x1,0x1,21⟩,
  ⟨[24,23],0x1,0x1,22⟩,
  ⟨[24,24],0x1,0x1,23⟩,
  ⟨[25,3],0x1,0x1,2⟩,
  ⟨[25,4],0x1,0x1,3⟩,
  ⟨[25,5],0x1,0x1,4⟩,
  ⟨[25,6],0x1,0x1,5⟩,
  ⟨[25,7],0x1,0x1,6⟩,
  ⟨[25,8],0x1,0x1,7⟩,
  ⟨[25,9],0x1,0x1,8⟩,
  ⟨[25,10],0x1,0x1,9⟩,
  ⟨[25,11],0x1,0x1,10⟩]
def gateData15 : Array RowGate := #[
  ⟨[25,12],0x1,0x1,11⟩,
  ⟨[25,13],0x1,0x1,12⟩,
  ⟨[25,14],0x1,0x1,13⟩,
  ⟨[25,15],0x1,0x1,14⟩,
  ⟨[25,16],0x1,0x1,15⟩,
  ⟨[25,17],0x1,0x1,16⟩,
  ⟨[25,18],0x1,0x1,17⟩,
  ⟨[25,19],0x1,0x1,18⟩,
  ⟨[25,20],0x1,0x1,19⟩,
  ⟨[25,21],0x1,0x1,20⟩,
  ⟨[25,22],0x1,0x1,21⟩,
  ⟨[25,23],0x1,0x1,22⟩,
  ⟨[25,24],0x1,0x1,23⟩,
  ⟨[25,25],0x1,0x1,24⟩,
  ⟨[26,3],0x1,0x1,2⟩,
  ⟨[26,4],0x1,0x1,3⟩]
def gateData16 : Array RowGate := #[
  ⟨[26,5],0x1,0x1,4⟩,
  ⟨[26,6],0x1,0x1,5⟩,
  ⟨[26,7],0x1,0x1,6⟩,
  ⟨[26,8],0x1,0x1,7⟩,
  ⟨[26,9],0x1,0x1,8⟩,
  ⟨[26,10],0x1,0x1,9⟩,
  ⟨[26,11],0x1,0x1,10⟩,
  ⟨[26,12],0x1,0x1,11⟩,
  ⟨[26,13],0x1,0x1,12⟩,
  ⟨[26,14],0x1,0x1,13⟩,
  ⟨[26,15],0x1,0x1,14⟩,
  ⟨[26,16],0x1,0x1,15⟩,
  ⟨[26,17],0x1,0x1,16⟩,
  ⟨[26,18],0x1,0x1,17⟩,
  ⟨[26,19],0x1,0x1,18⟩,
  ⟨[26,20],0x1,0x1,19⟩]
def gateData17 : Array RowGate := #[
  ⟨[26,21],0x1,0x1,20⟩,
  ⟨[26,22],0x1,0x1,21⟩,
  ⟨[26,23],0x1,0x1,22⟩,
  ⟨[27,3],0x1,0x1,2⟩,
  ⟨[27,4],0x1,0x1,3⟩,
  ⟨[27,5],0x1,0x1,4⟩,
  ⟨[27,6],0x1,0x1,5⟩,
  ⟨[27,7],0x1,0x1,6⟩,
  ⟨[27,8],0x1,0x1,7⟩,
  ⟨[27,9],0x1,0x1,8⟩,
  ⟨[27,10],0x1,0x1,9⟩,
  ⟨[27,11],0x1,0x1,10⟩,
  ⟨[27,12],0x1,0x1,11⟩,
  ⟨[27,13],0x1,0x1,12⟩,
  ⟨[27,14],0x1,0x1,13⟩,
  ⟨[27,15],0x1,0x1,14⟩]
def gateData18 : Array RowGate := #[
  ⟨[27,16],0x1,0x1,15⟩,
  ⟨[27,17],0x1,0x1,16⟩,
  ⟨[27,18],0x1,0x1,17⟩,
  ⟨[27,19],0x1,0x1,18⟩,
  ⟨[27,20],0x1,0x1,19⟩,
  ⟨[27,21],0x1,0x1,20⟩,
  ⟨[28,3],0x1,0x1,2⟩,
  ⟨[28,4],0x1,0x1,3⟩,
  ⟨[28,5],0x1,0x1,4⟩,
  ⟨[28,6],0x1,0x1,5⟩,
  ⟨[28,7],0x1,0x1,6⟩,
  ⟨[28,8],0x1,0x1,7⟩,
  ⟨[28,9],0x1,0x1,8⟩,
  ⟨[28,10],0x1,0x1,9⟩,
  ⟨[28,11],0x1,0x1,10⟩,
  ⟨[28,12],0x1,0x1,11⟩]
def gateData19 : Array RowGate := #[
  ⟨[28,13],0x1,0x1,12⟩,
  ⟨[28,14],0x1,0x1,13⟩,
  ⟨[28,15],0x1,0x1,14⟩,
  ⟨[28,16],0x1,0x1,15⟩,
  ⟨[28,17],0x1,0x1,16⟩,
  ⟨[28,18],0x1,0x1,17⟩,
  ⟨[28,19],0x1,0x1,18⟩,
  ⟨[29,3],0x1,0x1,2⟩,
  ⟨[29,4],0x1,0x1,3⟩,
  ⟨[29,5],0x1,0x1,4⟩,
  ⟨[29,6],0x1,0x1,5⟩,
  ⟨[29,7],0x1,0x1,6⟩,
  ⟨[29,8],0x1,0x1,7⟩,
  ⟨[29,9],0x1,0x1,8⟩,
  ⟨[29,10],0x1,0x1,9⟩,
  ⟨[29,11],0x1,0x1,10⟩]
def gateData20 : Array RowGate := #[
  ⟨[29,12],0x1,0x1,11⟩,
  ⟨[29,13],0x1,0x1,12⟩,
  ⟨[29,14],0x1,0x1,13⟩,
  ⟨[29,15],0x1,0x1,14⟩,
  ⟨[29,16],0x1,0x1,15⟩,
  ⟨[29,17],0x1,0x1,16⟩,
  ⟨[30,3],0x1,0x1,2⟩,
  ⟨[30,4],0x1,0x1,3⟩,
  ⟨[30,5],0x1,0x1,4⟩,
  ⟨[30,6],0x1,0x1,5⟩,
  ⟨[30,7],0x1,0x1,6⟩,
  ⟨[30,8],0x1,0x1,7⟩,
  ⟨[30,9],0x1,0x1,8⟩,
  ⟨[30,10],0x1,0x1,9⟩,
  ⟨[30,11],0x1,0x1,10⟩,
  ⟨[30,12],0x1,0x1,11⟩]
def gateData21 : Array RowGate := #[
  ⟨[30,13],0x1,0x1,12⟩,
  ⟨[30,14],0x1,0x1,13⟩,
  ⟨[30,15],0x1,0x1,14⟩,
  ⟨[31,3],0x1,0x1,2⟩,
  ⟨[31,4],0x1,0x1,3⟩,
  ⟨[31,5],0x1,0x1,4⟩,
  ⟨[31,6],0x1,0x1,5⟩,
  ⟨[31,7],0x1,0x1,6⟩,
  ⟨[31,8],0x1,0x1,7⟩,
  ⟨[31,9],0x1,0x1,8⟩,
  ⟨[31,10],0x1,0x1,9⟩,
  ⟨[31,11],0x1,0x1,10⟩,
  ⟨[31,12],0x1,0x1,11⟩,
  ⟨[31,13],0x1,0x1,12⟩,
  ⟨[32,3],0x1,0x1,2⟩,
  ⟨[32,4],0x1,0x1,3⟩]
def gateData22 : Array RowGate := #[
  ⟨[32,5],0x1,0x1,4⟩,
  ⟨[32,6],0x1,0x1,5⟩,
  ⟨[32,7],0x1,0x1,6⟩,
  ⟨[32,8],0x1,0x1,7⟩,
  ⟨[32,9],0x1,0x1,8⟩,
  ⟨[32,10],0x1,0x1,9⟩,
  ⟨[32,11],0x1,0x1,10⟩,
  ⟨[33,3],0x1,0x1,2⟩,
  ⟨[33,4],0x1,0x1,3⟩,
  ⟨[33,5],0x1,0x1,4⟩,
  ⟨[33,6],0x1,0x1,5⟩,
  ⟨[33,7],0x1,0x1,6⟩,
  ⟨[33,8],0x1,0x1,7⟩,
  ⟨[33,9],0x1,0x1,8⟩,
  ⟨[34,3],0x1,0x1,2⟩,
  ⟨[34,4],0x1,0x1,3⟩]
def gateData23 : Array RowGate := #[
  ⟨[34,5],0x1,0x1,4⟩,
  ⟨[34,6],0x1,0x1,5⟩,
  ⟨[34,7],0x1,0x1,6⟩,
  ⟨[35,3],0x1,0x1,2⟩,
  ⟨[35,4],0x1,0x1,3⟩,
  ⟨[35,5],0x1,0x1,4⟩,
  ⟨[36,3],0x1,0x1,2⟩,
  ⟨[38,37],0x1,0x1,36⟩,
  ⟨[39,36],0x1,0x1,35⟩,
  ⟨[40,35],0x1,0x1,34⟩,
  ⟨[41,34],0x1,0x1,33⟩,
  ⟨[42,33],0x1,0x1,32⟩,
  ⟨[43,32],0x1,0x1,31⟩,
  ⟨[44,31],0x1,0x1,30⟩,
  ⟨[45,30],0x1,0x1,29⟩,
  ⟨[46,29],0x1,0x1,28⟩]
def gateData24 : Array RowGate := #[
  ⟨[47,28],0x1,0x1,27⟩,
  ⟨[48,27],0x1,0x1,26⟩,
  ⟨[49,26],0x1,0x1,25⟩,
  ⟨[50,25],0x1,0x1,24⟩,
  ⟨[51,24],0x1,0x1,23⟩,
  ⟨[52,23],0x1,0x1,22⟩,
  ⟨[53,22],0x1,0x1,21⟩,
  ⟨[54,21],0x1,0x1,20⟩,
  ⟨[55,20],0x1,0x1,19⟩,
  ⟨[56,19],0x1,0x1,18⟩,
  ⟨[57,18],0x1,0x1,17⟩,
  ⟨[58,17],0x1,0x1,16⟩,
  ⟨[59,16],0x1,0x1,15⟩,
  ⟨[60,15],0x1,0x1,14⟩,
  ⟨[61,14],0x1,0x1,13⟩,
  ⟨[62,13],0x1,0x1,12⟩]
def gateData25 : Array RowGate := #[
  ⟨[63,12],0x1,0x1,11⟩,
  ⟨[64,11],0x1,0x1,10⟩,
  ⟨[65,10],0x1,0x1,9⟩,
  ⟨[66,9],0x1,0x1,8⟩,
  ⟨[67,8],0x1,0x1,7⟩,
  ⟨[68,7],0x1,0x1,6⟩,
  ⟨[69,6],0x1,0x1,5⟩,
  ⟨[70,5],0x1,0x1,4⟩,
  ⟨[71,4],0x1,0x1,3⟩,
  ⟨[72,3],0x1,0x1,2⟩,
  ⟨[73,2],0x1,0x1,1⟩,
  ⟨[9,9,9],0xc624c,0xb0301800000000000000000000000000000000000000000000046230582c160b0000000000000000000000000000000000000017846140a05028140582c0000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[10,9,9],0x8520b,0x48240000000000000000000000000000000000000000000000024058180c060000000000000000000000000000000000000000046140582c160b0582c0000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[10,10,8],0x8624b,0x4824000000000000000000000000000000000000000000000ba0b058180c060000000000000000000000000000000000000008c28140582c160b0582c0000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[10,10,9],0x4520a,0x2400000000000000000000000000000000000000000000000380582c0c060000000000000000000000000000000000000000046140a02c160b0582c0000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[10,10,10],0x41ca,0x1c02c160600000000000000000000000000000000000000000002311850160b0582c0000000000000000000000000000000000000000000000000000000000,41⟩]
def gateData26 : Array RowGate := #[
  ⟨[11,9,9],0x4520a,0x5800000000000000000000000000000000000000000000000430301812090000000000000000000000000000000000000000070240582c1606030180000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[11,10,8],0x4520a,0x5800000000000000000000000000000000000000000000000430301812090000000000000000000000000000000000000000048240582c1606030180000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[11,10,9],0x41ca,0x30180c090000000000000000000000000000000000000000000240582c160b030180000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[11,10,10],0x3189,0x180c060000000000000000000000000000000000000000000001202c160b058180000000000000000000000000000000000000003000000000000000000,41⟩,
  ⟨[11,11,7],0x4520a,0x58000000000000000000000000000000000000000000000004303018120900000000000000000000000000000000000000000700b0582c1606030180000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[11,11,8],0x4520a,0x580000000000000000000000000000000000000000000000043030180c090000000000000000000000000000000000000000070240582c160b030180000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[11,11,9],0x4189,0x120180c060000000000000000000000000000000000000000000001202c160b058180000000000000000000000000000000000000000000000000000000000,44⟩,
  ⟨[11,11,10],0x3189,0x900c060000000000000000000000000000000000000000000001182c160b0582c0000000000000000000000000000000000000003000000000000000000,45⟩,
  ⟨[11,11,11],0x3148,0x900c060000000000000000000000000000000000000000000000008c160b0582c0000000000000000000000000000000000000000018000000000000000,46⟩,
  ⟨[12,9,9],0x418a,0x290241216000000000000000000000000000000000000000000000170180c06030240000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[12,10,8],0x418a,0x48241216000000000000000000000000000000000000000000000030180c06030240000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[12,10,9],0x3189,0x241209000000000000000000000000000000000000000000000058180c06030180000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[12,10,10],0x2149,0x12090000000000000000000000000000000000000000000000002c0c06030180000000000000000000000000000000000000003000000000000000000,41⟩,
  ⟨[12,11,7],0x418a,0x290241216000000000000000000000000000000000000000000000030180c06030240000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[12,11,8],0x4189,0x170241209000000000000000000000000000000000000000000000058180c06030180000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[12,11,9],0x3189,0xb812090000000000000000000000000000000000000000000001202c0c06030180000000000000000000000000000000000000000000000000000000000,44⟩]
def gateData27 : Array RowGate := #[
  ⟨[12,11,10],0x2148,0x5c090000000000000000000000000000000000000000000000002c1606030180000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[12,11,11],0x1107,0x900000000000000000000000000000000000000000000000000160b030180000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[12,12,7],0x4189,0x170241209000000000000000000000000000000000000000000000058180c06030180000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[12,12,8],0x3189,0x2412090000000000000000000000000000000000000000000000582c0c06030180000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[12,12,9],0x2148,0x12090000000000000000000000000000000000000000000000002c1606030180000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[12,12,10],0x1107,0x900000000000000000000000000000000000000000000000000160b030180000000000000000000000000000000000000000000000000000000000,50⟩,
  ⟨[12,12,11],0x1107,0x900000000000000000000000000000000000000000000000000160b0581800000000000000000000000000000000000000000000c0000000000000,51⟩,
  ⟨[12,12,12],0x1107,0x600000000000000000000000000000000000000000000000000460b0582c00000000000000000000000000000000000000000000c0600000000000,52⟩,
  ⟨[13,9,9],0x3189,0x582c27000000000000000000000000000000000000000000000170180c09048240000000000000000000000000000000000000003000000000000000000,38⟩,
  ⟨[13,10,8],0x3189,0x582c27000000000000000000000000000000000000000000000030180c09048240000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[13,10,9],0x2149,0x2c16000000000000000000000000000000000000000000000000180c06048240000000000000000000000000000000000000003000000000000000000,40⟩,
  ⟨[13,10,10],0x148,0xb80c060302400000000000000000000000000000000000000000180c0000000000000,41⟩,
  ⟨[13,11,7],0x3189,0x582c27000000000000000000000000000000000000000000000030180c09048240000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[13,11,8],0x3189,0x1202c16000000000000000000000000000000000000000000000170180c06048240000000000000000000000000000000000000003000000000000000000,43⟩,
  ⟨[13,11,9],0x2148,0x2c16000000000000000000000000000000000000000000000000180c06030240000000000000000000000000000000000000000018000000000000000,44⟩,
  ⟨[13,11,10],0x1107,0x16000000000000000000000000000000000000000000000000000c060301800000000000000000000000000000000000000000000c0000000000000,45⟩]
def gateData28 : Array RowGate := #[
  ⟨[13,11,11],0x1107,0x16000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[13,12,7],0x3189,0x1202c16000000000000000000000000000000000000000000000170180c06048240000000000000000000000000000000000000003000000000000000000,47⟩,
  ⟨[13,12,8],0x2148,0x2c16000000000000000000000000000000000000000000000000180c06030240000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[13,12,9],0x1107,0x16000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[13,12,10],0x108,0xc06030180000000000000000000000000000000000000000018000000000000000,50⟩,
  ⟨[13,12,11],0x1107,0x90000000000000000000000000000000000000000000000000016060301800000000000000000000000000000000000000000000c0000000000000,51⟩,
  ⟨[13,12,12],0x5,0x0,52⟩,
  ⟨[13,13,6],0x3189,0x1202c16000000000000000000000000000000000000000000000030180c06048240000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[13,13,7],0x2148,0x2c16000000000000000000000000000000000000000000000000180c06030240000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[13,13,8],0x1107,0x16000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[13,13,9],0x1107,0x16000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000000000000000000,56⟩,
  ⟨[13,13,10],0x1107,0x9000000000000000000000000000000000000000000000000001606030180000000000000000000000000000000000000000000000000000000000,57⟩,
  ⟨[13,13,11],0x5,0x0,58⟩,
  ⟨[13,13,12],0x5,0x0,59⟩,
  ⟨[13,13,13],0x5,0x0,60⟩,
  ⟨[14,9,9],0x2148,0x4e47000000000000000000000000000000000000000000000000241209048580000000000000000000000000000000000000000000000000000000000,38⟩]
def gateData29 : Array RowGate := #[
  ⟨[14,10,8],0x2148,0x4e47000000000000000000000000000000000000000000000000241209048580000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[14,10,9],0x148,0x241209048240000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[14,10,10],0x6,0x0,41⟩,
  ⟨[14,11,7],0x2148,0x4e47000000000000000000000000000000000000000000000000241209048580000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[14,11,8],0x2148,0x4e27000000000000000000000000000000000000000000000000241209048240000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[14,11,9],0x6,0x0,44⟩,
  ⟨[14,11,10],0x6,0x0,45⟩,
  ⟨[14,11,11],0x6,0x0,46⟩,
  ⟨[14,12,7],0x2148,0xb827000000000000000000000000000000000000000000000000241209048240000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[14,12,8],0x6,0x0,48⟩,
  ⟨[14,12,9],0x6,0x0,49⟩,
  ⟨[14,12,10],0x6,0x0,50⟩,
  ⟨[14,12,11],0x5,0x0,51⟩,
  ⟨[14,12,12],0x5,0x0,52⟩,
  ⟨[14,13,6],0x2148,0x4e27000000000000000000000000000000000000000000000000241209048240000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[14,13,7],0x6,0x0,54⟩]
def gateData30 : Array RowGate := #[
  ⟨[14,13,8],0x6,0x0,55⟩,
  ⟨[14,13,9],0x6,0x0,56⟩,
  ⟨[14,13,10],0x5,0x0,57⟩,
  ⟨[14,13,11],0x5,0x0,58⟩,
  ⟨[14,13,12],0x5,0x0,59⟩,
  ⟨[14,13,13],0x5,0x0,60⟩,
  ⟨[14,14,6],0x6,0x0,61⟩,
  ⟨[14,14,7],0x6,0x0,62⟩,
  ⟨[14,14,8],0x6,0x0,63⟩,
  ⟨[14,14,9],0x5,0x0,64⟩,
  ⟨[14,14,10],0x5,0x0,65⟩,
  ⟨[14,14,11],0x5,0x0,66⟩,
  ⟨[14,14,12],0x5,0x0,67⟩,
  ⟨[14,14,13],0x4,0x0,68⟩,
  ⟨[14,14,14],0x4,0x0,69⟩,
  ⟨[15,9,9],0x6,0x0,38⟩]
def gateData31 : Array RowGate := #[
  ⟨[15,10,8],0x6,0x0,39⟩,
  ⟨[15,10,9],0x6,0x0,40⟩,
  ⟨[15,10,10],0x6,0x0,41⟩,
  ⟨[15,11,7],0x6,0x0,42⟩,
  ⟨[15,11,8],0x6,0x0,43⟩,
  ⟨[15,11,9],0x6,0x0,44⟩,
  ⟨[15,11,10],0x6,0x0,45⟩,
  ⟨[15,11,11],0x5,0x0,46⟩,
  ⟨[15,12,7],0x6,0x0,47⟩,
  ⟨[15,12,8],0x6,0x0,48⟩,
  ⟨[15,12,9],0x6,0x0,49⟩,
  ⟨[15,12,10],0x5,0x0,50⟩,
  ⟨[15,12,11],0x5,0x0,51⟩,
  ⟨[15,12,12],0x5,0x0,52⟩,
  ⟨[15,13,6],0x6,0x0,53⟩,
  ⟨[15,13,7],0x6,0x0,54⟩]
def gateData32 : Array RowGate := #[
  ⟨[15,13,8],0x6,0x0,55⟩,
  ⟨[15,13,9],0x5,0x0,56⟩,
  ⟨[15,13,10],0x5,0x0,57⟩,
  ⟨[15,13,11],0x5,0x0,58⟩,
  ⟨[15,13,12],0x5,0x0,59⟩,
  ⟨[15,13,13],0x4,0x0,60⟩,
  ⟨[15,14,6],0x6,0x0,61⟩,
  ⟨[15,14,7],0x6,0x0,62⟩,
  ⟨[15,14,8],0x5,0x0,63⟩,
  ⟨[15,14,9],0x5,0x0,64⟩,
  ⟨[15,14,10],0x5,0x0,65⟩,
  ⟨[15,14,11],0x5,0x0,66⟩,
  ⟨[15,14,12],0x4,0x0,67⟩,
  ⟨[15,14,13],0x4,0x0,68⟩,
  ⟨[15,14,14],0x4,0x0,69⟩,
  ⟨[15,15,5],0x6,0x0,70⟩]
def gateData33 : Array RowGate := #[
  ⟨[15,15,6],0x6,0x0,71⟩,
  ⟨[15,15,7],0x5,0x0,72⟩,
  ⟨[15,15,8],0x5,0x0,73⟩,
  ⟨[15,15,9],0x5,0x0,74⟩,
  ⟨[15,15,10],0x5,0x0,75⟩,
  ⟨[15,15,11],0x4,0x0,76⟩,
  ⟨[15,15,12],0x4,0x0,77⟩,
  ⟨[15,15,13],0x4,0x0,78⟩,
  ⟨[15,15,14],0x4,0x0,79⟩,
  ⟨[15,15,15],0x4,0x18000000,80⟩,
  ⟨[16,9,9],0x6,0x0,38⟩,
  ⟨[16,10,8],0x6,0x0,39⟩,
  ⟨[16,10,9],0x6,0x0,40⟩,
  ⟨[16,10,10],0x6,0x0,41⟩,
  ⟨[16,11,7],0x6,0x0,42⟩,
  ⟨[16,11,8],0x6,0x0,43⟩]
def gateData34 : Array RowGate := #[
  ⟨[16,11,9],0x6,0x0,44⟩,
  ⟨[16,11,10],0x5,0x0,45⟩,
  ⟨[16,11,11],0x5,0x0,46⟩,
  ⟨[16,12,7],0x6,0x0,47⟩,
  ⟨[16,12,8],0x6,0x0,48⟩,
  ⟨[16,12,9],0x5,0x0,49⟩,
  ⟨[16,12,10],0x5,0x0,50⟩,
  ⟨[16,12,11],0x5,0x0,51⟩,
  ⟨[16,12,12],0x5,0x0,52⟩,
  ⟨[16,13,6],0x6,0x0,53⟩,
  ⟨[16,13,7],0x6,0x0,54⟩,
  ⟨[16,13,8],0x5,0x0,55⟩,
  ⟨[16,13,9],0x5,0x0,56⟩,
  ⟨[16,13,10],0x5,0x0,57⟩,
  ⟨[16,13,11],0x5,0x0,58⟩,
  ⟨[16,13,12],0x4,0x0,59⟩]
def gateData35 : Array RowGate := #[
  ⟨[16,13,13],0x4,0x0,60⟩,
  ⟨[16,14,6],0x6,0x0,61⟩,
  ⟨[16,14,7],0x5,0x0,62⟩,
  ⟨[16,14,8],0x5,0x0,63⟩,
  ⟨[16,14,9],0x5,0x0,64⟩,
  ⟨[16,14,10],0x5,0x0,65⟩,
  ⟨[16,14,11],0x4,0x0,66⟩,
  ⟨[16,14,12],0x4,0x0,67⟩,
  ⟨[16,14,13],0x4,0x0,68⟩,
  ⟨[16,14,14],0x1,0x0,69⟩,
  ⟨[16,15,5],0x6,0x0,70⟩,
  ⟨[16,15,6],0x5,0x0,71⟩,
  ⟨[16,15,7],0x5,0x0,72⟩,
  ⟨[16,15,8],0x5,0x0,73⟩,
  ⟨[16,15,9],0x5,0x0,74⟩,
  ⟨[16,15,10],0x4,0x0,75⟩]
def gateData36 : Array RowGate := #[
  ⟨[16,15,11],0x4,0x0,76⟩,
  ⟨[16,15,12],0x4,0x0,77⟩,
  ⟨[16,15,13],0x1,0x0,78⟩,
  ⟨[16,15,14],0x1,0x0,79⟩,
  ⟨[16,15,15],0x1,0x0,80⟩,
  ⟨[16,16,5],0x5,0x0,81⟩,
  ⟨[16,16,6],0x5,0x0,82⟩,
  ⟨[16,16,7],0x5,0x0,83⟩,
  ⟨[16,16,8],0x5,0x0,84⟩,
  ⟨[16,16,9],0x4,0x0,85⟩,
  ⟨[16,16,10],0x4,0x0,86⟩,
  ⟨[16,16,11],0x4,0x0,87⟩,
  ⟨[16,16,12],0x1,0x0,88⟩,
  ⟨[16,16,13],0x1,0x0,89⟩,
  ⟨[16,16,14],0x1,0x0,90⟩,
  ⟨[16,16,15],0x1,0x0,91⟩]
def gateData37 : Array RowGate := #[
  ⟨[16,16,16],0x1,0x0,92⟩,
  ⟨[17,9,9],0x6,0x0,38⟩,
  ⟨[17,10,8],0x6,0x0,39⟩,
  ⟨[17,10,9],0x6,0x0,40⟩,
  ⟨[17,10,10],0x5,0x0,41⟩,
  ⟨[17,11,7],0x6,0x0,42⟩,
  ⟨[17,11,8],0x6,0x0,43⟩,
  ⟨[17,11,9],0x5,0x0,44⟩,
  ⟨[17,11,10],0x5,0x0,45⟩,
  ⟨[17,11,11],0x5,0x0,46⟩,
  ⟨[17,12,7],0x6,0x0,47⟩,
  ⟨[17,12,8],0x5,0x0,48⟩,
  ⟨[17,12,9],0x5,0x0,49⟩,
  ⟨[17,12,10],0x5,0x0,50⟩,
  ⟨[17,12,11],0x5,0x0,51⟩,
  ⟨[17,12,12],0x4,0x0,52⟩]
def gateData38 : Array RowGate := #[
  ⟨[17,13,6],0x6,0x0,53⟩,
  ⟨[17,13,7],0x5,0x0,54⟩,
  ⟨[17,13,8],0x5,0x0,55⟩,
  ⟨[17,13,9],0x5,0x0,56⟩,
  ⟨[17,13,10],0x5,0x0,57⟩,
  ⟨[17,13,11],0x4,0x0,58⟩,
  ⟨[17,13,12],0x1,0x0,59⟩,
  ⟨[17,13,13],0x1,0x0,60⟩,
  ⟨[17,14,6],0x5,0x0,61⟩,
  ⟨[17,14,7],0x5,0x0,62⟩,
  ⟨[17,14,8],0x5,0x0,63⟩,
  ⟨[17,14,9],0x5,0x0,64⟩,
  ⟨[17,14,10],0x4,0x0,65⟩,
  ⟨[17,14,11],0x1,0x0,66⟩,
  ⟨[17,14,12],0x1,0x0,67⟩,
  ⟨[17,14,13],0x1,0x0,68⟩]
def gateData39 : Array RowGate := #[
  ⟨[17,14,14],0x1,0x0,69⟩,
  ⟨[17,15,5],0x5,0x0,70⟩,
  ⟨[17,15,6],0x5,0x0,71⟩,
  ⟨[17,15,7],0x5,0x0,72⟩,
  ⟨[17,15,8],0x5,0x0,73⟩,
  ⟨[17,15,9],0x4,0x0,74⟩,
  ⟨[17,15,10],0x1,0x0,75⟩,
  ⟨[17,15,11],0x1,0x0,76⟩,
  ⟨[17,15,12],0x1,0x0,77⟩,
  ⟨[17,15,13],0x1,0x0,78⟩,
  ⟨[17,15,14],0x1,0x0,79⟩,
  ⟨[17,15,15],0x1,0x0,80⟩,
  ⟨[17,16,5],0x5,0x0,81⟩,
  ⟨[17,16,6],0x5,0x0,82⟩,
  ⟨[17,16,7],0x5,0x0,83⟩,
  ⟨[17,16,8],0x4,0x0,84⟩]
def gateData40 : Array RowGate := #[
  ⟨[17,16,9],0x1,0x0,85⟩,
  ⟨[17,16,10],0x1,0x0,86⟩,
  ⟨[17,16,11],0x1,0x0,87⟩,
  ⟨[17,16,12],0x1,0x0,88⟩,
  ⟨[17,16,13],0x1,0x0,89⟩,
  ⟨[17,16,14],0x1,0x0,90⟩,
  ⟨[17,16,15],0x1,0x0,91⟩,
  ⟨[17,16,16],0x1,0x0,92⟩,
  ⟨[17,17,5],0x5,0x0,93⟩,
  ⟨[17,17,6],0x5,0x0,94⟩,
  ⟨[17,17,7],0x4,0x0,95⟩,
  ⟨[17,17,8],0x1,0x0,96⟩,
  ⟨[17,17,9],0x1,0x0,97⟩,
  ⟨[17,17,10],0x1,0x0,98⟩,
  ⟨[17,17,11],0x1,0x0,99⟩,
  ⟨[17,17,12],0x1,0x0,100⟩]
def gateData41 : Array RowGate := #[
  ⟨[17,17,13],0x1,0x0,101⟩,
  ⟨[17,17,14],0x1,0x0,102⟩,
  ⟨[17,17,15],0x1,0x0,103⟩,
  ⟨[17,17,16],0x1,0x0,104⟩,
  ⟨[17,17,17],0x1,0x0,105⟩,
  ⟨[18,9,9],0x6,0x0,38⟩,
  ⟨[18,10,8],0x6,0x0,39⟩,
  ⟨[18,10,9],0x5,0x0,40⟩,
  ⟨[18,10,10],0x5,0x0,41⟩,
  ⟨[18,11,7],0x6,0x0,42⟩,
  ⟨[18,11,8],0x5,0x0,43⟩,
  ⟨[18,11,9],0x5,0x0,44⟩,
  ⟨[18,11,10],0x5,0x0,45⟩,
  ⟨[18,11,11],0x1,0x0,46⟩,
  ⟨[18,12,7],0x5,0x0,47⟩,
  ⟨[18,12,8],0x5,0x0,48⟩]
def gateData42 : Array RowGate := #[
  ⟨[18,12,9],0x5,0x0,49⟩,
  ⟨[18,12,10],0x1,0x0,50⟩,
  ⟨[18,12,11],0x1,0x0,51⟩,
  ⟨[18,12,12],0x1,0x0,52⟩,
  ⟨[18,13,6],0x5,0x0,53⟩,
  ⟨[18,13,7],0x5,0x0,54⟩,
  ⟨[18,13,8],0x5,0x0,55⟩,
  ⟨[18,13,9],0x1,0x0,56⟩,
  ⟨[18,13,10],0x1,0x0,57⟩,
  ⟨[18,13,11],0x1,0x0,58⟩,
  ⟨[18,13,12],0x1,0x0,59⟩,
  ⟨[18,13,13],0x1,0x0,60⟩,
  ⟨[18,14,6],0x5,0x0,61⟩,
  ⟨[18,14,7],0x5,0x0,62⟩,
  ⟨[18,14,8],0x1,0x0,63⟩,
  ⟨[18,14,9],0x1,0x0,64⟩]
def gateData43 : Array RowGate := #[
  ⟨[18,14,10],0x1,0x0,65⟩,
  ⟨[18,14,11],0x1,0x0,66⟩,
  ⟨[18,14,12],0x1,0x0,67⟩,
  ⟨[18,14,13],0x1,0x0,68⟩,
  ⟨[18,14,14],0x1,0x0,69⟩,
  ⟨[18,15,5],0x5,0x0,70⟩,
  ⟨[18,15,6],0x5,0x0,71⟩,
  ⟨[18,15,7],0x1,0x0,72⟩,
  ⟨[18,15,8],0x1,0x0,73⟩,
  ⟨[18,15,9],0x1,0x0,74⟩,
  ⟨[18,15,10],0x1,0x0,75⟩,
  ⟨[18,15,11],0x1,0x0,76⟩,
  ⟨[18,15,12],0x1,0x0,77⟩,
  ⟨[18,15,13],0x1,0x0,78⟩,
  ⟨[18,15,14],0x1,0x0,79⟩,
  ⟨[18,15,15],0x1,0x0,80⟩]
def gateData44 : Array RowGate := #[
  ⟨[18,16,5],0x5,0x0,81⟩,
  ⟨[18,16,6],0x1,0x0,82⟩,
  ⟨[18,16,7],0x1,0x0,83⟩,
  ⟨[18,16,8],0x1,0x0,84⟩,
  ⟨[18,16,9],0x1,0x0,85⟩,
  ⟨[18,16,10],0x1,0x0,86⟩,
  ⟨[18,16,11],0x1,0x0,87⟩,
  ⟨[18,16,12],0x1,0x0,88⟩,
  ⟨[18,16,13],0x1,0x0,89⟩,
  ⟨[18,16,14],0x1,0x0,90⟩,
  ⟨[18,16,15],0x1,0x0,91⟩,
  ⟨[18,16,16],0x1,0x0,92⟩,
  ⟨[18,17,5],0x1,0x0,93⟩,
  ⟨[18,17,6],0x1,0x0,94⟩,
  ⟨[18,17,7],0x1,0x0,95⟩,
  ⟨[18,17,8],0x1,0x0,96⟩]
def gateData45 : Array RowGate := #[
  ⟨[18,17,9],0x1,0x0,97⟩,
  ⟨[18,17,10],0x1,0x0,98⟩,
  ⟨[18,17,11],0x1,0x0,99⟩,
  ⟨[18,17,12],0x1,0x0,100⟩,
  ⟨[18,17,13],0x1,0x0,101⟩,
  ⟨[18,17,14],0x1,0x0,102⟩,
  ⟨[18,17,15],0x1,0x0,103⟩,
  ⟨[18,17,16],0x1,0x0,104⟩,
  ⟨[18,17,17],0x1,0x0,105⟩,
  ⟨[18,18,5],0x1,0x0,106⟩,
  ⟨[18,18,6],0x1,0x0,107⟩,
  ⟨[18,18,7],0x1,0x0,108⟩,
  ⟨[18,18,8],0x1,0x0,109⟩,
  ⟨[18,18,9],0x1,0x0,110⟩,
  ⟨[18,18,10],0x1,0x0,111⟩,
  ⟨[18,18,11],0x1,0x0,112⟩]
def gateData46 : Array RowGate := #[
  ⟨[18,18,12],0x1,0x0,113⟩,
  ⟨[18,18,13],0x1,0x0,114⟩,
  ⟨[18,18,14],0x1,0x0,115⟩,
  ⟨[18,18,15],0x1,0x0,116⟩,
  ⟨[18,18,16],0x1,0x0,117⟩,
  ⟨[18,18,17],0x1,0x0,118⟩,
  ⟨[18,18,18],0x1,0x0,119⟩,
  ⟨[19,9,9],0x5,0x0,38⟩,
  ⟨[19,10,8],0x5,0x0,39⟩,
  ⟨[19,10,9],0x1,0x0,40⟩,
  ⟨[19,10,10],0x1,0x0,41⟩,
  ⟨[19,11,7],0x5,0x0,42⟩,
  ⟨[19,11,8],0x1,0x0,43⟩,
  ⟨[19,11,9],0x1,0x0,44⟩,
  ⟨[19,11,10],0x1,0x0,45⟩,
  ⟨[19,11,11],0x1,0x0,46⟩]
def gateData47 : Array RowGate := #[
  ⟨[19,12,7],0x1,0x0,47⟩,
  ⟨[19,12,8],0x1,0x0,48⟩,
  ⟨[19,12,9],0x1,0x0,49⟩,
  ⟨[19,12,10],0x1,0x0,50⟩,
  ⟨[19,12,11],0x1,0x0,51⟩,
  ⟨[19,12,12],0x1,0x0,52⟩,
  ⟨[19,13,6],0x1,0x0,53⟩,
  ⟨[19,13,7],0x1,0x0,54⟩,
  ⟨[19,13,8],0x1,0x0,55⟩,
  ⟨[19,13,9],0x1,0x0,56⟩,
  ⟨[19,13,10],0x1,0x0,57⟩,
  ⟨[19,13,11],0x1,0x0,58⟩,
  ⟨[19,13,12],0x1,0x0,59⟩,
  ⟨[19,13,13],0x1,0x0,60⟩,
  ⟨[19,14,6],0x1,0x0,61⟩,
  ⟨[19,14,7],0x1,0x0,62⟩]
def gateData48 : Array RowGate := #[
  ⟨[19,14,8],0x1,0x0,63⟩,
  ⟨[19,14,9],0x1,0x0,64⟩,
  ⟨[19,14,10],0x1,0x0,65⟩,
  ⟨[19,14,11],0x1,0x0,66⟩,
  ⟨[19,14,12],0x1,0x0,67⟩,
  ⟨[19,14,13],0x1,0x0,68⟩,
  ⟨[19,14,14],0x1,0x0,69⟩,
  ⟨[19,15,5],0x1,0x0,70⟩,
  ⟨[19,15,6],0x1,0x0,71⟩,
  ⟨[19,15,7],0x1,0x0,72⟩,
  ⟨[19,15,8],0x1,0x0,73⟩,
  ⟨[19,15,9],0x1,0x0,74⟩,
  ⟨[19,15,10],0x1,0x0,75⟩,
  ⟨[19,15,11],0x1,0x0,76⟩,
  ⟨[19,15,12],0x1,0x0,77⟩,
  ⟨[19,15,13],0x1,0x0,78⟩]
def gateData49 : Array RowGate := #[
  ⟨[19,15,14],0x1,0x0,79⟩,
  ⟨[19,15,15],0x1,0x0,80⟩,
  ⟨[19,16,5],0x1,0x0,81⟩,
  ⟨[19,16,6],0x1,0x0,82⟩,
  ⟨[19,16,7],0x1,0x0,83⟩,
  ⟨[19,16,8],0x1,0x0,84⟩,
  ⟨[19,16,9],0x1,0x0,85⟩,
  ⟨[19,16,10],0x1,0x0,86⟩,
  ⟨[19,16,11],0x1,0x0,87⟩,
  ⟨[19,16,12],0x1,0x0,88⟩,
  ⟨[19,16,13],0x1,0x0,89⟩,
  ⟨[19,16,14],0x1,0x0,90⟩,
  ⟨[19,16,15],0x1,0x0,91⟩,
  ⟨[19,16,16],0x1,0x0,92⟩,
  ⟨[19,17,5],0x1,0x0,93⟩,
  ⟨[19,17,6],0x1,0x0,94⟩]
def gateData50 : Array RowGate := #[
  ⟨[19,17,7],0x1,0x0,95⟩,
  ⟨[19,17,8],0x1,0x0,96⟩,
  ⟨[19,17,9],0x1,0x0,97⟩,
  ⟨[19,17,10],0x1,0x0,98⟩,
  ⟨[19,17,11],0x1,0x0,99⟩,
  ⟨[19,17,12],0x1,0x0,100⟩,
  ⟨[19,17,13],0x1,0x0,101⟩,
  ⟨[19,17,14],0x1,0x0,102⟩,
  ⟨[19,17,15],0x1,0x0,103⟩,
  ⟨[19,17,16],0x1,0x0,104⟩,
  ⟨[19,17,17],0x1,0x0,105⟩,
  ⟨[19,18,5],0x1,0x0,106⟩,
  ⟨[19,18,6],0x1,0x0,107⟩,
  ⟨[19,18,7],0x1,0x0,108⟩,
  ⟨[19,18,8],0x1,0x0,109⟩,
  ⟨[19,18,9],0x1,0x0,110⟩]
def gateData51 : Array RowGate := #[
  ⟨[19,18,10],0x1,0x0,111⟩,
  ⟨[19,18,11],0x1,0x0,112⟩,
  ⟨[19,18,12],0x1,0x0,113⟩,
  ⟨[19,18,13],0x1,0x0,114⟩,
  ⟨[19,18,14],0x1,0x0,115⟩,
  ⟨[19,18,15],0x1,0x0,116⟩,
  ⟨[19,18,16],0x1,0x0,117⟩,
  ⟨[19,18,17],0x1,0x0,118⟩,
  ⟨[19,18,18],0x1,0x0,119⟩,
  ⟨[19,19,4],0x1,0x0,120⟩,
  ⟨[19,19,5],0x1,0x0,121⟩,
  ⟨[19,19,6],0x1,0x0,122⟩,
  ⟨[19,19,7],0x1,0x0,123⟩,
  ⟨[19,19,8],0x1,0x0,124⟩,
  ⟨[19,19,9],0x1,0x0,125⟩,
  ⟨[19,19,10],0x1,0x0,126⟩]
def gateData52 : Array RowGate := #[
  ⟨[19,19,11],0x1,0x0,127⟩,
  ⟨[19,19,12],0x1,0x0,128⟩,
  ⟨[19,19,13],0x1,0x0,129⟩,
  ⟨[19,19,14],0x1,0x0,130⟩,
  ⟨[19,19,15],0x1,0x0,131⟩,
  ⟨[19,19,16],0x1,0x0,132⟩,
  ⟨[19,19,17],0x1,0x0,133⟩,
  ⟨[19,19,18],0x1,0x0,134⟩,
  ⟨[20,9,9],0x1,0x0,38⟩,
  ⟨[20,10,8],0x1,0x0,39⟩,
  ⟨[20,10,9],0x1,0x0,40⟩,
  ⟨[20,10,10],0x1,0x0,41⟩,
  ⟨[20,11,7],0x1,0x0,42⟩,
  ⟨[20,11,8],0x1,0x0,43⟩,
  ⟨[20,11,9],0x1,0x0,44⟩,
  ⟨[20,11,10],0x1,0x0,45⟩]
def gateData53 : Array RowGate := #[
  ⟨[20,11,11],0x1,0x0,46⟩,
  ⟨[20,12,7],0x1,0x0,47⟩,
  ⟨[20,12,8],0x1,0x0,48⟩,
  ⟨[20,12,9],0x1,0x0,49⟩,
  ⟨[20,12,10],0x1,0x0,50⟩,
  ⟨[20,12,11],0x1,0x0,51⟩,
  ⟨[20,12,12],0x1,0x0,52⟩,
  ⟨[20,13,6],0x1,0x0,53⟩,
  ⟨[20,13,7],0x1,0x0,54⟩,
  ⟨[20,13,8],0x1,0x0,55⟩,
  ⟨[20,13,9],0x1,0x0,56⟩,
  ⟨[20,13,10],0x1,0x0,57⟩,
  ⟨[20,13,11],0x1,0x0,58⟩,
  ⟨[20,13,12],0x1,0x0,59⟩,
  ⟨[20,13,13],0x1,0x0,60⟩,
  ⟨[20,14,6],0x1,0x0,61⟩]
def gateData54 : Array RowGate := #[
  ⟨[20,14,7],0x1,0x0,62⟩,
  ⟨[20,14,8],0x1,0x0,63⟩,
  ⟨[20,14,9],0x1,0x0,64⟩,
  ⟨[20,14,10],0x1,0x0,65⟩,
  ⟨[20,14,11],0x1,0x0,66⟩,
  ⟨[20,14,12],0x1,0x0,67⟩,
  ⟨[20,14,13],0x1,0x0,68⟩,
  ⟨[20,14,14],0x1,0x0,69⟩,
  ⟨[20,15,5],0x1,0x0,70⟩,
  ⟨[20,15,6],0x1,0x0,71⟩,
  ⟨[20,15,7],0x1,0x0,72⟩,
  ⟨[20,15,8],0x1,0x0,73⟩,
  ⟨[20,15,9],0x1,0x0,74⟩,
  ⟨[20,15,10],0x1,0x0,75⟩,
  ⟨[20,15,11],0x1,0x0,76⟩,
  ⟨[20,15,12],0x1,0x0,77⟩]
def gateData55 : Array RowGate := #[
  ⟨[20,15,13],0x1,0x0,78⟩,
  ⟨[20,15,14],0x1,0x0,79⟩,
  ⟨[20,15,15],0x1,0x0,80⟩,
  ⟨[20,16,5],0x1,0x0,81⟩,
  ⟨[20,16,6],0x1,0x0,82⟩,
  ⟨[20,16,7],0x1,0x0,83⟩,
  ⟨[20,16,8],0x1,0x0,84⟩,
  ⟨[20,16,9],0x1,0x0,85⟩,
  ⟨[20,16,10],0x1,0x0,86⟩,
  ⟨[20,16,11],0x1,0x0,87⟩,
  ⟨[20,16,12],0x1,0x0,88⟩,
  ⟨[20,16,13],0x1,0x0,89⟩,
  ⟨[20,16,14],0x1,0x0,90⟩,
  ⟨[20,16,15],0x1,0x0,91⟩,
  ⟨[20,16,16],0x1,0x0,92⟩,
  ⟨[20,17,5],0x1,0x0,93⟩]
def gateData56 : Array RowGate := #[
  ⟨[20,17,6],0x1,0x0,94⟩,
  ⟨[20,17,7],0x1,0x0,95⟩,
  ⟨[20,17,8],0x1,0x0,96⟩,
  ⟨[20,17,9],0x1,0x0,97⟩,
  ⟨[20,17,10],0x1,0x0,98⟩,
  ⟨[20,17,11],0x1,0x0,99⟩,
  ⟨[20,17,12],0x1,0x0,100⟩,
  ⟨[20,17,13],0x1,0x0,101⟩,
  ⟨[20,17,14],0x1,0x0,102⟩,
  ⟨[20,17,15],0x1,0x0,103⟩,
  ⟨[20,17,16],0x1,0x0,104⟩,
  ⟨[20,17,17],0x1,0x0,105⟩,
  ⟨[20,18,5],0x1,0x0,106⟩,
  ⟨[20,18,6],0x1,0x0,107⟩,
  ⟨[20,18,7],0x1,0x0,108⟩,
  ⟨[20,18,8],0x1,0x0,109⟩]
def gateData57 : Array RowGate := #[
  ⟨[20,18,9],0x1,0x0,110⟩,
  ⟨[20,18,10],0x1,0x0,111⟩,
  ⟨[20,18,11],0x1,0x0,112⟩,
  ⟨[20,18,12],0x1,0x0,113⟩,
  ⟨[20,18,13],0x1,0x0,114⟩,
  ⟨[20,18,14],0x1,0x0,115⟩,
  ⟨[20,18,15],0x1,0x0,116⟩,
  ⟨[20,18,16],0x1,0x0,117⟩,
  ⟨[20,18,17],0x1,0x0,118⟩,
  ⟨[20,19,4],0x1,0x0,120⟩,
  ⟨[20,19,5],0x1,0x0,121⟩,
  ⟨[20,19,6],0x1,0x0,122⟩,
  ⟨[20,19,7],0x1,0x0,123⟩,
  ⟨[20,19,8],0x1,0x0,124⟩,
  ⟨[20,19,9],0x1,0x0,125⟩,
  ⟨[20,19,10],0x1,0x0,126⟩]
def gateData58 : Array RowGate := #[
  ⟨[20,19,11],0x1,0x0,127⟩,
  ⟨[20,19,12],0x1,0x0,128⟩,
  ⟨[20,19,13],0x1,0x0,129⟩,
  ⟨[20,19,14],0x1,0x0,130⟩,
  ⟨[20,19,15],0x1,0x0,131⟩,
  ⟨[20,19,16],0x1,0x0,132⟩,
  ⟨[20,20,4],0x1,0x0,136⟩,
  ⟨[20,20,5],0x1,0x0,137⟩,
  ⟨[20,20,6],0x1,0x0,138⟩,
  ⟨[20,20,7],0x1,0x0,139⟩,
  ⟨[20,20,8],0x1,0x0,140⟩,
  ⟨[20,20,9],0x1,0x0,141⟩,
  ⟨[20,20,10],0x1,0x0,142⟩,
  ⟨[20,20,11],0x1,0x0,143⟩,
  ⟨[20,20,12],0x1,0x0,144⟩,
  ⟨[20,20,13],0x1,0x0,145⟩]
def gateData59 : Array RowGate := #[
  ⟨[20,20,14],0x1,0x0,146⟩,
  ⟨[20,20,15],0x1,0x0,147⟩,
  ⟨[21,9,9],0x1,0x0,38⟩,
  ⟨[21,10,8],0x1,0x0,39⟩,
  ⟨[21,10,9],0x1,0x0,40⟩,
  ⟨[21,10,10],0x1,0x0,41⟩,
  ⟨[21,11,7],0x1,0x0,42⟩,
  ⟨[21,11,8],0x1,0x0,43⟩,
  ⟨[21,11,9],0x1,0x0,44⟩,
  ⟨[21,11,10],0x1,0x0,45⟩,
  ⟨[21,11,11],0x1,0x0,46⟩,
  ⟨[21,12,7],0x1,0x0,47⟩,
  ⟨[21,12,8],0x1,0x0,48⟩,
  ⟨[21,12,9],0x1,0x0,49⟩,
  ⟨[21,12,10],0x1,0x0,50⟩,
  ⟨[21,12,11],0x1,0x0,51⟩]
def gateData60 : Array RowGate := #[
  ⟨[21,12,12],0x1,0x0,52⟩,
  ⟨[21,13,6],0x1,0x0,53⟩,
  ⟨[21,13,7],0x1,0x0,54⟩,
  ⟨[21,13,8],0x1,0x0,55⟩,
  ⟨[21,13,9],0x1,0x0,56⟩,
  ⟨[21,13,10],0x1,0x0,57⟩,
  ⟨[21,13,11],0x1,0x0,58⟩,
  ⟨[21,13,12],0x1,0x0,59⟩,
  ⟨[21,13,13],0x1,0x0,60⟩,
  ⟨[21,14,6],0x1,0x0,61⟩,
  ⟨[21,14,7],0x1,0x0,62⟩,
  ⟨[21,14,8],0x1,0x0,63⟩,
  ⟨[21,14,9],0x1,0x0,64⟩,
  ⟨[21,14,10],0x1,0x0,65⟩,
  ⟨[21,14,11],0x1,0x0,66⟩,
  ⟨[21,14,12],0x1,0x0,67⟩]
def gateData61 : Array RowGate := #[
  ⟨[21,14,13],0x1,0x0,68⟩,
  ⟨[21,14,14],0x1,0x0,69⟩,
  ⟨[21,15,5],0x1,0x0,70⟩,
  ⟨[21,15,6],0x1,0x0,71⟩,
  ⟨[21,15,7],0x1,0x0,72⟩,
  ⟨[21,15,8],0x1,0x0,73⟩,
  ⟨[21,15,9],0x1,0x0,74⟩,
  ⟨[21,15,10],0x1,0x0,75⟩,
  ⟨[21,15,11],0x1,0x0,76⟩,
  ⟨[21,15,12],0x1,0x0,77⟩,
  ⟨[21,15,13],0x1,0x0,78⟩,
  ⟨[21,15,14],0x1,0x0,79⟩,
  ⟨[21,15,15],0x1,0x0,80⟩,
  ⟨[21,16,5],0x1,0x0,81⟩,
  ⟨[21,16,6],0x1,0x0,82⟩,
  ⟨[21,16,7],0x1,0x0,83⟩]
def gateData62 : Array RowGate := #[
  ⟨[21,16,8],0x1,0x0,84⟩,
  ⟨[21,16,9],0x1,0x0,85⟩,
  ⟨[21,16,10],0x1,0x0,86⟩,
  ⟨[21,16,11],0x1,0x0,87⟩,
  ⟨[21,16,12],0x1,0x0,88⟩,
  ⟨[21,16,13],0x1,0x0,89⟩,
  ⟨[21,16,14],0x1,0x0,90⟩,
  ⟨[21,16,15],0x1,0x0,91⟩,
  ⟨[21,16,16],0x1,0x0,92⟩,
  ⟨[21,17,5],0x1,0x0,93⟩,
  ⟨[21,17,6],0x1,0x0,94⟩,
  ⟨[21,17,7],0x1,0x0,95⟩,
  ⟨[21,17,8],0x1,0x0,96⟩,
  ⟨[21,17,9],0x1,0x0,97⟩,
  ⟨[21,17,10],0x1,0x0,98⟩,
  ⟨[21,17,11],0x1,0x0,99⟩]
def gateData63 : Array RowGate := #[
  ⟨[21,17,12],0x1,0x0,100⟩,
  ⟨[21,17,13],0x1,0x0,101⟩,
  ⟨[21,17,14],0x1,0x0,102⟩,
  ⟨[21,17,15],0x1,0x0,103⟩,
  ⟨[21,17,16],0x1,0x0,104⟩,
  ⟨[21,18,5],0x1,0x0,106⟩,
  ⟨[21,18,6],0x1,0x0,107⟩,
  ⟨[21,18,7],0x1,0x0,108⟩,
  ⟨[21,18,8],0x1,0x0,109⟩,
  ⟨[21,18,9],0x1,0x0,110⟩,
  ⟨[21,18,10],0x1,0x0,111⟩,
  ⟨[21,18,11],0x1,0x0,112⟩,
  ⟨[21,18,12],0x1,0x0,113⟩,
  ⟨[21,18,13],0x1,0x0,114⟩,
  ⟨[21,18,14],0x1,0x0,115⟩,
  ⟨[21,18,15],0x1,0x0,116⟩]
def gateData64 : Array RowGate := #[
  ⟨[21,19,4],0x1,0x0,120⟩,
  ⟨[21,19,5],0x1,0x0,121⟩,
  ⟨[21,19,6],0x1,0x0,122⟩,
  ⟨[21,19,7],0x1,0x0,123⟩,
  ⟨[21,19,8],0x1,0x0,124⟩,
  ⟨[21,19,9],0x1,0x0,125⟩,
  ⟨[21,19,10],0x1,0x0,126⟩,
  ⟨[21,19,11],0x1,0x0,127⟩,
  ⟨[21,19,12],0x1,0x0,128⟩,
  ⟨[21,19,13],0x1,0x0,129⟩,
  ⟨[21,19,14],0x1,0x0,130⟩,
  ⟨[21,20,4],0x1,0x0,136⟩,
  ⟨[21,20,5],0x1,0x0,137⟩,
  ⟨[21,20,6],0x1,0x0,138⟩,
  ⟨[21,20,7],0x1,0x0,139⟩,
  ⟨[21,20,8],0x1,0x0,140⟩]
def gateData65 : Array RowGate := #[
  ⟨[21,20,9],0x1,0x0,141⟩,
  ⟨[21,20,10],0x1,0x0,142⟩,
  ⟨[21,20,11],0x1,0x0,143⟩,
  ⟨[21,20,12],0x1,0x0,144⟩,
  ⟨[21,20,13],0x1,0x0,145⟩,
  ⟨[21,21,4],0x1,0x0,153⟩,
  ⟨[21,21,5],0x1,0x0,154⟩,
  ⟨[21,21,6],0x1,0x0,155⟩,
  ⟨[21,21,7],0x1,0x0,156⟩,
  ⟨[21,21,8],0x1,0x0,157⟩,
  ⟨[21,21,9],0x1,0x0,158⟩,
  ⟨[21,21,10],0x1,0x0,159⟩,
  ⟨[21,21,11],0x1,0x0,160⟩,
  ⟨[21,21,12],0x1,0x0,161⟩,
  ⟨[22,9,9],0x1,0x0,38⟩,
  ⟨[22,10,8],0x1,0x0,39⟩]
def gateData66 : Array RowGate := #[
  ⟨[22,10,9],0x1,0x0,40⟩,
  ⟨[22,10,10],0x1,0x0,41⟩,
  ⟨[22,11,7],0x1,0x0,42⟩,
  ⟨[22,11,8],0x1,0x0,43⟩,
  ⟨[22,11,9],0x1,0x0,44⟩,
  ⟨[22,11,10],0x1,0x0,45⟩,
  ⟨[22,11,11],0x1,0x0,46⟩,
  ⟨[22,12,7],0x1,0x0,47⟩,
  ⟨[22,12,8],0x1,0x0,48⟩,
  ⟨[22,12,9],0x1,0x0,49⟩,
  ⟨[22,12,10],0x1,0x0,50⟩,
  ⟨[22,12,11],0x1,0x0,51⟩,
  ⟨[22,12,12],0x1,0x0,52⟩,
  ⟨[22,13,6],0x1,0x0,53⟩,
  ⟨[22,13,7],0x1,0x0,54⟩,
  ⟨[22,13,8],0x1,0x0,55⟩]
def gateData67 : Array RowGate := #[
  ⟨[22,13,9],0x1,0x0,56⟩,
  ⟨[22,13,10],0x1,0x0,57⟩,
  ⟨[22,13,11],0x1,0x0,58⟩,
  ⟨[22,13,12],0x1,0x0,59⟩,
  ⟨[22,13,13],0x1,0x0,60⟩,
  ⟨[22,14,6],0x1,0x0,61⟩,
  ⟨[22,14,7],0x1,0x0,62⟩,
  ⟨[22,14,8],0x1,0x0,63⟩,
  ⟨[22,14,9],0x1,0x0,64⟩,
  ⟨[22,14,10],0x1,0x0,65⟩,
  ⟨[22,14,11],0x1,0x0,66⟩,
  ⟨[22,14,12],0x1,0x0,67⟩,
  ⟨[22,14,13],0x1,0x0,68⟩,
  ⟨[22,14,14],0x1,0x0,69⟩,
  ⟨[22,15,5],0x1,0x0,70⟩,
  ⟨[22,15,6],0x1,0x0,71⟩]
def gateData68 : Array RowGate := #[
  ⟨[22,15,7],0x1,0x0,72⟩,
  ⟨[22,15,8],0x1,0x0,73⟩,
  ⟨[22,15,9],0x1,0x0,74⟩,
  ⟨[22,15,10],0x1,0x0,75⟩,
  ⟨[22,15,11],0x1,0x0,76⟩,
  ⟨[22,15,12],0x1,0x0,77⟩,
  ⟨[22,15,13],0x1,0x0,78⟩,
  ⟨[22,15,14],0x1,0x0,79⟩,
  ⟨[22,15,15],0x1,0x0,80⟩,
  ⟨[22,16,5],0x1,0x0,81⟩,
  ⟨[22,16,6],0x1,0x0,82⟩,
  ⟨[22,16,7],0x1,0x0,83⟩,
  ⟨[22,16,8],0x1,0x0,84⟩,
  ⟨[22,16,9],0x1,0x0,85⟩,
  ⟨[22,16,10],0x1,0x0,86⟩,
  ⟨[22,16,11],0x1,0x0,87⟩]
def gateData69 : Array RowGate := #[
  ⟨[22,16,12],0x1,0x0,88⟩,
  ⟨[22,16,13],0x1,0x0,89⟩,
  ⟨[22,16,14],0x1,0x0,90⟩,
  ⟨[22,16,15],0x1,0x0,91⟩,
  ⟨[22,17,5],0x1,0x0,93⟩,
  ⟨[22,17,6],0x1,0x0,94⟩,
  ⟨[22,17,7],0x1,0x0,95⟩,
  ⟨[22,17,8],0x1,0x0,96⟩,
  ⟨[22,17,9],0x1,0x0,97⟩,
  ⟨[22,17,10],0x1,0x0,98⟩,
  ⟨[22,17,11],0x1,0x0,99⟩,
  ⟨[22,17,12],0x1,0x0,100⟩,
  ⟨[22,17,13],0x1,0x0,101⟩,
  ⟨[22,17,14],0x1,0x0,102⟩,
  ⟨[22,18,5],0x1,0x0,106⟩,
  ⟨[22,18,6],0x1,0x0,107⟩]
def gateData70 : Array RowGate := #[
  ⟨[22,18,7],0x1,0x0,108⟩,
  ⟨[22,18,8],0x1,0x0,109⟩,
  ⟨[22,18,9],0x1,0x0,110⟩,
  ⟨[22,18,10],0x1,0x0,111⟩,
  ⟨[22,18,11],0x1,0x0,112⟩,
  ⟨[22,18,12],0x1,0x0,113⟩,
  ⟨[22,18,13],0x1,0x0,114⟩,
  ⟨[22,19,4],0x1,0x0,120⟩,
  ⟨[22,19,5],0x1,0x0,121⟩,
  ⟨[22,19,6],0x1,0x0,122⟩,
  ⟨[22,19,7],0x1,0x0,123⟩,
  ⟨[22,19,8],0x1,0x0,124⟩,
  ⟨[22,19,9],0x1,0x0,125⟩,
  ⟨[22,19,10],0x1,0x0,126⟩,
  ⟨[22,19,11],0x1,0x0,127⟩,
  ⟨[22,19,12],0x1,0x0,128⟩]
def gateData71 : Array RowGate := #[
  ⟨[22,20,4],0x1,0x0,136⟩,
  ⟨[22,20,5],0x1,0x0,137⟩,
  ⟨[22,20,6],0x1,0x0,138⟩,
  ⟨[22,20,7],0x1,0x0,139⟩,
  ⟨[22,20,8],0x1,0x0,140⟩,
  ⟨[22,20,9],0x1,0x0,141⟩,
  ⟨[22,20,10],0x1,0x0,142⟩,
  ⟨[22,20,11],0x1,0x0,143⟩,
  ⟨[22,21,4],0x1,0x0,153⟩,
  ⟨[22,21,5],0x1,0x0,154⟩,
  ⟨[22,21,6],0x1,0x0,155⟩,
  ⟨[22,21,7],0x1,0x0,156⟩,
  ⟨[22,21,8],0x1,0x0,157⟩,
  ⟨[22,21,9],0x1,0x0,158⟩,
  ⟨[22,21,10],0x1,0x0,159⟩,
  ⟨[22,22,4],0x1,0x0,171⟩]
def gateData72 : Array RowGate := #[
  ⟨[22,22,5],0x1,0x0,172⟩,
  ⟨[22,22,6],0x1,0x0,173⟩,
  ⟨[22,22,7],0x1,0x0,174⟩,
  ⟨[22,22,8],0x1,0x0,175⟩,
  ⟨[22,22,9],0x1,0x0,176⟩,
  ⟨[23,9,9],0x1,0x0,38⟩,
  ⟨[23,10,8],0x1,0x0,39⟩,
  ⟨[23,10,9],0x1,0x0,40⟩,
  ⟨[23,10,10],0x1,0x0,41⟩,
  ⟨[23,11,7],0x1,0x0,42⟩,
  ⟨[23,11,8],0x1,0x0,43⟩,
  ⟨[23,11,9],0x1,0x0,44⟩,
  ⟨[23,11,10],0x1,0x0,45⟩,
  ⟨[23,11,11],0x1,0x0,46⟩,
  ⟨[23,12,7],0x1,0x0,47⟩,
  ⟨[23,12,8],0x1,0x0,48⟩]
def gateData73 : Array RowGate := #[
  ⟨[23,12,9],0x1,0x0,49⟩,
  ⟨[23,12,10],0x1,0x0,50⟩,
  ⟨[23,12,11],0x1,0x0,51⟩,
  ⟨[23,12,12],0x1,0x0,52⟩,
  ⟨[23,13,6],0x1,0x0,53⟩,
  ⟨[23,13,7],0x1,0x0,54⟩,
  ⟨[23,13,8],0x1,0x0,55⟩,
  ⟨[23,13,9],0x1,0x0,56⟩,
  ⟨[23,13,10],0x1,0x0,57⟩,
  ⟨[23,13,11],0x1,0x0,58⟩,
  ⟨[23,13,12],0x1,0x0,59⟩,
  ⟨[23,13,13],0x1,0x0,60⟩,
  ⟨[23,14,6],0x1,0x0,61⟩,
  ⟨[23,14,7],0x1,0x0,62⟩,
  ⟨[23,14,8],0x1,0x0,63⟩,
  ⟨[23,14,9],0x1,0x0,64⟩]
def gateData74 : Array RowGate := #[
  ⟨[23,14,10],0x1,0x0,65⟩,
  ⟨[23,14,11],0x1,0x0,66⟩,
  ⟨[23,14,12],0x1,0x0,67⟩,
  ⟨[23,14,13],0x1,0x0,68⟩,
  ⟨[23,14,14],0x1,0x0,69⟩,
  ⟨[23,15,5],0x1,0x0,70⟩,
  ⟨[23,15,6],0x1,0x0,71⟩,
  ⟨[23,15,7],0x1,0x0,72⟩,
  ⟨[23,15,8],0x1,0x0,73⟩,
  ⟨[23,15,9],0x1,0x0,74⟩,
  ⟨[23,15,10],0x1,0x0,75⟩,
  ⟨[23,15,11],0x1,0x0,76⟩,
  ⟨[23,15,12],0x1,0x0,77⟩,
  ⟨[23,15,13],0x1,0x0,78⟩,
  ⟨[23,15,14],0x1,0x0,79⟩,
  ⟨[23,16,5],0x1,0x0,81⟩]
def gateData75 : Array RowGate := #[
  ⟨[23,16,6],0x1,0x0,82⟩,
  ⟨[23,16,7],0x1,0x0,83⟩,
  ⟨[23,16,8],0x1,0x0,84⟩,
  ⟨[23,16,9],0x1,0x0,85⟩,
  ⟨[23,16,10],0x1,0x0,86⟩,
  ⟨[23,16,11],0x1,0x0,87⟩,
  ⟨[23,16,12],0x1,0x0,88⟩,
  ⟨[23,16,13],0x1,0x0,89⟩,
  ⟨[23,17,5],0x1,0x0,93⟩,
  ⟨[23,17,6],0x1,0x0,94⟩,
  ⟨[23,17,7],0x1,0x0,95⟩,
  ⟨[23,17,8],0x1,0x0,96⟩,
  ⟨[23,17,9],0x1,0x0,97⟩,
  ⟨[23,17,10],0x1,0x0,98⟩,
  ⟨[23,17,11],0x1,0x0,99⟩,
  ⟨[23,17,12],0x1,0x0,100⟩]
def gateData76 : Array RowGate := #[
  ⟨[23,18,5],0x1,0x0,106⟩,
  ⟨[23,18,6],0x1,0x0,107⟩,
  ⟨[23,18,7],0x1,0x0,108⟩,
  ⟨[23,18,8],0x1,0x0,109⟩,
  ⟨[23,18,9],0x1,0x0,110⟩,
  ⟨[23,18,10],0x1,0x0,111⟩,
  ⟨[23,18,11],0x1,0x0,112⟩,
  ⟨[23,19,4],0x1,0x0,120⟩,
  ⟨[23,19,5],0x1,0x0,121⟩,
  ⟨[23,19,6],0x1,0x0,122⟩,
  ⟨[23,19,7],0x1,0x0,123⟩,
  ⟨[23,19,8],0x1,0x0,124⟩,
  ⟨[23,19,9],0x1,0x0,125⟩,
  ⟨[23,19,10],0x1,0x0,126⟩,
  ⟨[23,20,4],0x1,0x0,136⟩,
  ⟨[23,20,5],0x1,0x0,137⟩]
def gateData77 : Array RowGate := #[
  ⟨[23,20,6],0x1,0x0,138⟩,
  ⟨[23,20,7],0x1,0x0,139⟩,
  ⟨[23,20,8],0x1,0x0,140⟩,
  ⟨[23,20,9],0x1,0x0,141⟩,
  ⟨[23,21,4],0x1,0x0,153⟩,
  ⟨[23,21,5],0x1,0x0,154⟩,
  ⟨[23,21,6],0x1,0x0,155⟩,
  ⟨[23,21,7],0x1,0x0,156⟩,
  ⟨[23,21,8],0x1,0x0,157⟩,
  ⟨[23,22,4],0x1,0x0,171⟩,
  ⟨[23,22,5],0x1,0x0,172⟩,
  ⟨[23,22,6],0x1,0x0,173⟩,
  ⟨[23,22,7],0x1,0x0,174⟩,
  ⟨[23,23,4],0x1,0x0,190⟩,
  ⟨[23,23,5],0x1,0x0,191⟩,
  ⟨[23,23,6],0x1,0x0,192⟩]
def gateData78 : Array RowGate := #[
  ⟨[24,9,9],0x1,0x0,38⟩,
  ⟨[24,10,8],0x1,0x0,39⟩,
  ⟨[24,10,9],0x1,0x0,40⟩,
  ⟨[24,10,10],0x1,0x0,41⟩,
  ⟨[24,11,7],0x1,0x0,42⟩,
  ⟨[24,11,8],0x1,0x0,43⟩,
  ⟨[24,11,9],0x1,0x0,44⟩,
  ⟨[24,11,10],0x1,0x0,45⟩,
  ⟨[24,11,11],0x1,0x0,46⟩,
  ⟨[24,12,7],0x1,0x0,47⟩,
  ⟨[24,12,8],0x1,0x0,48⟩,
  ⟨[24,12,9],0x1,0x0,49⟩,
  ⟨[24,12,10],0x1,0x0,50⟩,
  ⟨[24,12,11],0x1,0x0,51⟩,
  ⟨[24,12,12],0x1,0x0,52⟩,
  ⟨[24,13,6],0x1,0x0,53⟩]
def gateData79 : Array RowGate := #[
  ⟨[24,13,7],0x1,0x0,54⟩,
  ⟨[24,13,8],0x1,0x0,55⟩,
  ⟨[24,13,9],0x1,0x0,56⟩,
  ⟨[24,13,10],0x1,0x0,57⟩,
  ⟨[24,13,11],0x1,0x0,58⟩,
  ⟨[24,13,12],0x1,0x0,59⟩,
  ⟨[24,13,13],0x1,0x0,60⟩,
  ⟨[24,14,6],0x1,0x0,61⟩,
  ⟨[24,14,7],0x1,0x0,62⟩,
  ⟨[24,14,8],0x1,0x0,63⟩,
  ⟨[24,14,9],0x1,0x0,64⟩,
  ⟨[24,14,10],0x1,0x0,65⟩,
  ⟨[24,14,11],0x1,0x0,66⟩,
  ⟨[24,14,12],0x1,0x0,67⟩,
  ⟨[24,14,13],0x1,0x0,68⟩,
  ⟨[24,15,5],0x1,0x0,70⟩]
def gateData80 : Array RowGate := #[
  ⟨[24,15,6],0x1,0x0,71⟩,
  ⟨[24,15,7],0x1,0x0,72⟩,
  ⟨[24,15,8],0x1,0x0,73⟩,
  ⟨[24,15,9],0x1,0x0,74⟩,
  ⟨[24,15,10],0x1,0x0,75⟩,
  ⟨[24,15,11],0x1,0x0,76⟩,
  ⟨[24,15,12],0x1,0x0,77⟩,
  ⟨[24,16,5],0x1,0x0,81⟩,
  ⟨[24,16,6],0x1,0x0,82⟩,
  ⟨[24,16,7],0x1,0x0,83⟩,
  ⟨[24,16,8],0x1,0x0,84⟩,
  ⟨[24,16,9],0x1,0x0,85⟩,
  ⟨[24,16,10],0x1,0x0,86⟩,
  ⟨[24,16,11],0x1,0x0,87⟩,
  ⟨[24,17,5],0x1,0x0,93⟩,
  ⟨[24,17,6],0x1,0x0,94⟩]
def gateData81 : Array RowGate := #[
  ⟨[24,17,7],0x1,0x0,95⟩,
  ⟨[24,17,8],0x1,0x0,96⟩,
  ⟨[24,17,9],0x1,0x0,97⟩,
  ⟨[24,17,10],0x1,0x0,98⟩,
  ⟨[24,18,5],0x1,0x0,106⟩,
  ⟨[24,18,6],0x1,0x0,107⟩,
  ⟨[24,18,7],0x1,0x0,108⟩,
  ⟨[24,18,8],0x1,0x0,109⟩,
  ⟨[24,18,9],0x1,0x0,110⟩,
  ⟨[24,19,4],0x1,0x0,120⟩,
  ⟨[24,19,5],0x1,0x0,121⟩,
  ⟨[24,19,6],0x1,0x0,122⟩,
  ⟨[24,19,7],0x1,0x0,123⟩,
  ⟨[24,19,8],0x1,0x0,124⟩,
  ⟨[24,20,4],0x1,0x0,136⟩,
  ⟨[24,20,5],0x1,0x0,137⟩]
def gateData82 : Array RowGate := #[
  ⟨[24,20,6],0x1,0x0,138⟩,
  ⟨[24,20,7],0x1,0x0,139⟩,
  ⟨[24,21,4],0x1,0x0,153⟩,
  ⟨[24,21,5],0x1,0x0,154⟩,
  ⟨[24,21,6],0x1,0x0,155⟩,
  ⟨[24,22,4],0x1,0x0,171⟩,
  ⟨[24,22,5],0x1,0x0,172⟩,
  ⟨[24,23,4],0x1,0x0,190⟩,
  ⟨[25,9,9],0x1,0x0,38⟩,
  ⟨[25,10,8],0x1,0x0,39⟩,
  ⟨[25,10,9],0x1,0x0,40⟩,
  ⟨[25,10,10],0x1,0x0,41⟩,
  ⟨[25,11,7],0x1,0x0,42⟩,
  ⟨[25,11,8],0x1,0x0,43⟩,
  ⟨[25,11,9],0x1,0x0,44⟩,
  ⟨[25,11,10],0x1,0x0,45⟩]
def gateData83 : Array RowGate := #[
  ⟨[25,11,11],0x1,0x0,46⟩,
  ⟨[25,12,7],0x1,0x0,47⟩,
  ⟨[25,12,8],0x1,0x0,48⟩,
  ⟨[25,12,9],0x1,0x0,49⟩,
  ⟨[25,12,10],0x1,0x0,50⟩,
  ⟨[25,12,11],0x1,0x0,51⟩,
  ⟨[25,12,12],0x1,0x0,52⟩,
  ⟨[25,13,6],0x1,0x0,53⟩,
  ⟨[25,13,7],0x1,0x0,54⟩,
  ⟨[25,13,8],0x1,0x0,55⟩,
  ⟨[25,13,9],0x1,0x0,56⟩,
  ⟨[25,13,10],0x1,0x0,57⟩,
  ⟨[25,13,11],0x1,0x0,58⟩,
  ⟨[25,13,12],0x1,0x0,59⟩,
  ⟨[25,14,6],0x1,0x0,61⟩,
  ⟨[25,14,7],0x1,0x0,62⟩]
def gateData84 : Array RowGate := #[
  ⟨[25,14,8],0x1,0x0,63⟩,
  ⟨[25,14,9],0x1,0x0,64⟩,
  ⟨[25,14,10],0x1,0x0,65⟩,
  ⟨[25,14,11],0x1,0x0,66⟩,
  ⟨[25,15,5],0x1,0x0,70⟩,
  ⟨[25,15,6],0x1,0x0,71⟩,
  ⟨[25,15,7],0x1,0x0,72⟩,
  ⟨[25,15,8],0x1,0x0,73⟩,
  ⟨[25,15,9],0x1,0x0,74⟩,
  ⟨[25,15,10],0x1,0x0,75⟩,
  ⟨[25,16,5],0x1,0x0,81⟩,
  ⟨[25,16,6],0x1,0x0,82⟩,
  ⟨[25,16,7],0x1,0x0,83⟩,
  ⟨[25,16,8],0x1,0x0,84⟩,
  ⟨[25,16,9],0x1,0x0,85⟩,
  ⟨[25,17,5],0x1,0x0,93⟩]
def gateData85 : Array RowGate := #[
  ⟨[25,17,6],0x1,0x0,94⟩,
  ⟨[25,17,7],0x1,0x0,95⟩,
  ⟨[25,17,8],0x1,0x0,96⟩,
  ⟨[25,18,5],0x1,0x0,106⟩,
  ⟨[25,18,6],0x1,0x0,107⟩,
  ⟨[25,18,7],0x1,0x0,108⟩,
  ⟨[25,19,4],0x1,0x0,120⟩,
  ⟨[25,19,5],0x1,0x0,121⟩,
  ⟨[25,19,6],0x1,0x0,122⟩,
  ⟨[25,20,4],0x1,0x0,136⟩,
  ⟨[25,20,5],0x1,0x0,137⟩,
  ⟨[25,21,4],0x1,0x0,153⟩,
  ⟨[25,25,25],0x1,0x0,253⟩,
  ⟨[26,9,9],0x1,0x0,38⟩,
  ⟨[26,10,8],0x1,0x0,39⟩,
  ⟨[26,10,9],0x1,0x0,40⟩]
def gateData86 : Array RowGate := #[
  ⟨[26,10,10],0x1,0x0,41⟩,
  ⟨[26,11,7],0x1,0x0,42⟩,
  ⟨[26,11,8],0x1,0x0,43⟩,
  ⟨[26,11,9],0x1,0x0,44⟩,
  ⟨[26,11,10],0x1,0x0,45⟩,
  ⟨[26,11,11],0x1,0x0,46⟩,
  ⟨[26,12,7],0x1,0x0,47⟩,
  ⟨[26,12,8],0x1,0x0,48⟩,
  ⟨[26,12,9],0x1,0x0,49⟩,
  ⟨[26,12,10],0x1,0x0,50⟩,
  ⟨[26,12,11],0x1,0x0,51⟩,
  ⟨[26,13,6],0x1,0x0,53⟩,
  ⟨[26,13,7],0x1,0x0,54⟩,
  ⟨[26,13,8],0x1,0x0,55⟩,
  ⟨[26,13,9],0x1,0x0,56⟩,
  ⟨[26,13,10],0x1,0x0,57⟩]
def gateData87 : Array RowGate := #[
  ⟨[26,14,6],0x1,0x0,61⟩,
  ⟨[26,14,7],0x1,0x0,62⟩,
  ⟨[26,14,8],0x1,0x0,63⟩,
  ⟨[26,14,9],0x1,0x0,64⟩,
  ⟨[26,15,5],0x1,0x0,70⟩,
  ⟨[26,15,6],0x1,0x0,71⟩,
  ⟨[26,15,7],0x1,0x0,72⟩,
  ⟨[26,15,8],0x1,0x0,73⟩,
  ⟨[26,16,5],0x1,0x0,81⟩,
  ⟨[26,16,6],0x1,0x0,82⟩,
  ⟨[26,16,7],0x1,0x0,83⟩,
  ⟨[26,17,5],0x1,0x0,93⟩,
  ⟨[26,17,6],0x1,0x0,94⟩,
  ⟨[26,18,5],0x1,0x0,106⟩,
  ⟨[26,19,4],0x1,0x0,120⟩,
  ⟨[26,25,24],0x1,0x0,252⟩]
def gateData88 : Array RowGate := #[
  ⟨[26,26,23],0x1,0x0,274⟩,
  ⟨[27,9,9],0x1,0x0,38⟩,
  ⟨[27,10,8],0x1,0x0,39⟩,
  ⟨[27,10,9],0x1,0x0,40⟩,
  ⟨[27,10,10],0x1,0x0,41⟩,
  ⟨[27,11,7],0x1,0x0,42⟩,
  ⟨[27,11,8],0x1,0x0,43⟩,
  ⟨[27,11,9],0x1,0x0,44⟩,
  ⟨[27,11,10],0x1,0x0,45⟩,
  ⟨[27,12,7],0x1,0x0,47⟩,
  ⟨[27,12,8],0x1,0x0,48⟩,
  ⟨[27,12,9],0x1,0x0,49⟩,
  ⟨[27,13,6],0x1,0x0,53⟩,
  ⟨[27,13,7],0x1,0x0,54⟩,
  ⟨[27,13,8],0x1,0x0,55⟩,
  ⟨[27,14,6],0x1,0x0,61⟩]
def gateData89 : Array RowGate := #[
  ⟨[27,14,7],0x1,0x0,62⟩,
  ⟨[27,15,5],0x1,0x0,70⟩,
  ⟨[27,15,6],0x1,0x0,71⟩,
  ⟨[27,16,5],0x1,0x0,81⟩,
  ⟨[27,24,24],0x1,0x0,230⟩,
  ⟨[27,25,23],0x1,0x0,251⟩,
  ⟨[27,26,22],0x1,0x0,273⟩,
  ⟨[27,27,21],0x1,0x0,293⟩,
  ⟨[28,9,9],0x1,0x0,38⟩,
  ⟨[28,10,8],0x1,0x0,39⟩,
  ⟨[28,10,9],0x1,0x0,40⟩,
  ⟨[28,11,7],0x1,0x0,42⟩,
  ⟨[28,11,8],0x1,0x0,43⟩,
  ⟨[28,12,7],0x1,0x0,47⟩,
  ⟨[28,13,6],0x1,0x0,53⟩,
  ⟨[28,24,23],0x1,0x0,229⟩]
def gateData90 : Array RowGate := #[
  ⟨[28,25,22],0x1,0x0,250⟩,
  ⟨[28,26,21],0x1,0x0,272⟩,
  ⟨[28,27,20],0x1,0x0,292⟩,
  ⟨[28,28,19],0x1,0x0,310⟩,
  ⟨[29,23,23],0x1,0x0,209⟩,
  ⟨[29,24,22],0x1,0x0,228⟩,
  ⟨[29,25,21],0x1,0x0,249⟩,
  ⟨[29,26,20],0x1,0x0,271⟩,
  ⟨[29,27,19],0x1,0x0,291⟩,
  ⟨[29,28,18],0x1,0x0,309⟩,
  ⟨[29,29,17],0x1,0x0,325⟩,
  ⟨[30,23,22],0x1,0x0,208⟩,
  ⟨[30,24,21],0x1,0x0,227⟩,
  ⟨[30,25,20],0x1,0x0,248⟩,
  ⟨[30,26,19],0x1,0x0,270⟩,
  ⟨[30,27,18],0x1,0x0,290⟩]
def gateData91 : Array RowGate := #[
  ⟨[30,28,17],0x1,0x0,308⟩,
  ⟨[30,29,16],0x1,0x0,324⟩,
  ⟨[30,30,15],0x1,0x0,338⟩,
  ⟨[31,22,22],0x1,0x0,189⟩,
  ⟨[31,23,21],0x1,0x0,207⟩,
  ⟨[31,24,20],0x1,0x0,226⟩,
  ⟨[31,25,19],0x1,0x0,247⟩,
  ⟨[31,26,18],0x1,0x0,269⟩,
  ⟨[31,27,17],0x1,0x0,289⟩,
  ⟨[31,28,16],0x1,0x0,307⟩,
  ⟨[31,29,15],0x1,0x0,323⟩,
  ⟨[31,30,14],0x1,0x0,337⟩,
  ⟨[31,31,13],0x1,0x0,349⟩,
  ⟨[32,22,21],0x1,0x0,188⟩,
  ⟨[32,23,20],0x1,0x0,206⟩,
  ⟨[32,24,19],0x1,0x0,225⟩]
def gateData92 : Array RowGate := #[
  ⟨[32,25,18],0x1,0x0,246⟩,
  ⟨[32,26,17],0x1,0x0,268⟩,
  ⟨[32,27,16],0x1,0x0,288⟩,
  ⟨[32,28,15],0x1,0x0,306⟩,
  ⟨[32,29,14],0x1,0x0,322⟩,
  ⟨[32,30,13],0x1,0x0,336⟩,
  ⟨[32,31,12],0x1,0x0,348⟩,
  ⟨[32,32,11],0x1,0x0,358⟩,
  ⟨[33,21,21],0x1,0x0,170⟩,
  ⟨[33,22,20],0x1,0x0,187⟩,
  ⟨[33,23,19],0x1,0x0,205⟩,
  ⟨[33,24,18],0x1,0x0,224⟩,
  ⟨[33,25,17],0x1,0x0,245⟩,
  ⟨[33,26,16],0x1,0x0,267⟩,
  ⟨[33,27,15],0x1,0x0,287⟩,
  ⟨[33,28,14],0x1,0x0,305⟩]
def gateData93 : Array RowGate := #[
  ⟨[33,29,13],0x1,0x0,321⟩,
  ⟨[33,30,12],0x1,0x0,335⟩,
  ⟨[33,31,11],0x1,0x0,347⟩,
  ⟨[33,32,10],0x1,0x0,357⟩,
  ⟨[33,33,9],0x1,0x0,365⟩,
  ⟨[34,21,20],0x1,0x0,169⟩,
  ⟨[34,22,19],0x1,0x0,186⟩,
  ⟨[34,23,18],0x1,0x0,204⟩,
  ⟨[34,24,17],0x1,0x0,223⟩,
  ⟨[34,25,16],0x1,0x0,244⟩,
  ⟨[34,26,15],0x1,0x0,266⟩,
  ⟨[34,27,14],0x1,0x0,286⟩,
  ⟨[34,28,13],0x1,0x0,304⟩,
  ⟨[34,29,12],0x1,0x0,320⟩,
  ⟨[34,30,11],0x1,0x0,334⟩,
  ⟨[34,31,10],0x1,0x0,346⟩]
def gateData94 : Array RowGate := #[
  ⟨[34,32,9],0x1,0x0,356⟩,
  ⟨[34,33,8],0x1,0x0,364⟩,
  ⟨[34,34,7],0x1,0x0,370⟩,
  ⟨[35,20,20],0x1,0x0,152⟩,
  ⟨[35,21,19],0x1,0x0,168⟩,
  ⟨[35,22,18],0x1,0x0,185⟩,
  ⟨[35,23,17],0x1,0x0,203⟩,
  ⟨[35,24,16],0x1,0x0,222⟩,
  ⟨[35,25,15],0x1,0x0,243⟩,
  ⟨[35,26,14],0x1,0x0,265⟩,
  ⟨[35,27,13],0x1,0x0,285⟩,
  ⟨[35,28,12],0x1,0x0,303⟩,
  ⟨[35,29,11],0x1,0x0,319⟩,
  ⟨[35,30,10],0x1,0x0,333⟩,
  ⟨[35,31,9],0x1,0x0,345⟩,
  ⟨[35,32,8],0x1,0x0,355⟩]
def gateData95 : Array RowGate := #[
  ⟨[35,33,7],0x1,0x0,363⟩,
  ⟨[35,34,6],0x1,0x0,369⟩,
  ⟨[35,35,5],0x1,0x0,373⟩,
  ⟨[36,20,19],0x1,0x0,151⟩,
  ⟨[36,21,18],0x1,0x0,167⟩,
  ⟨[36,22,17],0x1,0x0,184⟩,
  ⟨[36,23,16],0x1,0x0,202⟩,
  ⟨[36,24,15],0x1,0x0,221⟩,
  ⟨[36,25,14],0x1,0x0,242⟩,
  ⟨[36,26,13],0x1,0x0,264⟩,
  ⟨[36,27,12],0x1,0x0,284⟩,
  ⟨[36,28,11],0x1,0x0,302⟩,
  ⟨[36,29,10],0x1,0x0,318⟩,
  ⟨[36,30,9],0x1,0x0,332⟩,
  ⟨[36,31,8],0x1,0x0,344⟩,
  ⟨[36,32,7],0x1,0x0,354⟩]
def gateData96 : Array RowGate := #[
  ⟨[36,33,6],0x1,0x0,362⟩,
  ⟨[36,34,5],0x1,0x0,368⟩,
  ⟨[36,35,4],0x1,0x0,372⟩,
  ⟨[36,36,3],0x1,0x0,374⟩,
  ⟨[37,19,19],0x1,0x0,135⟩,
  ⟨[37,20,18],0x1,0x0,150⟩,
  ⟨[37,21,17],0x1,0x0,166⟩,
  ⟨[37,22,16],0x1,0x0,183⟩,
  ⟨[37,23,15],0x1,0x0,201⟩,
  ⟨[37,24,14],0x1,0x0,220⟩,
  ⟨[37,25,13],0x1,0x0,241⟩,
  ⟨[37,26,12],0x1,0x0,263⟩,
  ⟨[37,27,11],0x1,0x0,283⟩,
  ⟨[37,28,10],0x1,0x0,301⟩,
  ⟨[37,29,9],0x1,0x0,317⟩,
  ⟨[37,30,8],0x1,0x0,331⟩]
def gateData97 : Array RowGate := #[
  ⟨[37,31,7],0x1,0x0,343⟩,
  ⟨[37,32,6],0x1,0x0,353⟩,
  ⟨[37,33,5],0x1,0x0,361⟩,
  ⟨[37,34,4],0x1,0x0,367⟩,
  ⟨[37,35,3],0x1,0x0,371⟩,
  ⟨[38,19,18],0x1,0x0,134⟩,
  ⟨[38,20,17],0x1,0x0,149⟩,
  ⟨[38,21,16],0x1,0x0,165⟩,
  ⟨[38,22,15],0x1,0x0,182⟩,
  ⟨[38,23,14],0x1,0x0,200⟩,
  ⟨[38,24,13],0x1,0x0,219⟩,
  ⟨[38,25,12],0x1,0x0,240⟩,
  ⟨[38,26,11],0x1,0x0,262⟩,
  ⟨[38,27,10],0x1,0x0,282⟩,
  ⟨[38,28,9],0x1,0x0,300⟩,
  ⟨[38,29,8],0x1,0x0,316⟩]
def gateData98 : Array RowGate := #[
  ⟨[38,30,7],0x1,0x0,330⟩,
  ⟨[38,31,6],0x1,0x0,342⟩,
  ⟨[38,32,5],0x1,0x0,352⟩,
  ⟨[38,33,4],0x1,0x0,360⟩,
  ⟨[38,34,3],0x1,0x0,366⟩,
  ⟨[39,18,18],0x1,0x0,119⟩,
  ⟨[39,19,17],0x1,0x0,133⟩,
  ⟨[39,20,16],0x1,0x0,148⟩,
  ⟨[39,21,15],0x1,0x0,164⟩,
  ⟨[39,22,14],0x1,0x0,181⟩,
  ⟨[39,23,13],0x1,0x0,199⟩,
  ⟨[39,24,12],0x1,0x0,218⟩,
  ⟨[39,25,11],0x1,0x0,239⟩,
  ⟨[39,26,10],0x1,0x0,261⟩,
  ⟨[39,27,9],0x1,0x0,281⟩,
  ⟨[39,28,8],0x1,0x0,299⟩]
def gateData99 : Array RowGate := #[
  ⟨[39,29,7],0x1,0x0,315⟩,
  ⟨[39,30,6],0x1,0x0,329⟩,
  ⟨[39,31,5],0x1,0x0,341⟩,
  ⟨[39,32,4],0x1,0x0,351⟩,
  ⟨[39,33,3],0x1,0x0,359⟩,
  ⟨[40,18,17],0x1,0x0,118⟩,
  ⟨[40,19,16],0x1,0x0,132⟩,
  ⟨[40,20,15],0x1,0x0,147⟩,
  ⟨[40,21,14],0x1,0x0,163⟩,
  ⟨[40,22,13],0x1,0x0,180⟩,
  ⟨[40,23,12],0x1,0x0,198⟩,
  ⟨[40,24,11],0x1,0x0,217⟩,
  ⟨[40,25,10],0x1,0x0,238⟩,
  ⟨[40,26,9],0x1,0x0,260⟩,
  ⟨[40,27,8],0x1,0x0,280⟩,
  ⟨[40,28,7],0x1,0x0,298⟩]
def gateData100 : Array RowGate := #[
  ⟨[40,29,6],0x1,0x0,314⟩,
  ⟨[40,30,5],0x1,0x0,328⟩,
  ⟨[40,31,4],0x1,0x0,340⟩,
  ⟨[40,32,3],0x1,0x0,350⟩,
  ⟨[41,17,17],0x1,0x0,105⟩,
  ⟨[41,18,16],0x1,0x0,117⟩,
  ⟨[41,19,15],0x1,0x0,131⟩,
  ⟨[41,20,14],0x1,0x0,146⟩,
  ⟨[41,21,13],0x1,0x0,162⟩,
  ⟨[41,22,12],0x1,0x0,179⟩,
  ⟨[41,23,11],0x1,0x0,197⟩,
  ⟨[41,24,10],0x1,0x0,216⟩,
  ⟨[41,25,9],0x1,0x0,237⟩,
  ⟨[41,26,8],0x1,0x0,259⟩,
  ⟨[41,27,7],0x1,0x0,279⟩,
  ⟨[41,28,6],0x1,0x0,297⟩]
def gateData101 : Array RowGate := #[
  ⟨[41,29,5],0x1,0x0,313⟩,
  ⟨[41,30,4],0x1,0x0,327⟩,
  ⟨[41,31,3],0x1,0x0,339⟩,
  ⟨[42,17,16],0x1,0x0,104⟩,
  ⟨[42,18,15],0x1,0x0,116⟩,
  ⟨[42,19,14],0x1,0x0,130⟩,
  ⟨[42,20,13],0x1,0x0,145⟩,
  ⟨[42,21,12],0x1,0x0,161⟩,
  ⟨[42,22,11],0x1,0x0,178⟩,
  ⟨[42,23,10],0x1,0x0,196⟩,
  ⟨[42,24,9],0x1,0x0,215⟩,
  ⟨[42,25,8],0x1,0x0,236⟩,
  ⟨[42,26,7],0x1,0x0,258⟩,
  ⟨[42,27,6],0x1,0x0,278⟩,
  ⟨[42,28,5],0x1,0x0,296⟩,
  ⟨[42,29,4],0x1,0x0,312⟩]
def gateData102 : Array RowGate := #[
  ⟨[42,30,3],0x1,0x0,326⟩,
  ⟨[43,16,16],0x1,0x0,92⟩,
  ⟨[43,17,15],0x1,0x0,103⟩,
  ⟨[43,18,14],0x1,0x0,115⟩,
  ⟨[43,19,13],0x1,0x0,129⟩,
  ⟨[43,20,12],0x1,0x0,144⟩,
  ⟨[43,21,11],0x1,0x0,160⟩,
  ⟨[43,22,10],0x1,0x0,177⟩,
  ⟨[43,23,9],0x1,0x0,195⟩,
  ⟨[43,24,8],0x1,0x0,214⟩,
  ⟨[43,25,7],0x1,0x0,235⟩,
  ⟨[43,26,6],0x1,0x0,257⟩,
  ⟨[43,27,5],0x1,0x0,277⟩,
  ⟨[43,28,4],0x1,0x0,295⟩,
  ⟨[43,29,3],0x1,0x0,311⟩,
  ⟨[44,16,15],0x1,0x0,91⟩]
def gateData103 : Array RowGate := #[
  ⟨[44,17,14],0x1,0x0,102⟩,
  ⟨[44,18,13],0x1,0x0,114⟩,
  ⟨[44,19,12],0x1,0x0,128⟩,
  ⟨[44,20,11],0x1,0x0,143⟩,
  ⟨[44,21,10],0x1,0x0,159⟩,
  ⟨[44,22,9],0x1,0x0,176⟩,
  ⟨[44,23,8],0x1,0x0,194⟩,
  ⟨[44,24,7],0x1,0x0,213⟩,
  ⟨[44,25,6],0x1,0x0,234⟩,
  ⟨[44,26,5],0x1,0x0,256⟩,
  ⟨[44,27,4],0x1,0x0,276⟩,
  ⟨[44,28,3],0x1,0x0,294⟩,
  ⟨[45,15,15],0x1,0x0,80⟩,
  ⟨[45,16,14],0x1,0x0,90⟩,
  ⟨[45,17,13],0x1,0x0,101⟩,
  ⟨[45,18,12],0x1,0x0,113⟩]
def gateData104 : Array RowGate := #[
  ⟨[45,19,11],0x1,0x0,127⟩,
  ⟨[45,20,10],0x1,0x0,142⟩,
  ⟨[45,21,9],0x1,0x0,158⟩,
  ⟨[45,22,8],0x1,0x0,175⟩,
  ⟨[45,23,7],0x1,0x0,193⟩,
  ⟨[45,24,6],0x1,0x0,212⟩,
  ⟨[45,25,5],0x1,0x0,233⟩,
  ⟨[45,26,4],0x1,0x0,255⟩,
  ⟨[45,27,3],0x1,0x0,275⟩,
  ⟨[46,15,14],0x1,0x0,79⟩,
  ⟨[46,16,13],0x1,0x0,89⟩,
  ⟨[46,17,12],0x1,0x0,100⟩,
  ⟨[46,18,11],0x1,0x0,112⟩,
  ⟨[46,19,10],0x1,0x0,126⟩,
  ⟨[46,20,9],0x1,0x0,141⟩,
  ⟨[46,21,8],0x1,0x0,157⟩]
def gateData105 : Array RowGate := #[
  ⟨[46,22,7],0x1,0x0,174⟩,
  ⟨[46,23,6],0x1,0x0,192⟩,
  ⟨[46,24,5],0x1,0x0,211⟩,
  ⟨[46,25,4],0x1,0x0,232⟩,
  ⟨[46,26,3],0x1,0x0,254⟩,
  ⟨[47,14,14],0x1,0x0,69⟩,
  ⟨[47,15,13],0x1,0x0,78⟩,
  ⟨[47,16,12],0x1,0x0,88⟩,
  ⟨[47,17,11],0x1,0x0,99⟩,
  ⟨[47,18,10],0x1,0x0,111⟩,
  ⟨[47,19,9],0x1,0x0,125⟩,
  ⟨[47,20,8],0x1,0x0,140⟩,
  ⟨[47,21,7],0x1,0x0,156⟩,
  ⟨[47,22,6],0x1,0x0,173⟩,
  ⟨[47,23,5],0x1,0x0,191⟩,
  ⟨[47,24,4],0x1,0x0,210⟩]
def gateData106 : Array RowGate := #[
  ⟨[47,25,3],0x1,0x0,231⟩,
  ⟨[48,14,13],0x1,0x0,68⟩,
  ⟨[48,15,12],0x1,0x0,77⟩,
  ⟨[48,16,11],0x1,0x0,87⟩,
  ⟨[48,17,10],0x1,0x0,98⟩,
  ⟨[48,18,9],0x1,0x0,110⟩,
  ⟨[48,19,8],0x1,0x0,124⟩,
  ⟨[48,20,7],0x1,0x0,139⟩,
  ⟨[48,21,6],0x1,0x0,155⟩,
  ⟨[48,22,5],0x1,0x0,172⟩,
  ⟨[48,23,4],0x1,0x0,190⟩,
  ⟨[49,13,13],0x1,0x0,60⟩,
  ⟨[49,14,12],0x1,0x0,67⟩,
  ⟨[49,15,11],0x1,0x0,76⟩,
  ⟨[49,16,10],0x1,0x0,86⟩,
  ⟨[49,17,9],0x1,0x0,97⟩]
def gateData107 : Array RowGate := #[
  ⟨[49,18,8],0x1,0x0,109⟩,
  ⟨[49,19,7],0x1,0x0,123⟩,
  ⟨[49,20,6],0x1,0x0,138⟩,
  ⟨[49,21,5],0x1,0x0,154⟩,
  ⟨[49,22,4],0x1,0x0,171⟩,
  ⟨[50,13,12],0x1,0x0,59⟩,
  ⟨[50,14,11],0x1,0x0,66⟩,
  ⟨[50,15,10],0x1,0x0,75⟩,
  ⟨[50,16,9],0x1,0x0,85⟩,
  ⟨[50,17,8],0x1,0x0,96⟩,
  ⟨[50,18,7],0x1,0x0,108⟩,
  ⟨[50,19,6],0x1,0x0,122⟩,
  ⟨[50,20,5],0x1,0x0,137⟩,
  ⟨[50,21,4],0x1,0x0,153⟩,
  ⟨[51,12,12],0x1,0x0,52⟩,
  ⟨[51,13,11],0x1,0x0,58⟩]
def gateData108 : Array RowGate := #[
  ⟨[51,14,10],0x1,0x0,65⟩,
  ⟨[51,15,9],0x1,0x0,74⟩,
  ⟨[51,16,8],0x1,0x0,84⟩,
  ⟨[51,17,7],0x1,0x0,95⟩,
  ⟨[51,18,6],0x1,0x0,107⟩,
  ⟨[51,19,5],0x1,0x0,121⟩,
  ⟨[51,20,4],0x1,0x0,136⟩,
  ⟨[52,12,11],0x1,0x0,51⟩,
  ⟨[52,13,10],0x1,0x0,57⟩,
  ⟨[52,14,9],0x1,0x0,64⟩,
  ⟨[52,15,8],0x1,0x0,73⟩,
  ⟨[52,16,7],0x1,0x0,83⟩,
  ⟨[52,17,6],0x1,0x0,94⟩,
  ⟨[52,18,5],0x1,0x0,106⟩,
  ⟨[52,19,4],0x1,0x0,120⟩,
  ⟨[53,11,11],0x1,0x0,46⟩]
def gateData109 : Array RowGate := #[
  ⟨[53,12,10],0x1,0x0,50⟩,
  ⟨[53,13,9],0x1,0x0,56⟩,
  ⟨[53,14,8],0x1,0x0,63⟩,
  ⟨[53,15,7],0x1,0x0,72⟩,
  ⟨[53,16,6],0x1,0x0,82⟩,
  ⟨[53,17,5],0x1,0x0,93⟩,
  ⟨[54,11,10],0x1,0x0,45⟩,
  ⟨[54,12,9],0x1,0x0,49⟩,
  ⟨[54,13,8],0x1,0x0,55⟩,
  ⟨[54,14,7],0x1,0x0,62⟩,
  ⟨[54,15,6],0x1,0x0,71⟩,
  ⟨[54,16,5],0x1,0x0,81⟩,
  ⟨[55,10,10],0x1,0x0,41⟩,
  ⟨[55,11,9],0x1,0x0,44⟩,
  ⟨[55,12,8],0x1,0x0,48⟩,
  ⟨[55,13,7],0x1,0x0,54⟩]
def gateData110 : Array RowGate := #[
  ⟨[55,14,6],0x1,0x0,61⟩,
  ⟨[55,15,5],0x1,0x0,70⟩,
  ⟨[56,10,9],0x1,0x0,40⟩,
  ⟨[56,11,8],0x1,0x0,43⟩,
  ⟨[56,12,7],0x1,0x0,47⟩,
  ⟨[56,13,6],0x1,0x0,53⟩,
  ⟨[57,9,9],0x1,0x0,38⟩,
  ⟨[57,10,8],0x1,0x0,39⟩,
  ⟨[57,11,7],0x1,0x0,42⟩,
  ⟨[9,9,9,9],0x1147,0x1400000000000000000000000000000000000000000000000144a232190c800000000000000000000000000000000000000000000c0603000000000,411⟩,
  ⟨[10,9,9,9],0x1107,0x14000000000000000000000000000000000000000000000000005a2d0a05000000000000000000000000000000000000000000000c0603000000000,411⟩,
  ⟨[10,10,9,9],0xc7,0x2d0a05000000000000000000000000000000000000000000000c0603000000000,412⟩,
  ⟨[10,10,10,8],0x1107,0x1400000000000000000000000000000000000000000000000000662d0a05000000000000000000000000000000000000000000000c0603000000000,413⟩,
  ⟨[10,10,10,9],0xc6,0x33190500000000000000000000000000000000000000000000000603018000000,414⟩,
  ⟨[10,10,10,10],0x86,0x190c80000000000000000000000000000000000000000000000603018000000,415⟩,
  ⟨[11,9,9,9],0xc7,0x2d0a05000000000000000000000000000000000000000000000c0603000000000,411⟩]
def gateData111 : Array RowGate := #[
  ⟨[11,10,9,9],0xc6,0x2d0a0500000000000000000000000000000000000000000000000603000000000,412⟩,
  ⟨[11,10,10,8],0xc6,0x2d0a0500000000000000000000000000000000000000000000000603000000000,413⟩,
  ⟨[11,10,10,9],0xc5,0x330a0500000000000000000000000000000000000000000000000003018000000,414⟩,
  ⟨[11,10,10,10],0x85,0x168500000000000000000000000000000000000000000000000003018000000,415⟩,
  ⟨[11,11,9,9],0xc5,0x330a0500000000000000000000000000000000000000000000000003018000000,416⟩,
  ⟨[11,11,10,8],0xc5,0x330a0500000000000000000000000000000000000000000000000003018000000,417⟩,
  ⟨[11,11,10,9],0x85,0x168500000000000000000000000000000000000000000000000003018000000,418⟩,
  ⟨[11,11,10,10],0x45,0x500000000000000000000000000000000000000000000000003018000000,419⟩,
  ⟨[11,11,11,7],0xc5,0x330a0500000000000000000000000000000000000000000000000003018000000,420⟩,
  ⟨[11,11,11,8],0xc5,0x330a0500000000000000000000000000000000000000000000000003018000000,421⟩,
  ⟨[11,11,11,9],0x85,0x190500000000000000000000000000000000000000000000000003018000000,422⟩,
  ⟨[11,11,11,10],0x4,0x18000000,423⟩,
  ⟨[11,11,11,11],0x4,0x18000000,424⟩,
  ⟨[12,9,9,9],0xc5,0x230582c0000000000000000000000000000000000000000000000003000000000,411⟩,
  ⟨[12,10,9,9],0x5,0x3018000000,412⟩,
  ⟨[12,10,10,8],0x5,0x3018000000,413⟩]
def gateData112 : Array RowGate := #[
  ⟨[12,10,10,9],0x4,0x18000000,414⟩,
  ⟨[12,10,10,10],0x4,0x18000000,415⟩,
  ⟨[12,11,9,9],0x4,0x18000000,416⟩,
  ⟨[12,11,10,8],0x4,0x18000000,417⟩,
  ⟨[12,11,10,9],0x4,0x18000000,418⟩,
  ⟨[12,11,10,10],0x4,0x18000000,419⟩,
  ⟨[12,11,11,7],0x4,0x18000000,420⟩,
  ⟨[12,11,11,8],0x4,0x18000000,421⟩,
  ⟨[12,11,11,9],0x4,0x18000000,422⟩,
  ⟨[12,11,11,10],0x4,0x18000000,423⟩,
  ⟨[12,11,11,11],0x4,0x18000000,424⟩,
  ⟨[12,12,9,9],0x4,0x18000000,425⟩,
  ⟨[12,12,10,8],0x4,0x18000000,426⟩,
  ⟨[12,12,10,9],0x4,0x18000000,427⟩,
  ⟨[12,12,10,10],0x4,0x180c0000,428⟩,
  ⟨[12,12,11,7],0x4,0x18000000,429⟩]
def gateData113 : Array RowGate := #[
  ⟨[12,12,11,8],0x4,0x18000000,430⟩,
  ⟨[12,12,11,9],0x4,0x18000000,431⟩,
  ⟨[12,12,11,10],0x4,0x180c0000,432⟩,
  ⟨[12,12,11,11],0x3,0xc0000,433⟩,
  ⟨[12,12,12,7],0x4,0x18000000,434⟩,
  ⟨[12,12,12,8],0x4,0x18000000,435⟩,
  ⟨[12,12,12,9],0x4,0x180c0000,436⟩,
  ⟨[12,12,12,10],0x3,0xc0000,437⟩,
  ⟨[12,12,12,11],0x3,0xc0000,438⟩,
  ⟨[12,12,12,12],0x3,0xc0000,439⟩,
  ⟨[13,9,9,9],0x5,0x3000000000,411⟩,
  ⟨[13,10,9,9],0x4,0x18000000,412⟩,
  ⟨[13,10,10,8],0x4,0x18000000,413⟩,
  ⟨[13,10,10,9],0x4,0x18000000,414⟩,
  ⟨[13,10,10,10],0x4,0x18000000,415⟩,
  ⟨[13,11,9,9],0x4,0x18000000,416⟩]
def gateData114 : Array RowGate := #[
  ⟨[13,11,10,8],0x4,0x18000000,417⟩,
  ⟨[13,11,10,9],0x4,0x18000000,418⟩,
  ⟨[13,11,10,10],0x4,0x180c0000,419⟩,
  ⟨[13,11,11,7],0x4,0x18000000,420⟩,
  ⟨[13,11,11,8],0x4,0x18000000,421⟩,
  ⟨[13,11,11,9],0x4,0x18000000,422⟩,
  ⟨[13,11,11,10],0x4,0x18000000,423⟩,
  ⟨[13,11,11,11],0x3,0x0,424⟩,
  ⟨[13,12,9,9],0x4,0x18000000,425⟩,
  ⟨[13,12,10,8],0x4,0x18000000,426⟩,
  ⟨[13,12,10,9],0x4,0x180c0000,427⟩,
  ⟨[13,12,10,10],0x4,0x1080c0000,428⟩,
  ⟨[13,12,11,7],0x4,0x18000000,429⟩,
  ⟨[13,12,11,8],0x4,0x18000000,430⟩,
  ⟨[13,12,11,9],0x4,0x18000000,431⟩,
  ⟨[13,12,11,10],0x3,0xc0000,432⟩]
def gateData115 : Array RowGate := #[
  ⟨[13,12,11,11],0x3,0xc0000,433⟩,
  ⟨[13,12,12,7],0x4,0x18000000,434⟩,
  ⟨[13,12,12,8],0x4,0x18000000,435⟩,
  ⟨[13,12,12,9],0x3,0xc0000,436⟩,
  ⟨[13,12,12,10],0x3,0xc0000,437⟩,
  ⟨[13,12,12,11],0x3,0xc0000,438⟩,
  ⟨[13,12,12,12],0x3,0xc0000,439⟩,
  ⟨[13,13,9,9],0x4,0x180c0000,440⟩,
  ⟨[13,13,10,8],0x4,0x180c0000,441⟩,
  ⟨[13,13,10,9],0x4,0x1080c0000,442⟩,
  ⟨[13,13,10,10],0x3,0x840000,443⟩,
  ⟨[13,13,11,7],0x4,0x180c0000,444⟩,
  ⟨[13,13,11,8],0x4,0x18000000,445⟩,
  ⟨[13,13,11,9],0x3,0xc0000,446⟩,
  ⟨[13,13,11,10],0x3,0xc0000,447⟩,
  ⟨[13,13,11,11],0x3,0xc0000,448⟩]
def gateData116 : Array RowGate := #[
  ⟨[13,13,12,7],0x4,0x18000000,449⟩,
  ⟨[13,13,12,8],0x3,0xc0000,450⟩,
  ⟨[13,13,12,9],0x3,0xc0000,451⟩,
  ⟨[13,13,12,10],0x3,0x840000,452⟩,
  ⟨[13,13,12,11],0x3,0xc0000,453⟩,
  ⟨[13,13,12,12],0x1,0x0,454⟩,
  ⟨[13,13,13,6],0x4,0x18000000,455⟩,
  ⟨[13,13,13,7],0x3,0xc0000,456⟩,
  ⟨[13,13,13,8],0x3,0xc0000,457⟩,
  ⟨[13,13,13,9],0x3,0xc0000,458⟩,
  ⟨[13,13,13,10],0x3,0xc0000,459⟩,
  ⟨[13,13,13,11],0x1,0x0,460⟩,
  ⟨[13,13,13,12],0x1,0x0,461⟩,
  ⟨[13,13,13,13],0x1,0x0,462⟩,
  ⟨[14,9,9,9],0x4,0x0,411⟩,
  ⟨[14,10,9,9],0x4,0x18000000,412⟩]
def gateData117 : Array RowGate := #[
  ⟨[14,10,10,8],0x4,0x18000000,413⟩,
  ⟨[14,10,10,9],0x4,0x18000000,414⟩,
  ⟨[14,10,10,10],0x4,0x18000000,415⟩,
  ⟨[14,11,9,9],0x4,0x18000000,416⟩,
  ⟨[14,11,10,8],0x4,0x18000000,417⟩,
  ⟨[14,11,10,9],0x4,0x18000000,418⟩,
  ⟨[14,11,10,10],0x4,0x180c0000,419⟩,
  ⟨[14,11,11,7],0x4,0x18000000,420⟩,
  ⟨[14,11,11,8],0x4,0x18000000,421⟩,
  ⟨[14,11,11,9],0x4,0x18000000,422⟩,
  ⟨[14,11,11,10],0x3,0xc0000,423⟩,
  ⟨[14,11,11,11],0x3,0x0,424⟩,
  ⟨[14,12,9,9],0x4,0x18000000,425⟩,
  ⟨[14,12,10,8],0x4,0x18000000,426⟩,
  ⟨[14,12,10,9],0x4,0x180c0000,427⟩,
  ⟨[14,12,10,10],0x3,0xc0000,428⟩]
def gateData118 : Array RowGate := #[
  ⟨[14,12,11,7],0x4,0x18000000,429⟩,
  ⟨[14,12,11,8],0x4,0x18000000,430⟩,
  ⟨[14,12,11,9],0x3,0xc0000,431⟩,
  ⟨[14,12,11,10],0x3,0xc0000,432⟩,
  ⟨[14,12,11,11],0x1,0x0,433⟩,
  ⟨[14,12,12,7],0x4,0x18000000,434⟩,
  ⟨[14,12,12,8],0x3,0xc0000,435⟩,
  ⟨[14,12,12,9],0x3,0xc0000,436⟩,
  ⟨[14,12,12,10],0x1,0x0,437⟩,
  ⟨[14,12,12,11],0x1,0x0,438⟩,
  ⟨[14,12,12,12],0x1,0x0,439⟩,
  ⟨[14,13,9,9],0x4,0x180c0000,440⟩,
  ⟨[14,13,10,8],0x4,0x180c0000,441⟩,
  ⟨[14,13,10,9],0x3,0xc0000,442⟩,
  ⟨[14,13,10,10],0x3,0x840000,443⟩,
  ⟨[14,13,11,7],0x4,0x180c0000,444⟩]
def gateData119 : Array RowGate := #[
  ⟨[14,13,11,8],0x3,0xc0000,445⟩,
  ⟨[14,13,11,9],0x3,0xc0000,446⟩,
  ⟨[14,13,11,10],0x1,0x0,447⟩,
  ⟨[14,13,11,11],0x1,0x0,448⟩,
  ⟨[14,13,12,7],0x3,0xc0000,449⟩,
  ⟨[14,13,12,8],0x3,0xc0000,450⟩,
  ⟨[14,13,12,9],0x1,0x0,451⟩,
  ⟨[14,13,12,10],0x1,0x0,452⟩,
  ⟨[14,13,12,11],0x1,0x0,453⟩,
  ⟨[14,13,12,12],0x1,0x0,454⟩,
  ⟨[14,13,13,6],0x3,0xc0000,455⟩,
  ⟨[14,13,13,7],0x3,0xc0000,456⟩,
  ⟨[14,13,13,8],0x1,0x0,457⟩,
  ⟨[14,13,13,9],0x1,0x0,458⟩,
  ⟨[14,13,13,10],0x1,0x0,459⟩,
  ⟨[14,13,13,11],0x1,0x0,460⟩]
def gateData120 : Array RowGate := #[
  ⟨[14,13,13,12],0x1,0x0,461⟩,
  ⟨[14,13,13,13],0x1,0x0,462⟩,
  ⟨[14,14,9,9],0x3,0xc0000,463⟩,
  ⟨[14,14,10,8],0x3,0xc0000,464⟩,
  ⟨[14,14,10,9],0x3,0x840000,465⟩,
  ⟨[14,14,10,10],0x1,0x0,466⟩,
  ⟨[14,14,11,7],0x3,0xc0000,467⟩,
  ⟨[14,14,11,8],0x3,0xc0000,468⟩,
  ⟨[14,14,11,9],0x1,0x0,469⟩,
  ⟨[14,14,11,10],0x1,0x0,470⟩,
  ⟨[14,14,11,11],0x1,0x0,471⟩,
  ⟨[14,14,12,7],0x3,0xc0000,472⟩,
  ⟨[14,14,12,8],0x1,0x0,473⟩,
  ⟨[14,14,12,9],0x1,0x0,474⟩,
  ⟨[14,14,12,10],0x1,0x0,475⟩,
  ⟨[14,14,12,11],0x1,0x0,476⟩]
def gateData121 : Array RowGate := #[
  ⟨[14,14,12,12],0x1,0x0,477⟩,
  ⟨[14,14,13,6],0x3,0xc0000,478⟩,
  ⟨[14,14,13,7],0x1,0x0,479⟩,
  ⟨[14,14,13,8],0x1,0x0,480⟩,
  ⟨[14,14,13,9],0x1,0x0,481⟩,
  ⟨[14,14,13,10],0x1,0x0,482⟩,
  ⟨[14,14,13,11],0x1,0x0,483⟩,
  ⟨[14,14,13,12],0x1,0x0,484⟩,
  ⟨[14,14,13,13],0x1,0x0,485⟩,
  ⟨[14,14,14,6],0x1,0x0,486⟩,
  ⟨[14,14,14,7],0x1,0x0,487⟩,
  ⟨[14,14,14,8],0x1,0x0,488⟩,
  ⟨[14,14,14,9],0x1,0x0,489⟩,
  ⟨[14,14,14,10],0x1,0x0,490⟩,
  ⟨[14,14,14,11],0x1,0x0,491⟩,
  ⟨[14,14,14,12],0x1,0x0,492⟩]
def gateData122 : Array RowGate := #[
  ⟨[14,14,14,13],0x1,0x0,493⟩,
  ⟨[14,14,14,14],0x1,0x0,494⟩,
  ⟨[15,9,9,9],0x4,0x18000000,411⟩,
  ⟨[15,10,9,9],0x4,0x18000000,412⟩,
  ⟨[15,10,10,8],0x4,0x18000000,413⟩,
  ⟨[15,10,10,9],0x4,0x18000000,414⟩,
  ⟨[15,10,10,10],0x4,0x108000000,415⟩,
  ⟨[15,11,9,9],0x4,0x18000000,416⟩,
  ⟨[15,11,10,8],0x4,0x18000000,417⟩,
  ⟨[15,11,10,9],0x4,0x108000000,418⟩,
  ⟨[15,11,10,10],0x1,0x0,419⟩,
  ⟨[15,11,11,7],0x4,0x18000000,420⟩,
  ⟨[15,11,11,8],0x4,0x18000000,421⟩,
  ⟨[15,11,11,9],0x1,0x0,422⟩,
  ⟨[15,11,11,10],0x1,0x0,423⟩,
  ⟨[15,11,11,11],0x1,0x0,424⟩]
def gateData123 : Array RowGate := #[
  ⟨[15,12,9,9],0x4,0x108000000,425⟩,
  ⟨[15,12,10,8],0x4,0x108000000,426⟩,
  ⟨[15,12,10,9],0x1,0x0,427⟩,
  ⟨[15,12,10,10],0x1,0x0,428⟩,
  ⟨[15,12,11,7],0x4,0x108000000,429⟩,
  ⟨[15,12,11,8],0x1,0x0,430⟩,
  ⟨[15,12,11,9],0x1,0x0,431⟩,
  ⟨[15,12,11,10],0x1,0x0,432⟩,
  ⟨[15,12,11,11],0x1,0x0,433⟩,
  ⟨[15,12,12,7],0x1,0x0,434⟩,
  ⟨[15,12,12,8],0x1,0x0,435⟩,
  ⟨[15,12,12,9],0x1,0x0,436⟩,
  ⟨[15,12,12,10],0x1,0x0,437⟩,
  ⟨[15,12,12,11],0x1,0x0,438⟩,
  ⟨[15,12,12,12],0x1,0x0,439⟩,
  ⟨[15,13,9,9],0x1,0x0,440⟩]
def gateData124 : Array RowGate := #[
  ⟨[15,13,10,8],0x1,0x0,441⟩,
  ⟨[15,13,10,9],0x1,0x0,442⟩,
  ⟨[15,13,10,10],0x1,0x0,443⟩,
  ⟨[15,13,11,7],0x1,0x0,444⟩,
  ⟨[15,13,11,8],0x1,0x0,445⟩,
  ⟨[15,13,11,9],0x1,0x0,446⟩,
  ⟨[15,13,11,10],0x1,0x0,447⟩,
  ⟨[15,13,11,11],0x1,0x0,448⟩,
  ⟨[15,13,12,7],0x1,0x0,449⟩,
  ⟨[15,13,12,8],0x1,0x0,450⟩,
  ⟨[15,13,12,9],0x1,0x0,451⟩,
  ⟨[15,13,12,10],0x1,0x0,452⟩,
  ⟨[15,13,12,11],0x1,0x0,453⟩,
  ⟨[15,13,12,12],0x1,0x0,454⟩,
  ⟨[15,13,13,6],0x1,0x0,455⟩,
  ⟨[15,13,13,7],0x1,0x0,456⟩]
def gateData125 : Array RowGate := #[
  ⟨[15,13,13,8],0x1,0x0,457⟩,
  ⟨[15,13,13,9],0x1,0x0,458⟩,
  ⟨[15,13,13,10],0x1,0x0,459⟩,
  ⟨[15,13,13,11],0x1,0x0,460⟩,
  ⟨[15,13,13,12],0x1,0x0,461⟩,
  ⟨[15,13,13,13],0x1,0x0,462⟩,
  ⟨[15,14,9,9],0x1,0x0,463⟩,
  ⟨[15,14,10,8],0x1,0x0,464⟩,
  ⟨[15,14,10,9],0x1,0x0,465⟩,
  ⟨[15,14,10,10],0x1,0x0,466⟩,
  ⟨[15,14,11,7],0x1,0x0,467⟩,
  ⟨[15,14,11,8],0x1,0x0,468⟩,
  ⟨[15,14,11,9],0x1,0x0,469⟩,
  ⟨[15,14,11,10],0x1,0x0,470⟩,
  ⟨[15,14,11,11],0x1,0x0,471⟩,
  ⟨[15,14,12,7],0x1,0x0,472⟩]
def gateData126 : Array RowGate := #[
  ⟨[15,14,12,8],0x1,0x0,473⟩,
  ⟨[15,14,12,9],0x1,0x0,474⟩,
  ⟨[15,14,12,10],0x1,0x0,475⟩,
  ⟨[15,14,12,11],0x1,0x0,476⟩,
  ⟨[15,14,12,12],0x1,0x0,477⟩,
  ⟨[15,14,13,6],0x1,0x0,478⟩,
  ⟨[15,14,13,7],0x1,0x0,479⟩,
  ⟨[15,14,13,8],0x1,0x0,480⟩,
  ⟨[15,14,13,9],0x1,0x0,481⟩,
  ⟨[15,14,13,10],0x1,0x0,482⟩,
  ⟨[15,14,13,11],0x1,0x0,483⟩,
  ⟨[15,14,13,12],0x1,0x0,484⟩,
  ⟨[15,14,13,13],0x1,0x0,485⟩,
  ⟨[15,14,14,6],0x1,0x0,486⟩,
  ⟨[15,14,14,7],0x1,0x0,487⟩,
  ⟨[15,14,14,8],0x1,0x0,488⟩]
def gateData127 : Array RowGate := #[
  ⟨[15,14,14,9],0x1,0x0,489⟩,
  ⟨[15,14,14,10],0x1,0x0,490⟩,
  ⟨[15,14,14,11],0x1,0x0,491⟩,
  ⟨[15,14,14,12],0x1,0x0,492⟩,
  ⟨[15,14,14,13],0x1,0x0,493⟩,
  ⟨[15,14,14,14],0x1,0x0,494⟩,
  ⟨[15,15,9,9],0x1,0x0,495⟩,
  ⟨[15,15,10,8],0x1,0x0,496⟩,
  ⟨[15,15,10,9],0x1,0x0,497⟩,
  ⟨[15,15,10,10],0x1,0x0,498⟩,
  ⟨[15,15,11,7],0x1,0x0,499⟩,
  ⟨[15,15,11,8],0x1,0x0,500⟩,
  ⟨[15,15,11,9],0x1,0x0,501⟩,
  ⟨[15,15,11,10],0x1,0x0,502⟩,
  ⟨[15,15,11,11],0x1,0x0,503⟩,
  ⟨[15,15,12,7],0x1,0x0,504⟩]
def gateData128 : Array RowGate := #[
  ⟨[15,15,12,8],0x1,0x0,505⟩,
  ⟨[15,15,12,9],0x1,0x0,506⟩,
  ⟨[15,15,12,10],0x1,0x0,507⟩,
  ⟨[15,15,12,11],0x1,0x0,508⟩,
  ⟨[15,15,12,12],0x1,0x0,509⟩,
  ⟨[15,15,13,6],0x1,0x0,510⟩,
  ⟨[15,15,13,7],0x1,0x0,511⟩,
  ⟨[15,15,13,8],0x1,0x0,512⟩,
  ⟨[15,15,13,9],0x1,0x0,513⟩,
  ⟨[15,15,13,10],0x1,0x0,514⟩,
  ⟨[15,15,13,11],0x1,0x0,515⟩,
  ⟨[15,15,13,12],0x1,0x0,516⟩,
  ⟨[15,15,13,13],0x1,0x0,517⟩,
  ⟨[15,15,14,6],0x1,0x0,518⟩,
  ⟨[15,15,14,7],0x1,0x0,519⟩,
  ⟨[15,15,14,8],0x1,0x0,520⟩]
def gateData129 : Array RowGate := #[
  ⟨[15,15,14,9],0x1,0x0,521⟩,
  ⟨[15,15,14,10],0x1,0x0,522⟩,
  ⟨[15,15,14,11],0x1,0x0,523⟩,
  ⟨[15,15,14,12],0x1,0x0,524⟩,
  ⟨[15,15,14,13],0x1,0x0,525⟩,
  ⟨[15,15,14,14],0x1,0x0,526⟩,
  ⟨[15,15,15,5],0x1,0x0,527⟩,
  ⟨[15,15,15,6],0x1,0x0,528⟩,
  ⟨[15,15,15,7],0x1,0x0,529⟩,
  ⟨[15,15,15,8],0x1,0x0,530⟩,
  ⟨[15,15,15,9],0x1,0x0,531⟩,
  ⟨[15,15,15,10],0x1,0x0,532⟩,
  ⟨[15,15,15,11],0x1,0x0,533⟩,
  ⟨[15,15,15,12],0x1,0x0,534⟩,
  ⟨[15,15,15,13],0x1,0x0,535⟩,
  ⟨[15,15,15,14],0x1,0x0,536⟩]
def gateData130 : Array RowGate := #[
  ⟨[15,15,15,15],0x1,0x0,537⟩,
  ⟨[16,9,9,9],0x4,0x18000000,411⟩,
  ⟨[16,10,9,9],0x1,0x0,412⟩,
  ⟨[16,10,10,8],0x1,0x0,413⟩,
  ⟨[16,10,10,9],0x1,0x0,414⟩,
  ⟨[16,10,10,10],0x1,0x0,415⟩,
  ⟨[16,11,9,9],0x1,0x0,416⟩,
  ⟨[16,11,10,8],0x1,0x0,417⟩,
  ⟨[16,11,10,9],0x1,0x0,418⟩,
  ⟨[16,11,10,10],0x1,0x0,419⟩,
  ⟨[16,11,11,7],0x1,0x0,420⟩,
  ⟨[16,11,11,8],0x1,0x0,421⟩,
  ⟨[16,11,11,9],0x1,0x0,422⟩,
  ⟨[16,11,11,10],0x1,0x0,423⟩,
  ⟨[16,11,11,11],0x1,0x0,424⟩,
  ⟨[16,12,9,9],0x1,0x0,425⟩]
def gateData131 : Array RowGate := #[
  ⟨[16,12,10,8],0x1,0x0,426⟩,
  ⟨[16,12,10,9],0x1,0x0,427⟩,
  ⟨[16,12,10,10],0x1,0x0,428⟩,
  ⟨[16,12,11,7],0x1,0x0,429⟩,
  ⟨[16,12,11,8],0x1,0x0,430⟩,
  ⟨[16,12,11,9],0x1,0x0,431⟩,
  ⟨[16,12,11,10],0x1,0x0,432⟩,
  ⟨[16,12,11,11],0x1,0x0,433⟩,
  ⟨[16,12,12,7],0x1,0x0,434⟩,
  ⟨[16,12,12,8],0x1,0x0,435⟩,
  ⟨[16,12,12,9],0x1,0x0,436⟩,
  ⟨[16,12,12,10],0x1,0x0,437⟩,
  ⟨[16,12,12,11],0x1,0x0,438⟩,
  ⟨[16,12,12,12],0x1,0x0,439⟩,
  ⟨[16,13,9,9],0x1,0x0,440⟩,
  ⟨[16,13,10,8],0x1,0x0,441⟩]
def gateData132 : Array RowGate := #[
  ⟨[16,13,10,9],0x1,0x0,442⟩,
  ⟨[16,13,10,10],0x1,0x0,443⟩,
  ⟨[16,13,11,7],0x1,0x0,444⟩,
  ⟨[16,13,11,8],0x1,0x0,445⟩,
  ⟨[16,13,11,9],0x1,0x0,446⟩,
  ⟨[16,13,11,10],0x1,0x0,447⟩,
  ⟨[16,13,11,11],0x1,0x0,448⟩,
  ⟨[16,13,12,7],0x1,0x0,449⟩,
  ⟨[16,13,12,8],0x1,0x0,450⟩,
  ⟨[16,13,12,9],0x1,0x0,451⟩,
  ⟨[16,13,12,10],0x1,0x0,452⟩,
  ⟨[16,13,12,11],0x1,0x0,453⟩,
  ⟨[16,13,12,12],0x1,0x0,454⟩,
  ⟨[16,13,13,6],0x1,0x0,455⟩,
  ⟨[16,13,13,7],0x1,0x0,456⟩,
  ⟨[16,13,13,8],0x1,0x0,457⟩]
def gateData133 : Array RowGate := #[
  ⟨[16,13,13,9],0x1,0x0,458⟩,
  ⟨[16,13,13,10],0x1,0x0,459⟩,
  ⟨[16,13,13,11],0x1,0x0,460⟩,
  ⟨[16,13,13,12],0x1,0x0,461⟩,
  ⟨[16,13,13,13],0x1,0x0,462⟩,
  ⟨[16,14,9,9],0x1,0x0,463⟩,
  ⟨[16,14,10,8],0x1,0x0,464⟩,
  ⟨[16,14,10,9],0x1,0x0,465⟩,
  ⟨[16,14,10,10],0x1,0x0,466⟩,
  ⟨[16,14,11,7],0x1,0x0,467⟩,
  ⟨[16,14,11,8],0x1,0x0,468⟩,
  ⟨[16,14,11,9],0x1,0x0,469⟩,
  ⟨[16,14,11,10],0x1,0x0,470⟩,
  ⟨[16,14,11,11],0x1,0x0,471⟩,
  ⟨[16,14,12,7],0x1,0x0,472⟩,
  ⟨[16,14,12,8],0x1,0x0,473⟩]
def gateData134 : Array RowGate := #[
  ⟨[16,14,12,9],0x1,0x0,474⟩,
  ⟨[16,14,12,10],0x1,0x0,475⟩,
  ⟨[16,14,12,11],0x1,0x0,476⟩,
  ⟨[16,14,12,12],0x1,0x0,477⟩,
  ⟨[16,14,13,6],0x1,0x0,478⟩,
  ⟨[16,14,13,7],0x1,0x0,479⟩,
  ⟨[16,14,13,8],0x1,0x0,480⟩,
  ⟨[16,14,13,9],0x1,0x0,481⟩,
  ⟨[16,14,13,10],0x1,0x0,482⟩,
  ⟨[16,14,13,11],0x1,0x0,483⟩,
  ⟨[16,14,13,12],0x1,0x0,484⟩,
  ⟨[16,14,13,13],0x1,0x0,485⟩,
  ⟨[16,14,14,6],0x1,0x0,486⟩,
  ⟨[16,14,14,7],0x1,0x0,487⟩,
  ⟨[16,14,14,8],0x1,0x0,488⟩,
  ⟨[16,14,14,9],0x1,0x0,489⟩]
def gateData135 : Array RowGate := #[
  ⟨[16,14,14,10],0x1,0x0,490⟩,
  ⟨[16,14,14,11],0x1,0x0,491⟩,
  ⟨[16,14,14,12],0x1,0x0,492⟩,
  ⟨[16,14,14,13],0x1,0x0,493⟩,
  ⟨[16,14,14,14],0x1,0x0,494⟩,
  ⟨[16,15,9,9],0x1,0x0,495⟩,
  ⟨[16,15,10,8],0x1,0x0,496⟩,
  ⟨[16,15,10,9],0x1,0x0,497⟩,
  ⟨[16,15,10,10],0x1,0x0,498⟩,
  ⟨[16,15,11,7],0x1,0x0,499⟩,
  ⟨[16,15,11,8],0x1,0x0,500⟩,
  ⟨[16,15,11,9],0x1,0x0,501⟩,
  ⟨[16,15,11,10],0x1,0x0,502⟩,
  ⟨[16,15,11,11],0x1,0x0,503⟩,
  ⟨[16,15,12,7],0x1,0x0,504⟩,
  ⟨[16,15,12,8],0x1,0x0,505⟩]
def gateData136 : Array RowGate := #[
  ⟨[16,15,12,9],0x1,0x0,506⟩,
  ⟨[16,15,12,10],0x1,0x0,507⟩,
  ⟨[16,15,12,11],0x1,0x0,508⟩,
  ⟨[16,15,12,12],0x1,0x0,509⟩,
  ⟨[16,15,13,6],0x1,0x0,510⟩,
  ⟨[16,15,13,7],0x1,0x0,511⟩,
  ⟨[16,15,13,8],0x1,0x0,512⟩,
  ⟨[16,15,13,9],0x1,0x0,513⟩,
  ⟨[16,15,13,10],0x1,0x0,514⟩,
  ⟨[16,15,13,11],0x1,0x0,515⟩,
  ⟨[16,15,13,12],0x1,0x0,516⟩,
  ⟨[16,15,13,13],0x1,0x0,517⟩,
  ⟨[16,15,14,6],0x1,0x0,518⟩,
  ⟨[16,15,14,7],0x1,0x0,519⟩,
  ⟨[16,15,14,8],0x1,0x0,520⟩,
  ⟨[16,15,14,9],0x1,0x0,521⟩]
def gateData137 : Array RowGate := #[
  ⟨[16,15,14,10],0x1,0x0,522⟩,
  ⟨[16,15,14,11],0x1,0x0,523⟩,
  ⟨[16,15,14,12],0x1,0x0,524⟩,
  ⟨[16,15,14,13],0x1,0x0,525⟩,
  ⟨[16,15,14,14],0x1,0x0,526⟩,
  ⟨[16,15,15,5],0x1,0x0,527⟩,
  ⟨[16,15,15,6],0x1,0x0,528⟩,
  ⟨[16,15,15,7],0x1,0x0,529⟩,
  ⟨[16,15,15,8],0x1,0x0,530⟩,
  ⟨[16,15,15,9],0x1,0x0,531⟩,
  ⟨[16,15,15,10],0x1,0x0,532⟩,
  ⟨[16,15,15,11],0x1,0x0,533⟩,
  ⟨[16,15,15,12],0x1,0x0,534⟩,
  ⟨[16,15,15,13],0x1,0x0,535⟩,
  ⟨[16,16,9,9],0x1,0x0,538⟩,
  ⟨[16,16,10,8],0x1,0x0,539⟩]
def gateData138 : Array RowGate := #[
  ⟨[16,16,10,9],0x1,0x0,540⟩,
  ⟨[16,16,10,10],0x1,0x0,541⟩,
  ⟨[16,16,11,7],0x1,0x0,542⟩,
  ⟨[16,16,11,8],0x1,0x0,543⟩,
  ⟨[16,16,11,9],0x1,0x0,544⟩,
  ⟨[16,16,11,10],0x1,0x0,545⟩,
  ⟨[16,16,11,11],0x1,0x0,546⟩,
  ⟨[16,16,12,7],0x1,0x0,547⟩,
  ⟨[16,16,12,8],0x1,0x0,548⟩,
  ⟨[16,16,12,9],0x1,0x0,549⟩,
  ⟨[16,16,12,10],0x1,0x0,550⟩,
  ⟨[16,16,12,11],0x1,0x0,551⟩,
  ⟨[16,16,12,12],0x1,0x0,552⟩,
  ⟨[16,16,13,6],0x1,0x0,553⟩,
  ⟨[16,16,13,7],0x1,0x0,554⟩,
  ⟨[16,16,13,8],0x1,0x0,555⟩]
def gateData139 : Array RowGate := #[
  ⟨[16,16,13,9],0x1,0x0,556⟩,
  ⟨[16,16,13,10],0x1,0x0,557⟩,
  ⟨[16,16,13,11],0x1,0x0,558⟩,
  ⟨[16,16,13,12],0x1,0x0,559⟩,
  ⟨[16,16,13,13],0x1,0x0,560⟩,
  ⟨[16,16,14,6],0x1,0x0,561⟩,
  ⟨[16,16,14,7],0x1,0x0,562⟩,
  ⟨[16,16,14,8],0x1,0x0,563⟩,
  ⟨[16,16,14,9],0x1,0x0,564⟩,
  ⟨[16,16,14,10],0x1,0x0,565⟩,
  ⟨[16,16,14,11],0x1,0x0,566⟩,
  ⟨[16,16,14,12],0x1,0x0,567⟩,
  ⟨[16,16,14,13],0x1,0x0,568⟩,
  ⟨[16,16,15,5],0x1,0x0,570⟩,
  ⟨[16,16,15,6],0x1,0x0,571⟩,
  ⟨[16,16,15,7],0x1,0x0,572⟩]
def gateData140 : Array RowGate := #[
  ⟨[16,16,15,8],0x1,0x0,573⟩,
  ⟨[16,16,15,9],0x1,0x0,574⟩,
  ⟨[16,16,15,10],0x1,0x0,575⟩,
  ⟨[16,16,15,11],0x1,0x0,576⟩,
  ⟨[16,16,15,12],0x1,0x0,577⟩,
  ⟨[16,16,16,5],0x1,0x0,581⟩,
  ⟨[16,16,16,6],0x1,0x0,582⟩,
  ⟨[16,16,16,7],0x1,0x0,583⟩,
  ⟨[16,16,16,8],0x1,0x0,584⟩,
  ⟨[16,16,16,9],0x1,0x0,585⟩,
  ⟨[16,16,16,10],0x1,0x0,586⟩,
  ⟨[16,16,16,11],0x1,0x0,587⟩,
  ⟨[17,9,9,9],0x1,0x0,411⟩,
  ⟨[17,10,9,9],0x1,0x0,412⟩,
  ⟨[17,10,10,8],0x1,0x0,413⟩,
  ⟨[17,10,10,9],0x1,0x0,414⟩]
def gateData141 : Array RowGate := #[
  ⟨[17,10,10,10],0x1,0x0,415⟩,
  ⟨[17,11,9,9],0x1,0x0,416⟩,
  ⟨[17,11,10,8],0x1,0x0,417⟩,
  ⟨[17,11,10,9],0x1,0x0,418⟩,
  ⟨[17,11,10,10],0x1,0x0,419⟩,
  ⟨[17,11,11,7],0x1,0x0,420⟩,
  ⟨[17,11,11,8],0x1,0x0,421⟩,
  ⟨[17,11,11,9],0x1,0x0,422⟩,
  ⟨[17,11,11,10],0x1,0x0,423⟩,
  ⟨[17,11,11,11],0x1,0x0,424⟩,
  ⟨[17,12,9,9],0x1,0x0,425⟩,
  ⟨[17,12,10,8],0x1,0x0,426⟩,
  ⟨[17,12,10,9],0x1,0x0,427⟩,
  ⟨[17,12,10,10],0x1,0x0,428⟩,
  ⟨[17,12,11,7],0x1,0x0,429⟩,
  ⟨[17,12,11,8],0x1,0x0,430⟩]
def gateData142 : Array RowGate := #[
  ⟨[17,12,11,9],0x1,0x0,431⟩,
  ⟨[17,12,11,10],0x1,0x0,432⟩,
  ⟨[17,12,11,11],0x1,0x0,433⟩,
  ⟨[17,12,12,7],0x1,0x0,434⟩,
  ⟨[17,12,12,8],0x1,0x0,435⟩,
  ⟨[17,12,12,9],0x1,0x0,436⟩,
  ⟨[17,12,12,10],0x1,0x0,437⟩,
  ⟨[17,12,12,11],0x1,0x0,438⟩,
  ⟨[17,12,12,12],0x1,0x0,439⟩,
  ⟨[17,13,9,9],0x1,0x0,440⟩,
  ⟨[17,13,10,8],0x1,0x0,441⟩,
  ⟨[17,13,10,9],0x1,0x0,442⟩,
  ⟨[17,13,10,10],0x1,0x0,443⟩,
  ⟨[17,13,11,7],0x1,0x0,444⟩,
  ⟨[17,13,11,8],0x1,0x0,445⟩,
  ⟨[17,13,11,9],0x1,0x0,446⟩]
def gateData143 : Array RowGate := #[
  ⟨[17,13,11,10],0x1,0x0,447⟩,
  ⟨[17,13,11,11],0x1,0x0,448⟩,
  ⟨[17,13,12,7],0x1,0x0,449⟩,
  ⟨[17,13,12,8],0x1,0x0,450⟩,
  ⟨[17,13,12,9],0x1,0x0,451⟩,
  ⟨[17,13,12,10],0x1,0x0,452⟩,
  ⟨[17,13,12,11],0x1,0x0,453⟩,
  ⟨[17,13,12,12],0x1,0x0,454⟩,
  ⟨[17,13,13,6],0x1,0x0,455⟩,
  ⟨[17,13,13,7],0x1,0x0,456⟩,
  ⟨[17,13,13,8],0x1,0x0,457⟩,
  ⟨[17,13,13,9],0x1,0x0,458⟩,
  ⟨[17,13,13,10],0x1,0x0,459⟩,
  ⟨[17,13,13,11],0x1,0x0,460⟩,
  ⟨[17,13,13,12],0x1,0x0,461⟩,
  ⟨[17,13,13,13],0x1,0x0,462⟩]
def gateData144 : Array RowGate := #[
  ⟨[17,14,9,9],0x1,0x0,463⟩,
  ⟨[17,14,10,8],0x1,0x0,464⟩,
  ⟨[17,14,10,9],0x1,0x0,465⟩,
  ⟨[17,14,10,10],0x1,0x0,466⟩,
  ⟨[17,14,11,7],0x1,0x0,467⟩,
  ⟨[17,14,11,8],0x1,0x0,468⟩,
  ⟨[17,14,11,9],0x1,0x0,469⟩,
  ⟨[17,14,11,10],0x1,0x0,470⟩,
  ⟨[17,14,11,11],0x1,0x0,471⟩,
  ⟨[17,14,12,7],0x1,0x0,472⟩,
  ⟨[17,14,12,8],0x1,0x0,473⟩,
  ⟨[17,14,12,9],0x1,0x0,474⟩,
  ⟨[17,14,12,10],0x1,0x0,475⟩,
  ⟨[17,14,12,11],0x1,0x0,476⟩,
  ⟨[17,14,12,12],0x1,0x0,477⟩,
  ⟨[17,14,13,6],0x1,0x0,478⟩]
def gateData145 : Array RowGate := #[
  ⟨[17,14,13,7],0x1,0x0,479⟩,
  ⟨[17,14,13,8],0x1,0x0,480⟩,
  ⟨[17,14,13,9],0x1,0x0,481⟩,
  ⟨[17,14,13,10],0x1,0x0,482⟩,
  ⟨[17,14,13,11],0x1,0x0,483⟩,
  ⟨[17,14,13,12],0x1,0x0,484⟩,
  ⟨[17,14,13,13],0x1,0x0,485⟩,
  ⟨[17,14,14,6],0x1,0x0,486⟩,
  ⟨[17,14,14,7],0x1,0x0,487⟩,
  ⟨[17,14,14,8],0x1,0x0,488⟩,
  ⟨[17,14,14,9],0x1,0x0,489⟩,
  ⟨[17,14,14,10],0x1,0x0,490⟩,
  ⟨[17,14,14,11],0x1,0x0,491⟩,
  ⟨[17,14,14,12],0x1,0x0,492⟩,
  ⟨[17,14,14,13],0x1,0x0,493⟩,
  ⟨[17,15,9,9],0x1,0x0,495⟩]
def gateData146 : Array RowGate := #[
  ⟨[17,15,10,8],0x1,0x0,496⟩,
  ⟨[17,15,10,9],0x1,0x0,497⟩,
  ⟨[17,15,10,10],0x1,0x0,498⟩,
  ⟨[17,15,11,7],0x1,0x0,499⟩,
  ⟨[17,15,11,8],0x1,0x0,500⟩,
  ⟨[17,15,11,9],0x1,0x0,501⟩,
  ⟨[17,15,11,10],0x1,0x0,502⟩,
  ⟨[17,15,11,11],0x1,0x0,503⟩,
  ⟨[17,15,12,7],0x1,0x0,504⟩,
  ⟨[17,15,12,8],0x1,0x0,505⟩,
  ⟨[17,15,12,9],0x1,0x0,506⟩,
  ⟨[17,15,12,10],0x1,0x0,507⟩,
  ⟨[17,15,12,11],0x1,0x0,508⟩,
  ⟨[17,15,12,12],0x1,0x0,509⟩,
  ⟨[17,15,13,6],0x1,0x0,510⟩,
  ⟨[17,15,13,7],0x1,0x0,511⟩]
def gateData147 : Array RowGate := #[
  ⟨[17,15,13,8],0x1,0x0,512⟩,
  ⟨[17,15,13,9],0x1,0x0,513⟩,
  ⟨[17,15,13,10],0x1,0x0,514⟩,
  ⟨[17,15,13,11],0x1,0x0,515⟩,
  ⟨[17,15,13,12],0x1,0x0,516⟩,
  ⟨[17,15,13,13],0x1,0x0,517⟩,
  ⟨[17,15,14,6],0x1,0x0,518⟩,
  ⟨[17,15,14,7],0x1,0x0,519⟩,
  ⟨[17,15,14,8],0x1,0x0,520⟩,
  ⟨[17,15,14,9],0x1,0x0,521⟩,
  ⟨[17,15,14,10],0x1,0x0,522⟩,
  ⟨[17,15,14,11],0x1,0x0,523⟩,
  ⟨[17,15,14,12],0x1,0x0,524⟩,
  ⟨[17,15,15,5],0x1,0x0,527⟩,
  ⟨[17,15,15,6],0x1,0x0,528⟩,
  ⟨[17,15,15,7],0x1,0x0,529⟩]
def gateData148 : Array RowGate := #[
  ⟨[17,15,15,8],0x1,0x0,530⟩,
  ⟨[17,15,15,9],0x1,0x0,531⟩,
  ⟨[17,15,15,10],0x1,0x0,532⟩,
  ⟨[17,15,15,11],0x1,0x0,533⟩,
  ⟨[17,16,9,9],0x1,0x0,538⟩,
  ⟨[17,16,10,8],0x1,0x0,539⟩,
  ⟨[17,16,10,9],0x1,0x0,540⟩,
  ⟨[17,16,10,10],0x1,0x0,541⟩,
  ⟨[17,16,11,7],0x1,0x0,542⟩,
  ⟨[17,16,11,8],0x1,0x0,543⟩,
  ⟨[17,16,11,9],0x1,0x0,544⟩,
  ⟨[17,16,11,10],0x1,0x0,545⟩,
  ⟨[17,16,11,11],0x1,0x0,546⟩,
  ⟨[17,16,12,7],0x1,0x0,547⟩,
  ⟨[17,16,12,8],0x1,0x0,548⟩,
  ⟨[17,16,12,9],0x1,0x0,549⟩]
def gateData149 : Array RowGate := #[
  ⟨[17,16,12,10],0x1,0x0,550⟩,
  ⟨[17,16,12,11],0x1,0x0,551⟩,
  ⟨[17,16,12,12],0x1,0x0,552⟩,
  ⟨[17,16,13,6],0x1,0x0,553⟩,
  ⟨[17,16,13,7],0x1,0x0,554⟩,
  ⟨[17,16,13,8],0x1,0x0,555⟩,
  ⟨[17,16,13,9],0x1,0x0,556⟩,
  ⟨[17,16,13,10],0x1,0x0,557⟩,
  ⟨[17,16,13,11],0x1,0x0,558⟩,
  ⟨[17,16,13,12],0x1,0x0,559⟩,
  ⟨[17,16,14,6],0x1,0x0,561⟩,
  ⟨[17,16,14,7],0x1,0x0,562⟩,
  ⟨[17,16,14,8],0x1,0x0,563⟩,
  ⟨[17,16,14,9],0x1,0x0,564⟩,
  ⟨[17,16,14,10],0x1,0x0,565⟩,
  ⟨[17,16,14,11],0x1,0x0,566⟩]
def gateData150 : Array RowGate := #[
  ⟨[17,16,15,5],0x1,0x0,570⟩,
  ⟨[17,16,15,6],0x1,0x0,571⟩,
  ⟨[17,16,15,7],0x1,0x0,572⟩,
  ⟨[17,16,15,8],0x1,0x0,573⟩,
  ⟨[17,16,15,9],0x1,0x0,574⟩,
  ⟨[17,16,15,10],0x1,0x0,575⟩,
  ⟨[17,16,16,5],0x1,0x0,581⟩,
  ⟨[17,16,16,6],0x1,0x0,582⟩,
  ⟨[17,16,16,7],0x1,0x0,583⟩,
  ⟨[17,16,16,8],0x1,0x0,584⟩,
  ⟨[17,16,16,9],0x1,0x0,585⟩,
  ⟨[17,17,9,9],0x1,0x0,593⟩,
  ⟨[17,17,10,8],0x1,0x0,594⟩,
  ⟨[17,17,10,9],0x1,0x0,595⟩,
  ⟨[17,17,10,10],0x1,0x0,596⟩,
  ⟨[17,17,11,7],0x1,0x0,597⟩]
def gateData151 : Array RowGate := #[
  ⟨[17,17,11,8],0x1,0x0,598⟩,
  ⟨[17,17,11,9],0x1,0x0,599⟩,
  ⟨[17,17,11,10],0x1,0x0,600⟩,
  ⟨[17,17,11,11],0x1,0x0,601⟩,
  ⟨[17,17,12,7],0x1,0x0,602⟩,
  ⟨[17,17,12,8],0x1,0x0,603⟩,
  ⟨[17,17,12,9],0x1,0x0,604⟩,
  ⟨[17,17,12,10],0x1,0x0,605⟩,
  ⟨[17,17,12,11],0x1,0x0,606⟩,
  ⟨[17,17,12,12],0x1,0x0,607⟩,
  ⟨[17,17,13,6],0x1,0x0,608⟩,
  ⟨[17,17,13,7],0x1,0x0,609⟩,
  ⟨[17,17,13,8],0x1,0x0,610⟩,
  ⟨[17,17,13,9],0x1,0x0,611⟩,
  ⟨[17,17,13,10],0x1,0x0,612⟩,
  ⟨[17,17,13,11],0x1,0x0,613⟩]
def gateData152 : Array RowGate := #[
  ⟨[17,17,14,6],0x1,0x0,616⟩,
  ⟨[17,17,14,7],0x1,0x0,617⟩,
  ⟨[17,17,14,8],0x1,0x0,618⟩,
  ⟨[17,17,14,9],0x1,0x0,619⟩,
  ⟨[17,17,14,10],0x1,0x0,620⟩,
  ⟨[17,17,15,5],0x1,0x0,625⟩,
  ⟨[17,17,15,6],0x1,0x0,626⟩,
  ⟨[17,17,15,7],0x1,0x0,627⟩,
  ⟨[17,17,15,8],0x1,0x0,628⟩,
  ⟨[17,17,15,9],0x1,0x0,629⟩,
  ⟨[17,17,16,5],0x1,0x0,636⟩,
  ⟨[17,17,16,6],0x1,0x0,637⟩,
  ⟨[17,17,16,7],0x1,0x0,638⟩,
  ⟨[17,17,16,8],0x1,0x0,639⟩,
  ⟨[17,17,17,5],0x1,0x0,648⟩,
  ⟨[17,17,17,6],0x1,0x0,649⟩]
def gateData153 : Array RowGate := #[
  ⟨[17,17,17,7],0x1,0x0,650⟩,
  ⟨[18,9,9,9],0x1,0x0,411⟩,
  ⟨[18,10,9,9],0x1,0x0,412⟩,
  ⟨[18,10,10,8],0x1,0x0,413⟩,
  ⟨[18,10,10,9],0x1,0x0,414⟩,
  ⟨[18,10,10,10],0x1,0x0,415⟩,
  ⟨[18,11,9,9],0x1,0x0,416⟩,
  ⟨[18,11,10,8],0x1,0x0,417⟩,
  ⟨[18,11,10,9],0x1,0x0,418⟩,
  ⟨[18,11,10,10],0x1,0x0,419⟩,
  ⟨[18,11,11,7],0x1,0x0,420⟩,
  ⟨[18,11,11,8],0x1,0x0,421⟩,
  ⟨[18,11,11,9],0x1,0x0,422⟩,
  ⟨[18,11,11,10],0x1,0x0,423⟩,
  ⟨[18,11,11,11],0x1,0x0,424⟩,
  ⟨[18,12,9,9],0x1,0x0,425⟩]
def gateData154 : Array RowGate := #[
  ⟨[18,12,10,8],0x1,0x0,426⟩,
  ⟨[18,12,10,9],0x1,0x0,427⟩,
  ⟨[18,12,10,10],0x1,0x0,428⟩,
  ⟨[18,12,11,7],0x1,0x0,429⟩,
  ⟨[18,12,11,8],0x1,0x0,430⟩,
  ⟨[18,12,11,9],0x1,0x0,431⟩,
  ⟨[18,12,11,10],0x1,0x0,432⟩,
  ⟨[18,12,11,11],0x1,0x0,433⟩,
  ⟨[18,12,12,7],0x1,0x0,434⟩,
  ⟨[18,12,12,8],0x1,0x0,435⟩,
  ⟨[18,12,12,9],0x1,0x0,436⟩,
  ⟨[18,12,12,10],0x1,0x0,437⟩,
  ⟨[18,12,12,11],0x1,0x0,438⟩,
  ⟨[18,12,12,12],0x1,0x0,439⟩,
  ⟨[18,13,9,9],0x1,0x0,440⟩,
  ⟨[18,13,10,8],0x1,0x0,441⟩]
def gateData155 : Array RowGate := #[
  ⟨[18,13,10,9],0x1,0x0,442⟩,
  ⟨[18,13,10,10],0x1,0x0,443⟩,
  ⟨[18,13,11,7],0x1,0x0,444⟩,
  ⟨[18,13,11,8],0x1,0x0,445⟩,
  ⟨[18,13,11,9],0x1,0x0,446⟩,
  ⟨[18,13,11,10],0x1,0x0,447⟩,
  ⟨[18,13,11,11],0x1,0x0,448⟩,
  ⟨[18,13,12,7],0x1,0x0,449⟩,
  ⟨[18,13,12,8],0x1,0x0,450⟩,
  ⟨[18,13,12,9],0x1,0x0,451⟩,
  ⟨[18,13,12,10],0x1,0x0,452⟩,
  ⟨[18,13,12,11],0x1,0x0,453⟩,
  ⟨[18,13,12,12],0x1,0x0,454⟩,
  ⟨[18,13,13,6],0x1,0x0,455⟩,
  ⟨[18,13,13,7],0x1,0x0,456⟩,
  ⟨[18,13,13,8],0x1,0x0,457⟩]
def gateData156 : Array RowGate := #[
  ⟨[18,13,13,9],0x1,0x0,458⟩,
  ⟨[18,13,13,10],0x1,0x0,459⟩,
  ⟨[18,13,13,11],0x1,0x0,460⟩,
  ⟨[18,13,13,12],0x1,0x0,461⟩,
  ⟨[18,13,13,13],0x1,0x0,462⟩,
  ⟨[18,14,9,9],0x1,0x0,463⟩,
  ⟨[18,14,10,8],0x1,0x0,464⟩,
  ⟨[18,14,10,9],0x1,0x0,465⟩,
  ⟨[18,14,10,10],0x1,0x0,466⟩,
  ⟨[18,14,11,7],0x1,0x0,467⟩,
  ⟨[18,14,11,8],0x1,0x0,468⟩,
  ⟨[18,14,11,9],0x1,0x0,469⟩,
  ⟨[18,14,11,10],0x1,0x0,470⟩,
  ⟨[18,14,11,11],0x1,0x0,471⟩,
  ⟨[18,14,12,7],0x1,0x0,472⟩,
  ⟨[18,14,12,8],0x1,0x0,473⟩]
def gateData157 : Array RowGate := #[
  ⟨[18,14,12,9],0x1,0x0,474⟩,
  ⟨[18,14,12,10],0x1,0x0,475⟩,
  ⟨[18,14,12,11],0x1,0x0,476⟩,
  ⟨[18,14,12,12],0x1,0x0,477⟩,
  ⟨[18,14,13,6],0x1,0x0,478⟩,
  ⟨[18,14,13,7],0x1,0x0,479⟩,
  ⟨[18,14,13,8],0x1,0x0,480⟩,
  ⟨[18,14,13,9],0x1,0x0,481⟩,
  ⟨[18,14,13,10],0x1,0x0,482⟩,
  ⟨[18,14,13,11],0x1,0x0,483⟩,
  ⟨[18,14,13,12],0x1,0x0,484⟩,
  ⟨[18,14,14,6],0x1,0x0,486⟩,
  ⟨[18,14,14,7],0x1,0x0,487⟩,
  ⟨[18,14,14,8],0x1,0x0,488⟩,
  ⟨[18,14,14,9],0x1,0x0,489⟩,
  ⟨[18,14,14,10],0x1,0x0,490⟩]
def gateData158 : Array RowGate := #[
  ⟨[18,14,14,11],0x1,0x0,491⟩,
  ⟨[18,15,9,9],0x1,0x0,495⟩,
  ⟨[18,15,10,8],0x1,0x0,496⟩,
  ⟨[18,15,10,9],0x1,0x0,497⟩,
  ⟨[18,15,10,10],0x1,0x0,498⟩,
  ⟨[18,15,11,7],0x1,0x0,499⟩,
  ⟨[18,15,11,8],0x1,0x0,500⟩,
  ⟨[18,15,11,9],0x1,0x0,501⟩,
  ⟨[18,15,11,10],0x1,0x0,502⟩,
  ⟨[18,15,11,11],0x1,0x0,503⟩,
  ⟨[18,15,12,7],0x1,0x0,504⟩,
  ⟨[18,15,12,8],0x1,0x0,505⟩,
  ⟨[18,15,12,9],0x1,0x0,506⟩,
  ⟨[18,15,12,10],0x1,0x0,507⟩,
  ⟨[18,15,12,11],0x1,0x0,508⟩,
  ⟨[18,15,12,12],0x1,0x0,509⟩]
def gateData159 : Array RowGate := #[
  ⟨[18,15,13,6],0x1,0x0,510⟩,
  ⟨[18,15,13,7],0x1,0x0,511⟩,
  ⟨[18,15,13,8],0x1,0x0,512⟩,
  ⟨[18,15,13,9],0x1,0x0,513⟩,
  ⟨[18,15,13,10],0x1,0x0,514⟩,
  ⟨[18,15,13,11],0x1,0x0,515⟩,
  ⟨[18,15,14,6],0x1,0x0,518⟩,
  ⟨[18,15,14,7],0x1,0x0,519⟩,
  ⟨[18,15,14,8],0x1,0x0,520⟩,
  ⟨[18,15,14,9],0x1,0x0,521⟩,
  ⟨[18,15,14,10],0x1,0x0,522⟩,
  ⟨[18,15,15,5],0x1,0x0,527⟩,
  ⟨[18,15,15,6],0x1,0x0,528⟩,
  ⟨[18,15,15,7],0x1,0x0,529⟩,
  ⟨[18,15,15,8],0x1,0x0,530⟩,
  ⟨[18,15,15,9],0x1,0x0,531⟩]
def gateData160 : Array RowGate := #[
  ⟨[18,16,9,9],0x1,0x0,538⟩,
  ⟨[18,16,10,8],0x1,0x0,539⟩,
  ⟨[18,16,10,9],0x1,0x0,540⟩,
  ⟨[18,16,10,10],0x1,0x0,541⟩,
  ⟨[18,16,11,7],0x1,0x0,542⟩,
  ⟨[18,16,11,8],0x1,0x0,543⟩,
  ⟨[18,16,11,9],0x1,0x0,544⟩,
  ⟨[18,16,11,10],0x1,0x0,545⟩,
  ⟨[18,16,11,11],0x1,0x0,546⟩,
  ⟨[18,16,12,7],0x1,0x0,547⟩,
  ⟨[18,16,12,8],0x1,0x0,548⟩,
  ⟨[18,16,12,9],0x1,0x0,549⟩,
  ⟨[18,16,12,10],0x1,0x0,550⟩,
  ⟨[18,16,12,11],0x1,0x0,551⟩,
  ⟨[18,16,13,6],0x1,0x0,553⟩,
  ⟨[18,16,13,7],0x1,0x0,554⟩]
def gateData161 : Array RowGate := #[
  ⟨[18,16,13,8],0x1,0x0,555⟩,
  ⟨[18,16,13,9],0x1,0x0,556⟩,
  ⟨[18,16,13,10],0x1,0x0,557⟩,
  ⟨[18,16,14,6],0x1,0x0,561⟩,
  ⟨[18,16,14,7],0x1,0x0,562⟩,
  ⟨[18,16,14,8],0x1,0x0,563⟩,
  ⟨[18,16,14,9],0x1,0x0,564⟩,
  ⟨[18,16,15,5],0x1,0x0,570⟩,
  ⟨[18,16,15,6],0x1,0x0,571⟩,
  ⟨[18,16,15,7],0x1,0x0,572⟩,
  ⟨[18,16,15,8],0x1,0x0,573⟩,
  ⟨[18,16,16,5],0x1,0x0,581⟩,
  ⟨[18,16,16,6],0x1,0x0,582⟩,
  ⟨[18,16,16,7],0x1,0x0,583⟩,
  ⟨[18,17,9,9],0x1,0x0,593⟩,
  ⟨[18,17,10,8],0x1,0x0,594⟩]
def gateData162 : Array RowGate := #[
  ⟨[18,17,10,9],0x1,0x0,595⟩,
  ⟨[18,17,10,10],0x1,0x0,596⟩,
  ⟨[18,17,11,7],0x1,0x0,597⟩,
  ⟨[18,17,11,8],0x1,0x0,598⟩,
  ⟨[18,17,11,9],0x1,0x0,599⟩,
  ⟨[18,17,11,10],0x1,0x0,600⟩,
  ⟨[18,17,11,11],0x1,0x0,601⟩,
  ⟨[18,17,12,7],0x1,0x0,602⟩,
  ⟨[18,17,12,8],0x1,0x0,603⟩,
  ⟨[18,17,12,9],0x1,0x0,604⟩,
  ⟨[18,17,12,10],0x1,0x0,605⟩,
  ⟨[18,17,13,6],0x1,0x0,608⟩,
  ⟨[18,17,13,7],0x1,0x0,609⟩,
  ⟨[18,17,13,8],0x1,0x0,610⟩,
  ⟨[18,17,13,9],0x1,0x0,611⟩,
  ⟨[18,17,14,6],0x1,0x0,616⟩]
def gateData163 : Array RowGate := #[
  ⟨[18,17,14,7],0x1,0x0,617⟩,
  ⟨[18,17,14,8],0x1,0x0,618⟩,
  ⟨[18,17,15,5],0x1,0x0,625⟩,
  ⟨[18,17,15,6],0x1,0x0,626⟩,
  ⟨[18,17,15,7],0x1,0x0,627⟩,
  ⟨[18,17,16,5],0x1,0x0,636⟩,
  ⟨[18,17,16,6],0x1,0x0,637⟩,
  ⟨[18,17,17,5],0x1,0x0,648⟩,
  ⟨[18,18,9,9],0x1,0x0,661⟩,
  ⟨[18,18,10,8],0x1,0x0,662⟩,
  ⟨[18,18,10,9],0x1,0x0,663⟩,
  ⟨[18,18,10,10],0x1,0x0,664⟩,
  ⟨[18,18,11,7],0x1,0x0,665⟩,
  ⟨[18,18,11,8],0x1,0x0,666⟩,
  ⟨[18,18,11,9],0x1,0x0,667⟩,
  ⟨[18,18,11,10],0x1,0x0,668⟩]
def gateData164 : Array RowGate := #[
  ⟨[18,18,12,7],0x1,0x0,670⟩,
  ⟨[18,18,12,8],0x1,0x0,671⟩,
  ⟨[18,18,12,9],0x1,0x0,672⟩,
  ⟨[18,18,13,6],0x1,0x0,676⟩,
  ⟨[18,18,13,7],0x1,0x0,677⟩,
  ⟨[18,18,13,8],0x1,0x0,678⟩,
  ⟨[18,18,14,6],0x1,0x0,684⟩,
  ⟨[18,18,14,7],0x1,0x0,685⟩,
  ⟨[18,18,15,5],0x1,0x0,693⟩,
  ⟨[18,18,15,6],0x1,0x0,694⟩,
  ⟨[18,18,16,5],0x1,0x0,704⟩,
  ⟨[19,9,9,9],0x1,0x0,411⟩,
  ⟨[19,10,9,9],0x1,0x0,412⟩,
  ⟨[19,10,10,8],0x1,0x0,413⟩,
  ⟨[19,10,10,9],0x1,0x0,414⟩,
  ⟨[19,10,10,10],0x1,0x0,415⟩]
def gateData165 : Array RowGate := #[
  ⟨[19,11,9,9],0x1,0x0,416⟩,
  ⟨[19,11,10,8],0x1,0x0,417⟩,
  ⟨[19,11,10,9],0x1,0x0,418⟩,
  ⟨[19,11,10,10],0x1,0x0,419⟩,
  ⟨[19,11,11,7],0x1,0x0,420⟩,
  ⟨[19,11,11,8],0x1,0x0,421⟩,
  ⟨[19,11,11,9],0x1,0x0,422⟩,
  ⟨[19,11,11,10],0x1,0x0,423⟩,
  ⟨[19,11,11,11],0x1,0x0,424⟩,
  ⟨[19,12,9,9],0x1,0x0,425⟩,
  ⟨[19,12,10,8],0x1,0x0,426⟩,
  ⟨[19,12,10,9],0x1,0x0,427⟩,
  ⟨[19,12,10,10],0x1,0x0,428⟩,
  ⟨[19,12,11,7],0x1,0x0,429⟩,
  ⟨[19,12,11,8],0x1,0x0,430⟩,
  ⟨[19,12,11,9],0x1,0x0,431⟩]
def gateData166 : Array RowGate := #[
  ⟨[19,12,11,10],0x1,0x0,432⟩,
  ⟨[19,12,11,11],0x1,0x0,433⟩,
  ⟨[19,12,12,7],0x1,0x0,434⟩,
  ⟨[19,12,12,8],0x1,0x0,435⟩,
  ⟨[19,12,12,9],0x1,0x0,436⟩,
  ⟨[19,12,12,10],0x1,0x0,437⟩,
  ⟨[19,12,12,11],0x1,0x0,438⟩,
  ⟨[19,12,12,12],0x1,0x0,439⟩,
  ⟨[19,13,9,9],0x1,0x0,440⟩,
  ⟨[19,13,10,8],0x1,0x0,441⟩,
  ⟨[19,13,10,9],0x1,0x0,442⟩,
  ⟨[19,13,10,10],0x1,0x0,443⟩,
  ⟨[19,13,11,7],0x1,0x0,444⟩,
  ⟨[19,13,11,8],0x1,0x0,445⟩,
  ⟨[19,13,11,9],0x1,0x0,446⟩,
  ⟨[19,13,11,10],0x1,0x0,447⟩]
def gateData167 : Array RowGate := #[
  ⟨[19,13,11,11],0x1,0x0,448⟩,
  ⟨[19,13,12,7],0x1,0x0,449⟩,
  ⟨[19,13,12,8],0x1,0x0,450⟩,
  ⟨[19,13,12,9],0x1,0x0,451⟩,
  ⟨[19,13,12,10],0x1,0x0,452⟩,
  ⟨[19,13,12,11],0x1,0x0,453⟩,
  ⟨[19,13,12,12],0x1,0x0,454⟩,
  ⟨[19,13,13,6],0x1,0x0,455⟩,
  ⟨[19,13,13,7],0x1,0x0,456⟩,
  ⟨[19,13,13,8],0x1,0x0,457⟩,
  ⟨[19,13,13,9],0x1,0x0,458⟩,
  ⟨[19,13,13,10],0x1,0x0,459⟩,
  ⟨[19,13,13,11],0x1,0x0,460⟩,
  ⟨[19,14,9,9],0x1,0x0,463⟩,
  ⟨[19,14,10,8],0x1,0x0,464⟩,
  ⟨[19,14,10,9],0x1,0x0,465⟩]
def gateData168 : Array RowGate := #[
  ⟨[19,14,10,10],0x1,0x0,466⟩,
  ⟨[19,14,11,7],0x1,0x0,467⟩,
  ⟨[19,14,11,8],0x1,0x0,468⟩,
  ⟨[19,14,11,9],0x1,0x0,469⟩,
  ⟨[19,14,11,10],0x1,0x0,470⟩,
  ⟨[19,14,11,11],0x1,0x0,471⟩,
  ⟨[19,14,12,7],0x1,0x0,472⟩,
  ⟨[19,14,12,8],0x1,0x0,473⟩,
  ⟨[19,14,12,9],0x1,0x0,474⟩,
  ⟨[19,14,12,10],0x1,0x0,475⟩,
  ⟨[19,14,12,11],0x1,0x0,476⟩,
  ⟨[19,14,13,6],0x1,0x0,478⟩,
  ⟨[19,14,13,7],0x1,0x0,479⟩,
  ⟨[19,14,13,8],0x1,0x0,480⟩,
  ⟨[19,14,13,9],0x1,0x0,481⟩,
  ⟨[19,14,13,10],0x1,0x0,482⟩]
def gateData169 : Array RowGate := #[
  ⟨[19,14,14,6],0x1,0x0,486⟩,
  ⟨[19,14,14,7],0x1,0x0,487⟩,
  ⟨[19,14,14,8],0x1,0x0,488⟩,
  ⟨[19,14,14,9],0x1,0x0,489⟩,
  ⟨[19,15,9,9],0x1,0x0,495⟩,
  ⟨[19,15,10,8],0x1,0x0,496⟩,
  ⟨[19,15,10,9],0x1,0x0,497⟩,
  ⟨[19,15,10,10],0x1,0x0,498⟩,
  ⟨[19,15,11,7],0x1,0x0,499⟩,
  ⟨[19,15,11,8],0x1,0x0,500⟩,
  ⟨[19,15,11,9],0x1,0x0,501⟩,
  ⟨[19,15,11,10],0x1,0x0,502⟩,
  ⟨[19,15,11,11],0x1,0x0,503⟩,
  ⟨[19,15,12,7],0x1,0x0,504⟩,
  ⟨[19,15,12,8],0x1,0x0,505⟩,
  ⟨[19,15,12,9],0x1,0x0,506⟩]
def gateData170 : Array RowGate := #[
  ⟨[19,15,12,10],0x1,0x0,507⟩,
  ⟨[19,15,13,6],0x1,0x0,510⟩,
  ⟨[19,15,13,7],0x1,0x0,511⟩,
  ⟨[19,15,13,8],0x1,0x0,512⟩,
  ⟨[19,15,13,9],0x1,0x0,513⟩,
  ⟨[19,15,14,6],0x1,0x0,518⟩,
  ⟨[19,15,14,7],0x1,0x0,519⟩,
  ⟨[19,15,14,8],0x1,0x0,520⟩,
  ⟨[19,15,15,5],0x1,0x0,527⟩,
  ⟨[19,15,15,6],0x1,0x0,528⟩,
  ⟨[19,15,15,7],0x1,0x0,529⟩,
  ⟨[19,16,9,9],0x1,0x0,538⟩,
  ⟨[19,16,10,8],0x1,0x0,539⟩,
  ⟨[19,16,10,9],0x1,0x0,540⟩,
  ⟨[19,16,10,10],0x1,0x0,541⟩,
  ⟨[19,16,11,7],0x1,0x0,542⟩]
def gateData171 : Array RowGate := #[
  ⟨[19,16,11,8],0x1,0x0,543⟩,
  ⟨[19,16,11,9],0x1,0x0,544⟩,
  ⟨[19,16,11,10],0x1,0x0,545⟩,
  ⟨[19,16,12,7],0x1,0x0,547⟩,
  ⟨[19,16,12,8],0x1,0x0,548⟩,
  ⟨[19,16,12,9],0x1,0x0,549⟩,
  ⟨[19,16,13,6],0x1,0x0,553⟩,
  ⟨[19,16,13,7],0x1,0x0,554⟩,
  ⟨[19,16,13,8],0x1,0x0,555⟩,
  ⟨[19,16,14,6],0x1,0x0,561⟩,
  ⟨[19,16,14,7],0x1,0x0,562⟩,
  ⟨[19,16,15,5],0x1,0x0,570⟩,
  ⟨[19,16,15,6],0x1,0x0,571⟩,
  ⟨[19,16,16,5],0x1,0x0,581⟩,
  ⟨[19,17,9,9],0x1,0x0,593⟩,
  ⟨[19,17,10,8],0x1,0x0,594⟩]
def gateData172 : Array RowGate := #[
  ⟨[19,17,10,9],0x1,0x0,595⟩,
  ⟨[19,17,10,10],0x1,0x0,596⟩,
  ⟨[19,17,11,7],0x1,0x0,597⟩,
  ⟨[19,17,11,8],0x1,0x0,598⟩,
  ⟨[19,17,11,9],0x1,0x0,599⟩,
  ⟨[19,17,12,7],0x1,0x0,602⟩,
  ⟨[19,17,12,8],0x1,0x0,603⟩,
  ⟨[19,17,13,6],0x1,0x0,608⟩,
  ⟨[19,17,13,7],0x1,0x0,609⟩,
  ⟨[19,17,14,6],0x1,0x0,616⟩,
  ⟨[19,17,15,5],0x1,0x0,625⟩,
  ⟨[19,18,9,9],0x1,0x0,661⟩,
  ⟨[19,18,10,8],0x1,0x0,662⟩,
  ⟨[19,18,10,9],0x1,0x0,663⟩,
  ⟨[19,18,11,7],0x1,0x0,665⟩,
  ⟨[19,18,11,8],0x1,0x0,666⟩]
def gateData173 : Array RowGate := #[
  ⟨[19,18,12,7],0x1,0x0,670⟩,
  ⟨[19,18,13,6],0x1,0x0,676⟩,
  ⟨[19,19,9,9],0x1,0x0,743⟩,
  ⟨[19,19,10,8],0x1,0x0,744⟩,
  ⟨[19,19,11,7],0x1,0x0,747⟩,
  ⟨[19,19,19,18],0x1,0x0,839⟩,
  ⟨[20,9,9,9],0x1,0x0,411⟩,
  ⟨[20,10,9,9],0x1,0x0,412⟩,
  ⟨[20,10,10,8],0x1,0x0,413⟩,
  ⟨[20,10,10,9],0x1,0x0,414⟩,
  ⟨[20,10,10,10],0x1,0x0,415⟩,
  ⟨[20,11,9,9],0x1,0x0,416⟩,
  ⟨[20,11,10,8],0x1,0x0,417⟩,
  ⟨[20,11,10,9],0x1,0x0,418⟩,
  ⟨[20,11,10,10],0x1,0x0,419⟩,
  ⟨[20,11,11,7],0x1,0x0,420⟩]
def gateData174 : Array RowGate := #[
  ⟨[20,11,11,8],0x1,0x0,421⟩,
  ⟨[20,11,11,9],0x1,0x0,422⟩,
  ⟨[20,11,11,10],0x1,0x0,423⟩,
  ⟨[20,11,11,11],0x1,0x0,424⟩,
  ⟨[20,12,9,9],0x1,0x0,425⟩,
  ⟨[20,12,10,8],0x1,0x0,426⟩,
  ⟨[20,12,10,9],0x1,0x0,427⟩,
  ⟨[20,12,10,10],0x1,0x0,428⟩,
  ⟨[20,12,11,7],0x1,0x0,429⟩,
  ⟨[20,12,11,8],0x1,0x0,430⟩,
  ⟨[20,12,11,9],0x1,0x0,431⟩,
  ⟨[20,12,11,10],0x1,0x0,432⟩,
  ⟨[20,12,11,11],0x1,0x0,433⟩,
  ⟨[20,12,12,7],0x1,0x0,434⟩,
  ⟨[20,12,12,8],0x1,0x0,435⟩,
  ⟨[20,12,12,9],0x1,0x0,436⟩]
def gateData175 : Array RowGate := #[
  ⟨[20,12,12,10],0x1,0x0,437⟩,
  ⟨[20,12,12,11],0x1,0x0,438⟩,
  ⟨[20,13,9,9],0x1,0x0,440⟩,
  ⟨[20,13,10,8],0x1,0x0,441⟩,
  ⟨[20,13,10,9],0x1,0x0,442⟩,
  ⟨[20,13,10,10],0x1,0x0,443⟩,
  ⟨[20,13,11,7],0x1,0x0,444⟩,
  ⟨[20,13,11,8],0x1,0x0,445⟩,
  ⟨[20,13,11,9],0x1,0x0,446⟩,
  ⟨[20,13,11,10],0x1,0x0,447⟩,
  ⟨[20,13,11,11],0x1,0x0,448⟩,
  ⟨[20,13,12,7],0x1,0x0,449⟩,
  ⟨[20,13,12,8],0x1,0x0,450⟩,
  ⟨[20,13,12,9],0x1,0x0,451⟩,
  ⟨[20,13,12,10],0x1,0x0,452⟩,
  ⟨[20,13,13,6],0x1,0x0,455⟩]
def gateData176 : Array RowGate := #[
  ⟨[20,13,13,7],0x1,0x0,456⟩,
  ⟨[20,13,13,8],0x1,0x0,457⟩,
  ⟨[20,13,13,9],0x1,0x0,458⟩,
  ⟨[20,14,9,9],0x1,0x0,463⟩,
  ⟨[20,14,10,8],0x1,0x0,464⟩,
  ⟨[20,14,10,9],0x1,0x0,465⟩,
  ⟨[20,14,10,10],0x1,0x0,466⟩,
  ⟨[20,14,11,7],0x1,0x0,467⟩,
  ⟨[20,14,11,8],0x1,0x0,468⟩,
  ⟨[20,14,11,9],0x1,0x0,469⟩,
  ⟨[20,14,11,10],0x1,0x0,470⟩,
  ⟨[20,14,12,7],0x1,0x0,472⟩,
  ⟨[20,14,12,8],0x1,0x0,473⟩,
  ⟨[20,14,12,9],0x1,0x0,474⟩,
  ⟨[20,14,13,6],0x1,0x0,478⟩,
  ⟨[20,14,13,7],0x1,0x0,479⟩]
def gateData177 : Array RowGate := #[
  ⟨[20,14,13,8],0x1,0x0,480⟩,
  ⟨[20,14,14,6],0x1,0x0,486⟩,
  ⟨[20,14,14,7],0x1,0x0,487⟩,
  ⟨[20,15,9,9],0x1,0x0,495⟩,
  ⟨[20,15,10,8],0x1,0x0,496⟩,
  ⟨[20,15,10,9],0x1,0x0,497⟩,
  ⟨[20,15,10,10],0x1,0x0,498⟩,
  ⟨[20,15,11,7],0x1,0x0,499⟩,
  ⟨[20,15,11,8],0x1,0x0,500⟩,
  ⟨[20,15,11,9],0x1,0x0,501⟩,
  ⟨[20,15,12,7],0x1,0x0,504⟩,
  ⟨[20,15,12,8],0x1,0x0,505⟩,
  ⟨[20,15,13,6],0x1,0x0,510⟩,
  ⟨[20,15,13,7],0x1,0x0,511⟩,
  ⟨[20,15,14,6],0x1,0x0,518⟩,
  ⟨[20,15,15,5],0x1,0x0,527⟩]
def gateData178 : Array RowGate := #[
  ⟨[20,16,9,9],0x1,0x0,538⟩,
  ⟨[20,16,10,8],0x1,0x0,539⟩,
  ⟨[20,16,10,9],0x1,0x0,540⟩,
  ⟨[20,16,11,7],0x1,0x0,542⟩,
  ⟨[20,16,11,8],0x1,0x0,543⟩,
  ⟨[20,16,12,7],0x1,0x0,547⟩,
  ⟨[20,16,13,6],0x1,0x0,553⟩,
  ⟨[20,17,9,9],0x1,0x0,593⟩,
  ⟨[20,17,10,8],0x1,0x0,594⟩,
  ⟨[20,17,11,7],0x1,0x0,597⟩,
  ⟨[20,19,18,18],0x1,0x0,824⟩,
  ⟨[20,19,19,17],0x1,0x0,838⟩,
  ⟨[20,20,18,17],0x1,0x0,920⟩,
  ⟨[20,20,19,16],0x1,0x0,933⟩,
  ⟨[20,20,20,15],0x1,0x0,945⟩,
  ⟨[21,9,9,9],0x1,0x0,411⟩]
def gateData179 : Array RowGate := #[
  ⟨[21,10,9,9],0x1,0x0,412⟩,
  ⟨[21,10,10,8],0x1,0x0,413⟩,
  ⟨[21,10,10,9],0x1,0x0,414⟩,
  ⟨[21,10,10,10],0x1,0x0,415⟩,
  ⟨[21,11,9,9],0x1,0x0,416⟩,
  ⟨[21,11,10,8],0x1,0x0,417⟩,
  ⟨[21,11,10,9],0x1,0x0,418⟩,
  ⟨[21,11,10,10],0x1,0x0,419⟩,
  ⟨[21,11,11,7],0x1,0x0,420⟩,
  ⟨[21,11,11,8],0x1,0x0,421⟩,
  ⟨[21,11,11,9],0x1,0x0,422⟩,
  ⟨[21,11,11,10],0x1,0x0,423⟩,
  ⟨[21,11,11,11],0x1,0x0,424⟩,
  ⟨[21,12,9,9],0x1,0x0,425⟩,
  ⟨[21,12,10,8],0x1,0x0,426⟩,
  ⟨[21,12,10,9],0x1,0x0,427⟩]
def gateData180 : Array RowGate := #[
  ⟨[21,12,10,10],0x1,0x0,428⟩,
  ⟨[21,12,11,7],0x1,0x0,429⟩,
  ⟨[21,12,11,8],0x1,0x0,430⟩,
  ⟨[21,12,11,9],0x1,0x0,431⟩,
  ⟨[21,12,11,10],0x1,0x0,432⟩,
  ⟨[21,12,12,7],0x1,0x0,434⟩,
  ⟨[21,12,12,8],0x1,0x0,435⟩,
  ⟨[21,12,12,9],0x1,0x0,436⟩,
  ⟨[21,13,9,9],0x1,0x0,440⟩,
  ⟨[21,13,10,8],0x1,0x0,441⟩,
  ⟨[21,13,10,9],0x1,0x0,442⟩,
  ⟨[21,13,10,10],0x1,0x0,443⟩,
  ⟨[21,13,11,7],0x1,0x0,444⟩,
  ⟨[21,13,11,8],0x1,0x0,445⟩,
  ⟨[21,13,11,9],0x1,0x0,446⟩,
  ⟨[21,13,12,7],0x1,0x0,449⟩]
def gateData181 : Array RowGate := #[
  ⟨[21,13,12,8],0x1,0x0,450⟩,
  ⟨[21,13,13,6],0x1,0x0,455⟩,
  ⟨[21,13,13,7],0x1,0x0,456⟩,
  ⟨[21,14,9,9],0x1,0x0,463⟩,
  ⟨[21,14,10,8],0x1,0x0,464⟩,
  ⟨[21,14,10,9],0x1,0x0,465⟩,
  ⟨[21,14,11,7],0x1,0x0,467⟩,
  ⟨[21,14,11,8],0x1,0x0,468⟩,
  ⟨[21,14,12,7],0x1,0x0,472⟩,
  ⟨[21,14,13,6],0x1,0x0,478⟩,
  ⟨[21,15,9,9],0x1,0x0,495⟩,
  ⟨[21,15,10,8],0x1,0x0,496⟩,
  ⟨[21,15,11,7],0x1,0x0,499⟩,
  ⟨[21,18,18,18],0x1,0x0,742⟩,
  ⟨[21,19,18,17],0x1,0x0,823⟩,
  ⟨[21,19,19,16],0x1,0x0,837⟩]
def gateData182 : Array RowGate := #[
  ⟨[21,20,17,17],0x1,0x0,907⟩,
  ⟨[21,20,18,16],0x1,0x0,919⟩,
  ⟨[21,20,19,15],0x1,0x0,932⟩,
  ⟨[21,20,20,14],0x1,0x0,944⟩,
  ⟨[21,21,17,16],0x1,0x0,1012⟩,
  ⟨[21,21,18,15],0x1,0x0,1023⟩,
  ⟨[21,21,19,14],0x1,0x0,1034⟩,
  ⟨[21,21,20,13],0x1,0x0,1044⟩,
  ⟨[21,21,21,12],0x1,0x0,1053⟩,
  ⟨[22,9,9,9],0x1,0x0,411⟩,
  ⟨[22,10,9,9],0x1,0x0,412⟩,
  ⟨[22,10,10,8],0x1,0x0,413⟩,
  ⟨[22,10,10,9],0x1,0x0,414⟩,
  ⟨[22,10,10,10],0x1,0x0,415⟩,
  ⟨[22,11,9,9],0x1,0x0,416⟩,
  ⟨[22,11,10,8],0x1,0x0,417⟩]
def gateData183 : Array RowGate := #[
  ⟨[22,11,10,9],0x1,0x0,418⟩,
  ⟨[22,11,10,10],0x1,0x0,419⟩,
  ⟨[22,11,11,7],0x1,0x0,420⟩,
  ⟨[22,11,11,8],0x1,0x0,421⟩,
  ⟨[22,11,11,9],0x1,0x0,422⟩,
  ⟨[22,12,9,9],0x1,0x0,425⟩,
  ⟨[22,12,10,8],0x1,0x0,426⟩,
  ⟨[22,12,10,9],0x1,0x0,427⟩,
  ⟨[22,12,11,7],0x1,0x0,429⟩,
  ⟨[22,12,11,8],0x1,0x0,430⟩,
  ⟨[22,12,12,7],0x1,0x0,434⟩,
  ⟨[22,13,9,9],0x1,0x0,440⟩,
  ⟨[22,13,10,8],0x1,0x0,441⟩,
  ⟨[22,13,11,7],0x1,0x0,444⟩,
  ⟨[22,18,18,17],0x1,0x0,741⟩,
  ⟨[22,19,17,17],0x1,0x0,810⟩]
def gateData184 : Array RowGate := #[
  ⟨[22,19,18,16],0x1,0x0,822⟩,
  ⟨[22,19,19,15],0x1,0x0,836⟩,
  ⟨[22,20,17,16],0x1,0x0,906⟩,
  ⟨[22,20,18,15],0x1,0x0,918⟩,
  ⟨[22,20,19,14],0x1,0x0,931⟩,
  ⟨[22,20,20,13],0x1,0x0,943⟩,
  ⟨[22,21,16,16],0x1,0x0,1000⟩,
  ⟨[22,21,17,15],0x1,0x0,1011⟩,
  ⟨[22,21,18,14],0x1,0x0,1022⟩,
  ⟨[22,21,19,13],0x1,0x0,1033⟩,
  ⟨[22,21,20,12],0x1,0x0,1043⟩,
  ⟨[22,21,21,11],0x1,0x0,1052⟩,
  ⟨[22,22,16,15],0x1,0x0,1107⟩,
  ⟨[22,22,17,14],0x1,0x0,1117⟩,
  ⟨[22,22,18,13],0x1,0x0,1126⟩,
  ⟨[22,22,19,12],0x1,0x0,1135⟩]
def gateData185 : Array RowGate := #[
  ⟨[22,22,20,11],0x1,0x0,1143⟩,
  ⟨[22,22,21,10],0x1,0x0,1150⟩,
  ⟨[22,22,22,9],0x1,0x0,1156⟩,
  ⟨[23,9,9,9],0x1,0x0,411⟩,
  ⟨[23,10,9,9],0x1,0x0,412⟩,
  ⟨[23,10,10,8],0x1,0x0,413⟩,
  ⟨[23,10,10,9],0x1,0x0,414⟩,
  ⟨[23,11,9,9],0x1,0x0,416⟩,
  ⟨[23,11,10,8],0x1,0x0,417⟩,
  ⟨[23,11,11,7],0x1,0x0,420⟩,
  ⟨[23,18,17,17],0x1,0x0,728⟩,
  ⟨[23,18,18,16],0x1,0x0,740⟩,
  ⟨[23,19,17,16],0x1,0x0,809⟩,
  ⟨[23,19,18,15],0x1,0x0,821⟩,
  ⟨[23,19,19,14],0x1,0x0,835⟩,
  ⟨[23,20,16,16],0x1,0x0,894⟩]
def gateData186 : Array RowGate := #[
  ⟨[23,20,17,15],0x1,0x0,905⟩,
  ⟨[23,20,18,14],0x1,0x0,917⟩,
  ⟨[23,20,19,13],0x1,0x0,930⟩,
  ⟨[23,20,20,12],0x1,0x0,942⟩,
  ⟨[23,21,16,15],0x1,0x0,999⟩,
  ⟨[23,21,17,14],0x1,0x0,1010⟩,
  ⟨[23,21,18,13],0x1,0x0,1021⟩,
  ⟨[23,21,19,12],0x1,0x0,1032⟩,
  ⟨[23,21,20,11],0x1,0x0,1042⟩,
  ⟨[23,21,21,10],0x1,0x0,1051⟩,
  ⟨[23,22,15,15],0x1,0x0,1096⟩,
  ⟨[23,22,16,14],0x1,0x0,1106⟩,
  ⟨[23,22,17,13],0x1,0x0,1116⟩,
  ⟨[23,22,18,12],0x1,0x0,1125⟩,
  ⟨[23,22,19,11],0x1,0x0,1134⟩,
  ⟨[23,22,20,10],0x1,0x0,1142⟩]
def gateData187 : Array RowGate := #[
  ⟨[23,22,21,9],0x1,0x0,1149⟩,
  ⟨[23,22,22,8],0x1,0x0,1155⟩,
  ⟨[23,23,15,14],0x1,0x0,1198⟩,
  ⟨[23,23,16,13],0x1,0x0,1207⟩,
  ⟨[23,23,17,12],0x1,0x0,1215⟩,
  ⟨[23,23,18,11],0x1,0x0,1222⟩,
  ⟨[23,23,19,10],0x1,0x0,1229⟩,
  ⟨[23,23,20,9],0x1,0x0,1235⟩,
  ⟨[23,23,21,8],0x1,0x0,1240⟩,
  ⟨[23,23,22,7],0x1,0x0,1244⟩,
  ⟨[23,23,23,6],0x1,0x0,1247⟩,
  ⟨[24,9,9,9],0x1,0x0,411⟩,
  ⟨[24,17,17,17],0x1,0x0,660⟩,
  ⟨[24,18,17,16],0x1,0x0,727⟩,
  ⟨[24,18,18,15],0x1,0x0,739⟩,
  ⟨[24,19,16,16],0x1,0x0,797⟩]
def gateData188 : Array RowGate := #[
  ⟨[24,19,17,15],0x1,0x0,808⟩,
  ⟨[24,19,18,14],0x1,0x0,820⟩,
  ⟨[24,19,19,13],0x1,0x0,834⟩,
  ⟨[24,20,16,15],0x1,0x0,893⟩,
  ⟨[24,20,17,14],0x1,0x0,904⟩,
  ⟨[24,20,18,13],0x1,0x0,916⟩,
  ⟨[24,20,19,12],0x1,0x0,929⟩,
  ⟨[24,20,20,11],0x1,0x0,941⟩,
  ⟨[24,21,15,15],0x1,0x0,988⟩,
  ⟨[24,21,16,14],0x1,0x0,998⟩,
  ⟨[24,21,17,13],0x1,0x0,1009⟩,
  ⟨[24,21,18,12],0x1,0x0,1020⟩,
  ⟨[24,21,19,11],0x1,0x0,1031⟩,
  ⟨[24,21,20,10],0x1,0x0,1041⟩,
  ⟨[24,21,21,9],0x1,0x0,1050⟩,
  ⟨[24,22,15,14],0x1,0x0,1095⟩]
def gateData189 : Array RowGate := #[
  ⟨[24,22,16,13],0x1,0x0,1105⟩,
  ⟨[24,22,17,12],0x1,0x0,1115⟩,
  ⟨[24,22,18,11],0x1,0x0,1124⟩,
  ⟨[24,22,19,10],0x1,0x0,1133⟩,
  ⟨[24,22,20,9],0x1,0x0,1141⟩,
  ⟨[24,22,21,8],0x1,0x0,1148⟩,
  ⟨[24,22,22,7],0x1,0x0,1154⟩,
  ⟨[24,23,14,14],0x1,0x0,1188⟩,
  ⟨[24,23,15,13],0x1,0x0,1197⟩,
  ⟨[24,23,16,12],0x1,0x0,1206⟩,
  ⟨[24,23,17,11],0x1,0x0,1214⟩,
  ⟨[24,23,18,10],0x1,0x0,1221⟩,
  ⟨[24,23,19,9],0x1,0x0,1228⟩,
  ⟨[24,23,20,8],0x1,0x0,1234⟩,
  ⟨[24,23,21,7],0x1,0x0,1239⟩,
  ⟨[24,23,22,6],0x1,0x0,1243⟩]
def gateData190 : Array RowGate := #[
  ⟨[24,23,23,5],0x1,0x0,1246⟩,
  ⟨[24,24,14,13],0x1,0x0,1278⟩,
  ⟨[24,24,15,12],0x1,0x0,1286⟩,
  ⟨[24,24,16,11],0x1,0x0,1293⟩,
  ⟨[24,24,17,10],0x1,0x0,1299⟩,
  ⟨[24,24,18,9],0x1,0x0,1304⟩,
  ⟨[24,24,19,8],0x1,0x0,1309⟩,
  ⟨[24,24,20,7],0x1,0x0,1313⟩,
  ⟨[24,24,21,6],0x1,0x0,1316⟩,
  ⟨[24,24,22,5],0x1,0x0,1318⟩,
  ⟨[24,24,23,4],0x1,0x0,1319⟩,
  ⟨[25,17,17,16],0x1,0x0,659⟩,
  ⟨[25,18,16,16],0x1,0x0,715⟩,
  ⟨[25,18,17,15],0x1,0x0,726⟩,
  ⟨[25,18,18,14],0x1,0x0,738⟩,
  ⟨[25,19,16,15],0x1,0x0,796⟩]
def gateData191 : Array RowGate := #[
  ⟨[25,19,17,14],0x1,0x0,807⟩,
  ⟨[25,19,18,13],0x1,0x0,819⟩,
  ⟨[25,19,19,12],0x1,0x0,833⟩,
  ⟨[25,20,15,15],0x1,0x0,882⟩,
  ⟨[25,20,16,14],0x1,0x0,892⟩,
  ⟨[25,20,17,13],0x1,0x0,903⟩,
  ⟨[25,20,18,12],0x1,0x0,915⟩,
  ⟨[25,20,19,11],0x1,0x0,928⟩,
  ⟨[25,20,20,10],0x1,0x0,940⟩,
  ⟨[25,21,15,14],0x1,0x0,987⟩,
  ⟨[25,21,16,13],0x1,0x0,997⟩,
  ⟨[25,21,17,12],0x1,0x0,1008⟩,
  ⟨[25,21,18,11],0x1,0x0,1019⟩,
  ⟨[25,21,19,10],0x1,0x0,1030⟩,
  ⟨[25,21,20,9],0x1,0x0,1040⟩,
  ⟨[25,21,21,8],0x1,0x0,1049⟩]
def gateData192 : Array RowGate := #[
  ⟨[25,22,14,14],0x1,0x0,1085⟩,
  ⟨[25,22,15,13],0x1,0x0,1094⟩,
  ⟨[25,22,16,12],0x1,0x0,1104⟩,
  ⟨[25,22,17,11],0x1,0x0,1114⟩,
  ⟨[25,22,18,10],0x1,0x0,1123⟩,
  ⟨[25,22,19,9],0x1,0x0,1132⟩,
  ⟨[25,22,20,8],0x1,0x0,1140⟩,
  ⟨[25,22,21,7],0x1,0x0,1147⟩,
  ⟨[25,22,22,6],0x1,0x0,1153⟩,
  ⟨[25,23,14,13],0x1,0x0,1187⟩,
  ⟨[25,23,15,12],0x1,0x0,1196⟩,
  ⟨[25,23,16,11],0x1,0x0,1205⟩,
  ⟨[25,23,17,10],0x1,0x0,1213⟩,
  ⟨[25,23,18,9],0x1,0x0,1220⟩,
  ⟨[25,23,19,8],0x1,0x0,1227⟩,
  ⟨[25,23,20,7],0x1,0x0,1233⟩]
def gateData193 : Array RowGate := #[
  ⟨[25,23,21,6],0x1,0x0,1238⟩,
  ⟨[25,23,22,5],0x1,0x0,1242⟩,
  ⟨[25,23,23,4],0x1,0x0,1245⟩,
  ⟨[25,24,13,13],0x1,0x0,1270⟩,
  ⟨[25,24,14,12],0x1,0x0,1277⟩,
  ⟨[25,24,15,11],0x1,0x0,1285⟩,
  ⟨[25,24,16,10],0x1,0x0,1292⟩,
  ⟨[25,24,17,9],0x1,0x0,1298⟩,
  ⟨[25,24,18,8],0x1,0x0,1303⟩,
  ⟨[25,24,19,7],0x1,0x0,1308⟩,
  ⟨[25,24,20,6],0x1,0x0,1312⟩,
  ⟨[25,24,21,5],0x1,0x0,1315⟩,
  ⟨[25,24,22,4],0x1,0x0,1317⟩,
  ⟨[25,25,13,12],0x1,0x0,1341⟩,
  ⟨[25,25,14,11],0x1,0x0,1347⟩,
  ⟨[25,25,15,10],0x1,0x0,1353⟩]
def gateData194 : Array RowGate := #[
  ⟨[25,25,16,9],0x1,0x0,1358⟩,
  ⟨[25,25,17,8],0x1,0x0,1362⟩,
  ⟨[25,25,18,7],0x1,0x0,1365⟩,
  ⟨[25,25,19,6],0x1,0x0,1368⟩,
  ⟨[25,25,20,5],0x1,0x0,1370⟩,
  ⟨[25,25,21,4],0x1,0x0,1371⟩,
  ⟨[26,17,16,16],0x1,0x0,647⟩,
  ⟨[26,17,17,15],0x1,0x0,658⟩,
  ⟨[26,18,16,15],0x1,0x0,714⟩,
  ⟨[26,18,17,14],0x1,0x0,725⟩,
  ⟨[26,18,18,13],0x1,0x0,737⟩,
  ⟨[26,19,15,15],0x1,0x0,785⟩,
  ⟨[26,19,16,14],0x1,0x0,795⟩,
  ⟨[26,19,17,13],0x1,0x0,806⟩,
  ⟨[26,19,18,12],0x1,0x0,818⟩,
  ⟨[26,19,19,11],0x1,0x0,832⟩]
def gateData195 : Array RowGate := #[
  ⟨[26,20,15,14],0x1,0x0,881⟩,
  ⟨[26,20,16,13],0x1,0x0,891⟩,
  ⟨[26,20,17,12],0x1,0x0,902⟩,
  ⟨[26,20,18,11],0x1,0x0,914⟩,
  ⟨[26,20,19,10],0x1,0x0,927⟩,
  ⟨[26,20,20,9],0x1,0x0,939⟩,
  ⟨[26,21,14,14],0x1,0x0,977⟩,
  ⟨[26,21,15,13],0x1,0x0,986⟩,
  ⟨[26,21,16,12],0x1,0x0,996⟩,
  ⟨[26,21,17,11],0x1,0x0,1007⟩,
  ⟨[26,21,18,10],0x1,0x0,1018⟩,
  ⟨[26,21,19,9],0x1,0x0,1029⟩,
  ⟨[26,21,20,8],0x1,0x0,1039⟩,
  ⟨[26,21,21,7],0x1,0x0,1048⟩,
  ⟨[26,22,14,13],0x1,0x0,1084⟩,
  ⟨[26,22,15,12],0x1,0x0,1093⟩]
def gateData196 : Array RowGate := #[
  ⟨[26,22,16,11],0x1,0x0,1103⟩,
  ⟨[26,22,17,10],0x1,0x0,1113⟩,
  ⟨[26,22,18,9],0x1,0x0,1122⟩,
  ⟨[26,22,19,8],0x1,0x0,1131⟩,
  ⟨[26,22,20,7],0x1,0x0,1139⟩,
  ⟨[26,22,21,6],0x1,0x0,1146⟩,
  ⟨[26,22,22,5],0x1,0x0,1152⟩,
  ⟨[26,23,13,13],0x1,0x0,1179⟩,
  ⟨[26,23,14,12],0x1,0x0,1186⟩,
  ⟨[26,23,15,11],0x1,0x0,1195⟩,
  ⟨[26,23,16,10],0x1,0x0,1204⟩,
  ⟨[26,23,17,9],0x1,0x0,1212⟩,
  ⟨[26,23,18,8],0x1,0x0,1219⟩,
  ⟨[26,23,19,7],0x1,0x0,1226⟩,
  ⟨[26,23,20,6],0x1,0x0,1232⟩,
  ⟨[26,23,21,5],0x1,0x0,1237⟩]
def gateData197 : Array RowGate := #[
  ⟨[26,23,22,4],0x1,0x0,1241⟩,
  ⟨[26,24,13,12],0x1,0x0,1269⟩,
  ⟨[26,24,14,11],0x1,0x0,1276⟩,
  ⟨[26,24,15,10],0x1,0x0,1284⟩,
  ⟨[26,24,16,9],0x1,0x0,1291⟩,
  ⟨[26,24,17,8],0x1,0x0,1297⟩,
  ⟨[26,24,18,7],0x1,0x0,1302⟩,
  ⟨[26,24,19,6],0x1,0x0,1307⟩,
  ⟨[26,24,20,5],0x1,0x0,1311⟩,
  ⟨[26,24,21,4],0x1,0x0,1314⟩,
  ⟨[26,25,12,12],0x1,0x0,1334⟩,
  ⟨[26,25,13,11],0x1,0x0,1340⟩,
  ⟨[26,25,14,10],0x1,0x0,1346⟩,
  ⟨[26,25,15,9],0x1,0x0,1352⟩,
  ⟨[26,25,16,8],0x1,0x0,1357⟩,
  ⟨[26,25,17,7],0x1,0x0,1361⟩]
def gateData198 : Array RowGate := #[
  ⟨[26,25,18,6],0x1,0x0,1364⟩,
  ⟨[26,25,19,5],0x1,0x0,1367⟩,
  ⟨[26,25,20,4],0x1,0x0,1369⟩,
  ⟨[26,26,12,11],0x1,0x0,1386⟩,
  ⟨[26,26,13,10],0x1,0x0,1391⟩,
  ⟨[26,26,14,9],0x1,0x0,1395⟩,
  ⟨[26,26,15,8],0x1,0x0,1399⟩,
  ⟨[26,26,16,7],0x1,0x0,1402⟩,
  ⟨[26,26,17,6],0x1,0x0,1404⟩,
  ⟨[26,26,18,5],0x1,0x0,1405⟩,
  ⟨[26,26,19,4],0x1,0x0,1406⟩,
  ⟨[27,16,16,16],0x1,0x0,592⟩,
  ⟨[27,17,16,15],0x1,0x0,646⟩,
  ⟨[27,17,17,14],0x1,0x0,657⟩,
  ⟨[27,18,15,15],0x1,0x0,703⟩,
  ⟨[27,18,16,14],0x1,0x0,713⟩]
def gateData199 : Array RowGate := #[
  ⟨[27,18,17,13],0x1,0x0,724⟩,
  ⟨[27,18,18,12],0x1,0x0,736⟩,
  ⟨[27,19,15,14],0x1,0x0,784⟩,
  ⟨[27,19,16,13],0x1,0x0,794⟩,
  ⟨[27,19,17,12],0x1,0x0,805⟩,
  ⟨[27,19,18,11],0x1,0x0,817⟩,
  ⟨[27,19,19,10],0x1,0x0,831⟩,
  ⟨[27,20,14,14],0x1,0x0,871⟩,
  ⟨[27,20,15,13],0x1,0x0,880⟩,
  ⟨[27,20,16,12],0x1,0x0,890⟩,
  ⟨[27,20,17,11],0x1,0x0,901⟩,
  ⟨[27,20,18,10],0x1,0x0,913⟩,
  ⟨[27,20,19,9],0x1,0x0,926⟩,
  ⟨[27,20,20,8],0x1,0x0,938⟩,
  ⟨[27,21,14,13],0x1,0x0,976⟩,
  ⟨[27,21,15,12],0x1,0x0,985⟩]
def gateData200 : Array RowGate := #[
  ⟨[27,21,16,11],0x1,0x0,995⟩,
  ⟨[27,21,17,10],0x1,0x0,1006⟩,
  ⟨[27,21,18,9],0x1,0x0,1017⟩,
  ⟨[27,21,19,8],0x1,0x0,1028⟩,
  ⟨[27,21,20,7],0x1,0x0,1038⟩,
  ⟨[27,21,21,6],0x1,0x0,1047⟩,
  ⟨[27,22,13,13],0x1,0x0,1076⟩,
  ⟨[27,22,14,12],0x1,0x0,1083⟩,
  ⟨[27,22,15,11],0x1,0x0,1092⟩,
  ⟨[27,22,16,10],0x1,0x0,1102⟩,
  ⟨[27,22,17,9],0x1,0x0,1112⟩,
  ⟨[27,22,18,8],0x1,0x0,1121⟩,
  ⟨[27,22,19,7],0x1,0x0,1130⟩,
  ⟨[27,22,20,6],0x1,0x0,1138⟩,
  ⟨[27,22,21,5],0x1,0x0,1145⟩,
  ⟨[27,22,22,4],0x1,0x0,1151⟩]
def gateData201 : Array RowGate := #[
  ⟨[27,23,13,12],0x1,0x0,1178⟩,
  ⟨[27,23,14,11],0x1,0x0,1185⟩,
  ⟨[27,23,15,10],0x1,0x0,1194⟩,
  ⟨[27,23,16,9],0x1,0x0,1203⟩,
  ⟨[27,23,17,8],0x1,0x0,1211⟩,
  ⟨[27,23,18,7],0x1,0x0,1218⟩,
  ⟨[27,23,19,6],0x1,0x0,1225⟩,
  ⟨[27,23,20,5],0x1,0x0,1231⟩,
  ⟨[27,23,21,4],0x1,0x0,1236⟩,
  ⟨[27,24,12,12],0x1,0x0,1262⟩,
  ⟨[27,24,13,11],0x1,0x0,1268⟩,
  ⟨[27,24,14,10],0x1,0x0,1275⟩,
  ⟨[27,24,15,9],0x1,0x0,1283⟩,
  ⟨[27,24,16,8],0x1,0x0,1290⟩,
  ⟨[27,24,17,7],0x1,0x0,1296⟩,
  ⟨[27,24,18,6],0x1,0x0,1301⟩]
def gateData202 : Array RowGate := #[
  ⟨[27,24,19,5],0x1,0x0,1306⟩,
  ⟨[27,24,20,4],0x1,0x0,1310⟩,
  ⟨[27,25,12,11],0x1,0x0,1333⟩,
  ⟨[27,25,13,10],0x1,0x0,1339⟩,
  ⟨[27,25,14,9],0x1,0x0,1345⟩,
  ⟨[27,25,15,8],0x1,0x0,1351⟩,
  ⟨[27,25,16,7],0x1,0x0,1356⟩,
  ⟨[27,25,17,6],0x1,0x0,1360⟩,
  ⟨[27,25,18,5],0x1,0x0,1363⟩,
  ⟨[27,25,19,4],0x1,0x0,1366⟩,
  ⟨[27,26,11,11],0x1,0x0,1381⟩,
  ⟨[27,26,12,10],0x1,0x0,1385⟩,
  ⟨[27,26,13,9],0x1,0x0,1390⟩,
  ⟨[27,26,14,8],0x1,0x0,1394⟩,
  ⟨[27,26,15,7],0x1,0x0,1398⟩,
  ⟨[27,26,16,6],0x1,0x0,1401⟩]
def gateData203 : Array RowGate := #[
  ⟨[27,26,17,5],0x1,0x0,1403⟩,
  ⟨[27,27,11,10],0x1,0x0,1416⟩,
  ⟨[27,27,12,9],0x1,0x0,1419⟩,
  ⟨[27,27,13,8],0x1,0x0,1422⟩,
  ⟨[27,27,14,7],0x1,0x0,1424⟩,
  ⟨[27,27,15,6],0x1,0x0,1426⟩,
  ⟨[27,27,16,5],0x1,0x0,1427⟩,
  ⟨[28,16,16,15],0x1,0x0,591⟩,
  ⟨[28,17,15,15],0x1,0x0,635⟩,
  ⟨[28,17,16,14],0x1,0x0,645⟩,
  ⟨[28,17,17,13],0x1,0x0,656⟩,
  ⟨[28,18,15,14],0x1,0x0,702⟩,
  ⟨[28,18,16,13],0x1,0x0,712⟩,
  ⟨[28,18,17,12],0x1,0x0,723⟩,
  ⟨[28,18,18,11],0x1,0x0,735⟩,
  ⟨[28,19,14,14],0x1,0x0,774⟩]
def gateData204 : Array RowGate := #[
  ⟨[28,19,15,13],0x1,0x0,783⟩,
  ⟨[28,19,16,12],0x1,0x0,793⟩,
  ⟨[28,19,17,11],0x1,0x0,804⟩,
  ⟨[28,19,18,10],0x1,0x0,816⟩,
  ⟨[28,19,19,9],0x1,0x0,830⟩,
  ⟨[28,20,14,13],0x1,0x0,870⟩,
  ⟨[28,20,15,12],0x1,0x0,879⟩,
  ⟨[28,20,16,11],0x1,0x0,889⟩,
  ⟨[28,20,17,10],0x1,0x0,900⟩,
  ⟨[28,20,18,9],0x1,0x0,912⟩,
  ⟨[28,20,19,8],0x1,0x0,925⟩,
  ⟨[28,20,20,7],0x1,0x0,937⟩,
  ⟨[28,21,13,13],0x1,0x0,968⟩,
  ⟨[28,21,14,12],0x1,0x0,975⟩,
  ⟨[28,21,15,11],0x1,0x0,984⟩,
  ⟨[28,21,16,10],0x1,0x0,994⟩]
def gateData205 : Array RowGate := #[
  ⟨[28,21,17,9],0x1,0x0,1005⟩,
  ⟨[28,21,18,8],0x1,0x0,1016⟩,
  ⟨[28,21,19,7],0x1,0x0,1027⟩,
  ⟨[28,21,20,6],0x1,0x0,1037⟩,
  ⟨[28,21,21,5],0x1,0x0,1046⟩,
  ⟨[28,22,13,12],0x1,0x0,1075⟩,
  ⟨[28,22,14,11],0x1,0x0,1082⟩,
  ⟨[28,22,15,10],0x1,0x0,1091⟩,
  ⟨[28,22,16,9],0x1,0x0,1101⟩,
  ⟨[28,22,17,8],0x1,0x0,1111⟩,
  ⟨[28,22,18,7],0x1,0x0,1120⟩,
  ⟨[28,22,19,6],0x1,0x0,1129⟩,
  ⟨[28,22,20,5],0x1,0x0,1137⟩,
  ⟨[28,22,21,4],0x1,0x0,1144⟩,
  ⟨[28,23,12,12],0x1,0x0,1171⟩,
  ⟨[28,23,13,11],0x1,0x0,1177⟩]
def gateData206 : Array RowGate := #[
  ⟨[28,23,14,10],0x1,0x0,1184⟩,
  ⟨[28,23,15,9],0x1,0x0,1193⟩,
  ⟨[28,23,16,8],0x1,0x0,1202⟩,
  ⟨[28,23,17,7],0x1,0x0,1210⟩,
  ⟨[28,23,18,6],0x1,0x0,1217⟩,
  ⟨[28,23,19,5],0x1,0x0,1224⟩,
  ⟨[28,23,20,4],0x1,0x0,1230⟩,
  ⟨[28,24,12,11],0x1,0x0,1261⟩,
  ⟨[28,24,13,10],0x1,0x0,1267⟩,
  ⟨[28,24,14,9],0x1,0x0,1274⟩,
  ⟨[28,24,15,8],0x1,0x0,1282⟩,
  ⟨[28,24,16,7],0x1,0x0,1289⟩,
  ⟨[28,24,17,6],0x1,0x0,1295⟩,
  ⟨[28,24,18,5],0x1,0x0,1300⟩,
  ⟨[28,24,19,4],0x1,0x0,1305⟩,
  ⟨[28,25,11,11],0x1,0x0,1328⟩]
def gateData207 : Array RowGate := #[
  ⟨[28,25,12,10],0x1,0x0,1332⟩,
  ⟨[28,25,13,9],0x1,0x0,1338⟩,
  ⟨[28,25,14,8],0x1,0x0,1344⟩,
  ⟨[28,25,15,7],0x1,0x0,1350⟩,
  ⟨[28,25,16,6],0x1,0x0,1355⟩,
  ⟨[28,25,17,5],0x1,0x0,1359⟩,
  ⟨[28,26,11,10],0x1,0x0,1380⟩,
  ⟨[28,26,12,9],0x1,0x0,1384⟩,
  ⟨[28,26,13,8],0x1,0x0,1389⟩,
  ⟨[28,26,14,7],0x1,0x0,1393⟩,
  ⟨[28,26,15,6],0x1,0x0,1397⟩,
  ⟨[28,26,16,5],0x1,0x0,1400⟩,
  ⟨[28,27,10,10],0x1,0x0,1412⟩,
  ⟨[28,27,11,9],0x1,0x0,1415⟩,
  ⟨[28,27,12,8],0x1,0x0,1418⟩,
  ⟨[28,27,13,7],0x1,0x0,1421⟩]
def gateData208 : Array RowGate := #[
  ⟨[28,27,14,6],0x1,0x0,1423⟩,
  ⟨[28,27,15,5],0x1,0x0,1425⟩,
  ⟨[28,28,10,9],0x1,0x0,1434⟩,
  ⟨[28,28,11,8],0x1,0x0,1436⟩,
  ⟨[28,28,12,7],0x1,0x0,1437⟩,
  ⟨[28,28,13,6],0x1,0x0,1438⟩,
  ⟨[29,16,15,15],0x1,0x0,580⟩,
  ⟨[29,16,16,14],0x1,0x0,590⟩,
  ⟨[29,17,15,14],0x1,0x0,634⟩,
  ⟨[29,17,16,13],0x1,0x0,644⟩,
  ⟨[29,17,17,12],0x1,0x0,655⟩,
  ⟨[29,18,14,14],0x1,0x0,692⟩,
  ⟨[29,18,15,13],0x1,0x0,701⟩,
  ⟨[29,18,16,12],0x1,0x0,711⟩,
  ⟨[29,18,17,11],0x1,0x0,722⟩,
  ⟨[29,18,18,10],0x1,0x0,734⟩]
def gateData209 : Array RowGate := #[
  ⟨[29,19,14,13],0x1,0x0,773⟩,
  ⟨[29,19,15,12],0x1,0x0,782⟩,
  ⟨[29,19,16,11],0x1,0x0,792⟩,
  ⟨[29,19,17,10],0x1,0x0,803⟩,
  ⟨[29,19,18,9],0x1,0x0,815⟩,
  ⟨[29,19,19,8],0x1,0x0,829⟩,
  ⟨[29,20,13,13],0x1,0x0,862⟩,
  ⟨[29,20,14,12],0x1,0x0,869⟩,
  ⟨[29,20,15,11],0x1,0x0,878⟩,
  ⟨[29,20,16,10],0x1,0x0,888⟩,
  ⟨[29,20,17,9],0x1,0x0,899⟩,
  ⟨[29,20,18,8],0x1,0x0,911⟩,
  ⟨[29,20,19,7],0x1,0x0,924⟩,
  ⟨[29,20,20,6],0x1,0x0,936⟩,
  ⟨[29,21,13,12],0x1,0x0,967⟩,
  ⟨[29,21,14,11],0x1,0x0,974⟩]
def gateData210 : Array RowGate := #[
  ⟨[29,21,15,10],0x1,0x0,983⟩,
  ⟨[29,21,16,9],0x1,0x0,993⟩,
  ⟨[29,21,17,8],0x1,0x0,1004⟩,
  ⟨[29,21,18,7],0x1,0x0,1015⟩,
  ⟨[29,21,19,6],0x1,0x0,1026⟩,
  ⟨[29,21,20,5],0x1,0x0,1036⟩,
  ⟨[29,21,21,4],0x1,0x0,1045⟩,
  ⟨[29,22,12,12],0x1,0x0,1068⟩,
  ⟨[29,22,13,11],0x1,0x0,1074⟩,
  ⟨[29,22,14,10],0x1,0x0,1081⟩,
  ⟨[29,22,15,9],0x1,0x0,1090⟩,
  ⟨[29,22,16,8],0x1,0x0,1100⟩,
  ⟨[29,22,17,7],0x1,0x0,1110⟩,
  ⟨[29,22,18,6],0x1,0x0,1119⟩,
  ⟨[29,22,19,5],0x1,0x0,1128⟩,
  ⟨[29,22,20,4],0x1,0x0,1136⟩]
def gateData211 : Array RowGate := #[
  ⟨[29,23,12,11],0x1,0x0,1170⟩,
  ⟨[29,23,13,10],0x1,0x0,1176⟩,
  ⟨[29,23,14,9],0x1,0x0,1183⟩,
  ⟨[29,23,15,8],0x1,0x0,1192⟩,
  ⟨[29,23,16,7],0x1,0x0,1201⟩,
  ⟨[29,23,17,6],0x1,0x0,1209⟩,
  ⟨[29,23,18,5],0x1,0x0,1216⟩,
  ⟨[29,23,19,4],0x1,0x0,1223⟩,
  ⟨[29,24,11,11],0x1,0x0,1256⟩,
  ⟨[29,24,12,10],0x1,0x0,1260⟩,
  ⟨[29,24,13,9],0x1,0x0,1266⟩,
  ⟨[29,24,14,8],0x1,0x0,1273⟩,
  ⟨[29,24,15,7],0x1,0x0,1281⟩,
  ⟨[29,24,16,6],0x1,0x0,1288⟩,
  ⟨[29,24,17,5],0x1,0x0,1294⟩,
  ⟨[29,25,11,10],0x1,0x0,1327⟩]
def gateData212 : Array RowGate := #[
  ⟨[29,25,12,9],0x1,0x0,1331⟩,
  ⟨[29,25,13,8],0x1,0x0,1337⟩,
  ⟨[29,25,14,7],0x1,0x0,1343⟩,
  ⟨[29,25,15,6],0x1,0x0,1349⟩,
  ⟨[29,25,16,5],0x1,0x0,1354⟩,
  ⟨[29,26,10,10],0x1,0x0,1376⟩,
  ⟨[29,26,11,9],0x1,0x0,1379⟩,
  ⟨[29,26,12,8],0x1,0x0,1383⟩,
  ⟨[29,26,13,7],0x1,0x0,1388⟩,
  ⟨[29,26,14,6],0x1,0x0,1392⟩,
  ⟨[29,26,15,5],0x1,0x0,1396⟩,
  ⟨[29,27,10,9],0x1,0x0,1411⟩,
  ⟨[29,27,11,8],0x1,0x0,1414⟩,
  ⟨[29,27,12,7],0x1,0x0,1417⟩,
  ⟨[29,27,13,6],0x1,0x0,1420⟩,
  ⟨[29,28,9,9],0x1,0x0,1432⟩]
def gateData213 : Array RowGate := #[
  ⟨[29,28,10,8],0x1,0x0,1433⟩,
  ⟨[29,28,11,7],0x1,0x0,1435⟩,
  ⟨[30,15,15,15],0x1,0x0,537⟩,
  ⟨[30,16,15,14],0x1,0x0,579⟩,
  ⟨[30,16,16,13],0x1,0x0,589⟩,
  ⟨[30,17,14,14],0x1,0x0,624⟩,
  ⟨[30,17,15,13],0x1,0x0,633⟩,
  ⟨[30,17,16,12],0x1,0x0,643⟩,
  ⟨[30,17,17,11],0x1,0x0,654⟩,
  ⟨[30,18,14,13],0x1,0x0,691⟩,
  ⟨[30,18,15,12],0x1,0x0,700⟩,
  ⟨[30,18,16,11],0x1,0x0,710⟩,
  ⟨[30,18,17,10],0x1,0x0,721⟩,
  ⟨[30,18,18,9],0x1,0x0,733⟩,
  ⟨[30,19,13,13],0x1,0x0,765⟩,
  ⟨[30,19,14,12],0x1,0x0,772⟩]
def gateData214 : Array RowGate := #[
  ⟨[30,19,15,11],0x1,0x0,781⟩,
  ⟨[30,19,16,10],0x1,0x0,791⟩,
  ⟨[30,19,17,9],0x1,0x0,802⟩,
  ⟨[30,19,18,8],0x1,0x0,814⟩,
  ⟨[30,19,19,7],0x1,0x0,828⟩,
  ⟨[30,20,13,12],0x1,0x0,861⟩,
  ⟨[30,20,14,11],0x1,0x0,868⟩,
  ⟨[30,20,15,10],0x1,0x0,877⟩,
  ⟨[30,20,16,9],0x1,0x0,887⟩,
  ⟨[30,20,17,8],0x1,0x0,898⟩,
  ⟨[30,20,18,7],0x1,0x0,910⟩,
  ⟨[30,20,19,6],0x1,0x0,923⟩,
  ⟨[30,20,20,5],0x1,0x0,935⟩,
  ⟨[30,21,12,12],0x1,0x0,960⟩,
  ⟨[30,21,13,11],0x1,0x0,966⟩,
  ⟨[30,21,14,10],0x1,0x0,973⟩]
def gateData215 : Array RowGate := #[
  ⟨[30,21,15,9],0x1,0x0,982⟩,
  ⟨[30,21,16,8],0x1,0x0,992⟩,
  ⟨[30,21,17,7],0x1,0x0,1003⟩,
  ⟨[30,21,18,6],0x1,0x0,1014⟩,
  ⟨[30,21,19,5],0x1,0x0,1025⟩,
  ⟨[30,21,20,4],0x1,0x0,1035⟩,
  ⟨[30,22,12,11],0x1,0x0,1067⟩,
  ⟨[30,22,13,10],0x1,0x0,1073⟩,
  ⟨[30,22,14,9],0x1,0x0,1080⟩,
  ⟨[30,22,15,8],0x1,0x0,1089⟩,
  ⟨[30,22,16,7],0x1,0x0,1099⟩,
  ⟨[30,22,17,6],0x1,0x0,1109⟩,
  ⟨[30,22,18,5],0x1,0x0,1118⟩,
  ⟨[30,22,19,4],0x1,0x0,1127⟩,
  ⟨[30,23,11,11],0x1,0x0,1165⟩,
  ⟨[30,23,12,10],0x1,0x0,1169⟩]
def gateData216 : Array RowGate := #[
  ⟨[30,23,13,9],0x1,0x0,1175⟩,
  ⟨[30,23,14,8],0x1,0x0,1182⟩,
  ⟨[30,23,15,7],0x1,0x0,1191⟩,
  ⟨[30,23,16,6],0x1,0x0,1200⟩,
  ⟨[30,23,17,5],0x1,0x0,1208⟩,
  ⟨[30,24,11,10],0x1,0x0,1255⟩,
  ⟨[30,24,12,9],0x1,0x0,1259⟩,
  ⟨[30,24,13,8],0x1,0x0,1265⟩,
  ⟨[30,24,14,7],0x1,0x0,1272⟩,
  ⟨[30,24,15,6],0x1,0x0,1280⟩,
  ⟨[30,24,16,5],0x1,0x0,1287⟩,
  ⟨[30,25,10,10],0x1,0x0,1323⟩,
  ⟨[30,25,11,9],0x1,0x0,1326⟩,
  ⟨[30,25,12,8],0x1,0x0,1330⟩,
  ⟨[30,25,13,7],0x1,0x0,1336⟩,
  ⟨[30,25,14,6],0x1,0x0,1342⟩]
def gateData217 : Array RowGate := #[
  ⟨[30,25,15,5],0x1,0x0,1348⟩,
  ⟨[30,26,10,9],0x1,0x0,1375⟩,
  ⟨[30,26,11,8],0x1,0x0,1378⟩,
  ⟨[30,26,12,7],0x1,0x0,1382⟩,
  ⟨[30,26,13,6],0x1,0x0,1387⟩,
  ⟨[30,27,9,9],0x1,0x0,1409⟩,
  ⟨[30,27,10,8],0x1,0x0,1410⟩,
  ⟨[30,27,11,7],0x1,0x0,1413⟩,
  ⟨[31,15,15,14],0x1,0x0,536⟩,
  ⟨[31,16,14,14],0x1,0x0,569⟩,
  ⟨[31,16,15,13],0x1,0x0,578⟩,
  ⟨[31,16,16,12],0x1,0x0,588⟩,
  ⟨[31,17,14,13],0x1,0x0,623⟩,
  ⟨[31,17,15,12],0x1,0x0,632⟩,
  ⟨[31,17,16,11],0x1,0x0,642⟩,
  ⟨[31,17,17,10],0x1,0x0,653⟩]
def gateData218 : Array RowGate := #[
  ⟨[31,18,13,13],0x1,0x0,683⟩,
  ⟨[31,18,14,12],0x1,0x0,690⟩,
  ⟨[31,18,15,11],0x1,0x0,699⟩,
  ⟨[31,18,16,10],0x1,0x0,709⟩,
  ⟨[31,18,17,9],0x1,0x0,720⟩,
  ⟨[31,18,18,8],0x1,0x0,732⟩,
  ⟨[31,19,13,12],0x1,0x0,764⟩,
  ⟨[31,19,14,11],0x1,0x0,771⟩,
  ⟨[31,19,15,10],0x1,0x0,780⟩,
  ⟨[31,19,16,9],0x1,0x0,790⟩,
  ⟨[31,19,17,8],0x1,0x0,801⟩,
  ⟨[31,19,18,7],0x1,0x0,813⟩,
  ⟨[31,19,19,6],0x1,0x0,827⟩,
  ⟨[31,20,12,12],0x1,0x0,854⟩,
  ⟨[31,20,13,11],0x1,0x0,860⟩,
  ⟨[31,20,14,10],0x1,0x0,867⟩]
def gateData219 : Array RowGate := #[
  ⟨[31,20,15,9],0x1,0x0,876⟩,
  ⟨[31,20,16,8],0x1,0x0,886⟩,
  ⟨[31,20,17,7],0x1,0x0,897⟩,
  ⟨[31,20,18,6],0x1,0x0,909⟩,
  ⟨[31,20,19,5],0x1,0x0,922⟩,
  ⟨[31,20,20,4],0x1,0x0,934⟩,
  ⟨[31,21,12,11],0x1,0x0,959⟩,
  ⟨[31,21,13,10],0x1,0x0,965⟩,
  ⟨[31,21,14,9],0x1,0x0,972⟩,
  ⟨[31,21,15,8],0x1,0x0,981⟩,
  ⟨[31,21,16,7],0x1,0x0,991⟩,
  ⟨[31,21,17,6],0x1,0x0,1002⟩,
  ⟨[31,21,18,5],0x1,0x0,1013⟩,
  ⟨[31,21,19,4],0x1,0x0,1024⟩,
  ⟨[31,22,11,11],0x1,0x0,1062⟩,
  ⟨[31,22,12,10],0x1,0x0,1066⟩]
def gateData220 : Array RowGate := #[
  ⟨[31,22,13,9],0x1,0x0,1072⟩,
  ⟨[31,22,14,8],0x1,0x0,1079⟩,
  ⟨[31,22,15,7],0x1,0x0,1088⟩,
  ⟨[31,22,16,6],0x1,0x0,1098⟩,
  ⟨[31,22,17,5],0x1,0x0,1108⟩,
  ⟨[31,23,11,10],0x1,0x0,1164⟩,
  ⟨[31,23,12,9],0x1,0x0,1168⟩,
  ⟨[31,23,13,8],0x1,0x0,1174⟩,
  ⟨[31,23,14,7],0x1,0x0,1181⟩,
  ⟨[31,23,15,6],0x1,0x0,1190⟩,
  ⟨[31,23,16,5],0x1,0x0,1199⟩,
  ⟨[31,24,10,10],0x1,0x0,1251⟩,
  ⟨[31,24,11,9],0x1,0x0,1254⟩,
  ⟨[31,24,12,8],0x1,0x0,1258⟩,
  ⟨[31,24,13,7],0x1,0x0,1264⟩,
  ⟨[31,24,14,6],0x1,0x0,1271⟩]
def gateData221 : Array RowGate := #[
  ⟨[31,24,15,5],0x1,0x0,1279⟩,
  ⟨[31,25,10,9],0x1,0x0,1322⟩,
  ⟨[31,25,11,8],0x1,0x0,1325⟩,
  ⟨[31,25,12,7],0x1,0x0,1329⟩,
  ⟨[31,25,13,6],0x1,0x0,1335⟩,
  ⟨[31,26,9,9],0x1,0x0,1373⟩,
  ⟨[31,26,10,8],0x1,0x0,1374⟩,
  ⟨[31,26,11,7],0x1,0x0,1377⟩,
  ⟨[32,15,14,14],0x1,0x0,526⟩,
  ⟨[32,15,15,13],0x1,0x0,535⟩,
  ⟨[32,16,14,13],0x1,0x0,568⟩,
  ⟨[32,16,15,12],0x1,0x0,577⟩,
  ⟨[32,16,16,11],0x1,0x0,587⟩,
  ⟨[32,17,13,13],0x1,0x0,615⟩,
  ⟨[32,17,14,12],0x1,0x0,622⟩,
  ⟨[32,17,15,11],0x1,0x0,631⟩]
def gateData222 : Array RowGate := #[
  ⟨[32,17,16,10],0x1,0x0,641⟩,
  ⟨[32,17,17,9],0x1,0x0,652⟩,
  ⟨[32,18,13,12],0x1,0x0,682⟩,
  ⟨[32,18,14,11],0x1,0x0,689⟩,
  ⟨[32,18,15,10],0x1,0x0,698⟩,
  ⟨[32,18,16,9],0x1,0x0,708⟩,
  ⟨[32,18,17,8],0x1,0x0,719⟩,
  ⟨[32,18,18,7],0x1,0x0,731⟩,
  ⟨[32,19,12,12],0x1,0x0,757⟩,
  ⟨[32,19,13,11],0x1,0x0,763⟩,
  ⟨[32,19,14,10],0x1,0x0,770⟩,
  ⟨[32,19,15,9],0x1,0x0,779⟩,
  ⟨[32,19,16,8],0x1,0x0,789⟩,
  ⟨[32,19,17,7],0x1,0x0,800⟩,
  ⟨[32,19,18,6],0x1,0x0,812⟩,
  ⟨[32,19,19,5],0x1,0x0,826⟩]
def gateData223 : Array RowGate := #[
  ⟨[32,20,12,11],0x1,0x0,853⟩,
  ⟨[32,20,13,10],0x1,0x0,859⟩,
  ⟨[32,20,14,9],0x1,0x0,866⟩,
  ⟨[32,20,15,8],0x1,0x0,875⟩,
  ⟨[32,20,16,7],0x1,0x0,885⟩,
  ⟨[32,20,17,6],0x1,0x0,896⟩,
  ⟨[32,20,18,5],0x1,0x0,908⟩,
  ⟨[32,20,19,4],0x1,0x0,921⟩,
  ⟨[32,21,11,11],0x1,0x0,954⟩,
  ⟨[32,21,12,10],0x1,0x0,958⟩,
  ⟨[32,21,13,9],0x1,0x0,964⟩,
  ⟨[32,21,14,8],0x1,0x0,971⟩,
  ⟨[32,21,15,7],0x1,0x0,980⟩,
  ⟨[32,21,16,6],0x1,0x0,990⟩,
  ⟨[32,21,17,5],0x1,0x0,1001⟩,
  ⟨[32,22,11,10],0x1,0x0,1061⟩]
def gateData224 : Array RowGate := #[
  ⟨[32,22,12,9],0x1,0x0,1065⟩,
  ⟨[32,22,13,8],0x1,0x0,1071⟩,
  ⟨[32,22,14,7],0x1,0x0,1078⟩,
  ⟨[32,22,15,6],0x1,0x0,1087⟩,
  ⟨[32,22,16,5],0x1,0x0,1097⟩,
  ⟨[32,23,10,10],0x1,0x0,1160⟩,
  ⟨[32,23,11,9],0x1,0x0,1163⟩,
  ⟨[32,23,12,8],0x1,0x0,1167⟩,
  ⟨[32,23,13,7],0x1,0x0,1173⟩,
  ⟨[32,23,14,6],0x1,0x0,1180⟩,
  ⟨[32,23,15,5],0x1,0x0,1189⟩,
  ⟨[32,24,10,9],0x1,0x0,1250⟩,
  ⟨[32,24,11,8],0x1,0x0,1253⟩,
  ⟨[32,24,12,7],0x1,0x0,1257⟩,
  ⟨[32,24,13,6],0x1,0x0,1263⟩,
  ⟨[32,25,9,9],0x1,0x0,1320⟩]
def gateData225 : Array RowGate := #[
  ⟨[32,25,10,8],0x1,0x0,1321⟩,
  ⟨[32,25,11,7],0x1,0x0,1324⟩,
  ⟨[33,14,14,14],0x1,0x0,494⟩,
  ⟨[33,15,14,13],0x1,0x0,525⟩,
  ⟨[33,15,15,12],0x1,0x0,534⟩,
  ⟨[33,16,13,13],0x1,0x0,560⟩,
  ⟨[33,16,14,12],0x1,0x0,567⟩,
  ⟨[33,16,15,11],0x1,0x0,576⟩,
  ⟨[33,16,16,10],0x1,0x0,586⟩,
  ⟨[33,17,13,12],0x1,0x0,614⟩,
  ⟨[33,17,14,11],0x1,0x0,621⟩,
  ⟨[33,17,15,10],0x1,0x0,630⟩,
  ⟨[33,17,16,9],0x1,0x0,640⟩,
  ⟨[33,17,17,8],0x1,0x0,651⟩,
  ⟨[33,18,12,12],0x1,0x0,675⟩,
  ⟨[33,18,13,11],0x1,0x0,681⟩]
def gateData226 : Array RowGate := #[
  ⟨[33,18,14,10],0x1,0x0,688⟩,
  ⟨[33,18,15,9],0x1,0x0,697⟩,
  ⟨[33,18,16,8],0x1,0x0,707⟩,
  ⟨[33,18,17,7],0x1,0x0,718⟩,
  ⟨[33,18,18,6],0x1,0x0,730⟩,
  ⟨[33,19,12,11],0x1,0x0,756⟩,
  ⟨[33,19,13,10],0x1,0x0,762⟩,
  ⟨[33,19,14,9],0x1,0x0,769⟩,
  ⟨[33,19,15,8],0x1,0x0,778⟩,
  ⟨[33,19,16,7],0x1,0x0,788⟩,
  ⟨[33,19,17,6],0x1,0x0,799⟩,
  ⟨[33,19,18,5],0x1,0x0,811⟩,
  ⟨[33,19,19,4],0x1,0x0,825⟩,
  ⟨[33,20,11,11],0x1,0x0,848⟩,
  ⟨[33,20,12,10],0x1,0x0,852⟩,
  ⟨[33,20,13,9],0x1,0x0,858⟩]
def gateData227 : Array RowGate := #[
  ⟨[33,20,14,8],0x1,0x0,865⟩,
  ⟨[33,20,15,7],0x1,0x0,874⟩,
  ⟨[33,20,16,6],0x1,0x0,884⟩,
  ⟨[33,20,17,5],0x1,0x0,895⟩,
  ⟨[33,21,11,10],0x1,0x0,953⟩,
  ⟨[33,21,12,9],0x1,0x0,957⟩,
  ⟨[33,21,13,8],0x1,0x0,963⟩,
  ⟨[33,21,14,7],0x1,0x0,970⟩,
  ⟨[33,21,15,6],0x1,0x0,979⟩,
  ⟨[33,21,16,5],0x1,0x0,989⟩,
  ⟨[33,22,10,10],0x1,0x0,1057⟩,
  ⟨[33,22,11,9],0x1,0x0,1060⟩,
  ⟨[33,22,12,8],0x1,0x0,1064⟩,
  ⟨[33,22,13,7],0x1,0x0,1070⟩,
  ⟨[33,22,14,6],0x1,0x0,1077⟩,
  ⟨[33,22,15,5],0x1,0x0,1086⟩]
def gateData228 : Array RowGate := #[
  ⟨[33,23,10,9],0x1,0x0,1159⟩,
  ⟨[33,23,11,8],0x1,0x0,1162⟩,
  ⟨[33,23,12,7],0x1,0x0,1166⟩,
  ⟨[33,23,13,6],0x1,0x0,1172⟩,
  ⟨[33,24,9,9],0x1,0x0,1248⟩,
  ⟨[33,24,10,8],0x1,0x0,1249⟩,
  ⟨[33,24,11,7],0x1,0x0,1252⟩,
  ⟨[34,14,14,13],0x1,0x0,493⟩,
  ⟨[34,15,13,13],0x1,0x0,517⟩,
  ⟨[34,15,14,12],0x1,0x0,524⟩,
  ⟨[34,15,15,11],0x1,0x0,533⟩,
  ⟨[34,16,13,12],0x1,0x0,559⟩,
  ⟨[34,16,14,11],0x1,0x0,566⟩,
  ⟨[34,16,15,10],0x1,0x0,575⟩,
  ⟨[34,16,16,9],0x1,0x0,585⟩,
  ⟨[34,17,12,12],0x1,0x0,607⟩]
def gateData229 : Array RowGate := #[
  ⟨[34,17,13,11],0x1,0x0,613⟩,
  ⟨[34,17,14,10],0x1,0x0,620⟩,
  ⟨[34,17,15,9],0x1,0x0,629⟩,
  ⟨[34,17,16,8],0x1,0x0,639⟩,
  ⟨[34,17,17,7],0x1,0x0,650⟩,
  ⟨[34,18,12,11],0x1,0x0,674⟩,
  ⟨[34,18,13,10],0x1,0x0,680⟩,
  ⟨[34,18,14,9],0x1,0x0,687⟩,
  ⟨[34,18,15,8],0x1,0x0,696⟩,
  ⟨[34,18,16,7],0x1,0x0,706⟩,
  ⟨[34,18,17,6],0x1,0x0,717⟩,
  ⟨[34,18,18,5],0x1,0x0,729⟩,
  ⟨[34,19,11,11],0x1,0x0,751⟩,
  ⟨[34,19,12,10],0x1,0x0,755⟩,
  ⟨[34,19,13,9],0x1,0x0,761⟩,
  ⟨[34,19,14,8],0x1,0x0,768⟩]
def gateData230 : Array RowGate := #[
  ⟨[34,19,15,7],0x1,0x0,777⟩,
  ⟨[34,19,16,6],0x1,0x0,787⟩,
  ⟨[34,19,17,5],0x1,0x0,798⟩,
  ⟨[34,20,11,10],0x1,0x0,847⟩,
  ⟨[34,20,12,9],0x1,0x0,851⟩,
  ⟨[34,20,13,8],0x1,0x0,857⟩,
  ⟨[34,20,14,7],0x1,0x0,864⟩,
  ⟨[34,20,15,6],0x1,0x0,873⟩,
  ⟨[34,20,16,5],0x1,0x0,883⟩,
  ⟨[34,21,10,10],0x1,0x0,949⟩,
  ⟨[34,21,11,9],0x1,0x0,952⟩,
  ⟨[34,21,12,8],0x1,0x0,956⟩,
  ⟨[34,21,13,7],0x1,0x0,962⟩,
  ⟨[34,21,14,6],0x1,0x0,969⟩,
  ⟨[34,21,15,5],0x1,0x0,978⟩,
  ⟨[34,22,10,9],0x1,0x0,1056⟩]
def gateData231 : Array RowGate := #[
  ⟨[34,22,11,8],0x1,0x0,1059⟩,
  ⟨[34,22,12,7],0x1,0x0,1063⟩,
  ⟨[34,22,13,6],0x1,0x0,1069⟩,
  ⟨[34,23,9,9],0x1,0x0,1157⟩,
  ⟨[34,23,10,8],0x1,0x0,1158⟩,
  ⟨[34,23,11,7],0x1,0x0,1161⟩,
  ⟨[35,14,13,13],0x1,0x0,485⟩,
  ⟨[35,14,14,12],0x1,0x0,492⟩,
  ⟨[35,15,13,12],0x1,0x0,516⟩,
  ⟨[35,15,14,11],0x1,0x0,523⟩,
  ⟨[35,15,15,10],0x1,0x0,532⟩,
  ⟨[35,16,12,12],0x1,0x0,552⟩,
  ⟨[35,16,13,11],0x1,0x0,558⟩,
  ⟨[35,16,14,10],0x1,0x0,565⟩,
  ⟨[35,16,15,9],0x1,0x0,574⟩,
  ⟨[35,16,16,8],0x1,0x0,584⟩]
def gateData232 : Array RowGate := #[
  ⟨[35,17,12,11],0x1,0x0,606⟩,
  ⟨[35,17,13,10],0x1,0x0,612⟩,
  ⟨[35,17,14,9],0x1,0x0,619⟩,
  ⟨[35,17,15,8],0x1,0x0,628⟩,
  ⟨[35,17,16,7],0x1,0x0,638⟩,
  ⟨[35,17,17,6],0x1,0x0,649⟩,
  ⟨[35,18,11,11],0x1,0x0,669⟩,
  ⟨[35,18,12,10],0x1,0x0,673⟩,
  ⟨[35,18,13,9],0x1,0x0,679⟩,
  ⟨[35,18,14,8],0x1,0x0,686⟩,
  ⟨[35,18,15,7],0x1,0x0,695⟩,
  ⟨[35,18,16,6],0x1,0x0,705⟩,
  ⟨[35,18,17,5],0x1,0x0,716⟩,
  ⟨[35,19,11,10],0x1,0x0,750⟩,
  ⟨[35,19,12,9],0x1,0x0,754⟩,
  ⟨[35,19,13,8],0x1,0x0,760⟩]
def gateData233 : Array RowGate := #[
  ⟨[35,19,14,7],0x1,0x0,767⟩,
  ⟨[35,19,15,6],0x1,0x0,776⟩,
  ⟨[35,19,16,5],0x1,0x0,786⟩,
  ⟨[35,20,10,10],0x1,0x0,843⟩,
  ⟨[35,20,11,9],0x1,0x0,846⟩,
  ⟨[35,20,12,8],0x1,0x0,850⟩,
  ⟨[35,20,13,7],0x1,0x0,856⟩,
  ⟨[35,20,14,6],0x1,0x0,863⟩,
  ⟨[35,20,15,5],0x1,0x0,872⟩,
  ⟨[35,21,10,9],0x1,0x0,948⟩,
  ⟨[35,21,11,8],0x1,0x0,951⟩,
  ⟨[35,21,12,7],0x1,0x0,955⟩,
  ⟨[35,21,13,6],0x1,0x0,961⟩,
  ⟨[35,22,9,9],0x1,0x0,1054⟩,
  ⟨[35,22,10,8],0x1,0x0,1055⟩,
  ⟨[35,22,11,7],0x1,0x0,1058⟩]
def gateData234 : Array RowGate := #[
  ⟨[36,13,13,13],0x1,0x0,462⟩,
  ⟨[36,14,13,12],0x1,0x0,484⟩,
  ⟨[36,14,14,11],0x1,0x0,491⟩,
  ⟨[36,15,12,12],0x1,0x0,509⟩,
  ⟨[36,15,13,11],0x1,0x0,515⟩,
  ⟨[36,15,14,10],0x1,0x0,522⟩,
  ⟨[36,15,15,9],0x1,0x0,531⟩,
  ⟨[36,16,12,11],0x1,0x0,551⟩,
  ⟨[36,16,13,10],0x1,0x0,557⟩,
  ⟨[36,16,14,9],0x1,0x0,564⟩,
  ⟨[36,16,15,8],0x1,0x0,573⟩,
  ⟨[36,16,16,7],0x1,0x0,583⟩,
  ⟨[36,17,11,11],0x1,0x0,601⟩,
  ⟨[36,17,12,10],0x1,0x0,605⟩,
  ⟨[36,17,13,9],0x1,0x0,611⟩,
  ⟨[36,17,14,8],0x1,0x0,618⟩]
def gateData235 : Array RowGate := #[
  ⟨[36,17,15,7],0x1,0x0,627⟩,
  ⟨[36,17,16,6],0x1,0x0,637⟩,
  ⟨[36,17,17,5],0x1,0x0,648⟩,
  ⟨[36,18,11,10],0x1,0x0,668⟩,
  ⟨[36,18,12,9],0x1,0x0,672⟩,
  ⟨[36,18,13,8],0x1,0x0,678⟩,
  ⟨[36,18,14,7],0x1,0x0,685⟩,
  ⟨[36,18,15,6],0x1,0x0,694⟩,
  ⟨[36,18,16,5],0x1,0x0,704⟩,
  ⟨[36,19,10,10],0x1,0x0,746⟩,
  ⟨[36,19,11,9],0x1,0x0,749⟩,
  ⟨[36,19,12,8],0x1,0x0,753⟩,
  ⟨[36,19,13,7],0x1,0x0,759⟩,
  ⟨[36,19,14,6],0x1,0x0,766⟩,
  ⟨[36,19,15,5],0x1,0x0,775⟩,
  ⟨[36,20,10,9],0x1,0x0,842⟩]
def gateData236 : Array RowGate := #[
  ⟨[36,20,11,8],0x1,0x0,845⟩,
  ⟨[36,20,12,7],0x1,0x0,849⟩,
  ⟨[36,20,13,6],0x1,0x0,855⟩,
  ⟨[36,21,9,9],0x1,0x0,946⟩,
  ⟨[36,21,10,8],0x1,0x0,947⟩,
  ⟨[36,21,11,7],0x1,0x0,950⟩,
  ⟨[37,13,13,12],0x1,0x0,461⟩,
  ⟨[37,14,12,12],0x1,0x0,477⟩,
  ⟨[37,14,13,11],0x1,0x0,483⟩,
  ⟨[37,14,14,10],0x1,0x0,490⟩,
  ⟨[37,15,12,11],0x1,0x0,508⟩,
  ⟨[37,15,13,10],0x1,0x0,514⟩,
  ⟨[37,15,14,9],0x1,0x0,521⟩,
  ⟨[37,15,15,8],0x1,0x0,530⟩,
  ⟨[37,16,11,11],0x1,0x0,546⟩,
  ⟨[37,16,12,10],0x1,0x0,550⟩]
def gateData237 : Array RowGate := #[
  ⟨[37,16,13,9],0x1,0x0,556⟩,
  ⟨[37,16,14,8],0x1,0x0,563⟩,
  ⟨[37,16,15,7],0x1,0x0,572⟩,
  ⟨[37,16,16,6],0x1,0x0,582⟩,
  ⟨[37,17,11,10],0x1,0x0,600⟩,
  ⟨[37,17,12,9],0x1,0x0,604⟩,
  ⟨[37,17,13,8],0x1,0x0,610⟩,
  ⟨[37,17,14,7],0x1,0x0,617⟩,
  ⟨[37,17,15,6],0x1,0x0,626⟩,
  ⟨[37,17,16,5],0x1,0x0,636⟩,
  ⟨[37,18,10,10],0x1,0x0,664⟩,
  ⟨[37,18,11,9],0x1,0x0,667⟩,
  ⟨[37,18,12,8],0x1,0x0,671⟩,
  ⟨[37,18,13,7],0x1,0x0,677⟩,
  ⟨[37,18,14,6],0x1,0x0,684⟩,
  ⟨[37,18,15,5],0x1,0x0,693⟩]
def gateData238 : Array RowGate := #[
  ⟨[37,19,10,9],0x1,0x0,745⟩,
  ⟨[37,19,11,8],0x1,0x0,748⟩,
  ⟨[37,19,12,7],0x1,0x0,752⟩,
  ⟨[37,19,13,6],0x1,0x0,758⟩,
  ⟨[37,20,9,9],0x1,0x0,840⟩,
  ⟨[37,20,10,8],0x1,0x0,841⟩,
  ⟨[37,20,11,7],0x1,0x0,844⟩,
  ⟨[38,13,12,12],0x1,0x0,454⟩,
  ⟨[38,13,13,11],0x1,0x0,460⟩,
  ⟨[38,14,12,11],0x1,0x0,476⟩,
  ⟨[38,14,13,10],0x1,0x0,482⟩,
  ⟨[38,14,14,9],0x1,0x0,489⟩,
  ⟨[38,15,11,11],0x1,0x0,503⟩,
  ⟨[38,15,12,10],0x1,0x0,507⟩,
  ⟨[38,15,13,9],0x1,0x0,513⟩,
  ⟨[38,15,14,8],0x1,0x0,520⟩]
def gateData239 : Array RowGate := #[
  ⟨[38,15,15,7],0x1,0x0,529⟩,
  ⟨[38,16,11,10],0x1,0x0,545⟩,
  ⟨[38,16,12,9],0x1,0x0,549⟩,
  ⟨[38,16,13,8],0x1,0x0,555⟩,
  ⟨[38,16,14,7],0x1,0x0,562⟩,
  ⟨[38,16,15,6],0x1,0x0,571⟩,
  ⟨[38,16,16,5],0x1,0x0,581⟩,
  ⟨[38,17,10,10],0x1,0x0,596⟩,
  ⟨[38,17,11,9],0x1,0x0,599⟩,
  ⟨[38,17,12,8],0x1,0x0,603⟩,
  ⟨[38,17,13,7],0x1,0x0,609⟩,
  ⟨[38,17,14,6],0x1,0x0,616⟩,
  ⟨[38,17,15,5],0x1,0x0,625⟩,
  ⟨[38,18,10,9],0x1,0x0,663⟩,
  ⟨[38,18,11,8],0x1,0x0,666⟩,
  ⟨[38,18,12,7],0x1,0x0,670⟩]
def gateData240 : Array RowGate := #[
  ⟨[38,18,13,6],0x1,0x0,676⟩,
  ⟨[38,19,9,9],0x1,0x0,743⟩,
  ⟨[38,19,10,8],0x1,0x0,744⟩,
  ⟨[38,19,11,7],0x1,0x0,747⟩,
  ⟨[39,12,12,12],0x1,0x0,439⟩,
  ⟨[39,13,12,11],0x1,0x0,453⟩,
  ⟨[39,13,13,10],0x1,0x0,459⟩,
  ⟨[39,14,11,11],0x1,0x0,471⟩,
  ⟨[39,14,12,10],0x1,0x0,475⟩,
  ⟨[39,14,13,9],0x1,0x0,481⟩,
  ⟨[39,14,14,8],0x1,0x0,488⟩,
  ⟨[39,15,11,10],0x1,0x0,502⟩,
  ⟨[39,15,12,9],0x1,0x0,506⟩,
  ⟨[39,15,13,8],0x1,0x0,512⟩,
  ⟨[39,15,14,7],0x1,0x0,519⟩,
  ⟨[39,15,15,6],0x1,0x0,528⟩]
def gateData241 : Array RowGate := #[
  ⟨[39,16,10,10],0x1,0x0,541⟩,
  ⟨[39,16,11,9],0x1,0x0,544⟩,
  ⟨[39,16,12,8],0x1,0x0,548⟩,
  ⟨[39,16,13,7],0x1,0x0,554⟩,
  ⟨[39,16,14,6],0x1,0x0,561⟩,
  ⟨[39,16,15,5],0x1,0x0,570⟩,
  ⟨[39,17,10,9],0x1,0x0,595⟩,
  ⟨[39,17,11,8],0x1,0x0,598⟩,
  ⟨[39,17,12,7],0x1,0x0,602⟩,
  ⟨[39,17,13,6],0x1,0x0,608⟩,
  ⟨[39,18,9,9],0x1,0x0,661⟩,
  ⟨[39,18,10,8],0x1,0x0,662⟩,
  ⟨[39,18,11,7],0x1,0x0,665⟩,
  ⟨[40,12,12,11],0x1,0x0,438⟩,
  ⟨[40,13,11,11],0x1,0x0,448⟩,
  ⟨[40,13,12,10],0x1,0x0,452⟩]
def gateData242 : Array RowGate := #[
  ⟨[40,13,13,9],0x1,0x0,458⟩,
  ⟨[40,14,11,10],0x1,0x0,470⟩,
  ⟨[40,14,12,9],0x1,0x0,474⟩,
  ⟨[40,14,13,8],0x1,0x0,480⟩,
  ⟨[40,14,14,7],0x1,0x0,487⟩,
  ⟨[40,15,10,10],0x1,0x0,498⟩,
  ⟨[40,15,11,9],0x1,0x0,501⟩,
  ⟨[40,15,12,8],0x1,0x0,505⟩,
  ⟨[40,15,13,7],0x1,0x0,511⟩,
  ⟨[40,15,14,6],0x1,0x0,518⟩,
  ⟨[40,15,15,5],0x1,0x0,527⟩,
  ⟨[40,16,10,9],0x1,0x0,540⟩,
  ⟨[40,16,11,8],0x1,0x0,543⟩,
  ⟨[40,16,12,7],0x1,0x0,547⟩,
  ⟨[40,16,13,6],0x1,0x0,553⟩,
  ⟨[40,17,9,9],0x1,0x0,593⟩]
def gateData243 : Array RowGate := #[
  ⟨[40,17,10,8],0x1,0x0,594⟩,
  ⟨[40,17,11,7],0x1,0x0,597⟩,
  ⟨[41,12,11,11],0x1,0x0,433⟩,
  ⟨[41,12,12,10],0x1,0x0,437⟩,
  ⟨[41,13,11,10],0x1,0x0,447⟩,
  ⟨[41,13,12,9],0x1,0x0,451⟩,
  ⟨[41,13,13,8],0x1,0x0,457⟩,
  ⟨[41,14,10,10],0x1,0x0,466⟩,
  ⟨[41,14,11,9],0x1,0x0,469⟩,
  ⟨[41,14,12,8],0x1,0x0,473⟩,
  ⟨[41,14,13,7],0x1,0x0,479⟩,
  ⟨[41,14,14,6],0x1,0x0,486⟩,
  ⟨[41,15,10,9],0x1,0x0,497⟩,
  ⟨[41,15,11,8],0x1,0x0,500⟩,
  ⟨[41,15,12,7],0x1,0x0,504⟩,
  ⟨[41,15,13,6],0x1,0x0,510⟩]
def gateData244 : Array RowGate := #[
  ⟨[41,16,9,9],0x1,0x0,538⟩,
  ⟨[41,16,10,8],0x1,0x0,539⟩,
  ⟨[41,16,11,7],0x1,0x0,542⟩,
  ⟨[42,11,11,11],0x1,0x0,424⟩,
  ⟨[42,12,11,10],0x1,0x0,432⟩,
  ⟨[42,12,12,9],0x1,0x0,436⟩,
  ⟨[42,13,10,10],0x1,0x0,443⟩,
  ⟨[42,13,11,9],0x1,0x0,446⟩,
  ⟨[42,13,12,8],0x1,0x0,450⟩,
  ⟨[42,13,13,7],0x1,0x0,456⟩,
  ⟨[42,14,10,9],0x1,0x0,465⟩,
  ⟨[42,14,11,8],0x1,0x0,468⟩,
  ⟨[42,14,12,7],0x1,0x0,472⟩,
  ⟨[42,14,13,6],0x1,0x0,478⟩,
  ⟨[42,15,9,9],0x1,0x0,495⟩,
  ⟨[42,15,10,8],0x1,0x0,496⟩]
def gateData245 : Array RowGate := #[
  ⟨[42,15,11,7],0x1,0x0,499⟩,
  ⟨[43,11,11,10],0x1,0x0,423⟩,
  ⟨[43,12,10,10],0x1,0x0,428⟩,
  ⟨[43,12,11,9],0x1,0x0,431⟩,
  ⟨[43,12,12,8],0x1,0x0,435⟩,
  ⟨[43,13,10,9],0x1,0x0,442⟩,
  ⟨[43,13,11,8],0x1,0x0,445⟩,
  ⟨[43,13,12,7],0x1,0x0,449⟩,
  ⟨[43,13,13,6],0x1,0x0,455⟩,
  ⟨[43,14,9,9],0x1,0x0,463⟩,
  ⟨[43,14,10,8],0x1,0x0,464⟩,
  ⟨[43,14,11,7],0x1,0x0,467⟩,
  ⟨[44,11,10,10],0x1,0x0,419⟩,
  ⟨[44,11,11,9],0x1,0x0,422⟩,
  ⟨[44,12,10,9],0x1,0x0,427⟩,
  ⟨[44,12,11,8],0x1,0x0,430⟩]
def gateData246 : Array RowGate := #[
  ⟨[44,12,12,7],0x1,0x0,434⟩,
  ⟨[44,13,9,9],0x1,0x0,440⟩,
  ⟨[44,13,10,8],0x1,0x0,441⟩,
  ⟨[44,13,11,7],0x1,0x0,444⟩,
  ⟨[45,10,10,10],0x1,0x0,415⟩,
  ⟨[45,11,10,9],0x1,0x0,418⟩,
  ⟨[45,11,11,8],0x1,0x0,421⟩,
  ⟨[45,12,9,9],0x1,0x0,425⟩,
  ⟨[45,12,10,8],0x1,0x0,426⟩,
  ⟨[45,12,11,7],0x1,0x0,429⟩,
  ⟨[46,10,10,9],0x1,0x0,414⟩,
  ⟨[46,11,9,9],0x1,0x0,416⟩,
  ⟨[46,11,10,8],0x1,0x0,417⟩,
  ⟨[46,11,11,7],0x1,0x0,420⟩,
  ⟨[47,10,9,9],0x1,0x0,412⟩,
  ⟨[47,10,10,8],0x1,0x0,413⟩]
def gateData247 : Array RowGate := #[
  ⟨[48,9,9,9],0x1,0x0,411⟩,
  ⟨[9,9,9,9,9],0x84,0x2d96800000000000000000000000000000000000000000000000000180c0000,1769⟩,
  ⟨[10,9,9,9,9],0x3,0xc0000,1769⟩,
  ⟨[10,10,9,9,9],0x3,0xc0000,1770⟩,
  ⟨[10,10,10,9,9],0x3,0xc0000,1771⟩,
  ⟨[10,10,10,10,8],0x3,0xc0000,1772⟩,
  ⟨[10,10,10,10,9],0x3,0xc0000,1773⟩,
  ⟨[10,10,10,10,10],0x3,0x840600,1774⟩,
  ⟨[11,9,9,9,9],0x3,0xc0000,1769⟩,
  ⟨[11,10,9,9,9],0x3,0xc0000,1770⟩,
  ⟨[11,10,10,9,9],0x3,0xc0000,1771⟩,
  ⟨[11,10,10,10,8],0x3,0xc0000,1772⟩,
  ⟨[11,10,10,10,9],0x3,0xc0000,1773⟩,
  ⟨[11,10,10,10,10],0x2,0x600,1774⟩,
  ⟨[11,11,9,9,9],0x3,0xc0000,1775⟩,
  ⟨[11,11,10,9,9],0x3,0xc0000,1776⟩]
def gateData248 : Array RowGate := #[
  ⟨[11,11,10,10,8],0x3,0xc0000,1777⟩,
  ⟨[11,11,10,10,9],0x2,0x0,1778⟩,
  ⟨[11,11,10,10,10],0x2,0x600,1779⟩,
  ⟨[11,11,11,9,9],0x2,0x0,1780⟩,
  ⟨[11,11,11,10,8],0x2,0x0,1781⟩,
  ⟨[11,11,11,10,9],0x2,0x600,1782⟩,
  ⟨[11,11,11,10,10],0x2,0x4200,1783⟩,
  ⟨[11,11,11,11,7],0x2,0x0,1784⟩,
  ⟨[11,11,11,11,8],0x2,0x0,1785⟩,
  ⟨[11,11,11,11,9],0x2,0x600,1786⟩,
  ⟨[11,11,11,11,10],0x1,0x0,1787⟩,
  ⟨[11,11,11,11,11],0x1,0x0,1788⟩,
  ⟨[12,9,9,9,9],0x3,0xc0000,1769⟩,
  ⟨[12,10,9,9,9],0x3,0xc0000,1770⟩,
  ⟨[12,10,10,9,9],0x3,0x840000,1771⟩,
  ⟨[12,10,10,10,8],0x3,0xc0000,1772⟩]
def gateData249 : Array RowGate := #[
  ⟨[12,10,10,10,9],0x2,0x0,1773⟩,
  ⟨[12,10,10,10,10],0x1,0x0,1774⟩,
  ⟨[12,11,9,9,9],0x3,0x840000,1775⟩,
  ⟨[12,11,10,9,9],0x2,0x0,1776⟩,
  ⟨[12,11,10,10,8],0x2,0x0,1777⟩,
  ⟨[12,11,10,10,9],0x1,0x0,1778⟩,
  ⟨[12,11,10,10,10],0x1,0x0,1779⟩,
  ⟨[12,11,11,9,9],0x1,0x0,1780⟩,
  ⟨[12,11,11,10,8],0x1,0x0,1781⟩,
  ⟨[12,11,11,10,9],0x1,0x0,1782⟩,
  ⟨[12,11,11,10,10],0x1,0x0,1783⟩,
  ⟨[12,11,11,11,7],0x1,0x0,1784⟩,
  ⟨[12,11,11,11,8],0x1,0x0,1785⟩,
  ⟨[12,11,11,11,9],0x1,0x0,1786⟩,
  ⟨[12,11,11,11,10],0x1,0x0,1787⟩,
  ⟨[12,11,11,11,11],0x1,0x0,1788⟩]
def gateData250 : Array RowGate := #[
  ⟨[12,12,9,9,9],0x2,0x0,1789⟩,
  ⟨[12,12,10,9,9],0x1,0x0,1790⟩,
  ⟨[12,12,10,10,8],0x1,0x0,1791⟩,
  ⟨[12,12,10,10,9],0x1,0x0,1792⟩,
  ⟨[12,12,10,10,10],0x1,0x0,1793⟩,
  ⟨[12,12,11,9,9],0x1,0x0,1794⟩,
  ⟨[12,12,11,10,8],0x1,0x0,1795⟩,
  ⟨[12,12,11,10,9],0x1,0x0,1796⟩,
  ⟨[12,12,11,10,10],0x1,0x0,1797⟩,
  ⟨[12,12,11,11,7],0x1,0x0,1798⟩,
  ⟨[12,12,11,11,8],0x1,0x0,1799⟩,
  ⟨[12,12,11,11,9],0x1,0x0,1800⟩,
  ⟨[12,12,11,11,10],0x1,0x0,1801⟩,
  ⟨[12,12,11,11,11],0x1,0x0,1802⟩,
  ⟨[12,12,12,9,9],0x1,0x0,1803⟩,
  ⟨[12,12,12,10,8],0x1,0x0,1804⟩]
def gateData251 : Array RowGate := #[
  ⟨[12,12,12,10,9],0x1,0x0,1805⟩,
  ⟨[12,12,12,10,10],0x1,0x0,1806⟩,
  ⟨[12,12,12,11,7],0x1,0x0,1807⟩,
  ⟨[12,12,12,11,8],0x1,0x0,1808⟩,
  ⟨[12,12,12,11,9],0x1,0x0,1809⟩,
  ⟨[12,12,12,11,10],0x1,0x0,1810⟩,
  ⟨[12,12,12,11,11],0x1,0x0,1811⟩,
  ⟨[12,12,12,12,7],0x1,0x0,1812⟩,
  ⟨[12,12,12,12,8],0x1,0x0,1813⟩,
  ⟨[12,12,12,12,9],0x1,0x0,1814⟩,
  ⟨[12,12,12,12,10],0x1,0x0,1815⟩,
  ⟨[12,12,12,12,11],0x1,0x0,1816⟩,
  ⟨[12,12,12,12,12],0x1,0x0,1817⟩,
  ⟨[13,9,9,9,9],0x3,0xc0000,1769⟩,
  ⟨[13,10,9,9,9],0x1,0x0,1770⟩,
  ⟨[13,10,10,9,9],0x1,0x0,1771⟩]
def gateData252 : Array RowGate := #[
  ⟨[13,10,10,10,8],0x1,0x0,1772⟩,
  ⟨[13,10,10,10,9],0x1,0x0,1773⟩,
  ⟨[13,10,10,10,10],0x1,0x0,1774⟩,
  ⟨[13,11,9,9,9],0x1,0x0,1775⟩,
  ⟨[13,11,10,9,9],0x1,0x0,1776⟩,
  ⟨[13,11,10,10,8],0x1,0x0,1777⟩,
  ⟨[13,11,10,10,9],0x1,0x0,1778⟩,
  ⟨[13,11,10,10,10],0x1,0x0,1779⟩,
  ⟨[13,11,11,9,9],0x1,0x0,1780⟩,
  ⟨[13,11,11,10,8],0x1,0x0,1781⟩,
  ⟨[13,11,11,10,9],0x1,0x0,1782⟩,
  ⟨[13,11,11,10,10],0x1,0x0,1783⟩,
  ⟨[13,11,11,11,7],0x1,0x0,1784⟩,
  ⟨[13,11,11,11,8],0x1,0x0,1785⟩,
  ⟨[13,11,11,11,9],0x1,0x0,1786⟩,
  ⟨[13,11,11,11,10],0x1,0x0,1787⟩]
def gateData253 : Array RowGate := #[
  ⟨[13,11,11,11,11],0x1,0x0,1788⟩,
  ⟨[13,12,9,9,9],0x1,0x0,1789⟩,
  ⟨[13,12,10,9,9],0x1,0x0,1790⟩,
  ⟨[13,12,10,10,8],0x1,0x0,1791⟩,
  ⟨[13,12,10,10,9],0x1,0x0,1792⟩,
  ⟨[13,12,10,10,10],0x1,0x0,1793⟩,
  ⟨[13,12,11,9,9],0x1,0x0,1794⟩,
  ⟨[13,12,11,10,8],0x1,0x0,1795⟩,
  ⟨[13,12,11,10,9],0x1,0x0,1796⟩,
  ⟨[13,12,11,10,10],0x1,0x0,1797⟩,
  ⟨[13,12,11,11,7],0x1,0x0,1798⟩,
  ⟨[13,12,11,11,8],0x1,0x0,1799⟩,
  ⟨[13,12,11,11,9],0x1,0x0,1800⟩,
  ⟨[13,12,11,11,10],0x1,0x0,1801⟩,
  ⟨[13,12,11,11,11],0x1,0x0,1802⟩,
  ⟨[13,12,12,9,9],0x1,0x0,1803⟩]
def gateData254 : Array RowGate := #[
  ⟨[13,12,12,10,8],0x1,0x0,1804⟩,
  ⟨[13,12,12,10,9],0x1,0x0,1805⟩,
  ⟨[13,12,12,10,10],0x1,0x0,1806⟩,
  ⟨[13,12,12,11,7],0x1,0x0,1807⟩,
  ⟨[13,12,12,11,8],0x1,0x0,1808⟩,
  ⟨[13,12,12,11,9],0x1,0x0,1809⟩,
  ⟨[13,12,12,11,10],0x1,0x0,1810⟩,
  ⟨[13,12,12,11,11],0x1,0x0,1811⟩,
  ⟨[13,12,12,12,7],0x1,0x0,1812⟩,
  ⟨[13,12,12,12,8],0x1,0x0,1813⟩,
  ⟨[13,12,12,12,9],0x1,0x0,1814⟩,
  ⟨[13,12,12,12,10],0x1,0x0,1815⟩,
  ⟨[13,12,12,12,11],0x1,0x0,1816⟩,
  ⟨[13,12,12,12,12],0x1,0x0,1817⟩,
  ⟨[13,13,9,9,9],0x1,0x0,1818⟩,
  ⟨[13,13,10,9,9],0x1,0x0,1819⟩]
def gateData255 : Array RowGate := #[
  ⟨[13,13,10,10,8],0x1,0x0,1820⟩,
  ⟨[13,13,10,10,9],0x1,0x0,1821⟩,
  ⟨[13,13,10,10,10],0x1,0x0,1822⟩,
  ⟨[13,13,11,9,9],0x1,0x0,1823⟩,
  ⟨[13,13,11,10,8],0x1,0x0,1824⟩,
  ⟨[13,13,11,10,9],0x1,0x0,1825⟩,
  ⟨[13,13,11,10,10],0x1,0x0,1826⟩,
  ⟨[13,13,11,11,7],0x1,0x0,1827⟩,
  ⟨[13,13,11,11,8],0x1,0x0,1828⟩,
  ⟨[13,13,11,11,9],0x1,0x0,1829⟩,
  ⟨[13,13,11,11,10],0x1,0x0,1830⟩,
  ⟨[13,13,11,11,11],0x1,0x0,1831⟩,
  ⟨[13,13,12,9,9],0x1,0x0,1832⟩,
  ⟨[13,13,12,10,8],0x1,0x0,1833⟩,
  ⟨[13,13,12,10,9],0x1,0x0,1834⟩,
  ⟨[13,13,12,10,10],0x1,0x0,1835⟩]
def gateData256 : Array RowGate := #[
  ⟨[13,13,12,11,7],0x1,0x0,1836⟩,
  ⟨[13,13,12,11,8],0x1,0x0,1837⟩,
  ⟨[13,13,12,11,9],0x1,0x0,1838⟩,
  ⟨[13,13,12,11,10],0x1,0x0,1839⟩,
  ⟨[13,13,12,11,11],0x1,0x0,1840⟩,
  ⟨[13,13,12,12,7],0x1,0x0,1841⟩,
  ⟨[13,13,12,12,8],0x1,0x0,1842⟩,
  ⟨[13,13,12,12,9],0x1,0x0,1843⟩,
  ⟨[13,13,12,12,10],0x1,0x0,1844⟩,
  ⟨[13,13,12,12,11],0x1,0x0,1845⟩,
  ⟨[13,13,12,12,12],0x1,0x0,1846⟩,
  ⟨[13,13,13,9,9],0x1,0x0,1847⟩,
  ⟨[13,13,13,10,8],0x1,0x0,1848⟩,
  ⟨[13,13,13,10,9],0x1,0x0,1849⟩,
  ⟨[13,13,13,10,10],0x1,0x0,1850⟩,
  ⟨[13,13,13,11,7],0x1,0x0,1851⟩]
def gateData257 : Array RowGate := #[
  ⟨[13,13,13,11,8],0x1,0x0,1852⟩,
  ⟨[13,13,13,11,9],0x1,0x0,1853⟩,
  ⟨[13,13,13,11,10],0x1,0x0,1854⟩,
  ⟨[13,13,13,11,11],0x1,0x0,1855⟩,
  ⟨[13,13,13,12,7],0x1,0x0,1856⟩,
  ⟨[13,13,13,12,8],0x1,0x0,1857⟩,
  ⟨[13,13,13,12,9],0x1,0x0,1858⟩,
  ⟨[13,13,13,12,10],0x1,0x0,1859⟩,
  ⟨[13,13,13,12,11],0x1,0x0,1860⟩,
  ⟨[13,13,13,13,6],0x1,0x0,1862⟩,
  ⟨[13,13,13,13,7],0x1,0x0,1863⟩,
  ⟨[13,13,13,13,8],0x1,0x0,1864⟩,
  ⟨[13,13,13,13,9],0x1,0x0,1865⟩,
  ⟨[13,13,13,13,10],0x1,0x0,1866⟩,
  ⟨[14,9,9,9,9],0x1,0x0,1769⟩,
  ⟨[14,10,9,9,9],0x1,0x0,1770⟩]
def gateData258 : Array RowGate := #[
  ⟨[14,10,10,9,9],0x1,0x0,1771⟩,
  ⟨[14,10,10,10,8],0x1,0x0,1772⟩,
  ⟨[14,10,10,10,9],0x1,0x0,1773⟩,
  ⟨[14,10,10,10,10],0x1,0x0,1774⟩,
  ⟨[14,11,9,9,9],0x1,0x0,1775⟩,
  ⟨[14,11,10,9,9],0x1,0x0,1776⟩,
  ⟨[14,11,10,10,8],0x1,0x0,1777⟩,
  ⟨[14,11,10,10,9],0x1,0x0,1778⟩,
  ⟨[14,11,10,10,10],0x1,0x0,1779⟩,
  ⟨[14,11,11,9,9],0x1,0x0,1780⟩,
  ⟨[14,11,11,10,8],0x1,0x0,1781⟩,
  ⟨[14,11,11,10,9],0x1,0x0,1782⟩,
  ⟨[14,11,11,10,10],0x1,0x0,1783⟩,
  ⟨[14,11,11,11,7],0x1,0x0,1784⟩,
  ⟨[14,11,11,11,8],0x1,0x0,1785⟩,
  ⟨[14,11,11,11,9],0x1,0x0,1786⟩]
def gateData259 : Array RowGate := #[
  ⟨[14,11,11,11,10],0x1,0x0,1787⟩,
  ⟨[14,11,11,11,11],0x1,0x0,1788⟩,
  ⟨[14,12,9,9,9],0x1,0x0,1789⟩,
  ⟨[14,12,10,9,9],0x1,0x0,1790⟩,
  ⟨[14,12,10,10,8],0x1,0x0,1791⟩,
  ⟨[14,12,10,10,9],0x1,0x0,1792⟩,
  ⟨[14,12,10,10,10],0x1,0x0,1793⟩,
  ⟨[14,12,11,9,9],0x1,0x0,1794⟩,
  ⟨[14,12,11,10,8],0x1,0x0,1795⟩,
  ⟨[14,12,11,10,9],0x1,0x0,1796⟩,
  ⟨[14,12,11,10,10],0x1,0x0,1797⟩,
  ⟨[14,12,11,11,7],0x1,0x0,1798⟩,
  ⟨[14,12,11,11,8],0x1,0x0,1799⟩,
  ⟨[14,12,11,11,9],0x1,0x0,1800⟩,
  ⟨[14,12,11,11,10],0x1,0x0,1801⟩,
  ⟨[14,12,11,11,11],0x1,0x0,1802⟩]
def gateData260 : Array RowGate := #[
  ⟨[14,12,12,9,9],0x1,0x0,1803⟩,
  ⟨[14,12,12,10,8],0x1,0x0,1804⟩,
  ⟨[14,12,12,10,9],0x1,0x0,1805⟩,
  ⟨[14,12,12,10,10],0x1,0x0,1806⟩,
  ⟨[14,12,12,11,7],0x1,0x0,1807⟩,
  ⟨[14,12,12,11,8],0x1,0x0,1808⟩,
  ⟨[14,12,12,11,9],0x1,0x0,1809⟩,
  ⟨[14,12,12,11,10],0x1,0x0,1810⟩,
  ⟨[14,12,12,11,11],0x1,0x0,1811⟩,
  ⟨[14,12,12,12,7],0x1,0x0,1812⟩,
  ⟨[14,12,12,12,8],0x1,0x0,1813⟩,
  ⟨[14,12,12,12,9],0x1,0x0,1814⟩,
  ⟨[14,12,12,12,10],0x1,0x0,1815⟩,
  ⟨[14,12,12,12,11],0x1,0x0,1816⟩,
  ⟨[14,13,9,9,9],0x1,0x0,1818⟩,
  ⟨[14,13,10,9,9],0x1,0x0,1819⟩]
def gateData261 : Array RowGate := #[
  ⟨[14,13,10,10,8],0x1,0x0,1820⟩,
  ⟨[14,13,10,10,9],0x1,0x0,1821⟩,
  ⟨[14,13,10,10,10],0x1,0x0,1822⟩,
  ⟨[14,13,11,9,9],0x1,0x0,1823⟩,
  ⟨[14,13,11,10,8],0x1,0x0,1824⟩,
  ⟨[14,13,11,10,9],0x1,0x0,1825⟩,
  ⟨[14,13,11,10,10],0x1,0x0,1826⟩,
  ⟨[14,13,11,11,7],0x1,0x0,1827⟩,
  ⟨[14,13,11,11,8],0x1,0x0,1828⟩,
  ⟨[14,13,11,11,9],0x1,0x0,1829⟩,
  ⟨[14,13,11,11,10],0x1,0x0,1830⟩,
  ⟨[14,13,11,11,11],0x1,0x0,1831⟩,
  ⟨[14,13,12,9,9],0x1,0x0,1832⟩,
  ⟨[14,13,12,10,8],0x1,0x0,1833⟩,
  ⟨[14,13,12,10,9],0x1,0x0,1834⟩,
  ⟨[14,13,12,10,10],0x1,0x0,1835⟩]
def gateData262 : Array RowGate := #[
  ⟨[14,13,12,11,7],0x1,0x0,1836⟩,
  ⟨[14,13,12,11,8],0x1,0x0,1837⟩,
  ⟨[14,13,12,11,9],0x1,0x0,1838⟩,
  ⟨[14,13,12,11,10],0x1,0x0,1839⟩,
  ⟨[14,13,12,11,11],0x1,0x0,1840⟩,
  ⟨[14,13,12,12,7],0x1,0x0,1841⟩,
  ⟨[14,13,12,12,8],0x1,0x0,1842⟩,
  ⟨[14,13,12,12,9],0x1,0x0,1843⟩,
  ⟨[14,13,12,12,10],0x1,0x0,1844⟩,
  ⟨[14,13,13,9,9],0x1,0x0,1847⟩,
  ⟨[14,13,13,10,8],0x1,0x0,1848⟩,
  ⟨[14,13,13,10,9],0x1,0x0,1849⟩,
  ⟨[14,13,13,10,10],0x1,0x0,1850⟩,
  ⟨[14,13,13,11,7],0x1,0x0,1851⟩,
  ⟨[14,13,13,11,8],0x1,0x0,1852⟩,
  ⟨[14,13,13,11,9],0x1,0x0,1853⟩]
def gateData263 : Array RowGate := #[
  ⟨[14,13,13,11,10],0x1,0x0,1854⟩,
  ⟨[14,13,13,12,7],0x1,0x0,1856⟩,
  ⟨[14,13,13,12,8],0x1,0x0,1857⟩,
  ⟨[14,13,13,12,9],0x1,0x0,1858⟩,
  ⟨[14,13,13,13,6],0x1,0x0,1862⟩,
  ⟨[14,13,13,13,7],0x1,0x0,1863⟩,
  ⟨[14,13,13,13,8],0x1,0x0,1864⟩,
  ⟨[14,14,9,9,9],0x1,0x0,1870⟩,
  ⟨[14,14,10,9,9],0x1,0x0,1871⟩,
  ⟨[14,14,10,10,8],0x1,0x0,1872⟩,
  ⟨[14,14,10,10,9],0x1,0x0,1873⟩,
  ⟨[14,14,10,10,10],0x1,0x0,1874⟩,
  ⟨[14,14,11,9,9],0x1,0x0,1875⟩,
  ⟨[14,14,11,10,8],0x1,0x0,1876⟩,
  ⟨[14,14,11,10,9],0x1,0x0,1877⟩,
  ⟨[14,14,11,10,10],0x1,0x0,1878⟩]
def gateData264 : Array RowGate := #[
  ⟨[14,14,11,11,7],0x1,0x0,1879⟩,
  ⟨[14,14,11,11,8],0x1,0x0,1880⟩,
  ⟨[14,14,11,11,9],0x1,0x0,1881⟩,
  ⟨[14,14,11,11,10],0x1,0x0,1882⟩,
  ⟨[14,14,11,11,11],0x1,0x0,1883⟩,
  ⟨[14,14,12,9,9],0x1,0x0,1884⟩,
  ⟨[14,14,12,10,8],0x1,0x0,1885⟩,
  ⟨[14,14,12,10,9],0x1,0x0,1886⟩,
  ⟨[14,14,12,10,10],0x1,0x0,1887⟩,
  ⟨[14,14,12,11,7],0x1,0x0,1888⟩,
  ⟨[14,14,12,11,8],0x1,0x0,1889⟩,
  ⟨[14,14,12,11,9],0x1,0x0,1890⟩,
  ⟨[14,14,12,11,10],0x1,0x0,1891⟩,
  ⟨[14,14,12,12,7],0x1,0x0,1893⟩,
  ⟨[14,14,12,12,8],0x1,0x0,1894⟩,
  ⟨[14,14,12,12,9],0x1,0x0,1895⟩]
def gateData265 : Array RowGate := #[
  ⟨[14,14,13,9,9],0x1,0x0,1899⟩,
  ⟨[14,14,13,10,8],0x1,0x0,1900⟩,
  ⟨[14,14,13,10,9],0x1,0x0,1901⟩,
  ⟨[14,14,13,10,10],0x1,0x0,1902⟩,
  ⟨[14,14,13,11,7],0x1,0x0,1903⟩,
  ⟨[14,14,13,11,8],0x1,0x0,1904⟩,
  ⟨[14,14,13,11,9],0x1,0x0,1905⟩,
  ⟨[14,14,13,12,7],0x1,0x0,1908⟩,
  ⟨[14,14,13,12,8],0x1,0x0,1909⟩,
  ⟨[14,14,13,13,6],0x1,0x0,1914⟩,
  ⟨[14,14,13,13,7],0x1,0x0,1915⟩,
  ⟨[14,14,14,9,9],0x1,0x0,1922⟩,
  ⟨[14,14,14,10,8],0x1,0x0,1923⟩,
  ⟨[14,14,14,10,9],0x1,0x0,1924⟩,
  ⟨[14,14,14,11,7],0x1,0x0,1926⟩,
  ⟨[14,14,14,11,8],0x1,0x0,1927⟩]
def gateData266 : Array RowGate := #[
  ⟨[14,14,14,12,7],0x1,0x0,1931⟩,
  ⟨[14,14,14,13,6],0x1,0x0,1937⟩,
  ⟨[15,9,9,9,9],0x1,0x0,1769⟩,
  ⟨[15,10,9,9,9],0x1,0x0,1770⟩,
  ⟨[15,10,10,9,9],0x1,0x0,1771⟩,
  ⟨[15,10,10,10,8],0x1,0x0,1772⟩,
  ⟨[15,10,10,10,9],0x1,0x0,1773⟩,
  ⟨[15,10,10,10,10],0x1,0x0,1774⟩,
  ⟨[15,11,9,9,9],0x1,0x0,1775⟩,
  ⟨[15,11,10,9,9],0x1,0x0,1776⟩,
  ⟨[15,11,10,10,8],0x1,0x0,1777⟩,
  ⟨[15,11,10,10,9],0x1,0x0,1778⟩,
  ⟨[15,11,10,10,10],0x1,0x0,1779⟩,
  ⟨[15,11,11,9,9],0x1,0x0,1780⟩,
  ⟨[15,11,11,10,8],0x1,0x0,1781⟩,
  ⟨[15,11,11,10,9],0x1,0x0,1782⟩]
def gateData267 : Array RowGate := #[
  ⟨[15,11,11,10,10],0x1,0x0,1783⟩,
  ⟨[15,11,11,11,7],0x1,0x0,1784⟩,
  ⟨[15,11,11,11,8],0x1,0x0,1785⟩,
  ⟨[15,11,11,11,9],0x1,0x0,1786⟩,
  ⟨[15,11,11,11,10],0x1,0x0,1787⟩,
  ⟨[15,11,11,11,11],0x1,0x0,1788⟩,
  ⟨[15,12,9,9,9],0x1,0x0,1789⟩,
  ⟨[15,12,10,9,9],0x1,0x0,1790⟩,
  ⟨[15,12,10,10,8],0x1,0x0,1791⟩,
  ⟨[15,12,10,10,9],0x1,0x0,1792⟩,
  ⟨[15,12,10,10,10],0x1,0x0,1793⟩,
  ⟨[15,12,11,9,9],0x1,0x0,1794⟩,
  ⟨[15,12,11,10,8],0x1,0x0,1795⟩,
  ⟨[15,12,11,10,9],0x1,0x0,1796⟩,
  ⟨[15,12,11,10,10],0x1,0x0,1797⟩,
  ⟨[15,12,11,11,7],0x1,0x0,1798⟩]
def gateData268 : Array RowGate := #[
  ⟨[15,12,11,11,8],0x1,0x0,1799⟩,
  ⟨[15,12,11,11,9],0x1,0x0,1800⟩,
  ⟨[15,12,11,11,10],0x1,0x0,1801⟩,
  ⟨[15,12,11,11,11],0x1,0x0,1802⟩,
  ⟨[15,12,12,9,9],0x1,0x0,1803⟩,
  ⟨[15,12,12,10,8],0x1,0x0,1804⟩,
  ⟨[15,12,12,10,9],0x1,0x0,1805⟩,
  ⟨[15,12,12,10,10],0x1,0x0,1806⟩,
  ⟨[15,12,12,11,7],0x1,0x0,1807⟩,
  ⟨[15,12,12,11,8],0x1,0x0,1808⟩,
  ⟨[15,12,12,11,9],0x1,0x0,1809⟩,
  ⟨[15,12,12,11,10],0x1,0x0,1810⟩,
  ⟨[15,12,12,12,7],0x1,0x0,1812⟩,
  ⟨[15,12,12,12,8],0x1,0x0,1813⟩,
  ⟨[15,12,12,12,9],0x1,0x0,1814⟩,
  ⟨[15,13,9,9,9],0x1,0x0,1818⟩]
def gateData269 : Array RowGate := #[
  ⟨[15,13,10,9,9],0x1,0x0,1819⟩,
  ⟨[15,13,10,10,8],0x1,0x0,1820⟩,
  ⟨[15,13,10,10,9],0x1,0x0,1821⟩,
  ⟨[15,13,10,10,10],0x1,0x0,1822⟩,
  ⟨[15,13,11,9,9],0x1,0x0,1823⟩,
  ⟨[15,13,11,10,8],0x1,0x0,1824⟩,
  ⟨[15,13,11,10,9],0x1,0x0,1825⟩,
  ⟨[15,13,11,10,10],0x1,0x0,1826⟩,
  ⟨[15,13,11,11,7],0x1,0x0,1827⟩,
  ⟨[15,13,11,11,8],0x1,0x0,1828⟩,
  ⟨[15,13,11,11,9],0x1,0x0,1829⟩,
  ⟨[15,13,11,11,10],0x1,0x0,1830⟩,
  ⟨[15,13,12,9,9],0x1,0x0,1832⟩,
  ⟨[15,13,12,10,8],0x1,0x0,1833⟩,
  ⟨[15,13,12,10,9],0x1,0x0,1834⟩,
  ⟨[15,13,12,10,10],0x1,0x0,1835⟩]
def gateData270 : Array RowGate := #[
  ⟨[15,13,12,11,7],0x1,0x0,1836⟩,
  ⟨[15,13,12,11,8],0x1,0x0,1837⟩,
  ⟨[15,13,12,11,9],0x1,0x0,1838⟩,
  ⟨[15,13,12,12,7],0x1,0x0,1841⟩,
  ⟨[15,13,12,12,8],0x1,0x0,1842⟩,
  ⟨[15,13,13,9,9],0x1,0x0,1847⟩,
  ⟨[15,13,13,10,8],0x1,0x0,1848⟩,
  ⟨[15,13,13,10,9],0x1,0x0,1849⟩,
  ⟨[15,13,13,11,7],0x1,0x0,1851⟩,
  ⟨[15,13,13,11,8],0x1,0x0,1852⟩,
  ⟨[15,13,13,12,7],0x1,0x0,1856⟩,
  ⟨[15,13,13,13,6],0x1,0x0,1862⟩,
  ⟨[15,14,9,9,9],0x1,0x0,1870⟩,
  ⟨[15,14,10,9,9],0x1,0x0,1871⟩,
  ⟨[15,14,10,10,8],0x1,0x0,1872⟩,
  ⟨[15,14,10,10,9],0x1,0x0,1873⟩]
def gateData271 : Array RowGate := #[
  ⟨[15,14,10,10,10],0x1,0x0,1874⟩,
  ⟨[15,14,11,9,9],0x1,0x0,1875⟩,
  ⟨[15,14,11,10,8],0x1,0x0,1876⟩,
  ⟨[15,14,11,10,9],0x1,0x0,1877⟩,
  ⟨[15,14,11,10,10],0x1,0x0,1878⟩,
  ⟨[15,14,11,11,7],0x1,0x0,1879⟩,
  ⟨[15,14,11,11,8],0x1,0x0,1880⟩,
  ⟨[15,14,11,11,9],0x1,0x0,1881⟩,
  ⟨[15,14,12,9,9],0x1,0x0,1884⟩,
  ⟨[15,14,12,10,8],0x1,0x0,1885⟩,
  ⟨[15,14,12,10,9],0x1,0x0,1886⟩,
  ⟨[15,14,12,11,7],0x1,0x0,1888⟩,
  ⟨[15,14,12,11,8],0x1,0x0,1889⟩,
  ⟨[15,14,12,12,7],0x1,0x0,1893⟩,
  ⟨[15,14,13,9,9],0x1,0x0,1899⟩,
  ⟨[15,14,13,10,8],0x1,0x0,1900⟩]
def gateData272 : Array RowGate := #[
  ⟨[15,14,13,11,7],0x1,0x0,1903⟩,
  ⟨[15,15,9,9,9],0x1,0x0,1954⟩,
  ⟨[15,15,10,9,9],0x1,0x0,1955⟩,
  ⟨[15,15,10,10,8],0x1,0x0,1956⟩,
  ⟨[15,15,10,10,9],0x1,0x0,1957⟩,
  ⟨[15,15,10,10,10],0x1,0x0,1958⟩,
  ⟨[15,15,11,9,9],0x1,0x0,1959⟩,
  ⟨[15,15,11,10,8],0x1,0x0,1960⟩,
  ⟨[15,15,11,10,9],0x1,0x0,1961⟩,
  ⟨[15,15,11,11,7],0x1,0x0,1963⟩,
  ⟨[15,15,11,11,8],0x1,0x0,1964⟩,
  ⟨[15,15,12,9,9],0x1,0x0,1968⟩,
  ⟨[15,15,12,10,8],0x1,0x0,1969⟩,
  ⟨[15,15,12,11,7],0x1,0x0,1972⟩,
  ⟨[15,15,15,15,15],0x1,0x0,2080⟩,
  ⟨[16,9,9,9,9],0x1,0x0,1769⟩]
def gateData273 : Array RowGate := #[
  ⟨[16,10,9,9,9],0x1,0x0,1770⟩,
  ⟨[16,10,10,9,9],0x1,0x0,1771⟩,
  ⟨[16,10,10,10,8],0x1,0x0,1772⟩,
  ⟨[16,10,10,10,9],0x1,0x0,1773⟩,
  ⟨[16,10,10,10,10],0x1,0x0,1774⟩,
  ⟨[16,11,9,9,9],0x1,0x0,1775⟩,
  ⟨[16,11,10,9,9],0x1,0x0,1776⟩,
  ⟨[16,11,10,10,8],0x1,0x0,1777⟩,
  ⟨[16,11,10,10,9],0x1,0x0,1778⟩,
  ⟨[16,11,10,10,10],0x1,0x0,1779⟩,
  ⟨[16,11,11,9,9],0x1,0x0,1780⟩,
  ⟨[16,11,11,10,8],0x1,0x0,1781⟩,
  ⟨[16,11,11,10,9],0x1,0x0,1782⟩,
  ⟨[16,11,11,10,10],0x1,0x0,1783⟩,
  ⟨[16,11,11,11,7],0x1,0x0,1784⟩,
  ⟨[16,11,11,11,8],0x1,0x0,1785⟩]
def gateData274 : Array RowGate := #[
  ⟨[16,11,11,11,9],0x1,0x0,1786⟩,
  ⟨[16,11,11,11,10],0x1,0x0,1787⟩,
  ⟨[16,12,9,9,9],0x1,0x0,1789⟩,
  ⟨[16,12,10,9,9],0x1,0x0,1790⟩,
  ⟨[16,12,10,10,8],0x1,0x0,1791⟩,
  ⟨[16,12,10,10,9],0x1,0x0,1792⟩,
  ⟨[16,12,10,10,10],0x1,0x0,1793⟩,
  ⟨[16,12,11,9,9],0x1,0x0,1794⟩,
  ⟨[16,12,11,10,8],0x1,0x0,1795⟩,
  ⟨[16,12,11,10,9],0x1,0x0,1796⟩,
  ⟨[16,12,11,10,10],0x1,0x0,1797⟩,
  ⟨[16,12,11,11,7],0x1,0x0,1798⟩,
  ⟨[16,12,11,11,8],0x1,0x0,1799⟩,
  ⟨[16,12,11,11,9],0x1,0x0,1800⟩,
  ⟨[16,12,12,9,9],0x1,0x0,1803⟩,
  ⟨[16,12,12,10,8],0x1,0x0,1804⟩]
def gateData275 : Array RowGate := #[
  ⟨[16,12,12,10,9],0x1,0x0,1805⟩,
  ⟨[16,12,12,11,7],0x1,0x0,1807⟩,
  ⟨[16,12,12,11,8],0x1,0x0,1808⟩,
  ⟨[16,12,12,12,7],0x1,0x0,1812⟩,
  ⟨[16,13,9,9,9],0x1,0x0,1818⟩,
  ⟨[16,13,10,9,9],0x1,0x0,1819⟩,
  ⟨[16,13,10,10,8],0x1,0x0,1820⟩,
  ⟨[16,13,10,10,9],0x1,0x0,1821⟩,
  ⟨[16,13,10,10,10],0x1,0x0,1822⟩,
  ⟨[16,13,11,9,9],0x1,0x0,1823⟩,
  ⟨[16,13,11,10,8],0x1,0x0,1824⟩,
  ⟨[16,13,11,10,9],0x1,0x0,1825⟩,
  ⟨[16,13,11,11,7],0x1,0x0,1827⟩,
  ⟨[16,13,11,11,8],0x1,0x0,1828⟩,
  ⟨[16,13,12,9,9],0x1,0x0,1832⟩,
  ⟨[16,13,12,10,8],0x1,0x0,1833⟩]
def gateData276 : Array RowGate := #[
  ⟨[16,13,12,11,7],0x1,0x0,1836⟩,
  ⟨[16,14,9,9,9],0x1,0x0,1870⟩,
  ⟨[16,14,10,9,9],0x1,0x0,1871⟩,
  ⟨[16,14,10,10,8],0x1,0x0,1872⟩,
  ⟨[16,14,10,10,9],0x1,0x0,1873⟩,
  ⟨[16,14,11,9,9],0x1,0x0,1875⟩,
  ⟨[16,14,11,10,8],0x1,0x0,1876⟩,
  ⟨[16,14,11,11,7],0x1,0x0,1879⟩,
  ⟨[16,15,9,9,9],0x1,0x0,1954⟩,
  ⟨[16,15,10,9,9],0x1,0x0,1955⟩,
  ⟨[16,15,10,10,8],0x1,0x0,1956⟩,
  ⟨[16,15,15,15,14],0x1,0x0,2079⟩,
  ⟨[16,16,9,9,9],0x1,0x0,2081⟩,
  ⟨[16,16,15,14,14],0x1,0x0,2196⟩,
  ⟨[16,16,15,15,13],0x1,0x0,2205⟩,
  ⟨[16,16,16,14,13],0x1,0x0,2236⟩]
def gateData277 : Array RowGate := #[
  ⟨[16,16,16,15,12],0x1,0x0,2244⟩,
  ⟨[16,16,16,16,11],0x1,0x0,2251⟩,
  ⟨[17,9,9,9,9],0x1,0x0,1769⟩,
  ⟨[17,10,9,9,9],0x1,0x0,1770⟩,
  ⟨[17,10,10,9,9],0x1,0x0,1771⟩,
  ⟨[17,10,10,10,8],0x1,0x0,1772⟩,
  ⟨[17,10,10,10,9],0x1,0x0,1773⟩,
  ⟨[17,10,10,10,10],0x1,0x0,1774⟩,
  ⟨[17,11,9,9,9],0x1,0x0,1775⟩,
  ⟨[17,11,10,9,9],0x1,0x0,1776⟩,
  ⟨[17,11,10,10,8],0x1,0x0,1777⟩,
  ⟨[17,11,10,10,9],0x1,0x0,1778⟩,
  ⟨[17,11,10,10,10],0x1,0x0,1779⟩,
  ⟨[17,11,11,9,9],0x1,0x0,1780⟩,
  ⟨[17,11,11,10,8],0x1,0x0,1781⟩,
  ⟨[17,11,11,10,9],0x1,0x0,1782⟩]
def gateData278 : Array RowGate := #[
  ⟨[17,11,11,11,7],0x1,0x0,1784⟩,
  ⟨[17,11,11,11,8],0x1,0x0,1785⟩,
  ⟨[17,12,9,9,9],0x1,0x0,1789⟩,
  ⟨[17,12,10,9,9],0x1,0x0,1790⟩,
  ⟨[17,12,10,10,8],0x1,0x0,1791⟩,
  ⟨[17,12,10,10,9],0x1,0x0,1792⟩,
  ⟨[17,12,11,9,9],0x1,0x0,1794⟩,
  ⟨[17,12,11,10,8],0x1,0x0,1795⟩,
  ⟨[17,12,11,11,7],0x1,0x0,1798⟩,
  ⟨[17,13,9,9,9],0x1,0x0,1818⟩,
  ⟨[17,13,10,9,9],0x1,0x0,1819⟩,
  ⟨[17,13,10,10,8],0x1,0x0,1820⟩,
  ⟨[17,14,9,9,9],0x1,0x0,1870⟩,
  ⟨[17,15,15,14,14],0x1,0x0,2069⟩,
  ⟨[17,15,15,15,13],0x1,0x0,2078⟩,
  ⟨[17,16,14,14,14],0x1,0x0,2164⟩]
def gateData279 : Array RowGate := #[
  ⟨[17,16,15,14,13],0x1,0x0,2195⟩,
  ⟨[17,16,15,15,12],0x1,0x0,2204⟩,
  ⟨[17,16,16,13,13],0x1,0x0,2228⟩,
  ⟨[17,16,16,14,12],0x1,0x0,2235⟩,
  ⟨[17,16,16,15,11],0x1,0x0,2243⟩,
  ⟨[17,16,16,16,10],0x1,0x0,2250⟩,
  ⟨[17,17,14,14,13],0x1,0x0,2334⟩,
  ⟨[17,17,15,13,13],0x1,0x0,2357⟩,
  ⟨[17,17,15,14,12],0x1,0x0,2364⟩,
  ⟨[17,17,15,15,11],0x1,0x0,2371⟩,
  ⟨[17,17,16,13,12],0x1,0x0,2393⟩,
  ⟨[17,17,16,14,11],0x1,0x0,2399⟩,
  ⟨[17,17,16,15,10],0x1,0x0,2405⟩,
  ⟨[17,17,16,16,9],0x1,0x0,2410⟩,
  ⟨[17,17,17,12,12],0x1,0x0,2425⟩,
  ⟨[17,17,17,13,11],0x1,0x0,2431⟩]
def gateData280 : Array RowGate := #[
  ⟨[17,17,17,14,10],0x1,0x0,2436⟩,
  ⟨[17,17,17,15,9],0x1,0x0,2441⟩,
  ⟨[17,17,17,16,8],0x1,0x0,2445⟩,
  ⟨[17,17,17,17,7],0x1,0x0,2448⟩,
  ⟨[18,9,9,9,9],0x1,0x0,1769⟩,
  ⟨[18,10,9,9,9],0x1,0x0,1770⟩,
  ⟨[18,10,10,9,9],0x1,0x0,1771⟩,
  ⟨[18,10,10,10,8],0x1,0x0,1772⟩,
  ⟨[18,10,10,10,9],0x1,0x0,1773⟩,
  ⟨[18,11,9,9,9],0x1,0x0,1775⟩,
  ⟨[18,11,10,9,9],0x1,0x0,1776⟩,
  ⟨[18,11,10,10,8],0x1,0x0,1777⟩,
  ⟨[18,12,9,9,9],0x1,0x0,1789⟩,
  ⟨[18,15,14,14,14],0x1,0x0,2037⟩,
  ⟨[18,15,15,14,13],0x1,0x0,2068⟩,
  ⟨[18,15,15,15,12],0x1,0x0,2077⟩]
def gateData281 : Array RowGate := #[
  ⟨[18,16,14,14,13],0x1,0x0,2163⟩,
  ⟨[18,16,15,13,13],0x1,0x0,2187⟩,
  ⟨[18,16,15,14,12],0x1,0x0,2194⟩,
  ⟨[18,16,15,15,11],0x1,0x0,2203⟩,
  ⟨[18,16,16,13,12],0x1,0x0,2227⟩,
  ⟨[18,16,16,14,11],0x1,0x0,2234⟩,
  ⟨[18,16,16,15,10],0x1,0x0,2242⟩,
  ⟨[18,16,16,16,9],0x1,0x0,2249⟩,
  ⟨[18,17,14,13,13],0x1,0x0,2326⟩,
  ⟨[18,17,14,14,12],0x1,0x0,2333⟩,
  ⟨[18,17,15,13,12],0x1,0x0,2356⟩,
  ⟨[18,17,15,14,11],0x1,0x0,2363⟩,
  ⟨[18,17,15,15,10],0x1,0x0,2370⟩,
  ⟨[18,17,16,12,12],0x1,0x0,2386⟩,
  ⟨[18,17,16,13,11],0x1,0x0,2392⟩,
  ⟨[18,17,16,14,10],0x1,0x0,2398⟩]
def gateData282 : Array RowGate := #[
  ⟨[18,17,16,15,9],0x1,0x0,2404⟩,
  ⟨[18,17,16,16,8],0x1,0x0,2409⟩,
  ⟨[18,17,17,12,11],0x1,0x0,2424⟩,
  ⟨[18,17,17,13,10],0x1,0x0,2430⟩,
  ⟨[18,17,17,14,9],0x1,0x0,2435⟩,
  ⟨[18,17,17,15,8],0x1,0x0,2440⟩,
  ⟨[18,17,17,16,7],0x1,0x0,2444⟩,
  ⟨[18,17,17,17,6],0x1,0x0,2447⟩,
  ⟨[18,18,13,13,13],0x1,0x0,2500⟩,
  ⟨[18,18,14,13,12],0x1,0x0,2522⟩,
  ⟨[18,18,14,14,11],0x1,0x0,2528⟩,
  ⟨[18,18,15,12,12],0x1,0x0,2543⟩,
  ⟨[18,18,15,13,11],0x1,0x0,2549⟩,
  ⟨[18,18,15,14,10],0x1,0x0,2554⟩,
  ⟨[18,18,15,15,9],0x1,0x0,2559⟩,
  ⟨[18,18,16,12,11],0x1,0x0,2573⟩]
def gateData283 : Array RowGate := #[
  ⟨[18,18,16,13,10],0x1,0x0,2578⟩,
  ⟨[18,18,16,14,9],0x1,0x0,2582⟩,
  ⟨[18,18,16,15,8],0x1,0x0,2586⟩,
  ⟨[18,18,16,16,7],0x1,0x0,2589⟩,
  ⟨[18,18,17,11,11],0x1,0x0,2598⟩,
  ⟨[18,18,17,12,10],0x1,0x0,2602⟩,
  ⟨[18,18,17,13,9],0x1,0x0,2606⟩,
  ⟨[18,18,17,14,8],0x1,0x0,2609⟩,
  ⟨[18,18,17,15,7],0x1,0x0,2612⟩,
  ⟨[18,18,17,16,6],0x1,0x0,2614⟩,
  ⟨[18,18,17,17,5],0x1,0x0,2615⟩,
  ⟨[18,18,18,11,10],0x1,0x0,2623⟩,
  ⟨[18,18,18,12,9],0x1,0x0,2626⟩,
  ⟨[18,18,18,13,8],0x1,0x0,2629⟩,
  ⟨[18,18,18,14,7],0x1,0x0,2631⟩,
  ⟨[18,18,18,15,6],0x1,0x0,2633⟩]
def gateData284 : Array RowGate := #[
  ⟨[18,18,18,16,5],0x1,0x0,2634⟩,
  ⟨[19,9,9,9,9],0x1,0x0,1769⟩,
  ⟨[19,10,9,9,9],0x1,0x0,1770⟩,
  ⟨[19,14,14,14,14],0x1,0x0,1953⟩,
  ⟨[19,15,14,14,13],0x1,0x0,2036⟩,
  ⟨[19,15,15,13,13],0x1,0x0,2060⟩,
  ⟨[19,15,15,14,12],0x1,0x0,2067⟩,
  ⟨[19,15,15,15,11],0x1,0x0,2076⟩,
  ⟨[19,16,14,13,13],0x1,0x0,2155⟩,
  ⟨[19,16,14,14,12],0x1,0x0,2162⟩,
  ⟨[19,16,15,13,12],0x1,0x0,2186⟩,
  ⟨[19,16,15,14,11],0x1,0x0,2193⟩,
  ⟨[19,16,15,15,10],0x1,0x0,2202⟩,
  ⟨[19,16,16,12,12],0x1,0x0,2220⟩,
  ⟨[19,16,16,13,11],0x1,0x0,2226⟩,
  ⟨[19,16,16,14,10],0x1,0x0,2233⟩]
def gateData285 : Array RowGate := #[
  ⟨[19,16,16,15,9],0x1,0x0,2241⟩,
  ⟨[19,16,16,16,8],0x1,0x0,2248⟩,
  ⟨[19,17,13,13,13],0x1,0x0,2303⟩,
  ⟨[19,17,14,13,12],0x1,0x0,2325⟩,
  ⟨[19,17,14,14,11],0x1,0x0,2332⟩,
  ⟨[19,17,15,12,12],0x1,0x0,2349⟩,
  ⟨[19,17,15,13,11],0x1,0x0,2355⟩,
  ⟨[19,17,15,14,10],0x1,0x0,2362⟩,
  ⟨[19,17,15,15,9],0x1,0x0,2369⟩,
  ⟨[19,17,16,12,11],0x1,0x0,2385⟩,
  ⟨[19,17,16,13,10],0x1,0x0,2391⟩,
  ⟨[19,17,16,14,9],0x1,0x0,2397⟩,
  ⟨[19,17,16,15,8],0x1,0x0,2403⟩,
  ⟨[19,17,16,16,7],0x1,0x0,2408⟩,
  ⟨[19,17,17,11,11],0x1,0x0,2419⟩,
  ⟨[19,17,17,12,10],0x1,0x0,2423⟩]
def gateData286 : Array RowGate := #[
  ⟨[19,17,17,13,9],0x1,0x0,2429⟩,
  ⟨[19,17,17,14,8],0x1,0x0,2434⟩,
  ⟨[19,17,17,15,7],0x1,0x0,2439⟩,
  ⟨[19,17,17,16,6],0x1,0x0,2443⟩,
  ⟨[19,17,17,17,5],0x1,0x0,2446⟩,
  ⟨[19,18,13,13,12],0x1,0x0,2499⟩,
  ⟨[19,18,14,12,12],0x1,0x0,2515⟩,
  ⟨[19,18,14,13,11],0x1,0x0,2521⟩,
  ⟨[19,18,14,14,10],0x1,0x0,2527⟩,
  ⟨[19,18,15,12,11],0x1,0x0,2542⟩,
  ⟨[19,18,15,13,10],0x1,0x0,2548⟩,
  ⟨[19,18,15,14,9],0x1,0x0,2553⟩,
  ⟨[19,18,15,15,8],0x1,0x0,2558⟩,
  ⟨[19,18,16,11,11],0x1,0x0,2568⟩,
  ⟨[19,18,16,12,10],0x1,0x0,2572⟩,
  ⟨[19,18,16,13,9],0x1,0x0,2577⟩]
def gateData287 : Array RowGate := #[
  ⟨[19,18,16,14,8],0x1,0x0,2581⟩,
  ⟨[19,18,16,15,7],0x1,0x0,2585⟩,
  ⟨[19,18,16,16,6],0x1,0x0,2588⟩,
  ⟨[19,18,17,11,10],0x1,0x0,2597⟩,
  ⟨[19,18,17,12,9],0x1,0x0,2601⟩,
  ⟨[19,18,17,13,8],0x1,0x0,2605⟩,
  ⟨[19,18,17,14,7],0x1,0x0,2608⟩,
  ⟨[19,18,17,15,6],0x1,0x0,2611⟩,
  ⟨[19,18,17,16,5],0x1,0x0,2613⟩,
  ⟨[19,18,18,10,10],0x1,0x0,2619⟩,
  ⟨[19,18,18,11,9],0x1,0x0,2622⟩,
  ⟨[19,18,18,12,8],0x1,0x0,2625⟩,
  ⟨[19,18,18,13,7],0x1,0x0,2628⟩,
  ⟨[19,18,18,14,6],0x1,0x0,2630⟩,
  ⟨[19,18,18,15,5],0x1,0x0,2632⟩,
  ⟨[19,19,13,12,12],0x1,0x0,2678⟩]
def gateData288 : Array RowGate := #[
  ⟨[19,19,13,13,11],0x1,0x0,2684⟩,
  ⟨[19,19,14,12,11],0x1,0x0,2698⟩,
  ⟨[19,19,14,13,10],0x1,0x0,2703⟩,
  ⟨[19,19,14,14,9],0x1,0x0,2707⟩,
  ⟨[19,19,15,11,11],0x1,0x0,2716⟩,
  ⟨[19,19,15,12,10],0x1,0x0,2720⟩,
  ⟨[19,19,15,13,9],0x1,0x0,2724⟩,
  ⟨[19,19,15,14,8],0x1,0x0,2727⟩,
  ⟨[19,19,15,15,7],0x1,0x0,2730⟩,
  ⟨[19,19,16,11,10],0x1,0x0,2738⟩,
  ⟨[19,19,16,12,9],0x1,0x0,2741⟩,
  ⟨[19,19,16,13,8],0x1,0x0,2744⟩,
  ⟨[19,19,16,14,7],0x1,0x0,2746⟩,
  ⟨[19,19,16,15,6],0x1,0x0,2748⟩,
  ⟨[19,19,16,16,5],0x1,0x0,2749⟩,
  ⟨[19,19,17,10,10],0x1,0x0,2753⟩]
def gateData289 : Array RowGate := #[
  ⟨[19,19,17,11,9],0x1,0x0,2756⟩,
  ⟨[19,19,17,12,8],0x1,0x0,2758⟩,
  ⟨[19,19,17,13,7],0x1,0x0,2760⟩,
  ⟨[19,19,17,14,6],0x1,0x0,2761⟩,
  ⟨[19,19,17,15,5],0x1,0x0,2762⟩,
  ⟨[19,19,18,10,9],0x1,0x0,2765⟩,
  ⟨[19,19,18,11,8],0x1,0x0,2767⟩,
  ⟨[19,19,18,12,7],0x1,0x0,2768⟩,
  ⟨[19,19,18,13,6],0x1,0x0,2769⟩,
  ⟨[19,19,19,9,9],0x1,0x0,2770⟩,
  ⟨[19,19,19,10,8],0x1,0x0,2771⟩,
  ⟨[19,19,19,11,7],0x1,0x0,2772⟩,
  ⟨[20,14,14,14,13],0x1,0x0,1952⟩,
  ⟨[20,15,14,13,13],0x1,0x0,2028⟩,
  ⟨[20,15,14,14,12],0x1,0x0,2035⟩,
  ⟨[20,15,15,13,12],0x1,0x0,2059⟩]
def gateData290 : Array RowGate := #[
  ⟨[20,15,15,14,11],0x1,0x0,2066⟩,
  ⟨[20,15,15,15,10],0x1,0x0,2075⟩,
  ⟨[20,16,13,13,13],0x1,0x0,2132⟩,
  ⟨[20,16,14,13,12],0x1,0x0,2154⟩,
  ⟨[20,16,14,14,11],0x1,0x0,2161⟩,
  ⟨[20,16,15,12,12],0x1,0x0,2179⟩,
  ⟨[20,16,15,13,11],0x1,0x0,2185⟩,
  ⟨[20,16,15,14,10],0x1,0x0,2192⟩,
  ⟨[20,16,15,15,9],0x1,0x0,2201⟩,
  ⟨[20,16,16,12,11],0x1,0x0,2219⟩,
  ⟨[20,16,16,13,10],0x1,0x0,2225⟩,
  ⟨[20,16,16,14,9],0x1,0x0,2232⟩,
  ⟨[20,16,16,15,8],0x1,0x0,2240⟩,
  ⟨[20,16,16,16,7],0x1,0x0,2247⟩,
  ⟨[20,17,13,13,12],0x1,0x0,2302⟩,
  ⟨[20,17,14,12,12],0x1,0x0,2318⟩]
def gateData291 : Array RowGate := #[
  ⟨[20,17,14,13,11],0x1,0x0,2324⟩,
  ⟨[20,17,14,14,10],0x1,0x0,2331⟩,
  ⟨[20,17,15,12,11],0x1,0x0,2348⟩,
  ⟨[20,17,15,13,10],0x1,0x0,2354⟩,
  ⟨[20,17,15,14,9],0x1,0x0,2361⟩,
  ⟨[20,17,15,15,8],0x1,0x0,2368⟩,
  ⟨[20,17,16,11,11],0x1,0x0,2380⟩,
  ⟨[20,17,16,12,10],0x1,0x0,2384⟩,
  ⟨[20,17,16,13,9],0x1,0x0,2390⟩,
  ⟨[20,17,16,14,8],0x1,0x0,2396⟩,
  ⟨[20,17,16,15,7],0x1,0x0,2402⟩,
  ⟨[20,17,16,16,6],0x1,0x0,2407⟩,
  ⟨[20,17,17,11,10],0x1,0x0,2418⟩,
  ⟨[20,17,17,12,9],0x1,0x0,2422⟩,
  ⟨[20,17,17,13,8],0x1,0x0,2428⟩,
  ⟨[20,17,17,14,7],0x1,0x0,2433⟩]
def gateData292 : Array RowGate := #[
  ⟨[20,17,17,15,6],0x1,0x0,2438⟩,
  ⟨[20,17,17,16,5],0x1,0x0,2442⟩,
  ⟨[20,18,13,12,12],0x1,0x0,2492⟩,
  ⟨[20,18,13,13,11],0x1,0x0,2498⟩,
  ⟨[20,18,14,12,11],0x1,0x0,2514⟩,
  ⟨[20,18,14,13,10],0x1,0x0,2520⟩,
  ⟨[20,18,14,14,9],0x1,0x0,2526⟩,
  ⟨[20,18,15,11,11],0x1,0x0,2537⟩,
  ⟨[20,18,15,12,10],0x1,0x0,2541⟩,
  ⟨[20,18,15,13,9],0x1,0x0,2547⟩,
  ⟨[20,18,15,14,8],0x1,0x0,2552⟩,
  ⟨[20,18,15,15,7],0x1,0x0,2557⟩,
  ⟨[20,18,16,11,10],0x1,0x0,2567⟩,
  ⟨[20,18,16,12,9],0x1,0x0,2571⟩,
  ⟨[20,18,16,13,8],0x1,0x0,2576⟩,
  ⟨[20,18,16,14,7],0x1,0x0,2580⟩]
def gateData293 : Array RowGate := #[
  ⟨[20,18,16,15,6],0x1,0x0,2584⟩,
  ⟨[20,18,16,16,5],0x1,0x0,2587⟩,
  ⟨[20,18,17,10,10],0x1,0x0,2593⟩,
  ⟨[20,18,17,11,9],0x1,0x0,2596⟩,
  ⟨[20,18,17,12,8],0x1,0x0,2600⟩,
  ⟨[20,18,17,13,7],0x1,0x0,2604⟩,
  ⟨[20,18,17,14,6],0x1,0x0,2607⟩,
  ⟨[20,18,17,15,5],0x1,0x0,2610⟩,
  ⟨[20,18,18,10,9],0x1,0x0,2618⟩,
  ⟨[20,18,18,11,8],0x1,0x0,2621⟩,
  ⟨[20,18,18,12,7],0x1,0x0,2624⟩,
  ⟨[20,18,18,13,6],0x1,0x0,2627⟩,
  ⟨[20,19,12,12,12],0x1,0x0,2663⟩,
  ⟨[20,19,13,12,11],0x1,0x0,2677⟩,
  ⟨[20,19,13,13,10],0x1,0x0,2683⟩,
  ⟨[20,19,14,11,11],0x1,0x0,2693⟩]
def gateData294 : Array RowGate := #[
  ⟨[20,19,14,12,10],0x1,0x0,2697⟩,
  ⟨[20,19,14,13,9],0x1,0x0,2702⟩,
  ⟨[20,19,14,14,8],0x1,0x0,2706⟩,
  ⟨[20,19,15,11,10],0x1,0x0,2715⟩,
  ⟨[20,19,15,12,9],0x1,0x0,2719⟩,
  ⟨[20,19,15,13,8],0x1,0x0,2723⟩,
  ⟨[20,19,15,14,7],0x1,0x0,2726⟩,
  ⟨[20,19,15,15,6],0x1,0x0,2729⟩,
  ⟨[20,19,16,10,10],0x1,0x0,2734⟩,
  ⟨[20,19,16,11,9],0x1,0x0,2737⟩,
  ⟨[20,19,16,12,8],0x1,0x0,2740⟩,
  ⟨[20,19,16,13,7],0x1,0x0,2743⟩,
  ⟨[20,19,16,14,6],0x1,0x0,2745⟩,
  ⟨[20,19,16,15,5],0x1,0x0,2747⟩,
  ⟨[20,19,17,10,9],0x1,0x0,2752⟩,
  ⟨[20,19,17,11,8],0x1,0x0,2755⟩]
def gateData295 : Array RowGate := #[
  ⟨[20,19,17,12,7],0x1,0x0,2757⟩,
  ⟨[20,19,17,13,6],0x1,0x0,2759⟩,
  ⟨[20,19,18,9,9],0x1,0x0,2763⟩,
  ⟨[20,19,18,10,8],0x1,0x0,2764⟩,
  ⟨[20,19,18,11,7],0x1,0x0,2766⟩,
  ⟨[20,20,12,12,11],0x1,0x0,2801⟩,
  ⟨[20,20,13,11,11],0x1,0x0,2810⟩,
  ⟨[20,20,13,12,10],0x1,0x0,2814⟩,
  ⟨[20,20,13,13,9],0x1,0x0,2818⟩,
  ⟨[20,20,14,11,10],0x1,0x0,2826⟩,
  ⟨[20,20,14,12,9],0x1,0x0,2829⟩,
  ⟨[20,20,14,13,8],0x1,0x0,2832⟩,
  ⟨[20,20,14,14,7],0x1,0x0,2834⟩,
  ⟨[20,20,15,10,10],0x1,0x0,2838⟩,
  ⟨[20,20,15,11,9],0x1,0x0,2841⟩,
  ⟨[20,20,15,12,8],0x1,0x0,2843⟩]
def gateData296 : Array RowGate := #[
  ⟨[20,20,15,13,7],0x1,0x0,2845⟩,
  ⟨[20,20,15,14,6],0x1,0x0,2846⟩,
  ⟨[20,20,15,15,5],0x1,0x0,2847⟩,
  ⟨[20,20,16,10,9],0x1,0x0,2850⟩,
  ⟨[20,20,16,11,8],0x1,0x0,2852⟩,
  ⟨[20,20,16,12,7],0x1,0x0,2853⟩,
  ⟨[20,20,16,13,6],0x1,0x0,2854⟩,
  ⟨[20,20,17,9,9],0x1,0x0,2855⟩,
  ⟨[20,20,17,10,8],0x1,0x0,2856⟩,
  ⟨[20,20,17,11,7],0x1,0x0,2857⟩,
  ⟨[21,14,14,13,13],0x1,0x0,1944⟩,
  ⟨[21,14,14,14,12],0x1,0x0,1951⟩,
  ⟨[21,15,13,13,13],0x1,0x0,2005⟩,
  ⟨[21,15,14,13,12],0x1,0x0,2027⟩,
  ⟨[21,15,14,14,11],0x1,0x0,2034⟩,
  ⟨[21,15,15,12,12],0x1,0x0,2052⟩]
def gateData297 : Array RowGate := #[
  ⟨[21,15,15,13,11],0x1,0x0,2058⟩,
  ⟨[21,15,15,14,10],0x1,0x0,2065⟩,
  ⟨[21,15,15,15,9],0x1,0x0,2074⟩,
  ⟨[21,16,13,13,12],0x1,0x0,2131⟩,
  ⟨[21,16,14,12,12],0x1,0x0,2147⟩,
  ⟨[21,16,14,13,11],0x1,0x0,2153⟩,
  ⟨[21,16,14,14,10],0x1,0x0,2160⟩,
  ⟨[21,16,15,12,11],0x1,0x0,2178⟩,
  ⟨[21,16,15,13,10],0x1,0x0,2184⟩,
  ⟨[21,16,15,14,9],0x1,0x0,2191⟩,
  ⟨[21,16,15,15,8],0x1,0x0,2200⟩,
  ⟨[21,16,16,11,11],0x1,0x0,2214⟩,
  ⟨[21,16,16,12,10],0x1,0x0,2218⟩,
  ⟨[21,16,16,13,9],0x1,0x0,2224⟩,
  ⟨[21,16,16,14,8],0x1,0x0,2231⟩,
  ⟨[21,16,16,15,7],0x1,0x0,2239⟩]
def gateData298 : Array RowGate := #[
  ⟨[21,16,16,16,6],0x1,0x0,2246⟩,
  ⟨[21,17,13,12,12],0x1,0x0,2295⟩,
  ⟨[21,17,13,13,11],0x1,0x0,2301⟩,
  ⟨[21,17,14,12,11],0x1,0x0,2317⟩,
  ⟨[21,17,14,13,10],0x1,0x0,2323⟩,
  ⟨[21,17,14,14,9],0x1,0x0,2330⟩,
  ⟨[21,17,15,11,11],0x1,0x0,2343⟩,
  ⟨[21,17,15,12,10],0x1,0x0,2347⟩,
  ⟨[21,17,15,13,9],0x1,0x0,2353⟩,
  ⟨[21,17,15,14,8],0x1,0x0,2360⟩,
  ⟨[21,17,15,15,7],0x1,0x0,2367⟩,
  ⟨[21,17,16,11,10],0x1,0x0,2379⟩,
  ⟨[21,17,16,12,9],0x1,0x0,2383⟩,
  ⟨[21,17,16,13,8],0x1,0x0,2389⟩,
  ⟨[21,17,16,14,7],0x1,0x0,2395⟩,
  ⟨[21,17,16,15,6],0x1,0x0,2401⟩]
def gateData299 : Array RowGate := #[
  ⟨[21,17,16,16,5],0x1,0x0,2406⟩,
  ⟨[21,17,17,10,10],0x1,0x0,2414⟩,
  ⟨[21,17,17,11,9],0x1,0x0,2417⟩,
  ⟨[21,17,17,12,8],0x1,0x0,2421⟩,
  ⟨[21,17,17,13,7],0x1,0x0,2427⟩,
  ⟨[21,17,17,14,6],0x1,0x0,2432⟩,
  ⟨[21,17,17,15,5],0x1,0x0,2437⟩,
  ⟨[21,18,12,12,12],0x1,0x0,2477⟩,
  ⟨[21,18,13,12,11],0x1,0x0,2491⟩,
  ⟨[21,18,13,13,10],0x1,0x0,2497⟩,
  ⟨[21,18,14,11,11],0x1,0x0,2509⟩,
  ⟨[21,18,14,12,10],0x1,0x0,2513⟩,
  ⟨[21,18,14,13,9],0x1,0x0,2519⟩,
  ⟨[21,18,14,14,8],0x1,0x0,2525⟩,
  ⟨[21,18,15,11,10],0x1,0x0,2536⟩,
  ⟨[21,18,15,12,9],0x1,0x0,2540⟩]
def gateData300 : Array RowGate := #[
  ⟨[21,18,15,13,8],0x1,0x0,2546⟩,
  ⟨[21,18,15,14,7],0x1,0x0,2551⟩,
  ⟨[21,18,15,15,6],0x1,0x0,2556⟩,
  ⟨[21,18,16,10,10],0x1,0x0,2563⟩,
  ⟨[21,18,16,11,9],0x1,0x0,2566⟩,
  ⟨[21,18,16,12,8],0x1,0x0,2570⟩,
  ⟨[21,18,16,13,7],0x1,0x0,2575⟩,
  ⟨[21,18,16,14,6],0x1,0x0,2579⟩,
  ⟨[21,18,16,15,5],0x1,0x0,2583⟩,
  ⟨[21,18,17,10,9],0x1,0x0,2592⟩,
  ⟨[21,18,17,11,8],0x1,0x0,2595⟩,
  ⟨[21,18,17,12,7],0x1,0x0,2599⟩,
  ⟨[21,18,17,13,6],0x1,0x0,2603⟩,
  ⟨[21,18,18,9,9],0x1,0x0,2616⟩,
  ⟨[21,18,18,10,8],0x1,0x0,2617⟩,
  ⟨[21,18,18,11,7],0x1,0x0,2620⟩]
def gateData301 : Array RowGate := #[
  ⟨[21,19,12,12,11],0x1,0x0,2662⟩,
  ⟨[21,19,13,11,11],0x1,0x0,2672⟩,
  ⟨[21,19,13,12,10],0x1,0x0,2676⟩,
  ⟨[21,19,13,13,9],0x1,0x0,2682⟩,
  ⟨[21,19,14,11,10],0x1,0x0,2692⟩,
  ⟨[21,19,14,12,9],0x1,0x0,2696⟩,
  ⟨[21,19,14,13,8],0x1,0x0,2701⟩,
  ⟨[21,19,14,14,7],0x1,0x0,2705⟩,
  ⟨[21,19,15,10,10],0x1,0x0,2711⟩,
  ⟨[21,19,15,11,9],0x1,0x0,2714⟩,
  ⟨[21,19,15,12,8],0x1,0x0,2718⟩,
  ⟨[21,19,15,13,7],0x1,0x0,2722⟩,
  ⟨[21,19,15,14,6],0x1,0x0,2725⟩,
  ⟨[21,19,15,15,5],0x1,0x0,2728⟩,
  ⟨[21,19,16,10,9],0x1,0x0,2733⟩,
  ⟨[21,19,16,11,8],0x1,0x0,2736⟩]
def gateData302 : Array RowGate := #[
  ⟨[21,19,16,12,7],0x1,0x0,2739⟩,
  ⟨[21,19,16,13,6],0x1,0x0,2742⟩,
  ⟨[21,19,17,9,9],0x1,0x0,2750⟩,
  ⟨[21,19,17,10,8],0x1,0x0,2751⟩,
  ⟨[21,19,17,11,7],0x1,0x0,2754⟩,
  ⟨[21,20,12,11,11],0x1,0x0,2796⟩,
  ⟨[21,20,12,12,10],0x1,0x0,2800⟩,
  ⟨[21,20,13,11,10],0x1,0x0,2809⟩,
  ⟨[21,20,13,12,9],0x1,0x0,2813⟩,
  ⟨[21,20,13,13,8],0x1,0x0,2817⟩,
  ⟨[21,20,14,10,10],0x1,0x0,2822⟩,
  ⟨[21,20,14,11,9],0x1,0x0,2825⟩,
  ⟨[21,20,14,12,8],0x1,0x0,2828⟩,
  ⟨[21,20,14,13,7],0x1,0x0,2831⟩,
  ⟨[21,20,14,14,6],0x1,0x0,2833⟩,
  ⟨[21,20,15,10,9],0x1,0x0,2837⟩]
def gateData303 : Array RowGate := #[
  ⟨[21,20,15,11,8],0x1,0x0,2840⟩,
  ⟨[21,20,15,12,7],0x1,0x0,2842⟩,
  ⟨[21,20,15,13,6],0x1,0x0,2844⟩,
  ⟨[21,20,16,9,9],0x1,0x0,2848⟩,
  ⟨[21,20,16,10,8],0x1,0x0,2849⟩,
  ⟨[21,20,16,11,7],0x1,0x0,2851⟩,
  ⟨[21,21,11,11,11],0x1,0x0,2876⟩,
  ⟨[21,21,12,11,10],0x1,0x0,2884⟩,
  ⟨[21,21,12,12,9],0x1,0x0,2887⟩,
  ⟨[21,21,13,10,10],0x1,0x0,2891⟩,
  ⟨[21,21,13,11,9],0x1,0x0,2894⟩,
  ⟨[21,21,13,12,8],0x1,0x0,2896⟩,
  ⟨[21,21,13,13,7],0x1,0x0,2898⟩,
  ⟨[21,21,14,10,9],0x1,0x0,2901⟩,
  ⟨[21,21,14,11,8],0x1,0x0,2903⟩,
  ⟨[21,21,14,12,7],0x1,0x0,2904⟩]
def gateData304 : Array RowGate := #[
  ⟨[21,21,14,13,6],0x1,0x0,2905⟩,
  ⟨[21,21,15,9,9],0x1,0x0,2906⟩,
  ⟨[21,21,15,10,8],0x1,0x0,2907⟩,
  ⟨[21,21,15,11,7],0x1,0x0,2908⟩,
  ⟨[22,14,13,13,13],0x1,0x0,1921⟩,
  ⟨[22,14,14,13,12],0x1,0x0,1943⟩,
  ⟨[22,14,14,14,11],0x1,0x0,1950⟩,
  ⟨[22,15,13,13,12],0x1,0x0,2004⟩,
  ⟨[22,15,14,12,12],0x1,0x0,2020⟩,
  ⟨[22,15,14,13,11],0x1,0x0,2026⟩,
  ⟨[22,15,14,14,10],0x1,0x0,2033⟩,
  ⟨[22,15,15,12,11],0x1,0x0,2051⟩,
  ⟨[22,15,15,13,10],0x1,0x0,2057⟩,
  ⟨[22,15,15,14,9],0x1,0x0,2064⟩,
  ⟨[22,15,15,15,8],0x1,0x0,2073⟩,
  ⟨[22,16,13,12,12],0x1,0x0,2124⟩]
def gateData305 : Array RowGate := #[
  ⟨[22,16,13,13,11],0x1,0x0,2130⟩,
  ⟨[22,16,14,12,11],0x1,0x0,2146⟩,
  ⟨[22,16,14,13,10],0x1,0x0,2152⟩,
  ⟨[22,16,14,14,9],0x1,0x0,2159⟩,
  ⟨[22,16,15,11,11],0x1,0x0,2173⟩,
  ⟨[22,16,15,12,10],0x1,0x0,2177⟩,
  ⟨[22,16,15,13,9],0x1,0x0,2183⟩,
  ⟨[22,16,15,14,8],0x1,0x0,2190⟩,
  ⟨[22,16,15,15,7],0x1,0x0,2199⟩,
  ⟨[22,16,16,11,10],0x1,0x0,2213⟩,
  ⟨[22,16,16,12,9],0x1,0x0,2217⟩,
  ⟨[22,16,16,13,8],0x1,0x0,2223⟩,
  ⟨[22,16,16,14,7],0x1,0x0,2230⟩,
  ⟨[22,16,16,15,6],0x1,0x0,2238⟩,
  ⟨[22,16,16,16,5],0x1,0x0,2245⟩,
  ⟨[22,17,12,12,12],0x1,0x0,2280⟩]
def gateData306 : Array RowGate := #[
  ⟨[22,17,13,12,11],0x1,0x0,2294⟩,
  ⟨[22,17,13,13,10],0x1,0x0,2300⟩,
  ⟨[22,17,14,11,11],0x1,0x0,2312⟩,
  ⟨[22,17,14,12,10],0x1,0x0,2316⟩,
  ⟨[22,17,14,13,9],0x1,0x0,2322⟩,
  ⟨[22,17,14,14,8],0x1,0x0,2329⟩,
  ⟨[22,17,15,11,10],0x1,0x0,2342⟩,
  ⟨[22,17,15,12,9],0x1,0x0,2346⟩,
  ⟨[22,17,15,13,8],0x1,0x0,2352⟩,
  ⟨[22,17,15,14,7],0x1,0x0,2359⟩,
  ⟨[22,17,15,15,6],0x1,0x0,2366⟩,
  ⟨[22,17,16,10,10],0x1,0x0,2375⟩,
  ⟨[22,17,16,11,9],0x1,0x0,2378⟩,
  ⟨[22,17,16,12,8],0x1,0x0,2382⟩,
  ⟨[22,17,16,13,7],0x1,0x0,2388⟩,
  ⟨[22,17,16,14,6],0x1,0x0,2394⟩]
def gateData307 : Array RowGate := #[
  ⟨[22,17,16,15,5],0x1,0x0,2400⟩,
  ⟨[22,17,17,10,9],0x1,0x0,2413⟩,
  ⟨[22,17,17,11,8],0x1,0x0,2416⟩,
  ⟨[22,17,17,12,7],0x1,0x0,2420⟩,
  ⟨[22,17,17,13,6],0x1,0x0,2426⟩,
  ⟨[22,18,12,12,11],0x1,0x0,2476⟩,
  ⟨[22,18,13,11,11],0x1,0x0,2486⟩,
  ⟨[22,18,13,12,10],0x1,0x0,2490⟩,
  ⟨[22,18,13,13,9],0x1,0x0,2496⟩,
  ⟨[22,18,14,11,10],0x1,0x0,2508⟩,
  ⟨[22,18,14,12,9],0x1,0x0,2512⟩,
  ⟨[22,18,14,13,8],0x1,0x0,2518⟩,
  ⟨[22,18,14,14,7],0x1,0x0,2524⟩,
  ⟨[22,18,15,10,10],0x1,0x0,2532⟩,
  ⟨[22,18,15,11,9],0x1,0x0,2535⟩,
  ⟨[22,18,15,12,8],0x1,0x0,2539⟩]
def gateData308 : Array RowGate := #[
  ⟨[22,18,15,13,7],0x1,0x0,2545⟩,
  ⟨[22,18,15,14,6],0x1,0x0,2550⟩,
  ⟨[22,18,15,15,5],0x1,0x0,2555⟩,
  ⟨[22,18,16,10,9],0x1,0x0,2562⟩,
  ⟨[22,18,16,11,8],0x1,0x0,2565⟩,
  ⟨[22,18,16,12,7],0x1,0x0,2569⟩,
  ⟨[22,18,16,13,6],0x1,0x0,2574⟩,
  ⟨[22,18,17,9,9],0x1,0x0,2590⟩,
  ⟨[22,18,17,10,8],0x1,0x0,2591⟩,
  ⟨[22,18,17,11,7],0x1,0x0,2594⟩,
  ⟨[22,19,12,11,11],0x1,0x0,2657⟩,
  ⟨[22,19,12,12,10],0x1,0x0,2661⟩,
  ⟨[22,19,13,11,10],0x1,0x0,2671⟩,
  ⟨[22,19,13,12,9],0x1,0x0,2675⟩,
  ⟨[22,19,13,13,8],0x1,0x0,2681⟩,
  ⟨[22,19,14,10,10],0x1,0x0,2688⟩]
def gateData309 : Array RowGate := #[
  ⟨[22,19,14,11,9],0x1,0x0,2691⟩,
  ⟨[22,19,14,12,8],0x1,0x0,2695⟩,
  ⟨[22,19,14,13,7],0x1,0x0,2700⟩,
  ⟨[22,19,14,14,6],0x1,0x0,2704⟩,
  ⟨[22,19,15,10,9],0x1,0x0,2710⟩,
  ⟨[22,19,15,11,8],0x1,0x0,2713⟩,
  ⟨[22,19,15,12,7],0x1,0x0,2717⟩,
  ⟨[22,19,15,13,6],0x1,0x0,2721⟩,
  ⟨[22,19,16,9,9],0x1,0x0,2731⟩,
  ⟨[22,19,16,10,8],0x1,0x0,2732⟩,
  ⟨[22,19,16,11,7],0x1,0x0,2735⟩,
  ⟨[22,20,11,11,11],0x1,0x0,2787⟩,
  ⟨[22,20,12,11,10],0x1,0x0,2795⟩,
  ⟨[22,20,12,12,9],0x1,0x0,2799⟩,
  ⟨[22,20,13,10,10],0x1,0x0,2805⟩,
  ⟨[22,20,13,11,9],0x1,0x0,2808⟩]
def gateData310 : Array RowGate := #[
  ⟨[22,20,13,12,8],0x1,0x0,2812⟩,
  ⟨[22,20,13,13,7],0x1,0x0,2816⟩,
  ⟨[22,20,14,10,9],0x1,0x0,2821⟩,
  ⟨[22,20,14,11,8],0x1,0x0,2824⟩,
  ⟨[22,20,14,12,7],0x1,0x0,2827⟩,
  ⟨[22,20,14,13,6],0x1,0x0,2830⟩,
  ⟨[22,20,15,9,9],0x1,0x0,2835⟩,
  ⟨[22,20,15,10,8],0x1,0x0,2836⟩,
  ⟨[22,20,15,11,7],0x1,0x0,2839⟩,
  ⟨[22,21,11,11,10],0x1,0x0,2875⟩,
  ⟨[22,21,12,10,10],0x1,0x0,2880⟩,
  ⟨[22,21,12,11,9],0x1,0x0,2883⟩,
  ⟨[22,21,12,12,8],0x1,0x0,2886⟩,
  ⟨[22,21,13,10,9],0x1,0x0,2890⟩,
  ⟨[22,21,13,11,8],0x1,0x0,2893⟩,
  ⟨[22,21,13,12,7],0x1,0x0,2895⟩]
def gateData311 : Array RowGate := #[
  ⟨[22,21,13,13,6],0x1,0x0,2897⟩,
  ⟨[22,21,14,9,9],0x1,0x0,2899⟩,
  ⟨[22,21,14,10,8],0x1,0x0,2900⟩,
  ⟨[22,21,14,11,7],0x1,0x0,2902⟩,
  ⟨[22,22,11,10,10],0x1,0x0,2929⟩,
  ⟨[22,22,11,11,9],0x1,0x0,2932⟩,
  ⟨[22,22,12,10,9],0x1,0x0,2935⟩,
  ⟨[22,22,12,11,8],0x1,0x0,2937⟩,
  ⟨[22,22,12,12,7],0x1,0x0,2938⟩,
  ⟨[22,22,13,9,9],0x1,0x0,2939⟩,
  ⟨[22,22,13,10,8],0x1,0x0,2940⟩,
  ⟨[22,22,13,11,7],0x1,0x0,2941⟩,
  ⟨[23,13,13,13,13],0x1,0x0,1869⟩,
  ⟨[23,14,13,13,12],0x1,0x0,1920⟩,
  ⟨[23,14,14,12,12],0x1,0x0,1936⟩,
  ⟨[23,14,14,13,11],0x1,0x0,1942⟩]
def gateData312 : Array RowGate := #[
  ⟨[23,14,14,14,10],0x1,0x0,1949⟩,
  ⟨[23,15,13,12,12],0x1,0x0,1997⟩,
  ⟨[23,15,13,13,11],0x1,0x0,2003⟩,
  ⟨[23,15,14,12,11],0x1,0x0,2019⟩,
  ⟨[23,15,14,13,10],0x1,0x0,2025⟩,
  ⟨[23,15,14,14,9],0x1,0x0,2032⟩,
  ⟨[23,15,15,11,11],0x1,0x0,2046⟩,
  ⟨[23,15,15,12,10],0x1,0x0,2050⟩,
  ⟨[23,15,15,13,9],0x1,0x0,2056⟩,
  ⟨[23,15,15,14,8],0x1,0x0,2063⟩,
  ⟨[23,15,15,15,7],0x1,0x0,2072⟩,
  ⟨[23,16,12,12,12],0x1,0x0,2109⟩,
  ⟨[23,16,13,12,11],0x1,0x0,2123⟩,
  ⟨[23,16,13,13,10],0x1,0x0,2129⟩,
  ⟨[23,16,14,11,11],0x1,0x0,2141⟩,
  ⟨[23,16,14,12,10],0x1,0x0,2145⟩]
def gateData313 : Array RowGate := #[
  ⟨[23,16,14,13,9],0x1,0x0,2151⟩,
  ⟨[23,16,14,14,8],0x1,0x0,2158⟩,
  ⟨[23,16,15,11,10],0x1,0x0,2172⟩,
  ⟨[23,16,15,12,9],0x1,0x0,2176⟩,
  ⟨[23,16,15,13,8],0x1,0x0,2182⟩,
  ⟨[23,16,15,14,7],0x1,0x0,2189⟩,
  ⟨[23,16,15,15,6],0x1,0x0,2198⟩,
  ⟨[23,16,16,10,10],0x1,0x0,2209⟩,
  ⟨[23,16,16,11,9],0x1,0x0,2212⟩,
  ⟨[23,16,16,12,8],0x1,0x0,2216⟩,
  ⟨[23,16,16,13,7],0x1,0x0,2222⟩,
  ⟨[23,16,16,14,6],0x1,0x0,2229⟩,
  ⟨[23,16,16,15,5],0x1,0x0,2237⟩,
  ⟨[23,17,12,12,11],0x1,0x0,2279⟩,
  ⟨[23,17,13,11,11],0x1,0x0,2289⟩,
  ⟨[23,17,13,12,10],0x1,0x0,2293⟩]
def gateData314 : Array RowGate := #[
  ⟨[23,17,13,13,9],0x1,0x0,2299⟩,
  ⟨[23,17,14,11,10],0x1,0x0,2311⟩,
  ⟨[23,17,14,12,9],0x1,0x0,2315⟩,
  ⟨[23,17,14,13,8],0x1,0x0,2321⟩,
  ⟨[23,17,14,14,7],0x1,0x0,2328⟩,
  ⟨[23,17,15,10,10],0x1,0x0,2338⟩,
  ⟨[23,17,15,11,9],0x1,0x0,2341⟩,
  ⟨[23,17,15,12,8],0x1,0x0,2345⟩,
  ⟨[23,17,15,13,7],0x1,0x0,2351⟩,
  ⟨[23,17,15,14,6],0x1,0x0,2358⟩,
  ⟨[23,17,15,15,5],0x1,0x0,2365⟩,
  ⟨[23,17,16,10,9],0x1,0x0,2374⟩,
  ⟨[23,17,16,11,8],0x1,0x0,2377⟩,
  ⟨[23,17,16,12,7],0x1,0x0,2381⟩,
  ⟨[23,17,16,13,6],0x1,0x0,2387⟩,
  ⟨[23,17,17,9,9],0x1,0x0,2411⟩]
def gateData315 : Array RowGate := #[
  ⟨[23,17,17,10,8],0x1,0x0,2412⟩,
  ⟨[23,17,17,11,7],0x1,0x0,2415⟩,
  ⟨[23,18,12,11,11],0x1,0x0,2471⟩,
  ⟨[23,18,12,12,10],0x1,0x0,2475⟩,
  ⟨[23,18,13,11,10],0x1,0x0,2485⟩,
  ⟨[23,18,13,12,9],0x1,0x0,2489⟩,
  ⟨[23,18,13,13,8],0x1,0x0,2495⟩,
  ⟨[23,18,14,10,10],0x1,0x0,2504⟩,
  ⟨[23,18,14,11,9],0x1,0x0,2507⟩,
  ⟨[23,18,14,12,8],0x1,0x0,2511⟩,
  ⟨[23,18,14,13,7],0x1,0x0,2517⟩,
  ⟨[23,18,14,14,6],0x1,0x0,2523⟩,
  ⟨[23,18,15,10,9],0x1,0x0,2531⟩,
  ⟨[23,18,15,11,8],0x1,0x0,2534⟩,
  ⟨[23,18,15,12,7],0x1,0x0,2538⟩,
  ⟨[23,18,15,13,6],0x1,0x0,2544⟩]
def gateData316 : Array RowGate := #[
  ⟨[23,18,16,9,9],0x1,0x0,2560⟩,
  ⟨[23,18,16,10,8],0x1,0x0,2561⟩,
  ⟨[23,18,16,11,7],0x1,0x0,2564⟩,
  ⟨[23,19,11,11,11],0x1,0x0,2648⟩,
  ⟨[23,19,12,11,10],0x1,0x0,2656⟩,
  ⟨[23,19,12,12,9],0x1,0x0,2660⟩,
  ⟨[23,19,13,10,10],0x1,0x0,2667⟩,
  ⟨[23,19,13,11,9],0x1,0x0,2670⟩,
  ⟨[23,19,13,12,8],0x1,0x0,2674⟩,
  ⟨[23,19,13,13,7],0x1,0x0,2680⟩,
  ⟨[23,19,14,10,9],0x1,0x0,2687⟩,
  ⟨[23,19,14,11,8],0x1,0x0,2690⟩,
  ⟨[23,19,14,12,7],0x1,0x0,2694⟩,
  ⟨[23,19,14,13,6],0x1,0x0,2699⟩,
  ⟨[23,19,15,9,9],0x1,0x0,2708⟩,
  ⟨[23,19,15,10,8],0x1,0x0,2709⟩]
def gateData317 : Array RowGate := #[
  ⟨[23,19,15,11,7],0x1,0x0,2712⟩,
  ⟨[23,20,11,11,10],0x1,0x0,2786⟩,
  ⟨[23,20,12,10,10],0x1,0x0,2791⟩,
  ⟨[23,20,12,11,9],0x1,0x0,2794⟩,
  ⟨[23,20,12,12,8],0x1,0x0,2798⟩,
  ⟨[23,20,13,10,9],0x1,0x0,2804⟩,
  ⟨[23,20,13,11,8],0x1,0x0,2807⟩,
  ⟨[23,20,13,12,7],0x1,0x0,2811⟩,
  ⟨[23,20,13,13,6],0x1,0x0,2815⟩,
  ⟨[23,20,14,9,9],0x1,0x0,2819⟩,
  ⟨[23,20,14,10,8],0x1,0x0,2820⟩,
  ⟨[23,20,14,11,7],0x1,0x0,2823⟩,
  ⟨[23,21,11,10,10],0x1,0x0,2871⟩,
  ⟨[23,21,11,11,9],0x1,0x0,2874⟩,
  ⟨[23,21,12,10,9],0x1,0x0,2879⟩,
  ⟨[23,21,12,11,8],0x1,0x0,2882⟩]
def gateData318 : Array RowGate := #[
  ⟨[23,21,12,12,7],0x1,0x0,2885⟩,
  ⟨[23,21,13,9,9],0x1,0x0,2888⟩,
  ⟨[23,21,13,10,8],0x1,0x0,2889⟩,
  ⟨[23,21,13,11,7],0x1,0x0,2892⟩,
  ⟨[23,22,10,10,10],0x1,0x0,2925⟩,
  ⟨[23,22,11,10,9],0x1,0x0,2928⟩,
  ⟨[23,22,11,11,8],0x1,0x0,2931⟩,
  ⟨[23,22,12,9,9],0x1,0x0,2933⟩,
  ⟨[23,22,12,10,8],0x1,0x0,2934⟩,
  ⟨[23,22,12,11,7],0x1,0x0,2936⟩,
  ⟨[23,23,10,10,9],0x1,0x0,2966⟩,
  ⟨[23,23,11,9,9],0x1,0x0,2967⟩,
  ⟨[23,23,11,10,8],0x1,0x0,2968⟩,
  ⟨[23,23,11,11,7],0x1,0x0,2969⟩,
  ⟨[24,13,13,13,12],0x1,0x0,1868⟩,
  ⟨[24,14,13,12,12],0x1,0x0,1913⟩]
def gateData319 : Array RowGate := #[
  ⟨[24,14,13,13,11],0x1,0x0,1919⟩,
  ⟨[24,14,14,12,11],0x1,0x0,1935⟩,
  ⟨[24,14,14,13,10],0x1,0x0,1941⟩,
  ⟨[24,14,14,14,9],0x1,0x0,1948⟩,
  ⟨[24,15,12,12,12],0x1,0x0,1982⟩,
  ⟨[24,15,13,12,11],0x1,0x0,1996⟩,
  ⟨[24,15,13,13,10],0x1,0x0,2002⟩,
  ⟨[24,15,14,11,11],0x1,0x0,2014⟩,
  ⟨[24,15,14,12,10],0x1,0x0,2018⟩,
  ⟨[24,15,14,13,9],0x1,0x0,2024⟩,
  ⟨[24,15,14,14,8],0x1,0x0,2031⟩,
  ⟨[24,15,15,11,10],0x1,0x0,2045⟩,
  ⟨[24,15,15,12,9],0x1,0x0,2049⟩,
  ⟨[24,15,15,13,8],0x1,0x0,2055⟩,
  ⟨[24,15,15,14,7],0x1,0x0,2062⟩,
  ⟨[24,15,15,15,6],0x1,0x0,2071⟩]
def gateData320 : Array RowGate := #[
  ⟨[24,16,12,12,11],0x1,0x0,2108⟩,
  ⟨[24,16,13,11,11],0x1,0x0,2118⟩,
  ⟨[24,16,13,12,10],0x1,0x0,2122⟩,
  ⟨[24,16,13,13,9],0x1,0x0,2128⟩,
  ⟨[24,16,14,11,10],0x1,0x0,2140⟩,
  ⟨[24,16,14,12,9],0x1,0x0,2144⟩,
  ⟨[24,16,14,13,8],0x1,0x0,2150⟩,
  ⟨[24,16,14,14,7],0x1,0x0,2157⟩,
  ⟨[24,16,15,10,10],0x1,0x0,2168⟩,
  ⟨[24,16,15,11,9],0x1,0x0,2171⟩,
  ⟨[24,16,15,12,8],0x1,0x0,2175⟩,
  ⟨[24,16,15,13,7],0x1,0x0,2181⟩,
  ⟨[24,16,15,14,6],0x1,0x0,2188⟩,
  ⟨[24,16,15,15,5],0x1,0x0,2197⟩,
  ⟨[24,16,16,10,9],0x1,0x0,2208⟩,
  ⟨[24,16,16,11,8],0x1,0x0,2211⟩]
def gateData321 : Array RowGate := #[
  ⟨[24,16,16,12,7],0x1,0x0,2215⟩,
  ⟨[24,16,16,13,6],0x1,0x0,2221⟩,
  ⟨[24,17,12,11,11],0x1,0x0,2274⟩,
  ⟨[24,17,12,12,10],0x1,0x0,2278⟩,
  ⟨[24,17,13,11,10],0x1,0x0,2288⟩,
  ⟨[24,17,13,12,9],0x1,0x0,2292⟩,
  ⟨[24,17,13,13,8],0x1,0x0,2298⟩,
  ⟨[24,17,14,10,10],0x1,0x0,2307⟩,
  ⟨[24,17,14,11,9],0x1,0x0,2310⟩,
  ⟨[24,17,14,12,8],0x1,0x0,2314⟩,
  ⟨[24,17,14,13,7],0x1,0x0,2320⟩,
  ⟨[24,17,14,14,6],0x1,0x0,2327⟩,
  ⟨[24,17,15,10,9],0x1,0x0,2337⟩,
  ⟨[24,17,15,11,8],0x1,0x0,2340⟩,
  ⟨[24,17,15,12,7],0x1,0x0,2344⟩,
  ⟨[24,17,15,13,6],0x1,0x0,2350⟩]
def gateData322 : Array RowGate := #[
  ⟨[24,17,16,9,9],0x1,0x0,2372⟩,
  ⟨[24,17,16,10,8],0x1,0x0,2373⟩,
  ⟨[24,17,16,11,7],0x1,0x0,2376⟩,
  ⟨[24,18,11,11,11],0x1,0x0,2462⟩,
  ⟨[24,18,12,11,10],0x1,0x0,2470⟩,
  ⟨[24,18,12,12,9],0x1,0x0,2474⟩,
  ⟨[24,18,13,10,10],0x1,0x0,2481⟩,
  ⟨[24,18,13,11,9],0x1,0x0,2484⟩,
  ⟨[24,18,13,12,8],0x1,0x0,2488⟩,
  ⟨[24,18,13,13,7],0x1,0x0,2494⟩,
  ⟨[24,18,14,10,9],0x1,0x0,2503⟩,
  ⟨[24,18,14,11,8],0x1,0x0,2506⟩,
  ⟨[24,18,14,12,7],0x1,0x0,2510⟩,
  ⟨[24,18,14,13,6],0x1,0x0,2516⟩,
  ⟨[24,18,15,9,9],0x1,0x0,2529⟩,
  ⟨[24,18,15,10,8],0x1,0x0,2530⟩]
def gateData323 : Array RowGate := #[
  ⟨[24,18,15,11,7],0x1,0x0,2533⟩,
  ⟨[24,19,11,11,10],0x1,0x0,2647⟩,
  ⟨[24,19,12,10,10],0x1,0x0,2652⟩,
  ⟨[24,19,12,11,9],0x1,0x0,2655⟩,
  ⟨[24,19,12,12,8],0x1,0x0,2659⟩,
  ⟨[24,19,13,10,9],0x1,0x0,2666⟩,
  ⟨[24,19,13,11,8],0x1,0x0,2669⟩,
  ⟨[24,19,13,12,7],0x1,0x0,2673⟩,
  ⟨[24,19,13,13,6],0x1,0x0,2679⟩,
  ⟨[24,19,14,9,9],0x1,0x0,2685⟩,
  ⟨[24,19,14,10,8],0x1,0x0,2686⟩,
  ⟨[24,19,14,11,7],0x1,0x0,2689⟩,
  ⟨[24,20,11,10,10],0x1,0x0,2782⟩,
  ⟨[24,20,11,11,9],0x1,0x0,2785⟩,
  ⟨[24,20,12,10,9],0x1,0x0,2790⟩,
  ⟨[24,20,12,11,8],0x1,0x0,2793⟩]
def gateData324 : Array RowGate := #[
  ⟨[24,20,12,12,7],0x1,0x0,2797⟩,
  ⟨[24,20,13,9,9],0x1,0x0,2802⟩,
  ⟨[24,20,13,10,8],0x1,0x0,2803⟩,
  ⟨[24,20,13,11,7],0x1,0x0,2806⟩,
  ⟨[24,21,10,10,10],0x1,0x0,2867⟩,
  ⟨[24,21,11,10,9],0x1,0x0,2870⟩,
  ⟨[24,21,11,11,8],0x1,0x0,2873⟩,
  ⟨[24,21,12,9,9],0x1,0x0,2877⟩,
  ⟨[24,21,12,10,8],0x1,0x0,2878⟩,
  ⟨[24,21,12,11,7],0x1,0x0,2881⟩,
  ⟨[24,22,10,10,9],0x1,0x0,2924⟩,
  ⟨[24,22,11,9,9],0x1,0x0,2926⟩,
  ⟨[24,22,11,10,8],0x1,0x0,2927⟩,
  ⟨[24,22,11,11,7],0x1,0x0,2930⟩,
  ⟨[24,23,10,9,9],0x1,0x0,2964⟩,
  ⟨[24,23,10,10,8],0x1,0x0,2965⟩]
def gateData325 : Array RowGate := #[
  ⟨[24,24,9,9,9],0x1,0x0,3003⟩,
  ⟨[25,13,13,12,12],0x1,0x0,1861⟩,
  ⟨[25,13,13,13,11],0x1,0x0,1867⟩,
  ⟨[25,14,12,12,12],0x1,0x0,1898⟩,
  ⟨[25,14,13,12,11],0x1,0x0,1912⟩,
  ⟨[25,14,13,13,10],0x1,0x0,1918⟩,
  ⟨[25,14,14,11,11],0x1,0x0,1930⟩,
  ⟨[25,14,14,12,10],0x1,0x0,1934⟩,
  ⟨[25,14,14,13,9],0x1,0x0,1940⟩,
  ⟨[25,14,14,14,8],0x1,0x0,1947⟩,
  ⟨[25,15,12,12,11],0x1,0x0,1981⟩,
  ⟨[25,15,13,11,11],0x1,0x0,1991⟩,
  ⟨[25,15,13,12,10],0x1,0x0,1995⟩,
  ⟨[25,15,13,13,9],0x1,0x0,2001⟩,
  ⟨[25,15,14,11,10],0x1,0x0,2013⟩,
  ⟨[25,15,14,12,9],0x1,0x0,2017⟩]
def gateData326 : Array RowGate := #[
  ⟨[25,15,14,13,8],0x1,0x0,2023⟩,
  ⟨[25,15,14,14,7],0x1,0x0,2030⟩,
  ⟨[25,15,15,10,10],0x1,0x0,2041⟩,
  ⟨[25,15,15,11,9],0x1,0x0,2044⟩,
  ⟨[25,15,15,12,8],0x1,0x0,2048⟩,
  ⟨[25,15,15,13,7],0x1,0x0,2054⟩,
  ⟨[25,15,15,14,6],0x1,0x0,2061⟩,
  ⟨[25,15,15,15,5],0x1,0x0,2070⟩,
  ⟨[25,16,12,11,11],0x1,0x0,2103⟩,
  ⟨[25,16,12,12,10],0x1,0x0,2107⟩,
  ⟨[25,16,13,11,10],0x1,0x0,2117⟩,
  ⟨[25,16,13,12,9],0x1,0x0,2121⟩,
  ⟨[25,16,13,13,8],0x1,0x0,2127⟩,
  ⟨[25,16,14,10,10],0x1,0x0,2136⟩,
  ⟨[25,16,14,11,9],0x1,0x0,2139⟩,
  ⟨[25,16,14,12,8],0x1,0x0,2143⟩]
def gateData327 : Array RowGate := #[
  ⟨[25,16,14,13,7],0x1,0x0,2149⟩,
  ⟨[25,16,14,14,6],0x1,0x0,2156⟩,
  ⟨[25,16,15,10,9],0x1,0x0,2167⟩,
  ⟨[25,16,15,11,8],0x1,0x0,2170⟩,
  ⟨[25,16,15,12,7],0x1,0x0,2174⟩,
  ⟨[25,16,15,13,6],0x1,0x0,2180⟩,
  ⟨[25,16,16,9,9],0x1,0x0,2206⟩,
  ⟨[25,16,16,10,8],0x1,0x0,2207⟩,
  ⟨[25,16,16,11,7],0x1,0x0,2210⟩,
  ⟨[25,17,11,11,11],0x1,0x0,2265⟩,
  ⟨[25,17,12,11,10],0x1,0x0,2273⟩,
  ⟨[25,17,12,12,9],0x1,0x0,2277⟩,
  ⟨[25,17,13,10,10],0x1,0x0,2284⟩,
  ⟨[25,17,13,11,9],0x1,0x0,2287⟩,
  ⟨[25,17,13,12,8],0x1,0x0,2291⟩,
  ⟨[25,17,13,13,7],0x1,0x0,2297⟩]
def gateData328 : Array RowGate := #[
  ⟨[25,17,14,10,9],0x1,0x0,2306⟩,
  ⟨[25,17,14,11,8],0x1,0x0,2309⟩,
  ⟨[25,17,14,12,7],0x1,0x0,2313⟩,
  ⟨[25,17,14,13,6],0x1,0x0,2319⟩,
  ⟨[25,17,15,9,9],0x1,0x0,2335⟩,
  ⟨[25,17,15,10,8],0x1,0x0,2336⟩,
  ⟨[25,17,15,11,7],0x1,0x0,2339⟩,
  ⟨[25,18,11,11,10],0x1,0x0,2461⟩,
  ⟨[25,18,12,10,10],0x1,0x0,2466⟩,
  ⟨[25,18,12,11,9],0x1,0x0,2469⟩,
  ⟨[25,18,12,12,8],0x1,0x0,2473⟩,
  ⟨[25,18,13,10,9],0x1,0x0,2480⟩,
  ⟨[25,18,13,11,8],0x1,0x0,2483⟩,
  ⟨[25,18,13,12,7],0x1,0x0,2487⟩,
  ⟨[25,18,13,13,6],0x1,0x0,2493⟩,
  ⟨[25,18,14,9,9],0x1,0x0,2501⟩]
def gateData329 : Array RowGate := #[
  ⟨[25,18,14,10,8],0x1,0x0,2502⟩,
  ⟨[25,18,14,11,7],0x1,0x0,2505⟩,
  ⟨[25,19,11,10,10],0x1,0x0,2643⟩,
  ⟨[25,19,11,11,9],0x1,0x0,2646⟩,
  ⟨[25,19,12,10,9],0x1,0x0,2651⟩,
  ⟨[25,19,12,11,8],0x1,0x0,2654⟩,
  ⟨[25,19,12,12,7],0x1,0x0,2658⟩,
  ⟨[25,19,13,9,9],0x1,0x0,2664⟩,
  ⟨[25,19,13,10,8],0x1,0x0,2665⟩,
  ⟨[25,19,13,11,7],0x1,0x0,2668⟩,
  ⟨[25,20,10,10,10],0x1,0x0,2778⟩,
  ⟨[25,20,11,10,9],0x1,0x0,2781⟩,
  ⟨[25,20,11,11,8],0x1,0x0,2784⟩,
  ⟨[25,20,12,9,9],0x1,0x0,2788⟩,
  ⟨[25,20,12,10,8],0x1,0x0,2789⟩,
  ⟨[25,20,12,11,7],0x1,0x0,2792⟩]
def gateData330 : Array RowGate := #[
  ⟨[25,21,10,10,9],0x1,0x0,2866⟩,
  ⟨[25,21,11,9,9],0x1,0x0,2868⟩,
  ⟨[25,21,11,10,8],0x1,0x0,2869⟩,
  ⟨[25,21,11,11,7],0x1,0x0,2872⟩,
  ⟨[25,22,10,9,9],0x1,0x0,2922⟩,
  ⟨[25,22,10,10,8],0x1,0x0,2923⟩,
  ⟨[25,23,9,9,9],0x1,0x0,2963⟩,
  ⟨[26,13,12,12,12],0x1,0x0,1846⟩,
  ⟨[26,13,13,12,11],0x1,0x0,1860⟩,
  ⟨[26,13,13,13,10],0x1,0x0,1866⟩,
  ⟨[26,14,12,12,11],0x1,0x0,1897⟩,
  ⟨[26,14,13,11,11],0x1,0x0,1907⟩,
  ⟨[26,14,13,12,10],0x1,0x0,1911⟩,
  ⟨[26,14,13,13,9],0x1,0x0,1917⟩,
  ⟨[26,14,14,11,10],0x1,0x0,1929⟩,
  ⟨[26,14,14,12,9],0x1,0x0,1933⟩]
def gateData331 : Array RowGate := #[
  ⟨[26,14,14,13,8],0x1,0x0,1939⟩,
  ⟨[26,14,14,14,7],0x1,0x0,1946⟩,
  ⟨[26,15,12,11,11],0x1,0x0,1976⟩,
  ⟨[26,15,12,12,10],0x1,0x0,1980⟩,
  ⟨[26,15,13,11,10],0x1,0x0,1990⟩,
  ⟨[26,15,13,12,9],0x1,0x0,1994⟩,
  ⟨[26,15,13,13,8],0x1,0x0,2000⟩,
  ⟨[26,15,14,10,10],0x1,0x0,2009⟩,
  ⟨[26,15,14,11,9],0x1,0x0,2012⟩,
  ⟨[26,15,14,12,8],0x1,0x0,2016⟩,
  ⟨[26,15,14,13,7],0x1,0x0,2022⟩,
  ⟨[26,15,14,14,6],0x1,0x0,2029⟩,
  ⟨[26,15,15,10,9],0x1,0x0,2040⟩,
  ⟨[26,15,15,11,8],0x1,0x0,2043⟩,
  ⟨[26,15,15,12,7],0x1,0x0,2047⟩,
  ⟨[26,15,15,13,6],0x1,0x0,2053⟩]
def gateData332 : Array RowGate := #[
  ⟨[26,16,11,11,11],0x1,0x0,2094⟩,
  ⟨[26,16,12,11,10],0x1,0x0,2102⟩,
  ⟨[26,16,12,12,9],0x1,0x0,2106⟩,
  ⟨[26,16,13,10,10],0x1,0x0,2113⟩,
  ⟨[26,16,13,11,9],0x1,0x0,2116⟩,
  ⟨[26,16,13,12,8],0x1,0x0,2120⟩,
  ⟨[26,16,13,13,7],0x1,0x0,2126⟩,
  ⟨[26,16,14,10,9],0x1,0x0,2135⟩,
  ⟨[26,16,14,11,8],0x1,0x0,2138⟩,
  ⟨[26,16,14,12,7],0x1,0x0,2142⟩,
  ⟨[26,16,14,13,6],0x1,0x0,2148⟩,
  ⟨[26,16,15,9,9],0x1,0x0,2165⟩,
  ⟨[26,16,15,10,8],0x1,0x0,2166⟩,
  ⟨[26,16,15,11,7],0x1,0x0,2169⟩,
  ⟨[26,17,11,11,10],0x1,0x0,2264⟩,
  ⟨[26,17,12,10,10],0x1,0x0,2269⟩]
def gateData333 : Array RowGate := #[
  ⟨[26,17,12,11,9],0x1,0x0,2272⟩,
  ⟨[26,17,12,12,8],0x1,0x0,2276⟩,
  ⟨[26,17,13,10,9],0x1,0x0,2283⟩,
  ⟨[26,17,13,11,8],0x1,0x0,2286⟩,
  ⟨[26,17,13,12,7],0x1,0x0,2290⟩,
  ⟨[26,17,13,13,6],0x1,0x0,2296⟩,
  ⟨[26,17,14,9,9],0x1,0x0,2304⟩,
  ⟨[26,17,14,10,8],0x1,0x0,2305⟩,
  ⟨[26,17,14,11,7],0x1,0x0,2308⟩,
  ⟨[26,18,11,10,10],0x1,0x0,2457⟩,
  ⟨[26,18,11,11,9],0x1,0x0,2460⟩,
  ⟨[26,18,12,10,9],0x1,0x0,2465⟩,
  ⟨[26,18,12,11,8],0x1,0x0,2468⟩,
  ⟨[26,18,12,12,7],0x1,0x0,2472⟩,
  ⟨[26,18,13,9,9],0x1,0x0,2478⟩,
  ⟨[26,18,13,10,8],0x1,0x0,2479⟩]
def gateData334 : Array RowGate := #[
  ⟨[26,18,13,11,7],0x1,0x0,2482⟩,
  ⟨[26,19,10,10,10],0x1,0x0,2639⟩,
  ⟨[26,19,11,10,9],0x1,0x0,2642⟩,
  ⟨[26,19,11,11,8],0x1,0x0,2645⟩,
  ⟨[26,19,12,9,9],0x1,0x0,2649⟩,
  ⟨[26,19,12,10,8],0x1,0x0,2650⟩,
  ⟨[26,19,12,11,7],0x1,0x0,2653⟩,
  ⟨[26,20,10,10,9],0x1,0x0,2777⟩,
  ⟨[26,20,11,9,9],0x1,0x0,2779⟩,
  ⟨[26,20,11,10,8],0x1,0x0,2780⟩,
  ⟨[26,20,11,11,7],0x1,0x0,2783⟩,
  ⟨[26,21,10,9,9],0x1,0x0,2864⟩,
  ⟨[26,21,10,10,8],0x1,0x0,2865⟩,
  ⟨[26,22,9,9,9],0x1,0x0,2921⟩,
  ⟨[27,12,12,12,12],0x1,0x0,1817⟩,
  ⟨[27,13,12,12,11],0x1,0x0,1845⟩]
def gateData335 : Array RowGate := #[
  ⟨[27,13,13,11,11],0x1,0x0,1855⟩,
  ⟨[27,13,13,12,10],0x1,0x0,1859⟩,
  ⟨[27,13,13,13,9],0x1,0x0,1865⟩,
  ⟨[27,14,12,11,11],0x1,0x0,1892⟩,
  ⟨[27,14,12,12,10],0x1,0x0,1896⟩,
  ⟨[27,14,13,11,10],0x1,0x0,1906⟩,
  ⟨[27,14,13,12,9],0x1,0x0,1910⟩,
  ⟨[27,14,13,13,8],0x1,0x0,1916⟩,
  ⟨[27,14,14,10,10],0x1,0x0,1925⟩,
  ⟨[27,14,14,11,9],0x1,0x0,1928⟩,
  ⟨[27,14,14,12,8],0x1,0x0,1932⟩,
  ⟨[27,14,14,13,7],0x1,0x0,1938⟩,
  ⟨[27,14,14,14,6],0x1,0x0,1945⟩,
  ⟨[27,15,11,11,11],0x1,0x0,1967⟩,
  ⟨[27,15,12,11,10],0x1,0x0,1975⟩,
  ⟨[27,15,12,12,9],0x1,0x0,1979⟩]
def gateData336 : Array RowGate := #[
  ⟨[27,15,13,10,10],0x1,0x0,1986⟩,
  ⟨[27,15,13,11,9],0x1,0x0,1989⟩,
  ⟨[27,15,13,12,8],0x1,0x0,1993⟩,
  ⟨[27,15,13,13,7],0x1,0x0,1999⟩,
  ⟨[27,15,14,10,9],0x1,0x0,2008⟩,
  ⟨[27,15,14,11,8],0x1,0x0,2011⟩,
  ⟨[27,15,14,12,7],0x1,0x0,2015⟩,
  ⟨[27,15,14,13,6],0x1,0x0,2021⟩,
  ⟨[27,15,15,9,9],0x1,0x0,2038⟩,
  ⟨[27,15,15,10,8],0x1,0x0,2039⟩,
  ⟨[27,15,15,11,7],0x1,0x0,2042⟩,
  ⟨[27,16,11,11,10],0x1,0x0,2093⟩,
  ⟨[27,16,12,10,10],0x1,0x0,2098⟩,
  ⟨[27,16,12,11,9],0x1,0x0,2101⟩,
  ⟨[27,16,12,12,8],0x1,0x0,2105⟩,
  ⟨[27,16,13,10,9],0x1,0x0,2112⟩]
def gateData337 : Array RowGate := #[
  ⟨[27,16,13,11,8],0x1,0x0,2115⟩,
  ⟨[27,16,13,12,7],0x1,0x0,2119⟩,
  ⟨[27,16,13,13,6],0x1,0x0,2125⟩,
  ⟨[27,16,14,9,9],0x1,0x0,2133⟩,
  ⟨[27,16,14,10,8],0x1,0x0,2134⟩,
  ⟨[27,16,14,11,7],0x1,0x0,2137⟩,
  ⟨[27,17,11,10,10],0x1,0x0,2260⟩,
  ⟨[27,17,11,11,9],0x1,0x0,2263⟩,
  ⟨[27,17,12,10,9],0x1,0x0,2268⟩,
  ⟨[27,17,12,11,8],0x1,0x0,2271⟩,
  ⟨[27,17,12,12,7],0x1,0x0,2275⟩,
  ⟨[27,17,13,9,9],0x1,0x0,2281⟩,
  ⟨[27,17,13,10,8],0x1,0x0,2282⟩,
  ⟨[27,17,13,11,7],0x1,0x0,2285⟩,
  ⟨[27,18,10,10,10],0x1,0x0,2453⟩,
  ⟨[27,18,11,10,9],0x1,0x0,2456⟩]
def gateData338 : Array RowGate := #[
  ⟨[27,18,11,11,8],0x1,0x0,2459⟩,
  ⟨[27,18,12,9,9],0x1,0x0,2463⟩,
  ⟨[27,18,12,10,8],0x1,0x0,2464⟩,
  ⟨[27,18,12,11,7],0x1,0x0,2467⟩,
  ⟨[27,19,10,10,9],0x1,0x0,2638⟩,
  ⟨[27,19,11,9,9],0x1,0x0,2640⟩,
  ⟨[27,19,11,10,8],0x1,0x0,2641⟩,
  ⟨[27,19,11,11,7],0x1,0x0,2644⟩,
  ⟨[27,20,10,9,9],0x1,0x0,2775⟩,
  ⟨[27,20,10,10,8],0x1,0x0,2776⟩,
  ⟨[27,21,9,9,9],0x1,0x0,2863⟩,
  ⟨[28,12,12,12,11],0x1,0x0,1816⟩,
  ⟨[28,13,12,11,11],0x1,0x0,1840⟩,
  ⟨[28,13,12,12,10],0x1,0x0,1844⟩,
  ⟨[28,13,13,11,10],0x1,0x0,1854⟩,
  ⟨[28,13,13,12,9],0x1,0x0,1858⟩]
def gateData339 : Array RowGate := #[
  ⟨[28,13,13,13,8],0x1,0x0,1864⟩,
  ⟨[28,14,11,11,11],0x1,0x0,1883⟩,
  ⟨[28,14,12,11,10],0x1,0x0,1891⟩,
  ⟨[28,14,12,12,9],0x1,0x0,1895⟩,
  ⟨[28,14,13,10,10],0x1,0x0,1902⟩,
  ⟨[28,14,13,11,9],0x1,0x0,1905⟩,
  ⟨[28,14,13,12,8],0x1,0x0,1909⟩,
  ⟨[28,14,13,13,7],0x1,0x0,1915⟩,
  ⟨[28,14,14,10,9],0x1,0x0,1924⟩,
  ⟨[28,14,14,11,8],0x1,0x0,1927⟩,
  ⟨[28,14,14,12,7],0x1,0x0,1931⟩,
  ⟨[28,14,14,13,6],0x1,0x0,1937⟩,
  ⟨[28,15,11,11,10],0x1,0x0,1966⟩,
  ⟨[28,15,12,10,10],0x1,0x0,1971⟩,
  ⟨[28,15,12,11,9],0x1,0x0,1974⟩,
  ⟨[28,15,12,12,8],0x1,0x0,1978⟩]
def gateData340 : Array RowGate := #[
  ⟨[28,15,13,10,9],0x1,0x0,1985⟩,
  ⟨[28,15,13,11,8],0x1,0x0,1988⟩,
  ⟨[28,15,13,12,7],0x1,0x0,1992⟩,
  ⟨[28,15,13,13,6],0x1,0x0,1998⟩,
  ⟨[28,15,14,9,9],0x1,0x0,2006⟩,
  ⟨[28,15,14,10,8],0x1,0x0,2007⟩,
  ⟨[28,15,14,11,7],0x1,0x0,2010⟩,
  ⟨[28,16,11,10,10],0x1,0x0,2089⟩,
  ⟨[28,16,11,11,9],0x1,0x0,2092⟩,
  ⟨[28,16,12,10,9],0x1,0x0,2097⟩,
  ⟨[28,16,12,11,8],0x1,0x0,2100⟩,
  ⟨[28,16,12,12,7],0x1,0x0,2104⟩,
  ⟨[28,16,13,9,9],0x1,0x0,2110⟩,
  ⟨[28,16,13,10,8],0x1,0x0,2111⟩,
  ⟨[28,16,13,11,7],0x1,0x0,2114⟩,
  ⟨[28,17,10,10,10],0x1,0x0,2256⟩]
def gateData341 : Array RowGate := #[
  ⟨[28,17,11,10,9],0x1,0x0,2259⟩,
  ⟨[28,17,11,11,8],0x1,0x0,2262⟩,
  ⟨[28,17,12,9,9],0x1,0x0,2266⟩,
  ⟨[28,17,12,10,8],0x1,0x0,2267⟩,
  ⟨[28,17,12,11,7],0x1,0x0,2270⟩,
  ⟨[28,18,10,10,9],0x1,0x0,2452⟩,
  ⟨[28,18,11,9,9],0x1,0x0,2454⟩,
  ⟨[28,18,11,10,8],0x1,0x0,2455⟩,
  ⟨[28,18,11,11,7],0x1,0x0,2458⟩,
  ⟨[28,19,10,9,9],0x1,0x0,2636⟩,
  ⟨[28,19,10,10,8],0x1,0x0,2637⟩,
  ⟨[28,20,9,9,9],0x1,0x0,2774⟩,
  ⟨[29,12,12,11,11],0x1,0x0,1811⟩,
  ⟨[29,12,12,12,10],0x1,0x0,1815⟩,
  ⟨[29,13,11,11,11],0x1,0x0,1831⟩,
  ⟨[29,13,12,11,10],0x1,0x0,1839⟩]
def gateData342 : Array RowGate := #[
  ⟨[29,13,12,12,9],0x1,0x0,1843⟩,
  ⟨[29,13,13,10,10],0x1,0x0,1850⟩,
  ⟨[29,13,13,11,9],0x1,0x0,1853⟩,
  ⟨[29,13,13,12,8],0x1,0x0,1857⟩,
  ⟨[29,13,13,13,7],0x1,0x0,1863⟩,
  ⟨[29,14,11,11,10],0x1,0x0,1882⟩,
  ⟨[29,14,12,10,10],0x1,0x0,1887⟩,
  ⟨[29,14,12,11,9],0x1,0x0,1890⟩,
  ⟨[29,14,12,12,8],0x1,0x0,1894⟩,
  ⟨[29,14,13,10,9],0x1,0x0,1901⟩,
  ⟨[29,14,13,11,8],0x1,0x0,1904⟩,
  ⟨[29,14,13,12,7],0x1,0x0,1908⟩,
  ⟨[29,14,13,13,6],0x1,0x0,1914⟩,
  ⟨[29,14,14,9,9],0x1,0x0,1922⟩,
  ⟨[29,14,14,10,8],0x1,0x0,1923⟩,
  ⟨[29,14,14,11,7],0x1,0x0,1926⟩]
def gateData343 : Array RowGate := #[
  ⟨[29,15,11,10,10],0x1,0x0,1962⟩,
  ⟨[29,15,11,11,9],0x1,0x0,1965⟩,
  ⟨[29,15,12,10,9],0x1,0x0,1970⟩,
  ⟨[29,15,12,11,8],0x1,0x0,1973⟩,
  ⟨[29,15,12,12,7],0x1,0x0,1977⟩,
  ⟨[29,15,13,9,9],0x1,0x0,1983⟩,
  ⟨[29,15,13,10,8],0x1,0x0,1984⟩,
  ⟨[29,15,13,11,7],0x1,0x0,1987⟩,
  ⟨[29,16,10,10,10],0x1,0x0,2085⟩,
  ⟨[29,16,11,10,9],0x1,0x0,2088⟩,
  ⟨[29,16,11,11,8],0x1,0x0,2091⟩,
  ⟨[29,16,12,9,9],0x1,0x0,2095⟩,
  ⟨[29,16,12,10,8],0x1,0x0,2096⟩,
  ⟨[29,16,12,11,7],0x1,0x0,2099⟩,
  ⟨[29,17,10,10,9],0x1,0x0,2255⟩,
  ⟨[29,17,11,9,9],0x1,0x0,2257⟩]
def gateData344 : Array RowGate := #[
  ⟨[29,17,11,10,8],0x1,0x0,2258⟩,
  ⟨[29,17,11,11,7],0x1,0x0,2261⟩,
  ⟨[29,18,10,9,9],0x1,0x0,2450⟩,
  ⟨[29,18,10,10,8],0x1,0x0,2451⟩,
  ⟨[29,19,9,9,9],0x1,0x0,2635⟩,
  ⟨[30,12,11,11,11],0x1,0x0,1802⟩,
  ⟨[30,12,12,11,10],0x1,0x0,1810⟩,
  ⟨[30,12,12,12,9],0x1,0x0,1814⟩,
  ⟨[30,13,11,11,10],0x1,0x0,1830⟩,
  ⟨[30,13,12,10,10],0x1,0x0,1835⟩,
  ⟨[30,13,12,11,9],0x1,0x0,1838⟩,
  ⟨[30,13,12,12,8],0x1,0x0,1842⟩,
  ⟨[30,13,13,10,9],0x1,0x0,1849⟩,
  ⟨[30,13,13,11,8],0x1,0x0,1852⟩,
  ⟨[30,13,13,12,7],0x1,0x0,1856⟩,
  ⟨[30,13,13,13,6],0x1,0x0,1862⟩]
def gateData345 : Array RowGate := #[
  ⟨[30,14,11,10,10],0x1,0x0,1878⟩,
  ⟨[30,14,11,11,9],0x1,0x0,1881⟩,
  ⟨[30,14,12,10,9],0x1,0x0,1886⟩,
  ⟨[30,14,12,11,8],0x1,0x0,1889⟩,
  ⟨[30,14,12,12,7],0x1,0x0,1893⟩,
  ⟨[30,14,13,9,9],0x1,0x0,1899⟩,
  ⟨[30,14,13,10,8],0x1,0x0,1900⟩,
  ⟨[30,14,13,11,7],0x1,0x0,1903⟩,
  ⟨[30,15,10,10,10],0x1,0x0,1958⟩,
  ⟨[30,15,11,10,9],0x1,0x0,1961⟩,
  ⟨[30,15,11,11,8],0x1,0x0,1964⟩,
  ⟨[30,15,12,9,9],0x1,0x0,1968⟩,
  ⟨[30,15,12,10,8],0x1,0x0,1969⟩,
  ⟨[30,15,12,11,7],0x1,0x0,1972⟩,
  ⟨[30,16,10,10,9],0x1,0x0,2084⟩,
  ⟨[30,16,11,9,9],0x1,0x0,2086⟩]
def gateData346 : Array RowGate := #[
  ⟨[30,16,11,10,8],0x1,0x0,2087⟩,
  ⟨[30,16,11,11,7],0x1,0x0,2090⟩,
  ⟨[30,17,10,9,9],0x1,0x0,2253⟩,
  ⟨[30,17,10,10,8],0x1,0x0,2254⟩,
  ⟨[30,18,9,9,9],0x1,0x0,2449⟩,
  ⟨[31,11,11,11,11],0x1,0x0,1788⟩,
  ⟨[31,12,11,11,10],0x1,0x0,1801⟩,
  ⟨[31,12,12,10,10],0x1,0x0,1806⟩,
  ⟨[31,12,12,11,9],0x1,0x0,1809⟩,
  ⟨[31,12,12,12,8],0x1,0x0,1813⟩,
  ⟨[31,13,11,10,10],0x1,0x0,1826⟩,
  ⟨[31,13,11,11,9],0x1,0x0,1829⟩,
  ⟨[31,13,12,10,9],0x1,0x0,1834⟩,
  ⟨[31,13,12,11,8],0x1,0x0,1837⟩,
  ⟨[31,13,12,12,7],0x1,0x0,1841⟩,
  ⟨[31,13,13,9,9],0x1,0x0,1847⟩]
def gateData347 : Array RowGate := #[
  ⟨[31,13,13,10,8],0x1,0x0,1848⟩,
  ⟨[31,13,13,11,7],0x1,0x0,1851⟩,
  ⟨[31,14,10,10,10],0x1,0x0,1874⟩,
  ⟨[31,14,11,10,9],0x1,0x0,1877⟩,
  ⟨[31,14,11,11,8],0x1,0x0,1880⟩,
  ⟨[31,14,12,9,9],0x1,0x0,1884⟩,
  ⟨[31,14,12,10,8],0x1,0x0,1885⟩,
  ⟨[31,14,12,11,7],0x1,0x0,1888⟩,
  ⟨[31,15,10,10,9],0x1,0x0,1957⟩,
  ⟨[31,15,11,9,9],0x1,0x0,1959⟩,
  ⟨[31,15,11,10,8],0x1,0x0,1960⟩,
  ⟨[31,15,11,11,7],0x1,0x0,1963⟩,
  ⟨[31,16,10,9,9],0x1,0x0,2082⟩,
  ⟨[31,16,10,10,8],0x1,0x0,2083⟩,
  ⟨[31,17,9,9,9],0x1,0x0,2252⟩,
  ⟨[32,11,11,11,10],0x1,0x0,1787⟩]
def gateData348 : Array RowGate := #[
  ⟨[32,12,11,10,10],0x1,0x0,1797⟩,
  ⟨[32,12,11,11,9],0x1,0x0,1800⟩,
  ⟨[32,12,12,10,9],0x1,0x0,1805⟩,
  ⟨[32,12,12,11,8],0x1,0x0,1808⟩,
  ⟨[32,12,12,12,7],0x1,0x0,1812⟩,
  ⟨[32,13,10,10,10],0x1,0x0,1822⟩,
  ⟨[32,13,11,10,9],0x1,0x0,1825⟩,
  ⟨[32,13,11,11,8],0x1,0x0,1828⟩,
  ⟨[32,13,12,9,9],0x1,0x0,1832⟩,
  ⟨[32,13,12,10,8],0x1,0x0,1833⟩,
  ⟨[32,13,12,11,7],0x1,0x0,1836⟩,
  ⟨[32,14,10,10,9],0x1,0x0,1873⟩,
  ⟨[32,14,11,9,9],0x1,0x0,1875⟩,
  ⟨[32,14,11,10,8],0x1,0x0,1876⟩,
  ⟨[32,14,11,11,7],0x1,0x0,1879⟩,
  ⟨[32,15,10,9,9],0x1,0x0,1955⟩]
def gateData349 : Array RowGate := #[
  ⟨[32,15,10,10,8],0x1,0x0,1956⟩,
  ⟨[32,16,9,9,9],0x1,0x0,2081⟩,
  ⟨[33,11,11,10,10],0x1,0x0,1783⟩,
  ⟨[33,11,11,11,9],0x1,0x0,1786⟩,
  ⟨[33,12,10,10,10],0x1,0x0,1793⟩,
  ⟨[33,12,11,10,9],0x1,0x0,1796⟩,
  ⟨[33,12,11,11,8],0x1,0x0,1799⟩,
  ⟨[33,12,12,9,9],0x1,0x0,1803⟩,
  ⟨[33,12,12,10,8],0x1,0x0,1804⟩,
  ⟨[33,12,12,11,7],0x1,0x0,1807⟩,
  ⟨[33,13,10,10,9],0x1,0x0,1821⟩,
  ⟨[33,13,11,9,9],0x1,0x0,1823⟩,
  ⟨[33,13,11,10,8],0x1,0x0,1824⟩,
  ⟨[33,13,11,11,7],0x1,0x0,1827⟩,
  ⟨[33,14,10,9,9],0x1,0x0,1871⟩,
  ⟨[33,14,10,10,8],0x1,0x0,1872⟩]
def gateData350 : Array RowGate := #[
  ⟨[33,15,9,9,9],0x1,0x0,1954⟩,
  ⟨[34,11,10,10,10],0x1,0x0,1779⟩,
  ⟨[34,11,11,10,9],0x1,0x0,1782⟩,
  ⟨[34,11,11,11,8],0x1,0x0,1785⟩,
  ⟨[34,12,10,10,9],0x1,0x0,1792⟩,
  ⟨[34,12,11,9,9],0x1,0x0,1794⟩,
  ⟨[34,12,11,10,8],0x1,0x0,1795⟩,
  ⟨[34,12,11,11,7],0x1,0x0,1798⟩,
  ⟨[34,13,10,9,9],0x1,0x0,1819⟩,
  ⟨[34,13,10,10,8],0x1,0x0,1820⟩,
  ⟨[34,14,9,9,9],0x1,0x0,1870⟩,
  ⟨[35,10,10,10,10],0x1,0x0,1774⟩,
  ⟨[35,11,10,10,9],0x1,0x0,1778⟩,
  ⟨[35,11,11,9,9],0x1,0x0,1780⟩,
  ⟨[35,11,11,10,8],0x1,0x0,1781⟩,
  ⟨[35,11,11,11,7],0x1,0x0,1784⟩]
def gateData351 : Array RowGate := #[
  ⟨[35,12,10,9,9],0x1,0x0,1790⟩,
  ⟨[35,12,10,10,8],0x1,0x0,1791⟩,
  ⟨[35,13,9,9,9],0x1,0x0,1818⟩,
  ⟨[36,10,10,10,9],0x1,0x0,1773⟩,
  ⟨[36,11,10,9,9],0x1,0x0,1776⟩,
  ⟨[36,11,10,10,8],0x1,0x0,1777⟩,
  ⟨[36,12,9,9,9],0x1,0x0,1789⟩,
  ⟨[37,10,10,9,9],0x1,0x0,1771⟩,
  ⟨[37,10,10,10,8],0x1,0x0,1772⟩,
  ⟨[37,11,9,9,9],0x1,0x0,1775⟩,
  ⟨[38,10,9,9,9],0x1,0x0,1770⟩,
  ⟨[39,9,9,9,9],0x1,0x0,1769⟩,
  ⟨[9,9,9,9,9,9],0x2,0x0,3953⟩,
  ⟨[10,9,9,9,9,9],0x2,0x0,3953⟩,
  ⟨[10,10,9,9,9,9],0x1,0x0,3954⟩,
  ⟨[10,10,10,9,9,9],0x1,0x0,3955⟩]
def gateData352 : Array RowGate := #[
  ⟨[10,10,10,10,9,9],0x1,0x0,3956⟩,
  ⟨[10,10,10,10,10,8],0x1,0x0,3957⟩,
  ⟨[10,10,10,10,10,9],0x1,0x0,3958⟩,
  ⟨[10,10,10,10,10,10],0x1,0x0,3959⟩,
  ⟨[11,9,9,9,9,9],0x1,0x0,3953⟩,
  ⟨[11,10,9,9,9,9],0x1,0x0,3954⟩,
  ⟨[11,10,10,9,9,9],0x1,0x0,3955⟩,
  ⟨[11,10,10,10,9,9],0x1,0x0,3956⟩,
  ⟨[11,10,10,10,10,8],0x1,0x0,3957⟩,
  ⟨[11,10,10,10,10,9],0x1,0x0,3958⟩,
  ⟨[11,10,10,10,10,10],0x1,0x0,3959⟩,
  ⟨[11,11,9,9,9,9],0x1,0x0,3960⟩,
  ⟨[11,11,10,9,9,9],0x1,0x0,3961⟩,
  ⟨[11,11,10,10,9,9],0x1,0x0,3962⟩,
  ⟨[11,11,10,10,10,8],0x1,0x0,3963⟩,
  ⟨[11,11,10,10,10,9],0x1,0x0,3964⟩]
def gateData353 : Array RowGate := #[
  ⟨[11,11,10,10,10,10],0x1,0x0,3965⟩,
  ⟨[11,11,11,9,9,9],0x1,0x0,3966⟩,
  ⟨[11,11,11,10,9,9],0x1,0x0,3967⟩,
  ⟨[11,11,11,10,10,8],0x1,0x0,3968⟩,
  ⟨[11,11,11,10,10,9],0x1,0x0,3969⟩,
  ⟨[11,11,11,10,10,10],0x1,0x0,3970⟩,
  ⟨[11,11,11,11,9,9],0x1,0x0,3971⟩,
  ⟨[11,11,11,11,10,8],0x1,0x0,3972⟩,
  ⟨[11,11,11,11,10,9],0x1,0x0,3973⟩,
  ⟨[11,11,11,11,10,10],0x1,0x0,3974⟩,
  ⟨[11,11,11,11,11,7],0x1,0x0,3975⟩,
  ⟨[11,11,11,11,11,8],0x1,0x0,3976⟩,
  ⟨[11,11,11,11,11,9],0x1,0x0,3977⟩,
  ⟨[12,9,9,9,9,9],0x1,0x0,3953⟩,
  ⟨[12,10,9,9,9,9],0x1,0x0,3954⟩,
  ⟨[12,10,10,9,9,9],0x1,0x0,3955⟩]
def gateData354 : Array RowGate := #[
  ⟨[12,10,10,10,9,9],0x1,0x0,3956⟩,
  ⟨[12,10,10,10,10,8],0x1,0x0,3957⟩,
  ⟨[12,10,10,10,10,9],0x1,0x0,3958⟩,
  ⟨[12,10,10,10,10,10],0x1,0x0,3959⟩,
  ⟨[12,11,9,9,9,9],0x1,0x0,3960⟩,
  ⟨[12,11,10,9,9,9],0x1,0x0,3961⟩,
  ⟨[12,11,10,10,9,9],0x1,0x0,3962⟩,
  ⟨[12,11,10,10,10,8],0x1,0x0,3963⟩,
  ⟨[12,11,10,10,10,9],0x1,0x0,3964⟩,
  ⟨[12,11,10,10,10,10],0x1,0x0,3965⟩,
  ⟨[12,11,11,9,9,9],0x1,0x0,3966⟩,
  ⟨[12,11,11,10,9,9],0x1,0x0,3967⟩,
  ⟨[12,11,11,10,10,8],0x1,0x0,3968⟩,
  ⟨[12,11,11,10,10,9],0x1,0x0,3969⟩,
  ⟨[12,11,11,11,9,9],0x1,0x0,3971⟩,
  ⟨[12,11,11,11,10,8],0x1,0x0,3972⟩]
def gateData355 : Array RowGate := #[
  ⟨[12,11,11,11,11,7],0x1,0x0,3975⟩,
  ⟨[12,12,9,9,9,9],0x1,0x0,3980⟩,
  ⟨[12,12,10,9,9,9],0x1,0x0,3981⟩,
  ⟨[12,12,10,10,9,9],0x1,0x0,3982⟩,
  ⟨[12,12,10,10,10,8],0x1,0x0,3983⟩,
  ⟨[12,12,10,10,10,9],0x1,0x0,3984⟩,
  ⟨[12,12,11,9,9,9],0x1,0x0,3986⟩,
  ⟨[12,12,11,10,9,9],0x1,0x0,3987⟩,
  ⟨[12,12,11,10,10,8],0x1,0x0,3988⟩,
  ⟨[12,12,12,9,9,9],0x1,0x0,4000⟩,
  ⟨[13,9,9,9,9,9],0x1,0x0,3953⟩,
  ⟨[13,10,9,9,9,9],0x1,0x0,3954⟩,
  ⟨[13,10,10,9,9,9],0x1,0x0,3955⟩,
  ⟨[13,10,10,10,9,9],0x1,0x0,3956⟩,
  ⟨[13,10,10,10,10,8],0x1,0x0,3957⟩,
  ⟨[13,10,10,10,10,9],0x1,0x0,3958⟩]
def gateData356 : Array RowGate := #[
  ⟨[13,11,9,9,9,9],0x1,0x0,3960⟩,
  ⟨[13,11,10,9,9,9],0x1,0x0,3961⟩,
  ⟨[13,11,10,10,9,9],0x1,0x0,3962⟩,
  ⟨[13,11,10,10,10,8],0x1,0x0,3963⟩,
  ⟨[13,11,11,9,9,9],0x1,0x0,3966⟩,
  ⟨[13,12,9,9,9,9],0x1,0x0,3980⟩,
  ⟨[13,12,10,9,9,9],0x1,0x0,3981⟩,
  ⟨[13,13,9,9,9,9],0x1,0x0,4029⟩,
  ⟨[13,13,13,12,12,12],0x1,0x0,4106⟩,
  ⟨[13,13,13,13,12,11],0x1,0x0,4120⟩,
  ⟨[13,13,13,13,13,10],0x1,0x0,4125⟩,
  ⟨[14,9,9,9,9,9],0x1,0x0,3953⟩,
  ⟨[14,10,9,9,9,9],0x1,0x0,3954⟩,
  ⟨[14,10,10,9,9,9],0x1,0x0,3955⟩,
  ⟨[14,11,9,9,9,9],0x1,0x0,3960⟩,
  ⟨[14,13,12,12,12,12],0x1,0x0,4077⟩]
def gateData357 : Array RowGate := #[
  ⟨[14,13,13,12,12,11],0x1,0x0,4105⟩,
  ⟨[14,13,13,13,11,11],0x1,0x0,4115⟩,
  ⟨[14,13,13,13,12,10],0x1,0x0,4119⟩,
  ⟨[14,13,13,13,13,9],0x1,0x0,4124⟩,
  ⟨[14,14,12,12,12,11],0x1,0x0,4173⟩,
  ⟨[14,14,13,12,11,11],0x1,0x0,4196⟩,
  ⟨[14,14,13,12,12,10],0x1,0x0,4200⟩,
  ⟨[14,14,13,13,11,10],0x1,0x0,4208⟩,
  ⟨[14,14,13,13,12,9],0x1,0x0,4211⟩,
  ⟨[14,14,13,13,13,8],0x1,0x0,4214⟩,
  ⟨[14,14,14,11,11,11],0x1,0x0,4228⟩,
  ⟨[14,14,14,12,11,10],0x1,0x0,4236⟩,
  ⟨[14,14,14,12,12,9],0x1,0x0,4239⟩,
  ⟨[14,14,14,13,10,10],0x1,0x0,4243⟩,
  ⟨[14,14,14,13,11,9],0x1,0x0,4246⟩,
  ⟨[14,14,14,13,12,8],0x1,0x0,4248⟩]
def gateData358 : Array RowGate := #[
  ⟨[14,14,14,13,13,7],0x1,0x0,4250⟩,
  ⟨[14,14,14,14,10,9],0x1,0x0,4253⟩,
  ⟨[14,14,14,14,11,8],0x1,0x0,4255⟩,
  ⟨[14,14,14,14,12,7],0x1,0x0,4256⟩,
  ⟨[14,14,14,14,13,6],0x1,0x0,4257⟩,
  ⟨[15,9,9,9,9,9],0x1,0x0,3953⟩,
  ⟨[15,12,12,12,12,12],0x1,0x0,4028⟩,
  ⟨[15,13,12,12,12,11],0x1,0x0,4076⟩,
  ⟨[15,13,13,12,11,11],0x1,0x0,4100⟩,
  ⟨[15,13,13,12,12,10],0x1,0x0,4104⟩,
  ⟨[15,13,13,13,11,10],0x1,0x0,4114⟩,
  ⟨[15,13,13,13,12,9],0x1,0x0,4118⟩,
  ⟨[15,13,13,13,13,8],0x1,0x0,4123⟩,
  ⟨[15,14,12,12,11,11],0x1,0x0,4168⟩,
  ⟨[15,14,12,12,12,10],0x1,0x0,4172⟩,
  ⟨[15,14,13,11,11,11],0x1,0x0,4187⟩]
def gateData359 : Array RowGate := #[
  ⟨[15,14,13,12,11,10],0x1,0x0,4195⟩,
  ⟨[15,14,13,12,12,9],0x1,0x0,4199⟩,
  ⟨[15,14,13,13,10,10],0x1,0x0,4204⟩,
  ⟨[15,14,13,13,11,9],0x1,0x0,4207⟩,
  ⟨[15,14,13,13,12,8],0x1,0x0,4210⟩,
  ⟨[15,14,13,13,13,7],0x1,0x0,4213⟩,
  ⟨[15,14,14,11,11,10],0x1,0x0,4227⟩,
  ⟨[15,14,14,12,10,10],0x1,0x0,4232⟩,
  ⟨[15,14,14,12,11,9],0x1,0x0,4235⟩,
  ⟨[15,14,14,12,12,8],0x1,0x0,4238⟩,
  ⟨[15,14,14,13,10,9],0x1,0x0,4242⟩,
  ⟨[15,14,14,13,11,8],0x1,0x0,4245⟩,
  ⟨[15,14,14,13,12,7],0x1,0x0,4247⟩,
  ⟨[15,14,14,13,13,6],0x1,0x0,4249⟩,
  ⟨[15,14,14,14,9,9],0x1,0x0,4251⟩,
  ⟨[15,14,14,14,10,8],0x1,0x0,4252⟩]
def gateData360 : Array RowGate := #[
  ⟨[15,14,14,14,11,7],0x1,0x0,4254⟩,
  ⟨[15,15,12,11,11,11],0x1,0x0,4291⟩,
  ⟨[15,15,12,12,11,10],0x1,0x0,4299⟩,
  ⟨[15,15,12,12,12,9],0x1,0x0,4302⟩,
  ⟨[15,15,13,11,11,10],0x1,0x0,4315⟩,
  ⟨[15,15,13,12,10,10],0x1,0x0,4319⟩,
  ⟨[15,15,13,12,11,9],0x1,0x0,4322⟩,
  ⟨[15,15,13,12,12,8],0x1,0x0,4324⟩,
  ⟨[15,15,13,13,10,9],0x1,0x0,4327⟩,
  ⟨[15,15,13,13,11,8],0x1,0x0,4329⟩,
  ⟨[15,15,13,13,12,7],0x1,0x0,4330⟩,
  ⟨[15,15,13,13,13,6],0x1,0x0,4331⟩,
  ⟨[15,15,14,11,10,10],0x1,0x0,4340⟩,
  ⟨[15,15,14,11,11,9],0x1,0x0,4343⟩,
  ⟨[15,15,14,12,10,9],0x1,0x0,4346⟩,
  ⟨[15,15,14,12,11,8],0x1,0x0,4348⟩]
def gateData361 : Array RowGate := #[
  ⟨[15,15,14,12,12,7],0x1,0x0,4349⟩,
  ⟨[15,15,14,13,9,9],0x1,0x0,4350⟩,
  ⟨[15,15,14,13,10,8],0x1,0x0,4351⟩,
  ⟨[15,15,14,13,11,7],0x1,0x0,4352⟩,
  ⟨[15,15,15,10,10,10],0x1,0x0,4357⟩,
  ⟨[15,15,15,11,10,9],0x1,0x0,4360⟩,
  ⟨[15,15,15,11,11,8],0x1,0x0,4362⟩,
  ⟨[15,15,15,12,9,9],0x1,0x0,4363⟩,
  ⟨[15,15,15,12,10,8],0x1,0x0,4364⟩,
  ⟨[15,15,15,12,11,7],0x1,0x0,4365⟩,
  ⟨[16,12,12,12,12,11],0x1,0x0,4027⟩,
  ⟨[16,13,12,12,11,11],0x1,0x0,4071⟩,
  ⟨[16,13,12,12,12,10],0x1,0x0,4075⟩,
  ⟨[16,13,13,11,11,11],0x1,0x0,4091⟩,
  ⟨[16,13,13,12,11,10],0x1,0x0,4099⟩,
  ⟨[16,13,13,12,12,9],0x1,0x0,4103⟩]
def gateData362 : Array RowGate := #[
  ⟨[16,13,13,13,10,10],0x1,0x0,4110⟩,
  ⟨[16,13,13,13,11,9],0x1,0x0,4113⟩,
  ⟨[16,13,13,13,12,8],0x1,0x0,4117⟩,
  ⟨[16,13,13,13,13,7],0x1,0x0,4122⟩,
  ⟨[16,14,12,11,11,11],0x1,0x0,4159⟩,
  ⟨[16,14,12,12,11,10],0x1,0x0,4167⟩,
  ⟨[16,14,12,12,12,9],0x1,0x0,4171⟩,
  ⟨[16,14,13,11,11,10],0x1,0x0,4186⟩,
  ⟨[16,14,13,12,10,10],0x1,0x0,4191⟩,
  ⟨[16,14,13,12,11,9],0x1,0x0,4194⟩,
  ⟨[16,14,13,12,12,8],0x1,0x0,4198⟩,
  ⟨[16,14,13,13,10,9],0x1,0x0,4203⟩,
  ⟨[16,14,13,13,11,8],0x1,0x0,4206⟩,
  ⟨[16,14,13,13,12,7],0x1,0x0,4209⟩,
  ⟨[16,14,13,13,13,6],0x1,0x0,4212⟩,
  ⟨[16,14,14,11,10,10],0x1,0x0,4223⟩]
def gateData363 : Array RowGate := #[
  ⟨[16,14,14,11,11,9],0x1,0x0,4226⟩,
  ⟨[16,14,14,12,10,9],0x1,0x0,4231⟩,
  ⟨[16,14,14,12,11,8],0x1,0x0,4234⟩,
  ⟨[16,14,14,12,12,7],0x1,0x0,4237⟩,
  ⟨[16,14,14,13,9,9],0x1,0x0,4240⟩,
  ⟨[16,14,14,13,10,8],0x1,0x0,4241⟩,
  ⟨[16,14,14,13,11,7],0x1,0x0,4244⟩,
  ⟨[16,15,11,11,11,11],0x1,0x0,4277⟩,
  ⟨[16,15,12,11,11,10],0x1,0x0,4290⟩,
  ⟨[16,15,12,12,10,10],0x1,0x0,4295⟩,
  ⟨[16,15,12,12,11,9],0x1,0x0,4298⟩,
  ⟨[16,15,12,12,12,8],0x1,0x0,4301⟩,
  ⟨[16,15,13,11,10,10],0x1,0x0,4311⟩,
  ⟨[16,15,13,11,11,9],0x1,0x0,4314⟩,
  ⟨[16,15,13,12,10,9],0x1,0x0,4318⟩,
  ⟨[16,15,13,12,11,8],0x1,0x0,4321⟩]
def gateData364 : Array RowGate := #[
  ⟨[16,15,13,12,12,7],0x1,0x0,4323⟩,
  ⟨[16,15,13,13,9,9],0x1,0x0,4325⟩,
  ⟨[16,15,13,13,10,8],0x1,0x0,4326⟩,
  ⟨[16,15,13,13,11,7],0x1,0x0,4328⟩,
  ⟨[16,15,14,10,10,10],0x1,0x0,4336⟩,
  ⟨[16,15,14,11,10,9],0x1,0x0,4339⟩,
  ⟨[16,15,14,11,11,8],0x1,0x0,4342⟩,
  ⟨[16,15,14,12,9,9],0x1,0x0,4344⟩,
  ⟨[16,15,14,12,10,8],0x1,0x0,4345⟩,
  ⟨[16,15,14,12,11,7],0x1,0x0,4347⟩,
  ⟨[16,15,15,10,10,9],0x1,0x0,4356⟩,
  ⟨[16,15,15,11,9,9],0x1,0x0,4358⟩,
  ⟨[16,15,15,11,10,8],0x1,0x0,4359⟩,
  ⟨[16,15,15,11,11,7],0x1,0x0,4361⟩,
  ⟨[16,16,11,11,11,10],0x1,0x0,4385⟩,
  ⟨[16,16,12,11,10,10],0x1,0x0,4394⟩]
def gateData365 : Array RowGate := #[
  ⟨[16,16,12,11,11,9],0x1,0x0,4397⟩,
  ⟨[16,16,12,12,10,9],0x1,0x0,4400⟩,
  ⟨[16,16,12,12,11,8],0x1,0x0,4402⟩,
  ⟨[16,16,12,12,12,7],0x1,0x0,4403⟩,
  ⟨[16,16,13,10,10,10],0x1,0x0,4408⟩,
  ⟨[16,16,13,11,10,9],0x1,0x0,4411⟩,
  ⟨[16,16,13,11,11,8],0x1,0x0,4413⟩,
  ⟨[16,16,13,12,9,9],0x1,0x0,4414⟩,
  ⟨[16,16,13,12,10,8],0x1,0x0,4415⟩,
  ⟨[16,16,13,12,11,7],0x1,0x0,4416⟩,
  ⟨[16,16,14,10,10,9],0x1,0x0,4420⟩,
  ⟨[16,16,14,11,9,9],0x1,0x0,4421⟩,
  ⟨[16,16,14,11,10,8],0x1,0x0,4422⟩,
  ⟨[16,16,14,11,11,7],0x1,0x0,4423⟩,
  ⟨[16,16,15,10,9,9],0x1,0x0,4425⟩,
  ⟨[16,16,15,10,10,8],0x1,0x0,4426⟩]
def gateData366 : Array RowGate := #[
  ⟨[16,16,16,9,9,9],0x1,0x0,4428⟩,
  ⟨[17,12,12,12,11,11],0x1,0x0,4022⟩,
  ⟨[17,12,12,12,12,10],0x1,0x0,4026⟩,
  ⟨[17,13,12,11,11,11],0x1,0x0,4062⟩,
  ⟨[17,13,12,12,11,10],0x1,0x0,4070⟩,
  ⟨[17,13,12,12,12,9],0x1,0x0,4074⟩,
  ⟨[17,13,13,11,11,10],0x1,0x0,4090⟩,
  ⟨[17,13,13,12,10,10],0x1,0x0,4095⟩,
  ⟨[17,13,13,12,11,9],0x1,0x0,4098⟩,
  ⟨[17,13,13,12,12,8],0x1,0x0,4102⟩,
  ⟨[17,13,13,13,10,9],0x1,0x0,4109⟩,
  ⟨[17,13,13,13,11,8],0x1,0x0,4112⟩,
  ⟨[17,13,13,13,12,7],0x1,0x0,4116⟩,
  ⟨[17,13,13,13,13,6],0x1,0x0,4121⟩,
  ⟨[17,14,11,11,11,11],0x1,0x0,4145⟩,
  ⟨[17,14,12,11,11,10],0x1,0x0,4158⟩]
def gateData367 : Array RowGate := #[
  ⟨[17,14,12,12,10,10],0x1,0x0,4163⟩,
  ⟨[17,14,12,12,11,9],0x1,0x0,4166⟩,
  ⟨[17,14,12,12,12,8],0x1,0x0,4170⟩,
  ⟨[17,14,13,11,10,10],0x1,0x0,4182⟩,
  ⟨[17,14,13,11,11,9],0x1,0x0,4185⟩,
  ⟨[17,14,13,12,10,9],0x1,0x0,4190⟩,
  ⟨[17,14,13,12,11,8],0x1,0x0,4193⟩,
  ⟨[17,14,13,12,12,7],0x1,0x0,4197⟩,
  ⟨[17,14,13,13,9,9],0x1,0x0,4201⟩,
  ⟨[17,14,13,13,10,8],0x1,0x0,4202⟩,
  ⟨[17,14,13,13,11,7],0x1,0x0,4205⟩,
  ⟨[17,14,14,10,10,10],0x1,0x0,4219⟩,
  ⟨[17,14,14,11,10,9],0x1,0x0,4222⟩,
  ⟨[17,14,14,11,11,8],0x1,0x0,4225⟩,
  ⟨[17,14,14,12,9,9],0x1,0x0,4229⟩,
  ⟨[17,14,14,12,10,8],0x1,0x0,4230⟩]
def gateData368 : Array RowGate := #[
  ⟨[17,14,14,12,11,7],0x1,0x0,4233⟩,
  ⟨[17,15,11,11,11,10],0x1,0x0,4276⟩,
  ⟨[17,15,12,11,10,10],0x1,0x0,4286⟩,
  ⟨[17,15,12,11,11,9],0x1,0x0,4289⟩,
  ⟨[17,15,12,12,10,9],0x1,0x0,4294⟩,
  ⟨[17,15,12,12,11,8],0x1,0x0,4297⟩,
  ⟨[17,15,12,12,12,7],0x1,0x0,4300⟩,
  ⟨[17,15,13,10,10,10],0x1,0x0,4307⟩,
  ⟨[17,15,13,11,10,9],0x1,0x0,4310⟩,
  ⟨[17,15,13,11,11,8],0x1,0x0,4313⟩,
  ⟨[17,15,13,12,9,9],0x1,0x0,4316⟩,
  ⟨[17,15,13,12,10,8],0x1,0x0,4317⟩,
  ⟨[17,15,13,12,11,7],0x1,0x0,4320⟩,
  ⟨[17,15,14,10,10,9],0x1,0x0,4335⟩,
  ⟨[17,15,14,11,9,9],0x1,0x0,4337⟩,
  ⟨[17,15,14,11,10,8],0x1,0x0,4338⟩]
def gateData369 : Array RowGate := #[
  ⟨[17,15,14,11,11,7],0x1,0x0,4341⟩,
  ⟨[17,15,15,10,9,9],0x1,0x0,4354⟩,
  ⟨[17,15,15,10,10,8],0x1,0x0,4355⟩,
  ⟨[17,16,11,11,10,10],0x1,0x0,4381⟩,
  ⟨[17,16,11,11,11,9],0x1,0x0,4384⟩,
  ⟨[17,16,12,10,10,10],0x1,0x0,4390⟩,
  ⟨[17,16,12,11,10,9],0x1,0x0,4393⟩,
  ⟨[17,16,12,11,11,8],0x1,0x0,4396⟩,
  ⟨[17,16,12,12,9,9],0x1,0x0,4398⟩,
  ⟨[17,16,12,12,10,8],0x1,0x0,4399⟩,
  ⟨[17,16,12,12,11,7],0x1,0x0,4401⟩,
  ⟨[17,16,13,10,10,9],0x1,0x0,4407⟩,
  ⟨[17,16,13,11,9,9],0x1,0x0,4409⟩,
  ⟨[17,16,13,11,10,8],0x1,0x0,4410⟩,
  ⟨[17,16,13,11,11,7],0x1,0x0,4412⟩,
  ⟨[17,16,14,10,9,9],0x1,0x0,4418⟩]
def gateData370 : Array RowGate := #[
  ⟨[17,16,14,10,10,8],0x1,0x0,4419⟩,
  ⟨[17,16,15,9,9,9],0x1,0x0,4424⟩,
  ⟨[17,17,11,10,10,10],0x1,0x0,4444⟩,
  ⟨[17,17,11,11,10,9],0x1,0x0,4447⟩,
  ⟨[17,17,11,11,11,8],0x1,0x0,4449⟩,
  ⟨[17,17,12,10,10,9],0x1,0x0,4453⟩,
  ⟨[17,17,12,11,9,9],0x1,0x0,4454⟩,
  ⟨[17,17,12,11,10,8],0x1,0x0,4455⟩,
  ⟨[17,17,12,11,11,7],0x1,0x0,4456⟩,
  ⟨[17,17,13,10,9,9],0x1,0x0,4458⟩,
  ⟨[17,17,13,10,10,8],0x1,0x0,4459⟩,
  ⟨[17,17,14,9,9,9],0x1,0x0,4460⟩,
  ⟨[18,12,12,11,11,11],0x1,0x0,4013⟩,
  ⟨[18,12,12,12,11,10],0x1,0x0,4021⟩,
  ⟨[18,12,12,12,12,9],0x1,0x0,4025⟩,
  ⟨[18,13,11,11,11,11],0x1,0x0,4048⟩]
def gateData371 : Array RowGate := #[
  ⟨[18,13,12,11,11,10],0x1,0x0,4061⟩,
  ⟨[18,13,12,12,10,10],0x1,0x0,4066⟩,
  ⟨[18,13,12,12,11,9],0x1,0x0,4069⟩,
  ⟨[18,13,12,12,12,8],0x1,0x0,4073⟩,
  ⟨[18,13,13,11,10,10],0x1,0x0,4086⟩,
  ⟨[18,13,13,11,11,9],0x1,0x0,4089⟩,
  ⟨[18,13,13,12,10,9],0x1,0x0,4094⟩,
  ⟨[18,13,13,12,11,8],0x1,0x0,4097⟩,
  ⟨[18,13,13,12,12,7],0x1,0x0,4101⟩,
  ⟨[18,13,13,13,9,9],0x1,0x0,4107⟩,
  ⟨[18,13,13,13,10,8],0x1,0x0,4108⟩,
  ⟨[18,13,13,13,11,7],0x1,0x0,4111⟩,
  ⟨[18,14,11,11,11,10],0x1,0x0,4144⟩,
  ⟨[18,14,12,11,10,10],0x1,0x0,4154⟩,
  ⟨[18,14,12,11,11,9],0x1,0x0,4157⟩,
  ⟨[18,14,12,12,10,9],0x1,0x0,4162⟩]
def gateData372 : Array RowGate := #[
  ⟨[18,14,12,12,11,8],0x1,0x0,4165⟩,
  ⟨[18,14,12,12,12,7],0x1,0x0,4169⟩,
  ⟨[18,14,13,10,10,10],0x1,0x0,4178⟩,
  ⟨[18,14,13,11,10,9],0x1,0x0,4181⟩,
  ⟨[18,14,13,11,11,8],0x1,0x0,4184⟩,
  ⟨[18,14,13,12,9,9],0x1,0x0,4188⟩,
  ⟨[18,14,13,12,10,8],0x1,0x0,4189⟩,
  ⟨[18,14,13,12,11,7],0x1,0x0,4192⟩,
  ⟨[18,14,14,10,10,9],0x1,0x0,4218⟩,
  ⟨[18,14,14,11,9,9],0x1,0x0,4220⟩,
  ⟨[18,14,14,11,10,8],0x1,0x0,4221⟩,
  ⟨[18,14,14,11,11,7],0x1,0x0,4224⟩,
  ⟨[18,15,11,11,10,10],0x1,0x0,4272⟩,
  ⟨[18,15,11,11,11,9],0x1,0x0,4275⟩,
  ⟨[18,15,12,10,10,10],0x1,0x0,4282⟩,
  ⟨[18,15,12,11,10,9],0x1,0x0,4285⟩]
def gateData373 : Array RowGate := #[
  ⟨[18,15,12,11,11,8],0x1,0x0,4288⟩,
  ⟨[18,15,12,12,9,9],0x1,0x0,4292⟩,
  ⟨[18,15,12,12,10,8],0x1,0x0,4293⟩,
  ⟨[18,15,12,12,11,7],0x1,0x0,4296⟩,
  ⟨[18,15,13,10,10,9],0x1,0x0,4306⟩,
  ⟨[18,15,13,11,9,9],0x1,0x0,4308⟩,
  ⟨[18,15,13,11,10,8],0x1,0x0,4309⟩,
  ⟨[18,15,13,11,11,7],0x1,0x0,4312⟩,
  ⟨[18,15,14,10,9,9],0x1,0x0,4333⟩,
  ⟨[18,15,14,10,10,8],0x1,0x0,4334⟩,
  ⟨[18,15,15,9,9,9],0x1,0x0,4353⟩,
  ⟨[18,16,11,10,10,10],0x1,0x0,4377⟩,
  ⟨[18,16,11,11,10,9],0x1,0x0,4380⟩,
  ⟨[18,16,11,11,11,8],0x1,0x0,4383⟩,
  ⟨[18,16,12,10,10,9],0x1,0x0,4389⟩,
  ⟨[18,16,12,11,9,9],0x1,0x0,4391⟩]
def gateData374 : Array RowGate := #[
  ⟨[18,16,12,11,10,8],0x1,0x0,4392⟩,
  ⟨[18,16,12,11,11,7],0x1,0x0,4395⟩,
  ⟨[18,16,13,10,9,9],0x1,0x0,4405⟩,
  ⟨[18,16,13,10,10,8],0x1,0x0,4406⟩,
  ⟨[18,16,14,9,9,9],0x1,0x0,4417⟩,
  ⟨[18,17,10,10,10,10],0x1,0x0,4439⟩,
  ⟨[18,17,11,10,10,9],0x1,0x0,4443⟩,
  ⟨[18,17,11,11,9,9],0x1,0x0,4445⟩,
  ⟨[18,17,11,11,10,8],0x1,0x0,4446⟩,
  ⟨[18,17,11,11,11,7],0x1,0x0,4448⟩,
  ⟨[18,17,12,10,9,9],0x1,0x0,4451⟩,
  ⟨[18,17,12,10,10,8],0x1,0x0,4452⟩,
  ⟨[18,17,13,9,9,9],0x1,0x0,4457⟩,
  ⟨[18,18,10,10,10,9],0x1,0x0,4488⟩,
  ⟨[18,18,11,10,9,9],0x1,0x0,4490⟩,
  ⟨[18,18,11,10,10,8],0x1,0x0,4491⟩]
def gateData375 : Array RowGate := #[
  ⟨[18,18,12,9,9,9],0x1,0x0,4492⟩,
  ⟨[19,12,11,11,11,11],0x1,0x0,3999⟩,
  ⟨[19,12,12,11,11,10],0x1,0x0,4012⟩,
  ⟨[19,12,12,12,10,10],0x1,0x0,4017⟩,
  ⟨[19,12,12,12,11,9],0x1,0x0,4020⟩,
  ⟨[19,12,12,12,12,8],0x1,0x0,4024⟩,
  ⟨[19,13,11,11,11,10],0x1,0x0,4047⟩,
  ⟨[19,13,12,11,10,10],0x1,0x0,4057⟩,
  ⟨[19,13,12,11,11,9],0x1,0x0,4060⟩,
  ⟨[19,13,12,12,10,9],0x1,0x0,4065⟩,
  ⟨[19,13,12,12,11,8],0x1,0x0,4068⟩,
  ⟨[19,13,12,12,12,7],0x1,0x0,4072⟩,
  ⟨[19,13,13,10,10,10],0x1,0x0,4082⟩,
  ⟨[19,13,13,11,10,9],0x1,0x0,4085⟩,
  ⟨[19,13,13,11,11,8],0x1,0x0,4088⟩,
  ⟨[19,13,13,12,9,9],0x1,0x0,4092⟩]
def gateData376 : Array RowGate := #[
  ⟨[19,13,13,12,10,8],0x1,0x0,4093⟩,
  ⟨[19,13,13,12,11,7],0x1,0x0,4096⟩,
  ⟨[19,14,11,11,10,10],0x1,0x0,4140⟩,
  ⟨[19,14,11,11,11,9],0x1,0x0,4143⟩,
  ⟨[19,14,12,10,10,10],0x1,0x0,4150⟩,
  ⟨[19,14,12,11,10,9],0x1,0x0,4153⟩,
  ⟨[19,14,12,11,11,8],0x1,0x0,4156⟩,
  ⟨[19,14,12,12,9,9],0x1,0x0,4160⟩,
  ⟨[19,14,12,12,10,8],0x1,0x0,4161⟩,
  ⟨[19,14,12,12,11,7],0x1,0x0,4164⟩,
  ⟨[19,14,13,10,10,9],0x1,0x0,4177⟩,
  ⟨[19,14,13,11,9,9],0x1,0x0,4179⟩,
  ⟨[19,14,13,11,10,8],0x1,0x0,4180⟩,
  ⟨[19,14,13,11,11,7],0x1,0x0,4183⟩,
  ⟨[19,14,14,10,9,9],0x1,0x0,4216⟩,
  ⟨[19,14,14,10,10,8],0x1,0x0,4217⟩]
def gateData377 : Array RowGate := #[
  ⟨[19,15,11,10,10,10],0x1,0x0,4268⟩,
  ⟨[19,15,11,11,10,9],0x1,0x0,4271⟩,
  ⟨[19,15,11,11,11,8],0x1,0x0,4274⟩,
  ⟨[19,15,12,10,10,9],0x1,0x0,4281⟩,
  ⟨[19,15,12,11,9,9],0x1,0x0,4283⟩,
  ⟨[19,15,12,11,10,8],0x1,0x0,4284⟩,
  ⟨[19,15,12,11,11,7],0x1,0x0,4287⟩,
  ⟨[19,15,13,10,9,9],0x1,0x0,4304⟩,
  ⟨[19,15,13,10,10,8],0x1,0x0,4305⟩,
  ⟨[19,15,14,9,9,9],0x1,0x0,4332⟩,
  ⟨[19,16,10,10,10,10],0x1,0x0,4372⟩,
  ⟨[19,16,11,10,10,9],0x1,0x0,4376⟩,
  ⟨[19,16,11,11,9,9],0x1,0x0,4378⟩,
  ⟨[19,16,11,11,10,8],0x1,0x0,4379⟩,
  ⟨[19,16,11,11,11,7],0x1,0x0,4382⟩,
  ⟨[19,16,12,10,9,9],0x1,0x0,4387⟩]
def gateData378 : Array RowGate := #[
  ⟨[19,16,12,10,10,8],0x1,0x0,4388⟩,
  ⟨[19,16,13,9,9,9],0x1,0x0,4404⟩,
  ⟨[19,17,10,10,10,9],0x1,0x0,4438⟩,
  ⟨[19,17,11,10,9,9],0x1,0x0,4441⟩,
  ⟨[19,17,11,10,10,8],0x1,0x0,4442⟩,
  ⟨[19,17,12,9,9,9],0x1,0x0,4450⟩,
  ⟨[19,18,10,10,9,9],0x1,0x0,4486⟩,
  ⟨[19,18,10,10,10,8],0x1,0x0,4487⟩,
  ⟨[19,18,11,9,9,9],0x1,0x0,4489⟩,
  ⟨[19,19,10,9,9,9],0x1,0x0,4546⟩,
  ⟨[20,11,11,11,11,11],0x1,0x0,3979⟩,
  ⟨[20,12,11,11,11,10],0x1,0x0,3998⟩,
  ⟨[20,12,12,11,10,10],0x1,0x0,4008⟩,
  ⟨[20,12,12,11,11,9],0x1,0x0,4011⟩,
  ⟨[20,12,12,12,10,9],0x1,0x0,4016⟩,
  ⟨[20,12,12,12,11,8],0x1,0x0,4019⟩]
def gateData379 : Array RowGate := #[
  ⟨[20,12,12,12,12,7],0x1,0x0,4023⟩,
  ⟨[20,13,11,11,10,10],0x1,0x0,4043⟩,
  ⟨[20,13,11,11,11,9],0x1,0x0,4046⟩,
  ⟨[20,13,12,10,10,10],0x1,0x0,4053⟩,
  ⟨[20,13,12,11,10,9],0x1,0x0,4056⟩,
  ⟨[20,13,12,11,11,8],0x1,0x0,4059⟩,
  ⟨[20,13,12,12,9,9],0x1,0x0,4063⟩,
  ⟨[20,13,12,12,10,8],0x1,0x0,4064⟩,
  ⟨[20,13,12,12,11,7],0x1,0x0,4067⟩,
  ⟨[20,13,13,10,10,9],0x1,0x0,4081⟩,
  ⟨[20,13,13,11,9,9],0x1,0x0,4083⟩,
  ⟨[20,13,13,11,10,8],0x1,0x0,4084⟩,
  ⟨[20,13,13,11,11,7],0x1,0x0,4087⟩,
  ⟨[20,14,11,10,10,10],0x1,0x0,4136⟩,
  ⟨[20,14,11,11,10,9],0x1,0x0,4139⟩,
  ⟨[20,14,11,11,11,8],0x1,0x0,4142⟩]
def gateData380 : Array RowGate := #[
  ⟨[20,14,12,10,10,9],0x1,0x0,4149⟩,
  ⟨[20,14,12,11,9,9],0x1,0x0,4151⟩,
  ⟨[20,14,12,11,10,8],0x1,0x0,4152⟩,
  ⟨[20,14,12,11,11,7],0x1,0x0,4155⟩,
  ⟨[20,14,13,10,9,9],0x1,0x0,4175⟩,
  ⟨[20,14,13,10,10,8],0x1,0x0,4176⟩,
  ⟨[20,14,14,9,9,9],0x1,0x0,4215⟩,
  ⟨[20,15,10,10,10,10],0x1,0x0,4263⟩,
  ⟨[20,15,11,10,10,9],0x1,0x0,4267⟩,
  ⟨[20,15,11,11,9,9],0x1,0x0,4269⟩,
  ⟨[20,15,11,11,10,8],0x1,0x0,4270⟩,
  ⟨[20,15,11,11,11,7],0x1,0x0,4273⟩,
  ⟨[20,15,12,10,9,9],0x1,0x0,4279⟩,
  ⟨[20,15,12,10,10,8],0x1,0x0,4280⟩,
  ⟨[20,15,13,9,9,9],0x1,0x0,4303⟩,
  ⟨[20,16,10,10,10,9],0x1,0x0,4371⟩]
def gateData381 : Array RowGate := #[
  ⟨[20,16,11,10,9,9],0x1,0x0,4374⟩,
  ⟨[20,16,11,10,10,8],0x1,0x0,4375⟩,
  ⟨[20,16,12,9,9,9],0x1,0x0,4386⟩,
  ⟨[20,17,10,10,9,9],0x1,0x0,4436⟩,
  ⟨[20,17,10,10,10,8],0x1,0x0,4437⟩,
  ⟨[20,17,11,9,9,9],0x1,0x0,4440⟩,
  ⟨[20,18,10,9,9,9],0x1,0x0,4485⟩,
  ⟨[20,19,9,9,9,9],0x1,0x0,4545⟩,
  ⟨[21,11,11,11,11,10],0x1,0x0,3978⟩,
  ⟨[21,12,11,11,10,10],0x1,0x0,3994⟩,
  ⟨[21,12,11,11,11,9],0x1,0x0,3997⟩,
  ⟨[21,12,12,10,10,10],0x1,0x0,4004⟩,
  ⟨[21,12,12,11,10,9],0x1,0x0,4007⟩,
  ⟨[21,12,12,11,11,8],0x1,0x0,4010⟩,
  ⟨[21,12,12,12,9,9],0x1,0x0,4014⟩,
  ⟨[21,12,12,12,10,8],0x1,0x0,4015⟩]
def gateData382 : Array RowGate := #[
  ⟨[21,12,12,12,11,7],0x1,0x0,4018⟩,
  ⟨[21,13,11,10,10,10],0x1,0x0,4039⟩,
  ⟨[21,13,11,11,10,9],0x1,0x0,4042⟩,
  ⟨[21,13,11,11,11,8],0x1,0x0,4045⟩,
  ⟨[21,13,12,10,10,9],0x1,0x0,4052⟩,
  ⟨[21,13,12,11,9,9],0x1,0x0,4054⟩,
  ⟨[21,13,12,11,10,8],0x1,0x0,4055⟩,
  ⟨[21,13,12,11,11,7],0x1,0x0,4058⟩,
  ⟨[21,13,13,10,9,9],0x1,0x0,4079⟩,
  ⟨[21,13,13,10,10,8],0x1,0x0,4080⟩,
  ⟨[21,14,10,10,10,10],0x1,0x0,4131⟩,
  ⟨[21,14,11,10,10,9],0x1,0x0,4135⟩,
  ⟨[21,14,11,11,9,9],0x1,0x0,4137⟩,
  ⟨[21,14,11,11,10,8],0x1,0x0,4138⟩,
  ⟨[21,14,11,11,11,7],0x1,0x0,4141⟩,
  ⟨[21,14,12,10,9,9],0x1,0x0,4147⟩]
def gateData383 : Array RowGate := #[
  ⟨[21,14,12,10,10,8],0x1,0x0,4148⟩,
  ⟨[21,14,13,9,9,9],0x1,0x0,4174⟩,
  ⟨[21,15,10,10,10,9],0x1,0x0,4262⟩,
  ⟨[21,15,11,10,9,9],0x1,0x0,4265⟩,
  ⟨[21,15,11,10,10,8],0x1,0x0,4266⟩,
  ⟨[21,15,12,9,9,9],0x1,0x0,4278⟩,
  ⟨[21,16,10,10,9,9],0x1,0x0,4369⟩,
  ⟨[21,16,10,10,10,8],0x1,0x0,4370⟩,
  ⟨[21,16,11,9,9,9],0x1,0x0,4373⟩,
  ⟨[21,17,10,9,9,9],0x1,0x0,4435⟩,
  ⟨[21,18,9,9,9,9],0x1,0x0,4484⟩,
  ⟨[22,11,11,11,10,10],0x1,0x0,3974⟩,
  ⟨[22,11,11,11,11,9],0x1,0x0,3977⟩,
  ⟨[22,12,11,10,10,10],0x1,0x0,3990⟩,
  ⟨[22,12,11,11,10,9],0x1,0x0,3993⟩,
  ⟨[22,12,11,11,11,8],0x1,0x0,3996⟩]
def gateData384 : Array RowGate := #[
  ⟨[22,12,12,10,10,9],0x1,0x0,4003⟩,
  ⟨[22,12,12,11,9,9],0x1,0x0,4005⟩,
  ⟨[22,12,12,11,10,8],0x1,0x0,4006⟩,
  ⟨[22,12,12,11,11,7],0x1,0x0,4009⟩,
  ⟨[22,13,10,10,10,10],0x1,0x0,4034⟩,
  ⟨[22,13,11,10,10,9],0x1,0x0,4038⟩,
  ⟨[22,13,11,11,9,9],0x1,0x0,4040⟩,
  ⟨[22,13,11,11,10,8],0x1,0x0,4041⟩,
  ⟨[22,13,11,11,11,7],0x1,0x0,4044⟩,
  ⟨[22,13,12,10,9,9],0x1,0x0,4050⟩,
  ⟨[22,13,12,10,10,8],0x1,0x0,4051⟩,
  ⟨[22,13,13,9,9,9],0x1,0x0,4078⟩,
  ⟨[22,14,10,10,10,9],0x1,0x0,4130⟩,
  ⟨[22,14,11,10,9,9],0x1,0x0,4133⟩,
  ⟨[22,14,11,10,10,8],0x1,0x0,4134⟩,
  ⟨[22,14,12,9,9,9],0x1,0x0,4146⟩]
def gateData385 : Array RowGate := #[
  ⟨[22,15,10,10,9,9],0x1,0x0,4260⟩,
  ⟨[22,15,10,10,10,8],0x1,0x0,4261⟩,
  ⟨[22,15,11,9,9,9],0x1,0x0,4264⟩,
  ⟨[22,16,10,9,9,9],0x1,0x0,4368⟩,
  ⟨[22,17,9,9,9,9],0x1,0x0,4434⟩,
  ⟨[23,11,11,10,10,10],0x1,0x0,3970⟩,
  ⟨[23,11,11,11,10,9],0x1,0x0,3973⟩,
  ⟨[23,11,11,11,11,8],0x1,0x0,3976⟩,
  ⟨[23,12,10,10,10,10],0x1,0x0,3985⟩,
  ⟨[23,12,11,10,10,9],0x1,0x0,3989⟩,
  ⟨[23,12,11,11,9,9],0x1,0x0,3991⟩,
  ⟨[23,12,11,11,10,8],0x1,0x0,3992⟩,
  ⟨[23,12,11,11,11,7],0x1,0x0,3995⟩,
  ⟨[23,12,12,10,9,9],0x1,0x0,4001⟩,
  ⟨[23,12,12,10,10,8],0x1,0x0,4002⟩,
  ⟨[23,13,10,10,10,9],0x1,0x0,4033⟩]
def gateData386 : Array RowGate := #[
  ⟨[23,13,11,10,9,9],0x1,0x0,4036⟩,
  ⟨[23,13,11,10,10,8],0x1,0x0,4037⟩,
  ⟨[23,13,12,9,9,9],0x1,0x0,4049⟩,
  ⟨[23,14,10,10,9,9],0x1,0x0,4128⟩,
  ⟨[23,14,10,10,10,8],0x1,0x0,4129⟩,
  ⟨[23,14,11,9,9,9],0x1,0x0,4132⟩,
  ⟨[23,15,10,9,9,9],0x1,0x0,4259⟩,
  ⟨[23,16,9,9,9,9],0x1,0x0,4367⟩,
  ⟨[24,11,10,10,10,10],0x1,0x0,3965⟩,
  ⟨[24,11,11,10,10,9],0x1,0x0,3969⟩,
  ⟨[24,11,11,11,9,9],0x1,0x0,3971⟩,
  ⟨[24,11,11,11,10,8],0x1,0x0,3972⟩,
  ⟨[24,11,11,11,11,7],0x1,0x0,3975⟩,
  ⟨[24,12,10,10,10,9],0x1,0x0,3984⟩,
  ⟨[24,12,11,10,9,9],0x1,0x0,3987⟩,
  ⟨[24,12,11,10,10,8],0x1,0x0,3988⟩]
def gateData387 : Array RowGate := #[
  ⟨[24,12,12,9,9,9],0x1,0x0,4000⟩,
  ⟨[24,13,10,10,9,9],0x1,0x0,4031⟩,
  ⟨[24,13,10,10,10,8],0x1,0x0,4032⟩,
  ⟨[24,13,11,9,9,9],0x1,0x0,4035⟩,
  ⟨[24,14,10,9,9,9],0x1,0x0,4127⟩,
  ⟨[24,15,9,9,9,9],0x1,0x0,4258⟩,
  ⟨[25,10,10,10,10,10],0x1,0x0,3959⟩,
  ⟨[25,11,10,10,10,9],0x1,0x0,3964⟩,
  ⟨[25,11,11,10,9,9],0x1,0x0,3967⟩,
  ⟨[25,11,11,10,10,8],0x1,0x0,3968⟩,
  ⟨[25,12,10,10,9,9],0x1,0x0,3982⟩,
  ⟨[25,12,10,10,10,8],0x1,0x0,3983⟩,
  ⟨[25,12,11,9,9,9],0x1,0x0,3986⟩,
  ⟨[25,13,10,9,9,9],0x1,0x0,4030⟩,
  ⟨[25,14,9,9,9,9],0x1,0x0,4126⟩,
  ⟨[26,10,10,10,10,9],0x1,0x0,3958⟩]
def gateData388 : Array RowGate := #[
  ⟨[26,11,10,10,9,9],0x1,0x0,3962⟩,
  ⟨[26,11,10,10,10,8],0x1,0x0,3963⟩,
  ⟨[26,11,11,9,9,9],0x1,0x0,3966⟩,
  ⟨[26,12,10,9,9,9],0x1,0x0,3981⟩,
  ⟨[26,13,9,9,9,9],0x1,0x0,4029⟩,
  ⟨[27,10,10,10,9,9],0x1,0x0,3956⟩,
  ⟨[27,10,10,10,10,8],0x1,0x0,3957⟩,
  ⟨[27,11,10,9,9,9],0x1,0x0,3961⟩,
  ⟨[27,12,9,9,9,9],0x1,0x0,3980⟩,
  ⟨[28,10,10,9,9,9],0x1,0x0,3955⟩,
  ⟨[28,11,9,9,9,9],0x1,0x0,3960⟩,
  ⟨[29,10,9,9,9,9],0x1,0x0,3954⟩,
  ⟨[30,9,9,9,9,9],0x1,0x0,3953⟩,
  ⟨[9,9,9,9,9,9,9],0x1,0x0,5628⟩,
  ⟨[10,9,9,9,9,9,9],0x1,0x0,5628⟩,
  ⟨[10,10,9,9,9,9,9],0x1,0x0,5629⟩]
def gateData389 : Array RowGate := #[
  ⟨[11,11,11,11,11,10,10],0x1,0x0,5657⟩,
  ⟨[11,11,11,11,11,11,9],0x1,0x0,5660⟩,
  ⟨[12,11,11,11,10,10,10],0x1,0x0,5653⟩,
  ⟨[12,11,11,11,11,10,9],0x1,0x0,5656⟩,
  ⟨[12,11,11,11,11,11,8],0x1,0x0,5659⟩,
  ⟨[12,12,11,10,10,10,10],0x1,0x0,5673⟩,
  ⟨[12,12,11,11,10,10,9],0x1,0x0,5677⟩,
  ⟨[12,12,11,11,11,9,9],0x1,0x0,5678⟩,
  ⟨[12,12,11,11,11,10,8],0x1,0x0,5679⟩,
  ⟨[12,12,11,11,11,11,7],0x1,0x0,5680⟩,
  ⟨[12,12,12,10,10,10,9],0x1,0x0,5685⟩,
  ⟨[12,12,12,11,10,9,9],0x1,0x0,5687⟩,
  ⟨[12,12,12,11,10,10,8],0x1,0x0,5688⟩,
  ⟨[12,12,12,12,9,9,9],0x1,0x0,5689⟩,
  ⟨[13,11,11,10,10,10,10],0x1,0x0,5648⟩,
  ⟨[13,11,11,11,10,10,9],0x1,0x0,5652⟩]
def gateData390 : Array RowGate := #[
  ⟨[13,11,11,11,11,9,9],0x1,0x0,5654⟩,
  ⟨[13,11,11,11,11,10,8],0x1,0x0,5655⟩,
  ⟨[13,11,11,11,11,11,7],0x1,0x0,5658⟩,
  ⟨[13,12,10,10,10,10,10],0x1,0x0,5667⟩,
  ⟨[13,12,11,10,10,10,9],0x1,0x0,5672⟩,
  ⟨[13,12,11,11,10,9,9],0x1,0x0,5675⟩,
  ⟨[13,12,11,11,10,10,8],0x1,0x0,5676⟩,
  ⟨[13,12,12,10,10,9,9],0x1,0x0,5683⟩,
  ⟨[13,12,12,10,10,10,8],0x1,0x0,5684⟩,
  ⟨[13,12,12,11,9,9,9],0x1,0x0,5686⟩,
  ⟨[13,13,10,10,10,10,9],0x1,0x0,5695⟩,
  ⟨[13,13,11,10,10,9,9],0x1,0x0,5698⟩,
  ⟨[13,13,11,10,10,10,8],0x1,0x0,5699⟩,
  ⟨[13,13,11,11,9,9,9],0x1,0x0,5700⟩,
  ⟨[13,13,12,10,9,9,9],0x1,0x0,5702⟩,
  ⟨[13,13,13,9,9,9,9],0x1,0x0,5703⟩]
def gateData391 : Array RowGate := #[
  ⟨[14,11,10,10,10,10,10],0x1,0x0,5642⟩,
  ⟨[14,11,11,10,10,10,9],0x1,0x0,5647⟩,
  ⟨[14,11,11,11,10,9,9],0x1,0x0,5650⟩,
  ⟨[14,11,11,11,10,10,8],0x1,0x0,5651⟩,
  ⟨[14,12,10,10,10,10,9],0x1,0x0,5666⟩,
  ⟨[14,12,11,10,10,9,9],0x1,0x0,5670⟩,
  ⟨[14,12,11,10,10,10,8],0x1,0x0,5671⟩,
  ⟨[14,12,11,11,9,9,9],0x1,0x0,5674⟩,
  ⟨[14,12,12,10,9,9,9],0x1,0x0,5682⟩,
  ⟨[14,13,10,10,10,9,9],0x1,0x0,5693⟩,
  ⟨[14,13,10,10,10,10,8],0x1,0x0,5694⟩,
  ⟨[14,13,11,10,9,9,9],0x1,0x0,5697⟩,
  ⟨[14,13,12,9,9,9,9],0x1,0x0,5701⟩,
  ⟨[14,14,10,10,9,9,9],0x1,0x0,5709⟩,
  ⟨[14,14,11,9,9,9,9],0x1,0x0,5710⟩,
  ⟨[15,10,10,10,10,10,10],0x1,0x0,5635⟩]
def gateData392 : Array RowGate := #[
  ⟨[15,11,10,10,10,10,9],0x1,0x0,5641⟩,
  ⟨[15,11,11,10,10,9,9],0x1,0x0,5645⟩,
  ⟨[15,11,11,10,10,10,8],0x1,0x0,5646⟩,
  ⟨[15,11,11,11,9,9,9],0x1,0x0,5649⟩,
  ⟨[15,12,10,10,10,9,9],0x1,0x0,5664⟩,
  ⟨[15,12,10,10,10,10,8],0x1,0x0,5665⟩,
  ⟨[15,12,11,10,9,9,9],0x1,0x0,5669⟩,
  ⟨[15,12,12,9,9,9,9],0x1,0x0,5681⟩,
  ⟨[15,13,10,10,9,9,9],0x1,0x0,5692⟩,
  ⟨[15,13,11,9,9,9,9],0x1,0x0,5696⟩,
  ⟨[15,14,10,9,9,9,9],0x1,0x0,5708⟩,
  ⟨[15,15,9,9,9,9,9],0x1,0x0,5733⟩,
  ⟨[16,10,10,10,10,10,9],0x1,0x0,5634⟩,
  ⟨[16,11,10,10,10,9,9],0x1,0x0,5639⟩,
  ⟨[16,11,10,10,10,10,8],0x1,0x0,5640⟩,
  ⟨[16,11,11,10,9,9,9],0x1,0x0,5644⟩]
def gateData393 : Array RowGate := #[
  ⟨[16,12,10,10,9,9,9],0x1,0x0,5663⟩,
  ⟨[16,12,11,9,9,9,9],0x1,0x0,5668⟩,
  ⟨[16,13,10,9,9,9,9],0x1,0x0,5691⟩,
  ⟨[16,14,9,9,9,9,9],0x1,0x0,5707⟩,
  ⟨[17,10,10,10,10,9,9],0x1,0x0,5632⟩,
  ⟨[17,10,10,10,10,10,8],0x1,0x0,5633⟩,
  ⟨[17,11,10,10,9,9,9],0x1,0x0,5638⟩,
  ⟨[17,11,11,9,9,9,9],0x1,0x0,5643⟩,
  ⟨[17,12,10,9,9,9,9],0x1,0x0,5662⟩,
  ⟨[17,13,9,9,9,9,9],0x1,0x0,5690⟩,
  ⟨[18,10,10,10,9,9,9],0x1,0x0,5631⟩,
  ⟨[18,11,10,9,9,9,9],0x1,0x0,5637⟩,
  ⟨[18,12,9,9,9,9,9],0x1,0x0,5661⟩,
  ⟨[19,10,10,9,9,9,9],0x1,0x0,5630⟩,
  ⟨[19,11,9,9,9,9,9],0x1,0x0,5636⟩,
  ⟨[20,10,9,9,9,9,9],0x1,0x0,5629⟩]
def gateData394 : Array RowGate := #[
  ⟨[21,9,9,9,9,9,9],0x1,0x0,5628⟩,
  ⟨[10,10,10,9,9,9,9,9],0x1,0x0,6223⟩,
  ⟨[11,10,9,9,9,9,9,9],0x1,0x0,6222⟩,
  ⟨[12,9,9,9,9,9,9,9],0x1,0x0,6221⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168,gateData169,gateData170,gateData171,gateData172,gateData173,gateData174,gateData175,gateData176,gateData177,gateData178,gateData179,gateData180,gateData181,gateData182,gateData183,gateData184,gateData185,gateData186,gateData187,gateData188,gateData189,gateData190,gateData191,gateData192,gateData193,gateData194,gateData195,gateData196,gateData197,gateData198,gateData199,gateData200,gateData201,gateData202,gateData203,gateData204,gateData205,gateData206,gateData207,gateData208,gateData209,gateData210,gateData211,gateData212,gateData213,gateData214,gateData215,gateData216,gateData217,gateData218,gateData219,gateData220,gateData221,gateData222,gateData223,gateData224,gateData225,gateData226,gateData227,gateData228,gateData229,gateData230,gateData231,gateData232,gateData233,gateData234,gateData235,gateData236,gateData237,gateData238,gateData239,gateData240,gateData241,gateData242,gateData243,gateData244,gateData245,gateData246,gateData247,gateData248,gateData249,gateData250,gateData251,gateData252,gateData253,gateData254,gateData255,gateData256,gateData257,gateData258,gateData259,gateData260,gateData261,gateData262,gateData263,gateData264,gateData265,gateData266,gateData267,gateData268,gateData269,gateData270,gateData271,gateData272,gateData273,gateData274,gateData275,gateData276,gateData277,gateData278,gateData279,gateData280,gateData281,gateData282,gateData283,gateData284,gateData285,gateData286,gateData287,gateData288,gateData289,gateData290,gateData291,gateData292,gateData293,gateData294,gateData295,gateData296,gateData297,gateData298,gateData299,gateData300,gateData301,gateData302,gateData303,gateData304,gateData305,gateData306,gateData307,gateData308,gateData309,gateData310,gateData311,gateData312,gateData313,gateData314,gateData315,gateData316,gateData317,gateData318,gateData319,gateData320,gateData321,gateData322,gateData323,gateData324,gateData325,gateData326,gateData327,gateData328,gateData329,gateData330,gateData331,gateData332,gateData333,gateData334,gateData335,gateData336,gateData337,gateData338,gateData339,gateData340,gateData341,gateData342,gateData343,gateData344,gateData345,gateData346,gateData347,gateData348,gateData349,gateData350,gateData351,gateData352,gateData353,gateData354,gateData355,gateData356,gateData357,gateData358,gateData359,gateData360,gateData361,gateData362,gateData363,gateData364,gateData365,gateData366,gateData367,gateData368,gateData369,gateData370,gateData371,gateData372,gateData373,gateData374,gateData375,gateData376,gateData377,gateData378,gateData379,gateData380,gateData381,gateData382,gateData383,gateData384,gateData385,gateData386,gateData387,gateData388,gateData389,gateData390,gateData391,gateData392,gateData393,gateData394]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 6308
def origins : ℕ → List ℕ
  | 2 => [410]
  | 3 => [1696,1684,1672,1659,1646,1632,1618,1603,1588,1572,1556,1539,409]
  | 4 => [3628,3575,3517,3453,3383,3310,3241,3178,1742,3509,3445,3375,3302,3233,3170,1734,3366,3293,3224,3161,3109,1725,3215,3152,3100,1716,3090,3050,1706,1695,1683,1671,1658,1645,1631,1617,1602,1587,1571,1555,1538,408]
  | 5 => [5223,5133,5034,4930,4829,4738,3882,5020,4912,4808,4717,3861,4790,4695,4628,3836,4606,3807,3774,3736,3694,3647,3594,3536,3472,3402,3329,1761,4894,4784,4689,4622,3830,4673,4600,3801,4544,3768,3730,3688,3641,3588,3530,3466,3396,3323,3254,1755,4580,4538,3762,3724,3682,3635,3582,3524,3460,3390,3317,3248,1749,3675,3627,3574,3516,3452,3382,3309,3240,3177,1741,3567,3508,3444,3374,3301,3232,3169,1733,3436,3365,3292,3223,3160,3108,1724,3284,3214,3151,3099,1715,3142,3089,3049,1705,3040,1694,1682,1670,1657,1644,1630,1616,1601,1586,1570,1554,1537,1522,407]
  | 6 => [5869,5806,5771,5519,5757,5484,5443,5394,5333,5262,5176,5080,4976,3928,5732,5435,5383,5322,5251,5165,5069,4965,4864,3917,5311,5237,5151,5055,4951,4850,3903,5137,5038,4934,4833,4742,3886,4916,4812,4721,3865,4699,4632,3840,3811,3778,3740,3698,3651,3598,3540,3476,3406,3333,1765,5372,5307,5233,5147,5051,4947,4846,3899,5222,5132,5033,4929,4828,4737,3881,5019,4911,4807,4716,3860,4789,4694,4627,3835,4605,3806,3773,3735,3693,3646,3593,3535,3471,3401,3328,1760,5119,5014,4906,4802,4711,3855,4893,4783,4688,4621,3829,4672,4599,3800,4543,3767,3729,3687,3640,3587,3529,3465,3395,3322,3253,1754,4768,4667,4594,3795,4579,4537,3761,3723,3681,3634,3581,3523,3459,3389,3316,3247,1748,4519,3717,3674,3626,3573,3515,3451,3381,3308,3239,3176,1740,3620,3566,3507,3443,3373,3300,3231,3168,1732,3500,3435,3364,3291,3222,3159,3107,1723,3357,3283,3213,3150,3098,1714,3205,3141,3088,3048,1704,3080,3039,1693,3002,1681,1669,1656,1643,1629,1615,1600,1585,1569,1553,1536,1521,406]
  | 7 => [6242,6233,6188,6172,6152,6126,6091,6046,5993,5615,6147,6119,6083,6038,5985,5928,5607,6076,6029,5975,5918,5597,5963,5904,5853,5582,5837,5563,5537,5505,5464,5415,5354,5283,5197,5101,3949,6112,6072,6025,5971,5914,5593,6017,5959,5900,5849,5578,5888,5833,5559,5785,5533,5501,5460,5411,5350,5279,5193,5097,3945,5947,5882,5827,5553,5814,5779,5527,5495,5454,5405,5344,5273,5187,5091,4987,3939,5760,5487,5446,5397,5336,5265,5179,5083,4979,3931,5386,5325,5254,5168,5072,4968,4867,3920,5240,5154,5058,4954,4853,3906,5041,4937,4836,4745,3889,4815,4724,3868,4635,3843,3814,3781,3743,3701,3654,3601,3543,3479,3409,1768,6064,6011,5953,5894,5843,5572,5944,5879,5824,5550,5811,5776,5524,5492,5451,5402,5341,5270,5184,5088,4984,3936,5868,5805,5770,5518,5756,5483,5442,5393,5332,5261,5175,5079,4975,3927,5731,5434,5382,5321,5250,5164,5068,4964,4863,3916,5310,5236,5150,5054,4950,4849,3902,5136,5037,4933,4832,4741,3885,4915,4811,4720,3864,4698,4631,3839,3810,3777,3739,3697,3650,3597,3539,3475,3405,3332,1764,5795,5749,5476,5728,5431,5379,5318,5247,5161,5065,4961,4860,3913,5371,5306,5232,5146,5050,4946,4845,3898,5221,5131,5032,4928,4827,4736,3880,5018,4910,4806,4715,3859,4788,4693,4626,3834,4604,3805,3772,3734,3692,3645,3592,3534,3470,3400,3327,1759,5297,5217,5127,5028,4924,4823,4732,3876,5118,5013,4905,4801,4710,3854,4892,4782,4687,4620,3828,4671,4598,3799,4542,3766,3728,3686,3639,3586,3528,3464,3394,3321,3252,1753,5002,4888,4778,4683,4616,3824,4767,4666,4593,3794,4578,4536,3760,3722,3680,3633,3580,3522,3458,3388,3315,3246,1747,4653,4573,4531,3755,4518,3716,3673,3625,3572,3514,3450,3380,3307,3238,3175,1739,4483,3668,3619,3565,3506,3442,3372,3299,3230,3167,1731,3559,3499,3434,3363,3290,3221,3158,3106,1722,3428,3356,3282,3212,3149,3097,1713,3275,3204,3140,3087,3047,1703,3133,3079,3038,1692,3030,3001,1680,1668,1655,1642,1628,1614,1599,1584,1568,1552,1535,1520,1506,405]
  | 8 => [6293,6286,6277,6266,6214,6274,6262,6252,6209,6248,6203,6194,6180,6161,6135,6100,6055,5624,6259,6246,6201,6236,6191,6177,6158,6132,6097,6052,5999,5621,6174,6154,6128,6093,6048,5995,5617,6121,6085,6040,5987,5930,5609,6031,5977,5920,5599,5906,5855,5584,5565,5539,5507,5466,5417,5356,5285,5199,3951,6241,6232,6187,6171,6151,6125,6090,6045,5992,5614,6146,6118,6082,6037,5984,5927,5606,6075,6028,5974,5917,5596,5962,5903,5852,5581,5836,5562,5536,5504,5463,5414,5353,5282,5196,5100,3948,6111,6071,6024,5970,5913,5592,6016,5958,5899,5848,5577,5887,5832,5558,5784,5532,5500,5459,5410,5349,5278,5192,5096,3944,5946,5881,5826,5552,5813,5778,5526,5494,5453,5404,5343,5272,5186,5090,4986,3938,5759,5486,5445,5396,5335,5264,5178,5082,4978,3930,5385,5324,5253,5167,5071,4967,4866,3919,5239,5153,5057,4953,4852,3905,5040,4936,4835,4744,3888,4814,4723,3867,4634,3842,3813,3780,3742,3700,3653,3600,3542,3478,3408,1767,6228,6167,6143,6115,6079,6034,5981,5924,5603,6109,6069,6022,5968,5911,5590,6014,5956,5897,5846,5575,5885,5830,5556,5782,5530,5498,5457,5408,5347,5276,5190,5094,3942,6063,6010,5952,5893,5842,5571,5943,5878,5823,5549,5810,5775,5523,5491,5450,5401,5340,5269,5183,5087,4983,3935,5867,5804,5769,5517,5755,5482,5441,5392,5331,5260,5174,5078,4974,3926,5730,5433,5381,5320,5249,5163,5067,4963,4862,3915,5309,5235,5149,5053,4949,4848,3901,5135,5036,4932,4831,4740,3884,4914,4810,4719,3863,4697,4630,3838,3809,3776,3738,3696,3649,3596,3538,3474,3404,3331,1763,6005,5939,5874,5819,5545,5865,5802,5767,5515,5753,5480,5439,5390,5329,5258,5172,5076,4972,3924,5794,5748,5475,5727,5430,5378,5317,5246,5160,5064,4960,4859,3912,5370,5305,5231,5145,5049,4945,4844,3897,5220,5130,5031,4927,4826,4735,3879,5017,4909,4805,4714,3858,4787,4692,4625,3833,4603,3804,3771,3733,3691,3644,3591,3533,3469,3399,3326,1758,5740,5721,5424,5367,5302,5228,5142,5046,4942,4841,3894,5296,5216,5126,5027,4923,4822,4731,3875,5117,5012,4904,4800,4709,3853,4891,4781,4686,4619,3827,4670,4597,3798,4541,3765,3727,3685,3638,3585,3527,3463,3393,3320,3251,1752,5209,5114,5009,4901,4797,4706,3850,5001,4887,4777,4682,4615,3823,4766,4665,4592,3793,4577,4535,3759,3721,3679,3632,3579,3521,3457,3387,3314,3245,1746,4878,4762,4661,4588,3789,4652,4572,4530,3754,4517,3715,3672,3624,3571,3513,3449,3379,3306,3237,3174,1738,4561,4513,3711,4482,3667,3618,3564,3505,3441,3371,3298,3229,3166,1730,3613,3558,3498,3433,3362,3289,3220,3157,3105,1721,3493,3427,3355,3281,3211,3148,3096,1712,3349,3274,3203,3139,3086,3046,1702,3197,3132,3078,3037,1691,3071,3029,3000,1679,2993,1667,1654,1641,1627,1613,1598,1583,1567,1551,1534,1519,1505,404]
  | 9 => [6307,6306,6304,6305,6303,6302,6300,6297,6291,6283,6220,6301,6299,6296,6290,6282,6219,6295,6289,6281,6270,6218,6279,6268,6216,6255,6212,6206,6197,6183,6164,6138,6103,5627,6298,6294,6288,6280,6269,6217,6287,6278,6267,6215,6264,6254,6211,6205,6196,6182,6163,6137,6102,6057,5626,6275,6263,6253,6210,6249,6204,6195,6181,6162,6136,6101,6056,5625,6237,6192,6178,6159,6133,6098,6053,6000,5622,6155,6129,6094,6049,5996,5618,6086,6041,5988,5931,5610,5978,5921,5600,5856,5585,5566,5540,5508,5467,5418,5357,5286,5200,3952,6292,6285,6276,6265,6213,6273,6261,6251,6208,6247,6202,6193,6179,6160,6134,6099,6054,5623,6258,6245,6200,6235,6190,6176,6157,6131,6096,6051,5998,5620,6173,6153,6127,6092,6047,5994,5616,6120,6084,6039,5986,5929,5608,6030,5976,5919,5598,5905,5854,5583,5564,5538,5506,5465,5416,5355,5284,5198,3950,6240,6231,6186,6170,6150,6124,6089,6044,5991,5613,6145,6117,6081,6036,5983,5926,5605,6074,6027,5973,5916,5595,5961,5902,5851,5580,5835,5561,5535,5503,5462,5413,5352,5281,5195,5099,3947,6110,6070,6023,5969,5912,5591,6015,5957,5898,5847,5576,5886,5831,5557,5783,5531,5499,5458,5409,5348,5277,5191,5095,3943,5945,5880,5825,5551,5812,5777,5525,5493,5452,5403,5342,5271,5185,5089,4985,3937,5758,5485,5444,5395,5334,5263,5177,5081,4977,3929,5384,5323,5252,5166,5070,4966,4865,3918,5238,5152,5056,4952,4851,3904,5039,4935,4834,4743,3887,4813,4722,3866,4633,3841,3812,3779,3741,3699,3652,3599,3541,3477,3407,1766,6284,6272,6260,6250,6207,6257,6244,6199,6234,6189,6175,6156,6130,6095,6050,5997,5619,6239,6230,6185,6169,6149,6123,6088,6043,5990,5612,6144,6116,6080,6035,5982,5925,5604,6073,6026,5972,5915,5594,5960,5901,5850,5579,5834,5560,5534,5502,5461,5412,5351,5280,5194,5098,3946,6227,6166,6142,6114,6078,6033,5980,5923,5602,6108,6068,6021,5967,5910,5589,6013,5955,5896,5845,5574,5884,5829,5555,5781,5529,5497,5456,5407,5346,5275,5189,5093,3941,6062,6009,5951,5892,5841,5570,5942,5877,5822,5548,5809,5774,5522,5490,5449,5400,5339,5268,5182,5086,4982,3934,5866,5803,5768,5516,5754,5481,5440,5391,5330,5259,5173,5077,4973,3925,5729,5432,5380,5319,5248,5162,5066,4962,4861,3914,5308,5234,5148,5052,4948,4847,3900,5134,5035,4931,4830,4739,3883,4913,4809,4718,3862,4696,4629,3837,3808,3775,3737,3695,3648,3595,3537,3473,3403,3330,1762,6225,6140,6106,6066,6019,5965,5908,5587,6061,6008,5950,5891,5840,5569,5941,5876,5821,5547,5808,5773,5521,5489,5448,5399,5338,5267,5181,5085,4981,3933,6004,5938,5873,5818,5544,5864,5801,5766,5514,5752,5479,5438,5389,5328,5257,5171,5075,4971,3923,5793,5747,5474,5726,5429,5377,5316,5245,5159,5063,4959,4858,3911,5369,5304,5230,5144,5048,4944,4843,3896,5219,5129,5030,4926,4825,4734,3878,5016,4908,4804,4713,3857,4786,4691,4624,3832,4602,3803,3770,3732,3690,3643,3590,3532,3468,3398,3325,1757,5934,5861,5798,5763,5511,5791,5745,5472,5724,5427,5375,5314,5243,5157,5061,4957,4856,3909,5739,5720,5423,5366,5301,5227,5141,5045,4941,4840,3893,5295,5215,5125,5026,4922,4821,4730,3874,5116,5011,4903,4799,4708,3852,4890,4780,4685,4618,3826,4669,4596,3797,4540,3764,3726,3684,3637,3584,3526,3462,3392,3319,3250,1751,5715,5362,5293,5213,5123,5024,4920,4819,4728,3872,5208,5113,5008,4900,4796,4705,3849,5000,4886,4776,4681,4614,3822,4765,4664,4591,3792,4576,4534,3758,3720,3678,3631,3578,3520,3456,3386,3313,3244,1745,5107,4997,4883,4773,4678,4611,3819,4877,4761,4660,4587,3788,4651,4571,4529,3753,4516,3714,3671,3623,3570,3512,3448,3378,3305,3236,3173,1737,4754,4648,4568,4526,3750,4560,4512,3710,4481,3666,3617,3563,3504,3440,3370,3297,3228,3165,1729,4503,4477,3662,3612,3557,3497,3432,3361,3288,3219,3156,3104,1720,3553,3492,3426,3354,3280,3210,3147,3095,1711,3421,3348,3273,3202,3138,3085,3045,1701,3268,3196,3131,3077,3036,1690,3125,3070,3028,2999,1678,3022,2992,1666,2962,1653,1640,1626,1612,1597,1582,1566,1550,1533,1518,1504,1492,403]
  | 10 => [6271,6256,6243,6198,6238,6229,6184,6168,6148,6122,6087,6042,5989,5611,6226,6165,6141,6113,6077,6032,5979,5922,5601,6107,6067,6020,5966,5909,5588,6012,5954,5895,5844,5573,5883,5828,5554,5780,5528,5496,5455,5406,5345,5274,5188,5092,3940,6224,6139,6105,6065,6018,5964,5907,5586,6060,6007,5949,5890,5839,5568,5940,5875,5820,5546,5807,5772,5520,5488,5447,5398,5337,5266,5180,5084,4980,3932,6003,5937,5872,5817,5543,5863,5800,5765,5513,5751,5478,5437,5388,5327,5256,5170,5074,4970,3922,5792,5746,5473,5725,5428,5376,5315,5244,5158,5062,4958,4857,3910,5368,5303,5229,5143,5047,4943,4842,3895,5218,5128,5029,4925,4824,4733,3877,5015,4907,4803,4712,3856,4785,4690,4623,3831,4601,3802,3769,3731,3689,3642,3589,3531,3467,3397,3324,1756,6104,6059,6006,5948,5889,5838,5567,6002,5936,5871,5816,5542,5862,5799,5764,5512,5750,5477,5436,5387,5326,5255,5169,5073,4969,3921,5933,5860,5797,5762,5510,5790,5744,5471,5723,5426,5374,5313,5242,5156,5060,4956,4855,3908,5738,5719,5422,5365,5300,5226,5140,5044,4940,4839,3892,5294,5214,5124,5025,4921,4820,4729,3873,5115,5010,4902,4798,4707,3851,4889,4779,4684,4617,3825,4668,4595,3796,4539,3763,3725,3683,3636,3583,3525,3461,3391,3318,3249,1750,5858,5788,5742,5469,5737,5718,5421,5364,5299,5225,5139,5043,4939,4838,3891,5714,5361,5292,5212,5122,5023,4919,4818,4727,3871,5207,5112,5007,4899,4795,4704,3848,4999,4885,4775,4680,4613,3821,4764,4663,4590,3791,4575,4533,3757,3719,3677,3630,3577,3519,3455,3385,3312,3243,1744,5706,5289,5205,5110,5005,4897,4793,4702,3846,5106,4996,4882,4772,4677,4610,3818,4876,4760,4659,4586,3787,4650,4570,4528,3752,4515,3713,3670,3622,3569,3511,3447,3377,3304,3235,3172,1736,4992,4874,4758,4657,4584,3785,4753,4647,4567,4525,3749,4559,4511,3709,4480,3665,3616,3562,3503,3439,3369,3296,3227,3164,1728,4641,4556,4508,3706,4502,4476,3661,3611,3556,3496,3431,3360,3287,3218,3155,3103,1719,4469,3608,3552,3491,3425,3353,3279,3209,3146,3094,1710,3487,3420,3347,3272,3201,3137,3084,3044,1700,3343,3267,3195,3130,3076,3035,1689,3190,3124,3069,3027,2998,1677,3064,3021,2991,1665,2985,2961,1652,1639,1625,1611,1596,1581,1565,1549,1532,1517,1503,1491,402]
  | 11 => [6058,6001,5935,5870,5815,5541,5932,5859,5796,5761,5509,5789,5743,5470,5722,5425,5373,5312,5241,5155,5059,4955,4854,3907,5857,5787,5741,5468,5736,5717,5420,5363,5298,5224,5138,5042,4938,4837,3890,5713,5360,5291,5211,5121,5022,4918,4817,4726,3870,5206,5111,5006,4898,4794,4703,3847,4998,4884,4774,4679,4612,3820,4763,4662,4589,3790,4574,4532,3756,3718,3676,3629,3576,3518,3454,3384,3311,3242,1743,5786,5735,5716,5419,5712,5359,5290,5210,5120,5021,4917,4816,4725,3869,5705,5288,5204,5109,5004,4896,4792,4701,3845,5105,4995,4881,4771,4676,4609,3817,4875,4759,4658,4585,3786,4649,4569,4527,3751,4514,3712,3669,3621,3568,3510,3446,3376,3303,3234,3171,1735,5202,5104,4994,4880,4770,4675,4608,3816,4991,4873,4757,4656,4583,3784,4752,4646,4566,4524,3748,4558,4510,3708,4479,3664,3615,3561,3502,3438,3368,3295,3226,3163,1727,4870,4750,4644,4564,4522,3746,4640,4555,4507,3705,4501,4475,3660,3610,3555,3495,3430,3359,3286,3217,3154,3102,1718,4551,4499,4473,3658,4468,3607,3551,3490,3424,3352,3278,3208,3145,3093,1709,4433,3548,3486,3419,3346,3271,3200,3136,3083,3043,1699,3416,3342,3266,3194,3129,3075,3034,1688,3262,3189,3123,3068,3026,2997,1676,3119,3063,3020,2990,1664,3015,2984,2960,1651,2955,1638,1624,1610,1595,1580,1564,1548,1531,1516,1502,1490,1479,401]
  | 12 => [5734,5711,5358,5704,5287,5203,5108,5003,4895,4791,4700,3844,5201,5103,4993,4879,4769,4674,4607,3815,4990,4872,4756,4655,4582,3783,4751,4645,4565,4523,3747,4557,4509,3707,4478,3663,3614,3560,3501,3437,3367,3294,3225,3162,1726,5102,4989,4871,4755,4654,4581,3782,4869,4749,4643,4563,4521,3745,4639,4554,4506,3704,4500,4474,3659,3609,3554,3494,3429,3358,3285,3216,3153,3101,1717,4747,4638,4553,4505,3703,4550,4498,4472,3657,4467,3606,3550,3489,3423,3351,3277,3207,3144,3092,1708,4495,4465,3604,4432,3547,3485,3418,3345,3270,3199,3135,3082,3042,1698,3483,3415,3341,3265,3193,3128,3074,3033,1687,3338,3261,3188,3122,3067,3025,2996,1675,3185,3118,3062,3019,2989,1663,3058,3014,2983,2959,1650,2979,2954,1637,2920,1623,1609,1594,1579,1563,1547,1530,1515,1501,1489,1478,400]
  | 13 => [4988,4868,4748,4642,4562,4520,3744,4746,4637,4552,4504,3702,4549,4497,4471,3656,4466,3605,3549,3488,3422,3350,3276,3206,3143,3091,1707,4636,4548,4496,4470,3655,4494,4464,3603,4431,3546,3484,3417,3344,3269,3198,3134,3081,3041,1697,4462,4430,3545,3482,3414,3340,3264,3192,3127,3073,3032,1686,3412,3337,3260,3187,3121,3066,3024,2995,1674,3258,3184,3117,3061,3018,2988,1662,3114,3057,3013,2982,2958,1649,3010,2978,2953,1636,2949,2919,1622,1608,1593,1578,1562,1546,1529,1514,1500,1488,1477,1468,399]
  | 14 => [4547,4493,4463,3602,4461,4429,3544,3481,3413,3339,3263,3191,3126,3072,3031,1685,4427,3480,3411,3336,3259,3186,3120,3065,3023,2994,1673,3335,3257,3183,3116,3060,3017,2987,1661,3181,3113,3056,3012,2981,2957,1648,3054,3009,2977,2952,1635,2974,2948,2918,1621,2915,1607,1592,1577,1561,1545,1528,1513,1499,1487,1476,1467,398]
  | 15 => [4366,3410,3334,3256,3182,3115,3059,3016,2986,1660,3255,3180,3112,3055,3011,2980,2956,1647,3111,3053,3008,2976,2951,1634,3006,2973,2947,2917,1620,2945,2914,1606,2862,1591,1576,1560,1544,1527,1512,1498,1486,1475,1466,1458,397]
  | 16 => [3179,3110,3052,3007,2975,2950,1633,3051,3005,2972,2946,2916,1619,2971,2944,2913,1605,2911,2861,1590,1575,1559,1543,1526,1511,1497,1485,1474,1465,1457,396]
  | 17 => [3004,2970,2943,2912,1604,2942,2910,2860,1589,2859,1574,1558,1542,1525,1510,1496,1484,1473,1464,1456,1450,395]
  | 18 => [2909,2858,1573,2773,1557,1541,1524,1509,1495,1483,1472,1463,1455,1449,394]
  | 19 => [1540,1523,1508,1494,1482,1471,1462,1454,1448,1443,393]
  | 20 => [1507,1493,1481,1470,1461,1453,1447,1442,392]
  | 21 => [1480,1469,1460,1452,1446,1441,1431,391]
  | 22 => [1459,1451,1445,1440,1430,390]
  | 23 => [1444,1439,1429,1408,389]
  | 24 => [1428,1407,388]
  | 25 => [1372,387]
  | 26 => [386]
  | 27 => [385]
  | 28 => [384]
  | 29 => [383]
  | 30 => [382]
  | 31 => [381]
  | 32 => [380]
  | 33 => [379]
  | 34 => [378]
  | 35 => [377]
  | 36 => [376]
  | 37 => [375]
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
  | 72 => []
  | 73 => []
  | 74 => []
  | 75 => [37]
  | _ => []


end ToroidalSide75Irreducible
end

section
namespace ToroidalSide75Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide75Irreducible
end

section
namespace ToroidalSide75Irreducible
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
end ToroidalSide75Irreducible
end

section
namespace ToroidalSide75Irreducible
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

private theorem gateBlocks_36_49 (b : ℕ) (low : 36 ≤ b) (high : b < 49) : gateBlock b=true := by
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
  · exact gateBlock48

private theorem gateBlocks_24_49 (b : ℕ) (low : 24 ≤ b) (high : b < 49) : gateBlock b=true := by
  by_cases bound : b < 36
  · exact gateBlocks_24_36 b low bound
  · exact gateBlocks_36_49 b (by omega) high

private theorem gateBlocks_0_49 (b : ℕ) (low : 0 ≤ b) (high : b < 49) : gateBlock b=true := by
  by_cases bound : b < 24
  · exact gateBlocks_0_24 b low bound
  · exact gateBlocks_24_49 b (by omega) high

private theorem gateBlocks_49_61 (b : ℕ) (low : 49 ≤ b) (high : b < 61) : gateBlock b=true := by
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
  · exact gateBlock59
  · exact gateBlock60

private theorem gateBlocks_61_73 (b : ℕ) (low : 61 ≤ b) (high : b < 73) : gateBlock b=true := by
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

private theorem gateBlocks_49_73 (b : ℕ) (low : 49 ≤ b) (high : b < 73) : gateBlock b=true := by
  by_cases bound : b < 61
  · exact gateBlocks_49_61 b low bound
  · exact gateBlocks_61_73 b (by omega) high

private theorem gateBlocks_73_85 (b : ℕ) (low : 73 ≤ b) (high : b < 85) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_85_98 (b : ℕ) (low : 85 ≤ b) (high : b < 98) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_73_98 (b : ℕ) (low : 73 ≤ b) (high : b < 98) : gateBlock b=true := by
  by_cases bound : b < 85
  · exact gateBlocks_73_85 b low bound
  · exact gateBlocks_85_98 b (by omega) high

private theorem gateBlocks_49_98 (b : ℕ) (low : 49 ≤ b) (high : b < 98) : gateBlock b=true := by
  by_cases bound : b < 73
  · exact gateBlocks_49_73 b low bound
  · exact gateBlocks_73_98 b (by omega) high

private theorem gateBlocks_0_98 (b : ℕ) (low : 0 ≤ b) (high : b < 98) : gateBlock b=true := by
  by_cases bound : b < 49
  · exact gateBlocks_0_49 b low bound
  · exact gateBlocks_49_98 b (by omega) high

private theorem gateBlocks_98_110 (b : ℕ) (low : 98 ≤ b) (high : b < 110) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_110_122 (b : ℕ) (low : 110 ≤ b) (high : b < 122) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_98_122 (b : ℕ) (low : 98 ≤ b) (high : b < 122) : gateBlock b=true := by
  by_cases bound : b < 110
  · exact gateBlocks_98_110 b low bound
  · exact gateBlocks_110_122 b (by omega) high

private theorem gateBlocks_122_134 (b : ℕ) (low : 122 ≤ b) (high : b < 134) : gateBlock b=true := by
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

private theorem gateBlocks_134_147 (b : ℕ) (low : 134 ≤ b) (high : b < 147) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_122_147 (b : ℕ) (low : 122 ≤ b) (high : b < 147) : gateBlock b=true := by
  by_cases bound : b < 134
  · exact gateBlocks_122_134 b low bound
  · exact gateBlocks_134_147 b (by omega) high

private theorem gateBlocks_98_147 (b : ℕ) (low : 98 ≤ b) (high : b < 147) : gateBlock b=true := by
  by_cases bound : b < 122
  · exact gateBlocks_98_122 b low bound
  · exact gateBlocks_122_147 b (by omega) high

private theorem gateBlocks_147_159 (b : ℕ) (low : 147 ≤ b) (high : b < 159) : gateBlock b=true := by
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
  · exact gateBlock157
  · exact gateBlock158

private theorem gateBlocks_159_172 (b : ℕ) (low : 159 ≤ b) (high : b < 172) : gateBlock b=true := by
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
  · exact gateBlock168
  · exact gateBlock169
  · exact gateBlock170
  · exact gateBlock171

private theorem gateBlocks_147_172 (b : ℕ) (low : 147 ≤ b) (high : b < 172) : gateBlock b=true := by
  by_cases bound : b < 159
  · exact gateBlocks_147_159 b low bound
  · exact gateBlocks_159_172 b (by omega) high

private theorem gateBlocks_172_184 (b : ℕ) (low : 172 ≤ b) (high : b < 184) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock183

private theorem gateBlocks_184_197 (b : ℕ) (low : 184 ≤ b) (high : b < 197) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_172_197 (b : ℕ) (low : 172 ≤ b) (high : b < 197) : gateBlock b=true := by
  by_cases bound : b < 184
  · exact gateBlocks_172_184 b low bound
  · exact gateBlocks_184_197 b (by omega) high

private theorem gateBlocks_147_197 (b : ℕ) (low : 147 ≤ b) (high : b < 197) : gateBlock b=true := by
  by_cases bound : b < 172
  · exact gateBlocks_147_172 b low bound
  · exact gateBlocks_172_197 b (by omega) high

private theorem gateBlocks_98_197 (b : ℕ) (low : 98 ≤ b) (high : b < 197) : gateBlock b=true := by
  by_cases bound : b < 147
  · exact gateBlocks_98_147 b low bound
  · exact gateBlocks_147_197 b (by omega) high

private theorem gateBlocks_0_197 (b : ℕ) (low : 0 ≤ b) (high : b < 197) : gateBlock b=true := by
  by_cases bound : b < 98
  · exact gateBlocks_0_98 b low bound
  · exact gateBlocks_98_197 b (by omega) high

private theorem gateBlocks_197_209 (b : ℕ) (low : 197 ≤ b) (high : b < 209) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock197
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

private theorem gateBlocks_209_221 (b : ℕ) (low : 209 ≤ b) (high : b < 221) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock209
  · exact gateBlock210
  · exact gateBlock211
  · exact gateBlock212
  · exact gateBlock213
  · exact gateBlock214
  · exact gateBlock215
  · exact gateBlock216
  · exact gateBlock217
  · exact gateBlock218
  · exact gateBlock219
  · exact gateBlock220

private theorem gateBlocks_197_221 (b : ℕ) (low : 197 ≤ b) (high : b < 221) : gateBlock b=true := by
  by_cases bound : b < 209
  · exact gateBlocks_197_209 b low bound
  · exact gateBlocks_209_221 b (by omega) high

private theorem gateBlocks_221_233 (b : ℕ) (low : 221 ≤ b) (high : b < 233) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock221
  · exact gateBlock222
  · exact gateBlock223
  · exact gateBlock224
  · exact gateBlock225
  · exact gateBlock226
  · exact gateBlock227
  · exact gateBlock228
  · exact gateBlock229
  · exact gateBlock230
  · exact gateBlock231
  · exact gateBlock232

private theorem gateBlocks_233_246 (b : ℕ) (low : 233 ≤ b) (high : b < 246) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock245

private theorem gateBlocks_221_246 (b : ℕ) (low : 221 ≤ b) (high : b < 246) : gateBlock b=true := by
  by_cases bound : b < 233
  · exact gateBlocks_221_233 b low bound
  · exact gateBlocks_233_246 b (by omega) high

private theorem gateBlocks_197_246 (b : ℕ) (low : 197 ≤ b) (high : b < 246) : gateBlock b=true := by
  by_cases bound : b < 221
  · exact gateBlocks_197_221 b low bound
  · exact gateBlocks_221_246 b (by omega) high

private theorem gateBlocks_246_258 (b : ℕ) (low : 246 ≤ b) (high : b < 258) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock246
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
  · exact gateBlock257

private theorem gateBlocks_258_271 (b : ℕ) (low : 258 ≤ b) (high : b < 271) : gateBlock b=true := by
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
  · exact gateBlock268
  · exact gateBlock269
  · exact gateBlock270

private theorem gateBlocks_246_271 (b : ℕ) (low : 246 ≤ b) (high : b < 271) : gateBlock b=true := by
  by_cases bound : b < 258
  · exact gateBlocks_246_258 b low bound
  · exact gateBlocks_258_271 b (by omega) high

private theorem gateBlocks_271_283 (b : ℕ) (low : 271 ≤ b) (high : b < 283) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock271
  · exact gateBlock272
  · exact gateBlock273
  · exact gateBlock274
  · exact gateBlock275
  · exact gateBlock276
  · exact gateBlock277
  · exact gateBlock278
  · exact gateBlock279
  · exact gateBlock280
  · exact gateBlock281
  · exact gateBlock282

private theorem gateBlocks_283_296 (b : ℕ) (low : 283 ≤ b) (high : b < 296) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock283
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
  · exact gateBlock294
  · exact gateBlock295

private theorem gateBlocks_271_296 (b : ℕ) (low : 271 ≤ b) (high : b < 296) : gateBlock b=true := by
  by_cases bound : b < 283
  · exact gateBlocks_271_283 b low bound
  · exact gateBlocks_283_296 b (by omega) high

private theorem gateBlocks_246_296 (b : ℕ) (low : 246 ≤ b) (high : b < 296) : gateBlock b=true := by
  by_cases bound : b < 271
  · exact gateBlocks_246_271 b low bound
  · exact gateBlocks_271_296 b (by omega) high

private theorem gateBlocks_197_296 (b : ℕ) (low : 197 ≤ b) (high : b < 296) : gateBlock b=true := by
  by_cases bound : b < 246
  · exact gateBlocks_197_246 b low bound
  · exact gateBlocks_246_296 b (by omega) high

private theorem gateBlocks_296_308 (b : ℕ) (low : 296 ≤ b) (high : b < 308) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock296
  · exact gateBlock297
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

private theorem gateBlocks_308_320 (b : ℕ) (low : 308 ≤ b) (high : b < 320) : gateBlock b=true := by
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
  · exact gateBlock318
  · exact gateBlock319

private theorem gateBlocks_296_320 (b : ℕ) (low : 296 ≤ b) (high : b < 320) : gateBlock b=true := by
  by_cases bound : b < 308
  · exact gateBlocks_296_308 b low bound
  · exact gateBlocks_308_320 b (by omega) high

private theorem gateBlocks_320_332 (b : ℕ) (low : 320 ≤ b) (high : b < 332) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock330
  · exact gateBlock331

private theorem gateBlocks_332_345 (b : ℕ) (low : 332 ≤ b) (high : b < 345) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock332
  · exact gateBlock333
  · exact gateBlock334
  · exact gateBlock335
  · exact gateBlock336
  · exact gateBlock337
  · exact gateBlock338
  · exact gateBlock339
  · exact gateBlock340
  · exact gateBlock341
  · exact gateBlock342
  · exact gateBlock343
  · exact gateBlock344

private theorem gateBlocks_320_345 (b : ℕ) (low : 320 ≤ b) (high : b < 345) : gateBlock b=true := by
  by_cases bound : b < 332
  · exact gateBlocks_320_332 b low bound
  · exact gateBlocks_332_345 b (by omega) high

private theorem gateBlocks_296_345 (b : ℕ) (low : 296 ≤ b) (high : b < 345) : gateBlock b=true := by
  by_cases bound : b < 320
  · exact gateBlocks_296_320 b low bound
  · exact gateBlocks_320_345 b (by omega) high

private theorem gateBlocks_345_357 (b : ℕ) (low : 345 ≤ b) (high : b < 357) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock345
  · exact gateBlock346
  · exact gateBlock347
  · exact gateBlock348
  · exact gateBlock349
  · exact gateBlock350
  · exact gateBlock351
  · exact gateBlock352
  · exact gateBlock353
  · exact gateBlock354
  · exact gateBlock355
  · exact gateBlock356

private theorem gateBlocks_357_370 (b : ℕ) (low : 357 ≤ b) (high : b < 370) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock357
  · exact gateBlock358
  · exact gateBlock359
  · exact gateBlock360
  · exact gateBlock361
  · exact gateBlock362
  · exact gateBlock363
  · exact gateBlock364
  · exact gateBlock365
  · exact gateBlock366
  · exact gateBlock367
  · exact gateBlock368
  · exact gateBlock369

private theorem gateBlocks_345_370 (b : ℕ) (low : 345 ≤ b) (high : b < 370) : gateBlock b=true := by
  by_cases bound : b < 357
  · exact gateBlocks_345_357 b low bound
  · exact gateBlocks_357_370 b (by omega) high

private theorem gateBlocks_370_382 (b : ℕ) (low : 370 ≤ b) (high : b < 382) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock370
  · exact gateBlock371
  · exact gateBlock372
  · exact gateBlock373
  · exact gateBlock374
  · exact gateBlock375
  · exact gateBlock376
  · exact gateBlock377
  · exact gateBlock378
  · exact gateBlock379
  · exact gateBlock380
  · exact gateBlock381

private theorem gateBlocks_382_395 (b : ℕ) (low : 382 ≤ b) (high : b < 395) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock382
  · exact gateBlock383
  · exact gateBlock384
  · exact gateBlock385
  · exact gateBlock386
  · exact gateBlock387
  · exact gateBlock388
  · exact gateBlock389
  · exact gateBlock390
  · exact gateBlock391
  · exact gateBlock392
  · exact gateBlock393
  · exact gateBlock394

private theorem gateBlocks_370_395 (b : ℕ) (low : 370 ≤ b) (high : b < 395) : gateBlock b=true := by
  by_cases bound : b < 382
  · exact gateBlocks_370_382 b low bound
  · exact gateBlocks_382_395 b (by omega) high

private theorem gateBlocks_345_395 (b : ℕ) (low : 345 ≤ b) (high : b < 395) : gateBlock b=true := by
  by_cases bound : b < 370
  · exact gateBlocks_345_370 b low bound
  · exact gateBlocks_370_395 b (by omega) high

private theorem gateBlocks_296_395 (b : ℕ) (low : 296 ≤ b) (high : b < 395) : gateBlock b=true := by
  by_cases bound : b < 345
  · exact gateBlocks_296_345 b low bound
  · exact gateBlocks_345_395 b (by omega) high

private theorem gateBlocks_197_395 (b : ℕ) (low : 197 ≤ b) (high : b < 395) : gateBlock b=true := by
  by_cases bound : b < 296
  · exact gateBlocks_197_296 b low bound
  · exact gateBlocks_296_395 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 395) : gateBlock b=true := by
  by_cases bound : b < 197
  · exact gateBlocks_0_197 b low bound
  · exact gateBlocks_197_395 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 6308:=hi
  have group:=gateBlocks (i/16) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide75Irreducible
end

section
namespace ToroidalSide75Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 75 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 37 2 0 75

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 75 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 75 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=75) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 75 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 37 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide75Irreducible
end

section
namespace ToroidalSide75Irreducible
open ToroidalSide75Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=75 ∧ 0 < width (gateData id).cap 0 0)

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
  (enum 36 b b (75-b)).map (b::·)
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
private theorem byFirst_2_11 (b : ℕ) (low : 2 ≤ b) (high : b < 11) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_11_20 (b : ℕ) (low : 11 ≤ b) (high : b < 20) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first11
  · exact first12
  · exact first13
  · exact first14
  · exact first15
  · exact first16
  · exact first17
  · exact first18
  · exact first19

private theorem byFirst_2_20 (b : ℕ) (low : 2 ≤ b) (high : b < 20) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 11
  · exact byFirst_2_11 b low bound
  · exact byFirst_11_20 b (by omega) high

private theorem byFirst_20_29 (b : ℕ) (low : 20 ≤ b) (high : b < 29) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first20
  · exact first21
  · exact first22
  · exact first23
  · exact first24
  · exact first25
  · exact first26
  · exact first27
  · exact first28

private theorem byFirst_29_39 (b : ℕ) (low : 29 ≤ b) (high : b < 39) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first29
  · exact first30
  · exact first31
  · exact first32
  · exact first33
  · exact first34
  · exact first35
  · exact first36
  · exact first37
  · exact first38

private theorem byFirst_20_39 (b : ℕ) (low : 20 ≤ b) (high : b < 39) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 29
  · exact byFirst_20_29 b low bound
  · exact byFirst_29_39 b (by omega) high

private theorem byFirst_2_39 (b : ℕ) (low : 2 ≤ b) (high : b < 39) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 20
  · exact byFirst_2_20 b low bound
  · exact byFirst_20_39 b (by omega) high

private theorem byFirst_39_48 (b : ℕ) (low : 39 ≤ b) (high : b < 48) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first39
  · exact first40
  · exact first41
  · exact first42
  · exact first43
  · exact first44
  · exact first45
  · exact first46
  · exact first47

private theorem byFirst_48_57 (b : ℕ) (low : 48 ≤ b) (high : b < 57) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_39_57 (b : ℕ) (low : 39 ≤ b) (high : b < 57) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 48
  · exact byFirst_39_48 b low bound
  · exact byFirst_48_57 b (by omega) high

private theorem byFirst_57_66 (b : ℕ) (low : 57 ≤ b) (high : b < 66) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_66_76 (b : ℕ) (low : 66 ≤ b) (high : b < 76) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_57_76 (b : ℕ) (low : 57 ≤ b) (high : b < 76) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 66
  · exact byFirst_57_66 b low bound
  · exact byFirst_66_76 b (by omega) high

private theorem byFirst_39_76 (b : ℕ) (low : 39 ≤ b) (high : b < 76) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 57
  · exact byFirst_39_57 b low bound
  · exact byFirst_57_76 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 76) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 39
  · exact byFirst_2_39 b low bound
  · exact byFirst_39_76 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [75,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=75 ∧
        0 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide75Irreducible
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
namespace ToroidalSide75Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 75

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

end ToroidalSide75Strong
end

section
namespace ToroidalSide75Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 75 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [75,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[75,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [75,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide75Strong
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
namespace ToroidalSide75Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide75Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→75 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 75 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [75,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=75)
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
  change c.sum=75 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 75 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=75)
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

end ToroidalSide75Irreducible
end

section
namespace ToroidalSide75Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide75Strong
theorem shape75 (A : K→Finset K) (mass : (∑i,(A i).card)=75)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide75Irreducible
end
end ToroidalR8Vertical75

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H4 :=
  ToroidalR8Vertical75.ToroidalSide75Irreducible.shape75
