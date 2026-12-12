import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-! Rotate columns of a 74 by 74 board to meet the bounds for rows of size two to four.
The last columns may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical74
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
namespace ToroidalSide74Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (74*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 74+15 ∧ 3*(3*t+4*q) ≤ 74+8 ∧ 3*p+2*(3*t+4*q) ≤ 74+1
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

end ToroidalSide74Strong
end

section
namespace ToroidalSide74Irreducible
open ToroidalSide74Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 64 then 1 else if word < 1152921504606846976 then 10 else 74

def width (word t q : ℕ) : ℕ :=
  if t < 10 ∧ t+10*q < spanCells word then (word >>> (6*(t+10*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=74-r-2*p-3*t-4*q
  [74-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=74-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 74 ∧ (q=0 ∨ bound < 74*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 74*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 74*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((74*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(74*(e:ℤ)-a*x)+(b:ℤ)*(74*f-a*y)+(c:ℤ)*(74*g-a*p)+(d:ℤ)*(74*k-a*t)+(u:ℤ)*(74*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=74-(a+rest.sum)-2*p-3*t-4*q
  let x:=74-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 74 ∧ (q=0 ∨ bound < 74*u) := of_decide_eq_true ok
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
  have sc : 74*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((74*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 74*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 74*(d*k) := of_decide_eq_true high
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
end ToroidalSide74Irreducible

end

section
namespace ToroidalSide74Irreducible
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,0,0),(1,1,1,0),(1,1,2,0),(1,2,1,0),(1,1,1,5),(1,2,0,0),(1,1,8,0),(1,1,1,6),(1,1,7,0),(1,1,1,7),(1,2,2,0),(1,1,1,4),(1,1,1,8),(1,1,9,0),(1,1,1,10),(1,1,1,9),(1,1,1,11),(1,1,1,12),(1,1,6,0),(1,2,1,8),(1,2,3,0),(1,1,1,13),(1,1,10,0),(1,2,1,7),(1,2,1,9),(1,2,1,6),(1,2,1,10),(1,2,1,5),(1,1,1,14),(1,3,2,0),(1,2,1,11),(1,1,1,15),(1,1,2,6),(1,2,1,12),(1,2,8,0),(1,2,6,0),(1,2,1,4),(1,1,2,7),(1,3,2,7),(1,2,7,0),(1,1,2,8),(1,1,11,0),(1,1,1,16),(1,2,2,6),(1,1,2,5),(1,2,2,5),(1,1,5,0),(1,2,9,0),(1,1,1,18),(1,3,2,9),(1,2,1,13),(1,3,2,11),(1,3,2,8),(1,3,2,6),(1,1,2,10),(1,2,2,10),(1,1,2,9),(1,2,3,10),(1,2,3,9),(1,2,3,5),(1,3,6,0),(2,3,16,0),(1,3,2,10),(1,1,0,6),(1,2,3,8),(1,2,5,0),(2,3,18,0),(1,1,1,21),(1,1,1,17),(1,2,3,12),(1,3,3,8),(1,3,3,0),(1,3,3,6),(1,2,10,0),(2,3,14,0),(1,2,1,14),(1,1,0,14),(1,2,2,12),(1,1,1,19),(1,1,0,7),(1,2,2,9),(1,2,3,11),(1,3,2,13),(1,2,2,8),(1,3,3,9),(1,3,2,5),(1,1,4,0),(1,3,4,0),(2,3,20,0),(11664,20412,79921,0),(587,853,2210,0),(371,325,1235,0),(222,296,814,0),(216,258,930,0),(236,327,935,0),(78,91,327,0),(378,508,1340,0),(159,268,536,0),(941,932,3001,0),(344,492,1422,0),(148,148,592,0),(906,1136,982,0),(1316,1518,1448,0),(810,1080,1181,0),(682,1064,900,0),(131,154,1,0),(235,290,698,0),(92,131,326,0),(45,77,167,0),(53,87,172,0),(61,94,1,0),(46,82,151,0),(176,239,313,0),(335,463,725,0),(25,38,52,0),(185,244,223,0),(380,519,514,0),(300,465,474,0),(315,398,667,0),(148,227,367,0),(74,1,185,0),(666,814,1406,0),(483,633,1024,0),(604,710,806,0),(279,433,458,0),(685,822,948,0),(740,1036,1110,0),(417,632,632,0),(82,1,108,0),(41,57,96,0),(148,185,370,0),(219,319,519,0),(111,185,333,0),(89,110,178,0),(112,171,237,0),(48,73,121,0),(81,100,164,0),(180,275,284,0),(148,259,333,0),(527,642,1042,0),(169,234,353,0),(740,962,1,0),(785,1969,1030,0),(271,340,222,0),(328,472,205,0),(362,480,340,0),(954,2366,687,0),(640,1398,529,0),(7200,11700,60,87781),(14400,21600,60,169681),(9180,19560,7200,112141),(1,2,2,13),(9000,60,23400,113401),(1,1,1,22),(801,1054,656,0),(859,1327,939,0),(1176,3235,1960,0),(172,745,298,0),(12932,22448,61,149085),(25010,33550,61,261691),(71187,168665,64965,797759),(1,2,3,13),(12261,21045,31659,142741),(509,602,377,0),(252,271,328,0),(139,190,129,0),(65,258,106,0),(49,1,128,0),(7192,11656,62,74401),(7688,9610,62,71797),(4278,4836,62,37945),(10106,14074,7564,95977),(1,3,2,12),(21514,47554,21390,221713),(1,2,2,11),(6944,21204,7006,72913),(11718,28148,25730,124249),(9610,62,21142,98953),(864,1146,910,0),(721,849,837,0),(1238,2894,1960,0),(411,1738,634,0),(712,2506,1068,0),(31752,39690,63,273043),(27090,31878,20664,221761),(5355,8505,6048,47818),(13041,23436,13293,117118),(89712,224280,64638,820513),(13936,21424,52,149865),(12584,22412,364,134421),(6500,23244,52,69785),(809,921,659,0),(244,360,222,0),(384,1283,576,0),(384,1257,512,0),(118,813,249,0),(18496,23040,22464,142081),(9408,12544,5760,70401),(3968,6592,4160,31681),(16384,35328,14080,134081),(1664,5120,3200,15041),(7776,10206,54,70741),(6588,8532,54,58861),(7182,11178,594,65881),(9288,13932,54,83431),(12528,33210,11070,121231),(2376,8844,2244,28651),(2244,44,9504,28411),(204,884,34,3441),(253,308,234,0),(616,1156,986,0),(350,1016,418,0),(208,1158,386,0),(242,1431,484,0),(52260,68445,34060,340471),(19175,50960,30680,152101),(30095,118300,47320,234586),(17024,18816,56,129025),(21952,25088,56,164809),(5320,7504,1232,41329),(29344,46760,23856,232849),(21336,46200,19656,176905),(893,47,3149,9334),(893,1786,3149,9334),(4408,14060,38,56125),(4066,13376,38,53398),(1102,4712,1102,14050),(2204,38,14744,29431),(95,235,96,0),(14,89,54,0),(27,138,50,0),(29238,32604,16830,159457),(4026,10098,5874,27985),(7986,36498,13002,57025),(8514,31944,12144,59665),(7018,8758,3422,45705),(11542,15892,9802,76561),(19372,36308,13340,134097),(3654,9454,7134,28305),(1566,6206,3132,12297),(3000,3800,50,22401),(4900,7750,7750,38601),(850,3850,3850,9001),(3000,18950,16250,32633),(2142,7098,2142,21193),(1974,6762,1974,20193),(714,42,3738,7409),(714,714,3654,7241),(546,4242,4242,7393),(630,42,3486,6913),(1326,5474,34,16345),(442,34,5882,5857),(442,442,5746,5721),(1411,1747,1177,0),(237,1101,582,0),(68,428,172,0),(194,888,296,0),(11,1,281,0),(9983,12328,9648,49246),(62645,125290,71958,351751),(34572,116245,40736,197919),(2479,29480,11792,26734),(30619,89981,36247,178690),(40669,122007,48642,242943),(8777,69747,23249,60971),(47880,55980,31680,257041),(51120,75240,33600,284761),(1,2,2,7),(31320,66840,49740,197401),(1,2,3,7),(10620,48000,24000,74761),(11100,37200,18600,73081),(4680,60,17280,34483),(15529,20405,15900,96090),(7526,37365,30846,61986),(8851,50721,30899,75314),(1196,46,4876,9675),(3588,3588,14214,28351),(2944,15318,15318,27693),(874,6026,7774,10305),(3266,46,13570,27070),(2622,29348,13800,26727),(3471,10686,39,31970),(312,39,3042,3011),(624,1248,6045,6014),(195,1989,4953,3004),(975,39,11232,11208),(10,1,124,0),(7,154,154,0),(1632,11628,4964,9997),(476,4692,1292,3265),(1,2,3,6),(1178,10726,4774,8371),(1064,3696,4816,7249),(1120,4592,4928,7897),(728,56,6944,6919),(4100,5900,50,23101),(1100,50,3500,6913),(50,2200,350,613),(950,4400,4400,6901),(350,3700,3700,3901),(2050,50,6500,12919),(1750,14800,7400,13051),(836,44,5984,5947),(836,836,5852,5815),(1408,6380,12760,11353),(352,44,2816,2785),(29,1,211,0),(3,69,53,0),(1,84,84,0),(10833,57753,19251,46921),(4899,29049,11316,24151),(8763,53613,17871,44851),(5632,34432,17216,28801),(128,4096,1216,1601),(1003,59,6254,6221),(1711,15281,15281,13571),(4482,28512,14256,24031),(3942,27432,13716,23491),(1078,49,5684,5641),(49,2156,539,496),(637,3038,7987,4166)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x828c00000000024b34f00000020a30e41200000828c39049400024b34f45355720a30e41251661a,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0x12,0x201008040201008040201008040201008040201,0⟩,
  ⟨[4],0x418828c390494,0x180c0601000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000008040201008040201000000000000000000000000000000000000008040201008040201008040000000000000000000000000000000008040201008040201008040201000000000000000000000000000008040201008040201008040201008040000000000000000000000008040201008040201008040201008040201000000000000000000008040201008040201008040201008040201008040000000000000008040201008040201008040201008040201008040201,0⟩,
  ⟨[5],0xc50000000000c51c900000008418828c00000314724b39100010620a30f4940c51c92cd413555,0x141a04fc00000000000000000000000000000000000000000000000190c810080700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e9e8ec000000000000000000000000000000000000000000000004824120763b00000000000000000000000000000000000000000001b0d86c360402010000000000000000000000000000000000000001b0d86c361b0201008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e4ec00000000000000000000000000000000000000000000000002a954762c000000000000000000000000000000000000000000000168b45a2d160b000000000000000000000000000000000000000000582c361b1601008040000000000000000000000000000000000000582c08040201008040201000000000000000000000000000000000582c0804020100804020100804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ea723b0000000000000000000000000000000000000000000000009048241602c0000000000000000000000000000000000000000000b45a2d1682c582c0000000000000000000000000000000000000002c160b0582c08040201000000000000000000000000000000000002c160b0582c08040201008040000000000000000000000000000582c160b0582c080402010080402010000000000000000000000b0582c160b0582c08040201008040201008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000271379b0b0000000000000000000000000000000000000000000000482412090160b00000000000000000000000000000000000000000482412090480b0582c000000000000000000000000000000000000160b0582c160b0582c080400000000000000000000000000000000160b0582c160b0582c08040201000000000000000000000000002c160b0582c160b0582c08040201008040000000000000000000582c160b0582c160b0582c08040201008040201000000000000000582c160b0582c160b0582c08040201008040201008040000000000000000000000000000000000000000000000000001359a4cc000000000000000000000000000000000000000000000001d0e87428010000000000000000000000000000000000000000000030180c0603008040000000000000000000000000000000000000001008040201008040201000000000000000000000000000000000001008040201008040201008040000000000000000000000000000001008040201008040201008040201000000000000000000000000201008040201008040201008040201008040000000000000000040201008040201008040201008040201008040201000000000000040201008040201008040201008040201008040201008040000000000001008040201008040201008040201008040201008040201,0⟩,
  ⟨[6],0x10c60000000000841ca0000000431482cd00000210724c3900000c624b35049208520a30f4534d4,0x132000000000000000000000000000000000000000000000000000131984bc0000000000000000000000000000000000000000000006834130241209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000974b40000000000000000000000000000000000000000000000000964ae5529000000000000000000000000000000000000000000026130984c070382400000000000000000000000000000000000250170b85c2e170382412090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049c00000000000000000000000000000000000000000000000000049a4a20000000000000000000000000000000000000000000000000ac562b1008000000000000000000000000000000000000000000c86432190c81c0e070000000000000000000000000000000000040201032190c8800e070381c0000000000000000000000000000004020100e070381c0e070381c0e09000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024923000000000000000000000000000000000000000000000000006a35158800000000000000000000000000000000000000000000ac562b1588040200000000000000000000000000000000000000006432190c86408070381c00000000000000000000000000000000201008040201008070381c0e070000000000000000000000000000201008040201008070381c0e070381c00000000000000000000000201008040201008070381c0e070381c0e07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122908800000000000000000000000000000000000000000000006a351a8d440040000000000000000000000000000000000000006c361b0d86c36040201000000000000000000000000000000000006c361b0d86c361b0201008040000000000000000000000000000001008040201008040201008040381c00000000000000000000000581008040201008040201008040381c0e070000000000000000000581008040201008040201008040381c0e070381c00000000000000000008040201008040201008040381c0e070381c0e070000000000000000000000000000000000000000000000000000009047c00000000000000000000000000000000000000000000000472391c3a020000000000000000000000000000000000000000006030180c06030080400000000000000000000000000000000000002010080c0603010040201000000000000000000000000000000000201008040201008040201008040000000000000000000000000040201008040201008040201008040201000000000000000000000040201008040201008040201008040201008040000000000000000040201008040201008040201008040201008040201000000000000000001008040201008040201008040201008040201008040000000000000008040201008040201008040201008040201008040201,0⟩,
  ⟨[7],0x10c500000000008418800000000314728c00000110624b34f00008620b34f4530441ca30e412515,0x11e00000000000000000000000000000000000000000000000000011d8e46c000000000000000000000000000000000000000000000011a1883c1e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008cc6000000000000000000000000000000000000000000000000008bc5a2b14000000000000000000000000000000000000000000000188c4620c0603000000000000000000000000000000000000000000984c261306030180c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044e2440000000000000000000000000000000000000000000000001188c462010000000000000000000000000000000000000000000005c2e170b82412090000000000000000000000000000000000008884c26130984c12090483000000000000000000000000000000000381c26130984c120904830180c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000021f0e8689400000000000000000000000000000000000000000000218261342c4a25000000000000000000000000000000000000004282e170b85c4a07048240000000000000000000000000000000004242e170b85c2e070482412090000000000000000000000000000001c0e070381c0e070482412090482400000000000000000000000001c0e070381c0e07048241209048241209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840800000000000000000000000000000000000000000000020f0682c104020000000000000000000000000000000000000000020626130984c201009400000000000000000000000000000000040832190c86432190381c0e070000000000000000000000000000001008040c86432190c81c0e070381c00000000000000000000000001008040381c0e070381c0e070381c12090000000000000000000001008040381c0e070381c0e070381c12090482400000000000000001008040381c0e070381c0e070381c1209048241209000000000000000000000000000000000000000000000000000000004040000000000000000000000000000000000000000000000000803fdfc0200000000000000000000000000000000000000000000a05028140a00804000000000000000000000000000000000001fa030180c0603018040201000000000000000000000000000000000201008040201008080201008040000000000000000000000000000201008040201008040201008040201000000000000000000000000201008040201008040201008040201008040000000000000000000201008040201008040201008040201008040201000000000000000201008040201008040201008040201008040201008040000000000001008040201008040201008040201008040201008040201,0⟩,
  ⟨[8],0x8400000000004314700000000210624b0000000c520a34e0000441c930e4120031c930e412514,0x7e3ec00000000000000000000000000000000000000000000000007d0402010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e40000000000000000000000000000000000000000000000000003e1eef6000000000000000000000000000000000000000000000003d5e80f078380000000000000000000000000000000000000000000cc6633078381c0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e63a00000000000000000000000000000000000000000000000001e4541d0e80000000000000000000000000000000000000000000007c311d030180f000000000000000000000000000000000000003c430180c060180f0783c0000000000000000000000000000000003c030180c060180f0783c1e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef2a0a000000000000000000000000000000000000000000000000ee1a14c502800000000000000000000000000000000000000001da130984c260906030000000000000000000000000000000000001d8130984c262806030180c000000000000000000000000000000fdd6130984c261306030180c0603000000000000000000000000000012090482412090c030180c06030180f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000753a44a250000000000000000000000000000000000000000000e81a0d068251289400000000000000000000000000000000000000170b85c2e1712824120900000000000000000000000000000001ce170b85c2e170b8241209048240000000000000000000000000000e070381c0e3f1f84c120904824120c000000000000000000000000e070381c0e0904824120904824120c060300000000000000000000e070381c0e0904824120904824120c06030180c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000399ca020000000000000000000000000000000000000000000e40e8743a1d0100400000000000000000000000000000000000000030180c06030180402010000000000000000000000000000000002010180c06030180c0201008040000000000000000000000000000201008040201008040201008040201000000000000000000000000201008040201008040201008040201008040000000000000000000201008040201008040201008040201008040201000000000000000201008040201008040201008040201008040201008040000000000000008040201008040201008040201008040201008040201,0⟩,
  ⟨[9],0x30000000000011060000000000851c90000000431892cd0000431882cd3d10031882cd3d14d5,0x70381c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e300000000000000000000000000000000000000000000000001c41008044000000000000000000000000000000000000000000001c2e00804422110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fb780000000000000000000000000000000000000000000000033198381c0e0000000000000000000000000000000000000000000371b8dc1c0e07038000000000000000000000000000000000000001e0f0781c0e070381c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e40000000000000000000000000000000000000000000000000000e472390000000000000000000000000000000000000000000006e8f8a00c0783c00000000000000000000000000000000000000dc0c06030180783c1e0f0000000000000000000000000000000000db0c06030180783c1e0f0783c00000000000000000000000000000da6c868341a0d03c1e0f0783c1c0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8000000000000000000000000000000000000000000000000000360a6280000000000000000000000000000000000000000000006b8c46228140a000000000000000000000000000000000000000000984c261314030180c0000000000000000000000000000000000d60984c2613098a0180c06030000000000000000000000000000003f0984c26130984c180c06030180c0000000000000000000000000090482412090493c300c06030180c0783c000000000000000000000904824120904830180c06030180c0783c1e0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000355a802000000000000000000000000000000000000000000000698743a1d01008000000000000000000000000000000000000000069028140a0500804020000000000000000000000000000000000d10180c06030180c02010080400000000000000000000000000000010080402010180c0401008040201000000000000000000000000001008040201008040201008040201008040000000000000000000001008040201008040201008040201008040201000000000000000001008040201008040201008040201008040201008040000000000001008040201008040201008040201008040201008040201,0⟩,
  ⟨[10],0x20000000000000c500000000004418800000000214728c00000210728c3d100214728d3d14d4,0x604e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150e07000000000000000000000000000000000000000000000000d00e070381f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033c000000000000000000000000000000000000000000000000067040201000000000000000000000000000000000000000000000029148201008844000000000000000000000000000000000000000010884201008844221100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a251000000000000000000000000000000000000000000000003346e0f07038000000000000000000000000000000000000000000068341a070381c0e0000000000000000000000000000000000006632c3c1e070381c0e070400000000000000000000000000000000653243c1e0f0381c0e0704020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072380000000000000000000000000000000000000000000000000190501c0e000000000000000000000000000000000000000000031c7c3e1c030180f0000000000000000000000000000000000006306030180c0e0180f0783c00000000000000000000000000000006286030180c060180f0783c1e0f00000000000000000000000000927b10341a0d068340f0783c1e0f07838000000000000000000000906030180c06030181a0783c1e0f078381c0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001860200000000000000000000000000000000000000000000000309821d01008000000000000000000000000000000000000000000028140a0500804020000000000000000000000000000000000006000c06030180c02010080400000000000000000000000000000015f80c06030180c0601008040201000000000000000000000000001008040201008040202008040201008040000000000000000000001008040201008040201008040201008040201000000000000000001008040201008040201008040201008040201008040000000000000008040201008040201008040201008040201008040201,0⟩,
  ⟨[11],0x300000000000210600000000110520a0000010c624b35000110624c390494,0x1108830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a15000000000000000000000000000000000000000000000000002a150a8700000000000000000000000000000000000000000000002a150a870381c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045000000000000000000000000000000000000000000000000017c0e08040000000000000000000000000000000000000000000000004d080402010000000000000000000000000000000000000000017a210804020100884400000000000000000000000000000000000178211084020100884422110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360000000000000000000000000000000000000000000000000000371b0d800000000000000000000000000000000000000000000176330c03c1e0f000000000000000000000000000000000000002e8341a0d0d81e0f070380000000000000000000000000000000002e4341a0d0681e0f070381c0e000000000000000000000000000002e0341a0d068340f070381c0e070380000000000000000000000060316e1e0f0783c1e070381c0e070382010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000000016cb501008000000000000000000000000000000000000000000001681d0e80804020000000000000000000000000000000000000000c06030180c040100804000000000000000000000000000000059ac806030180c06010080402010000000000000000000000000000080402010180c0603008040201008040000000000000000000000008040201008040201008040201008040201000000000000000000008040201008040201008040201008040201008040000000000000008040201008040201008040201008040201008040201,0⟩,
  ⟨[12],0xc50000000000841880000010c51c930f0010c520b34f454,0x1f0f8a8000000000000000000000000000000000000000000000001f0f8a8542a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000884400000000000000000000000000000000000000000000000000884422150000000000000000000000000000000000000000000000884422150a85400000000000000000000000000000000000000001904422150a8542a150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b10000000000000000000000000000000000000000000000000000b02291400000000000000000000000000000000000000000000000af570381c0e0000000000000000000000000000000000000000000ad560d81c0e07040000000000000000000000000000000000000001e0f0781c0e07040201000000000000000000000000000000001561e0f0783c0e070402010080400000000000000000000000002a952a81088442210704020100804022110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a70000000000000000000000000000000000000000000000000000a601008000000000000000000000000000000000000000000000001d0e80804020000000000000000000000000000000000000000006030180c04010080400000000000000000000000000000000029406030180c06020080402010000000000000000000000000000029146030180c0603008040201008040000000000000000000000000040201008040203010040201008040201000000000000000000000040201008040201008040201008040201008040000000000000008040201008040201008040201008040201008040201,0⟩,
  ⟨[13],0x8500000000008418700000008418828d0000c520a30e410,0x180c00000000000000000000000000000000000000000000000044180c0604e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a85400000000000000000000000000000000000000000000000000a854381c0000000000000000000000000000000000000000000000a854381c0e070000000000000000000000000000000000000000000054381c0e0703e1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051284000000000000000000000000000000000000000000000000026840201000000000000000000000000000000000000000000000050078201008040000000000000000000000000000000000000000010884201008040221100000000000000000000000000000000000010884421008040221108844000000000000000000000000000009f4f0c8643208040221108844221500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d05008000000000000000000000000000000000000000000000009c0e80804020000000000000000000000000000000000000000006030180c04010080400000000000000000000000000000000000136030180c06020080402010000000000000000000000000000000134030180c06030080402010080400000000000000000000000000002010180c0603018040201008040201000000000000000000000000201008040201008040201008040201008040000000000000000000000008040201008040201008040201008040201,0⟩,
  ⟨[14],0x4300000000000314600000004314724c0000841c930d413,0x10c00000000000000000000000000000000000000000000000000010c8699000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001303e1f000000000000000000000000000000000000000000000001303e1f0f8a80000000000000000000000000000000000000000000003e1f0f8a8542a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026000000000000000000000000000000000000000000000000000004020110000000000000000000000000000000000000000000000025c2011088440000000000000000000000000000000000000000002582011088442215000000000000000000000000000000000000000c864110884422150a85400000000000000000000000000000004aa50964b0884422150a8542a1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e80800000000000000000000000000000000000000000000000000e80804020000000000000000000000000000000000000000000934907404010080400000000000000000000000000000000000000030180c06020080402010000000000000000000000000000000122900180c060300804020100804000000000000000000000000000008f0180c0603018040201008040201000000000000000000000000201008040203018080201008040201008040000000000000000040201008040201008040201008040201008040201,0⟩,
  ⟨[15],0x314724b34f,0x2804020000000000000000000000000000000000000000000000007404010080400000000000000000000000000000000000000000000c06020080402010000000000000000000000000000000000000000c06030080402010080400000000000000000000000000000000000c06030180402010080402010000000000000000000000000000000c06030180c0201008040201008040000000000000000000000000040201008040201008040201008040201,0⟩,
  ⟨[16],0x10620a30e,0x4010080400000000000000000000000000000000000000000000006020080402010000000000000000000000000000000000000000006030080402010080400000000000000000000000000000000000006030180402010080402010000000000000000000000000000000006030180c02010080402010080400000000000000000000000000002010180c0201008040201008040201,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x10620a30e,0x1401008040000000000000000000000000000000000000000000011c020080402010000000000000000000000000000000000000000006030080402010080400000000000000000000000000000000000006030180402010080402010000000000000000000000000000000006030180c0201008040201008040000000000000000000000000011a030180c0201008040201008040201,0⟩,
  ⟨[18],0x51c92cd,0x20080402010000000000000000000000000000000000000000000030080402010080400000000000000000000000000000000000000030180402010080402010000000000000000000000000000000000030180c02010080402010080400000000000000000000000000000030180c0201008040201008040201,0⟩,
  ⟨[19],0xb,0xc0201008040201008040201,0⟩,
  ⟨[20],0xa,0x201008040201008040201,0⟩,
  ⟨[21],0xa,0x201008040201008040201,0⟩,
  ⟨[22],0xa,0x201008040201008040201,0⟩,
  ⟨[23],0x9,0x1008040201008040201,0⟩,
  ⟨[24],0x9,0x1008040201008040201,0⟩,
  ⟨[25],0x1,0x1,0⟩,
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
  ⟨[74],0x1,0x1,0⟩,
  ⟨[9,9],0x214728c3d1,0x402000000000000000000000000000000000000000000000000500402008040000000000000000000000000000000000000000000281402008040201000000000000000000000000000000000000460280402008040201008040000000000000000000000000000000458080401008040201008040201000000000000000000000000002008080201008040201008040201008040000000000000000000001008040201008040201008040201008040201,8⟩,
  ⟨[10,8],0x314828c3cf,0x280201000000000000000000000000000000000000000000000000281401008040000000000000000000000000000000000000000450281401008040201000000000000000000000000000000000000448280201008040201008040000000000000000000000000000000010040201008040201008040201000000000000000000000000088010040201008040201008040201008040000000000000000000000000040201008040201008040201008040201,7⟩,
  ⟨[10,9],0x210724b38e,0x10e0200000000000000000000000000000000000000000000000000140200804000000000000000000000000000000000000000000028140200804020100000000000000000000000000000000000000218140a008040201008040000000000000000000000000000000000080401008040201008040201000000000000000000000000000428080201008040201008040201008040000000000000000000000000000201008040201008040201008040201,8⟩,
  ⟨[10,10],0xc624b38f,0xa01004000000000000000000000000000000000000000000000280a01004020100000000000000000000000000000000000000210140a0100402010080400000000000000000000000000000000020c0402008040201008040201000000000000000000000000000412040401008040201008040201008040000000000000000000000000040201008040201008040201008040201,9⟩,
  ⟨[11,7],0x4314828c3cf,0x20000000000000000000000000000000000000000000000000000002804020000000000000000000000000000000000000000000000002806010080400000000000000000000000000000000000000003f82814010080402010000000000000000000000000000000000003f02806010080402010080400000000000000000000000000000003e9f002010080402010080402010000000000000000000000000013d8040201008040201008040201008040000000000000000000000000040201008040201008040201008040201,6⟩,
  ⟨[11,8],0x210724c38e,0x14020000000000000000000000000000000000000000000000000014010080400000000000000000000000000000000000000000002814020080402010000000000000000000000000000000000000002814030080402010080400000000000000000000000000000003d02814010080402010080402010000000000000000000000000003c8080201008040201008040201008040000000000000000000000000000201008040201008040201008040201,7⟩,
  ⟨[11,9],0x110620b30e,0x7800000000000000000000000000000000000000000000000000ee0201004000000000000000000000000000000000000000000000140201004020100000000000000000000000000000000000000000140a010040201008040000000000000000000000000000000001d81402010040201008040201000000000000000000000000000000000401008040201008040201008040000000000000000000000000000201008040201008040201008040201,8⟩,
  ⟨[11,10],0xc620a2cd,0x1401004000000000000000000000000000000000000000000000281401008020100000000000000000000000000000000000000000280a01008020100804000000000000000000000000000000000000280a010080201008040201000000000000000000000000000000000002010040201008040201008040000000000000000000000000000001008040201008040201008040201,9⟩,
  ⟨[11,11],0x841c92ce,0x500800000000000000000000000000000000000000000000000000a00804010000000000000000000000000000000000000000000140a00804010080400000000000000000000000000000000000000140a008040100804020100000000000000000000000000000000000a010080201008040201008040000000000000000000000000000201008040201008040201008040201,10⟩,
  ⟨[12,7],0x210724b30e,0x402000000000000000000000000000000000000000000000000001401008040000000000000000000000000000000000000000001d41401008040201000000000000000000000000000000000000001d00601008040201008040000000000000000000000000000000001cc0201008040201008040201000000000000000000000000000000000201008040201008040201008040000000000000000000000000000201008040201008040201008040201,6⟩]
def gateData3 : Array RowGate := #[
  ⟨[12,8],0x10c520b2cd,0x200000000000000000000000000000000000000000000000000000100804000000000000000000000000000000000000000000000000a008040201000000000000000000000000000000000000000001403008040201008040000000000000000000000000000000001c81401008040201008040201000000000000000000000000000000000001008040201008040201008040000000000000000000000000000001008040201008040201008040201,7⟩,
  ⟨[12,9],0xc620a2cc,0xa01004000000000000000000000000000000000000000000000140a01004020100000000000000000000000000000000000000000e20a01004020100804000000000000000000000000000000000000e002018040201008040201000000000000000000000000000000000001008040201008040201008040000000000000000000000000000000008040201008040201008040201,8⟩,
  ⟨[12,10],0x851c92cc,0x5004000000000000000000000000000000000000000000000001405008020100000000000000000000000000000000000000000000a050080201008040000000000000000000000000000000000000014010080201008040201000000000000000000000000000000000002010040201008040201008040000000000000000000000000000000008040201008040201008040201,9⟩,
  ⟨[12,11],0x4418828d,0x800000000000000000000000000000000000000000000000003785004010000000000000000000000000000000000000000000000a02804010080400000000000000000000000000000000000000000a008040100804020100000000000000000000000000000000000001008020100804020100804000000000000000000000000000006e008040201008040201008040201,10⟩,
  ⟨[12,12],0x314828d,0x1b42802000000000000000000000000000000000000000000000001b02802008040000000000000000000000000000000000000000359a80402008040201000000000000000000000000000000000000050080201008040201008040000000000000000000000000000069018040201008040201008040201,11⟩,
  ⟨[13,6],0x110624c30d,0x2000000000000000000000000000000000000000000000000000601008040000000000000000000000000000000000000000000000601008040201000000000000000000000000000000000000001a00603008040201008040000000000000000000000000000000339980601008040201008040201000000000000000000000000000000000201008040201008040201008040000000000000000000000000000001008040201008040201008040201,5⟩,
  ⟨[13,7],0x10c51ca2cd,0x200000000000000000000000000000000000000000000000000000100804000000000000000000000000000000000000000000000000a00804020100000000000000000000000000000000000000000000300804020100804000000000000000000000000000000000000ca03008040201008040201000000000000000000000000000000000001008040201008040201008040000000000000000000000000000001008040201008040201008040201,6⟩,
  ⟨[13,8],0x851ca2cc,0x804000000000000000000000000000000000000000000000000a00804020100000000000000000000000000000000000000000000a01004020100804000000000000000000000000000000000000140a018040201008040201000000000000000000000000000000000003008040201008040201008040000000000000000000000000000000008040201008040201008040201,7⟩,
  ⟨[13,9],0x851c92cc,0x5004000000000000000000000000000000000000000000000000a01008020100000000000000000000000000000000000000000000a01008020100804000000000000000000000000000000000000000a05008020100804020100000000000000000000000000000000000a010040201008040201008040000000000000000000000000000000008040201008040201008040201,8⟩,
  ⟨[13,10],0x314724b,0x80201000000000000000000000000000000000000000000000000080401008040000000000000000000000000000000000000000000080401008040201000000000000000000000000000000000000000080201008040201008040000000000000000000000000000000000040201008040201008040201,9⟩,
  ⟨[13,11],0x314724b,0x5004020000000000000000000000000000000000000000000000005004020080400000000000000000000000000000000000000000005004020080402010000000000000000000000000000000000000000c0401008040201008040000000000000000000000000000000000040201008040201008040201,10⟩,
  ⟨[13,12],0x210620a,0x2802000000000000000000000000000000000000000000000000002802010040000000000000000000000000000000000000000000002802010040201000000000000000000000000000000000000000000401008040201008040000000000000000000000000000000000000201008040201008040201,11⟩,
  ⟨[13,13],0x210620a,0xc80200000000000000000000000000000000000000000000000000c60201004000000000000000000000000000000000000000000000c414010080201000000000000000000000000000000000000000002802008040201008040000000000000000000000000000000000000201008040201008040201,12⟩,
  ⟨[14,6],0x8418828c,0x8040000000000000000000000000000000000000000000000000008040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000008040201008040201008040000000000000000000000000000000008040201008040201008040201,5⟩,
  ⟨[14,7],0x8418828c,0x8040000000000000000000000000000000000000000000000000008040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000008040201008040201000000000000000000000000000000000000008040201008040201008040000000000000000000000000000000008040201008040201008040201,6⟩,
  ⟨[14,8],0x418828c,0x8040201000000000000000000000000000000000000000000000018040201008040000000000000000000000000000000000000000050040201008040201000000000000000000000000000000000000008040201008040201008040000000000000000000000000000000008040201008040201008040201,7⟩]
def gateData4 : Array RowGate := #[
  ⟨[14,9],0x314724b,0x80201000000000000000000000000000000000000000000000000080201008040000000000000000000000000000000000000000000080201008040201000000000000000000000000000000000000000040201008040201008040000000000000000000000000000000000040201008040201008040201,8⟩,
  ⟨[14,10],0x314724b,0x280201000000000000000000000000000000000000000000000000280401008040000000000000000000000000000000000000000000080401008040201000000000000000000000000000000000000000080201008040201008040000000000000000000000000000000000040201008040201008040201,9⟩,
  ⟨[14,11],0x210620a,0x2802000000000000000000000000000000000000000000000000001402008040000000000000000000000000000000000000000000000402008040201000000000000000000000000000000000000000000401008040201008040000000000000000000000000000000000000201008040201008040201,10⟩,
  ⟨[14,12],0x10620a,0xc21401004000000000000000000000000000000000000000000000c002010040201000000000000000000000000000000000000000000401008040201008040000000000000000000000000000000000000201008040201008040201,11⟩,
  ⟨[14,13],0xc51c9,0x2010040000000000000000000000000000000000000000000000014010080201000000000000000000000000000000000000000000002008040201008040000000000000000000000000000000000000001008040201008040201,12⟩,
  ⟨[14,14],0xc51c9,0x5f01008000000000000000000000000000000000000000000000005e0a0080401000000000000000000000000000000000000000000014010040201008040000000000000000000000000000000000000001008040201008040201,13⟩,
  ⟨[15,5],0x8418828c,0x8040000000000000000000000000000000000000000000000000008040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000018040201008040201000000000000000000000000000000000000008040201008040201008040000000000000000000000000000000008040201008040201008040201,4⟩,
  ⟨[15,6],0x418828c,0x8040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000010040201008040201000000000000000000000000000000000000008040201008040201008040000000000000000000000000000000008040201008040201008040201,5⟩,
  ⟨[15,7],0x418828c,0x8040201000000000000000000000000000000000000000000000010040201008040000000000000000000000000000000000000000018040201008040201000000000000000000000000000000000000018040201008040201008040000000000000000000000000000000008040201008040201008040201,6⟩,
  ⟨[15,8],0x314724b,0x402010000000000000000000000000000000000000000000000000402010080400000000000000000000000000000000000000000000802010080402010000000000000000000000000000000000000000c0201008040201008040000000000000000000000000000000000040201008040201008040201,7⟩,
  ⟨[15,9],0x314724b,0x802010000000000000000000000000000000000000000000000000804010080400000000000000000000000000000000000000000000804010080402010000000000000000000000000000000000000000c0201008040201008040000000000000000000000000000000000040201008040201008040201,8⟩,
  ⟨[15,10],0x10620a,0x401008040000000000000000000000000000000000000000000000402008040201000000000000000000000000000000000000000000401008040201008040000000000000000000000000000000000000201008040201008040201,9⟩,
  ⟨[15,11],0x10620a,0x2802010040000000000000000000000000000000000000000000002802010040201000000000000000000000000000000000000000000602008040201008040000000000000000000000000000000000000201008040201008040201,10⟩,
  ⟨[15,12],0xc51c9,0x14010080000000000000000000000000000000000000000000000014010080201000000000000000000000000000000000000000000001008040201008040000000000000000000000000000000000000001008040201008040201,11⟩,
  ⟨[15,13],0xc51c9,0x5d01008000000000000000000000000000000000000000000000005c0a0080401000000000000000000000000000000000000000000002008040201008040000000000000000000000000000000000000001008040201008040201,12⟩,
  ⟨[15,14],0x441ca,0x800000000000000000000000000000000000000000000000002d850040200000000000000000000000000000000000000000005a010040201008040000000000000000000000000000000000000601008040201008040201,13⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,15],0x7,0x40201008040201,14⟩,
  ⟨[16,5],0x418828c,0x8040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000018040201008040201000000000000000000000000000000000000018080201008040201008040000000000000000000000000000000008040201008040201008040201,4⟩,
  ⟨[16,6],0x418828c,0x8040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000018040201008040201000000000000000000000000000000000000008080201008040201008040000000000000000000000000000000008040201008040201008040201,5⟩,
  ⟨[16,7],0x314724b,0x40201000000000000000000000000000000000000000000000000040201008040000000000000000000000000000000000000000000040201008040201000000000000000000000000000000000000000040201008040201008040000000000000000000000000000000000040201008040201008040201,6⟩,
  ⟨[16,8],0x10620a,0x201008040000000000000000000000000000000000000000000000201008040201000000000000000000000000000000000000000000201008040201008040000000000000000000000000000000000000201008040201008040201,7⟩,
  ⟨[16,9],0x10620a,0x401008040000000000000000000000000000000000000000000000401008040201000000000000000000000000000000000000000000201008040201008040000000000000000000000000000000000000201008040201008040201,8⟩,
  ⟨[16,10],0x10620a,0x1401008040000000000000000000000000000000000000000000000402008040201000000000000000000000000000000000000000000401008040201008040000000000000000000000000000000000000201008040201008040201,9⟩,
  ⟨[16,11],0x8,0x8040201008040201,10⟩,
  ⟨[16,12],0x8,0x8040201008040201,11⟩,
  ⟨[16,13],0x7,0x40201008040201,12⟩,
  ⟨[16,14],0x7,0x40201008040201,13⟩,
  ⟨[16,15],0x7,0x40201008040201,14⟩,
  ⟨[16,16],0x6,0x201008040201,15⟩,
  ⟨[17,5],0x418828c,0x8040201000000000000000000000000000000000000000000000008040201008040000000000000000000000000000000000000000018040201008040201000000000000000000000000000000000000018080201008040201008040000000000000000000000000000000008040201008040201008040201,4⟩,
  ⟨[17,6],0x14724b,0x40201008040000000000000000000000000000000000000000000040201008040201000000000000000000000000000000000000000080201008040201008040000000000000000000000000000000000040201008040201008040201,5⟩,
  ⟨[17,7],0x9,0x1008040201008040201,6⟩]
def gateData6 : Array RowGate := #[
  ⟨[17,8],0x9,0x1008040201008040201,7⟩,
  ⟨[17,9],0x8,0x8040201008040201,8⟩,
  ⟨[17,10],0x8,0x8040201008040201,9⟩,
  ⟨[17,11],0x8,0x8040201008040201,10⟩,
  ⟨[17,12],0x7,0x40201008040201,11⟩,
  ⟨[17,13],0x7,0x40201008040201,12⟩,
  ⟨[17,14],0x7,0x40201008040201,13⟩,
  ⟨[17,15],0x6,0x201008040201,14⟩,
  ⟨[17,16],0x6,0x201008040201,15⟩,
  ⟨[17,17],0x6,0x201008040201,16⟩,
  ⟨[18,5],0x9,0x1008040201008040201,4⟩,
  ⟨[18,6],0x9,0x1008040201008040201,5⟩,
  ⟨[18,7],0x9,0x1008040201008040201,6⟩,
  ⟨[18,8],0x8,0x8040201008040201,7⟩,
  ⟨[18,9],0x8,0x8040201008040201,8⟩,
  ⟨[18,10],0x8,0x8040201008040201,9⟩]
def gateData7 : Array RowGate := #[
  ⟨[18,11],0x7,0x40201008040201,10⟩,
  ⟨[18,12],0x7,0x40201008040201,11⟩,
  ⟨[18,13],0x7,0x40201008040201,12⟩,
  ⟨[18,14],0x6,0x201008040201,13⟩,
  ⟨[18,15],0x6,0x201008040201,14⟩,
  ⟨[18,16],0x6,0x201008040201,15⟩,
  ⟨[18,17],0x6,0x201008040201,16⟩,
  ⟨[18,18],0x5,0x1008040201,17⟩,
  ⟨[19,4],0x9,0x1008040201008040201,3⟩,
  ⟨[19,5],0x9,0x1008040201008040201,4⟩,
  ⟨[19,6],0x9,0x1008040201008040201,5⟩,
  ⟨[19,7],0x8,0x8040201008040201,6⟩,
  ⟨[19,8],0x8,0x8040201008040201,7⟩,
  ⟨[19,9],0x8,0x8040201008040201,8⟩,
  ⟨[19,10],0x7,0x40201008040201,9⟩,
  ⟨[19,11],0x7,0x40201008040201,10⟩]
def gateData8 : Array RowGate := #[
  ⟨[19,12],0x7,0x40201008040201,11⟩,
  ⟨[19,13],0x6,0x201008040201,12⟩,
  ⟨[19,14],0x6,0x201008040201,13⟩,
  ⟨[19,15],0x6,0x201008040201,14⟩,
  ⟨[19,16],0x6,0x201008040201,15⟩,
  ⟨[19,17],0x5,0x1008040201,16⟩,
  ⟨[19,18],0x1,0x1,17⟩,
  ⟨[19,19],0x1,0x1,18⟩,
  ⟨[20,4],0x9,0x1008040201008040201,3⟩,
  ⟨[20,5],0x9,0x1008040201008040201,4⟩,
  ⟨[20,6],0x8,0x8040201008040201,5⟩,
  ⟨[20,7],0x8,0x8040201008040201,6⟩,
  ⟨[20,8],0x8,0x8040201008040201,7⟩,
  ⟨[20,9],0x7,0x40201008040201,8⟩,
  ⟨[20,10],0x7,0x40201008040201,9⟩,
  ⟨[20,11],0x7,0x40201008040201,10⟩]
def gateData9 : Array RowGate := #[
  ⟨[20,12],0x6,0x201008040201,11⟩,
  ⟨[20,13],0x6,0x201008040201,12⟩,
  ⟨[20,14],0x6,0x201008040201,13⟩,
  ⟨[20,15],0x1,0x1,14⟩,
  ⟨[20,16],0x1,0x1,15⟩,
  ⟨[20,17],0x1,0x1,16⟩,
  ⟨[20,18],0x1,0x1,17⟩,
  ⟨[20,19],0x1,0x1,18⟩,
  ⟨[20,20],0x1,0x1,19⟩,
  ⟨[21,4],0x9,0x1008040201008040201,3⟩,
  ⟨[21,5],0x8,0x8040201008040201,4⟩,
  ⟨[21,6],0x8,0x8040201008040201,5⟩,
  ⟨[21,7],0x8,0x8040201008040201,6⟩,
  ⟨[21,8],0x7,0x40201008040201,7⟩,
  ⟨[21,9],0x7,0x40201008040201,8⟩,
  ⟨[21,10],0x7,0x40201008040201,9⟩]
def gateData10 : Array RowGate := #[
  ⟨[21,11],0x6,0x201008040201,10⟩,
  ⟨[21,12],0x1,0x1,11⟩,
  ⟨[21,13],0x1,0x1,12⟩,
  ⟨[21,14],0x1,0x1,13⟩,
  ⟨[21,15],0x1,0x1,14⟩,
  ⟨[21,16],0x1,0x1,15⟩,
  ⟨[21,17],0x1,0x1,16⟩,
  ⟨[21,18],0x1,0x1,17⟩,
  ⟨[21,19],0x1,0x1,18⟩,
  ⟨[21,20],0x1,0x1,19⟩,
  ⟨[21,21],0x1,0x1,20⟩,
  ⟨[22,4],0x8,0x8040201008040201,3⟩,
  ⟨[22,5],0x8,0x8040201008040201,4⟩,
  ⟨[22,6],0x8,0x8040201008040201,5⟩,
  ⟨[22,7],0x7,0x40201008040201,6⟩,
  ⟨[22,8],0x7,0x40201008040201,7⟩]
def gateData11 : Array RowGate := #[
  ⟨[22,9],0x1,0x1,8⟩,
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
  ⟨[26,3],0x1,0x1,2⟩,
  ⟨[26,4],0x1,0x1,3⟩,
  ⟨[26,5],0x1,0x1,4⟩]
def gateData16 : Array RowGate := #[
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
  ⟨[26,20],0x1,0x1,19⟩,
  ⟨[26,21],0x1,0x1,20⟩]
def gateData17 : Array RowGate := #[
  ⟨[26,22],0x1,0x1,21⟩,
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
  ⟨[27,15],0x1,0x1,14⟩,
  ⟨[27,16],0x1,0x1,15⟩,
  ⟨[27,17],0x1,0x1,16⟩]
def gateData18 : Array RowGate := #[
  ⟨[27,18],0x1,0x1,17⟩,
  ⟨[27,19],0x1,0x1,18⟩,
  ⟨[27,20],0x1,0x1,19⟩,
  ⟨[28,3],0x1,0x1,2⟩,
  ⟨[28,4],0x1,0x1,3⟩,
  ⟨[28,5],0x1,0x1,4⟩,
  ⟨[28,6],0x1,0x1,5⟩,
  ⟨[28,7],0x1,0x1,6⟩,
  ⟨[28,8],0x1,0x1,7⟩,
  ⟨[28,9],0x1,0x1,8⟩,
  ⟨[28,10],0x1,0x1,9⟩,
  ⟨[28,11],0x1,0x1,10⟩,
  ⟨[28,12],0x1,0x1,11⟩,
  ⟨[28,13],0x1,0x1,12⟩,
  ⟨[28,14],0x1,0x1,13⟩,
  ⟨[28,15],0x1,0x1,14⟩]
def gateData19 : Array RowGate := #[
  ⟨[28,16],0x1,0x1,15⟩,
  ⟨[28,17],0x1,0x1,16⟩,
  ⟨[28,18],0x1,0x1,17⟩,
  ⟨[29,3],0x1,0x1,2⟩,
  ⟨[29,4],0x1,0x1,3⟩,
  ⟨[29,5],0x1,0x1,4⟩,
  ⟨[29,6],0x1,0x1,5⟩,
  ⟨[29,7],0x1,0x1,6⟩,
  ⟨[29,8],0x1,0x1,7⟩,
  ⟨[29,9],0x1,0x1,8⟩,
  ⟨[29,10],0x1,0x1,9⟩,
  ⟨[29,11],0x1,0x1,10⟩,
  ⟨[29,12],0x1,0x1,11⟩,
  ⟨[29,13],0x1,0x1,12⟩,
  ⟨[29,14],0x1,0x1,13⟩,
  ⟨[29,15],0x1,0x1,14⟩]
def gateData20 : Array RowGate := #[
  ⟨[29,16],0x1,0x1,15⟩,
  ⟨[30,3],0x1,0x1,2⟩,
  ⟨[30,4],0x1,0x1,3⟩,
  ⟨[30,5],0x1,0x1,4⟩,
  ⟨[30,6],0x1,0x1,5⟩,
  ⟨[30,7],0x1,0x1,6⟩,
  ⟨[30,8],0x1,0x1,7⟩,
  ⟨[30,9],0x1,0x1,8⟩,
  ⟨[30,10],0x1,0x1,9⟩,
  ⟨[30,11],0x1,0x1,10⟩,
  ⟨[30,12],0x1,0x1,11⟩,
  ⟨[30,13],0x1,0x1,12⟩,
  ⟨[30,14],0x1,0x1,13⟩,
  ⟨[31,3],0x1,0x1,2⟩,
  ⟨[31,4],0x1,0x1,3⟩,
  ⟨[31,5],0x1,0x1,4⟩]
def gateData21 : Array RowGate := #[
  ⟨[31,6],0x1,0x1,5⟩,
  ⟨[31,7],0x1,0x1,6⟩,
  ⟨[31,8],0x1,0x1,7⟩,
  ⟨[31,9],0x1,0x1,8⟩,
  ⟨[31,10],0x1,0x1,9⟩,
  ⟨[31,11],0x1,0x1,10⟩,
  ⟨[31,12],0x1,0x1,11⟩,
  ⟨[32,3],0x1,0x1,2⟩,
  ⟨[32,4],0x1,0x1,3⟩,
  ⟨[32,5],0x1,0x1,4⟩,
  ⟨[32,6],0x1,0x1,5⟩,
  ⟨[32,7],0x1,0x1,6⟩,
  ⟨[32,8],0x1,0x1,7⟩,
  ⟨[32,9],0x1,0x1,8⟩,
  ⟨[32,10],0x1,0x1,9⟩,
  ⟨[33,3],0x1,0x1,2⟩]
def gateData22 : Array RowGate := #[
  ⟨[33,4],0x1,0x1,3⟩,
  ⟨[33,5],0x1,0x1,4⟩,
  ⟨[33,6],0x1,0x1,5⟩,
  ⟨[33,7],0x1,0x1,6⟩,
  ⟨[33,8],0x1,0x1,7⟩,
  ⟨[34,3],0x1,0x1,2⟩,
  ⟨[34,4],0x1,0x1,3⟩,
  ⟨[34,5],0x1,0x1,4⟩,
  ⟨[34,6],0x1,0x1,5⟩,
  ⟨[35,3],0x1,0x1,2⟩,
  ⟨[35,4],0x1,0x1,3⟩,
  ⟨[37,37],0x1,0x1,36⟩,
  ⟨[38,36],0x1,0x1,35⟩,
  ⟨[39,35],0x1,0x1,34⟩,
  ⟨[40,34],0x1,0x1,33⟩,
  ⟨[41,33],0x1,0x1,32⟩]
def gateData23 : Array RowGate := #[
  ⟨[42,32],0x1,0x1,31⟩,
  ⟨[43,31],0x1,0x1,30⟩,
  ⟨[44,30],0x1,0x1,29⟩,
  ⟨[45,29],0x1,0x1,28⟩,
  ⟨[46,28],0x1,0x1,27⟩,
  ⟨[47,27],0x1,0x1,26⟩,
  ⟨[48,26],0x1,0x1,25⟩,
  ⟨[49,25],0x1,0x1,24⟩,
  ⟨[50,24],0x1,0x1,23⟩,
  ⟨[51,23],0x1,0x1,22⟩,
  ⟨[52,22],0x1,0x1,21⟩,
  ⟨[53,21],0x1,0x1,20⟩,
  ⟨[54,20],0x1,0x1,19⟩,
  ⟨[55,19],0x1,0x1,18⟩,
  ⟨[56,18],0x1,0x1,17⟩,
  ⟨[57,17],0x1,0x1,16⟩]
def gateData24 : Array RowGate := #[
  ⟨[58,16],0x1,0x1,15⟩,
  ⟨[59,15],0x1,0x1,14⟩,
  ⟨[60,14],0x1,0x1,13⟩,
  ⟨[61,13],0x1,0x1,12⟩,
  ⟨[62,12],0x1,0x1,11⟩,
  ⟨[63,11],0x1,0x1,10⟩,
  ⟨[64,10],0x1,0x1,9⟩,
  ⟨[65,9],0x1,0x1,8⟩,
  ⟨[66,8],0x1,0x1,7⟩,
  ⟨[67,7],0x1,0x1,6⟩,
  ⟨[68,6],0x1,0x1,5⟩,
  ⟨[69,5],0x1,0x1,4⟩,
  ⟨[70,4],0x1,0x1,3⟩,
  ⟨[71,3],0x1,0x1,2⟩,
  ⟨[72,2],0x1,0x1,1⟩,
  ⟨[9,9,9],0xc624c,0x8030180000000000000000000000000000000000000000000004e12040201008000000000000000000000000000000000000000b84e12090482412090200000000000000000000000000000000028000000000000000000000000,38⟩]
def gateData25 : Array RowGate := #[
  ⟨[10,9,9],0x8520a,0x178340000000000000000000000000000000000000000000000022040180c06000000000000000000000000000000000000000004e12090201008040200000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[10,10,8],0x8520a,0x68340000000000000000000000000000000000000000000000008040180c06000000000000000000000000000000000000000002412090201008040200000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[10,10,9],0x8520a,0x3034000000000000000000000000000000000000000000000004a040200c06000000000000000000000000000000000000000004e12090481008040200000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[10,10,10],0x85209,0x110180000000000000000000000000000000000000000000000059110201006000000000000000000000000000000000000000004e27138482408040200000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[11,9,9],0x4520a,0x58000000000000000000000000000000000000000000000003d030181a0d000000000000000000000000000000000000000004422040201008030180000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[11,10,8],0x4520a,0x58000000000000000000000000000000000000000000000003d030181a0d000000000000000000000000000000000000000004422040201008030180000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[11,10,9],0x41c9,0x1e8180c0d000000000000000000000000000000000000000000022040201008040180000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[11,10,10],0x4189,0x110180c06000000000000000000000000000000000000000000000138201008040200000000000000000000000000000000000000005000000000000000000,41⟩,
  ⟨[11,11,7],0x4520a,0x58000000000000000000000000000000000000000000000003d030181a0d000000000000000000000000000000000000000004408040201008030180000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[11,11,8],0x4209,0x178180c0d000000000000000000000000000000000000000009422040201008040180000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[11,11,9],0x4189,0x110180c06000000000000000000000000000000000000000000000138201008040200000000000000000000000000000000000000000000000000000000000,44⟩,
  ⟨[11,11,10],0x3148,0x180c06000000000000000000000000000000000000000000000000201008040200000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[11,11,11],0x2148,0xc06000000000000000000000000000000000000000000000000481008040200000000000000000000000000000000000000000028000000000000000,46⟩,
  ⟨[12,9,9],0x4189,0x210341a16000000000000000000000000000000000000000000000040180c06030180000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[12,10,8],0x4189,0x210341a16000000000000000000000000000000000000000000000040180c06030180000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[12,10,9],0x3189,0x341a0d000000000000000000000000000000000000000000000040200c06030180000000000000000000000000000000000000000000000000000000000,40⟩]
def gateData26 : Array RowGate := #[
  ⟨[12,10,10],0x3148,0xbc1a0d000000000000000000000000000000000000000000000000201006030180000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[12,11,7],0x4189,0x210341a16000000000000000000000000000000000000000000000040180c06030180000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[12,11,8],0x4189,0x178341a0d000000000000000000000000000000000000000000000040200c06030180000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[12,11,9],0x3148,0xbc1a0d000000000000000000000000000000000000000000000000201006030180000000000000000000000000000000000000000000000000000000000,44⟩,
  ⟨[12,11,10],0x3147,0x181a0d000000000000000000000000000000000000000000000000201008030180000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[12,11,11],0x1107,0xd000000000000000000000000000000000000000000000000001008040180000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[12,12,7],0x3189,0x341a0d000000000000000000000000000000000000000000000040200c06030180000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[12,12,8],0x3148,0xbc1a0d000000000000000000000000000000000000000000000000201006030180000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[12,12,9],0x3147,0x181a0d000000000000000000000000000000000000000000000000201008030180000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[12,12,10],0x1107,0xd000000000000000000000000000000000000000000000000001008040180000000000000000000000000000000000000000000000000000000000,50⟩,
  ⟨[12,12,11],0x1107,0x6000000000000000000000000000000000000000000000000001008040200000000000000000000000000000000000000000000140000000000000,51⟩,
  ⟨[12,12,12],0x1107,0x6000000000000000000000000000000000000000000000000004e08040200000000000000000000000000000000000000000000140a00000000000,52⟩,
  ⟨[13,9,9],0x3189,0x1602c29000000000000000000000000000000000000000000000178180c0d068340000000000000000000000000000000000000005000000000000000000,38⟩,
  ⟨[13,10,8],0x3189,0x582c29000000000000000000000000000000000000000000000030180c0d068340000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[13,10,9],0x2148,0x2c16000000000000000000000000000000000000000000000000180c06068340000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[13,10,10],0x1107,0x16000000000000000000000000000000000000000000000000000c06030340000000000000000000000000000000000000000000140000000000000,41⟩]
def gateData27 : Array RowGate := #[
  ⟨[13,11,7],0x3189,0x582c29000000000000000000000000000000000000000000000030180c0d068340000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[13,11,8],0x3147,0x1242c16000000000000000000000000000000000000000000000000180c06068340000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[13,11,9],0x1107,0x16000000000000000000000000000000000000000000000000000c06030340000000000000000000000000000000000000000000000000000000000,44⟩,
  ⟨[13,11,10],0x1107,0x16000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[13,11,11],0x1107,0xd000000000000000000000000000000000000000000000000004406030180000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[13,12,7],0x2148,0x2c16000000000000000000000000000000000000000000000000180c06068340000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[13,12,8],0x1107,0x16000000000000000000000000000000000000000000000000000c06030340000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[13,12,9],0x1107,0x16000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[13,12,10],0x1107,0xd000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000000000000000000,50⟩,
  ⟨[13,12,11],0x5,0x0,51⟩,
  ⟨[13,12,12],0x5,0x0,52⟩,
  ⟨[13,13,6],0x3147,0x1242c16000000000000000000000000000000000000000000000000180c06068340000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[13,13,7],0x1107,0x16000000000000000000000000000000000000000000000000000c06030340000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[13,13,8],0x1107,0x16000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[13,13,9],0x1107,0xd000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000000000000000000,56⟩,
  ⟨[13,13,10],0x5,0x0,57⟩]
def gateData28 : Array RowGate := #[
  ⟨[13,13,11],0x5,0x0,58⟩,
  ⟨[13,13,12],0x5,0x0,59⟩,
  ⟨[13,13,13],0x5,0x0,60⟩,
  ⟨[14,9,9],0x2148,0x5229000000000000000000000000000000000000000000000000341a0d068580000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[14,10,8],0x2148,0x5229000000000000000000000000000000000000000000000000341a0d068580000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[14,10,9],0x6,0x0,40⟩,
  ⟨[14,10,10],0x6,0x0,41⟩,
  ⟨[14,11,7],0x2148,0x5229000000000000000000000000000000000000000000000000341a0d068580000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[14,11,8],0x6,0x0,43⟩,
  ⟨[14,11,9],0x6,0x0,44⟩,
  ⟨[14,11,10],0x6,0x0,45⟩,
  ⟨[14,11,11],0x5,0x0,46⟩,
  ⟨[14,12,7],0x6,0x0,47⟩,
  ⟨[14,12,8],0x6,0x0,48⟩,
  ⟨[14,12,9],0x6,0x0,49⟩,
  ⟨[14,12,10],0x5,0x0,50⟩]
def gateData29 : Array RowGate := #[
  ⟨[14,12,11],0x5,0x0,51⟩,
  ⟨[14,12,12],0x5,0x0,52⟩,
  ⟨[14,13,6],0x6,0x0,53⟩,
  ⟨[14,13,7],0x6,0x0,54⟩,
  ⟨[14,13,8],0x6,0x0,55⟩,
  ⟨[14,13,9],0x5,0x0,56⟩,
  ⟨[14,13,10],0x5,0x0,57⟩,
  ⟨[14,13,11],0x5,0x0,58⟩,
  ⟨[14,13,12],0x5,0x0,59⟩,
  ⟨[14,13,13],0x4,0x0,60⟩,
  ⟨[14,14,6],0x6,0x0,61⟩,
  ⟨[14,14,7],0x6,0x0,62⟩,
  ⟨[14,14,8],0x5,0x0,63⟩,
  ⟨[14,14,9],0x5,0x0,64⟩,
  ⟨[14,14,10],0x5,0x0,65⟩,
  ⟨[14,14,11],0x5,0x0,66⟩]
def gateData30 : Array RowGate := #[
  ⟨[14,14,12],0x4,0x0,67⟩,
  ⟨[14,14,13],0x4,0x0,68⟩,
  ⟨[14,14,14],0x4,0x0,69⟩,
  ⟨[15,9,9],0x6,0x0,38⟩,
  ⟨[15,10,8],0x6,0x0,39⟩,
  ⟨[15,10,9],0x6,0x0,40⟩,
  ⟨[15,10,10],0x6,0x0,41⟩,
  ⟨[15,11,7],0x6,0x0,42⟩,
  ⟨[15,11,8],0x6,0x0,43⟩,
  ⟨[15,11,9],0x6,0x0,44⟩,
  ⟨[15,11,10],0x5,0x0,45⟩,
  ⟨[15,11,11],0x5,0x0,46⟩,
  ⟨[15,12,7],0x6,0x0,47⟩,
  ⟨[15,12,8],0x6,0x0,48⟩,
  ⟨[15,12,9],0x5,0x0,49⟩,
  ⟨[15,12,10],0x5,0x0,50⟩]
def gateData31 : Array RowGate := #[
  ⟨[15,12,11],0x5,0x0,51⟩,
  ⟨[15,12,12],0x5,0x0,52⟩,
  ⟨[15,13,6],0x6,0x0,53⟩,
  ⟨[15,13,7],0x6,0x0,54⟩,
  ⟨[15,13,8],0x5,0x0,55⟩,
  ⟨[15,13,9],0x5,0x0,56⟩,
  ⟨[15,13,10],0x5,0x0,57⟩,
  ⟨[15,13,11],0x5,0x0,58⟩,
  ⟨[15,13,12],0x4,0x0,59⟩,
  ⟨[15,13,13],0x4,0x0,60⟩,
  ⟨[15,14,6],0x6,0x0,61⟩,
  ⟨[15,14,7],0x5,0x0,62⟩,
  ⟨[15,14,8],0x5,0x0,63⟩,
  ⟨[15,14,9],0x5,0x0,64⟩,
  ⟨[15,14,10],0x5,0x0,65⟩,
  ⟨[15,14,11],0x4,0x0,66⟩]
def gateData32 : Array RowGate := #[
  ⟨[15,14,12],0x4,0x0,67⟩,
  ⟨[15,14,13],0x4,0x0,68⟩,
  ⟨[15,14,14],0x4,0x0,69⟩,
  ⟨[15,15,5],0x6,0x0,70⟩,
  ⟨[15,15,6],0x5,0x0,71⟩,
  ⟨[15,15,7],0x5,0x0,72⟩,
  ⟨[15,15,8],0x5,0x0,73⟩,
  ⟨[15,15,9],0x5,0x0,74⟩,
  ⟨[15,15,10],0x4,0x0,75⟩,
  ⟨[15,15,11],0x4,0x0,76⟩,
  ⟨[15,15,12],0x4,0x0,77⟩,
  ⟨[15,15,13],0x4,0x0,78⟩,
  ⟨[15,15,14],0x4,0x28000000,79⟩,
  ⟨[15,15,15],0x1,0x0,80⟩,
  ⟨[16,9,9],0x6,0x0,38⟩,
  ⟨[16,10,8],0x6,0x0,39⟩]
def gateData33 : Array RowGate := #[
  ⟨[16,10,9],0x6,0x0,40⟩,
  ⟨[16,10,10],0x5,0x0,41⟩,
  ⟨[16,11,7],0x6,0x0,42⟩,
  ⟨[16,11,8],0x6,0x0,43⟩,
  ⟨[16,11,9],0x5,0x0,44⟩,
  ⟨[16,11,10],0x5,0x0,45⟩,
  ⟨[16,11,11],0x5,0x0,46⟩,
  ⟨[16,12,7],0x6,0x0,47⟩,
  ⟨[16,12,8],0x5,0x0,48⟩,
  ⟨[16,12,9],0x5,0x0,49⟩,
  ⟨[16,12,10],0x5,0x0,50⟩,
  ⟨[16,12,11],0x5,0x0,51⟩,
  ⟨[16,12,12],0x4,0x0,52⟩,
  ⟨[16,13,6],0x6,0x0,53⟩,
  ⟨[16,13,7],0x5,0x0,54⟩,
  ⟨[16,13,8],0x5,0x0,55⟩]
def gateData34 : Array RowGate := #[
  ⟨[16,13,9],0x5,0x0,56⟩,
  ⟨[16,13,10],0x5,0x0,57⟩,
  ⟨[16,13,11],0x4,0x0,58⟩,
  ⟨[16,13,12],0x4,0x0,59⟩,
  ⟨[16,13,13],0x4,0x0,60⟩,
  ⟨[16,14,6],0x5,0x0,61⟩,
  ⟨[16,14,7],0x5,0x0,62⟩,
  ⟨[16,14,8],0x5,0x0,63⟩,
  ⟨[16,14,9],0x5,0x0,64⟩,
  ⟨[16,14,10],0x4,0x0,65⟩,
  ⟨[16,14,11],0x4,0x0,66⟩,
  ⟨[16,14,12],0x4,0x0,67⟩,
  ⟨[16,14,13],0x1,0x0,68⟩,
  ⟨[16,14,14],0x1,0x0,69⟩,
  ⟨[16,15,5],0x5,0x0,70⟩,
  ⟨[16,15,6],0x5,0x0,71⟩]
def gateData35 : Array RowGate := #[
  ⟨[16,15,7],0x5,0x0,72⟩,
  ⟨[16,15,8],0x5,0x0,73⟩,
  ⟨[16,15,9],0x4,0x0,74⟩,
  ⟨[16,15,10],0x4,0x0,75⟩,
  ⟨[16,15,11],0x4,0x0,76⟩,
  ⟨[16,15,12],0x1,0x0,77⟩,
  ⟨[16,15,13],0x1,0x0,78⟩,
  ⟨[16,15,14],0x1,0x0,79⟩,
  ⟨[16,15,15],0x1,0x0,80⟩,
  ⟨[16,16,5],0x5,0x0,81⟩,
  ⟨[16,16,6],0x5,0x0,82⟩,
  ⟨[16,16,7],0x5,0x0,83⟩,
  ⟨[16,16,8],0x4,0x0,84⟩,
  ⟨[16,16,9],0x4,0x0,85⟩,
  ⟨[16,16,10],0x4,0x0,86⟩,
  ⟨[16,16,11],0x1,0x0,87⟩]
def gateData36 : Array RowGate := #[
  ⟨[16,16,12],0x1,0x0,88⟩,
  ⟨[16,16,13],0x1,0x0,89⟩,
  ⟨[16,16,14],0x1,0x0,90⟩,
  ⟨[16,16,15],0x1,0x0,91⟩,
  ⟨[16,16,16],0x1,0x0,92⟩,
  ⟨[17,9,9],0x6,0x0,38⟩,
  ⟨[17,10,8],0x6,0x0,39⟩,
  ⟨[17,10,9],0x5,0x0,40⟩,
  ⟨[17,10,10],0x5,0x0,41⟩,
  ⟨[17,11,7],0x6,0x0,42⟩,
  ⟨[17,11,8],0x5,0x0,43⟩,
  ⟨[17,11,9],0x5,0x0,44⟩,
  ⟨[17,11,10],0x5,0x0,45⟩,
  ⟨[17,11,11],0x5,0x0,46⟩,
  ⟨[17,12,7],0x5,0x0,47⟩,
  ⟨[17,12,8],0x5,0x0,48⟩]
def gateData37 : Array RowGate := #[
  ⟨[17,12,9],0x5,0x0,49⟩,
  ⟨[17,12,10],0x5,0x0,50⟩,
  ⟨[17,12,11],0x4,0x0,51⟩,
  ⟨[17,12,12],0x1,0x0,52⟩,
  ⟨[17,13,6],0x5,0x0,53⟩,
  ⟨[17,13,7],0x5,0x0,54⟩,
  ⟨[17,13,8],0x5,0x0,55⟩,
  ⟨[17,13,9],0x5,0x0,56⟩,
  ⟨[17,13,10],0x4,0x0,57⟩,
  ⟨[17,13,11],0x1,0x0,58⟩,
  ⟨[17,13,12],0x1,0x0,59⟩,
  ⟨[17,13,13],0x1,0x0,60⟩,
  ⟨[17,14,6],0x5,0x0,61⟩,
  ⟨[17,14,7],0x5,0x0,62⟩,
  ⟨[17,14,8],0x5,0x0,63⟩,
  ⟨[17,14,9],0x4,0x0,64⟩]
def gateData38 : Array RowGate := #[
  ⟨[17,14,10],0x1,0x0,65⟩,
  ⟨[17,14,11],0x1,0x0,66⟩,
  ⟨[17,14,12],0x1,0x0,67⟩,
  ⟨[17,14,13],0x1,0x0,68⟩,
  ⟨[17,14,14],0x1,0x0,69⟩,
  ⟨[17,15,5],0x5,0x0,70⟩,
  ⟨[17,15,6],0x5,0x0,71⟩,
  ⟨[17,15,7],0x5,0x0,72⟩,
  ⟨[17,15,8],0x4,0x0,73⟩,
  ⟨[17,15,9],0x1,0x0,74⟩,
  ⟨[17,15,10],0x1,0x0,75⟩,
  ⟨[17,15,11],0x1,0x0,76⟩,
  ⟨[17,15,12],0x1,0x0,77⟩,
  ⟨[17,15,13],0x1,0x0,78⟩,
  ⟨[17,15,14],0x1,0x0,79⟩,
  ⟨[17,15,15],0x1,0x0,80⟩]
def gateData39 : Array RowGate := #[
  ⟨[17,16,5],0x5,0x0,81⟩,
  ⟨[17,16,6],0x5,0x0,82⟩,
  ⟨[17,16,7],0x4,0x0,83⟩,
  ⟨[17,16,8],0x1,0x0,84⟩,
  ⟨[17,16,9],0x1,0x0,85⟩,
  ⟨[17,16,10],0x1,0x0,86⟩,
  ⟨[17,16,11],0x1,0x0,87⟩,
  ⟨[17,16,12],0x1,0x0,88⟩,
  ⟨[17,16,13],0x1,0x0,89⟩,
  ⟨[17,16,14],0x1,0x0,90⟩,
  ⟨[17,16,15],0x1,0x0,91⟩,
  ⟨[17,16,16],0x1,0x0,92⟩,
  ⟨[17,17,5],0x5,0x0,93⟩,
  ⟨[17,17,6],0x4,0x0,94⟩,
  ⟨[17,17,7],0x1,0x0,95⟩,
  ⟨[17,17,8],0x1,0x0,96⟩]
def gateData40 : Array RowGate := #[
  ⟨[17,17,9],0x1,0x0,97⟩,
  ⟨[17,17,10],0x1,0x0,98⟩,
  ⟨[17,17,11],0x1,0x0,99⟩,
  ⟨[17,17,12],0x1,0x0,100⟩,
  ⟨[17,17,13],0x1,0x0,101⟩,
  ⟨[17,17,14],0x1,0x0,102⟩,
  ⟨[17,17,15],0x1,0x0,103⟩,
  ⟨[17,17,16],0x1,0x0,104⟩,
  ⟨[17,17,17],0x1,0x0,105⟩,
  ⟨[18,9,9],0x5,0x0,38⟩,
  ⟨[18,10,8],0x5,0x0,39⟩,
  ⟨[18,10,9],0x5,0x0,40⟩,
  ⟨[18,10,10],0x5,0x0,41⟩,
  ⟨[18,11,7],0x5,0x0,42⟩,
  ⟨[18,11,8],0x5,0x0,43⟩,
  ⟨[18,11,9],0x5,0x0,44⟩]
def gateData41 : Array RowGate := #[
  ⟨[18,11,10],0x1,0x0,45⟩,
  ⟨[18,11,11],0x1,0x0,46⟩,
  ⟨[18,12,7],0x5,0x0,47⟩,
  ⟨[18,12,8],0x5,0x0,48⟩,
  ⟨[18,12,9],0x1,0x0,49⟩,
  ⟨[18,12,10],0x1,0x0,50⟩,
  ⟨[18,12,11],0x1,0x0,51⟩,
  ⟨[18,12,12],0x1,0x0,52⟩,
  ⟨[18,13,6],0x5,0x0,53⟩,
  ⟨[18,13,7],0x5,0x0,54⟩,
  ⟨[18,13,8],0x1,0x0,55⟩,
  ⟨[18,13,9],0x1,0x0,56⟩,
  ⟨[18,13,10],0x1,0x0,57⟩,
  ⟨[18,13,11],0x1,0x0,58⟩,
  ⟨[18,13,12],0x1,0x0,59⟩,
  ⟨[18,13,13],0x1,0x0,60⟩]
def gateData42 : Array RowGate := #[
  ⟨[18,14,6],0x5,0x0,61⟩,
  ⟨[18,14,7],0x1,0x0,62⟩,
  ⟨[18,14,8],0x1,0x0,63⟩,
  ⟨[18,14,9],0x1,0x0,64⟩,
  ⟨[18,14,10],0x1,0x0,65⟩,
  ⟨[18,14,11],0x1,0x0,66⟩,
  ⟨[18,14,12],0x1,0x0,67⟩,
  ⟨[18,14,13],0x1,0x0,68⟩,
  ⟨[18,14,14],0x1,0x0,69⟩,
  ⟨[18,15,5],0x5,0x0,70⟩,
  ⟨[18,15,6],0x1,0x0,71⟩,
  ⟨[18,15,7],0x1,0x0,72⟩,
  ⟨[18,15,8],0x1,0x0,73⟩,
  ⟨[18,15,9],0x1,0x0,74⟩,
  ⟨[18,15,10],0x1,0x0,75⟩,
  ⟨[18,15,11],0x1,0x0,76⟩]
def gateData43 : Array RowGate := #[
  ⟨[18,15,12],0x1,0x0,77⟩,
  ⟨[18,15,13],0x1,0x0,78⟩,
  ⟨[18,15,14],0x1,0x0,79⟩,
  ⟨[18,15,15],0x1,0x0,80⟩,
  ⟨[18,16,5],0x1,0x0,81⟩,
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
  ⟨[18,16,16],0x1,0x0,92⟩]
def gateData44 : Array RowGate := #[
  ⟨[18,17,5],0x1,0x0,93⟩,
  ⟨[18,17,6],0x1,0x0,94⟩,
  ⟨[18,17,7],0x1,0x0,95⟩,
  ⟨[18,17,8],0x1,0x0,96⟩,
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
  ⟨[18,18,7],0x1,0x0,108⟩]
def gateData45 : Array RowGate := #[
  ⟨[18,18,8],0x1,0x0,109⟩,
  ⟨[18,18,9],0x1,0x0,110⟩,
  ⟨[18,18,10],0x1,0x0,111⟩,
  ⟨[18,18,11],0x1,0x0,112⟩,
  ⟨[18,18,12],0x1,0x0,113⟩,
  ⟨[18,18,13],0x1,0x0,114⟩,
  ⟨[18,18,14],0x1,0x0,115⟩,
  ⟨[18,18,15],0x1,0x0,116⟩,
  ⟨[18,18,16],0x1,0x0,117⟩,
  ⟨[18,18,17],0x1,0x0,118⟩,
  ⟨[18,18,18],0x1,0x0,119⟩,
  ⟨[19,9,9],0x1,0x0,38⟩,
  ⟨[19,10,8],0x1,0x0,39⟩,
  ⟨[19,10,9],0x1,0x0,40⟩,
  ⟨[19,10,10],0x1,0x0,41⟩,
  ⟨[19,11,7],0x1,0x0,42⟩]
def gateData46 : Array RowGate := #[
  ⟨[19,11,8],0x1,0x0,43⟩,
  ⟨[19,11,9],0x1,0x0,44⟩,
  ⟨[19,11,10],0x1,0x0,45⟩,
  ⟨[19,11,11],0x1,0x0,46⟩,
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
  ⟨[19,13,11],0x1,0x0,58⟩]
def gateData47 : Array RowGate := #[
  ⟨[19,13,12],0x1,0x0,59⟩,
  ⟨[19,13,13],0x1,0x0,60⟩,
  ⟨[19,14,6],0x1,0x0,61⟩,
  ⟨[19,14,7],0x1,0x0,62⟩,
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
  ⟨[19,15,9],0x1,0x0,74⟩]
def gateData48 : Array RowGate := #[
  ⟨[19,15,10],0x1,0x0,75⟩,
  ⟨[19,15,11],0x1,0x0,76⟩,
  ⟨[19,15,12],0x1,0x0,77⟩,
  ⟨[19,15,13],0x1,0x0,78⟩,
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
  ⟨[19,16,14],0x1,0x0,90⟩]
def gateData49 : Array RowGate := #[
  ⟨[19,16,15],0x1,0x0,91⟩,
  ⟨[19,16,16],0x1,0x0,92⟩,
  ⟨[19,17,5],0x1,0x0,93⟩,
  ⟨[19,17,6],0x1,0x0,94⟩,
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
  ⟨[19,18,5],0x1,0x0,106⟩]
def gateData50 : Array RowGate := #[
  ⟨[19,18,6],0x1,0x0,107⟩,
  ⟨[19,18,7],0x1,0x0,108⟩,
  ⟨[19,18,8],0x1,0x0,109⟩,
  ⟨[19,18,9],0x1,0x0,110⟩,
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
  ⟨[19,19,6],0x1,0x0,122⟩]
def gateData51 : Array RowGate := #[
  ⟨[19,19,7],0x1,0x0,123⟩,
  ⟨[19,19,8],0x1,0x0,124⟩,
  ⟨[19,19,9],0x1,0x0,125⟩,
  ⟨[19,19,10],0x1,0x0,126⟩,
  ⟨[19,19,11],0x1,0x0,127⟩,
  ⟨[19,19,12],0x1,0x0,128⟩,
  ⟨[19,19,13],0x1,0x0,129⟩,
  ⟨[19,19,14],0x1,0x0,130⟩,
  ⟨[19,19,15],0x1,0x0,131⟩,
  ⟨[19,19,16],0x1,0x0,132⟩,
  ⟨[19,19,17],0x1,0x0,133⟩,
  ⟨[20,9,9],0x1,0x0,38⟩,
  ⟨[20,10,8],0x1,0x0,39⟩,
  ⟨[20,10,9],0x1,0x0,40⟩,
  ⟨[20,10,10],0x1,0x0,41⟩,
  ⟨[20,11,7],0x1,0x0,42⟩]
def gateData52 : Array RowGate := #[
  ⟨[20,11,8],0x1,0x0,43⟩,
  ⟨[20,11,9],0x1,0x0,44⟩,
  ⟨[20,11,10],0x1,0x0,45⟩,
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
  ⟨[20,13,11],0x1,0x0,58⟩]
def gateData53 : Array RowGate := #[
  ⟨[20,13,12],0x1,0x0,59⟩,
  ⟨[20,13,13],0x1,0x0,60⟩,
  ⟨[20,14,6],0x1,0x0,61⟩,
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
  ⟨[20,15,9],0x1,0x0,74⟩]
def gateData54 : Array RowGate := #[
  ⟨[20,15,10],0x1,0x0,75⟩,
  ⟨[20,15,11],0x1,0x0,76⟩,
  ⟨[20,15,12],0x1,0x0,77⟩,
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
  ⟨[20,16,14],0x1,0x0,90⟩]
def gateData55 : Array RowGate := #[
  ⟨[20,16,15],0x1,0x0,91⟩,
  ⟨[20,16,16],0x1,0x0,92⟩,
  ⟨[20,17,5],0x1,0x0,93⟩,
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
  ⟨[20,18,5],0x1,0x0,106⟩]
def gateData56 : Array RowGate := #[
  ⟨[20,18,6],0x1,0x0,107⟩,
  ⟨[20,18,7],0x1,0x0,108⟩,
  ⟨[20,18,8],0x1,0x0,109⟩,
  ⟨[20,18,9],0x1,0x0,110⟩,
  ⟨[20,18,10],0x1,0x0,111⟩,
  ⟨[20,18,11],0x1,0x0,112⟩,
  ⟨[20,18,12],0x1,0x0,113⟩,
  ⟨[20,18,13],0x1,0x0,114⟩,
  ⟨[20,18,14],0x1,0x0,115⟩,
  ⟨[20,18,15],0x1,0x0,116⟩,
  ⟨[20,18,16],0x1,0x0,117⟩,
  ⟨[20,19,4],0x1,0x0,120⟩,
  ⟨[20,19,5],0x1,0x0,121⟩,
  ⟨[20,19,6],0x1,0x0,122⟩,
  ⟨[20,19,7],0x1,0x0,123⟩,
  ⟨[20,19,8],0x1,0x0,124⟩]
def gateData57 : Array RowGate := #[
  ⟨[20,19,9],0x1,0x0,125⟩,
  ⟨[20,19,10],0x1,0x0,126⟩,
  ⟨[20,19,11],0x1,0x0,127⟩,
  ⟨[20,19,12],0x1,0x0,128⟩,
  ⟨[20,19,13],0x1,0x0,129⟩,
  ⟨[20,19,14],0x1,0x0,130⟩,
  ⟨[20,19,15],0x1,0x0,131⟩,
  ⟨[20,20,4],0x1,0x0,136⟩,
  ⟨[20,20,5],0x1,0x0,137⟩,
  ⟨[20,20,6],0x1,0x0,138⟩,
  ⟨[20,20,7],0x1,0x0,139⟩,
  ⟨[20,20,8],0x1,0x0,140⟩,
  ⟨[20,20,9],0x1,0x0,141⟩,
  ⟨[20,20,10],0x1,0x0,142⟩,
  ⟨[20,20,11],0x1,0x0,143⟩,
  ⟨[20,20,12],0x1,0x0,144⟩]
def gateData58 : Array RowGate := #[
  ⟨[20,20,13],0x1,0x0,145⟩,
  ⟨[20,20,14],0x1,0x0,146⟩,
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
def gateData59 : Array RowGate := #[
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
def gateData60 : Array RowGate := #[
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
def gateData61 : Array RowGate := #[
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
def gateData62 : Array RowGate := #[
  ⟨[21,17,12],0x1,0x0,100⟩,
  ⟨[21,17,13],0x1,0x0,101⟩,
  ⟨[21,17,14],0x1,0x0,102⟩,
  ⟨[21,17,15],0x1,0x0,103⟩,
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
  ⟨[21,19,4],0x1,0x0,120⟩,
  ⟨[21,19,5],0x1,0x0,121⟩]
def gateData63 : Array RowGate := #[
  ⟨[21,19,6],0x1,0x0,122⟩,
  ⟨[21,19,7],0x1,0x0,123⟩,
  ⟨[21,19,8],0x1,0x0,124⟩,
  ⟨[21,19,9],0x1,0x0,125⟩,
  ⟨[21,19,10],0x1,0x0,126⟩,
  ⟨[21,19,11],0x1,0x0,127⟩,
  ⟨[21,19,12],0x1,0x0,128⟩,
  ⟨[21,19,13],0x1,0x0,129⟩,
  ⟨[21,20,4],0x1,0x0,136⟩,
  ⟨[21,20,5],0x1,0x0,137⟩,
  ⟨[21,20,6],0x1,0x0,138⟩,
  ⟨[21,20,7],0x1,0x0,139⟩,
  ⟨[21,20,8],0x1,0x0,140⟩,
  ⟨[21,20,9],0x1,0x0,141⟩,
  ⟨[21,20,10],0x1,0x0,142⟩,
  ⟨[21,20,11],0x1,0x0,143⟩]
def gateData64 : Array RowGate := #[
  ⟨[21,20,12],0x1,0x0,144⟩,
  ⟨[21,21,4],0x1,0x0,153⟩,
  ⟨[21,21,5],0x1,0x0,154⟩,
  ⟨[21,21,6],0x1,0x0,155⟩,
  ⟨[21,21,7],0x1,0x0,156⟩,
  ⟨[21,21,8],0x1,0x0,157⟩,
  ⟨[21,21,9],0x1,0x0,158⟩,
  ⟨[21,21,10],0x1,0x0,159⟩,
  ⟨[21,21,11],0x1,0x0,160⟩,
  ⟨[22,9,9],0x1,0x0,38⟩,
  ⟨[22,10,8],0x1,0x0,39⟩,
  ⟨[22,10,9],0x1,0x0,40⟩,
  ⟨[22,10,10],0x1,0x0,41⟩,
  ⟨[22,11,7],0x1,0x0,42⟩,
  ⟨[22,11,8],0x1,0x0,43⟩,
  ⟨[22,11,9],0x1,0x0,44⟩]
def gateData65 : Array RowGate := #[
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
  ⟨[22,13,8],0x1,0x0,55⟩,
  ⟨[22,13,9],0x1,0x0,56⟩,
  ⟨[22,13,10],0x1,0x0,57⟩,
  ⟨[22,13,11],0x1,0x0,58⟩,
  ⟨[22,13,12],0x1,0x0,59⟩,
  ⟨[22,13,13],0x1,0x0,60⟩]
def gateData66 : Array RowGate := #[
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
  ⟨[22,15,6],0x1,0x0,71⟩,
  ⟨[22,15,7],0x1,0x0,72⟩,
  ⟨[22,15,8],0x1,0x0,73⟩,
  ⟨[22,15,9],0x1,0x0,74⟩,
  ⟨[22,15,10],0x1,0x0,75⟩,
  ⟨[22,15,11],0x1,0x0,76⟩]
def gateData67 : Array RowGate := #[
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
  ⟨[22,16,11],0x1,0x0,87⟩,
  ⟨[22,16,12],0x1,0x0,88⟩,
  ⟨[22,16,13],0x1,0x0,89⟩,
  ⟨[22,16,14],0x1,0x0,90⟩,
  ⟨[22,17,5],0x1,0x0,93⟩,
  ⟨[22,17,6],0x1,0x0,94⟩]
def gateData68 : Array RowGate := #[
  ⟨[22,17,7],0x1,0x0,95⟩,
  ⟨[22,17,8],0x1,0x0,96⟩,
  ⟨[22,17,9],0x1,0x0,97⟩,
  ⟨[22,17,10],0x1,0x0,98⟩,
  ⟨[22,17,11],0x1,0x0,99⟩,
  ⟨[22,17,12],0x1,0x0,100⟩,
  ⟨[22,17,13],0x1,0x0,101⟩,
  ⟨[22,18,5],0x1,0x0,106⟩,
  ⟨[22,18,6],0x1,0x0,107⟩,
  ⟨[22,18,7],0x1,0x0,108⟩,
  ⟨[22,18,8],0x1,0x0,109⟩,
  ⟨[22,18,9],0x1,0x0,110⟩,
  ⟨[22,18,10],0x1,0x0,111⟩,
  ⟨[22,18,11],0x1,0x0,112⟩,
  ⟨[22,18,12],0x1,0x0,113⟩,
  ⟨[22,19,4],0x1,0x0,120⟩]
def gateData69 : Array RowGate := #[
  ⟨[22,19,5],0x1,0x0,121⟩,
  ⟨[22,19,6],0x1,0x0,122⟩,
  ⟨[22,19,7],0x1,0x0,123⟩,
  ⟨[22,19,8],0x1,0x0,124⟩,
  ⟨[22,19,9],0x1,0x0,125⟩,
  ⟨[22,19,10],0x1,0x0,126⟩,
  ⟨[22,19,11],0x1,0x0,127⟩,
  ⟨[22,20,4],0x1,0x0,136⟩,
  ⟨[22,20,5],0x1,0x0,137⟩,
  ⟨[22,20,6],0x1,0x0,138⟩,
  ⟨[22,20,7],0x1,0x0,139⟩,
  ⟨[22,20,8],0x1,0x0,140⟩,
  ⟨[22,20,9],0x1,0x0,141⟩,
  ⟨[22,20,10],0x1,0x0,142⟩,
  ⟨[22,21,4],0x1,0x0,153⟩,
  ⟨[22,21,5],0x1,0x0,154⟩]
def gateData70 : Array RowGate := #[
  ⟨[22,21,6],0x1,0x0,155⟩,
  ⟨[22,21,7],0x1,0x0,156⟩,
  ⟨[22,21,8],0x1,0x0,157⟩,
  ⟨[22,21,9],0x1,0x0,158⟩,
  ⟨[22,22,4],0x1,0x0,171⟩,
  ⟨[22,22,5],0x1,0x0,172⟩,
  ⟨[22,22,6],0x1,0x0,173⟩,
  ⟨[22,22,7],0x1,0x0,174⟩,
  ⟨[22,22,8],0x1,0x0,175⟩,
  ⟨[23,9,9],0x1,0x0,38⟩,
  ⟨[23,10,8],0x1,0x0,39⟩,
  ⟨[23,10,9],0x1,0x0,40⟩,
  ⟨[23,10,10],0x1,0x0,41⟩,
  ⟨[23,11,7],0x1,0x0,42⟩,
  ⟨[23,11,8],0x1,0x0,43⟩,
  ⟨[23,11,9],0x1,0x0,44⟩]
def gateData71 : Array RowGate := #[
  ⟨[23,11,10],0x1,0x0,45⟩,
  ⟨[23,11,11],0x1,0x0,46⟩,
  ⟨[23,12,7],0x1,0x0,47⟩,
  ⟨[23,12,8],0x1,0x0,48⟩,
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
  ⟨[23,13,13],0x1,0x0,60⟩]
def gateData72 : Array RowGate := #[
  ⟨[23,14,6],0x1,0x0,61⟩,
  ⟨[23,14,7],0x1,0x0,62⟩,
  ⟨[23,14,8],0x1,0x0,63⟩,
  ⟨[23,14,9],0x1,0x0,64⟩,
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
  ⟨[23,15,11],0x1,0x0,76⟩]
def gateData73 : Array RowGate := #[
  ⟨[23,15,12],0x1,0x0,77⟩,
  ⟨[23,15,13],0x1,0x0,78⟩,
  ⟨[23,16,5],0x1,0x0,81⟩,
  ⟨[23,16,6],0x1,0x0,82⟩,
  ⟨[23,16,7],0x1,0x0,83⟩,
  ⟨[23,16,8],0x1,0x0,84⟩,
  ⟨[23,16,9],0x1,0x0,85⟩,
  ⟨[23,16,10],0x1,0x0,86⟩,
  ⟨[23,16,11],0x1,0x0,87⟩,
  ⟨[23,16,12],0x1,0x0,88⟩,
  ⟨[23,17,5],0x1,0x0,93⟩,
  ⟨[23,17,6],0x1,0x0,94⟩,
  ⟨[23,17,7],0x1,0x0,95⟩,
  ⟨[23,17,8],0x1,0x0,96⟩,
  ⟨[23,17,9],0x1,0x0,97⟩,
  ⟨[23,17,10],0x1,0x0,98⟩]
def gateData74 : Array RowGate := #[
  ⟨[23,17,11],0x1,0x0,99⟩,
  ⟨[23,18,5],0x1,0x0,106⟩,
  ⟨[23,18,6],0x1,0x0,107⟩,
  ⟨[23,18,7],0x1,0x0,108⟩,
  ⟨[23,18,8],0x1,0x0,109⟩,
  ⟨[23,18,9],0x1,0x0,110⟩,
  ⟨[23,18,10],0x1,0x0,111⟩,
  ⟨[23,19,4],0x1,0x0,120⟩,
  ⟨[23,19,5],0x1,0x0,121⟩,
  ⟨[23,19,6],0x1,0x0,122⟩,
  ⟨[23,19,7],0x1,0x0,123⟩,
  ⟨[23,19,8],0x1,0x0,124⟩,
  ⟨[23,19,9],0x1,0x0,125⟩,
  ⟨[23,20,4],0x1,0x0,136⟩,
  ⟨[23,20,5],0x1,0x0,137⟩,
  ⟨[23,20,6],0x1,0x0,138⟩]
def gateData75 : Array RowGate := #[
  ⟨[23,20,7],0x1,0x0,139⟩,
  ⟨[23,20,8],0x1,0x0,140⟩,
  ⟨[23,21,4],0x1,0x0,153⟩,
  ⟨[23,21,5],0x1,0x0,154⟩,
  ⟨[23,21,6],0x1,0x0,155⟩,
  ⟨[23,21,7],0x1,0x0,156⟩,
  ⟨[23,22,4],0x1,0x0,171⟩,
  ⟨[23,22,5],0x1,0x0,172⟩,
  ⟨[23,22,6],0x1,0x0,173⟩,
  ⟨[23,23,4],0x1,0x0,190⟩,
  ⟨[23,23,5],0x1,0x0,191⟩,
  ⟨[24,9,9],0x1,0x0,38⟩,
  ⟨[24,10,8],0x1,0x0,39⟩,
  ⟨[24,10,9],0x1,0x0,40⟩,
  ⟨[24,10,10],0x1,0x0,41⟩,
  ⟨[24,11,7],0x1,0x0,42⟩]
def gateData76 : Array RowGate := #[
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
  ⟨[24,13,6],0x1,0x0,53⟩,
  ⟨[24,13,7],0x1,0x0,54⟩,
  ⟨[24,13,8],0x1,0x0,55⟩,
  ⟨[24,13,9],0x1,0x0,56⟩,
  ⟨[24,13,10],0x1,0x0,57⟩,
  ⟨[24,13,11],0x1,0x0,58⟩]
def gateData77 : Array RowGate := #[
  ⟨[24,13,12],0x1,0x0,59⟩,
  ⟨[24,13,13],0x1,0x0,60⟩,
  ⟨[24,14,6],0x1,0x0,61⟩,
  ⟨[24,14,7],0x1,0x0,62⟩,
  ⟨[24,14,8],0x1,0x0,63⟩,
  ⟨[24,14,9],0x1,0x0,64⟩,
  ⟨[24,14,10],0x1,0x0,65⟩,
  ⟨[24,14,11],0x1,0x0,66⟩,
  ⟨[24,14,12],0x1,0x0,67⟩,
  ⟨[24,15,5],0x1,0x0,70⟩,
  ⟨[24,15,6],0x1,0x0,71⟩,
  ⟨[24,15,7],0x1,0x0,72⟩,
  ⟨[24,15,8],0x1,0x0,73⟩,
  ⟨[24,15,9],0x1,0x0,74⟩,
  ⟨[24,15,10],0x1,0x0,75⟩,
  ⟨[24,15,11],0x1,0x0,76⟩]
def gateData78 : Array RowGate := #[
  ⟨[24,16,5],0x1,0x0,81⟩,
  ⟨[24,16,6],0x1,0x0,82⟩,
  ⟨[24,16,7],0x1,0x0,83⟩,
  ⟨[24,16,8],0x1,0x0,84⟩,
  ⟨[24,16,9],0x1,0x0,85⟩,
  ⟨[24,16,10],0x1,0x0,86⟩,
  ⟨[24,17,5],0x1,0x0,93⟩,
  ⟨[24,17,6],0x1,0x0,94⟩,
  ⟨[24,17,7],0x1,0x0,95⟩,
  ⟨[24,17,8],0x1,0x0,96⟩,
  ⟨[24,17,9],0x1,0x0,97⟩,
  ⟨[24,18,5],0x1,0x0,106⟩,
  ⟨[24,18,6],0x1,0x0,107⟩,
  ⟨[24,18,7],0x1,0x0,108⟩,
  ⟨[24,18,8],0x1,0x0,109⟩,
  ⟨[24,19,4],0x1,0x0,120⟩]
def gateData79 : Array RowGate := #[
  ⟨[24,19,5],0x1,0x0,121⟩,
  ⟨[24,19,6],0x1,0x0,122⟩,
  ⟨[24,19,7],0x1,0x0,123⟩,
  ⟨[24,20,4],0x1,0x0,136⟩,
  ⟨[24,20,5],0x1,0x0,137⟩,
  ⟨[24,20,6],0x1,0x0,138⟩,
  ⟨[24,21,4],0x1,0x0,153⟩,
  ⟨[24,21,5],0x1,0x0,154⟩,
  ⟨[24,22,4],0x1,0x0,171⟩,
  ⟨[25,9,9],0x1,0x0,38⟩,
  ⟨[25,10,8],0x1,0x0,39⟩,
  ⟨[25,10,9],0x1,0x0,40⟩,
  ⟨[25,10,10],0x1,0x0,41⟩,
  ⟨[25,11,7],0x1,0x0,42⟩,
  ⟨[25,11,8],0x1,0x0,43⟩,
  ⟨[25,11,9],0x1,0x0,44⟩]
def gateData80 : Array RowGate := #[
  ⟨[25,11,10],0x1,0x0,45⟩,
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
  ⟨[25,14,6],0x1,0x0,61⟩,
  ⟨[25,14,7],0x1,0x0,62⟩]
def gateData81 : Array RowGate := #[
  ⟨[25,14,8],0x1,0x0,63⟩,
  ⟨[25,14,9],0x1,0x0,64⟩,
  ⟨[25,14,10],0x1,0x0,65⟩,
  ⟨[25,15,5],0x1,0x0,70⟩,
  ⟨[25,15,6],0x1,0x0,71⟩,
  ⟨[25,15,7],0x1,0x0,72⟩,
  ⟨[25,15,8],0x1,0x0,73⟩,
  ⟨[25,15,9],0x1,0x0,74⟩,
  ⟨[25,16,5],0x1,0x0,81⟩,
  ⟨[25,16,6],0x1,0x0,82⟩,
  ⟨[25,16,7],0x1,0x0,83⟩,
  ⟨[25,16,8],0x1,0x0,84⟩,
  ⟨[25,17,5],0x1,0x0,93⟩,
  ⟨[25,17,6],0x1,0x0,94⟩,
  ⟨[25,17,7],0x1,0x0,95⟩,
  ⟨[25,18,5],0x1,0x0,106⟩]
def gateData82 : Array RowGate := #[
  ⟨[25,18,6],0x1,0x0,107⟩,
  ⟨[25,19,4],0x1,0x0,120⟩,
  ⟨[25,19,5],0x1,0x0,121⟩,
  ⟨[25,20,4],0x1,0x0,136⟩,
  ⟨[25,25,24],0x1,0x0,252⟩,
  ⟨[26,9,9],0x1,0x0,38⟩,
  ⟨[26,10,8],0x1,0x0,39⟩,
  ⟨[26,10,9],0x1,0x0,40⟩,
  ⟨[26,10,10],0x1,0x0,41⟩,
  ⟨[26,11,7],0x1,0x0,42⟩,
  ⟨[26,11,8],0x1,0x0,43⟩,
  ⟨[26,11,9],0x1,0x0,44⟩,
  ⟨[26,11,10],0x1,0x0,45⟩,
  ⟨[26,11,11],0x1,0x0,46⟩,
  ⟨[26,12,7],0x1,0x0,47⟩,
  ⟨[26,12,8],0x1,0x0,48⟩]
def gateData83 : Array RowGate := #[
  ⟨[26,12,9],0x1,0x0,49⟩,
  ⟨[26,12,10],0x1,0x0,50⟩,
  ⟨[26,13,6],0x1,0x0,53⟩,
  ⟨[26,13,7],0x1,0x0,54⟩,
  ⟨[26,13,8],0x1,0x0,55⟩,
  ⟨[26,13,9],0x1,0x0,56⟩,
  ⟨[26,14,6],0x1,0x0,61⟩,
  ⟨[26,14,7],0x1,0x0,62⟩,
  ⟨[26,14,8],0x1,0x0,63⟩,
  ⟨[26,15,5],0x1,0x0,70⟩,
  ⟨[26,15,6],0x1,0x0,71⟩,
  ⟨[26,15,7],0x1,0x0,72⟩,
  ⟨[26,16,5],0x1,0x0,81⟩,
  ⟨[26,16,6],0x1,0x0,82⟩,
  ⟨[26,17,5],0x1,0x0,93⟩,
  ⟨[26,24,24],0x1,0x0,230⟩]
def gateData84 : Array RowGate := #[
  ⟨[26,25,23],0x1,0x0,251⟩,
  ⟨[26,26,22],0x1,0x0,272⟩,
  ⟨[27,9,9],0x1,0x0,38⟩,
  ⟨[27,10,8],0x1,0x0,39⟩,
  ⟨[27,10,9],0x1,0x0,40⟩,
  ⟨[27,10,10],0x1,0x0,41⟩,
  ⟨[27,11,7],0x1,0x0,42⟩,
  ⟨[27,11,8],0x1,0x0,43⟩,
  ⟨[27,11,9],0x1,0x0,44⟩,
  ⟨[27,12,7],0x1,0x0,47⟩,
  ⟨[27,12,8],0x1,0x0,48⟩,
  ⟨[27,13,6],0x1,0x0,53⟩,
  ⟨[27,13,7],0x1,0x0,54⟩,
  ⟨[27,14,6],0x1,0x0,61⟩,
  ⟨[27,15,5],0x1,0x0,70⟩,
  ⟨[27,24,23],0x1,0x0,229⟩]
def gateData85 : Array RowGate := #[
  ⟨[27,25,22],0x1,0x0,250⟩,
  ⟨[27,26,21],0x1,0x0,271⟩,
  ⟨[27,27,20],0x1,0x0,290⟩,
  ⟨[28,9,9],0x1,0x0,38⟩,
  ⟨[28,10,8],0x1,0x0,39⟩,
  ⟨[28,11,7],0x1,0x0,42⟩,
  ⟨[28,23,23],0x1,0x0,209⟩,
  ⟨[28,24,22],0x1,0x0,228⟩,
  ⟨[28,25,21],0x1,0x0,249⟩,
  ⟨[28,26,20],0x1,0x0,270⟩,
  ⟨[28,27,19],0x1,0x0,289⟩,
  ⟨[28,28,18],0x1,0x0,306⟩,
  ⟨[29,23,22],0x1,0x0,208⟩,
  ⟨[29,24,21],0x1,0x0,227⟩,
  ⟨[29,25,20],0x1,0x0,248⟩,
  ⟨[29,26,19],0x1,0x0,269⟩]
def gateData86 : Array RowGate := #[
  ⟨[29,27,18],0x1,0x0,288⟩,
  ⟨[29,28,17],0x1,0x0,305⟩,
  ⟨[29,29,16],0x1,0x0,320⟩,
  ⟨[30,22,22],0x1,0x0,189⟩,
  ⟨[30,23,21],0x1,0x0,207⟩,
  ⟨[30,24,20],0x1,0x0,226⟩,
  ⟨[30,25,19],0x1,0x0,247⟩,
  ⟨[30,26,18],0x1,0x0,268⟩,
  ⟨[30,27,17],0x1,0x0,287⟩,
  ⟨[30,28,16],0x1,0x0,304⟩,
  ⟨[30,29,15],0x1,0x0,319⟩,
  ⟨[30,30,14],0x1,0x0,332⟩,
  ⟨[31,22,21],0x1,0x0,188⟩,
  ⟨[31,23,20],0x1,0x0,206⟩,
  ⟨[31,24,19],0x1,0x0,225⟩,
  ⟨[31,25,18],0x1,0x0,246⟩]
def gateData87 : Array RowGate := #[
  ⟨[31,26,17],0x1,0x0,267⟩,
  ⟨[31,27,16],0x1,0x0,286⟩,
  ⟨[31,28,15],0x1,0x0,303⟩,
  ⟨[31,29,14],0x1,0x0,318⟩,
  ⟨[31,30,13],0x1,0x0,331⟩,
  ⟨[31,31,12],0x1,0x0,342⟩,
  ⟨[32,21,21],0x1,0x0,170⟩,
  ⟨[32,22,20],0x1,0x0,187⟩,
  ⟨[32,23,19],0x1,0x0,205⟩,
  ⟨[32,24,18],0x1,0x0,224⟩,
  ⟨[32,25,17],0x1,0x0,245⟩,
  ⟨[32,26,16],0x1,0x0,266⟩,
  ⟨[32,27,15],0x1,0x0,285⟩,
  ⟨[32,28,14],0x1,0x0,302⟩,
  ⟨[32,29,13],0x1,0x0,317⟩,
  ⟨[32,30,12],0x1,0x0,330⟩]
def gateData88 : Array RowGate := #[
  ⟨[32,31,11],0x1,0x0,341⟩,
  ⟨[32,32,10],0x1,0x0,350⟩,
  ⟨[33,21,20],0x1,0x0,169⟩,
  ⟨[33,22,19],0x1,0x0,186⟩,
  ⟨[33,23,18],0x1,0x0,204⟩,
  ⟨[33,24,17],0x1,0x0,223⟩,
  ⟨[33,25,16],0x1,0x0,244⟩,
  ⟨[33,26,15],0x1,0x0,265⟩,
  ⟨[33,27,14],0x1,0x0,284⟩,
  ⟨[33,28,13],0x1,0x0,301⟩,
  ⟨[33,29,12],0x1,0x0,316⟩,
  ⟨[33,30,11],0x1,0x0,329⟩,
  ⟨[33,31,10],0x1,0x0,340⟩,
  ⟨[33,32,9],0x1,0x0,349⟩,
  ⟨[33,33,8],0x1,0x0,356⟩,
  ⟨[34,20,20],0x1,0x0,152⟩]
def gateData89 : Array RowGate := #[
  ⟨[34,21,19],0x1,0x0,168⟩,
  ⟨[34,22,18],0x1,0x0,185⟩,
  ⟨[34,23,17],0x1,0x0,203⟩,
  ⟨[34,24,16],0x1,0x0,222⟩,
  ⟨[34,25,15],0x1,0x0,243⟩,
  ⟨[34,26,14],0x1,0x0,264⟩,
  ⟨[34,27,13],0x1,0x0,283⟩,
  ⟨[34,28,12],0x1,0x0,300⟩,
  ⟨[34,29,11],0x1,0x0,315⟩,
  ⟨[34,30,10],0x1,0x0,328⟩,
  ⟨[34,31,9],0x1,0x0,339⟩,
  ⟨[34,32,8],0x1,0x0,348⟩,
  ⟨[34,33,7],0x1,0x0,355⟩,
  ⟨[34,34,6],0x1,0x0,360⟩,
  ⟨[35,20,19],0x1,0x0,151⟩,
  ⟨[35,21,18],0x1,0x0,167⟩]
def gateData90 : Array RowGate := #[
  ⟨[35,22,17],0x1,0x0,184⟩,
  ⟨[35,23,16],0x1,0x0,202⟩,
  ⟨[35,24,15],0x1,0x0,221⟩,
  ⟨[35,25,14],0x1,0x0,242⟩,
  ⟨[35,26,13],0x1,0x0,263⟩,
  ⟨[35,27,12],0x1,0x0,282⟩,
  ⟨[35,28,11],0x1,0x0,299⟩,
  ⟨[35,29,10],0x1,0x0,314⟩,
  ⟨[35,30,9],0x1,0x0,327⟩,
  ⟨[35,31,8],0x1,0x0,338⟩,
  ⟨[35,32,7],0x1,0x0,347⟩,
  ⟨[35,33,6],0x1,0x0,354⟩,
  ⟨[35,34,5],0x1,0x0,359⟩,
  ⟨[35,35,4],0x1,0x0,362⟩,
  ⟨[36,19,19],0x1,0x0,135⟩,
  ⟨[36,20,18],0x1,0x0,150⟩]
def gateData91 : Array RowGate := #[
  ⟨[36,21,17],0x1,0x0,166⟩,
  ⟨[36,22,16],0x1,0x0,183⟩,
  ⟨[36,23,15],0x1,0x0,201⟩,
  ⟨[36,24,14],0x1,0x0,220⟩,
  ⟨[36,25,13],0x1,0x0,241⟩,
  ⟨[36,26,12],0x1,0x0,262⟩,
  ⟨[36,27,11],0x1,0x0,281⟩,
  ⟨[36,28,10],0x1,0x0,298⟩,
  ⟨[36,29,9],0x1,0x0,313⟩,
  ⟨[36,30,8],0x1,0x0,326⟩,
  ⟨[36,31,7],0x1,0x0,337⟩,
  ⟨[36,32,6],0x1,0x0,346⟩,
  ⟨[36,33,5],0x1,0x0,353⟩,
  ⟨[36,34,4],0x1,0x0,358⟩,
  ⟨[36,35,3],0x1,0x0,361⟩,
  ⟨[37,19,18],0x1,0x0,134⟩]
def gateData92 : Array RowGate := #[
  ⟨[37,20,17],0x1,0x0,149⟩,
  ⟨[37,21,16],0x1,0x0,165⟩,
  ⟨[37,22,15],0x1,0x0,182⟩,
  ⟨[37,23,14],0x1,0x0,200⟩,
  ⟨[37,24,13],0x1,0x0,219⟩,
  ⟨[37,25,12],0x1,0x0,240⟩,
  ⟨[37,26,11],0x1,0x0,261⟩,
  ⟨[37,27,10],0x1,0x0,280⟩,
  ⟨[37,28,9],0x1,0x0,297⟩,
  ⟨[37,29,8],0x1,0x0,312⟩,
  ⟨[37,30,7],0x1,0x0,325⟩,
  ⟨[37,31,6],0x1,0x0,336⟩,
  ⟨[37,32,5],0x1,0x0,345⟩,
  ⟨[37,33,4],0x1,0x0,352⟩,
  ⟨[37,34,3],0x1,0x0,357⟩,
  ⟨[38,18,18],0x1,0x0,119⟩]
def gateData93 : Array RowGate := #[
  ⟨[38,19,17],0x1,0x0,133⟩,
  ⟨[38,20,16],0x1,0x0,148⟩,
  ⟨[38,21,15],0x1,0x0,164⟩,
  ⟨[38,22,14],0x1,0x0,181⟩,
  ⟨[38,23,13],0x1,0x0,199⟩,
  ⟨[38,24,12],0x1,0x0,218⟩,
  ⟨[38,25,11],0x1,0x0,239⟩,
  ⟨[38,26,10],0x1,0x0,260⟩,
  ⟨[38,27,9],0x1,0x0,279⟩,
  ⟨[38,28,8],0x1,0x0,296⟩,
  ⟨[38,29,7],0x1,0x0,311⟩,
  ⟨[38,30,6],0x1,0x0,324⟩,
  ⟨[38,31,5],0x1,0x0,335⟩,
  ⟨[38,32,4],0x1,0x0,344⟩,
  ⟨[38,33,3],0x1,0x0,351⟩,
  ⟨[39,18,17],0x1,0x0,118⟩]
def gateData94 : Array RowGate := #[
  ⟨[39,19,16],0x1,0x0,132⟩,
  ⟨[39,20,15],0x1,0x0,147⟩,
  ⟨[39,21,14],0x1,0x0,163⟩,
  ⟨[39,22,13],0x1,0x0,180⟩,
  ⟨[39,23,12],0x1,0x0,198⟩,
  ⟨[39,24,11],0x1,0x0,217⟩,
  ⟨[39,25,10],0x1,0x0,238⟩,
  ⟨[39,26,9],0x1,0x0,259⟩,
  ⟨[39,27,8],0x1,0x0,278⟩,
  ⟨[39,28,7],0x1,0x0,295⟩,
  ⟨[39,29,6],0x1,0x0,310⟩,
  ⟨[39,30,5],0x1,0x0,323⟩,
  ⟨[39,31,4],0x1,0x0,334⟩,
  ⟨[39,32,3],0x1,0x0,343⟩,
  ⟨[40,17,17],0x1,0x0,105⟩,
  ⟨[40,18,16],0x1,0x0,117⟩]
def gateData95 : Array RowGate := #[
  ⟨[40,19,15],0x1,0x0,131⟩,
  ⟨[40,20,14],0x1,0x0,146⟩,
  ⟨[40,21,13],0x1,0x0,162⟩,
  ⟨[40,22,12],0x1,0x0,179⟩,
  ⟨[40,23,11],0x1,0x0,197⟩,
  ⟨[40,24,10],0x1,0x0,216⟩,
  ⟨[40,25,9],0x1,0x0,237⟩,
  ⟨[40,26,8],0x1,0x0,258⟩,
  ⟨[40,27,7],0x1,0x0,277⟩,
  ⟨[40,28,6],0x1,0x0,294⟩,
  ⟨[40,29,5],0x1,0x0,309⟩,
  ⟨[40,30,4],0x1,0x0,322⟩,
  ⟨[40,31,3],0x1,0x0,333⟩,
  ⟨[41,17,16],0x1,0x0,104⟩,
  ⟨[41,18,15],0x1,0x0,116⟩,
  ⟨[41,19,14],0x1,0x0,130⟩]
def gateData96 : Array RowGate := #[
  ⟨[41,20,13],0x1,0x0,145⟩,
  ⟨[41,21,12],0x1,0x0,161⟩,
  ⟨[41,22,11],0x1,0x0,178⟩,
  ⟨[41,23,10],0x1,0x0,196⟩,
  ⟨[41,24,9],0x1,0x0,215⟩,
  ⟨[41,25,8],0x1,0x0,236⟩,
  ⟨[41,26,7],0x1,0x0,257⟩,
  ⟨[41,27,6],0x1,0x0,276⟩,
  ⟨[41,28,5],0x1,0x0,293⟩,
  ⟨[41,29,4],0x1,0x0,308⟩,
  ⟨[41,30,3],0x1,0x0,321⟩,
  ⟨[42,16,16],0x1,0x0,92⟩,
  ⟨[42,17,15],0x1,0x0,103⟩,
  ⟨[42,18,14],0x1,0x0,115⟩,
  ⟨[42,19,13],0x1,0x0,129⟩,
  ⟨[42,20,12],0x1,0x0,144⟩]
def gateData97 : Array RowGate := #[
  ⟨[42,21,11],0x1,0x0,160⟩,
  ⟨[42,22,10],0x1,0x0,177⟩,
  ⟨[42,23,9],0x1,0x0,195⟩,
  ⟨[42,24,8],0x1,0x0,214⟩,
  ⟨[42,25,7],0x1,0x0,235⟩,
  ⟨[42,26,6],0x1,0x0,256⟩,
  ⟨[42,27,5],0x1,0x0,275⟩,
  ⟨[42,28,4],0x1,0x0,292⟩,
  ⟨[42,29,3],0x1,0x0,307⟩,
  ⟨[43,16,15],0x1,0x0,91⟩,
  ⟨[43,17,14],0x1,0x0,102⟩,
  ⟨[43,18,13],0x1,0x0,114⟩,
  ⟨[43,19,12],0x1,0x0,128⟩,
  ⟨[43,20,11],0x1,0x0,143⟩,
  ⟨[43,21,10],0x1,0x0,159⟩,
  ⟨[43,22,9],0x1,0x0,176⟩]
def gateData98 : Array RowGate := #[
  ⟨[43,23,8],0x1,0x0,194⟩,
  ⟨[43,24,7],0x1,0x0,213⟩,
  ⟨[43,25,6],0x1,0x0,234⟩,
  ⟨[43,26,5],0x1,0x0,255⟩,
  ⟨[43,27,4],0x1,0x0,274⟩,
  ⟨[43,28,3],0x1,0x0,291⟩,
  ⟨[44,15,15],0x1,0x0,80⟩,
  ⟨[44,16,14],0x1,0x0,90⟩,
  ⟨[44,17,13],0x1,0x0,101⟩,
  ⟨[44,18,12],0x1,0x0,113⟩,
  ⟨[44,19,11],0x1,0x0,127⟩,
  ⟨[44,20,10],0x1,0x0,142⟩,
  ⟨[44,21,9],0x1,0x0,158⟩,
  ⟨[44,22,8],0x1,0x0,175⟩,
  ⟨[44,23,7],0x1,0x0,193⟩,
  ⟨[44,24,6],0x1,0x0,212⟩]
def gateData99 : Array RowGate := #[
  ⟨[44,25,5],0x1,0x0,233⟩,
  ⟨[44,26,4],0x1,0x0,254⟩,
  ⟨[44,27,3],0x1,0x0,273⟩,
  ⟨[45,15,14],0x1,0x0,79⟩,
  ⟨[45,16,13],0x1,0x0,89⟩,
  ⟨[45,17,12],0x1,0x0,100⟩,
  ⟨[45,18,11],0x1,0x0,112⟩,
  ⟨[45,19,10],0x1,0x0,126⟩,
  ⟨[45,20,9],0x1,0x0,141⟩,
  ⟨[45,21,8],0x1,0x0,157⟩,
  ⟨[45,22,7],0x1,0x0,174⟩,
  ⟨[45,23,6],0x1,0x0,192⟩,
  ⟨[45,24,5],0x1,0x0,211⟩,
  ⟨[45,25,4],0x1,0x0,232⟩,
  ⟨[45,26,3],0x1,0x0,253⟩,
  ⟨[46,14,14],0x1,0x0,69⟩]
def gateData100 : Array RowGate := #[
  ⟨[46,15,13],0x1,0x0,78⟩,
  ⟨[46,16,12],0x1,0x0,88⟩,
  ⟨[46,17,11],0x1,0x0,99⟩,
  ⟨[46,18,10],0x1,0x0,111⟩,
  ⟨[46,19,9],0x1,0x0,125⟩,
  ⟨[46,20,8],0x1,0x0,140⟩,
  ⟨[46,21,7],0x1,0x0,156⟩,
  ⟨[46,22,6],0x1,0x0,173⟩,
  ⟨[46,23,5],0x1,0x0,191⟩,
  ⟨[46,24,4],0x1,0x0,210⟩,
  ⟨[46,25,3],0x1,0x0,231⟩,
  ⟨[47,14,13],0x1,0x0,68⟩,
  ⟨[47,15,12],0x1,0x0,77⟩,
  ⟨[47,16,11],0x1,0x0,87⟩,
  ⟨[47,17,10],0x1,0x0,98⟩,
  ⟨[47,18,9],0x1,0x0,110⟩]
def gateData101 : Array RowGate := #[
  ⟨[47,19,8],0x1,0x0,124⟩,
  ⟨[47,20,7],0x1,0x0,139⟩,
  ⟨[47,21,6],0x1,0x0,155⟩,
  ⟨[47,22,5],0x1,0x0,172⟩,
  ⟨[47,23,4],0x1,0x0,190⟩,
  ⟨[48,13,13],0x1,0x0,60⟩,
  ⟨[48,14,12],0x1,0x0,67⟩,
  ⟨[48,15,11],0x1,0x0,76⟩,
  ⟨[48,16,10],0x1,0x0,86⟩,
  ⟨[48,17,9],0x1,0x0,97⟩,
  ⟨[48,18,8],0x1,0x0,109⟩,
  ⟨[48,19,7],0x1,0x0,123⟩,
  ⟨[48,20,6],0x1,0x0,138⟩,
  ⟨[48,21,5],0x1,0x0,154⟩,
  ⟨[48,22,4],0x1,0x0,171⟩,
  ⟨[49,13,12],0x1,0x0,59⟩]
def gateData102 : Array RowGate := #[
  ⟨[49,14,11],0x1,0x0,66⟩,
  ⟨[49,15,10],0x1,0x0,75⟩,
  ⟨[49,16,9],0x1,0x0,85⟩,
  ⟨[49,17,8],0x1,0x0,96⟩,
  ⟨[49,18,7],0x1,0x0,108⟩,
  ⟨[49,19,6],0x1,0x0,122⟩,
  ⟨[49,20,5],0x1,0x0,137⟩,
  ⟨[49,21,4],0x1,0x0,153⟩,
  ⟨[50,12,12],0x1,0x0,52⟩,
  ⟨[50,13,11],0x1,0x0,58⟩,
  ⟨[50,14,10],0x1,0x0,65⟩,
  ⟨[50,15,9],0x1,0x0,74⟩,
  ⟨[50,16,8],0x1,0x0,84⟩,
  ⟨[50,17,7],0x1,0x0,95⟩,
  ⟨[50,18,6],0x1,0x0,107⟩,
  ⟨[50,19,5],0x1,0x0,121⟩]
def gateData103 : Array RowGate := #[
  ⟨[50,20,4],0x1,0x0,136⟩,
  ⟨[51,12,11],0x1,0x0,51⟩,
  ⟨[51,13,10],0x1,0x0,57⟩,
  ⟨[51,14,9],0x1,0x0,64⟩,
  ⟨[51,15,8],0x1,0x0,73⟩,
  ⟨[51,16,7],0x1,0x0,83⟩,
  ⟨[51,17,6],0x1,0x0,94⟩,
  ⟨[51,18,5],0x1,0x0,106⟩,
  ⟨[51,19,4],0x1,0x0,120⟩,
  ⟨[52,11,11],0x1,0x0,46⟩,
  ⟨[52,12,10],0x1,0x0,50⟩,
  ⟨[52,13,9],0x1,0x0,56⟩,
  ⟨[52,14,8],0x1,0x0,63⟩,
  ⟨[52,15,7],0x1,0x0,72⟩,
  ⟨[52,16,6],0x1,0x0,82⟩,
  ⟨[52,17,5],0x1,0x0,93⟩]
def gateData104 : Array RowGate := #[
  ⟨[53,11,10],0x1,0x0,45⟩,
  ⟨[53,12,9],0x1,0x0,49⟩,
  ⟨[53,13,8],0x1,0x0,55⟩,
  ⟨[53,14,7],0x1,0x0,62⟩,
  ⟨[53,15,6],0x1,0x0,71⟩,
  ⟨[53,16,5],0x1,0x0,81⟩,
  ⟨[54,10,10],0x1,0x0,41⟩,
  ⟨[54,11,9],0x1,0x0,44⟩,
  ⟨[54,12,8],0x1,0x0,48⟩,
  ⟨[54,13,7],0x1,0x0,54⟩,
  ⟨[54,14,6],0x1,0x0,61⟩,
  ⟨[54,15,5],0x1,0x0,70⟩,
  ⟨[55,10,9],0x1,0x0,40⟩,
  ⟨[55,11,8],0x1,0x0,43⟩,
  ⟨[55,12,7],0x1,0x0,47⟩,
  ⟨[55,13,6],0x1,0x0,53⟩]
def gateData105 : Array RowGate := #[
  ⟨[56,9,9],0x1,0x0,38⟩,
  ⟨[56,10,8],0x1,0x0,39⟩,
  ⟨[56,11,7],0x1,0x0,42⟩,
  ⟨[9,9,9,9],0x1147,0x1200000000000000000000000000000000000000000000000104822e170b80000000000000000000000000000000000000000000140a05000000000,399⟩,
  ⟨[10,9,9,9],0x1107,0x12000000000000000000000000000000000000000000000000004623090480000000000000000000000000000000000000000000140a05000000000,399⟩,
  ⟨[10,10,9,9],0xc6,0x23090480000000000000000000000000000000000000000000000a05000000000,400⟩,
  ⟨[10,10,10,8],0xc6,0x23090480000000000000000000000000000000000000000000000a05000000000,401⟩,
  ⟨[10,10,10,9],0xc6,0x23170480000000000000000000000000000000000000000000000a05000000000,402⟩,
  ⟨[10,10,10,10],0xc5,0x41170b80000000000000000000000000000000000000000000000005000000000,403⟩,
  ⟨[11,9,9,9],0xc6,0x23090480000000000000000000000000000000000000000000000a05000000000,399⟩,
  ⟨[11,10,9,9],0xc5,0x23090480000000000000000000000000000000000000000000000005000000000,400⟩,
  ⟨[11,10,10,8],0xc5,0x23090480000000000000000000000000000000000000000000000005000000000,401⟩,
  ⟨[11,10,10,9],0xc5,0x23090480000000000000000000000000000000000000000000000005000000000,402⟩,
  ⟨[11,10,10,10],0xc5,0x23090480000000000000000000000000000000000000000000000005000000000,403⟩,
  ⟨[11,11,9,9],0xc5,0x3c090480000000000000000000000000000000000000000000000005028000000,404⟩,
  ⟨[11,11,10,8],0xc5,0x3c090480000000000000000000000000000000000000000000000005028000000,405⟩]
def gateData106 : Array RowGate := #[
  ⟨[11,11,10,9],0x85,0x118480000000000000000000000000000000000000000000000005028000000,406⟩,
  ⟨[11,11,10,10],0x4,0x28000000,407⟩,
  ⟨[11,11,11,7],0xc5,0x3c090480000000000000000000000000000000000000000000000005028000000,408⟩,
  ⟨[11,11,11,8],0xc5,0x3c118480000000000000000000000000000000000000000000000005028000000,409⟩,
  ⟨[11,11,11,9],0x4,0x28000000,410⟩,
  ⟨[11,11,11,10],0x4,0x28000000,411⟩,
  ⟨[11,11,11,11],0x4,0x28140000,412⟩,
  ⟨[12,9,9,9],0x5,0x5000000000,399⟩,
  ⟨[12,10,9,9],0x4,0x28000000,400⟩,
  ⟨[12,10,10,8],0x4,0x28000000,401⟩,
  ⟨[12,10,10,9],0x4,0x0,402⟩,
  ⟨[12,10,10,10],0x4,0x0,403⟩,
  ⟨[12,11,9,9],0x4,0x28000000,404⟩,
  ⟨[12,11,10,8],0x4,0x28000000,405⟩,
  ⟨[12,11,10,9],0x4,0x28000000,406⟩,
  ⟨[12,11,10,10],0x4,0x28000000,407⟩]
def gateData107 : Array RowGate := #[
  ⟨[12,11,11,7],0x4,0x28000000,408⟩,
  ⟨[12,11,11,8],0x4,0x28000000,409⟩,
  ⟨[12,11,11,9],0x4,0x28000000,410⟩,
  ⟨[12,11,11,10],0x4,0x28000000,411⟩,
  ⟨[12,11,11,11],0x3,0x140000,412⟩,
  ⟨[12,12,9,9],0x4,0x28000000,413⟩,
  ⟨[12,12,10,8],0x4,0x28000000,414⟩,
  ⟨[12,12,10,9],0x4,0x28000000,415⟩,
  ⟨[12,12,10,10],0x4,0x28000000,416⟩,
  ⟨[12,12,11,7],0x4,0x28000000,417⟩,
  ⟨[12,12,11,8],0x4,0x28000000,418⟩,
  ⟨[12,12,11,9],0x4,0x28000000,419⟩,
  ⟨[12,12,11,10],0x3,0x0,420⟩,
  ⟨[12,12,11,11],0x3,0x140000,421⟩,
  ⟨[12,12,12,7],0x4,0x28000000,422⟩,
  ⟨[12,12,12,8],0x4,0x28000000,423⟩]
def gateData108 : Array RowGate := #[
  ⟨[12,12,12,9],0x3,0x0,424⟩,
  ⟨[12,12,12,10],0x3,0x140000,425⟩,
  ⟨[12,12,12,11],0x3,0x140000,426⟩,
  ⟨[12,12,12,12],0x3,0x140000,427⟩,
  ⟨[13,9,9,9],0x4,0x0,399⟩,
  ⟨[13,10,9,9],0x4,0x28000000,400⟩,
  ⟨[13,10,10,8],0x4,0x28000000,401⟩,
  ⟨[13,10,10,9],0x4,0x28000000,402⟩,
  ⟨[13,10,10,10],0x4,0x0,403⟩,
  ⟨[13,11,9,9],0x4,0x28000000,404⟩,
  ⟨[13,11,10,8],0x4,0x28000000,405⟩,
  ⟨[13,11,10,9],0x4,0x28000000,406⟩,
  ⟨[13,11,10,10],0x4,0x28000000,407⟩,
  ⟨[13,11,11,7],0x4,0x28000000,408⟩,
  ⟨[13,11,11,8],0x4,0x28000000,409⟩,
  ⟨[13,11,11,9],0x4,0x28000000,410⟩]
def gateData109 : Array RowGate := #[
  ⟨[13,11,11,10],0x3,0x0,411⟩,
  ⟨[13,11,11,11],0x3,0x140000,412⟩,
  ⟨[13,12,9,9],0x4,0x28000000,413⟩,
  ⟨[13,12,10,8],0x4,0x28000000,414⟩,
  ⟨[13,12,10,9],0x4,0x28000000,415⟩,
  ⟨[13,12,10,10],0x3,0x0,416⟩,
  ⟨[13,12,11,7],0x4,0x28000000,417⟩,
  ⟨[13,12,11,8],0x4,0x28000000,418⟩,
  ⟨[13,12,11,9],0x3,0x0,419⟩,
  ⟨[13,12,11,10],0x3,0x0,420⟩,
  ⟨[13,12,11,11],0x3,0x140000,421⟩,
  ⟨[13,12,12,7],0x4,0x28000000,422⟩,
  ⟨[13,12,12,8],0x3,0x0,423⟩,
  ⟨[13,12,12,9],0x3,0x0,424⟩,
  ⟨[13,12,12,10],0x3,0x140000,425⟩,
  ⟨[13,12,12,11],0x3,0x140000,426⟩]
def gateData110 : Array RowGate := #[
  ⟨[13,12,12,12],0x1,0x0,427⟩,
  ⟨[13,13,9,9],0x4,0x28000000,428⟩,
  ⟨[13,13,10,8],0x4,0x28000000,429⟩,
  ⟨[13,13,10,9],0x3,0x140000,430⟩,
  ⟨[13,13,10,10],0x3,0x140000,431⟩,
  ⟨[13,13,11,7],0x4,0x28000000,432⟩,
  ⟨[13,13,11,8],0x3,0x0,433⟩,
  ⟨[13,13,11,9],0x3,0x140000,434⟩,
  ⟨[13,13,11,10],0x3,0x140000,435⟩,
  ⟨[13,13,11,11],0x3,0x140000,436⟩,
  ⟨[13,13,12,7],0x3,0x140000,437⟩,
  ⟨[13,13,12,8],0x3,0x140000,438⟩,
  ⟨[13,13,12,9],0x3,0x140000,439⟩,
  ⟨[13,13,12,10],0x3,0x140000,440⟩,
  ⟨[13,13,12,11],0x1,0x0,441⟩,
  ⟨[13,13,12,12],0x1,0x0,442⟩]
def gateData111 : Array RowGate := #[
  ⟨[13,13,13,6],0x3,0x0,443⟩,
  ⟨[13,13,13,7],0x3,0x140000,444⟩,
  ⟨[13,13,13,8],0x3,0x140000,445⟩,
  ⟨[13,13,13,9],0x3,0x140000,446⟩,
  ⟨[13,13,13,10],0x1,0x0,447⟩,
  ⟨[13,13,13,11],0x1,0x0,448⟩,
  ⟨[13,13,13,12],0x1,0x0,449⟩,
  ⟨[13,13,13,13],0x1,0x0,450⟩,
  ⟨[14,9,9,9],0x4,0x0,399⟩,
  ⟨[14,10,9,9],0x4,0x28000000,400⟩,
  ⟨[14,10,10,8],0x4,0x28000000,401⟩,
  ⟨[14,10,10,9],0x4,0x28000000,402⟩,
  ⟨[14,10,10,10],0x4,0x28000000,403⟩,
  ⟨[14,11,9,9],0x4,0x28000000,404⟩,
  ⟨[14,11,10,8],0x4,0x28000000,405⟩,
  ⟨[14,11,10,9],0x4,0x28000000,406⟩]
def gateData112 : Array RowGate := #[
  ⟨[14,11,10,10],0x3,0x0,407⟩,
  ⟨[14,11,11,7],0x4,0x28000000,408⟩,
  ⟨[14,11,11,8],0x4,0x28000000,409⟩,
  ⟨[14,11,11,9],0x3,0x0,410⟩,
  ⟨[14,11,11,10],0x3,0x0,411⟩,
  ⟨[14,11,11,11],0x1,0x0,412⟩,
  ⟨[14,12,9,9],0x4,0x28000000,413⟩,
  ⟨[14,12,10,8],0x4,0x28000000,414⟩,
  ⟨[14,12,10,9],0x3,0x140000,415⟩,
  ⟨[14,12,10,10],0x3,0x0,416⟩,
  ⟨[14,12,11,7],0x4,0x28000000,417⟩,
  ⟨[14,12,11,8],0x3,0x0,418⟩,
  ⟨[14,12,11,9],0x3,0x0,419⟩,
  ⟨[14,12,11,10],0x1,0x0,420⟩,
  ⟨[14,12,11,11],0x1,0x0,421⟩,
  ⟨[14,12,12,7],0x3,0x140000,422⟩]
def gateData113 : Array RowGate := #[
  ⟨[14,12,12,8],0x3,0x0,423⟩,
  ⟨[14,12,12,9],0x1,0x0,424⟩,
  ⟨[14,12,12,10],0x1,0x0,425⟩,
  ⟨[14,12,12,11],0x1,0x0,426⟩,
  ⟨[14,12,12,12],0x1,0x0,427⟩,
  ⟨[14,13,9,9],0x3,0x140000,428⟩,
  ⟨[14,13,10,8],0x3,0x140000,429⟩,
  ⟨[14,13,10,9],0x3,0x140000,430⟩,
  ⟨[14,13,10,10],0x1,0x0,431⟩,
  ⟨[14,13,11,7],0x3,0x140000,432⟩,
  ⟨[14,13,11,8],0x3,0x0,433⟩,
  ⟨[14,13,11,9],0x1,0x0,434⟩,
  ⟨[14,13,11,10],0x1,0x0,435⟩,
  ⟨[14,13,11,11],0x1,0x0,436⟩,
  ⟨[14,13,12,7],0x3,0x140000,437⟩,
  ⟨[14,13,12,8],0x1,0x0,438⟩]
def gateData114 : Array RowGate := #[
  ⟨[14,13,12,9],0x1,0x0,439⟩,
  ⟨[14,13,12,10],0x1,0x0,440⟩,
  ⟨[14,13,12,11],0x1,0x0,441⟩,
  ⟨[14,13,12,12],0x1,0x0,442⟩,
  ⟨[14,13,13,6],0x3,0x0,443⟩,
  ⟨[14,13,13,7],0x1,0x0,444⟩,
  ⟨[14,13,13,8],0x1,0x0,445⟩,
  ⟨[14,13,13,9],0x1,0x0,446⟩,
  ⟨[14,13,13,10],0x1,0x0,447⟩,
  ⟨[14,13,13,11],0x1,0x0,448⟩,
  ⟨[14,13,13,12],0x1,0x0,449⟩,
  ⟨[14,13,13,13],0x1,0x0,450⟩,
  ⟨[14,14,9,9],0x3,0x140000,451⟩,
  ⟨[14,14,10,8],0x3,0x140000,452⟩,
  ⟨[14,14,10,9],0x1,0x0,453⟩,
  ⟨[14,14,10,10],0x1,0x0,454⟩]
def gateData115 : Array RowGate := #[
  ⟨[14,14,11,7],0x3,0x140000,455⟩,
  ⟨[14,14,11,8],0x1,0x0,456⟩,
  ⟨[14,14,11,9],0x1,0x0,457⟩,
  ⟨[14,14,11,10],0x1,0x0,458⟩,
  ⟨[14,14,11,11],0x1,0x0,459⟩,
  ⟨[14,14,12,7],0x1,0x0,460⟩,
  ⟨[14,14,12,8],0x1,0x0,461⟩,
  ⟨[14,14,12,9],0x1,0x0,462⟩,
  ⟨[14,14,12,10],0x1,0x0,463⟩,
  ⟨[14,14,12,11],0x1,0x0,464⟩,
  ⟨[14,14,12,12],0x1,0x0,465⟩,
  ⟨[14,14,13,6],0x1,0x0,466⟩,
  ⟨[14,14,13,7],0x1,0x0,467⟩,
  ⟨[14,14,13,8],0x1,0x0,468⟩,
  ⟨[14,14,13,9],0x1,0x0,469⟩,
  ⟨[14,14,13,10],0x1,0x0,470⟩]
def gateData116 : Array RowGate := #[
  ⟨[14,14,13,11],0x1,0x0,471⟩,
  ⟨[14,14,13,12],0x1,0x0,472⟩,
  ⟨[14,14,13,13],0x1,0x0,473⟩,
  ⟨[14,14,14,6],0x1,0x0,474⟩,
  ⟨[14,14,14,7],0x1,0x0,475⟩,
  ⟨[14,14,14,8],0x1,0x0,476⟩,
  ⟨[14,14,14,9],0x1,0x0,477⟩,
  ⟨[14,14,14,10],0x1,0x0,478⟩,
  ⟨[14,14,14,11],0x1,0x0,479⟩,
  ⟨[14,14,14,12],0x1,0x0,480⟩,
  ⟨[14,14,14,13],0x1,0x0,481⟩,
  ⟨[14,14,14,14],0x1,0x0,482⟩,
  ⟨[15,9,9,9],0x4,0x0,399⟩,
  ⟨[15,10,9,9],0x4,0x28000000,400⟩,
  ⟨[15,10,10,8],0x4,0x28000000,401⟩,
  ⟨[15,10,10,9],0x4,0x28000000,402⟩]
def gateData117 : Array RowGate := #[
  ⟨[15,10,10,10],0x1,0x0,403⟩,
  ⟨[15,11,9,9],0x4,0x28000000,404⟩,
  ⟨[15,11,10,8],0x4,0x28000000,405⟩,
  ⟨[15,11,10,9],0x1,0x0,406⟩,
  ⟨[15,11,10,10],0x1,0x0,407⟩,
  ⟨[15,11,11,7],0x4,0x28000000,408⟩,
  ⟨[15,11,11,8],0x1,0x0,409⟩,
  ⟨[15,11,11,9],0x1,0x0,410⟩,
  ⟨[15,11,11,10],0x1,0x0,411⟩,
  ⟨[15,11,11,11],0x1,0x0,412⟩,
  ⟨[15,12,9,9],0x1,0x0,413⟩,
  ⟨[15,12,10,8],0x1,0x0,414⟩,
  ⟨[15,12,10,9],0x1,0x0,415⟩,
  ⟨[15,12,10,10],0x1,0x0,416⟩,
  ⟨[15,12,11,7],0x1,0x0,417⟩,
  ⟨[15,12,11,8],0x1,0x0,418⟩]
def gateData118 : Array RowGate := #[
  ⟨[15,12,11,9],0x1,0x0,419⟩,
  ⟨[15,12,11,10],0x1,0x0,420⟩,
  ⟨[15,12,11,11],0x1,0x0,421⟩,
  ⟨[15,12,12,7],0x1,0x0,422⟩,
  ⟨[15,12,12,8],0x1,0x0,423⟩,
  ⟨[15,12,12,9],0x1,0x0,424⟩,
  ⟨[15,12,12,10],0x1,0x0,425⟩,
  ⟨[15,12,12,11],0x1,0x0,426⟩,
  ⟨[15,12,12,12],0x1,0x0,427⟩,
  ⟨[15,13,9,9],0x1,0x0,428⟩,
  ⟨[15,13,10,8],0x1,0x0,429⟩,
  ⟨[15,13,10,9],0x1,0x0,430⟩,
  ⟨[15,13,10,10],0x1,0x0,431⟩,
  ⟨[15,13,11,7],0x1,0x0,432⟩,
  ⟨[15,13,11,8],0x1,0x0,433⟩,
  ⟨[15,13,11,9],0x1,0x0,434⟩]
def gateData119 : Array RowGate := #[
  ⟨[15,13,11,10],0x1,0x0,435⟩,
  ⟨[15,13,11,11],0x1,0x0,436⟩,
  ⟨[15,13,12,7],0x1,0x0,437⟩,
  ⟨[15,13,12,8],0x1,0x0,438⟩,
  ⟨[15,13,12,9],0x1,0x0,439⟩,
  ⟨[15,13,12,10],0x1,0x0,440⟩,
  ⟨[15,13,12,11],0x1,0x0,441⟩,
  ⟨[15,13,12,12],0x1,0x0,442⟩,
  ⟨[15,13,13,6],0x1,0x0,443⟩,
  ⟨[15,13,13,7],0x1,0x0,444⟩,
  ⟨[15,13,13,8],0x1,0x0,445⟩,
  ⟨[15,13,13,9],0x1,0x0,446⟩,
  ⟨[15,13,13,10],0x1,0x0,447⟩,
  ⟨[15,13,13,11],0x1,0x0,448⟩,
  ⟨[15,13,13,12],0x1,0x0,449⟩,
  ⟨[15,13,13,13],0x1,0x0,450⟩]
def gateData120 : Array RowGate := #[
  ⟨[15,14,9,9],0x1,0x0,451⟩,
  ⟨[15,14,10,8],0x1,0x0,452⟩,
  ⟨[15,14,10,9],0x1,0x0,453⟩,
  ⟨[15,14,10,10],0x1,0x0,454⟩,
  ⟨[15,14,11,7],0x1,0x0,455⟩,
  ⟨[15,14,11,8],0x1,0x0,456⟩,
  ⟨[15,14,11,9],0x1,0x0,457⟩,
  ⟨[15,14,11,10],0x1,0x0,458⟩,
  ⟨[15,14,11,11],0x1,0x0,459⟩,
  ⟨[15,14,12,7],0x1,0x0,460⟩,
  ⟨[15,14,12,8],0x1,0x0,461⟩,
  ⟨[15,14,12,9],0x1,0x0,462⟩,
  ⟨[15,14,12,10],0x1,0x0,463⟩,
  ⟨[15,14,12,11],0x1,0x0,464⟩,
  ⟨[15,14,12,12],0x1,0x0,465⟩,
  ⟨[15,14,13,6],0x1,0x0,466⟩]
def gateData121 : Array RowGate := #[
  ⟨[15,14,13,7],0x1,0x0,467⟩,
  ⟨[15,14,13,8],0x1,0x0,468⟩,
  ⟨[15,14,13,9],0x1,0x0,469⟩,
  ⟨[15,14,13,10],0x1,0x0,470⟩,
  ⟨[15,14,13,11],0x1,0x0,471⟩,
  ⟨[15,14,13,12],0x1,0x0,472⟩,
  ⟨[15,14,13,13],0x1,0x0,473⟩,
  ⟨[15,14,14,6],0x1,0x0,474⟩,
  ⟨[15,14,14,7],0x1,0x0,475⟩,
  ⟨[15,14,14,8],0x1,0x0,476⟩,
  ⟨[15,14,14,9],0x1,0x0,477⟩,
  ⟨[15,14,14,10],0x1,0x0,478⟩,
  ⟨[15,14,14,11],0x1,0x0,479⟩,
  ⟨[15,14,14,12],0x1,0x0,480⟩,
  ⟨[15,14,14,13],0x1,0x0,481⟩,
  ⟨[15,14,14,14],0x1,0x0,482⟩]
def gateData122 : Array RowGate := #[
  ⟨[15,15,9,9],0x1,0x0,483⟩,
  ⟨[15,15,10,8],0x1,0x0,484⟩,
  ⟨[15,15,10,9],0x1,0x0,485⟩,
  ⟨[15,15,10,10],0x1,0x0,486⟩,
  ⟨[15,15,11,7],0x1,0x0,487⟩,
  ⟨[15,15,11,8],0x1,0x0,488⟩,
  ⟨[15,15,11,9],0x1,0x0,489⟩,
  ⟨[15,15,11,10],0x1,0x0,490⟩,
  ⟨[15,15,11,11],0x1,0x0,491⟩,
  ⟨[15,15,12,7],0x1,0x0,492⟩,
  ⟨[15,15,12,8],0x1,0x0,493⟩,
  ⟨[15,15,12,9],0x1,0x0,494⟩,
  ⟨[15,15,12,10],0x1,0x0,495⟩,
  ⟨[15,15,12,11],0x1,0x0,496⟩,
  ⟨[15,15,12,12],0x1,0x0,497⟩,
  ⟨[15,15,13,6],0x1,0x0,498⟩]
def gateData123 : Array RowGate := #[
  ⟨[15,15,13,7],0x1,0x0,499⟩,
  ⟨[15,15,13,8],0x1,0x0,500⟩,
  ⟨[15,15,13,9],0x1,0x0,501⟩,
  ⟨[15,15,13,10],0x1,0x0,502⟩,
  ⟨[15,15,13,11],0x1,0x0,503⟩,
  ⟨[15,15,13,12],0x1,0x0,504⟩,
  ⟨[15,15,13,13],0x1,0x0,505⟩,
  ⟨[15,15,14,6],0x1,0x0,506⟩,
  ⟨[15,15,14,7],0x1,0x0,507⟩,
  ⟨[15,15,14,8],0x1,0x0,508⟩,
  ⟨[15,15,14,9],0x1,0x0,509⟩,
  ⟨[15,15,14,10],0x1,0x0,510⟩,
  ⟨[15,15,14,11],0x1,0x0,511⟩,
  ⟨[15,15,14,12],0x1,0x0,512⟩,
  ⟨[15,15,14,13],0x1,0x0,513⟩,
  ⟨[15,15,14,14],0x1,0x0,514⟩]
def gateData124 : Array RowGate := #[
  ⟨[15,15,15,5],0x1,0x0,515⟩,
  ⟨[15,15,15,6],0x1,0x0,516⟩,
  ⟨[15,15,15,7],0x1,0x0,517⟩,
  ⟨[15,15,15,8],0x1,0x0,518⟩,
  ⟨[15,15,15,9],0x1,0x0,519⟩,
  ⟨[15,15,15,10],0x1,0x0,520⟩,
  ⟨[15,15,15,11],0x1,0x0,521⟩,
  ⟨[15,15,15,12],0x1,0x0,522⟩,
  ⟨[15,15,15,13],0x1,0x0,523⟩,
  ⟨[15,15,15,14],0x1,0x0,524⟩,
  ⟨[16,9,9,9],0x1,0x0,399⟩,
  ⟨[16,10,9,9],0x1,0x0,400⟩,
  ⟨[16,10,10,8],0x1,0x0,401⟩,
  ⟨[16,10,10,9],0x1,0x0,402⟩,
  ⟨[16,10,10,10],0x1,0x0,403⟩,
  ⟨[16,11,9,9],0x1,0x0,404⟩]
def gateData125 : Array RowGate := #[
  ⟨[16,11,10,8],0x1,0x0,405⟩,
  ⟨[16,11,10,9],0x1,0x0,406⟩,
  ⟨[16,11,10,10],0x1,0x0,407⟩,
  ⟨[16,11,11,7],0x1,0x0,408⟩,
  ⟨[16,11,11,8],0x1,0x0,409⟩,
  ⟨[16,11,11,9],0x1,0x0,410⟩,
  ⟨[16,11,11,10],0x1,0x0,411⟩,
  ⟨[16,11,11,11],0x1,0x0,412⟩,
  ⟨[16,12,9,9],0x1,0x0,413⟩,
  ⟨[16,12,10,8],0x1,0x0,414⟩,
  ⟨[16,12,10,9],0x1,0x0,415⟩,
  ⟨[16,12,10,10],0x1,0x0,416⟩,
  ⟨[16,12,11,7],0x1,0x0,417⟩,
  ⟨[16,12,11,8],0x1,0x0,418⟩,
  ⟨[16,12,11,9],0x1,0x0,419⟩,
  ⟨[16,12,11,10],0x1,0x0,420⟩]
def gateData126 : Array RowGate := #[
  ⟨[16,12,11,11],0x1,0x0,421⟩,
  ⟨[16,12,12,7],0x1,0x0,422⟩,
  ⟨[16,12,12,8],0x1,0x0,423⟩,
  ⟨[16,12,12,9],0x1,0x0,424⟩,
  ⟨[16,12,12,10],0x1,0x0,425⟩,
  ⟨[16,12,12,11],0x1,0x0,426⟩,
  ⟨[16,12,12,12],0x1,0x0,427⟩,
  ⟨[16,13,9,9],0x1,0x0,428⟩,
  ⟨[16,13,10,8],0x1,0x0,429⟩,
  ⟨[16,13,10,9],0x1,0x0,430⟩,
  ⟨[16,13,10,10],0x1,0x0,431⟩,
  ⟨[16,13,11,7],0x1,0x0,432⟩,
  ⟨[16,13,11,8],0x1,0x0,433⟩,
  ⟨[16,13,11,9],0x1,0x0,434⟩,
  ⟨[16,13,11,10],0x1,0x0,435⟩,
  ⟨[16,13,11,11],0x1,0x0,436⟩]
def gateData127 : Array RowGate := #[
  ⟨[16,13,12,7],0x1,0x0,437⟩,
  ⟨[16,13,12,8],0x1,0x0,438⟩,
  ⟨[16,13,12,9],0x1,0x0,439⟩,
  ⟨[16,13,12,10],0x1,0x0,440⟩,
  ⟨[16,13,12,11],0x1,0x0,441⟩,
  ⟨[16,13,12,12],0x1,0x0,442⟩,
  ⟨[16,13,13,6],0x1,0x0,443⟩,
  ⟨[16,13,13,7],0x1,0x0,444⟩,
  ⟨[16,13,13,8],0x1,0x0,445⟩,
  ⟨[16,13,13,9],0x1,0x0,446⟩,
  ⟨[16,13,13,10],0x1,0x0,447⟩,
  ⟨[16,13,13,11],0x1,0x0,448⟩,
  ⟨[16,13,13,12],0x1,0x0,449⟩,
  ⟨[16,13,13,13],0x1,0x0,450⟩,
  ⟨[16,14,9,9],0x1,0x0,451⟩,
  ⟨[16,14,10,8],0x1,0x0,452⟩]
def gateData128 : Array RowGate := #[
  ⟨[16,14,10,9],0x1,0x0,453⟩,
  ⟨[16,14,10,10],0x1,0x0,454⟩,
  ⟨[16,14,11,7],0x1,0x0,455⟩,
  ⟨[16,14,11,8],0x1,0x0,456⟩,
  ⟨[16,14,11,9],0x1,0x0,457⟩,
  ⟨[16,14,11,10],0x1,0x0,458⟩,
  ⟨[16,14,11,11],0x1,0x0,459⟩,
  ⟨[16,14,12,7],0x1,0x0,460⟩,
  ⟨[16,14,12,8],0x1,0x0,461⟩,
  ⟨[16,14,12,9],0x1,0x0,462⟩,
  ⟨[16,14,12,10],0x1,0x0,463⟩,
  ⟨[16,14,12,11],0x1,0x0,464⟩,
  ⟨[16,14,12,12],0x1,0x0,465⟩,
  ⟨[16,14,13,6],0x1,0x0,466⟩,
  ⟨[16,14,13,7],0x1,0x0,467⟩,
  ⟨[16,14,13,8],0x1,0x0,468⟩]
def gateData129 : Array RowGate := #[
  ⟨[16,14,13,9],0x1,0x0,469⟩,
  ⟨[16,14,13,10],0x1,0x0,470⟩,
  ⟨[16,14,13,11],0x1,0x0,471⟩,
  ⟨[16,14,13,12],0x1,0x0,472⟩,
  ⟨[16,14,13,13],0x1,0x0,473⟩,
  ⟨[16,14,14,6],0x1,0x0,474⟩,
  ⟨[16,14,14,7],0x1,0x0,475⟩,
  ⟨[16,14,14,8],0x1,0x0,476⟩,
  ⟨[16,14,14,9],0x1,0x0,477⟩,
  ⟨[16,14,14,10],0x1,0x0,478⟩,
  ⟨[16,14,14,11],0x1,0x0,479⟩,
  ⟨[16,14,14,12],0x1,0x0,480⟩,
  ⟨[16,14,14,13],0x1,0x0,481⟩,
  ⟨[16,14,14,14],0x1,0x0,482⟩,
  ⟨[16,15,9,9],0x1,0x0,483⟩,
  ⟨[16,15,10,8],0x1,0x0,484⟩]
def gateData130 : Array RowGate := #[
  ⟨[16,15,10,9],0x1,0x0,485⟩,
  ⟨[16,15,10,10],0x1,0x0,486⟩,
  ⟨[16,15,11,7],0x1,0x0,487⟩,
  ⟨[16,15,11,8],0x1,0x0,488⟩,
  ⟨[16,15,11,9],0x1,0x0,489⟩,
  ⟨[16,15,11,10],0x1,0x0,490⟩,
  ⟨[16,15,11,11],0x1,0x0,491⟩,
  ⟨[16,15,12,7],0x1,0x0,492⟩,
  ⟨[16,15,12,8],0x1,0x0,493⟩,
  ⟨[16,15,12,9],0x1,0x0,494⟩,
  ⟨[16,15,12,10],0x1,0x0,495⟩,
  ⟨[16,15,12,11],0x1,0x0,496⟩,
  ⟨[16,15,12,12],0x1,0x0,497⟩,
  ⟨[16,15,13,6],0x1,0x0,498⟩,
  ⟨[16,15,13,7],0x1,0x0,499⟩,
  ⟨[16,15,13,8],0x1,0x0,500⟩]
def gateData131 : Array RowGate := #[
  ⟨[16,15,13,9],0x1,0x0,501⟩,
  ⟨[16,15,13,10],0x1,0x0,502⟩,
  ⟨[16,15,13,11],0x1,0x0,503⟩,
  ⟨[16,15,13,12],0x1,0x0,504⟩,
  ⟨[16,15,13,13],0x1,0x0,505⟩,
  ⟨[16,15,14,6],0x1,0x0,506⟩,
  ⟨[16,15,14,7],0x1,0x0,507⟩,
  ⟨[16,15,14,8],0x1,0x0,508⟩,
  ⟨[16,15,14,9],0x1,0x0,509⟩,
  ⟨[16,15,14,10],0x1,0x0,510⟩,
  ⟨[16,15,14,11],0x1,0x0,511⟩,
  ⟨[16,15,14,12],0x1,0x0,512⟩,
  ⟨[16,15,14,13],0x1,0x0,513⟩,
  ⟨[16,15,15,5],0x1,0x0,515⟩,
  ⟨[16,15,15,6],0x1,0x0,516⟩,
  ⟨[16,15,15,7],0x1,0x0,517⟩]
def gateData132 : Array RowGate := #[
  ⟨[16,15,15,8],0x1,0x0,518⟩,
  ⟨[16,15,15,9],0x1,0x0,519⟩,
  ⟨[16,15,15,10],0x1,0x0,520⟩,
  ⟨[16,15,15,11],0x1,0x0,521⟩,
  ⟨[16,15,15,12],0x1,0x0,522⟩,
  ⟨[16,16,9,9],0x1,0x0,526⟩,
  ⟨[16,16,10,8],0x1,0x0,527⟩,
  ⟨[16,16,10,9],0x1,0x0,528⟩,
  ⟨[16,16,10,10],0x1,0x0,529⟩,
  ⟨[16,16,11,7],0x1,0x0,530⟩,
  ⟨[16,16,11,8],0x1,0x0,531⟩,
  ⟨[16,16,11,9],0x1,0x0,532⟩,
  ⟨[16,16,11,10],0x1,0x0,533⟩,
  ⟨[16,16,11,11],0x1,0x0,534⟩,
  ⟨[16,16,12,7],0x1,0x0,535⟩,
  ⟨[16,16,12,8],0x1,0x0,536⟩]
def gateData133 : Array RowGate := #[
  ⟨[16,16,12,9],0x1,0x0,537⟩,
  ⟨[16,16,12,10],0x1,0x0,538⟩,
  ⟨[16,16,12,11],0x1,0x0,539⟩,
  ⟨[16,16,12,12],0x1,0x0,540⟩,
  ⟨[16,16,13,6],0x1,0x0,541⟩,
  ⟨[16,16,13,7],0x1,0x0,542⟩,
  ⟨[16,16,13,8],0x1,0x0,543⟩,
  ⟨[16,16,13,9],0x1,0x0,544⟩,
  ⟨[16,16,13,10],0x1,0x0,545⟩,
  ⟨[16,16,13,11],0x1,0x0,546⟩,
  ⟨[16,16,13,12],0x1,0x0,547⟩,
  ⟨[16,16,13,13],0x1,0x0,548⟩,
  ⟨[16,16,14,6],0x1,0x0,549⟩,
  ⟨[16,16,14,7],0x1,0x0,550⟩,
  ⟨[16,16,14,8],0x1,0x0,551⟩,
  ⟨[16,16,14,9],0x1,0x0,552⟩]
def gateData134 : Array RowGate := #[
  ⟨[16,16,14,10],0x1,0x0,553⟩,
  ⟨[16,16,14,11],0x1,0x0,554⟩,
  ⟨[16,16,14,12],0x1,0x0,555⟩,
  ⟨[16,16,15,5],0x1,0x0,558⟩,
  ⟨[16,16,15,6],0x1,0x0,559⟩,
  ⟨[16,16,15,7],0x1,0x0,560⟩,
  ⟨[16,16,15,8],0x1,0x0,561⟩,
  ⟨[16,16,15,9],0x1,0x0,562⟩,
  ⟨[16,16,15,10],0x1,0x0,563⟩,
  ⟨[16,16,15,11],0x1,0x0,564⟩,
  ⟨[16,16,16,5],0x1,0x0,569⟩,
  ⟨[16,16,16,6],0x1,0x0,570⟩,
  ⟨[16,16,16,7],0x1,0x0,571⟩,
  ⟨[16,16,16,8],0x1,0x0,572⟩,
  ⟨[16,16,16,9],0x1,0x0,573⟩,
  ⟨[16,16,16,10],0x1,0x0,574⟩]
def gateData135 : Array RowGate := #[
  ⟨[17,9,9,9],0x1,0x0,399⟩,
  ⟨[17,10,9,9],0x1,0x0,400⟩,
  ⟨[17,10,10,8],0x1,0x0,401⟩,
  ⟨[17,10,10,9],0x1,0x0,402⟩,
  ⟨[17,10,10,10],0x1,0x0,403⟩,
  ⟨[17,11,9,9],0x1,0x0,404⟩,
  ⟨[17,11,10,8],0x1,0x0,405⟩,
  ⟨[17,11,10,9],0x1,0x0,406⟩,
  ⟨[17,11,10,10],0x1,0x0,407⟩,
  ⟨[17,11,11,7],0x1,0x0,408⟩,
  ⟨[17,11,11,8],0x1,0x0,409⟩,
  ⟨[17,11,11,9],0x1,0x0,410⟩,
  ⟨[17,11,11,10],0x1,0x0,411⟩,
  ⟨[17,11,11,11],0x1,0x0,412⟩,
  ⟨[17,12,9,9],0x1,0x0,413⟩,
  ⟨[17,12,10,8],0x1,0x0,414⟩]
def gateData136 : Array RowGate := #[
  ⟨[17,12,10,9],0x1,0x0,415⟩,
  ⟨[17,12,10,10],0x1,0x0,416⟩,
  ⟨[17,12,11,7],0x1,0x0,417⟩,
  ⟨[17,12,11,8],0x1,0x0,418⟩,
  ⟨[17,12,11,9],0x1,0x0,419⟩,
  ⟨[17,12,11,10],0x1,0x0,420⟩,
  ⟨[17,12,11,11],0x1,0x0,421⟩,
  ⟨[17,12,12,7],0x1,0x0,422⟩,
  ⟨[17,12,12,8],0x1,0x0,423⟩,
  ⟨[17,12,12,9],0x1,0x0,424⟩,
  ⟨[17,12,12,10],0x1,0x0,425⟩,
  ⟨[17,12,12,11],0x1,0x0,426⟩,
  ⟨[17,12,12,12],0x1,0x0,427⟩,
  ⟨[17,13,9,9],0x1,0x0,428⟩,
  ⟨[17,13,10,8],0x1,0x0,429⟩,
  ⟨[17,13,10,9],0x1,0x0,430⟩]
def gateData137 : Array RowGate := #[
  ⟨[17,13,10,10],0x1,0x0,431⟩,
  ⟨[17,13,11,7],0x1,0x0,432⟩,
  ⟨[17,13,11,8],0x1,0x0,433⟩,
  ⟨[17,13,11,9],0x1,0x0,434⟩,
  ⟨[17,13,11,10],0x1,0x0,435⟩,
  ⟨[17,13,11,11],0x1,0x0,436⟩,
  ⟨[17,13,12,7],0x1,0x0,437⟩,
  ⟨[17,13,12,8],0x1,0x0,438⟩,
  ⟨[17,13,12,9],0x1,0x0,439⟩,
  ⟨[17,13,12,10],0x1,0x0,440⟩,
  ⟨[17,13,12,11],0x1,0x0,441⟩,
  ⟨[17,13,12,12],0x1,0x0,442⟩,
  ⟨[17,13,13,6],0x1,0x0,443⟩,
  ⟨[17,13,13,7],0x1,0x0,444⟩,
  ⟨[17,13,13,8],0x1,0x0,445⟩,
  ⟨[17,13,13,9],0x1,0x0,446⟩]
def gateData138 : Array RowGate := #[
  ⟨[17,13,13,10],0x1,0x0,447⟩,
  ⟨[17,13,13,11],0x1,0x0,448⟩,
  ⟨[17,13,13,12],0x1,0x0,449⟩,
  ⟨[17,13,13,13],0x1,0x0,450⟩,
  ⟨[17,14,9,9],0x1,0x0,451⟩,
  ⟨[17,14,10,8],0x1,0x0,452⟩,
  ⟨[17,14,10,9],0x1,0x0,453⟩,
  ⟨[17,14,10,10],0x1,0x0,454⟩,
  ⟨[17,14,11,7],0x1,0x0,455⟩,
  ⟨[17,14,11,8],0x1,0x0,456⟩,
  ⟨[17,14,11,9],0x1,0x0,457⟩,
  ⟨[17,14,11,10],0x1,0x0,458⟩,
  ⟨[17,14,11,11],0x1,0x0,459⟩,
  ⟨[17,14,12,7],0x1,0x0,460⟩,
  ⟨[17,14,12,8],0x1,0x0,461⟩,
  ⟨[17,14,12,9],0x1,0x0,462⟩]
def gateData139 : Array RowGate := #[
  ⟨[17,14,12,10],0x1,0x0,463⟩,
  ⟨[17,14,12,11],0x1,0x0,464⟩,
  ⟨[17,14,12,12],0x1,0x0,465⟩,
  ⟨[17,14,13,6],0x1,0x0,466⟩,
  ⟨[17,14,13,7],0x1,0x0,467⟩,
  ⟨[17,14,13,8],0x1,0x0,468⟩,
  ⟨[17,14,13,9],0x1,0x0,469⟩,
  ⟨[17,14,13,10],0x1,0x0,470⟩,
  ⟨[17,14,13,11],0x1,0x0,471⟩,
  ⟨[17,14,13,12],0x1,0x0,472⟩,
  ⟨[17,14,13,13],0x1,0x0,473⟩,
  ⟨[17,14,14,6],0x1,0x0,474⟩,
  ⟨[17,14,14,7],0x1,0x0,475⟩,
  ⟨[17,14,14,8],0x1,0x0,476⟩,
  ⟨[17,14,14,9],0x1,0x0,477⟩,
  ⟨[17,14,14,10],0x1,0x0,478⟩]
def gateData140 : Array RowGate := #[
  ⟨[17,14,14,11],0x1,0x0,479⟩,
  ⟨[17,14,14,12],0x1,0x0,480⟩,
  ⟨[17,15,9,9],0x1,0x0,483⟩,
  ⟨[17,15,10,8],0x1,0x0,484⟩,
  ⟨[17,15,10,9],0x1,0x0,485⟩,
  ⟨[17,15,10,10],0x1,0x0,486⟩,
  ⟨[17,15,11,7],0x1,0x0,487⟩,
  ⟨[17,15,11,8],0x1,0x0,488⟩,
  ⟨[17,15,11,9],0x1,0x0,489⟩,
  ⟨[17,15,11,10],0x1,0x0,490⟩,
  ⟨[17,15,11,11],0x1,0x0,491⟩,
  ⟨[17,15,12,7],0x1,0x0,492⟩,
  ⟨[17,15,12,8],0x1,0x0,493⟩,
  ⟨[17,15,12,9],0x1,0x0,494⟩,
  ⟨[17,15,12,10],0x1,0x0,495⟩,
  ⟨[17,15,12,11],0x1,0x0,496⟩]
def gateData141 : Array RowGate := #[
  ⟨[17,15,12,12],0x1,0x0,497⟩,
  ⟨[17,15,13,6],0x1,0x0,498⟩,
  ⟨[17,15,13,7],0x1,0x0,499⟩,
  ⟨[17,15,13,8],0x1,0x0,500⟩,
  ⟨[17,15,13,9],0x1,0x0,501⟩,
  ⟨[17,15,13,10],0x1,0x0,502⟩,
  ⟨[17,15,13,11],0x1,0x0,503⟩,
  ⟨[17,15,13,12],0x1,0x0,504⟩,
  ⟨[17,15,14,6],0x1,0x0,506⟩,
  ⟨[17,15,14,7],0x1,0x0,507⟩,
  ⟨[17,15,14,8],0x1,0x0,508⟩,
  ⟨[17,15,14,9],0x1,0x0,509⟩,
  ⟨[17,15,14,10],0x1,0x0,510⟩,
  ⟨[17,15,14,11],0x1,0x0,511⟩,
  ⟨[17,15,15,5],0x1,0x0,515⟩,
  ⟨[17,15,15,6],0x1,0x0,516⟩]
def gateData142 : Array RowGate := #[
  ⟨[17,15,15,7],0x1,0x0,517⟩,
  ⟨[17,15,15,8],0x1,0x0,518⟩,
  ⟨[17,15,15,9],0x1,0x0,519⟩,
  ⟨[17,15,15,10],0x1,0x0,520⟩,
  ⟨[17,16,9,9],0x1,0x0,526⟩,
  ⟨[17,16,10,8],0x1,0x0,527⟩,
  ⟨[17,16,10,9],0x1,0x0,528⟩,
  ⟨[17,16,10,10],0x1,0x0,529⟩,
  ⟨[17,16,11,7],0x1,0x0,530⟩,
  ⟨[17,16,11,8],0x1,0x0,531⟩,
  ⟨[17,16,11,9],0x1,0x0,532⟩,
  ⟨[17,16,11,10],0x1,0x0,533⟩,
  ⟨[17,16,11,11],0x1,0x0,534⟩,
  ⟨[17,16,12,7],0x1,0x0,535⟩,
  ⟨[17,16,12,8],0x1,0x0,536⟩,
  ⟨[17,16,12,9],0x1,0x0,537⟩]
def gateData143 : Array RowGate := #[
  ⟨[17,16,12,10],0x1,0x0,538⟩,
  ⟨[17,16,12,11],0x1,0x0,539⟩,
  ⟨[17,16,12,12],0x1,0x0,540⟩,
  ⟨[17,16,13,6],0x1,0x0,541⟩,
  ⟨[17,16,13,7],0x1,0x0,542⟩,
  ⟨[17,16,13,8],0x1,0x0,543⟩,
  ⟨[17,16,13,9],0x1,0x0,544⟩,
  ⟨[17,16,13,10],0x1,0x0,545⟩,
  ⟨[17,16,13,11],0x1,0x0,546⟩,
  ⟨[17,16,14,6],0x1,0x0,549⟩,
  ⟨[17,16,14,7],0x1,0x0,550⟩,
  ⟨[17,16,14,8],0x1,0x0,551⟩,
  ⟨[17,16,14,9],0x1,0x0,552⟩,
  ⟨[17,16,14,10],0x1,0x0,553⟩,
  ⟨[17,16,15,5],0x1,0x0,558⟩,
  ⟨[17,16,15,6],0x1,0x0,559⟩]
def gateData144 : Array RowGate := #[
  ⟨[17,16,15,7],0x1,0x0,560⟩,
  ⟨[17,16,15,8],0x1,0x0,561⟩,
  ⟨[17,16,15,9],0x1,0x0,562⟩,
  ⟨[17,16,16,5],0x1,0x0,569⟩,
  ⟨[17,16,16,6],0x1,0x0,570⟩,
  ⟨[17,16,16,7],0x1,0x0,571⟩,
  ⟨[17,16,16,8],0x1,0x0,572⟩,
  ⟨[17,17,9,9],0x1,0x0,581⟩,
  ⟨[17,17,10,8],0x1,0x0,582⟩,
  ⟨[17,17,10,9],0x1,0x0,583⟩,
  ⟨[17,17,10,10],0x1,0x0,584⟩,
  ⟨[17,17,11,7],0x1,0x0,585⟩,
  ⟨[17,17,11,8],0x1,0x0,586⟩,
  ⟨[17,17,11,9],0x1,0x0,587⟩,
  ⟨[17,17,11,10],0x1,0x0,588⟩,
  ⟨[17,17,11,11],0x1,0x0,589⟩]
def gateData145 : Array RowGate := #[
  ⟨[17,17,12,7],0x1,0x0,590⟩,
  ⟨[17,17,12,8],0x1,0x0,591⟩,
  ⟨[17,17,12,9],0x1,0x0,592⟩,
  ⟨[17,17,12,10],0x1,0x0,593⟩,
  ⟨[17,17,12,11],0x1,0x0,594⟩,
  ⟨[17,17,13,6],0x1,0x0,596⟩,
  ⟨[17,17,13,7],0x1,0x0,597⟩,
  ⟨[17,17,13,8],0x1,0x0,598⟩,
  ⟨[17,17,13,9],0x1,0x0,599⟩,
  ⟨[17,17,13,10],0x1,0x0,600⟩,
  ⟨[17,17,14,6],0x1,0x0,604⟩,
  ⟨[17,17,14,7],0x1,0x0,605⟩,
  ⟨[17,17,14,8],0x1,0x0,606⟩,
  ⟨[17,17,14,9],0x1,0x0,607⟩,
  ⟨[17,17,15,5],0x1,0x0,613⟩,
  ⟨[17,17,15,6],0x1,0x0,614⟩]
def gateData146 : Array RowGate := #[
  ⟨[17,17,15,7],0x1,0x0,615⟩,
  ⟨[17,17,15,8],0x1,0x0,616⟩,
  ⟨[17,17,16,5],0x1,0x0,624⟩,
  ⟨[17,17,16,6],0x1,0x0,625⟩,
  ⟨[17,17,16,7],0x1,0x0,626⟩,
  ⟨[17,17,17,5],0x1,0x0,636⟩,
  ⟨[17,17,17,6],0x1,0x0,637⟩,
  ⟨[18,9,9,9],0x1,0x0,399⟩,
  ⟨[18,10,9,9],0x1,0x0,400⟩,
  ⟨[18,10,10,8],0x1,0x0,401⟩,
  ⟨[18,10,10,9],0x1,0x0,402⟩,
  ⟨[18,10,10,10],0x1,0x0,403⟩,
  ⟨[18,11,9,9],0x1,0x0,404⟩,
  ⟨[18,11,10,8],0x1,0x0,405⟩,
  ⟨[18,11,10,9],0x1,0x0,406⟩,
  ⟨[18,11,10,10],0x1,0x0,407⟩]
def gateData147 : Array RowGate := #[
  ⟨[18,11,11,7],0x1,0x0,408⟩,
  ⟨[18,11,11,8],0x1,0x0,409⟩,
  ⟨[18,11,11,9],0x1,0x0,410⟩,
  ⟨[18,11,11,10],0x1,0x0,411⟩,
  ⟨[18,11,11,11],0x1,0x0,412⟩,
  ⟨[18,12,9,9],0x1,0x0,413⟩,
  ⟨[18,12,10,8],0x1,0x0,414⟩,
  ⟨[18,12,10,9],0x1,0x0,415⟩,
  ⟨[18,12,10,10],0x1,0x0,416⟩,
  ⟨[18,12,11,7],0x1,0x0,417⟩,
  ⟨[18,12,11,8],0x1,0x0,418⟩,
  ⟨[18,12,11,9],0x1,0x0,419⟩,
  ⟨[18,12,11,10],0x1,0x0,420⟩,
  ⟨[18,12,11,11],0x1,0x0,421⟩,
  ⟨[18,12,12,7],0x1,0x0,422⟩,
  ⟨[18,12,12,8],0x1,0x0,423⟩]
def gateData148 : Array RowGate := #[
  ⟨[18,12,12,9],0x1,0x0,424⟩,
  ⟨[18,12,12,10],0x1,0x0,425⟩,
  ⟨[18,12,12,11],0x1,0x0,426⟩,
  ⟨[18,12,12,12],0x1,0x0,427⟩,
  ⟨[18,13,9,9],0x1,0x0,428⟩,
  ⟨[18,13,10,8],0x1,0x0,429⟩,
  ⟨[18,13,10,9],0x1,0x0,430⟩,
  ⟨[18,13,10,10],0x1,0x0,431⟩,
  ⟨[18,13,11,7],0x1,0x0,432⟩,
  ⟨[18,13,11,8],0x1,0x0,433⟩,
  ⟨[18,13,11,9],0x1,0x0,434⟩,
  ⟨[18,13,11,10],0x1,0x0,435⟩,
  ⟨[18,13,11,11],0x1,0x0,436⟩,
  ⟨[18,13,12,7],0x1,0x0,437⟩,
  ⟨[18,13,12,8],0x1,0x0,438⟩,
  ⟨[18,13,12,9],0x1,0x0,439⟩]
def gateData149 : Array RowGate := #[
  ⟨[18,13,12,10],0x1,0x0,440⟩,
  ⟨[18,13,12,11],0x1,0x0,441⟩,
  ⟨[18,13,12,12],0x1,0x0,442⟩,
  ⟨[18,13,13,6],0x1,0x0,443⟩,
  ⟨[18,13,13,7],0x1,0x0,444⟩,
  ⟨[18,13,13,8],0x1,0x0,445⟩,
  ⟨[18,13,13,9],0x1,0x0,446⟩,
  ⟨[18,13,13,10],0x1,0x0,447⟩,
  ⟨[18,13,13,11],0x1,0x0,448⟩,
  ⟨[18,13,13,12],0x1,0x0,449⟩,
  ⟨[18,14,9,9],0x1,0x0,451⟩,
  ⟨[18,14,10,8],0x1,0x0,452⟩,
  ⟨[18,14,10,9],0x1,0x0,453⟩,
  ⟨[18,14,10,10],0x1,0x0,454⟩,
  ⟨[18,14,11,7],0x1,0x0,455⟩,
  ⟨[18,14,11,8],0x1,0x0,456⟩]
def gateData150 : Array RowGate := #[
  ⟨[18,14,11,9],0x1,0x0,457⟩,
  ⟨[18,14,11,10],0x1,0x0,458⟩,
  ⟨[18,14,11,11],0x1,0x0,459⟩,
  ⟨[18,14,12,7],0x1,0x0,460⟩,
  ⟨[18,14,12,8],0x1,0x0,461⟩,
  ⟨[18,14,12,9],0x1,0x0,462⟩,
  ⟨[18,14,12,10],0x1,0x0,463⟩,
  ⟨[18,14,12,11],0x1,0x0,464⟩,
  ⟨[18,14,12,12],0x1,0x0,465⟩,
  ⟨[18,14,13,6],0x1,0x0,466⟩,
  ⟨[18,14,13,7],0x1,0x0,467⟩,
  ⟨[18,14,13,8],0x1,0x0,468⟩,
  ⟨[18,14,13,9],0x1,0x0,469⟩,
  ⟨[18,14,13,10],0x1,0x0,470⟩,
  ⟨[18,14,13,11],0x1,0x0,471⟩,
  ⟨[18,14,14,6],0x1,0x0,474⟩]
def gateData151 : Array RowGate := #[
  ⟨[18,14,14,7],0x1,0x0,475⟩,
  ⟨[18,14,14,8],0x1,0x0,476⟩,
  ⟨[18,14,14,9],0x1,0x0,477⟩,
  ⟨[18,14,14,10],0x1,0x0,478⟩,
  ⟨[18,15,9,9],0x1,0x0,483⟩,
  ⟨[18,15,10,8],0x1,0x0,484⟩,
  ⟨[18,15,10,9],0x1,0x0,485⟩,
  ⟨[18,15,10,10],0x1,0x0,486⟩,
  ⟨[18,15,11,7],0x1,0x0,487⟩,
  ⟨[18,15,11,8],0x1,0x0,488⟩,
  ⟨[18,15,11,9],0x1,0x0,489⟩,
  ⟨[18,15,11,10],0x1,0x0,490⟩,
  ⟨[18,15,11,11],0x1,0x0,491⟩,
  ⟨[18,15,12,7],0x1,0x0,492⟩,
  ⟨[18,15,12,8],0x1,0x0,493⟩,
  ⟨[18,15,12,9],0x1,0x0,494⟩]
def gateData152 : Array RowGate := #[
  ⟨[18,15,12,10],0x1,0x0,495⟩,
  ⟨[18,15,12,11],0x1,0x0,496⟩,
  ⟨[18,15,13,6],0x1,0x0,498⟩,
  ⟨[18,15,13,7],0x1,0x0,499⟩,
  ⟨[18,15,13,8],0x1,0x0,500⟩,
  ⟨[18,15,13,9],0x1,0x0,501⟩,
  ⟨[18,15,13,10],0x1,0x0,502⟩,
  ⟨[18,15,14,6],0x1,0x0,506⟩,
  ⟨[18,15,14,7],0x1,0x0,507⟩,
  ⟨[18,15,14,8],0x1,0x0,508⟩,
  ⟨[18,15,14,9],0x1,0x0,509⟩,
  ⟨[18,15,15,5],0x1,0x0,515⟩,
  ⟨[18,15,15,6],0x1,0x0,516⟩,
  ⟨[18,15,15,7],0x1,0x0,517⟩,
  ⟨[18,15,15,8],0x1,0x0,518⟩,
  ⟨[18,16,9,9],0x1,0x0,526⟩]
def gateData153 : Array RowGate := #[
  ⟨[18,16,10,8],0x1,0x0,527⟩,
  ⟨[18,16,10,9],0x1,0x0,528⟩,
  ⟨[18,16,10,10],0x1,0x0,529⟩,
  ⟨[18,16,11,7],0x1,0x0,530⟩,
  ⟨[18,16,11,8],0x1,0x0,531⟩,
  ⟨[18,16,11,9],0x1,0x0,532⟩,
  ⟨[18,16,11,10],0x1,0x0,533⟩,
  ⟨[18,16,11,11],0x1,0x0,534⟩,
  ⟨[18,16,12,7],0x1,0x0,535⟩,
  ⟨[18,16,12,8],0x1,0x0,536⟩,
  ⟨[18,16,12,9],0x1,0x0,537⟩,
  ⟨[18,16,12,10],0x1,0x0,538⟩,
  ⟨[18,16,13,6],0x1,0x0,541⟩,
  ⟨[18,16,13,7],0x1,0x0,542⟩,
  ⟨[18,16,13,8],0x1,0x0,543⟩,
  ⟨[18,16,13,9],0x1,0x0,544⟩]
def gateData154 : Array RowGate := #[
  ⟨[18,16,14,6],0x1,0x0,549⟩,
  ⟨[18,16,14,7],0x1,0x0,550⟩,
  ⟨[18,16,14,8],0x1,0x0,551⟩,
  ⟨[18,16,15,5],0x1,0x0,558⟩,
  ⟨[18,16,15,6],0x1,0x0,559⟩,
  ⟨[18,16,15,7],0x1,0x0,560⟩,
  ⟨[18,16,16,5],0x1,0x0,569⟩,
  ⟨[18,16,16,6],0x1,0x0,570⟩,
  ⟨[18,17,9,9],0x1,0x0,581⟩,
  ⟨[18,17,10,8],0x1,0x0,582⟩,
  ⟨[18,17,10,9],0x1,0x0,583⟩,
  ⟨[18,17,10,10],0x1,0x0,584⟩,
  ⟨[18,17,11,7],0x1,0x0,585⟩,
  ⟨[18,17,11,8],0x1,0x0,586⟩,
  ⟨[18,17,11,9],0x1,0x0,587⟩,
  ⟨[18,17,11,10],0x1,0x0,588⟩]
def gateData155 : Array RowGate := #[
  ⟨[18,17,12,7],0x1,0x0,590⟩,
  ⟨[18,17,12,8],0x1,0x0,591⟩,
  ⟨[18,17,12,9],0x1,0x0,592⟩,
  ⟨[18,17,13,6],0x1,0x0,596⟩,
  ⟨[18,17,13,7],0x1,0x0,597⟩,
  ⟨[18,17,13,8],0x1,0x0,598⟩,
  ⟨[18,17,14,6],0x1,0x0,604⟩,
  ⟨[18,17,14,7],0x1,0x0,605⟩,
  ⟨[18,17,15,5],0x1,0x0,613⟩,
  ⟨[18,17,15,6],0x1,0x0,614⟩,
  ⟨[18,17,16,5],0x1,0x0,624⟩,
  ⟨[18,18,9,9],0x1,0x0,649⟩,
  ⟨[18,18,10,8],0x1,0x0,650⟩,
  ⟨[18,18,10,9],0x1,0x0,651⟩,
  ⟨[18,18,10,10],0x1,0x0,652⟩,
  ⟨[18,18,11,7],0x1,0x0,653⟩]
def gateData156 : Array RowGate := #[
  ⟨[18,18,11,8],0x1,0x0,654⟩,
  ⟨[18,18,11,9],0x1,0x0,655⟩,
  ⟨[18,18,12,7],0x1,0x0,658⟩,
  ⟨[18,18,12,8],0x1,0x0,659⟩,
  ⟨[18,18,13,6],0x1,0x0,664⟩,
  ⟨[18,18,13,7],0x1,0x0,665⟩,
  ⟨[18,18,14,6],0x1,0x0,672⟩,
  ⟨[18,18,15,5],0x1,0x0,681⟩,
  ⟨[19,9,9,9],0x1,0x0,399⟩,
  ⟨[19,10,9,9],0x1,0x0,400⟩,
  ⟨[19,10,10,8],0x1,0x0,401⟩,
  ⟨[19,10,10,9],0x1,0x0,402⟩,
  ⟨[19,10,10,10],0x1,0x0,403⟩,
  ⟨[19,11,9,9],0x1,0x0,404⟩,
  ⟨[19,11,10,8],0x1,0x0,405⟩,
  ⟨[19,11,10,9],0x1,0x0,406⟩]
def gateData157 : Array RowGate := #[
  ⟨[19,11,10,10],0x1,0x0,407⟩,
  ⟨[19,11,11,7],0x1,0x0,408⟩,
  ⟨[19,11,11,8],0x1,0x0,409⟩,
  ⟨[19,11,11,9],0x1,0x0,410⟩,
  ⟨[19,11,11,10],0x1,0x0,411⟩,
  ⟨[19,11,11,11],0x1,0x0,412⟩,
  ⟨[19,12,9,9],0x1,0x0,413⟩,
  ⟨[19,12,10,8],0x1,0x0,414⟩,
  ⟨[19,12,10,9],0x1,0x0,415⟩,
  ⟨[19,12,10,10],0x1,0x0,416⟩,
  ⟨[19,12,11,7],0x1,0x0,417⟩,
  ⟨[19,12,11,8],0x1,0x0,418⟩,
  ⟨[19,12,11,9],0x1,0x0,419⟩,
  ⟨[19,12,11,10],0x1,0x0,420⟩,
  ⟨[19,12,11,11],0x1,0x0,421⟩,
  ⟨[19,12,12,7],0x1,0x0,422⟩]
def gateData158 : Array RowGate := #[
  ⟨[19,12,12,8],0x1,0x0,423⟩,
  ⟨[19,12,12,9],0x1,0x0,424⟩,
  ⟨[19,12,12,10],0x1,0x0,425⟩,
  ⟨[19,12,12,11],0x1,0x0,426⟩,
  ⟨[19,12,12,12],0x1,0x0,427⟩,
  ⟨[19,13,9,9],0x1,0x0,428⟩,
  ⟨[19,13,10,8],0x1,0x0,429⟩,
  ⟨[19,13,10,9],0x1,0x0,430⟩,
  ⟨[19,13,10,10],0x1,0x0,431⟩,
  ⟨[19,13,11,7],0x1,0x0,432⟩,
  ⟨[19,13,11,8],0x1,0x0,433⟩,
  ⟨[19,13,11,9],0x1,0x0,434⟩,
  ⟨[19,13,11,10],0x1,0x0,435⟩,
  ⟨[19,13,11,11],0x1,0x0,436⟩,
  ⟨[19,13,12,7],0x1,0x0,437⟩,
  ⟨[19,13,12,8],0x1,0x0,438⟩]
def gateData159 : Array RowGate := #[
  ⟨[19,13,12,9],0x1,0x0,439⟩,
  ⟨[19,13,12,10],0x1,0x0,440⟩,
  ⟨[19,13,12,11],0x1,0x0,441⟩,
  ⟨[19,13,13,6],0x1,0x0,443⟩,
  ⟨[19,13,13,7],0x1,0x0,444⟩,
  ⟨[19,13,13,8],0x1,0x0,445⟩,
  ⟨[19,13,13,9],0x1,0x0,446⟩,
  ⟨[19,13,13,10],0x1,0x0,447⟩,
  ⟨[19,14,9,9],0x1,0x0,451⟩,
  ⟨[19,14,10,8],0x1,0x0,452⟩,
  ⟨[19,14,10,9],0x1,0x0,453⟩,
  ⟨[19,14,10,10],0x1,0x0,454⟩,
  ⟨[19,14,11,7],0x1,0x0,455⟩,
  ⟨[19,14,11,8],0x1,0x0,456⟩,
  ⟨[19,14,11,9],0x1,0x0,457⟩,
  ⟨[19,14,11,10],0x1,0x0,458⟩]
def gateData160 : Array RowGate := #[
  ⟨[19,14,11,11],0x1,0x0,459⟩,
  ⟨[19,14,12,7],0x1,0x0,460⟩,
  ⟨[19,14,12,8],0x1,0x0,461⟩,
  ⟨[19,14,12,9],0x1,0x0,462⟩,
  ⟨[19,14,12,10],0x1,0x0,463⟩,
  ⟨[19,14,13,6],0x1,0x0,466⟩,
  ⟨[19,14,13,7],0x1,0x0,467⟩,
  ⟨[19,14,13,8],0x1,0x0,468⟩,
  ⟨[19,14,13,9],0x1,0x0,469⟩,
  ⟨[19,14,14,6],0x1,0x0,474⟩,
  ⟨[19,14,14,7],0x1,0x0,475⟩,
  ⟨[19,14,14,8],0x1,0x0,476⟩,
  ⟨[19,15,9,9],0x1,0x0,483⟩,
  ⟨[19,15,10,8],0x1,0x0,484⟩,
  ⟨[19,15,10,9],0x1,0x0,485⟩,
  ⟨[19,15,10,10],0x1,0x0,486⟩]
def gateData161 : Array RowGate := #[
  ⟨[19,15,11,7],0x1,0x0,487⟩,
  ⟨[19,15,11,8],0x1,0x0,488⟩,
  ⟨[19,15,11,9],0x1,0x0,489⟩,
  ⟨[19,15,11,10],0x1,0x0,490⟩,
  ⟨[19,15,12,7],0x1,0x0,492⟩,
  ⟨[19,15,12,8],0x1,0x0,493⟩,
  ⟨[19,15,12,9],0x1,0x0,494⟩,
  ⟨[19,15,13,6],0x1,0x0,498⟩,
  ⟨[19,15,13,7],0x1,0x0,499⟩,
  ⟨[19,15,13,8],0x1,0x0,500⟩,
  ⟨[19,15,14,6],0x1,0x0,506⟩,
  ⟨[19,15,14,7],0x1,0x0,507⟩,
  ⟨[19,15,15,5],0x1,0x0,515⟩,
  ⟨[19,15,15,6],0x1,0x0,516⟩,
  ⟨[19,16,9,9],0x1,0x0,526⟩,
  ⟨[19,16,10,8],0x1,0x0,527⟩]
def gateData162 : Array RowGate := #[
  ⟨[19,16,10,9],0x1,0x0,528⟩,
  ⟨[19,16,10,10],0x1,0x0,529⟩,
  ⟨[19,16,11,7],0x1,0x0,530⟩,
  ⟨[19,16,11,8],0x1,0x0,531⟩,
  ⟨[19,16,11,9],0x1,0x0,532⟩,
  ⟨[19,16,12,7],0x1,0x0,535⟩,
  ⟨[19,16,12,8],0x1,0x0,536⟩,
  ⟨[19,16,13,6],0x1,0x0,541⟩,
  ⟨[19,16,13,7],0x1,0x0,542⟩,
  ⟨[19,16,14,6],0x1,0x0,549⟩,
  ⟨[19,16,15,5],0x1,0x0,558⟩,
  ⟨[19,17,9,9],0x1,0x0,581⟩,
  ⟨[19,17,10,8],0x1,0x0,582⟩,
  ⟨[19,17,10,9],0x1,0x0,583⟩,
  ⟨[19,17,11,7],0x1,0x0,585⟩,
  ⟨[19,17,11,8],0x1,0x0,586⟩]
def gateData163 : Array RowGate := #[
  ⟨[19,17,12,7],0x1,0x0,590⟩,
  ⟨[19,17,13,6],0x1,0x0,596⟩,
  ⟨[19,18,9,9],0x1,0x0,649⟩,
  ⟨[19,18,10,8],0x1,0x0,650⟩,
  ⟨[19,18,11,7],0x1,0x0,653⟩,
  ⟨[19,19,18,18],0x1,0x0,812⟩,
  ⟨[19,19,19,17],0x1,0x0,826⟩,
  ⟨[20,9,9,9],0x1,0x0,399⟩,
  ⟨[20,10,9,9],0x1,0x0,400⟩,
  ⟨[20,10,10,8],0x1,0x0,401⟩,
  ⟨[20,10,10,9],0x1,0x0,402⟩,
  ⟨[20,10,10,10],0x1,0x0,403⟩,
  ⟨[20,11,9,9],0x1,0x0,404⟩,
  ⟨[20,11,10,8],0x1,0x0,405⟩,
  ⟨[20,11,10,9],0x1,0x0,406⟩,
  ⟨[20,11,10,10],0x1,0x0,407⟩]
def gateData164 : Array RowGate := #[
  ⟨[20,11,11,7],0x1,0x0,408⟩,
  ⟨[20,11,11,8],0x1,0x0,409⟩,
  ⟨[20,11,11,9],0x1,0x0,410⟩,
  ⟨[20,11,11,10],0x1,0x0,411⟩,
  ⟨[20,11,11,11],0x1,0x0,412⟩,
  ⟨[20,12,9,9],0x1,0x0,413⟩,
  ⟨[20,12,10,8],0x1,0x0,414⟩,
  ⟨[20,12,10,9],0x1,0x0,415⟩,
  ⟨[20,12,10,10],0x1,0x0,416⟩,
  ⟨[20,12,11,7],0x1,0x0,417⟩,
  ⟨[20,12,11,8],0x1,0x0,418⟩,
  ⟨[20,12,11,9],0x1,0x0,419⟩,
  ⟨[20,12,11,10],0x1,0x0,420⟩,
  ⟨[20,12,11,11],0x1,0x0,421⟩,
  ⟨[20,12,12,7],0x1,0x0,422⟩,
  ⟨[20,12,12,8],0x1,0x0,423⟩]
def gateData165 : Array RowGate := #[
  ⟨[20,12,12,9],0x1,0x0,424⟩,
  ⟨[20,12,12,10],0x1,0x0,425⟩,
  ⟨[20,13,9,9],0x1,0x0,428⟩,
  ⟨[20,13,10,8],0x1,0x0,429⟩,
  ⟨[20,13,10,9],0x1,0x0,430⟩,
  ⟨[20,13,10,10],0x1,0x0,431⟩,
  ⟨[20,13,11,7],0x1,0x0,432⟩,
  ⟨[20,13,11,8],0x1,0x0,433⟩,
  ⟨[20,13,11,9],0x1,0x0,434⟩,
  ⟨[20,13,11,10],0x1,0x0,435⟩,
  ⟨[20,13,12,7],0x1,0x0,437⟩,
  ⟨[20,13,12,8],0x1,0x0,438⟩,
  ⟨[20,13,12,9],0x1,0x0,439⟩,
  ⟨[20,13,13,6],0x1,0x0,443⟩,
  ⟨[20,13,13,7],0x1,0x0,444⟩,
  ⟨[20,13,13,8],0x1,0x0,445⟩]
def gateData166 : Array RowGate := #[
  ⟨[20,14,9,9],0x1,0x0,451⟩,
  ⟨[20,14,10,8],0x1,0x0,452⟩,
  ⟨[20,14,10,9],0x1,0x0,453⟩,
  ⟨[20,14,10,10],0x1,0x0,454⟩,
  ⟨[20,14,11,7],0x1,0x0,455⟩,
  ⟨[20,14,11,8],0x1,0x0,456⟩,
  ⟨[20,14,11,9],0x1,0x0,457⟩,
  ⟨[20,14,12,7],0x1,0x0,460⟩,
  ⟨[20,14,12,8],0x1,0x0,461⟩,
  ⟨[20,14,13,6],0x1,0x0,466⟩,
  ⟨[20,14,13,7],0x1,0x0,467⟩,
  ⟨[20,14,14,6],0x1,0x0,474⟩,
  ⟨[20,15,9,9],0x1,0x0,483⟩,
  ⟨[20,15,10,8],0x1,0x0,484⟩,
  ⟨[20,15,10,9],0x1,0x0,485⟩,
  ⟨[20,15,11,7],0x1,0x0,487⟩]
def gateData167 : Array RowGate := #[
  ⟨[20,15,11,8],0x1,0x0,488⟩,
  ⟨[20,15,12,7],0x1,0x0,492⟩,
  ⟨[20,15,13,6],0x1,0x0,498⟩,
  ⟨[20,16,9,9],0x1,0x0,526⟩,
  ⟨[20,16,10,8],0x1,0x0,527⟩,
  ⟨[20,16,11,7],0x1,0x0,530⟩,
  ⟨[20,18,18,18],0x1,0x0,730⟩,
  ⟨[20,19,18,17],0x1,0x0,811⟩,
  ⟨[20,19,19,16],0x1,0x0,825⟩,
  ⟨[20,20,17,17],0x1,0x0,894⟩,
  ⟨[20,20,18,16],0x1,0x0,906⟩,
  ⟨[20,20,19,15],0x1,0x0,918⟩,
  ⟨[20,20,20,14],0x1,0x0,929⟩,
  ⟨[21,9,9,9],0x1,0x0,399⟩,
  ⟨[21,10,9,9],0x1,0x0,400⟩,
  ⟨[21,10,10,8],0x1,0x0,401⟩]
def gateData168 : Array RowGate := #[
  ⟨[21,10,10,9],0x1,0x0,402⟩,
  ⟨[21,10,10,10],0x1,0x0,403⟩,
  ⟨[21,11,9,9],0x1,0x0,404⟩,
  ⟨[21,11,10,8],0x1,0x0,405⟩,
  ⟨[21,11,10,9],0x1,0x0,406⟩,
  ⟨[21,11,10,10],0x1,0x0,407⟩,
  ⟨[21,11,11,7],0x1,0x0,408⟩,
  ⟨[21,11,11,8],0x1,0x0,409⟩,
  ⟨[21,11,11,9],0x1,0x0,410⟩,
  ⟨[21,11,11,10],0x1,0x0,411⟩,
  ⟨[21,12,9,9],0x1,0x0,413⟩,
  ⟨[21,12,10,8],0x1,0x0,414⟩,
  ⟨[21,12,10,9],0x1,0x0,415⟩,
  ⟨[21,12,10,10],0x1,0x0,416⟩,
  ⟨[21,12,11,7],0x1,0x0,417⟩,
  ⟨[21,12,11,8],0x1,0x0,418⟩]
def gateData169 : Array RowGate := #[
  ⟨[21,12,11,9],0x1,0x0,419⟩,
  ⟨[21,12,12,7],0x1,0x0,422⟩,
  ⟨[21,12,12,8],0x1,0x0,423⟩,
  ⟨[21,13,9,9],0x1,0x0,428⟩,
  ⟨[21,13,10,8],0x1,0x0,429⟩,
  ⟨[21,13,10,9],0x1,0x0,430⟩,
  ⟨[21,13,11,7],0x1,0x0,432⟩,
  ⟨[21,13,11,8],0x1,0x0,433⟩,
  ⟨[21,13,12,7],0x1,0x0,437⟩,
  ⟨[21,13,13,6],0x1,0x0,443⟩,
  ⟨[21,14,9,9],0x1,0x0,451⟩,
  ⟨[21,14,10,8],0x1,0x0,452⟩,
  ⟨[21,14,11,7],0x1,0x0,455⟩,
  ⟨[21,18,18,17],0x1,0x0,729⟩,
  ⟨[21,19,17,17],0x1,0x0,798⟩,
  ⟨[21,19,18,16],0x1,0x0,810⟩]
def gateData170 : Array RowGate := #[
  ⟨[21,19,19,15],0x1,0x0,824⟩,
  ⟨[21,20,17,16],0x1,0x0,893⟩,
  ⟨[21,20,18,15],0x1,0x0,905⟩,
  ⟨[21,20,19,14],0x1,0x0,917⟩,
  ⟨[21,20,20,13],0x1,0x0,928⟩,
  ⟨[21,21,16,16],0x1,0x0,984⟩,
  ⟨[21,21,17,15],0x1,0x0,995⟩,
  ⟨[21,21,18,14],0x1,0x0,1005⟩,
  ⟨[21,21,19,13],0x1,0x0,1015⟩,
  ⟨[21,21,20,12],0x1,0x0,1024⟩,
  ⟨[21,21,21,11],0x1,0x0,1032⟩,
  ⟨[22,9,9,9],0x1,0x0,399⟩,
  ⟨[22,10,9,9],0x1,0x0,400⟩,
  ⟨[22,10,10,8],0x1,0x0,401⟩,
  ⟨[22,10,10,9],0x1,0x0,402⟩,
  ⟨[22,10,10,10],0x1,0x0,403⟩]
def gateData171 : Array RowGate := #[
  ⟨[22,11,9,9],0x1,0x0,404⟩,
  ⟨[22,11,10,8],0x1,0x0,405⟩,
  ⟨[22,11,10,9],0x1,0x0,406⟩,
  ⟨[22,11,11,7],0x1,0x0,408⟩,
  ⟨[22,11,11,8],0x1,0x0,409⟩,
  ⟨[22,12,9,9],0x1,0x0,413⟩,
  ⟨[22,12,10,8],0x1,0x0,414⟩,
  ⟨[22,12,11,7],0x1,0x0,417⟩,
  ⟨[22,18,17,17],0x1,0x0,716⟩,
  ⟨[22,18,18,16],0x1,0x0,728⟩,
  ⟨[22,19,17,16],0x1,0x0,797⟩,
  ⟨[22,19,18,15],0x1,0x0,809⟩,
  ⟨[22,19,19,14],0x1,0x0,823⟩,
  ⟨[22,20,16,16],0x1,0x0,881⟩,
  ⟨[22,20,17,15],0x1,0x0,892⟩,
  ⟨[22,20,18,14],0x1,0x0,904⟩]
def gateData172 : Array RowGate := #[
  ⟨[22,20,19,13],0x1,0x0,916⟩,
  ⟨[22,20,20,12],0x1,0x0,927⟩,
  ⟨[22,21,16,15],0x1,0x0,983⟩,
  ⟨[22,21,17,14],0x1,0x0,994⟩,
  ⟨[22,21,18,13],0x1,0x0,1004⟩,
  ⟨[22,21,19,12],0x1,0x0,1014⟩,
  ⟨[22,21,20,11],0x1,0x0,1023⟩,
  ⟨[22,21,21,10],0x1,0x0,1031⟩,
  ⟨[22,22,15,15],0x1,0x0,1075⟩,
  ⟨[22,22,16,14],0x1,0x0,1085⟩,
  ⟨[22,22,17,13],0x1,0x0,1094⟩,
  ⟨[22,22,18,12],0x1,0x0,1102⟩,
  ⟨[22,22,19,11],0x1,0x0,1110⟩,
  ⟨[22,22,20,10],0x1,0x0,1117⟩,
  ⟨[22,22,21,9],0x1,0x0,1123⟩,
  ⟨[22,22,22,8],0x1,0x0,1128⟩]
def gateData173 : Array RowGate := #[
  ⟨[23,9,9,9],0x1,0x0,399⟩,
  ⟨[23,10,9,9],0x1,0x0,400⟩,
  ⟨[23,10,10,8],0x1,0x0,401⟩,
  ⟨[23,17,17,17],0x1,0x0,648⟩,
  ⟨[23,18,17,16],0x1,0x0,715⟩,
  ⟨[23,18,18,15],0x1,0x0,727⟩,
  ⟨[23,19,16,16],0x1,0x0,785⟩,
  ⟨[23,19,17,15],0x1,0x0,796⟩,
  ⟨[23,19,18,14],0x1,0x0,808⟩,
  ⟨[23,19,19,13],0x1,0x0,822⟩,
  ⟨[23,20,16,15],0x1,0x0,880⟩,
  ⟨[23,20,17,14],0x1,0x0,891⟩,
  ⟨[23,20,18,13],0x1,0x0,903⟩,
  ⟨[23,20,19,12],0x1,0x0,915⟩,
  ⟨[23,20,20,11],0x1,0x0,926⟩,
  ⟨[23,21,15,15],0x1,0x0,972⟩]
def gateData174 : Array RowGate := #[
  ⟨[23,21,16,14],0x1,0x0,982⟩,
  ⟨[23,21,17,13],0x1,0x0,993⟩,
  ⟨[23,21,18,12],0x1,0x0,1003⟩,
  ⟨[23,21,19,11],0x1,0x0,1013⟩,
  ⟨[23,21,20,10],0x1,0x0,1022⟩,
  ⟨[23,21,21,9],0x1,0x0,1030⟩,
  ⟨[23,22,15,14],0x1,0x0,1074⟩,
  ⟨[23,22,16,13],0x1,0x0,1084⟩,
  ⟨[23,22,17,12],0x1,0x0,1093⟩,
  ⟨[23,22,18,11],0x1,0x0,1101⟩,
  ⟨[23,22,19,10],0x1,0x0,1109⟩,
  ⟨[23,22,20,9],0x1,0x0,1116⟩,
  ⟨[23,22,21,8],0x1,0x0,1122⟩,
  ⟨[23,22,22,7],0x1,0x0,1127⟩,
  ⟨[23,23,14,14],0x1,0x0,1160⟩,
  ⟨[23,23,15,13],0x1,0x0,1169⟩]
def gateData175 : Array RowGate := #[
  ⟨[23,23,16,12],0x1,0x0,1177⟩,
  ⟨[23,23,17,11],0x1,0x0,1184⟩,
  ⟨[23,23,18,10],0x1,0x0,1190⟩,
  ⟨[23,23,19,9],0x1,0x0,1196⟩,
  ⟨[23,23,20,8],0x1,0x0,1201⟩,
  ⟨[23,23,21,7],0x1,0x0,1205⟩,
  ⟨[23,23,22,6],0x1,0x0,1208⟩,
  ⟨[23,23,23,5],0x1,0x0,1210⟩,
  ⟨[24,17,17,16],0x1,0x0,647⟩,
  ⟨[24,18,16,16],0x1,0x0,703⟩,
  ⟨[24,18,17,15],0x1,0x0,714⟩,
  ⟨[24,18,18,14],0x1,0x0,726⟩,
  ⟨[24,19,16,15],0x1,0x0,784⟩,
  ⟨[24,19,17,14],0x1,0x0,795⟩,
  ⟨[24,19,18,13],0x1,0x0,807⟩,
  ⟨[24,19,19,12],0x1,0x0,821⟩]
def gateData176 : Array RowGate := #[
  ⟨[24,20,15,15],0x1,0x0,869⟩,
  ⟨[24,20,16,14],0x1,0x0,879⟩,
  ⟨[24,20,17,13],0x1,0x0,890⟩,
  ⟨[24,20,18,12],0x1,0x0,902⟩,
  ⟨[24,20,19,11],0x1,0x0,914⟩,
  ⟨[24,20,20,10],0x1,0x0,925⟩,
  ⟨[24,21,15,14],0x1,0x0,971⟩,
  ⟨[24,21,16,13],0x1,0x0,981⟩,
  ⟨[24,21,17,12],0x1,0x0,992⟩,
  ⟨[24,21,18,11],0x1,0x0,1002⟩,
  ⟨[24,21,19,10],0x1,0x0,1012⟩,
  ⟨[24,21,20,9],0x1,0x0,1021⟩,
  ⟨[24,21,21,8],0x1,0x0,1029⟩,
  ⟨[24,22,14,14],0x1,0x0,1064⟩,
  ⟨[24,22,15,13],0x1,0x0,1073⟩,
  ⟨[24,22,16,12],0x1,0x0,1083⟩]
def gateData177 : Array RowGate := #[
  ⟨[24,22,17,11],0x1,0x0,1092⟩,
  ⟨[24,22,18,10],0x1,0x0,1100⟩,
  ⟨[24,22,19,9],0x1,0x0,1108⟩,
  ⟨[24,22,20,8],0x1,0x0,1115⟩,
  ⟨[24,22,21,7],0x1,0x0,1121⟩,
  ⟨[24,22,22,6],0x1,0x0,1126⟩,
  ⟨[24,23,14,13],0x1,0x0,1159⟩,
  ⟨[24,23,15,12],0x1,0x0,1168⟩,
  ⟨[24,23,16,11],0x1,0x0,1176⟩,
  ⟨[24,23,17,10],0x1,0x0,1183⟩,
  ⟨[24,23,18,9],0x1,0x0,1189⟩,
  ⟨[24,23,19,8],0x1,0x0,1195⟩,
  ⟨[24,23,20,7],0x1,0x0,1200⟩,
  ⟨[24,23,21,6],0x1,0x0,1204⟩,
  ⟨[24,23,22,5],0x1,0x0,1207⟩,
  ⟨[24,23,23,4],0x1,0x0,1209⟩]
def gateData178 : Array RowGate := #[
  ⟨[24,24,13,13],0x1,0x0,1233⟩,
  ⟨[24,24,14,12],0x1,0x0,1240⟩,
  ⟨[24,24,15,11],0x1,0x0,1247⟩,
  ⟨[24,24,16,10],0x1,0x0,1253⟩,
  ⟨[24,24,17,9],0x1,0x0,1258⟩,
  ⟨[24,24,18,8],0x1,0x0,1262⟩,
  ⟨[24,24,19,7],0x1,0x0,1266⟩,
  ⟨[24,24,20,6],0x1,0x0,1269⟩,
  ⟨[24,24,21,5],0x1,0x0,1271⟩,
  ⟨[24,24,22,4],0x1,0x0,1272⟩,
  ⟨[25,17,16,16],0x1,0x0,635⟩,
  ⟨[25,17,17,15],0x1,0x0,646⟩,
  ⟨[25,18,16,15],0x1,0x0,702⟩,
  ⟨[25,18,17,14],0x1,0x0,713⟩,
  ⟨[25,18,18,13],0x1,0x0,725⟩,
  ⟨[25,19,15,15],0x1,0x0,773⟩]
def gateData179 : Array RowGate := #[
  ⟨[25,19,16,14],0x1,0x0,783⟩,
  ⟨[25,19,17,13],0x1,0x0,794⟩,
  ⟨[25,19,18,12],0x1,0x0,806⟩,
  ⟨[25,19,19,11],0x1,0x0,820⟩,
  ⟨[25,20,15,14],0x1,0x0,868⟩,
  ⟨[25,20,16,13],0x1,0x0,878⟩,
  ⟨[25,20,17,12],0x1,0x0,889⟩,
  ⟨[25,20,18,11],0x1,0x0,901⟩,
  ⟨[25,20,19,10],0x1,0x0,913⟩,
  ⟨[25,20,20,9],0x1,0x0,924⟩,
  ⟨[25,21,14,14],0x1,0x0,961⟩,
  ⟨[25,21,15,13],0x1,0x0,970⟩,
  ⟨[25,21,16,12],0x1,0x0,980⟩,
  ⟨[25,21,17,11],0x1,0x0,991⟩,
  ⟨[25,21,18,10],0x1,0x0,1001⟩,
  ⟨[25,21,19,9],0x1,0x0,1011⟩]
def gateData180 : Array RowGate := #[
  ⟨[25,21,20,8],0x1,0x0,1020⟩,
  ⟨[25,21,21,7],0x1,0x0,1028⟩,
  ⟨[25,22,14,13],0x1,0x0,1063⟩,
  ⟨[25,22,15,12],0x1,0x0,1072⟩,
  ⟨[25,22,16,11],0x1,0x0,1082⟩,
  ⟨[25,22,17,10],0x1,0x0,1091⟩,
  ⟨[25,22,18,9],0x1,0x0,1099⟩,
  ⟨[25,22,19,8],0x1,0x0,1107⟩,
  ⟨[25,22,20,7],0x1,0x0,1114⟩,
  ⟨[25,22,21,6],0x1,0x0,1120⟩,
  ⟨[25,22,22,5],0x1,0x0,1125⟩,
  ⟨[25,23,13,13],0x1,0x0,1151⟩,
  ⟨[25,23,14,12],0x1,0x0,1158⟩,
  ⟨[25,23,15,11],0x1,0x0,1167⟩,
  ⟨[25,23,16,10],0x1,0x0,1175⟩,
  ⟨[25,23,17,9],0x1,0x0,1182⟩]
def gateData181 : Array RowGate := #[
  ⟨[25,23,18,8],0x1,0x0,1188⟩,
  ⟨[25,23,19,7],0x1,0x0,1194⟩,
  ⟨[25,23,20,6],0x1,0x0,1199⟩,
  ⟨[25,23,21,5],0x1,0x0,1203⟩,
  ⟨[25,23,22,4],0x1,0x0,1206⟩,
  ⟨[25,24,13,12],0x1,0x0,1232⟩,
  ⟨[25,24,14,11],0x1,0x0,1239⟩,
  ⟨[25,24,15,10],0x1,0x0,1246⟩,
  ⟨[25,24,16,9],0x1,0x0,1252⟩,
  ⟨[25,24,17,8],0x1,0x0,1257⟩,
  ⟨[25,24,18,7],0x1,0x0,1261⟩,
  ⟨[25,24,19,6],0x1,0x0,1265⟩,
  ⟨[25,24,20,5],0x1,0x0,1268⟩,
  ⟨[25,24,21,4],0x1,0x0,1270⟩,
  ⟨[25,25,12,12],0x1,0x0,1287⟩,
  ⟨[25,25,13,11],0x1,0x0,1293⟩]
def gateData182 : Array RowGate := #[
  ⟨[25,25,14,10],0x1,0x0,1298⟩,
  ⟨[25,25,15,9],0x1,0x0,1303⟩,
  ⟨[25,25,16,8],0x1,0x0,1307⟩,
  ⟨[25,25,17,7],0x1,0x0,1310⟩,
  ⟨[25,25,18,6],0x1,0x0,1312⟩,
  ⟨[25,25,19,5],0x1,0x0,1314⟩,
  ⟨[25,25,20,4],0x1,0x0,1315⟩,
  ⟨[26,16,16,16],0x1,0x0,580⟩,
  ⟨[26,17,16,15],0x1,0x0,634⟩,
  ⟨[26,17,17,14],0x1,0x0,645⟩,
  ⟨[26,18,15,15],0x1,0x0,691⟩,
  ⟨[26,18,16,14],0x1,0x0,701⟩,
  ⟨[26,18,17,13],0x1,0x0,712⟩,
  ⟨[26,18,18,12],0x1,0x0,724⟩,
  ⟨[26,19,15,14],0x1,0x0,772⟩,
  ⟨[26,19,16,13],0x1,0x0,782⟩]
def gateData183 : Array RowGate := #[
  ⟨[26,19,17,12],0x1,0x0,793⟩,
  ⟨[26,19,18,11],0x1,0x0,805⟩,
  ⟨[26,19,19,10],0x1,0x0,819⟩,
  ⟨[26,20,14,14],0x1,0x0,858⟩,
  ⟨[26,20,15,13],0x1,0x0,867⟩,
  ⟨[26,20,16,12],0x1,0x0,877⟩,
  ⟨[26,20,17,11],0x1,0x0,888⟩,
  ⟨[26,20,18,10],0x1,0x0,900⟩,
  ⟨[26,20,19,9],0x1,0x0,912⟩,
  ⟨[26,20,20,8],0x1,0x0,923⟩,
  ⟨[26,21,14,13],0x1,0x0,960⟩,
  ⟨[26,21,15,12],0x1,0x0,969⟩,
  ⟨[26,21,16,11],0x1,0x0,979⟩,
  ⟨[26,21,17,10],0x1,0x0,990⟩,
  ⟨[26,21,18,9],0x1,0x0,1000⟩,
  ⟨[26,21,19,8],0x1,0x0,1010⟩]
def gateData184 : Array RowGate := #[
  ⟨[26,21,20,7],0x1,0x0,1019⟩,
  ⟨[26,21,21,6],0x1,0x0,1027⟩,
  ⟨[26,22,13,13],0x1,0x0,1055⟩,
  ⟨[26,22,14,12],0x1,0x0,1062⟩,
  ⟨[26,22,15,11],0x1,0x0,1071⟩,
  ⟨[26,22,16,10],0x1,0x0,1081⟩,
  ⟨[26,22,17,9],0x1,0x0,1090⟩,
  ⟨[26,22,18,8],0x1,0x0,1098⟩,
  ⟨[26,22,19,7],0x1,0x0,1106⟩,
  ⟨[26,22,20,6],0x1,0x0,1113⟩,
  ⟨[26,22,21,5],0x1,0x0,1119⟩,
  ⟨[26,22,22,4],0x1,0x0,1124⟩,
  ⟨[26,23,13,12],0x1,0x0,1150⟩,
  ⟨[26,23,14,11],0x1,0x0,1157⟩,
  ⟨[26,23,15,10],0x1,0x0,1166⟩,
  ⟨[26,23,16,9],0x1,0x0,1174⟩]
def gateData185 : Array RowGate := #[
  ⟨[26,23,17,8],0x1,0x0,1181⟩,
  ⟨[26,23,18,7],0x1,0x0,1187⟩,
  ⟨[26,23,19,6],0x1,0x0,1193⟩,
  ⟨[26,23,20,5],0x1,0x0,1198⟩,
  ⟨[26,23,21,4],0x1,0x0,1202⟩,
  ⟨[26,24,12,12],0x1,0x0,1225⟩,
  ⟨[26,24,13,11],0x1,0x0,1231⟩,
  ⟨[26,24,14,10],0x1,0x0,1238⟩,
  ⟨[26,24,15,9],0x1,0x0,1245⟩,
  ⟨[26,24,16,8],0x1,0x0,1251⟩,
  ⟨[26,24,17,7],0x1,0x0,1256⟩,
  ⟨[26,24,18,6],0x1,0x0,1260⟩,
  ⟨[26,24,19,5],0x1,0x0,1264⟩,
  ⟨[26,24,20,4],0x1,0x0,1267⟩,
  ⟨[26,25,12,11],0x1,0x0,1286⟩,
  ⟨[26,25,13,10],0x1,0x0,1292⟩]
def gateData186 : Array RowGate := #[
  ⟨[26,25,14,9],0x1,0x0,1297⟩,
  ⟨[26,25,15,8],0x1,0x0,1302⟩,
  ⟨[26,25,16,7],0x1,0x0,1306⟩,
  ⟨[26,25,17,6],0x1,0x0,1309⟩,
  ⟨[26,25,18,5],0x1,0x0,1311⟩,
  ⟨[26,25,19,4],0x1,0x0,1313⟩,
  ⟨[26,26,11,11],0x1,0x0,1325⟩,
  ⟨[26,26,12,10],0x1,0x0,1329⟩,
  ⟨[26,26,13,9],0x1,0x0,1333⟩,
  ⟨[26,26,14,8],0x1,0x0,1336⟩,
  ⟨[26,26,15,7],0x1,0x0,1339⟩,
  ⟨[26,26,16,6],0x1,0x0,1341⟩,
  ⟨[26,26,17,5],0x1,0x0,1342⟩,
  ⟨[27,16,16,15],0x1,0x0,579⟩,
  ⟨[27,17,15,15],0x1,0x0,623⟩,
  ⟨[27,17,16,14],0x1,0x0,633⟩]
def gateData187 : Array RowGate := #[
  ⟨[27,17,17,13],0x1,0x0,644⟩,
  ⟨[27,18,15,14],0x1,0x0,690⟩,
  ⟨[27,18,16,13],0x1,0x0,700⟩,
  ⟨[27,18,17,12],0x1,0x0,711⟩,
  ⟨[27,18,18,11],0x1,0x0,723⟩,
  ⟨[27,19,14,14],0x1,0x0,762⟩,
  ⟨[27,19,15,13],0x1,0x0,771⟩,
  ⟨[27,19,16,12],0x1,0x0,781⟩,
  ⟨[27,19,17,11],0x1,0x0,792⟩,
  ⟨[27,19,18,10],0x1,0x0,804⟩,
  ⟨[27,19,19,9],0x1,0x0,818⟩,
  ⟨[27,20,14,13],0x1,0x0,857⟩,
  ⟨[27,20,15,12],0x1,0x0,866⟩,
  ⟨[27,20,16,11],0x1,0x0,876⟩,
  ⟨[27,20,17,10],0x1,0x0,887⟩,
  ⟨[27,20,18,9],0x1,0x0,899⟩]
def gateData188 : Array RowGate := #[
  ⟨[27,20,19,8],0x1,0x0,911⟩,
  ⟨[27,20,20,7],0x1,0x0,922⟩,
  ⟨[27,21,13,13],0x1,0x0,952⟩,
  ⟨[27,21,14,12],0x1,0x0,959⟩,
  ⟨[27,21,15,11],0x1,0x0,968⟩,
  ⟨[27,21,16,10],0x1,0x0,978⟩,
  ⟨[27,21,17,9],0x1,0x0,989⟩,
  ⟨[27,21,18,8],0x1,0x0,999⟩,
  ⟨[27,21,19,7],0x1,0x0,1009⟩,
  ⟨[27,21,20,6],0x1,0x0,1018⟩,
  ⟨[27,21,21,5],0x1,0x0,1026⟩,
  ⟨[27,22,13,12],0x1,0x0,1054⟩,
  ⟨[27,22,14,11],0x1,0x0,1061⟩,
  ⟨[27,22,15,10],0x1,0x0,1070⟩,
  ⟨[27,22,16,9],0x1,0x0,1080⟩,
  ⟨[27,22,17,8],0x1,0x0,1089⟩]
def gateData189 : Array RowGate := #[
  ⟨[27,22,18,7],0x1,0x0,1097⟩,
  ⟨[27,22,19,6],0x1,0x0,1105⟩,
  ⟨[27,22,20,5],0x1,0x0,1112⟩,
  ⟨[27,22,21,4],0x1,0x0,1118⟩,
  ⟨[27,23,12,12],0x1,0x0,1143⟩,
  ⟨[27,23,13,11],0x1,0x0,1149⟩,
  ⟨[27,23,14,10],0x1,0x0,1156⟩,
  ⟨[27,23,15,9],0x1,0x0,1165⟩,
  ⟨[27,23,16,8],0x1,0x0,1173⟩,
  ⟨[27,23,17,7],0x1,0x0,1180⟩,
  ⟨[27,23,18,6],0x1,0x0,1186⟩,
  ⟨[27,23,19,5],0x1,0x0,1192⟩,
  ⟨[27,23,20,4],0x1,0x0,1197⟩,
  ⟨[27,24,12,11],0x1,0x0,1224⟩,
  ⟨[27,24,13,10],0x1,0x0,1230⟩,
  ⟨[27,24,14,9],0x1,0x0,1237⟩]
def gateData190 : Array RowGate := #[
  ⟨[27,24,15,8],0x1,0x0,1244⟩,
  ⟨[27,24,16,7],0x1,0x0,1250⟩,
  ⟨[27,24,17,6],0x1,0x0,1255⟩,
  ⟨[27,24,18,5],0x1,0x0,1259⟩,
  ⟨[27,24,19,4],0x1,0x0,1263⟩,
  ⟨[27,25,11,11],0x1,0x0,1281⟩,
  ⟨[27,25,12,10],0x1,0x0,1285⟩,
  ⟨[27,25,13,9],0x1,0x0,1291⟩,
  ⟨[27,25,14,8],0x1,0x0,1296⟩,
  ⟨[27,25,15,7],0x1,0x0,1301⟩,
  ⟨[27,25,16,6],0x1,0x0,1305⟩,
  ⟨[27,25,17,5],0x1,0x0,1308⟩,
  ⟨[27,26,11,10],0x1,0x0,1324⟩,
  ⟨[27,26,12,9],0x1,0x0,1328⟩,
  ⟨[27,26,13,8],0x1,0x0,1332⟩,
  ⟨[27,26,14,7],0x1,0x0,1335⟩]
def gateData191 : Array RowGate := #[
  ⟨[27,26,15,6],0x1,0x0,1338⟩,
  ⟨[27,26,16,5],0x1,0x0,1340⟩,
  ⟨[27,27,10,10],0x1,0x0,1349⟩,
  ⟨[27,27,11,9],0x1,0x0,1352⟩,
  ⟨[27,27,12,8],0x1,0x0,1354⟩,
  ⟨[27,27,13,7],0x1,0x0,1356⟩,
  ⟨[27,27,14,6],0x1,0x0,1357⟩,
  ⟨[27,27,15,5],0x1,0x0,1358⟩,
  ⟨[28,16,15,15],0x1,0x0,568⟩,
  ⟨[28,16,16,14],0x1,0x0,578⟩,
  ⟨[28,17,15,14],0x1,0x0,622⟩,
  ⟨[28,17,16,13],0x1,0x0,632⟩,
  ⟨[28,17,17,12],0x1,0x0,643⟩,
  ⟨[28,18,14,14],0x1,0x0,680⟩,
  ⟨[28,18,15,13],0x1,0x0,689⟩,
  ⟨[28,18,16,12],0x1,0x0,699⟩]
def gateData192 : Array RowGate := #[
  ⟨[28,18,17,11],0x1,0x0,710⟩,
  ⟨[28,18,18,10],0x1,0x0,722⟩,
  ⟨[28,19,14,13],0x1,0x0,761⟩,
  ⟨[28,19,15,12],0x1,0x0,770⟩,
  ⟨[28,19,16,11],0x1,0x0,780⟩,
  ⟨[28,19,17,10],0x1,0x0,791⟩,
  ⟨[28,19,18,9],0x1,0x0,803⟩,
  ⟨[28,19,19,8],0x1,0x0,817⟩,
  ⟨[28,20,13,13],0x1,0x0,849⟩,
  ⟨[28,20,14,12],0x1,0x0,856⟩,
  ⟨[28,20,15,11],0x1,0x0,865⟩,
  ⟨[28,20,16,10],0x1,0x0,875⟩,
  ⟨[28,20,17,9],0x1,0x0,886⟩,
  ⟨[28,20,18,8],0x1,0x0,898⟩,
  ⟨[28,20,19,7],0x1,0x0,910⟩,
  ⟨[28,20,20,6],0x1,0x0,921⟩]
def gateData193 : Array RowGate := #[
  ⟨[28,21,13,12],0x1,0x0,951⟩,
  ⟨[28,21,14,11],0x1,0x0,958⟩,
  ⟨[28,21,15,10],0x1,0x0,967⟩,
  ⟨[28,21,16,9],0x1,0x0,977⟩,
  ⟨[28,21,17,8],0x1,0x0,988⟩,
  ⟨[28,21,18,7],0x1,0x0,998⟩,
  ⟨[28,21,19,6],0x1,0x0,1008⟩,
  ⟨[28,21,20,5],0x1,0x0,1017⟩,
  ⟨[28,21,21,4],0x1,0x0,1025⟩,
  ⟨[28,22,12,12],0x1,0x0,1047⟩,
  ⟨[28,22,13,11],0x1,0x0,1053⟩,
  ⟨[28,22,14,10],0x1,0x0,1060⟩,
  ⟨[28,22,15,9],0x1,0x0,1069⟩,
  ⟨[28,22,16,8],0x1,0x0,1079⟩,
  ⟨[28,22,17,7],0x1,0x0,1088⟩,
  ⟨[28,22,18,6],0x1,0x0,1096⟩]
def gateData194 : Array RowGate := #[
  ⟨[28,22,19,5],0x1,0x0,1104⟩,
  ⟨[28,22,20,4],0x1,0x0,1111⟩,
  ⟨[28,23,12,11],0x1,0x0,1142⟩,
  ⟨[28,23,13,10],0x1,0x0,1148⟩,
  ⟨[28,23,14,9],0x1,0x0,1155⟩,
  ⟨[28,23,15,8],0x1,0x0,1164⟩,
  ⟨[28,23,16,7],0x1,0x0,1172⟩,
  ⟨[28,23,17,6],0x1,0x0,1179⟩,
  ⟨[28,23,18,5],0x1,0x0,1185⟩,
  ⟨[28,23,19,4],0x1,0x0,1191⟩,
  ⟨[28,24,11,11],0x1,0x0,1219⟩,
  ⟨[28,24,12,10],0x1,0x0,1223⟩,
  ⟨[28,24,13,9],0x1,0x0,1229⟩,
  ⟨[28,24,14,8],0x1,0x0,1236⟩,
  ⟨[28,24,15,7],0x1,0x0,1243⟩,
  ⟨[28,24,16,6],0x1,0x0,1249⟩]
def gateData195 : Array RowGate := #[
  ⟨[28,24,17,5],0x1,0x0,1254⟩,
  ⟨[28,25,11,10],0x1,0x0,1280⟩,
  ⟨[28,25,12,9],0x1,0x0,1284⟩,
  ⟨[28,25,13,8],0x1,0x0,1290⟩,
  ⟨[28,25,14,7],0x1,0x0,1295⟩,
  ⟨[28,25,15,6],0x1,0x0,1300⟩,
  ⟨[28,25,16,5],0x1,0x0,1304⟩,
  ⟨[28,26,10,10],0x1,0x0,1320⟩,
  ⟨[28,26,11,9],0x1,0x0,1323⟩,
  ⟨[28,26,12,8],0x1,0x0,1327⟩,
  ⟨[28,26,13,7],0x1,0x0,1331⟩,
  ⟨[28,26,14,6],0x1,0x0,1334⟩,
  ⟨[28,26,15,5],0x1,0x0,1337⟩,
  ⟨[28,27,10,9],0x1,0x0,1348⟩,
  ⟨[28,27,11,8],0x1,0x0,1351⟩,
  ⟨[28,27,12,7],0x1,0x0,1353⟩]
def gateData196 : Array RowGate := #[
  ⟨[28,27,13,6],0x1,0x0,1355⟩,
  ⟨[28,28,9,9],0x1,0x0,1363⟩,
  ⟨[28,28,10,8],0x1,0x0,1364⟩,
  ⟨[28,28,11,7],0x1,0x0,1365⟩,
  ⟨[29,15,15,15],0x1,0x0,525⟩,
  ⟨[29,16,15,14],0x1,0x0,567⟩,
  ⟨[29,16,16,13],0x1,0x0,577⟩,
  ⟨[29,17,14,14],0x1,0x0,612⟩,
  ⟨[29,17,15,13],0x1,0x0,621⟩,
  ⟨[29,17,16,12],0x1,0x0,631⟩,
  ⟨[29,17,17,11],0x1,0x0,642⟩,
  ⟨[29,18,14,13],0x1,0x0,679⟩,
  ⟨[29,18,15,12],0x1,0x0,688⟩,
  ⟨[29,18,16,11],0x1,0x0,698⟩,
  ⟨[29,18,17,10],0x1,0x0,709⟩,
  ⟨[29,18,18,9],0x1,0x0,721⟩]
def gateData197 : Array RowGate := #[
  ⟨[29,19,13,13],0x1,0x0,753⟩,
  ⟨[29,19,14,12],0x1,0x0,760⟩,
  ⟨[29,19,15,11],0x1,0x0,769⟩,
  ⟨[29,19,16,10],0x1,0x0,779⟩,
  ⟨[29,19,17,9],0x1,0x0,790⟩,
  ⟨[29,19,18,8],0x1,0x0,802⟩,
  ⟨[29,19,19,7],0x1,0x0,816⟩,
  ⟨[29,20,13,12],0x1,0x0,848⟩,
  ⟨[29,20,14,11],0x1,0x0,855⟩,
  ⟨[29,20,15,10],0x1,0x0,864⟩,
  ⟨[29,20,16,9],0x1,0x0,874⟩,
  ⟨[29,20,17,8],0x1,0x0,885⟩,
  ⟨[29,20,18,7],0x1,0x0,897⟩,
  ⟨[29,20,19,6],0x1,0x0,909⟩,
  ⟨[29,20,20,5],0x1,0x0,920⟩,
  ⟨[29,21,12,12],0x1,0x0,944⟩]
def gateData198 : Array RowGate := #[
  ⟨[29,21,13,11],0x1,0x0,950⟩,
  ⟨[29,21,14,10],0x1,0x0,957⟩,
  ⟨[29,21,15,9],0x1,0x0,966⟩,
  ⟨[29,21,16,8],0x1,0x0,976⟩,
  ⟨[29,21,17,7],0x1,0x0,987⟩,
  ⟨[29,21,18,6],0x1,0x0,997⟩,
  ⟨[29,21,19,5],0x1,0x0,1007⟩,
  ⟨[29,21,20,4],0x1,0x0,1016⟩,
  ⟨[29,22,12,11],0x1,0x0,1046⟩,
  ⟨[29,22,13,10],0x1,0x0,1052⟩,
  ⟨[29,22,14,9],0x1,0x0,1059⟩,
  ⟨[29,22,15,8],0x1,0x0,1068⟩,
  ⟨[29,22,16,7],0x1,0x0,1078⟩,
  ⟨[29,22,17,6],0x1,0x0,1087⟩,
  ⟨[29,22,18,5],0x1,0x0,1095⟩,
  ⟨[29,22,19,4],0x1,0x0,1103⟩]
def gateData199 : Array RowGate := #[
  ⟨[29,23,11,11],0x1,0x0,1137⟩,
  ⟨[29,23,12,10],0x1,0x0,1141⟩,
  ⟨[29,23,13,9],0x1,0x0,1147⟩,
  ⟨[29,23,14,8],0x1,0x0,1154⟩,
  ⟨[29,23,15,7],0x1,0x0,1163⟩,
  ⟨[29,23,16,6],0x1,0x0,1171⟩,
  ⟨[29,23,17,5],0x1,0x0,1178⟩,
  ⟨[29,24,11,10],0x1,0x0,1218⟩,
  ⟨[29,24,12,9],0x1,0x0,1222⟩,
  ⟨[29,24,13,8],0x1,0x0,1228⟩,
  ⟨[29,24,14,7],0x1,0x0,1235⟩,
  ⟨[29,24,15,6],0x1,0x0,1242⟩,
  ⟨[29,24,16,5],0x1,0x0,1248⟩,
  ⟨[29,25,10,10],0x1,0x0,1276⟩,
  ⟨[29,25,11,9],0x1,0x0,1279⟩,
  ⟨[29,25,12,8],0x1,0x0,1283⟩]
def gateData200 : Array RowGate := #[
  ⟨[29,25,13,7],0x1,0x0,1289⟩,
  ⟨[29,25,14,6],0x1,0x0,1294⟩,
  ⟨[29,25,15,5],0x1,0x0,1299⟩,
  ⟨[29,26,10,9],0x1,0x0,1319⟩,
  ⟨[29,26,11,8],0x1,0x0,1322⟩,
  ⟨[29,26,12,7],0x1,0x0,1326⟩,
  ⟨[29,26,13,6],0x1,0x0,1330⟩,
  ⟨[29,27,9,9],0x1,0x0,1346⟩,
  ⟨[29,27,10,8],0x1,0x0,1347⟩,
  ⟨[29,27,11,7],0x1,0x0,1350⟩,
  ⟨[30,15,15,14],0x1,0x0,524⟩,
  ⟨[30,16,14,14],0x1,0x0,557⟩,
  ⟨[30,16,15,13],0x1,0x0,566⟩,
  ⟨[30,16,16,12],0x1,0x0,576⟩,
  ⟨[30,17,14,13],0x1,0x0,611⟩,
  ⟨[30,17,15,12],0x1,0x0,620⟩]
def gateData201 : Array RowGate := #[
  ⟨[30,17,16,11],0x1,0x0,630⟩,
  ⟨[30,17,17,10],0x1,0x0,641⟩,
  ⟨[30,18,13,13],0x1,0x0,671⟩,
  ⟨[30,18,14,12],0x1,0x0,678⟩,
  ⟨[30,18,15,11],0x1,0x0,687⟩,
  ⟨[30,18,16,10],0x1,0x0,697⟩,
  ⟨[30,18,17,9],0x1,0x0,708⟩,
  ⟨[30,18,18,8],0x1,0x0,720⟩,
  ⟨[30,19,13,12],0x1,0x0,752⟩,
  ⟨[30,19,14,11],0x1,0x0,759⟩,
  ⟨[30,19,15,10],0x1,0x0,768⟩,
  ⟨[30,19,16,9],0x1,0x0,778⟩,
  ⟨[30,19,17,8],0x1,0x0,789⟩,
  ⟨[30,19,18,7],0x1,0x0,801⟩,
  ⟨[30,19,19,6],0x1,0x0,815⟩,
  ⟨[30,20,12,12],0x1,0x0,841⟩]
def gateData202 : Array RowGate := #[
  ⟨[30,20,13,11],0x1,0x0,847⟩,
  ⟨[30,20,14,10],0x1,0x0,854⟩,
  ⟨[30,20,15,9],0x1,0x0,863⟩,
  ⟨[30,20,16,8],0x1,0x0,873⟩,
  ⟨[30,20,17,7],0x1,0x0,884⟩,
  ⟨[30,20,18,6],0x1,0x0,896⟩,
  ⟨[30,20,19,5],0x1,0x0,908⟩,
  ⟨[30,20,20,4],0x1,0x0,919⟩,
  ⟨[30,21,12,11],0x1,0x0,943⟩,
  ⟨[30,21,13,10],0x1,0x0,949⟩,
  ⟨[30,21,14,9],0x1,0x0,956⟩,
  ⟨[30,21,15,8],0x1,0x0,965⟩,
  ⟨[30,21,16,7],0x1,0x0,975⟩,
  ⟨[30,21,17,6],0x1,0x0,986⟩,
  ⟨[30,21,18,5],0x1,0x0,996⟩,
  ⟨[30,21,19,4],0x1,0x0,1006⟩]
def gateData203 : Array RowGate := #[
  ⟨[30,22,11,11],0x1,0x0,1041⟩,
  ⟨[30,22,12,10],0x1,0x0,1045⟩,
  ⟨[30,22,13,9],0x1,0x0,1051⟩,
  ⟨[30,22,14,8],0x1,0x0,1058⟩,
  ⟨[30,22,15,7],0x1,0x0,1067⟩,
  ⟨[30,22,16,6],0x1,0x0,1077⟩,
  ⟨[30,22,17,5],0x1,0x0,1086⟩,
  ⟨[30,23,11,10],0x1,0x0,1136⟩,
  ⟨[30,23,12,9],0x1,0x0,1140⟩,
  ⟨[30,23,13,8],0x1,0x0,1146⟩,
  ⟨[30,23,14,7],0x1,0x0,1153⟩,
  ⟨[30,23,15,6],0x1,0x0,1162⟩,
  ⟨[30,23,16,5],0x1,0x0,1170⟩,
  ⟨[30,24,10,10],0x1,0x0,1214⟩,
  ⟨[30,24,11,9],0x1,0x0,1217⟩,
  ⟨[30,24,12,8],0x1,0x0,1221⟩]
def gateData204 : Array RowGate := #[
  ⟨[30,24,13,7],0x1,0x0,1227⟩,
  ⟨[30,24,14,6],0x1,0x0,1234⟩,
  ⟨[30,24,15,5],0x1,0x0,1241⟩,
  ⟨[30,25,10,9],0x1,0x0,1275⟩,
  ⟨[30,25,11,8],0x1,0x0,1278⟩,
  ⟨[30,25,12,7],0x1,0x0,1282⟩,
  ⟨[30,25,13,6],0x1,0x0,1288⟩,
  ⟨[30,26,9,9],0x1,0x0,1317⟩,
  ⟨[30,26,10,8],0x1,0x0,1318⟩,
  ⟨[30,26,11,7],0x1,0x0,1321⟩,
  ⟨[31,15,14,14],0x1,0x0,514⟩,
  ⟨[31,15,15,13],0x1,0x0,523⟩,
  ⟨[31,16,14,13],0x1,0x0,556⟩,
  ⟨[31,16,15,12],0x1,0x0,565⟩,
  ⟨[31,16,16,11],0x1,0x0,575⟩,
  ⟨[31,17,13,13],0x1,0x0,603⟩]
def gateData205 : Array RowGate := #[
  ⟨[31,17,14,12],0x1,0x0,610⟩,
  ⟨[31,17,15,11],0x1,0x0,619⟩,
  ⟨[31,17,16,10],0x1,0x0,629⟩,
  ⟨[31,17,17,9],0x1,0x0,640⟩,
  ⟨[31,18,13,12],0x1,0x0,670⟩,
  ⟨[31,18,14,11],0x1,0x0,677⟩,
  ⟨[31,18,15,10],0x1,0x0,686⟩,
  ⟨[31,18,16,9],0x1,0x0,696⟩,
  ⟨[31,18,17,8],0x1,0x0,707⟩,
  ⟨[31,18,18,7],0x1,0x0,719⟩,
  ⟨[31,19,12,12],0x1,0x0,745⟩,
  ⟨[31,19,13,11],0x1,0x0,751⟩,
  ⟨[31,19,14,10],0x1,0x0,758⟩,
  ⟨[31,19,15,9],0x1,0x0,767⟩,
  ⟨[31,19,16,8],0x1,0x0,777⟩,
  ⟨[31,19,17,7],0x1,0x0,788⟩]
def gateData206 : Array RowGate := #[
  ⟨[31,19,18,6],0x1,0x0,800⟩,
  ⟨[31,19,19,5],0x1,0x0,814⟩,
  ⟨[31,20,12,11],0x1,0x0,840⟩,
  ⟨[31,20,13,10],0x1,0x0,846⟩,
  ⟨[31,20,14,9],0x1,0x0,853⟩,
  ⟨[31,20,15,8],0x1,0x0,862⟩,
  ⟨[31,20,16,7],0x1,0x0,872⟩,
  ⟨[31,20,17,6],0x1,0x0,883⟩,
  ⟨[31,20,18,5],0x1,0x0,895⟩,
  ⟨[31,20,19,4],0x1,0x0,907⟩,
  ⟨[31,21,11,11],0x1,0x0,938⟩,
  ⟨[31,21,12,10],0x1,0x0,942⟩,
  ⟨[31,21,13,9],0x1,0x0,948⟩,
  ⟨[31,21,14,8],0x1,0x0,955⟩,
  ⟨[31,21,15,7],0x1,0x0,964⟩,
  ⟨[31,21,16,6],0x1,0x0,974⟩]
def gateData207 : Array RowGate := #[
  ⟨[31,21,17,5],0x1,0x0,985⟩,
  ⟨[31,22,11,10],0x1,0x0,1040⟩,
  ⟨[31,22,12,9],0x1,0x0,1044⟩,
  ⟨[31,22,13,8],0x1,0x0,1050⟩,
  ⟨[31,22,14,7],0x1,0x0,1057⟩,
  ⟨[31,22,15,6],0x1,0x0,1066⟩,
  ⟨[31,22,16,5],0x1,0x0,1076⟩,
  ⟨[31,23,10,10],0x1,0x0,1132⟩,
  ⟨[31,23,11,9],0x1,0x0,1135⟩,
  ⟨[31,23,12,8],0x1,0x0,1139⟩,
  ⟨[31,23,13,7],0x1,0x0,1145⟩,
  ⟨[31,23,14,6],0x1,0x0,1152⟩,
  ⟨[31,23,15,5],0x1,0x0,1161⟩,
  ⟨[31,24,10,9],0x1,0x0,1213⟩,
  ⟨[31,24,11,8],0x1,0x0,1216⟩,
  ⟨[31,24,12,7],0x1,0x0,1220⟩]
def gateData208 : Array RowGate := #[
  ⟨[31,24,13,6],0x1,0x0,1226⟩,
  ⟨[31,25,9,9],0x1,0x0,1273⟩,
  ⟨[31,25,10,8],0x1,0x0,1274⟩,
  ⟨[31,25,11,7],0x1,0x0,1277⟩,
  ⟨[32,14,14,14],0x1,0x0,482⟩,
  ⟨[32,15,14,13],0x1,0x0,513⟩,
  ⟨[32,15,15,12],0x1,0x0,522⟩,
  ⟨[32,16,13,13],0x1,0x0,548⟩,
  ⟨[32,16,14,12],0x1,0x0,555⟩,
  ⟨[32,16,15,11],0x1,0x0,564⟩,
  ⟨[32,16,16,10],0x1,0x0,574⟩,
  ⟨[32,17,13,12],0x1,0x0,602⟩,
  ⟨[32,17,14,11],0x1,0x0,609⟩,
  ⟨[32,17,15,10],0x1,0x0,618⟩,
  ⟨[32,17,16,9],0x1,0x0,628⟩,
  ⟨[32,17,17,8],0x1,0x0,639⟩]
def gateData209 : Array RowGate := #[
  ⟨[32,18,12,12],0x1,0x0,663⟩,
  ⟨[32,18,13,11],0x1,0x0,669⟩,
  ⟨[32,18,14,10],0x1,0x0,676⟩,
  ⟨[32,18,15,9],0x1,0x0,685⟩,
  ⟨[32,18,16,8],0x1,0x0,695⟩,
  ⟨[32,18,17,7],0x1,0x0,706⟩,
  ⟨[32,18,18,6],0x1,0x0,718⟩,
  ⟨[32,19,12,11],0x1,0x0,744⟩,
  ⟨[32,19,13,10],0x1,0x0,750⟩,
  ⟨[32,19,14,9],0x1,0x0,757⟩,
  ⟨[32,19,15,8],0x1,0x0,766⟩,
  ⟨[32,19,16,7],0x1,0x0,776⟩,
  ⟨[32,19,17,6],0x1,0x0,787⟩,
  ⟨[32,19,18,5],0x1,0x0,799⟩,
  ⟨[32,19,19,4],0x1,0x0,813⟩,
  ⟨[32,20,11,11],0x1,0x0,835⟩]
def gateData210 : Array RowGate := #[
  ⟨[32,20,12,10],0x1,0x0,839⟩,
  ⟨[32,20,13,9],0x1,0x0,845⟩,
  ⟨[32,20,14,8],0x1,0x0,852⟩,
  ⟨[32,20,15,7],0x1,0x0,861⟩,
  ⟨[32,20,16,6],0x1,0x0,871⟩,
  ⟨[32,20,17,5],0x1,0x0,882⟩,
  ⟨[32,21,11,10],0x1,0x0,937⟩,
  ⟨[32,21,12,9],0x1,0x0,941⟩,
  ⟨[32,21,13,8],0x1,0x0,947⟩,
  ⟨[32,21,14,7],0x1,0x0,954⟩,
  ⟨[32,21,15,6],0x1,0x0,963⟩,
  ⟨[32,21,16,5],0x1,0x0,973⟩,
  ⟨[32,22,10,10],0x1,0x0,1036⟩,
  ⟨[32,22,11,9],0x1,0x0,1039⟩,
  ⟨[32,22,12,8],0x1,0x0,1043⟩,
  ⟨[32,22,13,7],0x1,0x0,1049⟩]
def gateData211 : Array RowGate := #[
  ⟨[32,22,14,6],0x1,0x0,1056⟩,
  ⟨[32,22,15,5],0x1,0x0,1065⟩,
  ⟨[32,23,10,9],0x1,0x0,1131⟩,
  ⟨[32,23,11,8],0x1,0x0,1134⟩,
  ⟨[32,23,12,7],0x1,0x0,1138⟩,
  ⟨[32,23,13,6],0x1,0x0,1144⟩,
  ⟨[32,24,9,9],0x1,0x0,1211⟩,
  ⟨[32,24,10,8],0x1,0x0,1212⟩,
  ⟨[32,24,11,7],0x1,0x0,1215⟩,
  ⟨[33,14,14,13],0x1,0x0,481⟩,
  ⟨[33,15,13,13],0x1,0x0,505⟩,
  ⟨[33,15,14,12],0x1,0x0,512⟩,
  ⟨[33,15,15,11],0x1,0x0,521⟩,
  ⟨[33,16,13,12],0x1,0x0,547⟩,
  ⟨[33,16,14,11],0x1,0x0,554⟩,
  ⟨[33,16,15,10],0x1,0x0,563⟩]
def gateData212 : Array RowGate := #[
  ⟨[33,16,16,9],0x1,0x0,573⟩,
  ⟨[33,17,12,12],0x1,0x0,595⟩,
  ⟨[33,17,13,11],0x1,0x0,601⟩,
  ⟨[33,17,14,10],0x1,0x0,608⟩,
  ⟨[33,17,15,9],0x1,0x0,617⟩,
  ⟨[33,17,16,8],0x1,0x0,627⟩,
  ⟨[33,17,17,7],0x1,0x0,638⟩,
  ⟨[33,18,12,11],0x1,0x0,662⟩,
  ⟨[33,18,13,10],0x1,0x0,668⟩,
  ⟨[33,18,14,9],0x1,0x0,675⟩,
  ⟨[33,18,15,8],0x1,0x0,684⟩,
  ⟨[33,18,16,7],0x1,0x0,694⟩,
  ⟨[33,18,17,6],0x1,0x0,705⟩,
  ⟨[33,18,18,5],0x1,0x0,717⟩,
  ⟨[33,19,11,11],0x1,0x0,739⟩,
  ⟨[33,19,12,10],0x1,0x0,743⟩]
def gateData213 : Array RowGate := #[
  ⟨[33,19,13,9],0x1,0x0,749⟩,
  ⟨[33,19,14,8],0x1,0x0,756⟩,
  ⟨[33,19,15,7],0x1,0x0,765⟩,
  ⟨[33,19,16,6],0x1,0x0,775⟩,
  ⟨[33,19,17,5],0x1,0x0,786⟩,
  ⟨[33,20,11,10],0x1,0x0,834⟩,
  ⟨[33,20,12,9],0x1,0x0,838⟩,
  ⟨[33,20,13,8],0x1,0x0,844⟩,
  ⟨[33,20,14,7],0x1,0x0,851⟩,
  ⟨[33,20,15,6],0x1,0x0,860⟩,
  ⟨[33,20,16,5],0x1,0x0,870⟩,
  ⟨[33,21,10,10],0x1,0x0,933⟩,
  ⟨[33,21,11,9],0x1,0x0,936⟩,
  ⟨[33,21,12,8],0x1,0x0,940⟩,
  ⟨[33,21,13,7],0x1,0x0,946⟩,
  ⟨[33,21,14,6],0x1,0x0,953⟩]
def gateData214 : Array RowGate := #[
  ⟨[33,21,15,5],0x1,0x0,962⟩,
  ⟨[33,22,10,9],0x1,0x0,1035⟩,
  ⟨[33,22,11,8],0x1,0x0,1038⟩,
  ⟨[33,22,12,7],0x1,0x0,1042⟩,
  ⟨[33,22,13,6],0x1,0x0,1048⟩,
  ⟨[33,23,9,9],0x1,0x0,1129⟩,
  ⟨[33,23,10,8],0x1,0x0,1130⟩,
  ⟨[33,23,11,7],0x1,0x0,1133⟩,
  ⟨[34,14,13,13],0x1,0x0,473⟩,
  ⟨[34,14,14,12],0x1,0x0,480⟩,
  ⟨[34,15,13,12],0x1,0x0,504⟩,
  ⟨[34,15,14,11],0x1,0x0,511⟩,
  ⟨[34,15,15,10],0x1,0x0,520⟩,
  ⟨[34,16,12,12],0x1,0x0,540⟩,
  ⟨[34,16,13,11],0x1,0x0,546⟩,
  ⟨[34,16,14,10],0x1,0x0,553⟩]
def gateData215 : Array RowGate := #[
  ⟨[34,16,15,9],0x1,0x0,562⟩,
  ⟨[34,16,16,8],0x1,0x0,572⟩,
  ⟨[34,17,12,11],0x1,0x0,594⟩,
  ⟨[34,17,13,10],0x1,0x0,600⟩,
  ⟨[34,17,14,9],0x1,0x0,607⟩,
  ⟨[34,17,15,8],0x1,0x0,616⟩,
  ⟨[34,17,16,7],0x1,0x0,626⟩,
  ⟨[34,17,17,6],0x1,0x0,637⟩,
  ⟨[34,18,11,11],0x1,0x0,657⟩,
  ⟨[34,18,12,10],0x1,0x0,661⟩,
  ⟨[34,18,13,9],0x1,0x0,667⟩,
  ⟨[34,18,14,8],0x1,0x0,674⟩,
  ⟨[34,18,15,7],0x1,0x0,683⟩,
  ⟨[34,18,16,6],0x1,0x0,693⟩,
  ⟨[34,18,17,5],0x1,0x0,704⟩,
  ⟨[34,19,11,10],0x1,0x0,738⟩]
def gateData216 : Array RowGate := #[
  ⟨[34,19,12,9],0x1,0x0,742⟩,
  ⟨[34,19,13,8],0x1,0x0,748⟩,
  ⟨[34,19,14,7],0x1,0x0,755⟩,
  ⟨[34,19,15,6],0x1,0x0,764⟩,
  ⟨[34,19,16,5],0x1,0x0,774⟩,
  ⟨[34,20,10,10],0x1,0x0,830⟩,
  ⟨[34,20,11,9],0x1,0x0,833⟩,
  ⟨[34,20,12,8],0x1,0x0,837⟩,
  ⟨[34,20,13,7],0x1,0x0,843⟩,
  ⟨[34,20,14,6],0x1,0x0,850⟩,
  ⟨[34,20,15,5],0x1,0x0,859⟩,
  ⟨[34,21,10,9],0x1,0x0,932⟩,
  ⟨[34,21,11,8],0x1,0x0,935⟩,
  ⟨[34,21,12,7],0x1,0x0,939⟩,
  ⟨[34,21,13,6],0x1,0x0,945⟩,
  ⟨[34,22,9,9],0x1,0x0,1033⟩]
def gateData217 : Array RowGate := #[
  ⟨[34,22,10,8],0x1,0x0,1034⟩,
  ⟨[34,22,11,7],0x1,0x0,1037⟩,
  ⟨[35,13,13,13],0x1,0x0,450⟩,
  ⟨[35,14,13,12],0x1,0x0,472⟩,
  ⟨[35,14,14,11],0x1,0x0,479⟩,
  ⟨[35,15,12,12],0x1,0x0,497⟩,
  ⟨[35,15,13,11],0x1,0x0,503⟩,
  ⟨[35,15,14,10],0x1,0x0,510⟩,
  ⟨[35,15,15,9],0x1,0x0,519⟩,
  ⟨[35,16,12,11],0x1,0x0,539⟩,
  ⟨[35,16,13,10],0x1,0x0,545⟩,
  ⟨[35,16,14,9],0x1,0x0,552⟩,
  ⟨[35,16,15,8],0x1,0x0,561⟩,
  ⟨[35,16,16,7],0x1,0x0,571⟩,
  ⟨[35,17,11,11],0x1,0x0,589⟩,
  ⟨[35,17,12,10],0x1,0x0,593⟩]
def gateData218 : Array RowGate := #[
  ⟨[35,17,13,9],0x1,0x0,599⟩,
  ⟨[35,17,14,8],0x1,0x0,606⟩,
  ⟨[35,17,15,7],0x1,0x0,615⟩,
  ⟨[35,17,16,6],0x1,0x0,625⟩,
  ⟨[35,17,17,5],0x1,0x0,636⟩,
  ⟨[35,18,11,10],0x1,0x0,656⟩,
  ⟨[35,18,12,9],0x1,0x0,660⟩,
  ⟨[35,18,13,8],0x1,0x0,666⟩,
  ⟨[35,18,14,7],0x1,0x0,673⟩,
  ⟨[35,18,15,6],0x1,0x0,682⟩,
  ⟨[35,18,16,5],0x1,0x0,692⟩,
  ⟨[35,19,10,10],0x1,0x0,734⟩,
  ⟨[35,19,11,9],0x1,0x0,737⟩,
  ⟨[35,19,12,8],0x1,0x0,741⟩,
  ⟨[35,19,13,7],0x1,0x0,747⟩,
  ⟨[35,19,14,6],0x1,0x0,754⟩]
def gateData219 : Array RowGate := #[
  ⟨[35,19,15,5],0x1,0x0,763⟩,
  ⟨[35,20,10,9],0x1,0x0,829⟩,
  ⟨[35,20,11,8],0x1,0x0,832⟩,
  ⟨[35,20,12,7],0x1,0x0,836⟩,
  ⟨[35,20,13,6],0x1,0x0,842⟩,
  ⟨[35,21,9,9],0x1,0x0,930⟩,
  ⟨[35,21,10,8],0x1,0x0,931⟩,
  ⟨[35,21,11,7],0x1,0x0,934⟩,
  ⟨[36,13,13,12],0x1,0x0,449⟩,
  ⟨[36,14,12,12],0x1,0x0,465⟩,
  ⟨[36,14,13,11],0x1,0x0,471⟩,
  ⟨[36,14,14,10],0x1,0x0,478⟩,
  ⟨[36,15,12,11],0x1,0x0,496⟩,
  ⟨[36,15,13,10],0x1,0x0,502⟩,
  ⟨[36,15,14,9],0x1,0x0,509⟩,
  ⟨[36,15,15,8],0x1,0x0,518⟩]
def gateData220 : Array RowGate := #[
  ⟨[36,16,11,11],0x1,0x0,534⟩,
  ⟨[36,16,12,10],0x1,0x0,538⟩,
  ⟨[36,16,13,9],0x1,0x0,544⟩,
  ⟨[36,16,14,8],0x1,0x0,551⟩,
  ⟨[36,16,15,7],0x1,0x0,560⟩,
  ⟨[36,16,16,6],0x1,0x0,570⟩,
  ⟨[36,17,11,10],0x1,0x0,588⟩,
  ⟨[36,17,12,9],0x1,0x0,592⟩,
  ⟨[36,17,13,8],0x1,0x0,598⟩,
  ⟨[36,17,14,7],0x1,0x0,605⟩,
  ⟨[36,17,15,6],0x1,0x0,614⟩,
  ⟨[36,17,16,5],0x1,0x0,624⟩,
  ⟨[36,18,10,10],0x1,0x0,652⟩,
  ⟨[36,18,11,9],0x1,0x0,655⟩,
  ⟨[36,18,12,8],0x1,0x0,659⟩,
  ⟨[36,18,13,7],0x1,0x0,665⟩]
def gateData221 : Array RowGate := #[
  ⟨[36,18,14,6],0x1,0x0,672⟩,
  ⟨[36,18,15,5],0x1,0x0,681⟩,
  ⟨[36,19,10,9],0x1,0x0,733⟩,
  ⟨[36,19,11,8],0x1,0x0,736⟩,
  ⟨[36,19,12,7],0x1,0x0,740⟩,
  ⟨[36,19,13,6],0x1,0x0,746⟩,
  ⟨[36,20,9,9],0x1,0x0,827⟩,
  ⟨[36,20,10,8],0x1,0x0,828⟩,
  ⟨[36,20,11,7],0x1,0x0,831⟩,
  ⟨[37,13,12,12],0x1,0x0,442⟩,
  ⟨[37,13,13,11],0x1,0x0,448⟩,
  ⟨[37,14,12,11],0x1,0x0,464⟩,
  ⟨[37,14,13,10],0x1,0x0,470⟩,
  ⟨[37,14,14,9],0x1,0x0,477⟩,
  ⟨[37,15,11,11],0x1,0x0,491⟩,
  ⟨[37,15,12,10],0x1,0x0,495⟩]
def gateData222 : Array RowGate := #[
  ⟨[37,15,13,9],0x1,0x0,501⟩,
  ⟨[37,15,14,8],0x1,0x0,508⟩,
  ⟨[37,15,15,7],0x1,0x0,517⟩,
  ⟨[37,16,11,10],0x1,0x0,533⟩,
  ⟨[37,16,12,9],0x1,0x0,537⟩,
  ⟨[37,16,13,8],0x1,0x0,543⟩,
  ⟨[37,16,14,7],0x1,0x0,550⟩,
  ⟨[37,16,15,6],0x1,0x0,559⟩,
  ⟨[37,16,16,5],0x1,0x0,569⟩,
  ⟨[37,17,10,10],0x1,0x0,584⟩,
  ⟨[37,17,11,9],0x1,0x0,587⟩,
  ⟨[37,17,12,8],0x1,0x0,591⟩,
  ⟨[37,17,13,7],0x1,0x0,597⟩,
  ⟨[37,17,14,6],0x1,0x0,604⟩,
  ⟨[37,17,15,5],0x1,0x0,613⟩,
  ⟨[37,18,10,9],0x1,0x0,651⟩]
def gateData223 : Array RowGate := #[
  ⟨[37,18,11,8],0x1,0x0,654⟩,
  ⟨[37,18,12,7],0x1,0x0,658⟩,
  ⟨[37,18,13,6],0x1,0x0,664⟩,
  ⟨[37,19,9,9],0x1,0x0,731⟩,
  ⟨[37,19,10,8],0x1,0x0,732⟩,
  ⟨[37,19,11,7],0x1,0x0,735⟩,
  ⟨[38,12,12,12],0x1,0x0,427⟩,
  ⟨[38,13,12,11],0x1,0x0,441⟩,
  ⟨[38,13,13,10],0x1,0x0,447⟩,
  ⟨[38,14,11,11],0x1,0x0,459⟩,
  ⟨[38,14,12,10],0x1,0x0,463⟩,
  ⟨[38,14,13,9],0x1,0x0,469⟩,
  ⟨[38,14,14,8],0x1,0x0,476⟩,
  ⟨[38,15,11,10],0x1,0x0,490⟩,
  ⟨[38,15,12,9],0x1,0x0,494⟩,
  ⟨[38,15,13,8],0x1,0x0,500⟩]
def gateData224 : Array RowGate := #[
  ⟨[38,15,14,7],0x1,0x0,507⟩,
  ⟨[38,15,15,6],0x1,0x0,516⟩,
  ⟨[38,16,10,10],0x1,0x0,529⟩,
  ⟨[38,16,11,9],0x1,0x0,532⟩,
  ⟨[38,16,12,8],0x1,0x0,536⟩,
  ⟨[38,16,13,7],0x1,0x0,542⟩,
  ⟨[38,16,14,6],0x1,0x0,549⟩,
  ⟨[38,16,15,5],0x1,0x0,558⟩,
  ⟨[38,17,10,9],0x1,0x0,583⟩,
  ⟨[38,17,11,8],0x1,0x0,586⟩,
  ⟨[38,17,12,7],0x1,0x0,590⟩,
  ⟨[38,17,13,6],0x1,0x0,596⟩,
  ⟨[38,18,9,9],0x1,0x0,649⟩,
  ⟨[38,18,10,8],0x1,0x0,650⟩,
  ⟨[38,18,11,7],0x1,0x0,653⟩,
  ⟨[39,12,12,11],0x1,0x0,426⟩]
def gateData225 : Array RowGate := #[
  ⟨[39,13,11,11],0x1,0x0,436⟩,
  ⟨[39,13,12,10],0x1,0x0,440⟩,
  ⟨[39,13,13,9],0x1,0x0,446⟩,
  ⟨[39,14,11,10],0x1,0x0,458⟩,
  ⟨[39,14,12,9],0x1,0x0,462⟩,
  ⟨[39,14,13,8],0x1,0x0,468⟩,
  ⟨[39,14,14,7],0x1,0x0,475⟩,
  ⟨[39,15,10,10],0x1,0x0,486⟩,
  ⟨[39,15,11,9],0x1,0x0,489⟩,
  ⟨[39,15,12,8],0x1,0x0,493⟩,
  ⟨[39,15,13,7],0x1,0x0,499⟩,
  ⟨[39,15,14,6],0x1,0x0,506⟩,
  ⟨[39,15,15,5],0x1,0x0,515⟩,
  ⟨[39,16,10,9],0x1,0x0,528⟩,
  ⟨[39,16,11,8],0x1,0x0,531⟩,
  ⟨[39,16,12,7],0x1,0x0,535⟩]
def gateData226 : Array RowGate := #[
  ⟨[39,16,13,6],0x1,0x0,541⟩,
  ⟨[39,17,9,9],0x1,0x0,581⟩,
  ⟨[39,17,10,8],0x1,0x0,582⟩,
  ⟨[39,17,11,7],0x1,0x0,585⟩,
  ⟨[40,12,11,11],0x1,0x0,421⟩,
  ⟨[40,12,12,10],0x1,0x0,425⟩,
  ⟨[40,13,11,10],0x1,0x0,435⟩,
  ⟨[40,13,12,9],0x1,0x0,439⟩,
  ⟨[40,13,13,8],0x1,0x0,445⟩,
  ⟨[40,14,10,10],0x1,0x0,454⟩,
  ⟨[40,14,11,9],0x1,0x0,457⟩,
  ⟨[40,14,12,8],0x1,0x0,461⟩,
  ⟨[40,14,13,7],0x1,0x0,467⟩,
  ⟨[40,14,14,6],0x1,0x0,474⟩,
  ⟨[40,15,10,9],0x1,0x0,485⟩,
  ⟨[40,15,11,8],0x1,0x0,488⟩]
def gateData227 : Array RowGate := #[
  ⟨[40,15,12,7],0x1,0x0,492⟩,
  ⟨[40,15,13,6],0x1,0x0,498⟩,
  ⟨[40,16,9,9],0x1,0x0,526⟩,
  ⟨[40,16,10,8],0x1,0x0,527⟩,
  ⟨[40,16,11,7],0x1,0x0,530⟩,
  ⟨[41,11,11,11],0x1,0x0,412⟩,
  ⟨[41,12,11,10],0x1,0x0,420⟩,
  ⟨[41,12,12,9],0x1,0x0,424⟩,
  ⟨[41,13,10,10],0x1,0x0,431⟩,
  ⟨[41,13,11,9],0x1,0x0,434⟩,
  ⟨[41,13,12,8],0x1,0x0,438⟩,
  ⟨[41,13,13,7],0x1,0x0,444⟩,
  ⟨[41,14,10,9],0x1,0x0,453⟩,
  ⟨[41,14,11,8],0x1,0x0,456⟩,
  ⟨[41,14,12,7],0x1,0x0,460⟩,
  ⟨[41,14,13,6],0x1,0x0,466⟩]
def gateData228 : Array RowGate := #[
  ⟨[41,15,9,9],0x1,0x0,483⟩,
  ⟨[41,15,10,8],0x1,0x0,484⟩,
  ⟨[41,15,11,7],0x1,0x0,487⟩,
  ⟨[42,11,11,10],0x1,0x0,411⟩,
  ⟨[42,12,10,10],0x1,0x0,416⟩,
  ⟨[42,12,11,9],0x1,0x0,419⟩,
  ⟨[42,12,12,8],0x1,0x0,423⟩,
  ⟨[42,13,10,9],0x1,0x0,430⟩,
  ⟨[42,13,11,8],0x1,0x0,433⟩,
  ⟨[42,13,12,7],0x1,0x0,437⟩,
  ⟨[42,13,13,6],0x1,0x0,443⟩,
  ⟨[42,14,9,9],0x1,0x0,451⟩,
  ⟨[42,14,10,8],0x1,0x0,452⟩,
  ⟨[42,14,11,7],0x1,0x0,455⟩,
  ⟨[43,11,10,10],0x1,0x0,407⟩,
  ⟨[43,11,11,9],0x1,0x0,410⟩]
def gateData229 : Array RowGate := #[
  ⟨[43,12,10,9],0x1,0x0,415⟩,
  ⟨[43,12,11,8],0x1,0x0,418⟩,
  ⟨[43,12,12,7],0x1,0x0,422⟩,
  ⟨[43,13,9,9],0x1,0x0,428⟩,
  ⟨[43,13,10,8],0x1,0x0,429⟩,
  ⟨[43,13,11,7],0x1,0x0,432⟩,
  ⟨[44,10,10,10],0x1,0x0,403⟩,
  ⟨[44,11,10,9],0x1,0x0,406⟩,
  ⟨[44,11,11,8],0x1,0x0,409⟩,
  ⟨[44,12,9,9],0x1,0x0,413⟩,
  ⟨[44,12,10,8],0x1,0x0,414⟩,
  ⟨[44,12,11,7],0x1,0x0,417⟩,
  ⟨[45,10,10,9],0x1,0x0,402⟩,
  ⟨[45,11,9,9],0x1,0x0,404⟩,
  ⟨[45,11,10,8],0x1,0x0,405⟩,
  ⟨[45,11,11,7],0x1,0x0,408⟩]
def gateData230 : Array RowGate := #[
  ⟨[46,10,9,9],0x1,0x0,400⟩,
  ⟨[46,10,10,8],0x1,0x0,401⟩,
  ⟨[47,9,9,9],0x1,0x0,399⟩,
  ⟨[9,9,9,9,9],0x84,0x2b9580000000000000000000000000000000000000000000000000028140000,1683⟩,
  ⟨[10,9,9,9,9],0x3,0x140000,1683⟩,
  ⟨[10,10,9,9,9],0x3,0x140000,1684⟩,
  ⟨[10,10,10,9,9],0x3,0x140000,1685⟩,
  ⟨[10,10,10,10,8],0x3,0x140000,1686⟩,
  ⟨[10,10,10,10,9],0x3,0x140000,1687⟩,
  ⟨[10,10,10,10,10],0x2,0x0,1688⟩,
  ⟨[11,9,9,9,9],0x3,0x140000,1683⟩,
  ⟨[11,10,9,9,9],0x3,0x140000,1684⟩,
  ⟨[11,10,10,9,9],0x3,0x140000,1685⟩,
  ⟨[11,10,10,10,8],0x3,0x140000,1686⟩,
  ⟨[11,10,10,10,9],0x2,0x0,1687⟩,
  ⟨[11,10,10,10,10],0x2,0x0,1688⟩]
def gateData231 : Array RowGate := #[
  ⟨[11,11,9,9,9],0x3,0x140000,1689⟩,
  ⟨[11,11,10,9,9],0x2,0x0,1690⟩,
  ⟨[11,11,10,10,8],0x2,0x0,1691⟩,
  ⟨[11,11,10,10,9],0x2,0x0,1692⟩,
  ⟨[11,11,10,10,10],0x2,0x0,1693⟩,
  ⟨[11,11,11,9,9],0x2,0x0,1694⟩,
  ⟨[11,11,11,10,8],0x2,0x0,1695⟩,
  ⟨[11,11,11,10,9],0x2,0xa00,1696⟩,
  ⟨[11,11,11,10,10],0x1,0x0,1697⟩,
  ⟨[11,11,11,11,7],0x2,0x0,1698⟩,
  ⟨[11,11,11,11,8],0x2,0x0,1699⟩,
  ⟨[11,11,11,11,9],0x1,0x0,1700⟩,
  ⟨[11,11,11,11,10],0x1,0x0,1701⟩,
  ⟨[11,11,11,11,11],0x1,0x0,1702⟩,
  ⟨[12,9,9,9,9],0x3,0x140000,1683⟩,
  ⟨[12,10,9,9,9],0x3,0x140000,1684⟩]
def gateData232 : Array RowGate := #[
  ⟨[12,10,10,9,9],0x2,0x0,1685⟩,
  ⟨[12,10,10,10,8],0x2,0x0,1686⟩,
  ⟨[12,10,10,10,9],0x1,0x0,1687⟩,
  ⟨[12,10,10,10,10],0x1,0x0,1688⟩,
  ⟨[12,11,9,9,9],0x2,0x0,1689⟩,
  ⟨[12,11,10,9,9],0x1,0x0,1690⟩,
  ⟨[12,11,10,10,8],0x1,0x0,1691⟩,
  ⟨[12,11,10,10,9],0x1,0x0,1692⟩,
  ⟨[12,11,10,10,10],0x1,0x0,1693⟩,
  ⟨[12,11,11,9,9],0x1,0x0,1694⟩,
  ⟨[12,11,11,10,8],0x1,0x0,1695⟩,
  ⟨[12,11,11,10,9],0x1,0x0,1696⟩,
  ⟨[12,11,11,10,10],0x1,0x0,1697⟩,
  ⟨[12,11,11,11,7],0x1,0x0,1698⟩,
  ⟨[12,11,11,11,8],0x1,0x0,1699⟩,
  ⟨[12,11,11,11,9],0x1,0x0,1700⟩]
def gateData233 : Array RowGate := #[
  ⟨[12,11,11,11,10],0x1,0x0,1701⟩,
  ⟨[12,11,11,11,11],0x1,0x0,1702⟩,
  ⟨[12,12,9,9,9],0x1,0x0,1703⟩,
  ⟨[12,12,10,9,9],0x1,0x0,1704⟩,
  ⟨[12,12,10,10,8],0x1,0x0,1705⟩,
  ⟨[12,12,10,10,9],0x1,0x0,1706⟩,
  ⟨[12,12,10,10,10],0x1,0x0,1707⟩,
  ⟨[12,12,11,9,9],0x1,0x0,1708⟩,
  ⟨[12,12,11,10,8],0x1,0x0,1709⟩,
  ⟨[12,12,11,10,9],0x1,0x0,1710⟩,
  ⟨[12,12,11,10,10],0x1,0x0,1711⟩,
  ⟨[12,12,11,11,7],0x1,0x0,1712⟩,
  ⟨[12,12,11,11,8],0x1,0x0,1713⟩,
  ⟨[12,12,11,11,9],0x1,0x0,1714⟩,
  ⟨[12,12,11,11,10],0x1,0x0,1715⟩,
  ⟨[12,12,11,11,11],0x1,0x0,1716⟩]
def gateData234 : Array RowGate := #[
  ⟨[12,12,12,9,9],0x1,0x0,1717⟩,
  ⟨[12,12,12,10,8],0x1,0x0,1718⟩,
  ⟨[12,12,12,10,9],0x1,0x0,1719⟩,
  ⟨[12,12,12,10,10],0x1,0x0,1720⟩,
  ⟨[12,12,12,11,7],0x1,0x0,1721⟩,
  ⟨[12,12,12,11,8],0x1,0x0,1722⟩,
  ⟨[12,12,12,11,9],0x1,0x0,1723⟩,
  ⟨[12,12,12,11,10],0x1,0x0,1724⟩,
  ⟨[12,12,12,11,11],0x1,0x0,1725⟩,
  ⟨[12,12,12,12,7],0x1,0x0,1726⟩,
  ⟨[12,12,12,12,8],0x1,0x0,1727⟩,
  ⟨[12,12,12,12,9],0x1,0x0,1728⟩,
  ⟨[12,12,12,12,10],0x1,0x0,1729⟩,
  ⟨[12,12,12,12,11],0x1,0x0,1730⟩,
  ⟨[12,12,12,12,12],0x1,0x0,1731⟩,
  ⟨[13,9,9,9,9],0x1,0x0,1683⟩]
def gateData235 : Array RowGate := #[
  ⟨[13,10,9,9,9],0x1,0x0,1684⟩,
  ⟨[13,10,10,9,9],0x1,0x0,1685⟩,
  ⟨[13,10,10,10,8],0x1,0x0,1686⟩,
  ⟨[13,10,10,10,9],0x1,0x0,1687⟩,
  ⟨[13,10,10,10,10],0x1,0x0,1688⟩,
  ⟨[13,11,9,9,9],0x1,0x0,1689⟩,
  ⟨[13,11,10,9,9],0x1,0x0,1690⟩,
  ⟨[13,11,10,10,8],0x1,0x0,1691⟩,
  ⟨[13,11,10,10,9],0x1,0x0,1692⟩,
  ⟨[13,11,10,10,10],0x1,0x0,1693⟩,
  ⟨[13,11,11,9,9],0x1,0x0,1694⟩,
  ⟨[13,11,11,10,8],0x1,0x0,1695⟩,
  ⟨[13,11,11,10,9],0x1,0x0,1696⟩,
  ⟨[13,11,11,10,10],0x1,0x0,1697⟩,
  ⟨[13,11,11,11,7],0x1,0x0,1698⟩,
  ⟨[13,11,11,11,8],0x1,0x0,1699⟩]
def gateData236 : Array RowGate := #[
  ⟨[13,11,11,11,9],0x1,0x0,1700⟩,
  ⟨[13,11,11,11,10],0x1,0x0,1701⟩,
  ⟨[13,11,11,11,11],0x1,0x0,1702⟩,
  ⟨[13,12,9,9,9],0x1,0x0,1703⟩,
  ⟨[13,12,10,9,9],0x1,0x0,1704⟩,
  ⟨[13,12,10,10,8],0x1,0x0,1705⟩,
  ⟨[13,12,10,10,9],0x1,0x0,1706⟩,
  ⟨[13,12,10,10,10],0x1,0x0,1707⟩,
  ⟨[13,12,11,9,9],0x1,0x0,1708⟩,
  ⟨[13,12,11,10,8],0x1,0x0,1709⟩,
  ⟨[13,12,11,10,9],0x1,0x0,1710⟩,
  ⟨[13,12,11,10,10],0x1,0x0,1711⟩,
  ⟨[13,12,11,11,7],0x1,0x0,1712⟩,
  ⟨[13,12,11,11,8],0x1,0x0,1713⟩,
  ⟨[13,12,11,11,9],0x1,0x0,1714⟩,
  ⟨[13,12,11,11,10],0x1,0x0,1715⟩]
def gateData237 : Array RowGate := #[
  ⟨[13,12,11,11,11],0x1,0x0,1716⟩,
  ⟨[13,12,12,9,9],0x1,0x0,1717⟩,
  ⟨[13,12,12,10,8],0x1,0x0,1718⟩,
  ⟨[13,12,12,10,9],0x1,0x0,1719⟩,
  ⟨[13,12,12,10,10],0x1,0x0,1720⟩,
  ⟨[13,12,12,11,7],0x1,0x0,1721⟩,
  ⟨[13,12,12,11,8],0x1,0x0,1722⟩,
  ⟨[13,12,12,11,9],0x1,0x0,1723⟩,
  ⟨[13,12,12,11,10],0x1,0x0,1724⟩,
  ⟨[13,12,12,11,11],0x1,0x0,1725⟩,
  ⟨[13,12,12,12,7],0x1,0x0,1726⟩,
  ⟨[13,12,12,12,8],0x1,0x0,1727⟩,
  ⟨[13,12,12,12,9],0x1,0x0,1728⟩,
  ⟨[13,12,12,12,10],0x1,0x0,1729⟩,
  ⟨[13,12,12,12,11],0x1,0x0,1730⟩,
  ⟨[13,12,12,12,12],0x1,0x0,1731⟩]
def gateData238 : Array RowGate := #[
  ⟨[13,13,9,9,9],0x1,0x0,1732⟩,
  ⟨[13,13,10,9,9],0x1,0x0,1733⟩,
  ⟨[13,13,10,10,8],0x1,0x0,1734⟩,
  ⟨[13,13,10,10,9],0x1,0x0,1735⟩,
  ⟨[13,13,10,10,10],0x1,0x0,1736⟩,
  ⟨[13,13,11,9,9],0x1,0x0,1737⟩,
  ⟨[13,13,11,10,8],0x1,0x0,1738⟩,
  ⟨[13,13,11,10,9],0x1,0x0,1739⟩,
  ⟨[13,13,11,10,10],0x1,0x0,1740⟩,
  ⟨[13,13,11,11,7],0x1,0x0,1741⟩,
  ⟨[13,13,11,11,8],0x1,0x0,1742⟩,
  ⟨[13,13,11,11,9],0x1,0x0,1743⟩,
  ⟨[13,13,11,11,10],0x1,0x0,1744⟩,
  ⟨[13,13,11,11,11],0x1,0x0,1745⟩,
  ⟨[13,13,12,9,9],0x1,0x0,1746⟩,
  ⟨[13,13,12,10,8],0x1,0x0,1747⟩]
def gateData239 : Array RowGate := #[
  ⟨[13,13,12,10,9],0x1,0x0,1748⟩,
  ⟨[13,13,12,10,10],0x1,0x0,1749⟩,
  ⟨[13,13,12,11,7],0x1,0x0,1750⟩,
  ⟨[13,13,12,11,8],0x1,0x0,1751⟩,
  ⟨[13,13,12,11,9],0x1,0x0,1752⟩,
  ⟨[13,13,12,11,10],0x1,0x0,1753⟩,
  ⟨[13,13,12,11,11],0x1,0x0,1754⟩,
  ⟨[13,13,12,12,7],0x1,0x0,1755⟩,
  ⟨[13,13,12,12,8],0x1,0x0,1756⟩,
  ⟨[13,13,12,12,9],0x1,0x0,1757⟩,
  ⟨[13,13,12,12,10],0x1,0x0,1758⟩,
  ⟨[13,13,12,12,11],0x1,0x0,1759⟩,
  ⟨[13,13,13,9,9],0x1,0x0,1761⟩,
  ⟨[13,13,13,10,8],0x1,0x0,1762⟩,
  ⟨[13,13,13,10,9],0x1,0x0,1763⟩,
  ⟨[13,13,13,10,10],0x1,0x0,1764⟩]
def gateData240 : Array RowGate := #[
  ⟨[13,13,13,11,7],0x1,0x0,1765⟩,
  ⟨[13,13,13,11,8],0x1,0x0,1766⟩,
  ⟨[13,13,13,11,9],0x1,0x0,1767⟩,
  ⟨[13,13,13,11,10],0x1,0x0,1768⟩,
  ⟨[13,13,13,11,11],0x1,0x0,1769⟩,
  ⟨[13,13,13,12,7],0x1,0x0,1770⟩,
  ⟨[13,13,13,12,8],0x1,0x0,1771⟩,
  ⟨[13,13,13,12,9],0x1,0x0,1772⟩,
  ⟨[13,13,13,12,10],0x1,0x0,1773⟩,
  ⟨[13,13,13,13,6],0x1,0x0,1776⟩,
  ⟨[13,13,13,13,7],0x1,0x0,1777⟩,
  ⟨[13,13,13,13,8],0x1,0x0,1778⟩,
  ⟨[13,13,13,13,9],0x1,0x0,1779⟩,
  ⟨[14,9,9,9,9],0x1,0x0,1683⟩,
  ⟨[14,10,9,9,9],0x1,0x0,1684⟩,
  ⟨[14,10,10,9,9],0x1,0x0,1685⟩]
def gateData241 : Array RowGate := #[
  ⟨[14,10,10,10,8],0x1,0x0,1686⟩,
  ⟨[14,10,10,10,9],0x1,0x0,1687⟩,
  ⟨[14,10,10,10,10],0x1,0x0,1688⟩,
  ⟨[14,11,9,9,9],0x1,0x0,1689⟩,
  ⟨[14,11,10,9,9],0x1,0x0,1690⟩,
  ⟨[14,11,10,10,8],0x1,0x0,1691⟩,
  ⟨[14,11,10,10,9],0x1,0x0,1692⟩,
  ⟨[14,11,10,10,10],0x1,0x0,1693⟩,
  ⟨[14,11,11,9,9],0x1,0x0,1694⟩,
  ⟨[14,11,11,10,8],0x1,0x0,1695⟩,
  ⟨[14,11,11,10,9],0x1,0x0,1696⟩,
  ⟨[14,11,11,10,10],0x1,0x0,1697⟩,
  ⟨[14,11,11,11,7],0x1,0x0,1698⟩,
  ⟨[14,11,11,11,8],0x1,0x0,1699⟩,
  ⟨[14,11,11,11,9],0x1,0x0,1700⟩,
  ⟨[14,11,11,11,10],0x1,0x0,1701⟩]
def gateData242 : Array RowGate := #[
  ⟨[14,11,11,11,11],0x1,0x0,1702⟩,
  ⟨[14,12,9,9,9],0x1,0x0,1703⟩,
  ⟨[14,12,10,9,9],0x1,0x0,1704⟩,
  ⟨[14,12,10,10,8],0x1,0x0,1705⟩,
  ⟨[14,12,10,10,9],0x1,0x0,1706⟩,
  ⟨[14,12,10,10,10],0x1,0x0,1707⟩,
  ⟨[14,12,11,9,9],0x1,0x0,1708⟩,
  ⟨[14,12,11,10,8],0x1,0x0,1709⟩,
  ⟨[14,12,11,10,9],0x1,0x0,1710⟩,
  ⟨[14,12,11,10,10],0x1,0x0,1711⟩,
  ⟨[14,12,11,11,7],0x1,0x0,1712⟩,
  ⟨[14,12,11,11,8],0x1,0x0,1713⟩,
  ⟨[14,12,11,11,9],0x1,0x0,1714⟩,
  ⟨[14,12,11,11,10],0x1,0x0,1715⟩,
  ⟨[14,12,11,11,11],0x1,0x0,1716⟩,
  ⟨[14,12,12,9,9],0x1,0x0,1717⟩]
def gateData243 : Array RowGate := #[
  ⟨[14,12,12,10,8],0x1,0x0,1718⟩,
  ⟨[14,12,12,10,9],0x1,0x0,1719⟩,
  ⟨[14,12,12,10,10],0x1,0x0,1720⟩,
  ⟨[14,12,12,11,7],0x1,0x0,1721⟩,
  ⟨[14,12,12,11,8],0x1,0x0,1722⟩,
  ⟨[14,12,12,11,9],0x1,0x0,1723⟩,
  ⟨[14,12,12,11,10],0x1,0x0,1724⟩,
  ⟨[14,12,12,11,11],0x1,0x0,1725⟩,
  ⟨[14,12,12,12,7],0x1,0x0,1726⟩,
  ⟨[14,12,12,12,8],0x1,0x0,1727⟩,
  ⟨[14,12,12,12,9],0x1,0x0,1728⟩,
  ⟨[14,12,12,12,10],0x1,0x0,1729⟩,
  ⟨[14,13,9,9,9],0x1,0x0,1732⟩,
  ⟨[14,13,10,9,9],0x1,0x0,1733⟩,
  ⟨[14,13,10,10,8],0x1,0x0,1734⟩,
  ⟨[14,13,10,10,9],0x1,0x0,1735⟩]
def gateData244 : Array RowGate := #[
  ⟨[14,13,10,10,10],0x1,0x0,1736⟩,
  ⟨[14,13,11,9,9],0x1,0x0,1737⟩,
  ⟨[14,13,11,10,8],0x1,0x0,1738⟩,
  ⟨[14,13,11,10,9],0x1,0x0,1739⟩,
  ⟨[14,13,11,10,10],0x1,0x0,1740⟩,
  ⟨[14,13,11,11,7],0x1,0x0,1741⟩,
  ⟨[14,13,11,11,8],0x1,0x0,1742⟩,
  ⟨[14,13,11,11,9],0x1,0x0,1743⟩,
  ⟨[14,13,11,11,10],0x1,0x0,1744⟩,
  ⟨[14,13,11,11,11],0x1,0x0,1745⟩,
  ⟨[14,13,12,9,9],0x1,0x0,1746⟩,
  ⟨[14,13,12,10,8],0x1,0x0,1747⟩,
  ⟨[14,13,12,10,9],0x1,0x0,1748⟩,
  ⟨[14,13,12,10,10],0x1,0x0,1749⟩,
  ⟨[14,13,12,11,7],0x1,0x0,1750⟩,
  ⟨[14,13,12,11,8],0x1,0x0,1751⟩]
def gateData245 : Array RowGate := #[
  ⟨[14,13,12,11,9],0x1,0x0,1752⟩,
  ⟨[14,13,12,11,10],0x1,0x0,1753⟩,
  ⟨[14,13,12,12,7],0x1,0x0,1755⟩,
  ⟨[14,13,12,12,8],0x1,0x0,1756⟩,
  ⟨[14,13,12,12,9],0x1,0x0,1757⟩,
  ⟨[14,13,13,9,9],0x1,0x0,1761⟩,
  ⟨[14,13,13,10,8],0x1,0x0,1762⟩,
  ⟨[14,13,13,10,9],0x1,0x0,1763⟩,
  ⟨[14,13,13,10,10],0x1,0x0,1764⟩,
  ⟨[14,13,13,11,7],0x1,0x0,1765⟩,
  ⟨[14,13,13,11,8],0x1,0x0,1766⟩,
  ⟨[14,13,13,11,9],0x1,0x0,1767⟩,
  ⟨[14,13,13,12,7],0x1,0x0,1770⟩,
  ⟨[14,13,13,12,8],0x1,0x0,1771⟩,
  ⟨[14,13,13,13,6],0x1,0x0,1776⟩,
  ⟨[14,13,13,13,7],0x1,0x0,1777⟩]
def gateData246 : Array RowGate := #[
  ⟨[14,14,9,9,9],0x1,0x0,1784⟩,
  ⟨[14,14,10,9,9],0x1,0x0,1785⟩,
  ⟨[14,14,10,10,8],0x1,0x0,1786⟩,
  ⟨[14,14,10,10,9],0x1,0x0,1787⟩,
  ⟨[14,14,10,10,10],0x1,0x0,1788⟩,
  ⟨[14,14,11,9,9],0x1,0x0,1789⟩,
  ⟨[14,14,11,10,8],0x1,0x0,1790⟩,
  ⟨[14,14,11,10,9],0x1,0x0,1791⟩,
  ⟨[14,14,11,10,10],0x1,0x0,1792⟩,
  ⟨[14,14,11,11,7],0x1,0x0,1793⟩,
  ⟨[14,14,11,11,8],0x1,0x0,1794⟩,
  ⟨[14,14,11,11,9],0x1,0x0,1795⟩,
  ⟨[14,14,11,11,10],0x1,0x0,1796⟩,
  ⟨[14,14,12,9,9],0x1,0x0,1798⟩,
  ⟨[14,14,12,10,8],0x1,0x0,1799⟩,
  ⟨[14,14,12,10,9],0x1,0x0,1800⟩]
def gateData247 : Array RowGate := #[
  ⟨[14,14,12,10,10],0x1,0x0,1801⟩,
  ⟨[14,14,12,11,7],0x1,0x0,1802⟩,
  ⟨[14,14,12,11,8],0x1,0x0,1803⟩,
  ⟨[14,14,12,11,9],0x1,0x0,1804⟩,
  ⟨[14,14,12,12,7],0x1,0x0,1807⟩,
  ⟨[14,14,12,12,8],0x1,0x0,1808⟩,
  ⟨[14,14,13,9,9],0x1,0x0,1813⟩,
  ⟨[14,14,13,10,8],0x1,0x0,1814⟩,
  ⟨[14,14,13,10,9],0x1,0x0,1815⟩,
  ⟨[14,14,13,11,7],0x1,0x0,1817⟩,
  ⟨[14,14,13,11,8],0x1,0x0,1818⟩,
  ⟨[14,14,13,12,7],0x1,0x0,1822⟩,
  ⟨[14,14,13,13,6],0x1,0x0,1828⟩,
  ⟨[14,14,14,9,9],0x1,0x0,1836⟩,
  ⟨[14,14,14,10,8],0x1,0x0,1837⟩,
  ⟨[14,14,14,11,7],0x1,0x0,1840⟩]
def gateData248 : Array RowGate := #[
  ⟨[15,9,9,9,9],0x1,0x0,1683⟩,
  ⟨[15,10,9,9,9],0x1,0x0,1684⟩,
  ⟨[15,10,10,9,9],0x1,0x0,1685⟩,
  ⟨[15,10,10,10,8],0x1,0x0,1686⟩,
  ⟨[15,10,10,10,9],0x1,0x0,1687⟩,
  ⟨[15,10,10,10,10],0x1,0x0,1688⟩,
  ⟨[15,11,9,9,9],0x1,0x0,1689⟩,
  ⟨[15,11,10,9,9],0x1,0x0,1690⟩,
  ⟨[15,11,10,10,8],0x1,0x0,1691⟩,
  ⟨[15,11,10,10,9],0x1,0x0,1692⟩,
  ⟨[15,11,10,10,10],0x1,0x0,1693⟩,
  ⟨[15,11,11,9,9],0x1,0x0,1694⟩,
  ⟨[15,11,11,10,8],0x1,0x0,1695⟩,
  ⟨[15,11,11,10,9],0x1,0x0,1696⟩,
  ⟨[15,11,11,10,10],0x1,0x0,1697⟩,
  ⟨[15,11,11,11,7],0x1,0x0,1698⟩]
def gateData249 : Array RowGate := #[
  ⟨[15,11,11,11,8],0x1,0x0,1699⟩,
  ⟨[15,11,11,11,9],0x1,0x0,1700⟩,
  ⟨[15,11,11,11,10],0x1,0x0,1701⟩,
  ⟨[15,11,11,11,11],0x1,0x0,1702⟩,
  ⟨[15,12,9,9,9],0x1,0x0,1703⟩,
  ⟨[15,12,10,9,9],0x1,0x0,1704⟩,
  ⟨[15,12,10,10,8],0x1,0x0,1705⟩,
  ⟨[15,12,10,10,9],0x1,0x0,1706⟩,
  ⟨[15,12,10,10,10],0x1,0x0,1707⟩,
  ⟨[15,12,11,9,9],0x1,0x0,1708⟩,
  ⟨[15,12,11,10,8],0x1,0x0,1709⟩,
  ⟨[15,12,11,10,9],0x1,0x0,1710⟩,
  ⟨[15,12,11,10,10],0x1,0x0,1711⟩,
  ⟨[15,12,11,11,7],0x1,0x0,1712⟩,
  ⟨[15,12,11,11,8],0x1,0x0,1713⟩,
  ⟨[15,12,11,11,9],0x1,0x0,1714⟩]
def gateData250 : Array RowGate := #[
  ⟨[15,12,11,11,10],0x1,0x0,1715⟩,
  ⟨[15,12,12,9,9],0x1,0x0,1717⟩,
  ⟨[15,12,12,10,8],0x1,0x0,1718⟩,
  ⟨[15,12,12,10,9],0x1,0x0,1719⟩,
  ⟨[15,12,12,10,10],0x1,0x0,1720⟩,
  ⟨[15,12,12,11,7],0x1,0x0,1721⟩,
  ⟨[15,12,12,11,8],0x1,0x0,1722⟩,
  ⟨[15,12,12,11,9],0x1,0x0,1723⟩,
  ⟨[15,12,12,12,7],0x1,0x0,1726⟩,
  ⟨[15,12,12,12,8],0x1,0x0,1727⟩,
  ⟨[15,13,9,9,9],0x1,0x0,1732⟩,
  ⟨[15,13,10,9,9],0x1,0x0,1733⟩,
  ⟨[15,13,10,10,8],0x1,0x0,1734⟩,
  ⟨[15,13,10,10,9],0x1,0x0,1735⟩,
  ⟨[15,13,10,10,10],0x1,0x0,1736⟩,
  ⟨[15,13,11,9,9],0x1,0x0,1737⟩]
def gateData251 : Array RowGate := #[
  ⟨[15,13,11,10,8],0x1,0x0,1738⟩,
  ⟨[15,13,11,10,9],0x1,0x0,1739⟩,
  ⟨[15,13,11,10,10],0x1,0x0,1740⟩,
  ⟨[15,13,11,11,7],0x1,0x0,1741⟩,
  ⟨[15,13,11,11,8],0x1,0x0,1742⟩,
  ⟨[15,13,11,11,9],0x1,0x0,1743⟩,
  ⟨[15,13,12,9,9],0x1,0x0,1746⟩,
  ⟨[15,13,12,10,8],0x1,0x0,1747⟩,
  ⟨[15,13,12,10,9],0x1,0x0,1748⟩,
  ⟨[15,13,12,11,7],0x1,0x0,1750⟩,
  ⟨[15,13,12,11,8],0x1,0x0,1751⟩,
  ⟨[15,13,12,12,7],0x1,0x0,1755⟩,
  ⟨[15,13,13,9,9],0x1,0x0,1761⟩,
  ⟨[15,13,13,10,8],0x1,0x0,1762⟩,
  ⟨[15,13,13,11,7],0x1,0x0,1765⟩,
  ⟨[15,14,9,9,9],0x1,0x0,1784⟩]
def gateData252 : Array RowGate := #[
  ⟨[15,14,10,9,9],0x1,0x0,1785⟩,
  ⟨[15,14,10,10,8],0x1,0x0,1786⟩,
  ⟨[15,14,10,10,9],0x1,0x0,1787⟩,
  ⟨[15,14,10,10,10],0x1,0x0,1788⟩,
  ⟨[15,14,11,9,9],0x1,0x0,1789⟩,
  ⟨[15,14,11,10,8],0x1,0x0,1790⟩,
  ⟨[15,14,11,10,9],0x1,0x0,1791⟩,
  ⟨[15,14,11,11,7],0x1,0x0,1793⟩,
  ⟨[15,14,11,11,8],0x1,0x0,1794⟩,
  ⟨[15,14,12,9,9],0x1,0x0,1798⟩,
  ⟨[15,14,12,10,8],0x1,0x0,1799⟩,
  ⟨[15,14,12,11,7],0x1,0x0,1802⟩,
  ⟨[15,15,9,9,9],0x1,0x0,1868⟩,
  ⟨[15,15,10,9,9],0x1,0x0,1869⟩,
  ⟨[15,15,10,10,8],0x1,0x0,1870⟩,
  ⟨[15,15,10,10,9],0x1,0x0,1871⟩]
def gateData253 : Array RowGate := #[
  ⟨[15,15,11,9,9],0x1,0x0,1873⟩,
  ⟨[15,15,11,10,8],0x1,0x0,1874⟩,
  ⟨[15,15,11,11,7],0x1,0x0,1877⟩,
  ⟨[15,15,15,15,14],0x1,0x0,1993⟩,
  ⟨[16,9,9,9,9],0x1,0x0,1683⟩,
  ⟨[16,10,9,9,9],0x1,0x0,1684⟩,
  ⟨[16,10,10,9,9],0x1,0x0,1685⟩,
  ⟨[16,10,10,10,8],0x1,0x0,1686⟩,
  ⟨[16,10,10,10,9],0x1,0x0,1687⟩,
  ⟨[16,10,10,10,10],0x1,0x0,1688⟩,
  ⟨[16,11,9,9,9],0x1,0x0,1689⟩,
  ⟨[16,11,10,9,9],0x1,0x0,1690⟩,
  ⟨[16,11,10,10,8],0x1,0x0,1691⟩,
  ⟨[16,11,10,10,9],0x1,0x0,1692⟩,
  ⟨[16,11,10,10,10],0x1,0x0,1693⟩,
  ⟨[16,11,11,9,9],0x1,0x0,1694⟩]
def gateData254 : Array RowGate := #[
  ⟨[16,11,11,10,8],0x1,0x0,1695⟩,
  ⟨[16,11,11,10,9],0x1,0x0,1696⟩,
  ⟨[16,11,11,10,10],0x1,0x0,1697⟩,
  ⟨[16,11,11,11,7],0x1,0x0,1698⟩,
  ⟨[16,11,11,11,8],0x1,0x0,1699⟩,
  ⟨[16,11,11,11,9],0x1,0x0,1700⟩,
  ⟨[16,12,9,9,9],0x1,0x0,1703⟩,
  ⟨[16,12,10,9,9],0x1,0x0,1704⟩,
  ⟨[16,12,10,10,8],0x1,0x0,1705⟩,
  ⟨[16,12,10,10,9],0x1,0x0,1706⟩,
  ⟨[16,12,10,10,10],0x1,0x0,1707⟩,
  ⟨[16,12,11,9,9],0x1,0x0,1708⟩,
  ⟨[16,12,11,10,8],0x1,0x0,1709⟩,
  ⟨[16,12,11,10,9],0x1,0x0,1710⟩,
  ⟨[16,12,11,11,7],0x1,0x0,1712⟩,
  ⟨[16,12,11,11,8],0x1,0x0,1713⟩]
def gateData255 : Array RowGate := #[
  ⟨[16,12,12,9,9],0x1,0x0,1717⟩,
  ⟨[16,12,12,10,8],0x1,0x0,1718⟩,
  ⟨[16,12,12,11,7],0x1,0x0,1721⟩,
  ⟨[16,13,9,9,9],0x1,0x0,1732⟩,
  ⟨[16,13,10,9,9],0x1,0x0,1733⟩,
  ⟨[16,13,10,10,8],0x1,0x0,1734⟩,
  ⟨[16,13,10,10,9],0x1,0x0,1735⟩,
  ⟨[16,13,11,9,9],0x1,0x0,1737⟩,
  ⟨[16,13,11,10,8],0x1,0x0,1738⟩,
  ⟨[16,13,11,11,7],0x1,0x0,1741⟩,
  ⟨[16,14,9,9,9],0x1,0x0,1784⟩,
  ⟨[16,14,10,9,9],0x1,0x0,1785⟩,
  ⟨[16,14,10,10,8],0x1,0x0,1786⟩,
  ⟨[16,15,9,9,9],0x1,0x0,1868⟩,
  ⟨[16,15,15,14,14],0x1,0x0,1983⟩,
  ⟨[16,15,15,15,13],0x1,0x0,1992⟩]
def gateData256 : Array RowGate := #[
  ⟨[16,16,14,14,14],0x1,0x0,2077⟩,
  ⟨[16,16,15,14,13],0x1,0x0,2108⟩,
  ⟨[16,16,15,15,12],0x1,0x0,2116⟩,
  ⟨[16,16,16,13,13],0x1,0x0,2139⟩,
  ⟨[16,16,16,14,12],0x1,0x0,2146⟩,
  ⟨[16,16,16,15,11],0x1,0x0,2153⟩,
  ⟨[16,16,16,16,10],0x1,0x0,2159⟩,
  ⟨[17,9,9,9,9],0x1,0x0,1683⟩,
  ⟨[17,10,9,9,9],0x1,0x0,1684⟩,
  ⟨[17,10,10,9,9],0x1,0x0,1685⟩,
  ⟨[17,10,10,10,8],0x1,0x0,1686⟩,
  ⟨[17,10,10,10,9],0x1,0x0,1687⟩,
  ⟨[17,10,10,10,10],0x1,0x0,1688⟩,
  ⟨[17,11,9,9,9],0x1,0x0,1689⟩,
  ⟨[17,11,10,9,9],0x1,0x0,1690⟩,
  ⟨[17,11,10,10,8],0x1,0x0,1691⟩]
def gateData257 : Array RowGate := #[
  ⟨[17,11,10,10,9],0x1,0x0,1692⟩,
  ⟨[17,11,11,9,9],0x1,0x0,1694⟩,
  ⟨[17,11,11,10,8],0x1,0x0,1695⟩,
  ⟨[17,11,11,11,7],0x1,0x0,1698⟩,
  ⟨[17,12,9,9,9],0x1,0x0,1703⟩,
  ⟨[17,12,10,9,9],0x1,0x0,1704⟩,
  ⟨[17,12,10,10,8],0x1,0x0,1705⟩,
  ⟨[17,13,9,9,9],0x1,0x0,1732⟩,
  ⟨[17,15,14,14,14],0x1,0x0,1951⟩,
  ⟨[17,15,15,14,13],0x1,0x0,1982⟩,
  ⟨[17,15,15,15,12],0x1,0x0,1991⟩,
  ⟨[17,16,14,14,13],0x1,0x0,2076⟩,
  ⟨[17,16,15,13,13],0x1,0x0,2100⟩,
  ⟨[17,16,15,14,12],0x1,0x0,2107⟩,
  ⟨[17,16,15,15,11],0x1,0x0,2115⟩,
  ⟨[17,16,16,13,12],0x1,0x0,2138⟩]
def gateData258 : Array RowGate := #[
  ⟨[17,16,16,14,11],0x1,0x0,2145⟩,
  ⟨[17,16,16,15,10],0x1,0x0,2152⟩,
  ⟨[17,16,16,16,9],0x1,0x0,2158⟩,
  ⟨[17,17,14,13,13],0x1,0x0,2234⟩,
  ⟨[17,17,14,14,12],0x1,0x0,2241⟩,
  ⟨[17,17,15,13,12],0x1,0x0,2263⟩,
  ⟨[17,17,15,14,11],0x1,0x0,2269⟩,
  ⟨[17,17,15,15,10],0x1,0x0,2275⟩,
  ⟨[17,17,16,12,12],0x1,0x0,2290⟩,
  ⟨[17,17,16,13,11],0x1,0x0,2296⟩,
  ⟨[17,17,16,14,10],0x1,0x0,2301⟩,
  ⟨[17,17,16,15,9],0x1,0x0,2306⟩,
  ⟨[17,17,16,16,8],0x1,0x0,2310⟩,
  ⟨[17,17,17,12,11],0x1,0x0,2324⟩,
  ⟨[17,17,17,13,10],0x1,0x0,2329⟩,
  ⟨[17,17,17,14,9],0x1,0x0,2333⟩]
def gateData259 : Array RowGate := #[
  ⟨[17,17,17,15,8],0x1,0x0,2337⟩,
  ⟨[17,17,17,16,7],0x1,0x0,2340⟩,
  ⟨[17,17,17,17,6],0x1,0x0,2342⟩,
  ⟨[18,9,9,9,9],0x1,0x0,1683⟩,
  ⟨[18,10,9,9,9],0x1,0x0,1684⟩,
  ⟨[18,10,10,9,9],0x1,0x0,1685⟩,
  ⟨[18,10,10,10,8],0x1,0x0,1686⟩,
  ⟨[18,11,9,9,9],0x1,0x0,1689⟩,
  ⟨[18,14,14,14,14],0x1,0x0,1867⟩,
  ⟨[18,15,14,14,13],0x1,0x0,1950⟩,
  ⟨[18,15,15,13,13],0x1,0x0,1974⟩,
  ⟨[18,15,15,14,12],0x1,0x0,1981⟩,
  ⟨[18,15,15,15,11],0x1,0x0,1990⟩,
  ⟨[18,16,14,13,13],0x1,0x0,2068⟩,
  ⟨[18,16,14,14,12],0x1,0x0,2075⟩,
  ⟨[18,16,15,13,12],0x1,0x0,2099⟩]
def gateData260 : Array RowGate := #[
  ⟨[18,16,15,14,11],0x1,0x0,2106⟩,
  ⟨[18,16,15,15,10],0x1,0x0,2114⟩,
  ⟨[18,16,16,12,12],0x1,0x0,2131⟩,
  ⟨[18,16,16,13,11],0x1,0x0,2137⟩,
  ⟨[18,16,16,14,10],0x1,0x0,2144⟩,
  ⟨[18,16,16,15,9],0x1,0x0,2151⟩,
  ⟨[18,16,16,16,8],0x1,0x0,2157⟩,
  ⟨[18,17,13,13,13],0x1,0x0,2211⟩,
  ⟨[18,17,14,13,12],0x1,0x0,2233⟩,
  ⟨[18,17,14,14,11],0x1,0x0,2240⟩,
  ⟨[18,17,15,12,12],0x1,0x0,2256⟩,
  ⟨[18,17,15,13,11],0x1,0x0,2262⟩,
  ⟨[18,17,15,14,10],0x1,0x0,2268⟩,
  ⟨[18,17,15,15,9],0x1,0x0,2274⟩,
  ⟨[18,17,16,12,11],0x1,0x0,2289⟩,
  ⟨[18,17,16,13,10],0x1,0x0,2295⟩]
def gateData261 : Array RowGate := #[
  ⟨[18,17,16,14,9],0x1,0x0,2300⟩,
  ⟨[18,17,16,15,8],0x1,0x0,2305⟩,
  ⟨[18,17,16,16,7],0x1,0x0,2309⟩,
  ⟨[18,17,17,11,11],0x1,0x0,2319⟩,
  ⟨[18,17,17,12,10],0x1,0x0,2323⟩,
  ⟨[18,17,17,13,9],0x1,0x0,2328⟩,
  ⟨[18,17,17,14,8],0x1,0x0,2332⟩,
  ⟨[18,17,17,15,7],0x1,0x0,2336⟩,
  ⟨[18,17,17,16,6],0x1,0x0,2339⟩,
  ⟨[18,17,17,17,5],0x1,0x0,2341⟩,
  ⟨[18,18,13,13,12],0x1,0x0,2393⟩,
  ⟨[18,18,14,12,12],0x1,0x0,2408⟩,
  ⟨[18,18,14,13,11],0x1,0x0,2414⟩,
  ⟨[18,18,14,14,10],0x1,0x0,2419⟩,
  ⟨[18,18,15,12,11],0x1,0x0,2433⟩,
  ⟨[18,18,15,13,10],0x1,0x0,2438⟩]
def gateData262 : Array RowGate := #[
  ⟨[18,18,15,14,9],0x1,0x0,2442⟩,
  ⟨[18,18,15,15,8],0x1,0x0,2446⟩,
  ⟨[18,18,16,11,11],0x1,0x0,2455⟩,
  ⟨[18,18,16,12,10],0x1,0x0,2459⟩,
  ⟨[18,18,16,13,9],0x1,0x0,2463⟩,
  ⟨[18,18,16,14,8],0x1,0x0,2466⟩,
  ⟨[18,18,16,15,7],0x1,0x0,2469⟩,
  ⟨[18,18,16,16,6],0x1,0x0,2471⟩,
  ⟨[18,18,17,11,10],0x1,0x0,2479⟩,
  ⟨[18,18,17,12,9],0x1,0x0,2482⟩,
  ⟨[18,18,17,13,8],0x1,0x0,2485⟩,
  ⟨[18,18,17,14,7],0x1,0x0,2487⟩,
  ⟨[18,18,17,15,6],0x1,0x0,2489⟩,
  ⟨[18,18,17,16,5],0x1,0x0,2490⟩,
  ⟨[18,18,18,10,10],0x1,0x0,2494⟩,
  ⟨[18,18,18,11,9],0x1,0x0,2497⟩]
def gateData263 : Array RowGate := #[
  ⟨[18,18,18,12,8],0x1,0x0,2499⟩,
  ⟨[18,18,18,13,7],0x1,0x0,2501⟩,
  ⟨[18,18,18,14,6],0x1,0x0,2502⟩,
  ⟨[18,18,18,15,5],0x1,0x0,2503⟩,
  ⟨[19,9,9,9,9],0x1,0x0,1683⟩,
  ⟨[19,14,14,14,13],0x1,0x0,1866⟩,
  ⟨[19,15,14,13,13],0x1,0x0,1942⟩,
  ⟨[19,15,14,14,12],0x1,0x0,1949⟩,
  ⟨[19,15,15,13,12],0x1,0x0,1973⟩,
  ⟨[19,15,15,14,11],0x1,0x0,1980⟩,
  ⟨[19,15,15,15,10],0x1,0x0,1989⟩,
  ⟨[19,16,13,13,13],0x1,0x0,2045⟩,
  ⟨[19,16,14,13,12],0x1,0x0,2067⟩,
  ⟨[19,16,14,14,11],0x1,0x0,2074⟩,
  ⟨[19,16,15,12,12],0x1,0x0,2092⟩,
  ⟨[19,16,15,13,11],0x1,0x0,2098⟩]
def gateData264 : Array RowGate := #[
  ⟨[19,16,15,14,10],0x1,0x0,2105⟩,
  ⟨[19,16,15,15,9],0x1,0x0,2113⟩,
  ⟨[19,16,16,12,11],0x1,0x0,2130⟩,
  ⟨[19,16,16,13,10],0x1,0x0,2136⟩,
  ⟨[19,16,16,14,9],0x1,0x0,2143⟩,
  ⟨[19,16,16,15,8],0x1,0x0,2150⟩,
  ⟨[19,16,16,16,7],0x1,0x0,2156⟩,
  ⟨[19,17,13,13,12],0x1,0x0,2210⟩,
  ⟨[19,17,14,12,12],0x1,0x0,2226⟩,
  ⟨[19,17,14,13,11],0x1,0x0,2232⟩,
  ⟨[19,17,14,14,10],0x1,0x0,2239⟩,
  ⟨[19,17,15,12,11],0x1,0x0,2255⟩,
  ⟨[19,17,15,13,10],0x1,0x0,2261⟩,
  ⟨[19,17,15,14,9],0x1,0x0,2267⟩,
  ⟨[19,17,15,15,8],0x1,0x0,2273⟩,
  ⟨[19,17,16,11,11],0x1,0x0,2284⟩]
def gateData265 : Array RowGate := #[
  ⟨[19,17,16,12,10],0x1,0x0,2288⟩,
  ⟨[19,17,16,13,9],0x1,0x0,2294⟩,
  ⟨[19,17,16,14,8],0x1,0x0,2299⟩,
  ⟨[19,17,16,15,7],0x1,0x0,2304⟩,
  ⟨[19,17,16,16,6],0x1,0x0,2308⟩,
  ⟨[19,17,17,11,10],0x1,0x0,2318⟩,
  ⟨[19,17,17,12,9],0x1,0x0,2322⟩,
  ⟨[19,17,17,13,8],0x1,0x0,2327⟩,
  ⟨[19,17,17,14,7],0x1,0x0,2331⟩,
  ⟨[19,17,17,15,6],0x1,0x0,2335⟩,
  ⟨[19,17,17,16,5],0x1,0x0,2338⟩,
  ⟨[19,18,13,12,12],0x1,0x0,2386⟩,
  ⟨[19,18,13,13,11],0x1,0x0,2392⟩,
  ⟨[19,18,14,12,11],0x1,0x0,2407⟩,
  ⟨[19,18,14,13,10],0x1,0x0,2413⟩,
  ⟨[19,18,14,14,9],0x1,0x0,2418⟩]
def gateData266 : Array RowGate := #[
  ⟨[19,18,15,11,11],0x1,0x0,2428⟩,
  ⟨[19,18,15,12,10],0x1,0x0,2432⟩,
  ⟨[19,18,15,13,9],0x1,0x0,2437⟩,
  ⟨[19,18,15,14,8],0x1,0x0,2441⟩,
  ⟨[19,18,15,15,7],0x1,0x0,2445⟩,
  ⟨[19,18,16,11,10],0x1,0x0,2454⟩,
  ⟨[19,18,16,12,9],0x1,0x0,2458⟩,
  ⟨[19,18,16,13,8],0x1,0x0,2462⟩,
  ⟨[19,18,16,14,7],0x1,0x0,2465⟩,
  ⟨[19,18,16,15,6],0x1,0x0,2468⟩,
  ⟨[19,18,16,16,5],0x1,0x0,2470⟩,
  ⟨[19,18,17,10,10],0x1,0x0,2475⟩,
  ⟨[19,18,17,11,9],0x1,0x0,2478⟩,
  ⟨[19,18,17,12,8],0x1,0x0,2481⟩,
  ⟨[19,18,17,13,7],0x1,0x0,2484⟩,
  ⟨[19,18,17,14,6],0x1,0x0,2486⟩]
def gateData267 : Array RowGate := #[
  ⟨[19,18,17,15,5],0x1,0x0,2488⟩,
  ⟨[19,18,18,10,9],0x1,0x0,2493⟩,
  ⟨[19,18,18,11,8],0x1,0x0,2496⟩,
  ⟨[19,18,18,12,7],0x1,0x0,2498⟩,
  ⟨[19,18,18,13,6],0x1,0x0,2500⟩,
  ⟨[19,19,12,12,12],0x1,0x0,2532⟩,
  ⟨[19,19,13,12,11],0x1,0x0,2546⟩,
  ⟨[19,19,13,13,10],0x1,0x0,2551⟩,
  ⟨[19,19,14,11,11],0x1,0x0,2560⟩,
  ⟨[19,19,14,12,10],0x1,0x0,2564⟩,
  ⟨[19,19,14,13,9],0x1,0x0,2568⟩,
  ⟨[19,19,14,14,8],0x1,0x0,2571⟩,
  ⟨[19,19,15,11,10],0x1,0x0,2579⟩,
  ⟨[19,19,15,12,9],0x1,0x0,2582⟩,
  ⟨[19,19,15,13,8],0x1,0x0,2585⟩,
  ⟨[19,19,15,14,7],0x1,0x0,2587⟩]
def gateData268 : Array RowGate := #[
  ⟨[19,19,15,15,6],0x1,0x0,2589⟩,
  ⟨[19,19,16,10,10],0x1,0x0,2593⟩,
  ⟨[19,19,16,11,9],0x1,0x0,2596⟩,
  ⟨[19,19,16,12,8],0x1,0x0,2598⟩,
  ⟨[19,19,16,13,7],0x1,0x0,2600⟩,
  ⟨[19,19,16,14,6],0x1,0x0,2601⟩,
  ⟨[19,19,16,15,5],0x1,0x0,2602⟩,
  ⟨[19,19,17,10,9],0x1,0x0,2605⟩,
  ⟨[19,19,17,11,8],0x1,0x0,2607⟩,
  ⟨[19,19,17,12,7],0x1,0x0,2608⟩,
  ⟨[19,19,17,13,6],0x1,0x0,2609⟩,
  ⟨[19,19,18,9,9],0x1,0x0,2610⟩,
  ⟨[19,19,18,10,8],0x1,0x0,2611⟩,
  ⟨[19,19,18,11,7],0x1,0x0,2612⟩,
  ⟨[20,14,14,13,13],0x1,0x0,1858⟩,
  ⟨[20,14,14,14,12],0x1,0x0,1865⟩]
def gateData269 : Array RowGate := #[
  ⟨[20,15,13,13,13],0x1,0x0,1919⟩,
  ⟨[20,15,14,13,12],0x1,0x0,1941⟩,
  ⟨[20,15,14,14,11],0x1,0x0,1948⟩,
  ⟨[20,15,15,12,12],0x1,0x0,1966⟩,
  ⟨[20,15,15,13,11],0x1,0x0,1972⟩,
  ⟨[20,15,15,14,10],0x1,0x0,1979⟩,
  ⟨[20,15,15,15,9],0x1,0x0,1988⟩,
  ⟨[20,16,13,13,12],0x1,0x0,2044⟩,
  ⟨[20,16,14,12,12],0x1,0x0,2060⟩,
  ⟨[20,16,14,13,11],0x1,0x0,2066⟩,
  ⟨[20,16,14,14,10],0x1,0x0,2073⟩,
  ⟨[20,16,15,12,11],0x1,0x0,2091⟩,
  ⟨[20,16,15,13,10],0x1,0x0,2097⟩,
  ⟨[20,16,15,14,9],0x1,0x0,2104⟩,
  ⟨[20,16,15,15,8],0x1,0x0,2112⟩,
  ⟨[20,16,16,11,11],0x1,0x0,2125⟩]
def gateData270 : Array RowGate := #[
  ⟨[20,16,16,12,10],0x1,0x0,2129⟩,
  ⟨[20,16,16,13,9],0x1,0x0,2135⟩,
  ⟨[20,16,16,14,8],0x1,0x0,2142⟩,
  ⟨[20,16,16,15,7],0x1,0x0,2149⟩,
  ⟨[20,16,16,16,6],0x1,0x0,2155⟩,
  ⟨[20,17,13,12,12],0x1,0x0,2203⟩,
  ⟨[20,17,13,13,11],0x1,0x0,2209⟩,
  ⟨[20,17,14,12,11],0x1,0x0,2225⟩,
  ⟨[20,17,14,13,10],0x1,0x0,2231⟩,
  ⟨[20,17,14,14,9],0x1,0x0,2238⟩,
  ⟨[20,17,15,11,11],0x1,0x0,2250⟩,
  ⟨[20,17,15,12,10],0x1,0x0,2254⟩,
  ⟨[20,17,15,13,9],0x1,0x0,2260⟩,
  ⟨[20,17,15,14,8],0x1,0x0,2266⟩,
  ⟨[20,17,15,15,7],0x1,0x0,2272⟩,
  ⟨[20,17,16,11,10],0x1,0x0,2283⟩]
def gateData271 : Array RowGate := #[
  ⟨[20,17,16,12,9],0x1,0x0,2287⟩,
  ⟨[20,17,16,13,8],0x1,0x0,2293⟩,
  ⟨[20,17,16,14,7],0x1,0x0,2298⟩,
  ⟨[20,17,16,15,6],0x1,0x0,2303⟩,
  ⟨[20,17,16,16,5],0x1,0x0,2307⟩,
  ⟨[20,17,17,10,10],0x1,0x0,2314⟩,
  ⟨[20,17,17,11,9],0x1,0x0,2317⟩,
  ⟨[20,17,17,12,8],0x1,0x0,2321⟩,
  ⟨[20,17,17,13,7],0x1,0x0,2326⟩,
  ⟨[20,17,17,14,6],0x1,0x0,2330⟩,
  ⟨[20,17,17,15,5],0x1,0x0,2334⟩,
  ⟨[20,18,12,12,12],0x1,0x0,2371⟩,
  ⟨[20,18,13,12,11],0x1,0x0,2385⟩,
  ⟨[20,18,13,13,10],0x1,0x0,2391⟩,
  ⟨[20,18,14,11,11],0x1,0x0,2402⟩,
  ⟨[20,18,14,12,10],0x1,0x0,2406⟩]
def gateData272 : Array RowGate := #[
  ⟨[20,18,14,13,9],0x1,0x0,2412⟩,
  ⟨[20,18,14,14,8],0x1,0x0,2417⟩,
  ⟨[20,18,15,11,10],0x1,0x0,2427⟩,
  ⟨[20,18,15,12,9],0x1,0x0,2431⟩,
  ⟨[20,18,15,13,8],0x1,0x0,2436⟩,
  ⟨[20,18,15,14,7],0x1,0x0,2440⟩,
  ⟨[20,18,15,15,6],0x1,0x0,2444⟩,
  ⟨[20,18,16,10,10],0x1,0x0,2450⟩,
  ⟨[20,18,16,11,9],0x1,0x0,2453⟩,
  ⟨[20,18,16,12,8],0x1,0x0,2457⟩,
  ⟨[20,18,16,13,7],0x1,0x0,2461⟩,
  ⟨[20,18,16,14,6],0x1,0x0,2464⟩,
  ⟨[20,18,16,15,5],0x1,0x0,2467⟩,
  ⟨[20,18,17,10,9],0x1,0x0,2474⟩,
  ⟨[20,18,17,11,8],0x1,0x0,2477⟩,
  ⟨[20,18,17,12,7],0x1,0x0,2480⟩]
def gateData273 : Array RowGate := #[
  ⟨[20,18,17,13,6],0x1,0x0,2483⟩,
  ⟨[20,18,18,9,9],0x1,0x0,2491⟩,
  ⟨[20,18,18,10,8],0x1,0x0,2492⟩,
  ⟨[20,18,18,11,7],0x1,0x0,2495⟩,
  ⟨[20,19,12,12,11],0x1,0x0,2531⟩,
  ⟨[20,19,13,11,11],0x1,0x0,2541⟩,
  ⟨[20,19,13,12,10],0x1,0x0,2545⟩,
  ⟨[20,19,13,13,9],0x1,0x0,2550⟩,
  ⟨[20,19,14,11,10],0x1,0x0,2559⟩,
  ⟨[20,19,14,12,9],0x1,0x0,2563⟩,
  ⟨[20,19,14,13,8],0x1,0x0,2567⟩,
  ⟨[20,19,14,14,7],0x1,0x0,2570⟩,
  ⟨[20,19,15,10,10],0x1,0x0,2575⟩,
  ⟨[20,19,15,11,9],0x1,0x0,2578⟩,
  ⟨[20,19,15,12,8],0x1,0x0,2581⟩,
  ⟨[20,19,15,13,7],0x1,0x0,2584⟩]
def gateData274 : Array RowGate := #[
  ⟨[20,19,15,14,6],0x1,0x0,2586⟩,
  ⟨[20,19,15,15,5],0x1,0x0,2588⟩,
  ⟨[20,19,16,10,9],0x1,0x0,2592⟩,
  ⟨[20,19,16,11,8],0x1,0x0,2595⟩,
  ⟨[20,19,16,12,7],0x1,0x0,2597⟩,
  ⟨[20,19,16,13,6],0x1,0x0,2599⟩,
  ⟨[20,19,17,9,9],0x1,0x0,2603⟩,
  ⟨[20,19,17,10,8],0x1,0x0,2604⟩,
  ⟨[20,19,17,11,7],0x1,0x0,2606⟩,
  ⟨[20,20,12,11,11],0x1,0x0,2637⟩,
  ⟨[20,20,12,12,10],0x1,0x0,2641⟩,
  ⟨[20,20,13,11,10],0x1,0x0,2649⟩,
  ⟨[20,20,13,12,9],0x1,0x0,2652⟩,
  ⟨[20,20,13,13,8],0x1,0x0,2655⟩,
  ⟨[20,20,14,10,10],0x1,0x0,2659⟩,
  ⟨[20,20,14,11,9],0x1,0x0,2662⟩]
def gateData275 : Array RowGate := #[
  ⟨[20,20,14,12,8],0x1,0x0,2664⟩,
  ⟨[20,20,14,13,7],0x1,0x0,2666⟩,
  ⟨[20,20,14,14,6],0x1,0x0,2667⟩,
  ⟨[20,20,15,10,9],0x1,0x0,2670⟩,
  ⟨[20,20,15,11,8],0x1,0x0,2672⟩,
  ⟨[20,20,15,12,7],0x1,0x0,2673⟩,
  ⟨[20,20,15,13,6],0x1,0x0,2674⟩,
  ⟨[20,20,16,9,9],0x1,0x0,2675⟩,
  ⟨[20,20,16,10,8],0x1,0x0,2676⟩,
  ⟨[20,20,16,11,7],0x1,0x0,2677⟩,
  ⟨[21,14,13,13,13],0x1,0x0,1835⟩,
  ⟨[21,14,14,13,12],0x1,0x0,1857⟩,
  ⟨[21,14,14,14,11],0x1,0x0,1864⟩,
  ⟨[21,15,13,13,12],0x1,0x0,1918⟩,
  ⟨[21,15,14,12,12],0x1,0x0,1934⟩,
  ⟨[21,15,14,13,11],0x1,0x0,1940⟩]
def gateData276 : Array RowGate := #[
  ⟨[21,15,14,14,10],0x1,0x0,1947⟩,
  ⟨[21,15,15,12,11],0x1,0x0,1965⟩,
  ⟨[21,15,15,13,10],0x1,0x0,1971⟩,
  ⟨[21,15,15,14,9],0x1,0x0,1978⟩,
  ⟨[21,15,15,15,8],0x1,0x0,1987⟩,
  ⟨[21,16,13,12,12],0x1,0x0,2037⟩,
  ⟨[21,16,13,13,11],0x1,0x0,2043⟩,
  ⟨[21,16,14,12,11],0x1,0x0,2059⟩,
  ⟨[21,16,14,13,10],0x1,0x0,2065⟩,
  ⟨[21,16,14,14,9],0x1,0x0,2072⟩,
  ⟨[21,16,15,11,11],0x1,0x0,2086⟩,
  ⟨[21,16,15,12,10],0x1,0x0,2090⟩,
  ⟨[21,16,15,13,9],0x1,0x0,2096⟩,
  ⟨[21,16,15,14,8],0x1,0x0,2103⟩,
  ⟨[21,16,15,15,7],0x1,0x0,2111⟩,
  ⟨[21,16,16,11,10],0x1,0x0,2124⟩]
def gateData277 : Array RowGate := #[
  ⟨[21,16,16,12,9],0x1,0x0,2128⟩,
  ⟨[21,16,16,13,8],0x1,0x0,2134⟩,
  ⟨[21,16,16,14,7],0x1,0x0,2141⟩,
  ⟨[21,16,16,15,6],0x1,0x0,2148⟩,
  ⟨[21,16,16,16,5],0x1,0x0,2154⟩,
  ⟨[21,17,12,12,12],0x1,0x0,2188⟩,
  ⟨[21,17,13,12,11],0x1,0x0,2202⟩,
  ⟨[21,17,13,13,10],0x1,0x0,2208⟩,
  ⟨[21,17,14,11,11],0x1,0x0,2220⟩,
  ⟨[21,17,14,12,10],0x1,0x0,2224⟩,
  ⟨[21,17,14,13,9],0x1,0x0,2230⟩,
  ⟨[21,17,14,14,8],0x1,0x0,2237⟩,
  ⟨[21,17,15,11,10],0x1,0x0,2249⟩,
  ⟨[21,17,15,12,9],0x1,0x0,2253⟩,
  ⟨[21,17,15,13,8],0x1,0x0,2259⟩,
  ⟨[21,17,15,14,7],0x1,0x0,2265⟩]
def gateData278 : Array RowGate := #[
  ⟨[21,17,15,15,6],0x1,0x0,2271⟩,
  ⟨[21,17,16,10,10],0x1,0x0,2279⟩,
  ⟨[21,17,16,11,9],0x1,0x0,2282⟩,
  ⟨[21,17,16,12,8],0x1,0x0,2286⟩,
  ⟨[21,17,16,13,7],0x1,0x0,2292⟩,
  ⟨[21,17,16,14,6],0x1,0x0,2297⟩,
  ⟨[21,17,16,15,5],0x1,0x0,2302⟩,
  ⟨[21,17,17,10,9],0x1,0x0,2313⟩,
  ⟨[21,17,17,11,8],0x1,0x0,2316⟩,
  ⟨[21,17,17,12,7],0x1,0x0,2320⟩,
  ⟨[21,17,17,13,6],0x1,0x0,2325⟩,
  ⟨[21,18,12,12,11],0x1,0x0,2370⟩,
  ⟨[21,18,13,11,11],0x1,0x0,2380⟩,
  ⟨[21,18,13,12,10],0x1,0x0,2384⟩,
  ⟨[21,18,13,13,9],0x1,0x0,2390⟩,
  ⟨[21,18,14,11,10],0x1,0x0,2401⟩]
def gateData279 : Array RowGate := #[
  ⟨[21,18,14,12,9],0x1,0x0,2405⟩,
  ⟨[21,18,14,13,8],0x1,0x0,2411⟩,
  ⟨[21,18,14,14,7],0x1,0x0,2416⟩,
  ⟨[21,18,15,10,10],0x1,0x0,2423⟩,
  ⟨[21,18,15,11,9],0x1,0x0,2426⟩,
  ⟨[21,18,15,12,8],0x1,0x0,2430⟩,
  ⟨[21,18,15,13,7],0x1,0x0,2435⟩,
  ⟨[21,18,15,14,6],0x1,0x0,2439⟩,
  ⟨[21,18,15,15,5],0x1,0x0,2443⟩,
  ⟨[21,18,16,10,9],0x1,0x0,2449⟩,
  ⟨[21,18,16,11,8],0x1,0x0,2452⟩,
  ⟨[21,18,16,12,7],0x1,0x0,2456⟩,
  ⟨[21,18,16,13,6],0x1,0x0,2460⟩,
  ⟨[21,18,17,9,9],0x1,0x0,2472⟩,
  ⟨[21,18,17,10,8],0x1,0x0,2473⟩,
  ⟨[21,18,17,11,7],0x1,0x0,2476⟩]
def gateData280 : Array RowGate := #[
  ⟨[21,19,12,11,11],0x1,0x0,2526⟩,
  ⟨[21,19,12,12,10],0x1,0x0,2530⟩,
  ⟨[21,19,13,11,10],0x1,0x0,2540⟩,
  ⟨[21,19,13,12,9],0x1,0x0,2544⟩,
  ⟨[21,19,13,13,8],0x1,0x0,2549⟩,
  ⟨[21,19,14,10,10],0x1,0x0,2555⟩,
  ⟨[21,19,14,11,9],0x1,0x0,2558⟩,
  ⟨[21,19,14,12,8],0x1,0x0,2562⟩,
  ⟨[21,19,14,13,7],0x1,0x0,2566⟩,
  ⟨[21,19,14,14,6],0x1,0x0,2569⟩,
  ⟨[21,19,15,10,9],0x1,0x0,2574⟩,
  ⟨[21,19,15,11,8],0x1,0x0,2577⟩,
  ⟨[21,19,15,12,7],0x1,0x0,2580⟩,
  ⟨[21,19,15,13,6],0x1,0x0,2583⟩,
  ⟨[21,19,16,9,9],0x1,0x0,2590⟩,
  ⟨[21,19,16,10,8],0x1,0x0,2591⟩]
def gateData281 : Array RowGate := #[
  ⟨[21,19,16,11,7],0x1,0x0,2594⟩,
  ⟨[21,20,11,11,11],0x1,0x0,2628⟩,
  ⟨[21,20,12,11,10],0x1,0x0,2636⟩,
  ⟨[21,20,12,12,9],0x1,0x0,2640⟩,
  ⟨[21,20,13,10,10],0x1,0x0,2645⟩,
  ⟨[21,20,13,11,9],0x1,0x0,2648⟩,
  ⟨[21,20,13,12,8],0x1,0x0,2651⟩,
  ⟨[21,20,13,13,7],0x1,0x0,2654⟩,
  ⟨[21,20,14,10,9],0x1,0x0,2658⟩,
  ⟨[21,20,14,11,8],0x1,0x0,2661⟩,
  ⟨[21,20,14,12,7],0x1,0x0,2663⟩,
  ⟨[21,20,14,13,6],0x1,0x0,2665⟩,
  ⟨[21,20,15,9,9],0x1,0x0,2668⟩,
  ⟨[21,20,15,10,8],0x1,0x0,2669⟩,
  ⟨[21,20,15,11,7],0x1,0x0,2671⟩,
  ⟨[21,21,11,11,10],0x1,0x0,2697⟩]
def gateData282 : Array RowGate := #[
  ⟨[21,21,12,10,10],0x1,0x0,2701⟩,
  ⟨[21,21,12,11,9],0x1,0x0,2704⟩,
  ⟨[21,21,12,12,8],0x1,0x0,2706⟩,
  ⟨[21,21,13,10,9],0x1,0x0,2709⟩,
  ⟨[21,21,13,11,8],0x1,0x0,2711⟩,
  ⟨[21,21,13,12,7],0x1,0x0,2712⟩,
  ⟨[21,21,13,13,6],0x1,0x0,2713⟩,
  ⟨[21,21,14,9,9],0x1,0x0,2714⟩,
  ⟨[21,21,14,10,8],0x1,0x0,2715⟩,
  ⟨[21,21,14,11,7],0x1,0x0,2716⟩,
  ⟨[22,13,13,13,13],0x1,0x0,1783⟩,
  ⟨[22,14,13,13,12],0x1,0x0,1834⟩,
  ⟨[22,14,14,12,12],0x1,0x0,1850⟩,
  ⟨[22,14,14,13,11],0x1,0x0,1856⟩,
  ⟨[22,14,14,14,10],0x1,0x0,1863⟩,
  ⟨[22,15,13,12,12],0x1,0x0,1911⟩]
def gateData283 : Array RowGate := #[
  ⟨[22,15,13,13,11],0x1,0x0,1917⟩,
  ⟨[22,15,14,12,11],0x1,0x0,1933⟩,
  ⟨[22,15,14,13,10],0x1,0x0,1939⟩,
  ⟨[22,15,14,14,9],0x1,0x0,1946⟩,
  ⟨[22,15,15,11,11],0x1,0x0,1960⟩,
  ⟨[22,15,15,12,10],0x1,0x0,1964⟩,
  ⟨[22,15,15,13,9],0x1,0x0,1970⟩,
  ⟨[22,15,15,14,8],0x1,0x0,1977⟩,
  ⟨[22,15,15,15,7],0x1,0x0,1986⟩,
  ⟨[22,16,12,12,12],0x1,0x0,2022⟩,
  ⟨[22,16,13,12,11],0x1,0x0,2036⟩,
  ⟨[22,16,13,13,10],0x1,0x0,2042⟩,
  ⟨[22,16,14,11,11],0x1,0x0,2054⟩,
  ⟨[22,16,14,12,10],0x1,0x0,2058⟩,
  ⟨[22,16,14,13,9],0x1,0x0,2064⟩,
  ⟨[22,16,14,14,8],0x1,0x0,2071⟩]
def gateData284 : Array RowGate := #[
  ⟨[22,16,15,11,10],0x1,0x0,2085⟩,
  ⟨[22,16,15,12,9],0x1,0x0,2089⟩,
  ⟨[22,16,15,13,8],0x1,0x0,2095⟩,
  ⟨[22,16,15,14,7],0x1,0x0,2102⟩,
  ⟨[22,16,15,15,6],0x1,0x0,2110⟩,
  ⟨[22,16,16,10,10],0x1,0x0,2120⟩,
  ⟨[22,16,16,11,9],0x1,0x0,2123⟩,
  ⟨[22,16,16,12,8],0x1,0x0,2127⟩,
  ⟨[22,16,16,13,7],0x1,0x0,2133⟩,
  ⟨[22,16,16,14,6],0x1,0x0,2140⟩,
  ⟨[22,16,16,15,5],0x1,0x0,2147⟩,
  ⟨[22,17,12,12,11],0x1,0x0,2187⟩,
  ⟨[22,17,13,11,11],0x1,0x0,2197⟩,
  ⟨[22,17,13,12,10],0x1,0x0,2201⟩,
  ⟨[22,17,13,13,9],0x1,0x0,2207⟩,
  ⟨[22,17,14,11,10],0x1,0x0,2219⟩]
def gateData285 : Array RowGate := #[
  ⟨[22,17,14,12,9],0x1,0x0,2223⟩,
  ⟨[22,17,14,13,8],0x1,0x0,2229⟩,
  ⟨[22,17,14,14,7],0x1,0x0,2236⟩,
  ⟨[22,17,15,10,10],0x1,0x0,2245⟩,
  ⟨[22,17,15,11,9],0x1,0x0,2248⟩,
  ⟨[22,17,15,12,8],0x1,0x0,2252⟩,
  ⟨[22,17,15,13,7],0x1,0x0,2258⟩,
  ⟨[22,17,15,14,6],0x1,0x0,2264⟩,
  ⟨[22,17,15,15,5],0x1,0x0,2270⟩,
  ⟨[22,17,16,10,9],0x1,0x0,2278⟩,
  ⟨[22,17,16,11,8],0x1,0x0,2281⟩,
  ⟨[22,17,16,12,7],0x1,0x0,2285⟩,
  ⟨[22,17,16,13,6],0x1,0x0,2291⟩,
  ⟨[22,17,17,9,9],0x1,0x0,2311⟩,
  ⟨[22,17,17,10,8],0x1,0x0,2312⟩,
  ⟨[22,17,17,11,7],0x1,0x0,2315⟩]
def gateData286 : Array RowGate := #[
  ⟨[22,18,12,11,11],0x1,0x0,2365⟩,
  ⟨[22,18,12,12,10],0x1,0x0,2369⟩,
  ⟨[22,18,13,11,10],0x1,0x0,2379⟩,
  ⟨[22,18,13,12,9],0x1,0x0,2383⟩,
  ⟨[22,18,13,13,8],0x1,0x0,2389⟩,
  ⟨[22,18,14,10,10],0x1,0x0,2397⟩,
  ⟨[22,18,14,11,9],0x1,0x0,2400⟩,
  ⟨[22,18,14,12,8],0x1,0x0,2404⟩,
  ⟨[22,18,14,13,7],0x1,0x0,2410⟩,
  ⟨[22,18,14,14,6],0x1,0x0,2415⟩,
  ⟨[22,18,15,10,9],0x1,0x0,2422⟩,
  ⟨[22,18,15,11,8],0x1,0x0,2425⟩,
  ⟨[22,18,15,12,7],0x1,0x0,2429⟩,
  ⟨[22,18,15,13,6],0x1,0x0,2434⟩,
  ⟨[22,18,16,9,9],0x1,0x0,2447⟩,
  ⟨[22,18,16,10,8],0x1,0x0,2448⟩]
def gateData287 : Array RowGate := #[
  ⟨[22,18,16,11,7],0x1,0x0,2451⟩,
  ⟨[22,19,11,11,11],0x1,0x0,2517⟩,
  ⟨[22,19,12,11,10],0x1,0x0,2525⟩,
  ⟨[22,19,12,12,9],0x1,0x0,2529⟩,
  ⟨[22,19,13,10,10],0x1,0x0,2536⟩,
  ⟨[22,19,13,11,9],0x1,0x0,2539⟩,
  ⟨[22,19,13,12,8],0x1,0x0,2543⟩,
  ⟨[22,19,13,13,7],0x1,0x0,2548⟩,
  ⟨[22,19,14,10,9],0x1,0x0,2554⟩,
  ⟨[22,19,14,11,8],0x1,0x0,2557⟩,
  ⟨[22,19,14,12,7],0x1,0x0,2561⟩,
  ⟨[22,19,14,13,6],0x1,0x0,2565⟩,
  ⟨[22,19,15,9,9],0x1,0x0,2572⟩,
  ⟨[22,19,15,10,8],0x1,0x0,2573⟩,
  ⟨[22,19,15,11,7],0x1,0x0,2576⟩,
  ⟨[22,20,11,11,10],0x1,0x0,2627⟩]
def gateData288 : Array RowGate := #[
  ⟨[22,20,12,10,10],0x1,0x0,2632⟩,
  ⟨[22,20,12,11,9],0x1,0x0,2635⟩,
  ⟨[22,20,12,12,8],0x1,0x0,2639⟩,
  ⟨[22,20,13,10,9],0x1,0x0,2644⟩,
  ⟨[22,20,13,11,8],0x1,0x0,2647⟩,
  ⟨[22,20,13,12,7],0x1,0x0,2650⟩,
  ⟨[22,20,13,13,6],0x1,0x0,2653⟩,
  ⟨[22,20,14,9,9],0x1,0x0,2656⟩,
  ⟨[22,20,14,10,8],0x1,0x0,2657⟩,
  ⟨[22,20,14,11,7],0x1,0x0,2660⟩,
  ⟨[22,21,11,10,10],0x1,0x0,2693⟩,
  ⟨[22,21,11,11,9],0x1,0x0,2696⟩,
  ⟨[22,21,12,10,9],0x1,0x0,2700⟩,
  ⟨[22,21,12,11,8],0x1,0x0,2703⟩,
  ⟨[22,21,12,12,7],0x1,0x0,2705⟩,
  ⟨[22,21,13,9,9],0x1,0x0,2707⟩]
def gateData289 : Array RowGate := #[
  ⟨[22,21,13,10,8],0x1,0x0,2708⟩,
  ⟨[22,21,13,11,7],0x1,0x0,2710⟩,
  ⟨[22,22,10,10,10],0x1,0x0,2735⟩,
  ⟨[22,22,11,10,9],0x1,0x0,2738⟩,
  ⟨[22,22,11,11,8],0x1,0x0,2740⟩,
  ⟨[22,22,12,9,9],0x1,0x0,2741⟩,
  ⟨[22,22,12,10,8],0x1,0x0,2742⟩,
  ⟨[22,22,12,11,7],0x1,0x0,2743⟩,
  ⟨[23,13,13,13,12],0x1,0x0,1782⟩,
  ⟨[23,14,13,12,12],0x1,0x0,1827⟩,
  ⟨[23,14,13,13,11],0x1,0x0,1833⟩,
  ⟨[23,14,14,12,11],0x1,0x0,1849⟩,
  ⟨[23,14,14,13,10],0x1,0x0,1855⟩,
  ⟨[23,14,14,14,9],0x1,0x0,1862⟩,
  ⟨[23,15,12,12,12],0x1,0x0,1896⟩,
  ⟨[23,15,13,12,11],0x1,0x0,1910⟩]
def gateData290 : Array RowGate := #[
  ⟨[23,15,13,13,10],0x1,0x0,1916⟩,
  ⟨[23,15,14,11,11],0x1,0x0,1928⟩,
  ⟨[23,15,14,12,10],0x1,0x0,1932⟩,
  ⟨[23,15,14,13,9],0x1,0x0,1938⟩,
  ⟨[23,15,14,14,8],0x1,0x0,1945⟩,
  ⟨[23,15,15,11,10],0x1,0x0,1959⟩,
  ⟨[23,15,15,12,9],0x1,0x0,1963⟩,
  ⟨[23,15,15,13,8],0x1,0x0,1969⟩,
  ⟨[23,15,15,14,7],0x1,0x0,1976⟩,
  ⟨[23,15,15,15,6],0x1,0x0,1985⟩,
  ⟨[23,16,12,12,11],0x1,0x0,2021⟩,
  ⟨[23,16,13,11,11],0x1,0x0,2031⟩,
  ⟨[23,16,13,12,10],0x1,0x0,2035⟩,
  ⟨[23,16,13,13,9],0x1,0x0,2041⟩,
  ⟨[23,16,14,11,10],0x1,0x0,2053⟩,
  ⟨[23,16,14,12,9],0x1,0x0,2057⟩]
def gateData291 : Array RowGate := #[
  ⟨[23,16,14,13,8],0x1,0x0,2063⟩,
  ⟨[23,16,14,14,7],0x1,0x0,2070⟩,
  ⟨[23,16,15,10,10],0x1,0x0,2081⟩,
  ⟨[23,16,15,11,9],0x1,0x0,2084⟩,
  ⟨[23,16,15,12,8],0x1,0x0,2088⟩,
  ⟨[23,16,15,13,7],0x1,0x0,2094⟩,
  ⟨[23,16,15,14,6],0x1,0x0,2101⟩,
  ⟨[23,16,15,15,5],0x1,0x0,2109⟩,
  ⟨[23,16,16,10,9],0x1,0x0,2119⟩,
  ⟨[23,16,16,11,8],0x1,0x0,2122⟩,
  ⟨[23,16,16,12,7],0x1,0x0,2126⟩,
  ⟨[23,16,16,13,6],0x1,0x0,2132⟩,
  ⟨[23,17,12,11,11],0x1,0x0,2182⟩,
  ⟨[23,17,12,12,10],0x1,0x0,2186⟩,
  ⟨[23,17,13,11,10],0x1,0x0,2196⟩,
  ⟨[23,17,13,12,9],0x1,0x0,2200⟩]
def gateData292 : Array RowGate := #[
  ⟨[23,17,13,13,8],0x1,0x0,2206⟩,
  ⟨[23,17,14,10,10],0x1,0x0,2215⟩,
  ⟨[23,17,14,11,9],0x1,0x0,2218⟩,
  ⟨[23,17,14,12,8],0x1,0x0,2222⟩,
  ⟨[23,17,14,13,7],0x1,0x0,2228⟩,
  ⟨[23,17,14,14,6],0x1,0x0,2235⟩,
  ⟨[23,17,15,10,9],0x1,0x0,2244⟩,
  ⟨[23,17,15,11,8],0x1,0x0,2247⟩,
  ⟨[23,17,15,12,7],0x1,0x0,2251⟩,
  ⟨[23,17,15,13,6],0x1,0x0,2257⟩,
  ⟨[23,17,16,9,9],0x1,0x0,2276⟩,
  ⟨[23,17,16,10,8],0x1,0x0,2277⟩,
  ⟨[23,17,16,11,7],0x1,0x0,2280⟩,
  ⟨[23,18,11,11,11],0x1,0x0,2356⟩,
  ⟨[23,18,12,11,10],0x1,0x0,2364⟩,
  ⟨[23,18,12,12,9],0x1,0x0,2368⟩]
def gateData293 : Array RowGate := #[
  ⟨[23,18,13,10,10],0x1,0x0,2375⟩,
  ⟨[23,18,13,11,9],0x1,0x0,2378⟩,
  ⟨[23,18,13,12,8],0x1,0x0,2382⟩,
  ⟨[23,18,13,13,7],0x1,0x0,2388⟩,
  ⟨[23,18,14,10,9],0x1,0x0,2396⟩,
  ⟨[23,18,14,11,8],0x1,0x0,2399⟩,
  ⟨[23,18,14,12,7],0x1,0x0,2403⟩,
  ⟨[23,18,14,13,6],0x1,0x0,2409⟩,
  ⟨[23,18,15,9,9],0x1,0x0,2420⟩,
  ⟨[23,18,15,10,8],0x1,0x0,2421⟩,
  ⟨[23,18,15,11,7],0x1,0x0,2424⟩,
  ⟨[23,19,11,11,10],0x1,0x0,2516⟩,
  ⟨[23,19,12,10,10],0x1,0x0,2521⟩,
  ⟨[23,19,12,11,9],0x1,0x0,2524⟩,
  ⟨[23,19,12,12,8],0x1,0x0,2528⟩,
  ⟨[23,19,13,10,9],0x1,0x0,2535⟩]
def gateData294 : Array RowGate := #[
  ⟨[23,19,13,11,8],0x1,0x0,2538⟩,
  ⟨[23,19,13,12,7],0x1,0x0,2542⟩,
  ⟨[23,19,13,13,6],0x1,0x0,2547⟩,
  ⟨[23,19,14,9,9],0x1,0x0,2552⟩,
  ⟨[23,19,14,10,8],0x1,0x0,2553⟩,
  ⟨[23,19,14,11,7],0x1,0x0,2556⟩,
  ⟨[23,20,11,10,10],0x1,0x0,2623⟩,
  ⟨[23,20,11,11,9],0x1,0x0,2626⟩,
  ⟨[23,20,12,10,9],0x1,0x0,2631⟩,
  ⟨[23,20,12,11,8],0x1,0x0,2634⟩,
  ⟨[23,20,12,12,7],0x1,0x0,2638⟩,
  ⟨[23,20,13,9,9],0x1,0x0,2642⟩,
  ⟨[23,20,13,10,8],0x1,0x0,2643⟩,
  ⟨[23,20,13,11,7],0x1,0x0,2646⟩,
  ⟨[23,21,10,10,10],0x1,0x0,2689⟩,
  ⟨[23,21,11,10,9],0x1,0x0,2692⟩]
def gateData295 : Array RowGate := #[
  ⟨[23,21,11,11,8],0x1,0x0,2695⟩,
  ⟨[23,21,12,9,9],0x1,0x0,2698⟩,
  ⟨[23,21,12,10,8],0x1,0x0,2699⟩,
  ⟨[23,21,12,11,7],0x1,0x0,2702⟩,
  ⟨[23,22,10,10,9],0x1,0x0,2734⟩,
  ⟨[23,22,11,9,9],0x1,0x0,2736⟩,
  ⟨[23,22,11,10,8],0x1,0x0,2737⟩,
  ⟨[23,22,11,11,7],0x1,0x0,2739⟩,
  ⟨[23,23,10,9,9],0x1,0x0,2769⟩,
  ⟨[23,23,10,10,8],0x1,0x0,2770⟩,
  ⟨[24,13,13,12,12],0x1,0x0,1775⟩,
  ⟨[24,13,13,13,11],0x1,0x0,1781⟩,
  ⟨[24,14,12,12,12],0x1,0x0,1812⟩,
  ⟨[24,14,13,12,11],0x1,0x0,1826⟩,
  ⟨[24,14,13,13,10],0x1,0x0,1832⟩,
  ⟨[24,14,14,11,11],0x1,0x0,1844⟩]
def gateData296 : Array RowGate := #[
  ⟨[24,14,14,12,10],0x1,0x0,1848⟩,
  ⟨[24,14,14,13,9],0x1,0x0,1854⟩,
  ⟨[24,14,14,14,8],0x1,0x0,1861⟩,
  ⟨[24,15,12,12,11],0x1,0x0,1895⟩,
  ⟨[24,15,13,11,11],0x1,0x0,1905⟩,
  ⟨[24,15,13,12,10],0x1,0x0,1909⟩,
  ⟨[24,15,13,13,9],0x1,0x0,1915⟩,
  ⟨[24,15,14,11,10],0x1,0x0,1927⟩,
  ⟨[24,15,14,12,9],0x1,0x0,1931⟩,
  ⟨[24,15,14,13,8],0x1,0x0,1937⟩,
  ⟨[24,15,14,14,7],0x1,0x0,1944⟩,
  ⟨[24,15,15,10,10],0x1,0x0,1955⟩,
  ⟨[24,15,15,11,9],0x1,0x0,1958⟩,
  ⟨[24,15,15,12,8],0x1,0x0,1962⟩,
  ⟨[24,15,15,13,7],0x1,0x0,1968⟩,
  ⟨[24,15,15,14,6],0x1,0x0,1975⟩]
def gateData297 : Array RowGate := #[
  ⟨[24,15,15,15,5],0x1,0x0,1984⟩,
  ⟨[24,16,12,11,11],0x1,0x0,2016⟩,
  ⟨[24,16,12,12,10],0x1,0x0,2020⟩,
  ⟨[24,16,13,11,10],0x1,0x0,2030⟩,
  ⟨[24,16,13,12,9],0x1,0x0,2034⟩,
  ⟨[24,16,13,13,8],0x1,0x0,2040⟩,
  ⟨[24,16,14,10,10],0x1,0x0,2049⟩,
  ⟨[24,16,14,11,9],0x1,0x0,2052⟩,
  ⟨[24,16,14,12,8],0x1,0x0,2056⟩,
  ⟨[24,16,14,13,7],0x1,0x0,2062⟩,
  ⟨[24,16,14,14,6],0x1,0x0,2069⟩,
  ⟨[24,16,15,10,9],0x1,0x0,2080⟩,
  ⟨[24,16,15,11,8],0x1,0x0,2083⟩,
  ⟨[24,16,15,12,7],0x1,0x0,2087⟩,
  ⟨[24,16,15,13,6],0x1,0x0,2093⟩,
  ⟨[24,16,16,9,9],0x1,0x0,2117⟩]
def gateData298 : Array RowGate := #[
  ⟨[24,16,16,10,8],0x1,0x0,2118⟩,
  ⟨[24,16,16,11,7],0x1,0x0,2121⟩,
  ⟨[24,17,11,11,11],0x1,0x0,2173⟩,
  ⟨[24,17,12,11,10],0x1,0x0,2181⟩,
  ⟨[24,17,12,12,9],0x1,0x0,2185⟩,
  ⟨[24,17,13,10,10],0x1,0x0,2192⟩,
  ⟨[24,17,13,11,9],0x1,0x0,2195⟩,
  ⟨[24,17,13,12,8],0x1,0x0,2199⟩,
  ⟨[24,17,13,13,7],0x1,0x0,2205⟩,
  ⟨[24,17,14,10,9],0x1,0x0,2214⟩,
  ⟨[24,17,14,11,8],0x1,0x0,2217⟩,
  ⟨[24,17,14,12,7],0x1,0x0,2221⟩,
  ⟨[24,17,14,13,6],0x1,0x0,2227⟩,
  ⟨[24,17,15,9,9],0x1,0x0,2242⟩,
  ⟨[24,17,15,10,8],0x1,0x0,2243⟩,
  ⟨[24,17,15,11,7],0x1,0x0,2246⟩]
def gateData299 : Array RowGate := #[
  ⟨[24,18,11,11,10],0x1,0x0,2355⟩,
  ⟨[24,18,12,10,10],0x1,0x0,2360⟩,
  ⟨[24,18,12,11,9],0x1,0x0,2363⟩,
  ⟨[24,18,12,12,8],0x1,0x0,2367⟩,
  ⟨[24,18,13,10,9],0x1,0x0,2374⟩,
  ⟨[24,18,13,11,8],0x1,0x0,2377⟩,
  ⟨[24,18,13,12,7],0x1,0x0,2381⟩,
  ⟨[24,18,13,13,6],0x1,0x0,2387⟩,
  ⟨[24,18,14,9,9],0x1,0x0,2394⟩,
  ⟨[24,18,14,10,8],0x1,0x0,2395⟩,
  ⟨[24,18,14,11,7],0x1,0x0,2398⟩,
  ⟨[24,19,11,10,10],0x1,0x0,2512⟩,
  ⟨[24,19,11,11,9],0x1,0x0,2515⟩,
  ⟨[24,19,12,10,9],0x1,0x0,2520⟩,
  ⟨[24,19,12,11,8],0x1,0x0,2523⟩,
  ⟨[24,19,12,12,7],0x1,0x0,2527⟩]
def gateData300 : Array RowGate := #[
  ⟨[24,19,13,9,9],0x1,0x0,2533⟩,
  ⟨[24,19,13,10,8],0x1,0x0,2534⟩,
  ⟨[24,19,13,11,7],0x1,0x0,2537⟩,
  ⟨[24,20,10,10,10],0x1,0x0,2619⟩,
  ⟨[24,20,11,10,9],0x1,0x0,2622⟩,
  ⟨[24,20,11,11,8],0x1,0x0,2625⟩,
  ⟨[24,20,12,9,9],0x1,0x0,2629⟩,
  ⟨[24,20,12,10,8],0x1,0x0,2630⟩,
  ⟨[24,20,12,11,7],0x1,0x0,2633⟩,
  ⟨[24,21,10,10,9],0x1,0x0,2688⟩,
  ⟨[24,21,11,9,9],0x1,0x0,2690⟩,
  ⟨[24,21,11,10,8],0x1,0x0,2691⟩,
  ⟨[24,21,11,11,7],0x1,0x0,2694⟩,
  ⟨[24,22,10,9,9],0x1,0x0,2732⟩,
  ⟨[24,22,10,10,8],0x1,0x0,2733⟩,
  ⟨[24,23,9,9,9],0x1,0x0,2768⟩]
def gateData301 : Array RowGate := #[
  ⟨[25,13,12,12,12],0x1,0x0,1760⟩,
  ⟨[25,13,13,12,11],0x1,0x0,1774⟩,
  ⟨[25,13,13,13,10],0x1,0x0,1780⟩,
  ⟨[25,14,12,12,11],0x1,0x0,1811⟩,
  ⟨[25,14,13,11,11],0x1,0x0,1821⟩,
  ⟨[25,14,13,12,10],0x1,0x0,1825⟩,
  ⟨[25,14,13,13,9],0x1,0x0,1831⟩,
  ⟨[25,14,14,11,10],0x1,0x0,1843⟩,
  ⟨[25,14,14,12,9],0x1,0x0,1847⟩,
  ⟨[25,14,14,13,8],0x1,0x0,1853⟩,
  ⟨[25,14,14,14,7],0x1,0x0,1860⟩,
  ⟨[25,15,12,11,11],0x1,0x0,1890⟩,
  ⟨[25,15,12,12,10],0x1,0x0,1894⟩,
  ⟨[25,15,13,11,10],0x1,0x0,1904⟩,
  ⟨[25,15,13,12,9],0x1,0x0,1908⟩,
  ⟨[25,15,13,13,8],0x1,0x0,1914⟩]
def gateData302 : Array RowGate := #[
  ⟨[25,15,14,10,10],0x1,0x0,1923⟩,
  ⟨[25,15,14,11,9],0x1,0x0,1926⟩,
  ⟨[25,15,14,12,8],0x1,0x0,1930⟩,
  ⟨[25,15,14,13,7],0x1,0x0,1936⟩,
  ⟨[25,15,14,14,6],0x1,0x0,1943⟩,
  ⟨[25,15,15,10,9],0x1,0x0,1954⟩,
  ⟨[25,15,15,11,8],0x1,0x0,1957⟩,
  ⟨[25,15,15,12,7],0x1,0x0,1961⟩,
  ⟨[25,15,15,13,6],0x1,0x0,1967⟩,
  ⟨[25,16,11,11,11],0x1,0x0,2007⟩,
  ⟨[25,16,12,11,10],0x1,0x0,2015⟩,
  ⟨[25,16,12,12,9],0x1,0x0,2019⟩,
  ⟨[25,16,13,10,10],0x1,0x0,2026⟩,
  ⟨[25,16,13,11,9],0x1,0x0,2029⟩,
  ⟨[25,16,13,12,8],0x1,0x0,2033⟩,
  ⟨[25,16,13,13,7],0x1,0x0,2039⟩]
def gateData303 : Array RowGate := #[
  ⟨[25,16,14,10,9],0x1,0x0,2048⟩,
  ⟨[25,16,14,11,8],0x1,0x0,2051⟩,
  ⟨[25,16,14,12,7],0x1,0x0,2055⟩,
  ⟨[25,16,14,13,6],0x1,0x0,2061⟩,
  ⟨[25,16,15,9,9],0x1,0x0,2078⟩,
  ⟨[25,16,15,10,8],0x1,0x0,2079⟩,
  ⟨[25,16,15,11,7],0x1,0x0,2082⟩,
  ⟨[25,17,11,11,10],0x1,0x0,2172⟩,
  ⟨[25,17,12,10,10],0x1,0x0,2177⟩,
  ⟨[25,17,12,11,9],0x1,0x0,2180⟩,
  ⟨[25,17,12,12,8],0x1,0x0,2184⟩,
  ⟨[25,17,13,10,9],0x1,0x0,2191⟩,
  ⟨[25,17,13,11,8],0x1,0x0,2194⟩,
  ⟨[25,17,13,12,7],0x1,0x0,2198⟩,
  ⟨[25,17,13,13,6],0x1,0x0,2204⟩,
  ⟨[25,17,14,9,9],0x1,0x0,2212⟩]
def gateData304 : Array RowGate := #[
  ⟨[25,17,14,10,8],0x1,0x0,2213⟩,
  ⟨[25,17,14,11,7],0x1,0x0,2216⟩,
  ⟨[25,18,11,10,10],0x1,0x0,2351⟩,
  ⟨[25,18,11,11,9],0x1,0x0,2354⟩,
  ⟨[25,18,12,10,9],0x1,0x0,2359⟩,
  ⟨[25,18,12,11,8],0x1,0x0,2362⟩,
  ⟨[25,18,12,12,7],0x1,0x0,2366⟩,
  ⟨[25,18,13,9,9],0x1,0x0,2372⟩,
  ⟨[25,18,13,10,8],0x1,0x0,2373⟩,
  ⟨[25,18,13,11,7],0x1,0x0,2376⟩,
  ⟨[25,19,10,10,10],0x1,0x0,2508⟩,
  ⟨[25,19,11,10,9],0x1,0x0,2511⟩,
  ⟨[25,19,11,11,8],0x1,0x0,2514⟩,
  ⟨[25,19,12,9,9],0x1,0x0,2518⟩,
  ⟨[25,19,12,10,8],0x1,0x0,2519⟩,
  ⟨[25,19,12,11,7],0x1,0x0,2522⟩]
def gateData305 : Array RowGate := #[
  ⟨[25,20,10,10,9],0x1,0x0,2618⟩,
  ⟨[25,20,11,9,9],0x1,0x0,2620⟩,
  ⟨[25,20,11,10,8],0x1,0x0,2621⟩,
  ⟨[25,20,11,11,7],0x1,0x0,2624⟩,
  ⟨[25,21,10,9,9],0x1,0x0,2686⟩,
  ⟨[25,21,10,10,8],0x1,0x0,2687⟩,
  ⟨[25,22,9,9,9],0x1,0x0,2731⟩,
  ⟨[26,12,12,12,12],0x1,0x0,1731⟩,
  ⟨[26,13,12,12,11],0x1,0x0,1759⟩,
  ⟨[26,13,13,11,11],0x1,0x0,1769⟩,
  ⟨[26,13,13,12,10],0x1,0x0,1773⟩,
  ⟨[26,13,13,13,9],0x1,0x0,1779⟩,
  ⟨[26,14,12,11,11],0x1,0x0,1806⟩,
  ⟨[26,14,12,12,10],0x1,0x0,1810⟩,
  ⟨[26,14,13,11,10],0x1,0x0,1820⟩,
  ⟨[26,14,13,12,9],0x1,0x0,1824⟩]
def gateData306 : Array RowGate := #[
  ⟨[26,14,13,13,8],0x1,0x0,1830⟩,
  ⟨[26,14,14,10,10],0x1,0x0,1839⟩,
  ⟨[26,14,14,11,9],0x1,0x0,1842⟩,
  ⟨[26,14,14,12,8],0x1,0x0,1846⟩,
  ⟨[26,14,14,13,7],0x1,0x0,1852⟩,
  ⟨[26,14,14,14,6],0x1,0x0,1859⟩,
  ⟨[26,15,11,11,11],0x1,0x0,1881⟩,
  ⟨[26,15,12,11,10],0x1,0x0,1889⟩,
  ⟨[26,15,12,12,9],0x1,0x0,1893⟩,
  ⟨[26,15,13,10,10],0x1,0x0,1900⟩,
  ⟨[26,15,13,11,9],0x1,0x0,1903⟩,
  ⟨[26,15,13,12,8],0x1,0x0,1907⟩,
  ⟨[26,15,13,13,7],0x1,0x0,1913⟩,
  ⟨[26,15,14,10,9],0x1,0x0,1922⟩,
  ⟨[26,15,14,11,8],0x1,0x0,1925⟩,
  ⟨[26,15,14,12,7],0x1,0x0,1929⟩]
def gateData307 : Array RowGate := #[
  ⟨[26,15,14,13,6],0x1,0x0,1935⟩,
  ⟨[26,15,15,9,9],0x1,0x0,1952⟩,
  ⟨[26,15,15,10,8],0x1,0x0,1953⟩,
  ⟨[26,15,15,11,7],0x1,0x0,1956⟩,
  ⟨[26,16,11,11,10],0x1,0x0,2006⟩,
  ⟨[26,16,12,10,10],0x1,0x0,2011⟩,
  ⟨[26,16,12,11,9],0x1,0x0,2014⟩,
  ⟨[26,16,12,12,8],0x1,0x0,2018⟩,
  ⟨[26,16,13,10,9],0x1,0x0,2025⟩,
  ⟨[26,16,13,11,8],0x1,0x0,2028⟩,
  ⟨[26,16,13,12,7],0x1,0x0,2032⟩,
  ⟨[26,16,13,13,6],0x1,0x0,2038⟩,
  ⟨[26,16,14,9,9],0x1,0x0,2046⟩,
  ⟨[26,16,14,10,8],0x1,0x0,2047⟩,
  ⟨[26,16,14,11,7],0x1,0x0,2050⟩,
  ⟨[26,17,11,10,10],0x1,0x0,2168⟩]
def gateData308 : Array RowGate := #[
  ⟨[26,17,11,11,9],0x1,0x0,2171⟩,
  ⟨[26,17,12,10,9],0x1,0x0,2176⟩,
  ⟨[26,17,12,11,8],0x1,0x0,2179⟩,
  ⟨[26,17,12,12,7],0x1,0x0,2183⟩,
  ⟨[26,17,13,9,9],0x1,0x0,2189⟩,
  ⟨[26,17,13,10,8],0x1,0x0,2190⟩,
  ⟨[26,17,13,11,7],0x1,0x0,2193⟩,
  ⟨[26,18,10,10,10],0x1,0x0,2347⟩,
  ⟨[26,18,11,10,9],0x1,0x0,2350⟩,
  ⟨[26,18,11,11,8],0x1,0x0,2353⟩,
  ⟨[26,18,12,9,9],0x1,0x0,2357⟩,
  ⟨[26,18,12,10,8],0x1,0x0,2358⟩,
  ⟨[26,18,12,11,7],0x1,0x0,2361⟩,
  ⟨[26,19,10,10,9],0x1,0x0,2507⟩,
  ⟨[26,19,11,9,9],0x1,0x0,2509⟩,
  ⟨[26,19,11,10,8],0x1,0x0,2510⟩]
def gateData309 : Array RowGate := #[
  ⟨[26,19,11,11,7],0x1,0x0,2513⟩,
  ⟨[26,20,10,9,9],0x1,0x0,2616⟩,
  ⟨[26,20,10,10,8],0x1,0x0,2617⟩,
  ⟨[26,21,9,9,9],0x1,0x0,2685⟩,
  ⟨[27,12,12,12,11],0x1,0x0,1730⟩,
  ⟨[27,13,12,11,11],0x1,0x0,1754⟩,
  ⟨[27,13,12,12,10],0x1,0x0,1758⟩,
  ⟨[27,13,13,11,10],0x1,0x0,1768⟩,
  ⟨[27,13,13,12,9],0x1,0x0,1772⟩,
  ⟨[27,13,13,13,8],0x1,0x0,1778⟩,
  ⟨[27,14,11,11,11],0x1,0x0,1797⟩,
  ⟨[27,14,12,11,10],0x1,0x0,1805⟩,
  ⟨[27,14,12,12,9],0x1,0x0,1809⟩,
  ⟨[27,14,13,10,10],0x1,0x0,1816⟩,
  ⟨[27,14,13,11,9],0x1,0x0,1819⟩,
  ⟨[27,14,13,12,8],0x1,0x0,1823⟩]
def gateData310 : Array RowGate := #[
  ⟨[27,14,13,13,7],0x1,0x0,1829⟩,
  ⟨[27,14,14,10,9],0x1,0x0,1838⟩,
  ⟨[27,14,14,11,8],0x1,0x0,1841⟩,
  ⟨[27,14,14,12,7],0x1,0x0,1845⟩,
  ⟨[27,14,14,13,6],0x1,0x0,1851⟩,
  ⟨[27,15,11,11,10],0x1,0x0,1880⟩,
  ⟨[27,15,12,10,10],0x1,0x0,1885⟩,
  ⟨[27,15,12,11,9],0x1,0x0,1888⟩,
  ⟨[27,15,12,12,8],0x1,0x0,1892⟩,
  ⟨[27,15,13,10,9],0x1,0x0,1899⟩,
  ⟨[27,15,13,11,8],0x1,0x0,1902⟩,
  ⟨[27,15,13,12,7],0x1,0x0,1906⟩,
  ⟨[27,15,13,13,6],0x1,0x0,1912⟩,
  ⟨[27,15,14,9,9],0x1,0x0,1920⟩,
  ⟨[27,15,14,10,8],0x1,0x0,1921⟩,
  ⟨[27,15,14,11,7],0x1,0x0,1924⟩]
def gateData311 : Array RowGate := #[
  ⟨[27,16,11,10,10],0x1,0x0,2002⟩,
  ⟨[27,16,11,11,9],0x1,0x0,2005⟩,
  ⟨[27,16,12,10,9],0x1,0x0,2010⟩,
  ⟨[27,16,12,11,8],0x1,0x0,2013⟩,
  ⟨[27,16,12,12,7],0x1,0x0,2017⟩,
  ⟨[27,16,13,9,9],0x1,0x0,2023⟩,
  ⟨[27,16,13,10,8],0x1,0x0,2024⟩,
  ⟨[27,16,13,11,7],0x1,0x0,2027⟩,
  ⟨[27,17,10,10,10],0x1,0x0,2164⟩,
  ⟨[27,17,11,10,9],0x1,0x0,2167⟩,
  ⟨[27,17,11,11,8],0x1,0x0,2170⟩,
  ⟨[27,17,12,9,9],0x1,0x0,2174⟩,
  ⟨[27,17,12,10,8],0x1,0x0,2175⟩,
  ⟨[27,17,12,11,7],0x1,0x0,2178⟩,
  ⟨[27,18,10,10,9],0x1,0x0,2346⟩,
  ⟨[27,18,11,9,9],0x1,0x0,2348⟩]
def gateData312 : Array RowGate := #[
  ⟨[27,18,11,10,8],0x1,0x0,2349⟩,
  ⟨[27,18,11,11,7],0x1,0x0,2352⟩,
  ⟨[27,19,10,9,9],0x1,0x0,2505⟩,
  ⟨[27,19,10,10,8],0x1,0x0,2506⟩,
  ⟨[27,20,9,9,9],0x1,0x0,2615⟩,
  ⟨[28,12,12,11,11],0x1,0x0,1725⟩,
  ⟨[28,12,12,12,10],0x1,0x0,1729⟩,
  ⟨[28,13,11,11,11],0x1,0x0,1745⟩,
  ⟨[28,13,12,11,10],0x1,0x0,1753⟩,
  ⟨[28,13,12,12,9],0x1,0x0,1757⟩,
  ⟨[28,13,13,10,10],0x1,0x0,1764⟩,
  ⟨[28,13,13,11,9],0x1,0x0,1767⟩,
  ⟨[28,13,13,12,8],0x1,0x0,1771⟩,
  ⟨[28,13,13,13,7],0x1,0x0,1777⟩,
  ⟨[28,14,11,11,10],0x1,0x0,1796⟩,
  ⟨[28,14,12,10,10],0x1,0x0,1801⟩]
def gateData313 : Array RowGate := #[
  ⟨[28,14,12,11,9],0x1,0x0,1804⟩,
  ⟨[28,14,12,12,8],0x1,0x0,1808⟩,
  ⟨[28,14,13,10,9],0x1,0x0,1815⟩,
  ⟨[28,14,13,11,8],0x1,0x0,1818⟩,
  ⟨[28,14,13,12,7],0x1,0x0,1822⟩,
  ⟨[28,14,13,13,6],0x1,0x0,1828⟩,
  ⟨[28,14,14,9,9],0x1,0x0,1836⟩,
  ⟨[28,14,14,10,8],0x1,0x0,1837⟩,
  ⟨[28,14,14,11,7],0x1,0x0,1840⟩,
  ⟨[28,15,11,10,10],0x1,0x0,1876⟩,
  ⟨[28,15,11,11,9],0x1,0x0,1879⟩,
  ⟨[28,15,12,10,9],0x1,0x0,1884⟩,
  ⟨[28,15,12,11,8],0x1,0x0,1887⟩,
  ⟨[28,15,12,12,7],0x1,0x0,1891⟩,
  ⟨[28,15,13,9,9],0x1,0x0,1897⟩,
  ⟨[28,15,13,10,8],0x1,0x0,1898⟩]
def gateData314 : Array RowGate := #[
  ⟨[28,15,13,11,7],0x1,0x0,1901⟩,
  ⟨[28,16,10,10,10],0x1,0x0,1998⟩,
  ⟨[28,16,11,10,9],0x1,0x0,2001⟩,
  ⟨[28,16,11,11,8],0x1,0x0,2004⟩,
  ⟨[28,16,12,9,9],0x1,0x0,2008⟩,
  ⟨[28,16,12,10,8],0x1,0x0,2009⟩,
  ⟨[28,16,12,11,7],0x1,0x0,2012⟩,
  ⟨[28,17,10,10,9],0x1,0x0,2163⟩,
  ⟨[28,17,11,9,9],0x1,0x0,2165⟩,
  ⟨[28,17,11,10,8],0x1,0x0,2166⟩,
  ⟨[28,17,11,11,7],0x1,0x0,2169⟩,
  ⟨[28,18,10,9,9],0x1,0x0,2344⟩,
  ⟨[28,18,10,10,8],0x1,0x0,2345⟩,
  ⟨[28,19,9,9,9],0x1,0x0,2504⟩,
  ⟨[29,12,11,11,11],0x1,0x0,1716⟩,
  ⟨[29,12,12,11,10],0x1,0x0,1724⟩]
def gateData315 : Array RowGate := #[
  ⟨[29,12,12,12,9],0x1,0x0,1728⟩,
  ⟨[29,13,11,11,10],0x1,0x0,1744⟩,
  ⟨[29,13,12,10,10],0x1,0x0,1749⟩,
  ⟨[29,13,12,11,9],0x1,0x0,1752⟩,
  ⟨[29,13,12,12,8],0x1,0x0,1756⟩,
  ⟨[29,13,13,10,9],0x1,0x0,1763⟩,
  ⟨[29,13,13,11,8],0x1,0x0,1766⟩,
  ⟨[29,13,13,12,7],0x1,0x0,1770⟩,
  ⟨[29,13,13,13,6],0x1,0x0,1776⟩,
  ⟨[29,14,11,10,10],0x1,0x0,1792⟩,
  ⟨[29,14,11,11,9],0x1,0x0,1795⟩,
  ⟨[29,14,12,10,9],0x1,0x0,1800⟩,
  ⟨[29,14,12,11,8],0x1,0x0,1803⟩,
  ⟨[29,14,12,12,7],0x1,0x0,1807⟩,
  ⟨[29,14,13,9,9],0x1,0x0,1813⟩,
  ⟨[29,14,13,10,8],0x1,0x0,1814⟩]
def gateData316 : Array RowGate := #[
  ⟨[29,14,13,11,7],0x1,0x0,1817⟩,
  ⟨[29,15,10,10,10],0x1,0x0,1872⟩,
  ⟨[29,15,11,10,9],0x1,0x0,1875⟩,
  ⟨[29,15,11,11,8],0x1,0x0,1878⟩,
  ⟨[29,15,12,9,9],0x1,0x0,1882⟩,
  ⟨[29,15,12,10,8],0x1,0x0,1883⟩,
  ⟨[29,15,12,11,7],0x1,0x0,1886⟩,
  ⟨[29,16,10,10,9],0x1,0x0,1997⟩,
  ⟨[29,16,11,9,9],0x1,0x0,1999⟩,
  ⟨[29,16,11,10,8],0x1,0x0,2000⟩,
  ⟨[29,16,11,11,7],0x1,0x0,2003⟩,
  ⟨[29,17,10,9,9],0x1,0x0,2161⟩,
  ⟨[29,17,10,10,8],0x1,0x0,2162⟩,
  ⟨[29,18,9,9,9],0x1,0x0,2343⟩,
  ⟨[30,11,11,11,11],0x1,0x0,1702⟩,
  ⟨[30,12,11,11,10],0x1,0x0,1715⟩]
def gateData317 : Array RowGate := #[
  ⟨[30,12,12,10,10],0x1,0x0,1720⟩,
  ⟨[30,12,12,11,9],0x1,0x0,1723⟩,
  ⟨[30,12,12,12,8],0x1,0x0,1727⟩,
  ⟨[30,13,11,10,10],0x1,0x0,1740⟩,
  ⟨[30,13,11,11,9],0x1,0x0,1743⟩,
  ⟨[30,13,12,10,9],0x1,0x0,1748⟩,
  ⟨[30,13,12,11,8],0x1,0x0,1751⟩,
  ⟨[30,13,12,12,7],0x1,0x0,1755⟩,
  ⟨[30,13,13,9,9],0x1,0x0,1761⟩,
  ⟨[30,13,13,10,8],0x1,0x0,1762⟩,
  ⟨[30,13,13,11,7],0x1,0x0,1765⟩,
  ⟨[30,14,10,10,10],0x1,0x0,1788⟩,
  ⟨[30,14,11,10,9],0x1,0x0,1791⟩,
  ⟨[30,14,11,11,8],0x1,0x0,1794⟩,
  ⟨[30,14,12,9,9],0x1,0x0,1798⟩,
  ⟨[30,14,12,10,8],0x1,0x0,1799⟩]
def gateData318 : Array RowGate := #[
  ⟨[30,14,12,11,7],0x1,0x0,1802⟩,
  ⟨[30,15,10,10,9],0x1,0x0,1871⟩,
  ⟨[30,15,11,9,9],0x1,0x0,1873⟩,
  ⟨[30,15,11,10,8],0x1,0x0,1874⟩,
  ⟨[30,15,11,11,7],0x1,0x0,1877⟩,
  ⟨[30,16,10,9,9],0x1,0x0,1995⟩,
  ⟨[30,16,10,10,8],0x1,0x0,1996⟩,
  ⟨[30,17,9,9,9],0x1,0x0,2160⟩,
  ⟨[31,11,11,11,10],0x1,0x0,1701⟩,
  ⟨[31,12,11,10,10],0x1,0x0,1711⟩,
  ⟨[31,12,11,11,9],0x1,0x0,1714⟩,
  ⟨[31,12,12,10,9],0x1,0x0,1719⟩,
  ⟨[31,12,12,11,8],0x1,0x0,1722⟩,
  ⟨[31,12,12,12,7],0x1,0x0,1726⟩,
  ⟨[31,13,10,10,10],0x1,0x0,1736⟩,
  ⟨[31,13,11,10,9],0x1,0x0,1739⟩]
def gateData319 : Array RowGate := #[
  ⟨[31,13,11,11,8],0x1,0x0,1742⟩,
  ⟨[31,13,12,9,9],0x1,0x0,1746⟩,
  ⟨[31,13,12,10,8],0x1,0x0,1747⟩,
  ⟨[31,13,12,11,7],0x1,0x0,1750⟩,
  ⟨[31,14,10,10,9],0x1,0x0,1787⟩,
  ⟨[31,14,11,9,9],0x1,0x0,1789⟩,
  ⟨[31,14,11,10,8],0x1,0x0,1790⟩,
  ⟨[31,14,11,11,7],0x1,0x0,1793⟩,
  ⟨[31,15,10,9,9],0x1,0x0,1869⟩,
  ⟨[31,15,10,10,8],0x1,0x0,1870⟩,
  ⟨[31,16,9,9,9],0x1,0x0,1994⟩,
  ⟨[32,11,11,10,10],0x1,0x0,1697⟩,
  ⟨[32,11,11,11,9],0x1,0x0,1700⟩,
  ⟨[32,12,10,10,10],0x1,0x0,1707⟩,
  ⟨[32,12,11,10,9],0x1,0x0,1710⟩,
  ⟨[32,12,11,11,8],0x1,0x0,1713⟩]
def gateData320 : Array RowGate := #[
  ⟨[32,12,12,9,9],0x1,0x0,1717⟩,
  ⟨[32,12,12,10,8],0x1,0x0,1718⟩,
  ⟨[32,12,12,11,7],0x1,0x0,1721⟩,
  ⟨[32,13,10,10,9],0x1,0x0,1735⟩,
  ⟨[32,13,11,9,9],0x1,0x0,1737⟩,
  ⟨[32,13,11,10,8],0x1,0x0,1738⟩,
  ⟨[32,13,11,11,7],0x1,0x0,1741⟩,
  ⟨[32,14,10,9,9],0x1,0x0,1785⟩,
  ⟨[32,14,10,10,8],0x1,0x0,1786⟩,
  ⟨[32,15,9,9,9],0x1,0x0,1868⟩,
  ⟨[33,11,10,10,10],0x1,0x0,1693⟩,
  ⟨[33,11,11,10,9],0x1,0x0,1696⟩,
  ⟨[33,11,11,11,8],0x1,0x0,1699⟩,
  ⟨[33,12,10,10,9],0x1,0x0,1706⟩,
  ⟨[33,12,11,9,9],0x1,0x0,1708⟩,
  ⟨[33,12,11,10,8],0x1,0x0,1709⟩]
def gateData321 : Array RowGate := #[
  ⟨[33,12,11,11,7],0x1,0x0,1712⟩,
  ⟨[33,13,10,9,9],0x1,0x0,1733⟩,
  ⟨[33,13,10,10,8],0x1,0x0,1734⟩,
  ⟨[33,14,9,9,9],0x1,0x0,1784⟩,
  ⟨[34,10,10,10,10],0x1,0x0,1688⟩,
  ⟨[34,11,10,10,9],0x1,0x0,1692⟩,
  ⟨[34,11,11,9,9],0x1,0x0,1694⟩,
  ⟨[34,11,11,10,8],0x1,0x0,1695⟩,
  ⟨[34,11,11,11,7],0x1,0x0,1698⟩,
  ⟨[34,12,10,9,9],0x1,0x0,1704⟩,
  ⟨[34,12,10,10,8],0x1,0x0,1705⟩,
  ⟨[34,13,9,9,9],0x1,0x0,1732⟩,
  ⟨[35,10,10,10,9],0x1,0x0,1687⟩,
  ⟨[35,11,10,9,9],0x1,0x0,1690⟩,
  ⟨[35,11,10,10,8],0x1,0x0,1691⟩,
  ⟨[35,12,9,9,9],0x1,0x0,1703⟩]
def gateData322 : Array RowGate := #[
  ⟨[36,10,10,9,9],0x1,0x0,1685⟩,
  ⟨[36,10,10,10,8],0x1,0x0,1686⟩,
  ⟨[36,11,9,9,9],0x1,0x0,1689⟩,
  ⟨[37,10,9,9,9],0x1,0x0,1684⟩,
  ⟨[38,9,9,9,9],0x1,0x0,1683⟩,
  ⟨[9,9,9,9,9,9],0x2,0x0,3683⟩,
  ⟨[10,9,9,9,9,9],0x1,0x0,3683⟩,
  ⟨[10,10,9,9,9,9],0x1,0x0,3684⟩,
  ⟨[10,10,10,9,9,9],0x1,0x0,3685⟩,
  ⟨[10,10,10,10,9,9],0x1,0x0,3686⟩,
  ⟨[10,10,10,10,10,8],0x1,0x0,3687⟩,
  ⟨[10,10,10,10,10,9],0x1,0x0,3688⟩,
  ⟨[10,10,10,10,10,10],0x1,0x0,3689⟩,
  ⟨[11,9,9,9,9,9],0x1,0x0,3683⟩,
  ⟨[11,10,9,9,9,9],0x1,0x0,3684⟩,
  ⟨[11,10,10,9,9,9],0x1,0x0,3685⟩]
def gateData323 : Array RowGate := #[
  ⟨[11,10,10,10,9,9],0x1,0x0,3686⟩,
  ⟨[11,10,10,10,10,8],0x1,0x0,3687⟩,
  ⟨[11,10,10,10,10,9],0x1,0x0,3688⟩,
  ⟨[11,10,10,10,10,10],0x1,0x0,3689⟩,
  ⟨[11,11,9,9,9,9],0x1,0x0,3690⟩,
  ⟨[11,11,10,9,9,9],0x1,0x0,3691⟩,
  ⟨[11,11,10,10,9,9],0x1,0x0,3692⟩,
  ⟨[11,11,10,10,10,8],0x1,0x0,3693⟩,
  ⟨[11,11,10,10,10,9],0x1,0x0,3694⟩,
  ⟨[11,11,10,10,10,10],0x1,0x0,3695⟩,
  ⟨[11,11,11,9,9,9],0x1,0x0,3696⟩,
  ⟨[11,11,11,10,9,9],0x1,0x0,3697⟩,
  ⟨[11,11,11,10,10,8],0x1,0x0,3698⟩,
  ⟨[11,11,11,10,10,9],0x1,0x0,3699⟩,
  ⟨[11,11,11,10,10,10],0x1,0x0,3700⟩,
  ⟨[11,11,11,11,9,9],0x1,0x0,3701⟩]
def gateData324 : Array RowGate := #[
  ⟨[11,11,11,11,10,8],0x1,0x0,3702⟩,
  ⟨[11,11,11,11,10,9],0x1,0x0,3703⟩,
  ⟨[11,11,11,11,11,7],0x1,0x0,3705⟩,
  ⟨[11,11,11,11,11,8],0x1,0x0,3706⟩,
  ⟨[12,9,9,9,9,9],0x1,0x0,3683⟩,
  ⟨[12,10,9,9,9,9],0x1,0x0,3684⟩,
  ⟨[12,10,10,9,9,9],0x1,0x0,3685⟩,
  ⟨[12,10,10,10,9,9],0x1,0x0,3686⟩,
  ⟨[12,10,10,10,10,8],0x1,0x0,3687⟩,
  ⟨[12,10,10,10,10,9],0x1,0x0,3688⟩,
  ⟨[12,10,10,10,10,10],0x1,0x0,3689⟩,
  ⟨[12,11,9,9,9,9],0x1,0x0,3690⟩,
  ⟨[12,11,10,9,9,9],0x1,0x0,3691⟩,
  ⟨[12,11,10,10,9,9],0x1,0x0,3692⟩,
  ⟨[12,11,10,10,10,8],0x1,0x0,3693⟩,
  ⟨[12,11,10,10,10,9],0x1,0x0,3694⟩]
def gateData325 : Array RowGate := #[
  ⟨[12,11,11,9,9,9],0x1,0x0,3696⟩,
  ⟨[12,11,11,10,9,9],0x1,0x0,3697⟩,
  ⟨[12,11,11,10,10,8],0x1,0x0,3698⟩,
  ⟨[12,12,9,9,9,9],0x1,0x0,3710⟩,
  ⟨[12,12,10,9,9,9],0x1,0x0,3711⟩,
  ⟨[12,12,10,10,9,9],0x1,0x0,3712⟩,
  ⟨[12,12,10,10,10,8],0x1,0x0,3713⟩,
  ⟨[12,12,11,9,9,9],0x1,0x0,3716⟩,
  ⟨[13,9,9,9,9,9],0x1,0x0,3683⟩,
  ⟨[13,10,9,9,9,9],0x1,0x0,3684⟩,
  ⟨[13,10,10,9,9,9],0x1,0x0,3685⟩,
  ⟨[13,10,10,10,9,9],0x1,0x0,3686⟩,
  ⟨[13,10,10,10,10,8],0x1,0x0,3687⟩,
  ⟨[13,11,9,9,9,9],0x1,0x0,3690⟩,
  ⟨[13,11,10,9,9,9],0x1,0x0,3691⟩,
  ⟨[13,12,9,9,9,9],0x1,0x0,3710⟩]
def gateData326 : Array RowGate := #[
  ⟨[13,13,12,12,12,12],0x1,0x0,3807⟩,
  ⟨[13,13,13,12,12,11],0x1,0x0,3835⟩,
  ⟨[13,13,13,13,11,11],0x1,0x0,3844⟩,
  ⟨[13,13,13,13,12,10],0x1,0x0,3848⟩,
  ⟨[13,13,13,13,13,9],0x1,0x0,3852⟩,
  ⟨[14,9,9,9,9,9],0x1,0x0,3683⟩,
  ⟨[14,10,9,9,9,9],0x1,0x0,3684⟩,
  ⟨[14,12,12,12,12,12],0x1,0x0,3758⟩,
  ⟨[14,13,12,12,12,11],0x1,0x0,3806⟩,
  ⟨[14,13,13,12,11,11],0x1,0x0,3830⟩,
  ⟨[14,13,13,12,12,10],0x1,0x0,3834⟩,
  ⟨[14,13,13,13,11,10],0x1,0x0,3843⟩,
  ⟨[14,13,13,13,12,9],0x1,0x0,3847⟩,
  ⟨[14,13,13,13,13,8],0x1,0x0,3851⟩,
  ⟨[14,14,12,12,11,11],0x1,0x0,3895⟩,
  ⟨[14,14,12,12,12,10],0x1,0x0,3899⟩]
def gateData327 : Array RowGate := #[
  ⟨[14,14,13,11,11,11],0x1,0x0,3913⟩,
  ⟨[14,14,13,12,11,10],0x1,0x0,3921⟩,
  ⟨[14,14,13,12,12,9],0x1,0x0,3924⟩,
  ⟨[14,14,13,13,10,10],0x1,0x0,3928⟩,
  ⟨[14,14,13,13,11,9],0x1,0x0,3931⟩,
  ⟨[14,14,13,13,12,8],0x1,0x0,3933⟩,
  ⟨[14,14,13,13,13,7],0x1,0x0,3935⟩,
  ⟨[14,14,14,11,11,10],0x1,0x0,3948⟩,
  ⟨[14,14,14,12,10,10],0x1,0x0,3952⟩,
  ⟨[14,14,14,12,11,9],0x1,0x0,3955⟩,
  ⟨[14,14,14,12,12,8],0x1,0x0,3957⟩,
  ⟨[14,14,14,13,10,9],0x1,0x0,3960⟩,
  ⟨[14,14,14,13,11,8],0x1,0x0,3962⟩,
  ⟨[14,14,14,13,12,7],0x1,0x0,3963⟩,
  ⟨[14,14,14,13,13,6],0x1,0x0,3964⟩,
  ⟨[14,14,14,14,9,9],0x1,0x0,3965⟩]
def gateData328 : Array RowGate := #[
  ⟨[14,14,14,14,10,8],0x1,0x0,3966⟩,
  ⟨[14,14,14,14,11,7],0x1,0x0,3967⟩,
  ⟨[15,12,12,12,12,11],0x1,0x0,3757⟩,
  ⟨[15,13,12,12,11,11],0x1,0x0,3801⟩,
  ⟨[15,13,12,12,12,10],0x1,0x0,3805⟩,
  ⟨[15,13,13,11,11,11],0x1,0x0,3821⟩,
  ⟨[15,13,13,12,11,10],0x1,0x0,3829⟩,
  ⟨[15,13,13,12,12,9],0x1,0x0,3833⟩,
  ⟨[15,13,13,13,10,10],0x1,0x0,3839⟩,
  ⟨[15,13,13,13,11,9],0x1,0x0,3842⟩,
  ⟨[15,13,13,13,12,8],0x1,0x0,3846⟩,
  ⟨[15,13,13,13,13,7],0x1,0x0,3850⟩,
  ⟨[15,14,12,11,11,11],0x1,0x0,3886⟩,
  ⟨[15,14,12,12,11,10],0x1,0x0,3894⟩,
  ⟨[15,14,12,12,12,9],0x1,0x0,3898⟩,
  ⟨[15,14,13,11,11,10],0x1,0x0,3912⟩]
def gateData329 : Array RowGate := #[
  ⟨[15,14,13,12,10,10],0x1,0x0,3917⟩,
  ⟨[15,14,13,12,11,9],0x1,0x0,3920⟩,
  ⟨[15,14,13,12,12,8],0x1,0x0,3923⟩,
  ⟨[15,14,13,13,10,9],0x1,0x0,3927⟩,
  ⟨[15,14,13,13,11,8],0x1,0x0,3930⟩,
  ⟨[15,14,13,13,12,7],0x1,0x0,3932⟩,
  ⟨[15,14,13,13,13,6],0x1,0x0,3934⟩,
  ⟨[15,14,14,11,10,10],0x1,0x0,3944⟩,
  ⟨[15,14,14,11,11,9],0x1,0x0,3947⟩,
  ⟨[15,14,14,12,10,9],0x1,0x0,3951⟩,
  ⟨[15,14,14,12,11,8],0x1,0x0,3954⟩,
  ⟨[15,14,14,12,12,7],0x1,0x0,3956⟩,
  ⟨[15,14,14,13,9,9],0x1,0x0,3958⟩,
  ⟨[15,14,14,13,10,8],0x1,0x0,3959⟩,
  ⟨[15,14,14,13,11,7],0x1,0x0,3961⟩,
  ⟨[15,15,11,11,11,11],0x1,0x0,3987⟩]
def gateData330 : Array RowGate := #[
  ⟨[15,15,12,11,11,10],0x1,0x0,4000⟩,
  ⟨[15,15,12,12,10,10],0x1,0x0,4004⟩,
  ⟨[15,15,12,12,11,9],0x1,0x0,4007⟩,
  ⟨[15,15,12,12,12,8],0x1,0x0,4009⟩,
  ⟨[15,15,13,11,10,10],0x1,0x0,4018⟩,
  ⟨[15,15,13,11,11,9],0x1,0x0,4021⟩,
  ⟨[15,15,13,12,10,9],0x1,0x0,4024⟩,
  ⟨[15,15,13,12,11,8],0x1,0x0,4026⟩,
  ⟨[15,15,13,12,12,7],0x1,0x0,4027⟩,
  ⟨[15,15,13,13,9,9],0x1,0x0,4028⟩,
  ⟨[15,15,13,13,10,8],0x1,0x0,4029⟩,
  ⟨[15,15,13,13,11,7],0x1,0x0,4030⟩,
  ⟨[15,15,14,10,10,10],0x1,0x0,4035⟩,
  ⟨[15,15,14,11,10,9],0x1,0x0,4038⟩,
  ⟨[15,15,14,11,11,8],0x1,0x0,4040⟩,
  ⟨[15,15,14,12,9,9],0x1,0x0,4041⟩]
def gateData331 : Array RowGate := #[
  ⟨[15,15,14,12,10,8],0x1,0x0,4042⟩,
  ⟨[15,15,14,12,11,7],0x1,0x0,4043⟩,
  ⟨[15,15,15,10,10,9],0x1,0x0,4047⟩,
  ⟨[15,15,15,11,9,9],0x1,0x0,4048⟩,
  ⟨[15,15,15,11,10,8],0x1,0x0,4049⟩,
  ⟨[15,15,15,11,11,7],0x1,0x0,4050⟩,
  ⟨[16,12,12,12,11,11],0x1,0x0,3752⟩,
  ⟨[16,12,12,12,12,10],0x1,0x0,3756⟩,
  ⟨[16,13,12,11,11,11],0x1,0x0,3792⟩,
  ⟨[16,13,12,12,11,10],0x1,0x0,3800⟩,
  ⟨[16,13,12,12,12,9],0x1,0x0,3804⟩,
  ⟨[16,13,13,11,11,10],0x1,0x0,3820⟩,
  ⟨[16,13,13,12,10,10],0x1,0x0,3825⟩,
  ⟨[16,13,13,12,11,9],0x1,0x0,3828⟩,
  ⟨[16,13,13,12,12,8],0x1,0x0,3832⟩,
  ⟨[16,13,13,13,10,9],0x1,0x0,3838⟩]
def gateData332 : Array RowGate := #[
  ⟨[16,13,13,13,11,8],0x1,0x0,3841⟩,
  ⟨[16,13,13,13,12,7],0x1,0x0,3845⟩,
  ⟨[16,13,13,13,13,6],0x1,0x0,3849⟩,
  ⟨[16,14,11,11,11,11],0x1,0x0,3872⟩,
  ⟨[16,14,12,11,11,10],0x1,0x0,3885⟩,
  ⟨[16,14,12,12,10,10],0x1,0x0,3890⟩,
  ⟨[16,14,12,12,11,9],0x1,0x0,3893⟩,
  ⟨[16,14,12,12,12,8],0x1,0x0,3897⟩,
  ⟨[16,14,13,11,10,10],0x1,0x0,3908⟩,
  ⟨[16,14,13,11,11,9],0x1,0x0,3911⟩,
  ⟨[16,14,13,12,10,9],0x1,0x0,3916⟩,
  ⟨[16,14,13,12,11,8],0x1,0x0,3919⟩,
  ⟨[16,14,13,12,12,7],0x1,0x0,3922⟩,
  ⟨[16,14,13,13,9,9],0x1,0x0,3925⟩,
  ⟨[16,14,13,13,10,8],0x1,0x0,3926⟩,
  ⟨[16,14,13,13,11,7],0x1,0x0,3929⟩]
def gateData333 : Array RowGate := #[
  ⟨[16,14,14,10,10,10],0x1,0x0,3940⟩,
  ⟨[16,14,14,11,10,9],0x1,0x0,3943⟩,
  ⟨[16,14,14,11,11,8],0x1,0x0,3946⟩,
  ⟨[16,14,14,12,9,9],0x1,0x0,3949⟩,
  ⟨[16,14,14,12,10,8],0x1,0x0,3950⟩,
  ⟨[16,14,14,12,11,7],0x1,0x0,3953⟩,
  ⟨[16,15,11,11,11,10],0x1,0x0,3986⟩,
  ⟨[16,15,12,11,10,10],0x1,0x0,3996⟩,
  ⟨[16,15,12,11,11,9],0x1,0x0,3999⟩,
  ⟨[16,15,12,12,10,9],0x1,0x0,4003⟩,
  ⟨[16,15,12,12,11,8],0x1,0x0,4006⟩,
  ⟨[16,15,12,12,12,7],0x1,0x0,4008⟩,
  ⟨[16,15,13,10,10,10],0x1,0x0,4014⟩,
  ⟨[16,15,13,11,10,9],0x1,0x0,4017⟩,
  ⟨[16,15,13,11,11,8],0x1,0x0,4020⟩,
  ⟨[16,15,13,12,9,9],0x1,0x0,4022⟩]
def gateData334 : Array RowGate := #[
  ⟨[16,15,13,12,10,8],0x1,0x0,4023⟩,
  ⟨[16,15,13,12,11,7],0x1,0x0,4025⟩,
  ⟨[16,15,14,10,10,9],0x1,0x0,4034⟩,
  ⟨[16,15,14,11,9,9],0x1,0x0,4036⟩,
  ⟨[16,15,14,11,10,8],0x1,0x0,4037⟩,
  ⟨[16,15,14,11,11,7],0x1,0x0,4039⟩,
  ⟨[16,15,15,10,9,9],0x1,0x0,4045⟩,
  ⟨[16,15,15,10,10,8],0x1,0x0,4046⟩,
  ⟨[16,16,11,11,10,10],0x1,0x0,4066⟩,
  ⟨[16,16,11,11,11,9],0x1,0x0,4069⟩,
  ⟨[16,16,12,10,10,10],0x1,0x0,4074⟩,
  ⟨[16,16,12,11,10,9],0x1,0x0,4077⟩,
  ⟨[16,16,12,11,11,8],0x1,0x0,4079⟩,
  ⟨[16,16,12,12,9,9],0x1,0x0,4080⟩,
  ⟨[16,16,12,12,10,8],0x1,0x0,4081⟩,
  ⟨[16,16,12,12,11,7],0x1,0x0,4082⟩]
def gateData335 : Array RowGate := #[
  ⟨[16,16,13,10,10,9],0x1,0x0,4086⟩,
  ⟨[16,16,13,11,9,9],0x1,0x0,4087⟩,
  ⟨[16,16,13,11,10,8],0x1,0x0,4088⟩,
  ⟨[16,16,13,11,11,7],0x1,0x0,4089⟩,
  ⟨[16,16,14,10,9,9],0x1,0x0,4091⟩,
  ⟨[16,16,14,10,10,8],0x1,0x0,4092⟩,
  ⟨[16,16,15,9,9,9],0x1,0x0,4093⟩,
  ⟨[17,12,12,11,11,11],0x1,0x0,3743⟩,
  ⟨[17,12,12,12,11,10],0x1,0x0,3751⟩,
  ⟨[17,12,12,12,12,9],0x1,0x0,3755⟩,
  ⟨[17,13,11,11,11,11],0x1,0x0,3778⟩,
  ⟨[17,13,12,11,11,10],0x1,0x0,3791⟩,
  ⟨[17,13,12,12,10,10],0x1,0x0,3796⟩,
  ⟨[17,13,12,12,11,9],0x1,0x0,3799⟩,
  ⟨[17,13,12,12,12,8],0x1,0x0,3803⟩,
  ⟨[17,13,13,11,10,10],0x1,0x0,3816⟩]
def gateData336 : Array RowGate := #[
  ⟨[17,13,13,11,11,9],0x1,0x0,3819⟩,
  ⟨[17,13,13,12,10,9],0x1,0x0,3824⟩,
  ⟨[17,13,13,12,11,8],0x1,0x0,3827⟩,
  ⟨[17,13,13,12,12,7],0x1,0x0,3831⟩,
  ⟨[17,13,13,13,9,9],0x1,0x0,3836⟩,
  ⟨[17,13,13,13,10,8],0x1,0x0,3837⟩,
  ⟨[17,13,13,13,11,7],0x1,0x0,3840⟩,
  ⟨[17,14,11,11,11,10],0x1,0x0,3871⟩,
  ⟨[17,14,12,11,10,10],0x1,0x0,3881⟩,
  ⟨[17,14,12,11,11,9],0x1,0x0,3884⟩,
  ⟨[17,14,12,12,10,9],0x1,0x0,3889⟩,
  ⟨[17,14,12,12,11,8],0x1,0x0,3892⟩,
  ⟨[17,14,12,12,12,7],0x1,0x0,3896⟩,
  ⟨[17,14,13,10,10,10],0x1,0x0,3904⟩,
  ⟨[17,14,13,11,10,9],0x1,0x0,3907⟩,
  ⟨[17,14,13,11,11,8],0x1,0x0,3910⟩]
def gateData337 : Array RowGate := #[
  ⟨[17,14,13,12,9,9],0x1,0x0,3914⟩,
  ⟨[17,14,13,12,10,8],0x1,0x0,3915⟩,
  ⟨[17,14,13,12,11,7],0x1,0x0,3918⟩,
  ⟨[17,14,14,10,10,9],0x1,0x0,3939⟩,
  ⟨[17,14,14,11,9,9],0x1,0x0,3941⟩,
  ⟨[17,14,14,11,10,8],0x1,0x0,3942⟩,
  ⟨[17,14,14,11,11,7],0x1,0x0,3945⟩,
  ⟨[17,15,11,11,10,10],0x1,0x0,3982⟩,
  ⟨[17,15,11,11,11,9],0x1,0x0,3985⟩,
  ⟨[17,15,12,10,10,10],0x1,0x0,3992⟩,
  ⟨[17,15,12,11,10,9],0x1,0x0,3995⟩,
  ⟨[17,15,12,11,11,8],0x1,0x0,3998⟩,
  ⟨[17,15,12,12,9,9],0x1,0x0,4001⟩,
  ⟨[17,15,12,12,10,8],0x1,0x0,4002⟩,
  ⟨[17,15,12,12,11,7],0x1,0x0,4005⟩,
  ⟨[17,15,13,10,10,9],0x1,0x0,4013⟩]
def gateData338 : Array RowGate := #[
  ⟨[17,15,13,11,9,9],0x1,0x0,4015⟩,
  ⟨[17,15,13,11,10,8],0x1,0x0,4016⟩,
  ⟨[17,15,13,11,11,7],0x1,0x0,4019⟩,
  ⟨[17,15,14,10,9,9],0x1,0x0,4032⟩,
  ⟨[17,15,14,10,10,8],0x1,0x0,4033⟩,
  ⟨[17,15,15,9,9,9],0x1,0x0,4044⟩,
  ⟨[17,16,11,10,10,10],0x1,0x0,4062⟩,
  ⟨[17,16,11,11,10,9],0x1,0x0,4065⟩,
  ⟨[17,16,11,11,11,8],0x1,0x0,4068⟩,
  ⟨[17,16,12,10,10,9],0x1,0x0,4073⟩,
  ⟨[17,16,12,11,9,9],0x1,0x0,4075⟩,
  ⟨[17,16,12,11,10,8],0x1,0x0,4076⟩,
  ⟨[17,16,12,11,11,7],0x1,0x0,4078⟩,
  ⟨[17,16,13,10,9,9],0x1,0x0,4084⟩,
  ⟨[17,16,13,10,10,8],0x1,0x0,4085⟩,
  ⟨[17,16,14,9,9,9],0x1,0x0,4090⟩]
def gateData339 : Array RowGate := #[
  ⟨[17,17,10,10,10,10],0x1,0x0,4108⟩,
  ⟨[17,17,11,10,10,9],0x1,0x0,4112⟩,
  ⟨[17,17,11,11,9,9],0x1,0x0,4113⟩,
  ⟨[17,17,11,11,10,8],0x1,0x0,4114⟩,
  ⟨[17,17,11,11,11,7],0x1,0x0,4115⟩,
  ⟨[17,17,12,10,9,9],0x1,0x0,4117⟩,
  ⟨[17,17,12,10,10,8],0x1,0x0,4118⟩,
  ⟨[17,17,13,9,9,9],0x1,0x0,4119⟩,
  ⟨[18,12,11,11,11,11],0x1,0x0,3729⟩,
  ⟨[18,12,12,11,11,10],0x1,0x0,3742⟩,
  ⟨[18,12,12,12,10,10],0x1,0x0,3747⟩,
  ⟨[18,12,12,12,11,9],0x1,0x0,3750⟩,
  ⟨[18,12,12,12,12,8],0x1,0x0,3754⟩,
  ⟨[18,13,11,11,11,10],0x1,0x0,3777⟩,
  ⟨[18,13,12,11,10,10],0x1,0x0,3787⟩,
  ⟨[18,13,12,11,11,9],0x1,0x0,3790⟩]
def gateData340 : Array RowGate := #[
  ⟨[18,13,12,12,10,9],0x1,0x0,3795⟩,
  ⟨[18,13,12,12,11,8],0x1,0x0,3798⟩,
  ⟨[18,13,12,12,12,7],0x1,0x0,3802⟩,
  ⟨[18,13,13,10,10,10],0x1,0x0,3812⟩,
  ⟨[18,13,13,11,10,9],0x1,0x0,3815⟩,
  ⟨[18,13,13,11,11,8],0x1,0x0,3818⟩,
  ⟨[18,13,13,12,9,9],0x1,0x0,3822⟩,
  ⟨[18,13,13,12,10,8],0x1,0x0,3823⟩,
  ⟨[18,13,13,12,11,7],0x1,0x0,3826⟩,
  ⟨[18,14,11,11,10,10],0x1,0x0,3867⟩,
  ⟨[18,14,11,11,11,9],0x1,0x0,3870⟩,
  ⟨[18,14,12,10,10,10],0x1,0x0,3877⟩,
  ⟨[18,14,12,11,10,9],0x1,0x0,3880⟩,
  ⟨[18,14,12,11,11,8],0x1,0x0,3883⟩,
  ⟨[18,14,12,12,9,9],0x1,0x0,3887⟩,
  ⟨[18,14,12,12,10,8],0x1,0x0,3888⟩]
def gateData341 : Array RowGate := #[
  ⟨[18,14,12,12,11,7],0x1,0x0,3891⟩,
  ⟨[18,14,13,10,10,9],0x1,0x0,3903⟩,
  ⟨[18,14,13,11,9,9],0x1,0x0,3905⟩,
  ⟨[18,14,13,11,10,8],0x1,0x0,3906⟩,
  ⟨[18,14,13,11,11,7],0x1,0x0,3909⟩,
  ⟨[18,14,14,10,9,9],0x1,0x0,3937⟩,
  ⟨[18,14,14,10,10,8],0x1,0x0,3938⟩,
  ⟨[18,15,11,10,10,10],0x1,0x0,3978⟩,
  ⟨[18,15,11,11,10,9],0x1,0x0,3981⟩,
  ⟨[18,15,11,11,11,8],0x1,0x0,3984⟩,
  ⟨[18,15,12,10,10,9],0x1,0x0,3991⟩,
  ⟨[18,15,12,11,9,9],0x1,0x0,3993⟩,
  ⟨[18,15,12,11,10,8],0x1,0x0,3994⟩,
  ⟨[18,15,12,11,11,7],0x1,0x0,3997⟩,
  ⟨[18,15,13,10,9,9],0x1,0x0,4011⟩,
  ⟨[18,15,13,10,10,8],0x1,0x0,4012⟩]
def gateData342 : Array RowGate := #[
  ⟨[18,15,14,9,9,9],0x1,0x0,4031⟩,
  ⟨[18,16,10,10,10,10],0x1,0x0,4057⟩,
  ⟨[18,16,11,10,10,9],0x1,0x0,4061⟩,
  ⟨[18,16,11,11,9,9],0x1,0x0,4063⟩,
  ⟨[18,16,11,11,10,8],0x1,0x0,4064⟩,
  ⟨[18,16,11,11,11,7],0x1,0x0,4067⟩,
  ⟨[18,16,12,10,9,9],0x1,0x0,4071⟩,
  ⟨[18,16,12,10,10,8],0x1,0x0,4072⟩,
  ⟨[18,16,13,9,9,9],0x1,0x0,4083⟩,
  ⟨[18,17,10,10,10,9],0x1,0x0,4107⟩,
  ⟨[18,17,11,10,9,9],0x1,0x0,4110⟩,
  ⟨[18,17,11,10,10,8],0x1,0x0,4111⟩,
  ⟨[18,17,12,9,9,9],0x1,0x0,4116⟩,
  ⟨[18,18,10,10,9,9],0x1,0x0,4149⟩,
  ⟨[18,18,10,10,10,8],0x1,0x0,4150⟩,
  ⟨[18,18,11,9,9,9],0x1,0x0,4151⟩]
def gateData343 : Array RowGate := #[
  ⟨[19,11,11,11,11,11],0x1,0x0,3709⟩,
  ⟨[19,12,11,11,11,10],0x1,0x0,3728⟩,
  ⟨[19,12,12,11,10,10],0x1,0x0,3738⟩,
  ⟨[19,12,12,11,11,9],0x1,0x0,3741⟩,
  ⟨[19,12,12,12,10,9],0x1,0x0,3746⟩,
  ⟨[19,12,12,12,11,8],0x1,0x0,3749⟩,
  ⟨[19,12,12,12,12,7],0x1,0x0,3753⟩,
  ⟨[19,13,11,11,10,10],0x1,0x0,3773⟩,
  ⟨[19,13,11,11,11,9],0x1,0x0,3776⟩,
  ⟨[19,13,12,10,10,10],0x1,0x0,3783⟩,
  ⟨[19,13,12,11,10,9],0x1,0x0,3786⟩,
  ⟨[19,13,12,11,11,8],0x1,0x0,3789⟩,
  ⟨[19,13,12,12,9,9],0x1,0x0,3793⟩,
  ⟨[19,13,12,12,10,8],0x1,0x0,3794⟩,
  ⟨[19,13,12,12,11,7],0x1,0x0,3797⟩,
  ⟨[19,13,13,10,10,9],0x1,0x0,3811⟩]
def gateData344 : Array RowGate := #[
  ⟨[19,13,13,11,9,9],0x1,0x0,3813⟩,
  ⟨[19,13,13,11,10,8],0x1,0x0,3814⟩,
  ⟨[19,13,13,11,11,7],0x1,0x0,3817⟩,
  ⟨[19,14,11,10,10,10],0x1,0x0,3863⟩,
  ⟨[19,14,11,11,10,9],0x1,0x0,3866⟩,
  ⟨[19,14,11,11,11,8],0x1,0x0,3869⟩,
  ⟨[19,14,12,10,10,9],0x1,0x0,3876⟩,
  ⟨[19,14,12,11,9,9],0x1,0x0,3878⟩,
  ⟨[19,14,12,11,10,8],0x1,0x0,3879⟩,
  ⟨[19,14,12,11,11,7],0x1,0x0,3882⟩,
  ⟨[19,14,13,10,9,9],0x1,0x0,3901⟩,
  ⟨[19,14,13,10,10,8],0x1,0x0,3902⟩,
  ⟨[19,14,14,9,9,9],0x1,0x0,3936⟩,
  ⟨[19,15,10,10,10,10],0x1,0x0,3973⟩,
  ⟨[19,15,11,10,10,9],0x1,0x0,3977⟩,
  ⟨[19,15,11,11,9,9],0x1,0x0,3979⟩]
def gateData345 : Array RowGate := #[
  ⟨[19,15,11,11,10,8],0x1,0x0,3980⟩,
  ⟨[19,15,11,11,11,7],0x1,0x0,3983⟩,
  ⟨[19,15,12,10,9,9],0x1,0x0,3989⟩,
  ⟨[19,15,12,10,10,8],0x1,0x0,3990⟩,
  ⟨[19,15,13,9,9,9],0x1,0x0,4010⟩,
  ⟨[19,16,10,10,10,9],0x1,0x0,4056⟩,
  ⟨[19,16,11,10,9,9],0x1,0x0,4059⟩,
  ⟨[19,16,11,10,10,8],0x1,0x0,4060⟩,
  ⟨[19,16,12,9,9,9],0x1,0x0,4070⟩,
  ⟨[19,17,10,10,9,9],0x1,0x0,4105⟩,
  ⟨[19,17,10,10,10,8],0x1,0x0,4106⟩,
  ⟨[19,17,11,9,9,9],0x1,0x0,4109⟩,
  ⟨[19,18,10,9,9,9],0x1,0x0,4148⟩,
  ⟨[19,19,9,9,9,9],0x1,0x0,4212⟩,
  ⟨[20,11,11,11,11,10],0x1,0x0,3708⟩,
  ⟨[20,12,11,11,10,10],0x1,0x0,3724⟩]
def gateData346 : Array RowGate := #[
  ⟨[20,12,11,11,11,9],0x1,0x0,3727⟩,
  ⟨[20,12,12,10,10,10],0x1,0x0,3734⟩,
  ⟨[20,12,12,11,10,9],0x1,0x0,3737⟩,
  ⟨[20,12,12,11,11,8],0x1,0x0,3740⟩,
  ⟨[20,12,12,12,9,9],0x1,0x0,3744⟩,
  ⟨[20,12,12,12,10,8],0x1,0x0,3745⟩,
  ⟨[20,12,12,12,11,7],0x1,0x0,3748⟩,
  ⟨[20,13,11,10,10,10],0x1,0x0,3769⟩,
  ⟨[20,13,11,11,10,9],0x1,0x0,3772⟩,
  ⟨[20,13,11,11,11,8],0x1,0x0,3775⟩,
  ⟨[20,13,12,10,10,9],0x1,0x0,3782⟩,
  ⟨[20,13,12,11,9,9],0x1,0x0,3784⟩,
  ⟨[20,13,12,11,10,8],0x1,0x0,3785⟩,
  ⟨[20,13,12,11,11,7],0x1,0x0,3788⟩,
  ⟨[20,13,13,10,9,9],0x1,0x0,3809⟩,
  ⟨[20,13,13,10,10,8],0x1,0x0,3810⟩]
def gateData347 : Array RowGate := #[
  ⟨[20,14,10,10,10,10],0x1,0x0,3858⟩,
  ⟨[20,14,11,10,10,9],0x1,0x0,3862⟩,
  ⟨[20,14,11,11,9,9],0x1,0x0,3864⟩,
  ⟨[20,14,11,11,10,8],0x1,0x0,3865⟩,
  ⟨[20,14,11,11,11,7],0x1,0x0,3868⟩,
  ⟨[20,14,12,10,9,9],0x1,0x0,3874⟩,
  ⟨[20,14,12,10,10,8],0x1,0x0,3875⟩,
  ⟨[20,14,13,9,9,9],0x1,0x0,3900⟩,
  ⟨[20,15,10,10,10,9],0x1,0x0,3972⟩,
  ⟨[20,15,11,10,9,9],0x1,0x0,3975⟩,
  ⟨[20,15,11,10,10,8],0x1,0x0,3976⟩,
  ⟨[20,15,12,9,9,9],0x1,0x0,3988⟩,
  ⟨[20,16,10,10,9,9],0x1,0x0,4054⟩,
  ⟨[20,16,10,10,10,8],0x1,0x0,4055⟩,
  ⟨[20,16,11,9,9,9],0x1,0x0,4058⟩,
  ⟨[20,17,10,9,9,9],0x1,0x0,4104⟩]
def gateData348 : Array RowGate := #[
  ⟨[20,18,9,9,9,9],0x1,0x0,4147⟩,
  ⟨[21,11,11,11,10,10],0x1,0x0,3704⟩,
  ⟨[21,11,11,11,11,9],0x1,0x0,3707⟩,
  ⟨[21,12,11,10,10,10],0x1,0x0,3720⟩,
  ⟨[21,12,11,11,10,9],0x1,0x0,3723⟩,
  ⟨[21,12,11,11,11,8],0x1,0x0,3726⟩,
  ⟨[21,12,12,10,10,9],0x1,0x0,3733⟩,
  ⟨[21,12,12,11,9,9],0x1,0x0,3735⟩,
  ⟨[21,12,12,11,10,8],0x1,0x0,3736⟩,
  ⟨[21,12,12,11,11,7],0x1,0x0,3739⟩,
  ⟨[21,13,10,10,10,10],0x1,0x0,3764⟩,
  ⟨[21,13,11,10,10,9],0x1,0x0,3768⟩,
  ⟨[21,13,11,11,9,9],0x1,0x0,3770⟩,
  ⟨[21,13,11,11,10,8],0x1,0x0,3771⟩,
  ⟨[21,13,11,11,11,7],0x1,0x0,3774⟩,
  ⟨[21,13,12,10,9,9],0x1,0x0,3780⟩]
def gateData349 : Array RowGate := #[
  ⟨[21,13,12,10,10,8],0x1,0x0,3781⟩,
  ⟨[21,13,13,9,9,9],0x1,0x0,3808⟩,
  ⟨[21,14,10,10,10,9],0x1,0x0,3857⟩,
  ⟨[21,14,11,10,9,9],0x1,0x0,3860⟩,
  ⟨[21,14,11,10,10,8],0x1,0x0,3861⟩,
  ⟨[21,14,12,9,9,9],0x1,0x0,3873⟩,
  ⟨[21,15,10,10,9,9],0x1,0x0,3970⟩,
  ⟨[21,15,10,10,10,8],0x1,0x0,3971⟩,
  ⟨[21,15,11,9,9,9],0x1,0x0,3974⟩,
  ⟨[21,16,10,9,9,9],0x1,0x0,4053⟩,
  ⟨[21,17,9,9,9,9],0x1,0x0,4103⟩,
  ⟨[22,11,11,10,10,10],0x1,0x0,3700⟩,
  ⟨[22,11,11,11,10,9],0x1,0x0,3703⟩,
  ⟨[22,11,11,11,11,8],0x1,0x0,3706⟩,
  ⟨[22,12,10,10,10,10],0x1,0x0,3715⟩,
  ⟨[22,12,11,10,10,9],0x1,0x0,3719⟩]
def gateData350 : Array RowGate := #[
  ⟨[22,12,11,11,9,9],0x1,0x0,3721⟩,
  ⟨[22,12,11,11,10,8],0x1,0x0,3722⟩,
  ⟨[22,12,11,11,11,7],0x1,0x0,3725⟩,
  ⟨[22,12,12,10,9,9],0x1,0x0,3731⟩,
  ⟨[22,12,12,10,10,8],0x1,0x0,3732⟩,
  ⟨[22,13,10,10,10,9],0x1,0x0,3763⟩,
  ⟨[22,13,11,10,9,9],0x1,0x0,3766⟩,
  ⟨[22,13,11,10,10,8],0x1,0x0,3767⟩,
  ⟨[22,13,12,9,9,9],0x1,0x0,3779⟩,
  ⟨[22,14,10,10,9,9],0x1,0x0,3855⟩,
  ⟨[22,14,10,10,10,8],0x1,0x0,3856⟩,
  ⟨[22,14,11,9,9,9],0x1,0x0,3859⟩,
  ⟨[22,15,10,9,9,9],0x1,0x0,3969⟩,
  ⟨[22,16,9,9,9,9],0x1,0x0,4052⟩,
  ⟨[23,11,10,10,10,10],0x1,0x0,3695⟩,
  ⟨[23,11,11,10,10,9],0x1,0x0,3699⟩]
def gateData351 : Array RowGate := #[
  ⟨[23,11,11,11,9,9],0x1,0x0,3701⟩,
  ⟨[23,11,11,11,10,8],0x1,0x0,3702⟩,
  ⟨[23,11,11,11,11,7],0x1,0x0,3705⟩,
  ⟨[23,12,10,10,10,9],0x1,0x0,3714⟩,
  ⟨[23,12,11,10,9,9],0x1,0x0,3717⟩,
  ⟨[23,12,11,10,10,8],0x1,0x0,3718⟩,
  ⟨[23,12,12,9,9,9],0x1,0x0,3730⟩,
  ⟨[23,13,10,10,9,9],0x1,0x0,3761⟩,
  ⟨[23,13,10,10,10,8],0x1,0x0,3762⟩,
  ⟨[23,13,11,9,9,9],0x1,0x0,3765⟩,
  ⟨[23,14,10,9,9,9],0x1,0x0,3854⟩,
  ⟨[23,15,9,9,9,9],0x1,0x0,3968⟩,
  ⟨[24,10,10,10,10,10],0x1,0x0,3689⟩,
  ⟨[24,11,10,10,10,9],0x1,0x0,3694⟩,
  ⟨[24,11,11,10,9,9],0x1,0x0,3697⟩,
  ⟨[24,11,11,10,10,8],0x1,0x0,3698⟩]
def gateData352 : Array RowGate := #[
  ⟨[24,12,10,10,9,9],0x1,0x0,3712⟩,
  ⟨[24,12,10,10,10,8],0x1,0x0,3713⟩,
  ⟨[24,12,11,9,9,9],0x1,0x0,3716⟩,
  ⟨[24,13,10,9,9,9],0x1,0x0,3760⟩,
  ⟨[24,14,9,9,9,9],0x1,0x0,3853⟩,
  ⟨[25,10,10,10,10,9],0x1,0x0,3688⟩,
  ⟨[25,11,10,10,9,9],0x1,0x0,3692⟩,
  ⟨[25,11,10,10,10,8],0x1,0x0,3693⟩,
  ⟨[25,11,11,9,9,9],0x1,0x0,3696⟩,
  ⟨[25,12,10,9,9,9],0x1,0x0,3711⟩,
  ⟨[25,13,9,9,9,9],0x1,0x0,3759⟩,
  ⟨[26,10,10,10,9,9],0x1,0x0,3686⟩,
  ⟨[26,10,10,10,10,8],0x1,0x0,3687⟩,
  ⟨[26,11,10,9,9,9],0x1,0x0,3691⟩,
  ⟨[26,12,9,9,9,9],0x1,0x0,3710⟩,
  ⟨[27,10,10,9,9,9],0x1,0x0,3685⟩]
def gateData353 : Array RowGate := #[
  ⟨[27,11,9,9,9,9],0x1,0x0,3690⟩,
  ⟨[28,10,9,9,9,9],0x1,0x0,3684⟩,
  ⟨[29,9,9,9,9,9],0x1,0x0,3683⟩,
  ⟨[9,9,9,9,9,9,9],0x1,0x0,5157⟩,
  ⟨[10,9,9,9,9,9,9],0x1,0x0,5157⟩,
  ⟨[11,11,11,11,10,10,10],0x1,0x0,5182⟩,
  ⟨[11,11,11,11,11,10,9],0x1,0x0,5185⟩,
  ⟨[11,11,11,11,11,11,8],0x1,0x0,5187⟩,
  ⟨[12,11,11,10,10,10,10],0x1,0x0,5177⟩,
  ⟨[12,11,11,11,10,10,9],0x1,0x0,5181⟩,
  ⟨[12,11,11,11,11,9,9],0x1,0x0,5183⟩,
  ⟨[12,11,11,11,11,10,8],0x1,0x0,5184⟩,
  ⟨[12,11,11,11,11,11,7],0x1,0x0,5186⟩,
  ⟨[12,12,10,10,10,10,10],0x1,0x0,5194⟩,
  ⟨[12,12,11,10,10,10,9],0x1,0x0,5199⟩,
  ⟨[12,12,11,11,10,9,9],0x1,0x0,5201⟩]
def gateData354 : Array RowGate := #[
  ⟨[12,12,11,11,10,10,8],0x1,0x0,5202⟩,
  ⟨[12,12,12,10,10,9,9],0x1,0x0,5205⟩,
  ⟨[12,12,12,10,10,10,8],0x1,0x0,5206⟩,
  ⟨[12,12,12,11,9,9,9],0x1,0x0,5207⟩,
  ⟨[13,11,10,10,10,10,10],0x1,0x0,5171⟩,
  ⟨[13,11,11,10,10,10,9],0x1,0x0,5176⟩,
  ⟨[13,11,11,11,10,9,9],0x1,0x0,5179⟩,
  ⟨[13,11,11,11,10,10,8],0x1,0x0,5180⟩,
  ⟨[13,12,10,10,10,10,9],0x1,0x0,5193⟩,
  ⟨[13,12,11,10,10,9,9],0x1,0x0,5197⟩,
  ⟨[13,12,11,10,10,10,8],0x1,0x0,5198⟩,
  ⟨[13,12,11,11,9,9,9],0x1,0x0,5200⟩,
  ⟨[13,12,12,10,9,9,9],0x1,0x0,5204⟩,
  ⟨[13,13,10,10,10,9,9],0x1,0x0,5211⟩,
  ⟨[13,13,10,10,10,10,8],0x1,0x0,5212⟩,
  ⟨[13,13,11,10,9,9,9],0x1,0x0,5214⟩]
def gateData355 : Array RowGate := #[
  ⟨[13,13,12,9,9,9,9],0x1,0x0,5215⟩,
  ⟨[14,10,10,10,10,10,10],0x1,0x0,5164⟩,
  ⟨[14,11,10,10,10,10,9],0x1,0x0,5170⟩,
  ⟨[14,11,11,10,10,9,9],0x1,0x0,5174⟩,
  ⟨[14,11,11,10,10,10,8],0x1,0x0,5175⟩,
  ⟨[14,11,11,11,9,9,9],0x1,0x0,5178⟩,
  ⟨[14,12,10,10,10,9,9],0x1,0x0,5191⟩,
  ⟨[14,12,10,10,10,10,8],0x1,0x0,5192⟩,
  ⟨[14,12,11,10,9,9,9],0x1,0x0,5196⟩,
  ⟨[14,12,12,9,9,9,9],0x1,0x0,5203⟩,
  ⟨[14,13,10,10,9,9,9],0x1,0x0,5210⟩,
  ⟨[14,13,11,9,9,9,9],0x1,0x0,5213⟩,
  ⟨[14,14,10,9,9,9,9],0x1,0x0,5222⟩,
  ⟨[15,10,10,10,10,10,9],0x1,0x0,5163⟩,
  ⟨[15,11,10,10,10,9,9],0x1,0x0,5168⟩,
  ⟨[15,11,10,10,10,10,8],0x1,0x0,5169⟩]
def gateData356 : Array RowGate := #[
  ⟨[15,11,11,10,9,9,9],0x1,0x0,5173⟩,
  ⟨[15,12,10,10,9,9,9],0x1,0x0,5190⟩,
  ⟨[15,12,11,9,9,9,9],0x1,0x0,5195⟩,
  ⟨[15,13,10,9,9,9,9],0x1,0x0,5209⟩,
  ⟨[15,14,9,9,9,9,9],0x1,0x0,5221⟩,
  ⟨[16,10,10,10,10,9,9],0x1,0x0,5161⟩,
  ⟨[16,10,10,10,10,10,8],0x1,0x0,5162⟩,
  ⟨[16,11,10,10,9,9,9],0x1,0x0,5167⟩,
  ⟨[16,11,11,9,9,9,9],0x1,0x0,5172⟩,
  ⟨[16,12,10,9,9,9,9],0x1,0x0,5189⟩,
  ⟨[16,13,9,9,9,9,9],0x1,0x0,5208⟩,
  ⟨[17,10,10,10,9,9,9],0x1,0x0,5160⟩,
  ⟨[17,11,10,9,9,9,9],0x1,0x0,5166⟩,
  ⟨[17,12,9,9,9,9,9],0x1,0x0,5188⟩,
  ⟨[18,10,10,9,9,9,9],0x1,0x0,5159⟩,
  ⟨[18,11,9,9,9,9,9],0x1,0x0,5165⟩]
def gateData357 : Array RowGate := #[
  ⟨[19,10,9,9,9,9,9],0x1,0x0,5158⟩,
  ⟨[20,9,9,9,9,9,9],0x1,0x0,5157⟩,
  ⟨[10,10,9,9,9,9,9,9],0x1,0x0,5652⟩,
  ⟨[11,9,9,9,9,9,9,9],0x1,0x0,5651⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168,gateData169,gateData170,gateData171,gateData172,gateData173,gateData174,gateData175,gateData176,gateData177,gateData178,gateData179,gateData180,gateData181,gateData182,gateData183,gateData184,gateData185,gateData186,gateData187,gateData188,gateData189,gateData190,gateData191,gateData192,gateData193,gateData194,gateData195,gateData196,gateData197,gateData198,gateData199,gateData200,gateData201,gateData202,gateData203,gateData204,gateData205,gateData206,gateData207,gateData208,gateData209,gateData210,gateData211,gateData212,gateData213,gateData214,gateData215,gateData216,gateData217,gateData218,gateData219,gateData220,gateData221,gateData222,gateData223,gateData224,gateData225,gateData226,gateData227,gateData228,gateData229,gateData230,gateData231,gateData232,gateData233,gateData234,gateData235,gateData236,gateData237,gateData238,gateData239,gateData240,gateData241,gateData242,gateData243,gateData244,gateData245,gateData246,gateData247,gateData248,gateData249,gateData250,gateData251,gateData252,gateData253,gateData254,gateData255,gateData256,gateData257,gateData258,gateData259,gateData260,gateData261,gateData262,gateData263,gateData264,gateData265,gateData266,gateData267,gateData268,gateData269,gateData270,gateData271,gateData272,gateData273,gateData274,gateData275,gateData276,gateData277,gateData278,gateData279,gateData280,gateData281,gateData282,gateData283,gateData284,gateData285,gateData286,gateData287,gateData288,gateData289,gateData290,gateData291,gateData292,gateData293,gateData294,gateData295,gateData296,gateData297,gateData298,gateData299,gateData300,gateData301,gateData302,gateData303,gateData304,gateData305,gateData306,gateData307,gateData308,gateData309,gateData310,gateData311,gateData312,gateData313,gateData314,gateData315,gateData316,gateData317,gateData318,gateData319,gateData320,gateData321,gateData322,gateData323,gateData324,gateData325,gateData326,gateData327,gateData328,gateData329,gateData330,gateData331,gateData332,gateData333,gateData334,gateData335,gateData336,gateData337,gateData338,gateData339,gateData340,gateData341,gateData342,gateData343,gateData344,gateData345,gateData346,gateData347,gateData348,gateData349,gateData350,gateData351,gateData352,gateData353,gateData354,gateData355,gateData356,gateData357]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 5716
def origins : ℕ → List ℕ
  | 2 => [398]
  | 3 => [1610,1598,1586,1573,1560,1546,1532,1517,1502,1486,1470,397]
  | 4 => [3358,3305,3247,3183,3113,3044,2981,1656,3239,3175,3105,3036,2973,2918,1648,3096,3027,2964,2909,1639,2955,2900,2857,1630,2847,1620,1609,1597,1585,1572,1559,1545,1531,1516,1501,1485,1469,1453,396]
  | 5 => [4752,4663,4568,4472,4385,3612,4554,4454,4364,4294,3591,4346,4272,3566,4211,3537,3504,3466,3424,3377,3324,3266,3202,3132,3063,1675,4436,4340,4266,3560,4250,4205,3531,3498,3460,3418,3371,3318,3260,3196,3126,3057,1669,4185,3492,3454,3412,3365,3312,3254,3190,3120,3051,2988,1663,3405,3357,3304,3246,3182,3112,3043,2980,1655,3297,3238,3174,3104,3035,2972,2917,1647,3166,3095,3026,2963,2908,1638,3018,2954,2899,2856,1629,2890,2846,1619,2807,1608,1596,1584,1571,1558,1544,1530,1515,1500,1484,1468,1452,395]
  | 6 => [5314,5270,5048,5246,5013,4972,4923,4862,4791,4706,4614,4518,3658,4964,4912,4851,4780,4695,4603,4507,3647,4840,4766,4681,4589,4493,4406,3633,4667,4572,4476,4389,3616,4458,4368,4298,3595,4276,3570,3541,3508,3470,3428,3381,3328,3270,3206,3136,1679,4901,4836,4762,4677,4585,4489,4402,3629,4751,4662,4567,4471,4384,3611,4553,4453,4363,4293,3590,4345,4271,3565,4210,3536,3503,3465,3423,3376,3323,3265,3201,3131,3062,1674,4649,4548,4448,4358,4288,3585,4435,4339,4265,3559,4249,4204,3530,3497,3459,3417,3370,3317,3259,3195,3125,3056,1668,4324,4244,4199,3525,4184,3491,3453,3411,3364,3311,3253,3189,3119,3050,2987,1662,4146,3447,3404,3356,3303,3245,3181,3111,3042,2979,1654,3350,3296,3237,3173,3103,3034,2971,2916,1646,3230,3165,3094,3025,2962,2907,1637,3087,3017,2953,2898,2855,1628,2945,2889,2845,1618,2837,2806,1607,1595,1583,1570,1557,1543,1529,1514,1499,1483,1467,1451,1437,394]
  | 7 => [5660,5618,5602,5582,5556,5521,5477,5428,5144,5577,5549,5513,5469,5420,5136,5506,5460,5410,5363,5126,5398,5349,5111,5301,5092,5066,5034,4993,4944,4883,4812,4727,3679,5542,5502,5456,5406,5359,5122,5448,5394,5345,5107,5333,5297,5088,5062,5030,4989,4940,4879,4808,4723,4631,3675,5382,5327,5291,5082,5278,5056,5024,4983,4934,4873,4802,4717,4625,3669,5249,5016,4975,4926,4865,4794,4709,4617,4521,3661,4915,4854,4783,4698,4606,4510,3650,4769,4684,4592,4496,4409,3636,4575,4479,4392,3619,4371,4301,3598,3573,3544,3511,3473,3431,3384,3331,3273,3209,3139,1682,5494,5442,5388,5339,5101,5379,5324,5288,5079,5275,5053,5021,4980,4931,4870,4799,4714,4622,3666,5313,5269,5047,5245,5012,4971,4922,4861,4790,4705,4613,4517,3657,4963,4911,4850,4779,4694,4602,4506,3646,4839,4765,4680,4588,4492,4405,3632,4666,4571,4475,4388,3615,4457,4367,4297,3594,4275,3569,3540,3507,3469,3427,3380,3327,3269,3205,3135,1678,5259,5238,5005,4960,4908,4847,4776,4691,4599,4503,3643,4900,4835,4761,4676,4584,4488,4401,3628,4750,4661,4566,4470,4383,3610,4552,4452,4362,4292,3589,4344,4270,3564,4209,3535,3502,3464,3422,3375,3322,3264,3200,3130,3061,1673,4826,4746,4657,4562,4466,4379,3606,4648,4547,4447,4357,4287,3584,4434,4338,4264,3558,4248,4203,3529,3496,3458,3416,3369,3316,3258,3194,3124,3055,1667,4536,4430,4334,4260,3554,4323,4243,4198,3524,4183,3490,3452,3410,3363,3310,3252,3188,3118,3049,2986,1661,4230,4178,3485,4145,3446,3403,3355,3302,3244,3180,3110,3041,2978,1653,3398,3349,3295,3236,3172,3102,3033,2970,2915,1645,3289,3229,3164,3093,3024,2961,2906,1636,3158,3086,3016,2952,2897,2854,1627,3009,2944,2888,2844,1617,2881,2836,2805,1606,2797,1594,1582,1569,1556,1542,1528,1513,1498,1482,1466,1450,1436,393]
  | 8 => [5702,5695,5687,5678,5644,5684,5674,5639,5666,5633,5624,5610,5591,5565,5530,5486,5153,5671,5664,5631,5621,5607,5588,5562,5527,5483,5150,5604,5584,5558,5523,5479,5430,5146,5551,5515,5471,5422,5138,5462,5412,5365,5128,5351,5113,5094,5068,5036,4995,4946,4885,4814,4729,3681,5659,5617,5601,5581,5555,5520,5476,5427,5143,5576,5548,5512,5468,5419,5135,5505,5459,5409,5362,5125,5397,5348,5110,5300,5091,5065,5033,4992,4943,4882,4811,4726,3678,5541,5501,5455,5405,5358,5121,5447,5393,5344,5106,5332,5296,5087,5061,5029,4988,4939,4878,4807,4722,4630,3674,5381,5326,5290,5081,5277,5055,5023,4982,4933,4872,4801,4716,4624,3668,5248,5015,4974,4925,4864,4793,4708,4616,4520,3660,4914,4853,4782,4697,4605,4509,3649,4768,4683,4591,4495,4408,3635,4574,4478,4391,3618,4370,4300,3597,3572,3543,3510,3472,3430,3383,3330,3272,3208,3138,1681,5655,5597,5573,5545,5509,5465,5416,5132,5539,5499,5453,5403,5356,5119,5445,5391,5342,5104,5330,5294,5085,5059,5027,4986,4937,4876,4805,4720,4628,3672,5493,5441,5387,5338,5100,5378,5323,5287,5078,5274,5052,5020,4979,4930,4869,4798,4713,4621,3665,5312,5268,5046,5244,5011,4970,4921,4860,4789,4704,4612,4516,3656,4962,4910,4849,4778,4693,4601,4505,3645,4838,4764,4679,4587,4491,4404,3631,4665,4570,4474,4387,3614,4456,4366,4296,3593,4274,3568,3539,3506,3468,3426,3379,3326,3268,3204,3134,1677,5436,5374,5319,5283,5074,5310,5266,5044,5242,5009,4968,4919,4858,4787,4702,4610,4514,3654,5258,5237,5004,4959,4907,4846,4775,4690,4598,4502,3642,4899,4834,4760,4675,4583,4487,4400,3627,4749,4660,4565,4469,4382,3609,4551,4451,4361,4291,3588,4343,4269,3563,4208,3534,3501,3463,3421,3374,3321,3263,3199,3129,3060,1672,5229,4953,4896,4831,4757,4672,4580,4484,4397,3624,4825,4745,4656,4561,4465,4378,3605,4647,4546,4446,4356,4286,3583,4433,4337,4263,3557,4247,4202,3528,3495,3457,3415,3368,3315,3257,3193,3123,3054,1666,4738,4644,4543,4443,4353,4283,3580,4535,4429,4333,4259,3553,4322,4242,4197,3523,4182,3489,3451,3409,3362,3309,3251,3187,3117,3048,2985,1660,4420,4318,4238,4193,3519,4229,4177,3484,4144,3445,3402,3354,3301,3243,3179,3109,3040,2977,1652,4166,4140,3441,3397,3348,3294,3235,3171,3101,3032,2969,2914,1644,3343,3288,3228,3163,3092,3023,2960,2905,1635,3223,3157,3085,3015,2951,2896,2853,1626,3079,3008,2943,2887,2843,1616,2937,2880,2835,2804,1605,2828,2796,1593,2767,1581,1568,1555,1541,1527,1512,1497,1481,1465,1449,1435,1422,392]
  | 9 => [5715,5714,5713,5712,5711,5709,5706,5700,5650,5710,5708,5705,5699,5692,5649,5704,5698,5691,5648,5689,5680,5646,5642,5636,5627,5613,5594,5568,5533,5156,5707,5703,5697,5690,5647,5696,5688,5679,5645,5676,5641,5635,5626,5612,5593,5567,5532,5155,5685,5675,5640,5667,5634,5625,5611,5592,5566,5531,5487,5154,5622,5608,5589,5563,5528,5484,5151,5585,5559,5524,5480,5431,5147,5516,5472,5423,5139,5413,5366,5129,5114,5095,5069,5037,4996,4947,4886,4815,3682,5701,5694,5686,5677,5643,5683,5673,5638,5665,5632,5623,5609,5590,5564,5529,5485,5152,5670,5663,5630,5620,5606,5587,5561,5526,5482,5149,5603,5583,5557,5522,5478,5429,5145,5550,5514,5470,5421,5137,5461,5411,5364,5127,5350,5112,5093,5067,5035,4994,4945,4884,4813,4728,3680,5658,5616,5600,5580,5554,5519,5475,5426,5142,5575,5547,5511,5467,5418,5134,5504,5458,5408,5361,5124,5396,5347,5109,5299,5090,5064,5032,4991,4942,4881,4810,4725,3677,5540,5500,5454,5404,5357,5120,5446,5392,5343,5105,5331,5295,5086,5060,5028,4987,4938,4877,4806,4721,4629,3673,5380,5325,5289,5080,5276,5054,5022,4981,4932,4871,4800,4715,4623,3667,5247,5014,4973,4924,4863,4792,4707,4615,4519,3659,4913,4852,4781,4696,4604,4508,3648,4767,4682,4590,4494,4407,3634,4573,4477,4390,3617,4369,4299,3596,3571,3542,3509,3471,3429,3382,3329,3271,3207,3137,1680,5693,5682,5672,5637,5669,5662,5629,5619,5605,5586,5560,5525,5481,5148,5657,5615,5599,5579,5553,5518,5474,5425,5141,5574,5546,5510,5466,5417,5133,5503,5457,5407,5360,5123,5395,5346,5108,5298,5089,5063,5031,4990,4941,4880,4809,4724,3676,5654,5596,5572,5544,5508,5464,5415,5131,5538,5498,5452,5402,5355,5118,5444,5390,5341,5103,5329,5293,5084,5058,5026,4985,4936,4875,4804,4719,4627,3671,5492,5440,5386,5337,5099,5377,5322,5286,5077,5273,5051,5019,4978,4929,4868,4797,4712,4620,3664,5311,5267,5045,5243,5010,4969,4920,4859,4788,4703,4611,4515,3655,4961,4909,4848,4777,4692,4600,4504,3644,4837,4763,4678,4586,4490,4403,3630,4664,4569,4473,4386,3613,4455,4365,4295,3592,4273,3567,3538,3505,3467,3425,3378,3325,3267,3203,3133,1676,5570,5536,5496,5450,5400,5353,5116,5491,5439,5385,5336,5098,5376,5321,5285,5076,5272,5050,5018,4977,4928,4867,4796,4711,4619,3663,5435,5373,5318,5282,5073,5309,5265,5043,5241,5008,4967,4918,4857,4786,4701,4609,4513,3653,5257,5236,5003,4958,4906,4845,4774,4689,4597,4501,3641,4898,4833,4759,4674,4582,4486,4399,3626,4748,4659,4564,4468,4381,3608,4550,4450,4360,4290,3587,4342,4268,3562,4207,3533,3500,3462,3420,3373,3320,3262,3198,3128,3059,1671,5369,5306,5262,5040,5255,5234,5001,4956,4904,4843,4772,4687,4595,4499,3639,5228,4952,4895,4830,4756,4671,4579,4483,4396,3623,4824,4744,4655,4560,4464,4377,3604,4646,4545,4445,4355,4285,3582,4432,4336,4262,3556,4246,4201,3527,3494,3456,3414,3367,3314,3256,3192,3122,3053,1665,5220,4891,4822,4742,4653,4558,4462,4375,3602,4737,4643,4542,4442,4352,4282,3579,4534,4428,4332,4258,3552,4321,4241,4196,3522,4181,3488,3450,3408,3361,3308,3250,3186,3116,3047,2984,1659,4637,4531,4425,4329,4255,3549,4419,4317,4237,4192,3518,4228,4176,3483,4143,3444,3401,3353,3300,3242,3178,3108,3039,2976,1651,4310,4225,4173,3480,4165,4139,3440,3396,3347,3293,3234,3170,3100,3031,2968,2913,1643,4130,3392,3342,3287,3227,3162,3091,3022,2959,2904,1634,3283,3222,3156,3084,3014,2950,2895,2852,1625,3151,3078,3007,2942,2886,2842,1615,3002,2936,2879,2834,2803,1604,2873,2827,2795,1592,2789,2766,1580,1567,1554,1540,1526,1511,1496,1480,1464,1448,1434,1421,391]
  | 10 => [5681,5668,5661,5628,5656,5614,5598,5578,5552,5517,5473,5424,5140,5653,5595,5571,5543,5507,5463,5414,5130,5537,5497,5451,5401,5354,5117,5443,5389,5340,5102,5328,5292,5083,5057,5025,4984,4935,4874,4803,4718,4626,3670,5569,5535,5495,5449,5399,5352,5115,5490,5438,5384,5335,5097,5375,5320,5284,5075,5271,5049,5017,4976,4927,4866,4795,4710,4618,3662,5434,5372,5317,5281,5072,5308,5264,5042,5240,5007,4966,4917,4856,4785,4700,4608,4512,3652,5256,5235,5002,4957,4905,4844,4773,4688,4596,4500,3640,4897,4832,4758,4673,4581,4485,4398,3625,4747,4658,4563,4467,4380,3607,4549,4449,4359,4289,3586,4341,4267,3561,4206,3532,3499,3461,3419,3372,3319,3261,3197,3127,3058,1670,5534,5489,5437,5383,5334,5096,5433,5371,5316,5280,5071,5307,5263,5041,5239,5006,4965,4916,4855,4784,4699,4607,4511,3651,5368,5305,5261,5039,5254,5233,5000,4955,4903,4842,4771,4686,4594,4498,3638,5227,4951,4894,4829,4755,4670,4578,4482,4395,3622,4823,4743,4654,4559,4463,4376,3603,4645,4544,4444,4354,4284,3581,4431,4335,4261,3555,4245,4200,3526,3493,3455,3413,3366,3313,3255,3191,3121,3052,1664,5303,5252,5231,4998,5226,4950,4893,4828,4754,4669,4577,4481,4394,3621,5219,4890,4821,4741,4652,4557,4461,4374,3601,4736,4642,4541,4441,4351,4281,3578,4533,4427,4331,4257,3551,4320,4240,4195,3521,4180,3487,3449,3407,3360,3307,3249,3185,3115,3046,2983,1658,4818,4734,4640,4539,4439,4349,4279,3576,4636,4530,4424,4328,4254,3548,4418,4316,4236,4191,3517,4227,4175,3482,4142,3443,3400,3352,3299,3241,3177,3107,3038,2975,1650,4526,4416,4314,4234,4189,3515,4309,4224,4172,3479,4164,4138,3439,3395,3346,3292,3233,3169,3099,3030,2967,2912,1642,4218,4161,4135,3436,4129,3391,3341,3286,3226,3161,3090,3021,2958,2903,1633,4102,3338,3282,3221,3155,3083,3013,2949,2894,2851,1624,3217,3150,3077,3006,2941,2885,2841,1614,3073,3001,2935,2878,2833,2802,1603,2930,2872,2826,2794,1591,2821,2788,2765,1579,2759,1566,1553,1539,1525,1510,1495,1479,1463,1447,1433,1420,1409,390]
  | 11 => [5488,5432,5370,5315,5279,5070,5367,5304,5260,5038,5253,5232,4999,4954,4902,4841,4770,4685,4593,4497,3637,5302,5251,5230,4997,5225,4949,4892,4827,4753,4668,4576,4480,4393,3620,5218,4889,4820,4740,4651,4556,4460,4373,3600,4735,4641,4540,4440,4350,4280,3577,4532,4426,4330,4256,3550,4319,4239,4194,3520,4179,3486,3448,3406,3359,3306,3248,3184,3114,3045,2982,1657,5250,5224,4948,5217,4888,4819,4739,4650,4555,4459,4372,3599,4817,4733,4639,4538,4438,4348,4278,3575,4635,4529,4423,4327,4253,3547,4417,4315,4235,4190,3516,4226,4174,3481,4141,3442,3399,3351,3298,3240,3176,3106,3037,2974,1649,4731,4634,4528,4422,4326,4252,3546,4525,4415,4313,4233,4188,3514,4308,4223,4171,3478,4163,4137,3438,3394,3345,3291,3232,3168,3098,3029,2966,2911,1641,4412,4306,4221,4169,3476,4217,4160,4134,3435,4128,3390,3340,3285,3225,3160,3089,3020,2957,2902,1632,4156,4126,3388,4101,3337,3281,3220,3154,3082,3012,2948,2893,2850,1623,3278,3216,3149,3076,3005,2940,2884,2840,1613,3146,3072,3000,2934,2877,2832,2801,1602,2996,2929,2871,2825,2793,1590,2867,2820,2787,2764,1578,2782,2758,1565,2730,1552,1538,1524,1509,1494,1478,1462,1446,1432,1419,1408,389]
  | 12 => [5223,5216,4887,4816,4732,4638,4537,4437,4347,4277,3574,4730,4633,4527,4421,4325,4251,3545,4524,4414,4312,4232,4187,3513,4307,4222,4170,3477,4162,4136,3437,3393,3344,3290,3231,3167,3097,3028,2965,2910,1640,4632,4523,4413,4311,4231,4186,3512,4411,4305,4220,4168,3475,4216,4159,4133,3434,4127,3389,3339,3284,3224,3159,3088,3019,2956,2901,1631,4303,4215,4158,4132,3433,4155,4125,3387,4100,3336,3280,3219,3153,3081,3011,2947,2892,2849,1622,4122,4098,3334,3277,3215,3148,3075,3004,2939,2883,2839,1612,3213,3145,3071,2999,2933,2876,2831,2800,1601,3068,2995,2928,2870,2824,2792,1589,2925,2866,2819,2786,2763,1577,2815,2781,2757,1564,2753,2729,1551,1537,1523,1508,1493,1477,1461,1445,1431,1418,1407,1397,388]
  | 13 => [4522,4410,4304,4219,4167,3474,4302,4214,4157,4131,3432,4154,4124,3386,4099,3335,3279,3218,3152,3080,3010,2946,2891,2848,1621,4213,4153,4123,3385,4121,4097,3333,3276,3214,3147,3074,3003,2938,2882,2838,1611,4095,3275,3212,3144,3070,2998,2932,2875,2830,2799,1600,3142,3067,2994,2927,2869,2823,2791,1588,2992,2924,2865,2818,2785,2762,1576,2862,2814,2780,2756,1563,2777,2752,2728,1550,2724,1536,1522,1507,1492,1476,1460,1444,1430,1417,1406,1396,387]
  | 14 => [4152,4120,4096,3332,4094,3274,3211,3143,3069,2997,2931,2874,2829,2798,1599,4051,3210,3141,3066,2993,2926,2868,2822,2790,1587,3065,2991,2923,2864,2817,2784,2761,1575,2921,2861,2813,2779,2755,1562,2811,2776,2751,2727,1549,2748,2723,1535,2684,1521,1506,1491,1475,1459,1443,1429,1416,1405,1395,1387,386]
  | 15 => [3140,3064,2990,2922,2863,2816,2783,2760,1574,2989,2920,2860,2812,2778,2754,1561,2859,2810,2775,2750,2726,1548,2773,2747,2722,1534,2720,2683,1520,1505,1490,1474,1458,1442,1428,1415,1404,1394,1386,385]
  | 16 => [2919,2858,2809,2774,2749,2725,1547,2808,2772,2746,2721,1533,2745,2719,2682,1519,2680,1504,1489,1473,1457,1441,1427,1414,1403,1393,1385,1378,384]
  | 17 => [2771,2744,2718,2681,1518,2717,2679,1503,2614,1488,1472,1456,1440,1426,1413,1402,1392,1384,1377,383]
  | 18 => [2678,2613,1487,1471,1455,1439,1425,1412,1401,1391,1383,1376,1371,382]
  | 19 => [1454,1438,1424,1411,1400,1390,1382,1375,1370,381]
  | 20 => [1423,1410,1399,1389,1381,1374,1369,1362,380]
  | 21 => [1398,1388,1380,1373,1368,1361,379]
  | 22 => [1379,1372,1367,1360,1345,378]
  | 23 => [1366,1359,1344,377]
  | 24 => [1343,1316,376]
  | 25 => [375]
  | 26 => [374]
  | 27 => [373]
  | 28 => [372]
  | 29 => [371]
  | 30 => [370]
  | 31 => [369]
  | 32 => [368]
  | 33 => [367]
  | 34 => [366]
  | 35 => [365]
  | 36 => [364]
  | 37 => [363]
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
  | 74 => [37]
  | _ => []


end ToroidalSide74Irreducible
end

section
namespace ToroidalSide74Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide74Irreducible
end

section
namespace ToroidalSide74Irreducible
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
end ToroidalSide74Irreducible
end

section
namespace ToroidalSide74Irreducible
private theorem gateBlocks_0_11 (b : ℕ) (low : 0 ≤ b) (high : b < 11) : gateBlock b=true := by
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

private theorem gateBlocks_11_22 (b : ℕ) (low : 11 ≤ b) (high : b < 22) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_0_22 (b : ℕ) (low : 0 ≤ b) (high : b < 22) : gateBlock b=true := by
  by_cases bound : b < 11
  · exact gateBlocks_0_11 b low bound
  · exact gateBlocks_11_22 b (by omega) high

private theorem gateBlocks_22_33 (b : ℕ) (low : 22 ≤ b) (high : b < 33) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_33_44 (b : ℕ) (low : 33 ≤ b) (high : b < 44) : gateBlock b=true := by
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

private theorem gateBlocks_22_44 (b : ℕ) (low : 22 ≤ b) (high : b < 44) : gateBlock b=true := by
  by_cases bound : b < 33
  · exact gateBlocks_22_33 b low bound
  · exact gateBlocks_33_44 b (by omega) high

private theorem gateBlocks_0_44 (b : ℕ) (low : 0 ≤ b) (high : b < 44) : gateBlock b=true := by
  by_cases bound : b < 22
  · exact gateBlocks_0_22 b low bound
  · exact gateBlocks_22_44 b (by omega) high

private theorem gateBlocks_44_55 (b : ℕ) (low : 44 ≤ b) (high : b < 55) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_55_66 (b : ℕ) (low : 55 ≤ b) (high : b < 66) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_44_66 (b : ℕ) (low : 44 ≤ b) (high : b < 66) : gateBlock b=true := by
  by_cases bound : b < 55
  · exact gateBlocks_44_55 b low bound
  · exact gateBlocks_55_66 b (by omega) high

private theorem gateBlocks_66_77 (b : ℕ) (low : 66 ≤ b) (high : b < 77) : gateBlock b=true := by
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

private theorem gateBlocks_77_89 (b : ℕ) (low : 77 ≤ b) (high : b < 89) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_66_89 (b : ℕ) (low : 66 ≤ b) (high : b < 89) : gateBlock b=true := by
  by_cases bound : b < 77
  · exact gateBlocks_66_77 b low bound
  · exact gateBlocks_77_89 b (by omega) high

private theorem gateBlocks_44_89 (b : ℕ) (low : 44 ≤ b) (high : b < 89) : gateBlock b=true := by
  by_cases bound : b < 66
  · exact gateBlocks_44_66 b low bound
  · exact gateBlocks_66_89 b (by omega) high

private theorem gateBlocks_0_89 (b : ℕ) (low : 0 ≤ b) (high : b < 89) : gateBlock b=true := by
  by_cases bound : b < 44
  · exact gateBlocks_0_44 b low bound
  · exact gateBlocks_44_89 b (by omega) high

private theorem gateBlocks_89_100 (b : ℕ) (low : 89 ≤ b) (high : b < 100) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_100_111 (b : ℕ) (low : 100 ≤ b) (high : b < 111) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_89_111 (b : ℕ) (low : 89 ≤ b) (high : b < 111) : gateBlock b=true := by
  by_cases bound : b < 100
  · exact gateBlocks_89_100 b low bound
  · exact gateBlocks_100_111 b (by omega) high

private theorem gateBlocks_111_122 (b : ℕ) (low : 111 ≤ b) (high : b < 122) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_111_134 (b : ℕ) (low : 111 ≤ b) (high : b < 134) : gateBlock b=true := by
  by_cases bound : b < 122
  · exact gateBlocks_111_122 b low bound
  · exact gateBlocks_122_134 b (by omega) high

private theorem gateBlocks_89_134 (b : ℕ) (low : 89 ≤ b) (high : b < 134) : gateBlock b=true := by
  by_cases bound : b < 111
  · exact gateBlocks_89_111 b low bound
  · exact gateBlocks_111_134 b (by omega) high

private theorem gateBlocks_134_145 (b : ℕ) (low : 134 ≤ b) (high : b < 145) : gateBlock b=true := by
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

private theorem gateBlocks_145_156 (b : ℕ) (low : 145 ≤ b) (high : b < 156) : gateBlock b=true := by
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

private theorem gateBlocks_134_156 (b : ℕ) (low : 134 ≤ b) (high : b < 156) : gateBlock b=true := by
  by_cases bound : b < 145
  · exact gateBlocks_134_145 b low bound
  · exact gateBlocks_145_156 b (by omega) high

private theorem gateBlocks_156_167 (b : ℕ) (low : 156 ≤ b) (high : b < 167) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_167_179 (b : ℕ) (low : 167 ≤ b) (high : b < 179) : gateBlock b=true := by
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

private theorem gateBlocks_156_179 (b : ℕ) (low : 156 ≤ b) (high : b < 179) : gateBlock b=true := by
  by_cases bound : b < 167
  · exact gateBlocks_156_167 b low bound
  · exact gateBlocks_167_179 b (by omega) high

private theorem gateBlocks_134_179 (b : ℕ) (low : 134 ≤ b) (high : b < 179) : gateBlock b=true := by
  by_cases bound : b < 156
  · exact gateBlocks_134_156 b low bound
  · exact gateBlocks_156_179 b (by omega) high

private theorem gateBlocks_89_179 (b : ℕ) (low : 89 ≤ b) (high : b < 179) : gateBlock b=true := by
  by_cases bound : b < 134
  · exact gateBlocks_89_134 b low bound
  · exact gateBlocks_134_179 b (by omega) high

private theorem gateBlocks_0_179 (b : ℕ) (low : 0 ≤ b) (high : b < 179) : gateBlock b=true := by
  by_cases bound : b < 89
  · exact gateBlocks_0_89 b low bound
  · exact gateBlocks_89_179 b (by omega) high

private theorem gateBlocks_179_190 (b : ℕ) (low : 179 ≤ b) (high : b < 190) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock179
  · exact gateBlock180
  · exact gateBlock181
  · exact gateBlock182
  · exact gateBlock183
  · exact gateBlock184
  · exact gateBlock185
  · exact gateBlock186
  · exact gateBlock187
  · exact gateBlock188
  · exact gateBlock189

private theorem gateBlocks_190_201 (b : ℕ) (low : 190 ≤ b) (high : b < 201) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock190
  · exact gateBlock191
  · exact gateBlock192
  · exact gateBlock193
  · exact gateBlock194
  · exact gateBlock195
  · exact gateBlock196
  · exact gateBlock197
  · exact gateBlock198
  · exact gateBlock199
  · exact gateBlock200

private theorem gateBlocks_179_201 (b : ℕ) (low : 179 ≤ b) (high : b < 201) : gateBlock b=true := by
  by_cases bound : b < 190
  · exact gateBlocks_179_190 b low bound
  · exact gateBlocks_190_201 b (by omega) high

private theorem gateBlocks_201_212 (b : ℕ) (low : 201 ≤ b) (high : b < 212) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_212_223 (b : ℕ) (low : 212 ≤ b) (high : b < 223) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock212
  · exact gateBlock213
  · exact gateBlock214
  · exact gateBlock215
  · exact gateBlock216
  · exact gateBlock217
  · exact gateBlock218
  · exact gateBlock219
  · exact gateBlock220
  · exact gateBlock221
  · exact gateBlock222

private theorem gateBlocks_201_223 (b : ℕ) (low : 201 ≤ b) (high : b < 223) : gateBlock b=true := by
  by_cases bound : b < 212
  · exact gateBlocks_201_212 b low bound
  · exact gateBlocks_212_223 b (by omega) high

private theorem gateBlocks_179_223 (b : ℕ) (low : 179 ≤ b) (high : b < 223) : gateBlock b=true := by
  by_cases bound : b < 201
  · exact gateBlocks_179_201 b low bound
  · exact gateBlocks_201_223 b (by omega) high

private theorem gateBlocks_223_234 (b : ℕ) (low : 223 ≤ b) (high : b < 234) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock233

private theorem gateBlocks_234_245 (b : ℕ) (low : 234 ≤ b) (high : b < 245) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_223_245 (b : ℕ) (low : 223 ≤ b) (high : b < 245) : gateBlock b=true := by
  by_cases bound : b < 234
  · exact gateBlocks_223_234 b low bound
  · exact gateBlocks_234_245 b (by omega) high

private theorem gateBlocks_245_256 (b : ℕ) (low : 245 ≤ b) (high : b < 256) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock245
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

private theorem gateBlocks_256_268 (b : ℕ) (low : 256 ≤ b) (high : b < 268) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock266
  · exact gateBlock267

private theorem gateBlocks_245_268 (b : ℕ) (low : 245 ≤ b) (high : b < 268) : gateBlock b=true := by
  by_cases bound : b < 256
  · exact gateBlocks_245_256 b low bound
  · exact gateBlocks_256_268 b (by omega) high

private theorem gateBlocks_223_268 (b : ℕ) (low : 223 ≤ b) (high : b < 268) : gateBlock b=true := by
  by_cases bound : b < 245
  · exact gateBlocks_223_245 b low bound
  · exact gateBlocks_245_268 b (by omega) high

private theorem gateBlocks_179_268 (b : ℕ) (low : 179 ≤ b) (high : b < 268) : gateBlock b=true := by
  by_cases bound : b < 223
  · exact gateBlocks_179_223 b low bound
  · exact gateBlocks_223_268 b (by omega) high

private theorem gateBlocks_268_279 (b : ℕ) (low : 268 ≤ b) (high : b < 279) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock278

private theorem gateBlocks_279_290 (b : ℕ) (low : 279 ≤ b) (high : b < 290) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_268_290 (b : ℕ) (low : 268 ≤ b) (high : b < 290) : gateBlock b=true := by
  by_cases bound : b < 279
  · exact gateBlocks_268_279 b low bound
  · exact gateBlocks_279_290 b (by omega) high

private theorem gateBlocks_290_301 (b : ℕ) (low : 290 ≤ b) (high : b < 301) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock290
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

private theorem gateBlocks_301_313 (b : ℕ) (low : 301 ≤ b) (high : b < 313) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock301
  · exact gateBlock302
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

private theorem gateBlocks_290_313 (b : ℕ) (low : 290 ≤ b) (high : b < 313) : gateBlock b=true := by
  by_cases bound : b < 301
  · exact gateBlocks_290_301 b low bound
  · exact gateBlocks_301_313 b (by omega) high

private theorem gateBlocks_268_313 (b : ℕ) (low : 268 ≤ b) (high : b < 313) : gateBlock b=true := by
  by_cases bound : b < 290
  · exact gateBlocks_268_290 b low bound
  · exact gateBlocks_290_313 b (by omega) high

private theorem gateBlocks_313_324 (b : ℕ) (low : 313 ≤ b) (high : b < 324) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock313
  · exact gateBlock314
  · exact gateBlock315
  · exact gateBlock316
  · exact gateBlock317
  · exact gateBlock318
  · exact gateBlock319
  · exact gateBlock320
  · exact gateBlock321
  · exact gateBlock322
  · exact gateBlock323

private theorem gateBlocks_324_335 (b : ℕ) (low : 324 ≤ b) (high : b < 335) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock324
  · exact gateBlock325
  · exact gateBlock326
  · exact gateBlock327
  · exact gateBlock328
  · exact gateBlock329
  · exact gateBlock330
  · exact gateBlock331
  · exact gateBlock332
  · exact gateBlock333
  · exact gateBlock334

private theorem gateBlocks_313_335 (b : ℕ) (low : 313 ≤ b) (high : b < 335) : gateBlock b=true := by
  by_cases bound : b < 324
  · exact gateBlocks_313_324 b low bound
  · exact gateBlocks_324_335 b (by omega) high

private theorem gateBlocks_335_346 (b : ℕ) (low : 335 ≤ b) (high : b < 346) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock345

private theorem gateBlocks_346_358 (b : ℕ) (low : 346 ≤ b) (high : b < 358) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock357

private theorem gateBlocks_335_358 (b : ℕ) (low : 335 ≤ b) (high : b < 358) : gateBlock b=true := by
  by_cases bound : b < 346
  · exact gateBlocks_335_346 b low bound
  · exact gateBlocks_346_358 b (by omega) high

private theorem gateBlocks_313_358 (b : ℕ) (low : 313 ≤ b) (high : b < 358) : gateBlock b=true := by
  by_cases bound : b < 335
  · exact gateBlocks_313_335 b low bound
  · exact gateBlocks_335_358 b (by omega) high

private theorem gateBlocks_268_358 (b : ℕ) (low : 268 ≤ b) (high : b < 358) : gateBlock b=true := by
  by_cases bound : b < 313
  · exact gateBlocks_268_313 b low bound
  · exact gateBlocks_313_358 b (by omega) high

private theorem gateBlocks_179_358 (b : ℕ) (low : 179 ≤ b) (high : b < 358) : gateBlock b=true := by
  by_cases bound : b < 268
  · exact gateBlocks_179_268 b low bound
  · exact gateBlocks_268_358 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 358) : gateBlock b=true := by
  by_cases bound : b < 179
  · exact gateBlocks_0_179 b low bound
  · exact gateBlocks_179_358 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 5716:=hi
  have group:=gateBlocks (i/16) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide74Irreducible
end

section
namespace ToroidalSide74Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 74 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 37 2 0 74

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 74 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 74 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=74) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 74 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 37 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide74Irreducible
end

section
namespace ToroidalSide74Irreducible
open ToroidalSide74Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=74 ∧ 0 < width (gateData id).cap 0 0)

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
  (enum 36 b b (74-b)).map (b::·)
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

private theorem byFirst_29_38 (b : ℕ) (low : 29 ≤ b) (high : b < 38) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_20_38 (b : ℕ) (low : 20 ≤ b) (high : b < 38) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 29
  · exact byFirst_20_29 b low bound
  · exact byFirst_29_38 b (by omega) high

private theorem byFirst_2_38 (b : ℕ) (low : 2 ≤ b) (high : b < 38) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 20
  · exact byFirst_2_20 b low bound
  · exact byFirst_20_38 b (by omega) high

private theorem byFirst_38_47 (b : ℕ) (low : 38 ≤ b) (high : b < 47) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first38
  · exact first39
  · exact first40
  · exact first41
  · exact first42
  · exact first43
  · exact first44
  · exact first45
  · exact first46

private theorem byFirst_47_56 (b : ℕ) (low : 47 ≤ b) (high : b < 56) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first47
  · exact first48
  · exact first49
  · exact first50
  · exact first51
  · exact first52
  · exact first53
  · exact first54
  · exact first55

private theorem byFirst_38_56 (b : ℕ) (low : 38 ≤ b) (high : b < 56) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 47
  · exact byFirst_38_47 b low bound
  · exact byFirst_47_56 b (by omega) high

private theorem byFirst_56_65 (b : ℕ) (low : 56 ≤ b) (high : b < 65) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first56
  · exact first57
  · exact first58
  · exact first59
  · exact first60
  · exact first61
  · exact first62
  · exact first63
  · exact first64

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

private theorem byFirst_56_75 (b : ℕ) (low : 56 ≤ b) (high : b < 75) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 65
  · exact byFirst_56_65 b low bound
  · exact byFirst_65_75 b (by omega) high

private theorem byFirst_38_75 (b : ℕ) (low : 38 ≤ b) (high : b < 75) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 56
  · exact byFirst_38_56 b low bound
  · exact byFirst_56_75 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 75) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 38
  · exact byFirst_2_38 b low bound
  · exact byFirst_38_75 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [74,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=74 ∧
        0 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide74Irreducible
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
namespace ToroidalSide74Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 74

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

end ToroidalSide74Strong
end

section
namespace ToroidalSide74Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 74 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [74,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[74,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [74,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide74Strong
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
namespace ToroidalSide74Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide74Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→74 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 74 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [74,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=74)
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
  change c.sum=74 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 74 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=74)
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

end ToroidalSide74Irreducible
end

section
namespace ToroidalSide74Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide74Strong
theorem shape74 (A : K→Finset K) (mass : (∑i,(A i).card)=74)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide74Irreducible
end
end ToroidalR8Vertical74

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H3 :=
  ToroidalR8Vertical74.ToroidalSide74Irreducible.shape74
