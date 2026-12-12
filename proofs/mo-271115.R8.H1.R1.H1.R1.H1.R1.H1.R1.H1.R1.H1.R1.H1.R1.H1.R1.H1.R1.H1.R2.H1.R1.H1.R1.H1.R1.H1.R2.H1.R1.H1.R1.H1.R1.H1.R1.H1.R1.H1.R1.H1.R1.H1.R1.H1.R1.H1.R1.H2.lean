import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 92 by 92 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical92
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
namespace ToroidalSide92Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (92*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 92+15 ∧ 3*(3*t+4*q) ≤ 92+8 ∧ 3*p+2*(3*t+4*q) ≤ 92+1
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

end ToroidalSide92Strong
end

section
namespace ToroidalSide92Irreducible
open ToroidalSide92Strong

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
  if word < 64 then 1 else if word < 4722366482869645213696 then 12 else 84

def width (word t q : ℕ) : ℕ :=
  if t < 12 ∧ t+12*q < spanCells word then (word >>> (6*(t+12*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=92-r-2*p-3*t-4*q
  [92-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=92-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 92 ∧ (q=0 ∨ bound < 92*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 92*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 92*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((92*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(92*(e:ℤ)-a*x)+(b:ℤ)*(92*f-a*y)+(c:ℤ)*(92*g-a*p)+(d:ℤ)*(92*k-a*t)+(u:ℤ)*(92*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=92-(a+rest.sum)-2*p-3*t-4*q
  let x:=92-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 92 ∧ (q=0 ∨ bound < 92*u) := of_decide_eq_true ok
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
  have sc : 92*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((92*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 92*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 92*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [92-a,a,0,0,0]) : Wins (a::rest) [92,0,0,0,0] := by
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
  change Wins rest [92-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=92)
    (later : ∀ f : ℕ, f ≤ b*a/92 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [92,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 92-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 92*f ≤ b*a := by
    change score 4 b [92-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((92*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [92-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [92-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [92] [92,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,92,0,0,0] = true)

def cellsOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) : Bool :=
  (List.range (spanCells word)).all (fun l =>
    (List.range (width word (l%12) (l/12))).all (fun p => test p (l%12) (l/12)))

private theorem cellOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) (ok : cellsOK word test=true)
    (p t q : ℕ) (fits : p < width word t q) : test p t q=true := by
  have ht : t < 12 ∧ t+12*q < spanCells word := by
    by_contra h
    simp only [width,if_neg h] at fits
    omega
  have all:=List.all_eq_true.mp ok (t+12*q) (List.mem_range.mpr ht.2)
  have rem : (t+12*q)%12=t := by omega
  have div : (t+12*q)/12=q := by omega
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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (11*p+((row.coeff >>> (16*(t+12*q)))%65536)))%2048)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (11*p+(((get i).coeff >>> (16*(t+12*q)))%65536)))%2048)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide92Irreducible

end

section
namespace ToroidalSide92Irreducible
set_option maxRecDepth 16000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,1,2,0),(1,2,3,0),(1,2,1,0),(1,1,1,11),(1,1,1,10),(1,2,2,0),(1,2,0,0),(1,1,1,5),(1,1,1,9),(1,1,1,12),(1,1,1,13),(1,1,1,6),(1,1,1,8),(1,1,1,7),(1,1,7,0),(1,1,1,14),(1,1,8,0),(1,1,1,15),(1,1,1,4),(1,2,1,10),(1,1,1,16),(1,2,1,11),(1,2,1,13),(1,2,1,12),(1,1,1,17),(1,2,1,8),(1,2,1,9),(1,1,1,18),(1,2,1,7),(1,2,1,14),(1,3,2,0),(1,1,9,0),(1,2,2,11),(1,2,2,10),(1,1,6,0),(1,2,8,0),(1,2,7,0),(1,2,1,5),(1,1,2,10),(1,2,1,6),(1,1,1,19),(1,2,2,12),(1,2,2,6),(1,1,1,20),(1,1,2,11),(1,1,2,9),(1,1,2,8),(1,2,1,15),(1,2,2,8),(1,2,2,9),(1,1,2,7),(1,1,2,13),(1,1,1,21),(1,2,3,12),(1,1,2,6),(1,1,5,0),(1,2,2,13),(1,1,2,12),(1,3,2,12),(1,2,3,10),(1,3,2,10),(1,1,1,22),(1,3,0,0),(1,2,3,13),(1,3,2,14),(1,2,1,4),(1,1,2,5),(1,1,1,23),(1,2,2,7),(1,1,2,14),(1,2,1,16),(1,2,3,11),(1,3,2,8),(1,3,2,6),(1,2,2,5),(1,3,3,0),(1,2,3,6),(1,1,1,24),(1,2,3,14),(1,1,1,25),(1,2,1,17),(1,2,6,0),(1,2,5,0),(1,1,10,0),(1,3,2,11),(1,3,2,15),(1,3,3,9),(1,2,9,0),(1,3,2,9),(1,3,2,17),(1,2,3,8),(1,2,2,14),(1,2,3,15),(1,2,3,9),(1,1,1,28),(1,3,3,11),(1,3,2,5),(1,1,1,29),(1,1,1,27),(1,3,2,19),(1,3,2,7),(1,2,2,15),(1,1,2,15),(1,3,2,13),(1,3,3,12),(1,3,2,16),(1,1,0,8),(2,3,14,0),(1,1,2,16),(1,2,3,17),(1,1,0,17),(1,1,1,26),(1,2,3,16),(1,1,1,34),(1,3,3,10),(1,3,3,6),(1,3,6,0),(2,3,12,0),(92,1,368,0),(180,290,650,0),(60,1,198,0),(88,100,274,0),(184,1,1012,0),(184,1,828,0),(43,66,1,0),(828,1012,1748,0),(1,2,1,18),(1,1,1,42),(1,3,2,21),(1,3,2,18),(1,1,0,5),(1,3,3,8),(1,2,3,5),(1,1,0,4),(1,1,4,0),(2,5,10,0),(1,2,10,0),(18252,30420,124489,0),(2,3,18,0),(2,3,16,0),(202,313,1066,0),(294,516,1221,0),(184,184,828,0),(334,556,1280,0),(294,544,1280,0),(256,608,1328,0),(254,317,1118,0),(177,250,783,0),(682,794,2723,0),(376,626,1352,0),(477,474,1765,0),(877,899,3240,0),(249,295,967,0),(910,921,2897,0),(250,372,848,0),(1210,1140,3929,0),(910,921,2805,0),(276,552,1012,0),(552,920,1840,0),(136,229,522,0),(322,567,1191,0),(552,920,2024,0),(494,656,1758,0),(247,317,1194,0),(334,501,1283,0),(201,355,851,0),(196,390,784,0),(356,316,1408,0),(545,891,2073,0),(21,1,88,0),(77,107,373,0),(56,121,282,0),(185,245,764,0),(126,138,481,0),(130,141,510,0),(75,75,265,0),(157,207,605,0),(74,105,256,0),(138,153,453,0),(93,87,339,0),(236,235,701,0),(128,161,466,0),(178,187,650,0),(40,1,172,0),(52,69,294,0),(73,80,338,0),(137,132,543,0),(33,52,151,0),(179,194,701,0),(69,102,279,0),(33,50,116,0),(217,205,642,0),(175,165,536,0),(104,106,341,0),(122,158,405,0),(258,241,809,0),(27,1,169,0),(46,23,230,0),(126,193,548,0),(20,1,76,0),(73,95,365,0),(38,46,179,0),(41,71,193,0),(58,100,281,0),(112,145,472,0),(149,207,567,0),(59,111,229,0),(225,214,679,0),(85,143,278,0),(119,162,392,0),(297,343,916,0),(244,242,723,0),(350,337,1070,0),(29,18,164,0),(103,134,474,0),(33,58,183,0),(92,92,368,0),(67,107,215,0),(96,197,355,0),(97,139,333,0),(119,165,353,0),(181,201,573,0),(92,137,277,0),(176,192,654,0),(27,46,108,0),(103,127,344,0),(26,50,104,0),(151,226,517,0),(29,21,116,0),(205,304,698,0),(96,147,339,0),(313,482,1616,0),(240,380,1156,0),(206,390,1181,0),(26,1,236,0),(156,180,654,0),(32,1,232,0),(224,524,1218,0),(322,349,1376,0),(156,288,776,0),(294,678,1261,0),(202,184,790,0),(728,788,2972,0),(612,702,2239,0),(235,265,847,0),(139,195,455,0),(1138,1178,3510,0),(233,296,770,0),(1022,870,3047,0),(170,34,730,0),(452,665,2021,0),(480,664,2012,0),(16,1,108,0),(81,284,595,0),(225,133,933,0),(246,394,1083,0),(246,369,798,0),(404,482,1724,0),(563,659,2247,0),(148,1,504,0),(410,505,1366,0),(417,663,1497,0),(780,1004,2564,0),(52,108,184,0),(254,262,782,0),(446,722,2060,0),(194,108,927,0),(492,536,2258,0),(198,242,836,0),(489,522,1581,0),(144,188,568,0),(213,255,776,0),(196,387,782,0),(536,730,1691,0),(277,516,974,0),(912,944,2776,0),(250,290,920,0),(159,252,423,0),(46,1,253,0),(41,110,303,0),(138,230,644,0),(301,552,1296,0),(276,460,1242,0),(145,181,725,0),(196,184,858,0),(223,323,963,0),(92,1,460,0),(281,330,1153,0),(138,230,598,0),(386,556,1164,0),(524,697,2004,0),(404,602,1509,0),(234,366,868,0),(67,145,279,0),(279,442,1000,0),(372,388,1124,0),(43,63,205,0),(552,690,1840,0),(399,509,1463,0),(376,441,1316,0),(107,138,536,0),(393,488,1827,0),(105,198,507,0),(98,232,408,0),(110,216,542,0),(321,299,1297,0),(372,446,1445,0),(177,240,662,0),(101,180,404,0),(524,740,1649,0),(202,353,701,0),(46,1,184,0),(39,78,154,0),(13,19,1,0),(100,140,360,0),(434,590,1347,0),(570,747,1803,0),(170,189,592,0),(86,170,425,0),(244,309,952,0),(81,135,330,0),(117,163,416,0),(80,101,1,0),(411,570,1233,0),(404,563,1212,0),(227,335,659,0),(425,680,1355,0),(46,92,161,0),(148,214,1,0),(301,423,716,0),(516,860,1992,0),(209,401,1094,0),(434,513,1886,0),(186,406,1098,0),(566,798,2593,0),(540,980,2280,0),(151,377,735,0),(316,628,1440,0),(460,736,1656,0),(186,223,848,0),(460,736,1840,0),(382,519,1456,0),(295,502,1092,0),(342,513,1150,0),(552,920,1932,0),(289,399,1101,0),(19,26,1,0),(460,644,1472,0),(168,320,1,0),(1104,1472,3496,0),(415,515,1337,0),(373,559,1119,0),(207,299,828,0),(327,591,1760,0),(368,607,1509,0),(855,1368,2914,0),(460,644,1,0),(354,515,938,0),(232,362,789,0),(214,307,716,0),(177,299,476,0),(314,450,1036,0),(316,456,888,0),(336,736,1328,0),(332,450,1110,0),(224,270,1,0),(131,205,410,0),(531,952,1428,0),(789,1052,2174,0),(711,993,2133,0),(552,736,1656,0),(552,736,1,0),(671,891,1609,0),(941,1294,2574,0),(69,92,1,0),(115,161,414,0),(185,231,610,0),(106,161,424,0),(135,158,481,0),(126,222,504,0),(46,46,184,0),(98,131,326,0),(230,368,805,0),(19,36,69,0),(22,29,1,0),(206,287,618,0),(92,138,322,0),(203,284,609,0),(56,75,168,0),(183,277,566,0),(28,62,99,0),(40,63,1,0),(161,230,345,0),(272,445,853,0),(700,932,2044,0),(250,389,778,0),(828,1288,2668,0),(136,140,412,0),(184,230,1,0),(332,516,920,0),(368,552,1104,0),(208,335,552,0),(556,616,1764,0),(696,970,2060,0),(350,490,1035,0),(460,644,1104,0),(441,603,1195,0),(523,819,1490,0),(138,184,1,0),(81,122,203,0),(276,368,690,0),(742,1090,3638,0),(920,1380,4140,0),(372,698,1638,0),(247,390,1032,0),(339,471,1651,0),(374,664,1854,0),(244,350,940,0),(1187,1585,4058,0),(406,572,1772,0),(469,784,2100,0),(372,502,1500,0),(460,736,1748,0),(920,1196,1,0),(226,401,1213,0),(71,154,386,0),(174,242,975,0),(599,799,1819,0),(70,144,420,0),(516,463,1872,0),(140,322,879,0),(134,180,1,0),(320,440,990,0),(394,626,1638,0),(212,305,963,0),(338,444,1228,0),(185,321,923,0),(708,844,2849,0),(366,550,1610,0),(601,784,1980,0),(553,799,2120,0),(275,442,1105,0),(501,835,2393,0),(501,835,2652,0),(801,1074,3402,0),(175,316,1026,0),(151,270,735,0),(1002,1480,4459,0),(270,578,1368,0),(758,1034,3152,0),(1605,2106,5655,0),(342,736,1630,0),(555,1000,2647,0),(172,256,717,0),(501,802,2004,0),(324,536,1,0),(1292,1624,4078,0),(1166,1556,3883,0),(868,1295,3507,0),(767,1142,3068,0),(363,665,1648,0),(388,649,1492,0),(300,533,1034,0),(693,794,1003,0),(799,1090,1003,0),(917,1234,1509,0),(1550,2130,2176,0),(917,1184,1095,0),(1240,1700,1507,0),(2517,4088,3753,0),(655,1372,930,0),(56250,78750,75,731851),(50625,67500,75,642601),(42975,64500,85950,569926),(2096,2764,2230,0),(2419,3311,3311,0),(2024,2760,2944,0),(3068,4272,2657,0),(56250,78750,75,736951),(31050,48300,74775,422026),(29700,51975,53550,408001),(31050,47250,57600,413101),(33750,75,78750,466651),(1,1,0,16),(214,304,1011,0),(179,240,663,0),(103,180,484,0),(86,137,352,0),(55,35,171,0),(74,123,298,0),(371,438,1430,0),(206,266,736,0),(48,65,177,0),(9,17,37,0),(187,222,570,0),(101,133,370,0),(105,169,419,0),(61,81,1,0),(2204,3192,76,25537),(229,360,627,0),(96,164,254,0),(2736,3800,76,31617),(420,660,60,6241),(187,301,300,0),(12996,18772,76,154433),(3572,4864,76,41345),(2700,3600,60,39841),(237,342,314,0),(383,560,688,0),(10564,12768,76,122513),(10488,13680,76,122209),(20900,30248,25992,244721),(15580,22572,25080,183921),(3268,5396,5396,38913),(4500,6300,60,67201),(4920,7260,7620,73441),(158,230,261,0),(285,432,536,0),(12996,17328,76,155041),(10260,13452,76,120385),(23180,33060,24092,277553),(4028,6080,3724,47425),(1800,2400,60,26881),(4980,7020,6900,74401),(445,508,437,0),(622,1031,959,0),(12996,17328,76,155953),(12996,18772,25992,159905),(5244,76,11628,66577),(6060,8280,7020,90481),(9000,12600,12600,134401),(3600,3600,6000,53761),(445,509,456,0),(150,195,153,0),(464,645,638,0),(705,1070,931,0),(448,807,492,0),(253,634,400,0),(12996,17328,76,156865),(9804,12996,76,116737),(12996,18772,25992,161121),(6300,7200,60,94081),(676,1014,2106,0),(1527,1998,4594,0),(586,746,2040,0),(785,1256,3123,0),(280,444,1250,0),(937,1313,3916,0),(194,386,870,0),(247,406,1147,0),(232,320,865,0),(66,129,282,0),(154,93,509,0),(184,368,736,0),(17248,25410,77,182491),(9779,21098,50435,115501),(22253,21483,89551,237931),(9548,7546,36190,108571),(1236,1380,3458,0),(1217,1629,4174,0),(588,695,1786,0),(636,879,2082,0),(268,493,1014,0),(184,1,644,0),(12166,17325,70070,140911),(20405,30646,88011,229846),(16247,17710,67452,188266),(814,1198,2510,0),(45,66,161,0),(1324,2106,4220,0),(390,692,1346,0),(35574,53361,77,384616),(18095,25872,56210,199816),(118,154,1,0),(725,868,1348,0),(1218,1696,3099,0),(499,718,1584,0),(29799,44429,77,324556),(272,296,1,0),(713,856,1333,0),(31878,40425,77,339571),(41503,59290,77,450451),(7688,11532,62,104161),(756,885,690,0),(1264,1642,1724,0),(1696,2506,3100,0),(1392,2261,2698,0),(38962,49357,77,416956),(40502,55132,77,436591),(24563,38577,44121,277201),(19220,30752,62,265051),(15376,23064,30752,210181),(1000,1137,1029,0),(1702,2314,2448,0),(1110,1636,1805,0),(11011,15631,77,123586),(47432,59290,77,508201),(42658,59367,44506,470086),(94864,136367,130438,1039501),(3410,5394,62,47431),(23188,35836,27404,316201),(10602,15500,21204,146011),(637,851,912,0),(17787,23716,77,197506),(83160,113267,64449,913606),(74305,104874,91784,813121),(26908,38440,62,371071),(12028,19096,11408,165541),(24118,33046,41850,330151),(1878,2431,1706,0),(1272,1782,1378,0),(196,307,280,0),(830,1365,1075,0),(968,2001,1388,0),(170,340,253,0),(11396,16016,77,129361),(61138,77847,75845,669901),(119889,166012,61446,1295911),(129745,189266,165319,1425271),(26908,30752,62,364561),(23808,33108,20088,323641),(15004,22134,20398,205531),(1,3,3,19),(136,210,1,0),(617,804,2028,0),(213,303,786,0),(549,785,2104,0),(404,633,1616,0),(383,574,1425,0),(15210,24336,76050,163801),(6162,10764,35334,67705),(5148,8814,22932,57331),(122,194,1,0),(339,545,1150,0),(525,858,1862,0),(15210,24336,60840,161617),(148,176,1,0),(229,328,411,0),(495,736,1359,0),(265,375,685,0),(421,727,1040,0),(391,610,1221,0),(4290,6318,78,43681),(14196,23088,44460,150697),(5850,9750,17238,63883),(3744,3822,11154,40951),(523,743,1080,0),(605,864,1440,0),(688,1123,1649,0),(238,396,634,0),(9828,15912,78,103741),(31278,48438,63414,325417),(26676,44304,65364,285013),(510,682,662,0),(342,490,503,0),(811,1118,1431,0),(66,120,171,0),(10998,17082,78,115753),(18252,24336,78,181273),(18798,26364,48594,194377),(23010,39624,45786,246793),(5120,8192,64,64513),(818,1036,1133,0),(463,724,604,0),(7722,10374,78,79171),(1872,2340,78,18565),(29796,40170,50388,305761),(10764,16146,19734,113023),(14336,20480,64,178753),(150,50,700,2465),(408,508,616,0),(342,518,380,0),(213,284,409,0),(215,322,361,0),(24336,30420,78,245701),(12168,15210,78,121213),(45630,63882,54756,471745),(48516,69654,47268,495223),(16302,31200,22074,176905),(51714,82134,85176,543271),(7168,10240,64,90049),(5952,9408,5824,74817),(9344,15040,14976,117825),(300,1200,1700,5265),(730,811,598,0),(572,742,470,0),(1032,1472,1218,0),(1286,1952,1640,0),(435,655,621,0),(920,1518,1288,0),(27378,36504,78,286651),(23556,27378,78,233689),(19968,26442,39936,207481),(51324,69966,39936,517609),(33228,60216,49842,357085),(40560,69420,62088,425881),(16384,20480,64,204289),(21888,30976,13312,270593),(19840,27008,32384,247297),(550,50,2350,9479),(322,414,1,0),(698,885,1820,0),(630,844,1878,0),(669,1124,2221,0),(341,529,1176,0),(1142,1870,4108,0),(920,1472,3220,0),(744,1280,2671,0),(644,1104,2300,0),(32311,46531,79,299885),(31126,50718,129086,310155),(31205,49928,124820,307074),(37446,62410,131061,377937),(6241,79,24964,67783),(362,450,1,0),(829,1029,1750,0),(828,1012,1932,0),(606,777,1607,0),(816,1272,2352,0),(37446,56169,79,354316),(31205,49928,93615,305020),(170,214,1,0),(1012,1288,1932,0),(806,1168,1590,0),(1331,1980,3219,0),(650,1004,1824,0),(33417,44635,79,308101),(64543,99935,136433,622363),(67782,108704,170087,667551),(1012,1196,1288,0),(1326,1820,1911,0),(1118,1381,2002,0),(1959,2682,3348,0),(1048,1840,2018,0),(881,1400,2124,0),(37446,49928,79,347127),(35313,55537,92272,348154),(21780,34848,66,249679),(644,736,1288,0),(759,923,1129,0),(847,998,1806,0),(1737,2316,2709,0),(240,340,435,0),(1157,1820,2213,0),(49928,62410,79,462151),(7821,9085,79,69837),(37288,52298,67782,357397),(56643,85004,75603,542257),(95906,143859,147414,917112),(84846,135722,135880,815439),(15246,21780,66,172459),(477,3975,4452,8269),(1006,1252,1387,0),(1922,2467,2463,0),(1060,1596,1745,0),(1414,2136,2484,0),(26228,35708,79,250589),(17222,19513,79,153024),(34839,48111,63674,334803),(61699,89112,96380,594634),(112496,168744,159422,1078351),(100014,166690,163293,979759),(8448,11484,66,95239),(33132,49698,27258,374089),(52272,87120,87120,604033),(1431,53,5671,21386),(126,186,318,0),(110,157,314,0),(800,1200,80,6961),(84,99,1,0),(72,107,153,0),(258,344,523,0),(200,280,482,0),(169,262,379,0),(241,413,631,0),(150,254,358,0),(7520,9440,80,62401),(4480,6800,8400,39361),(365,450,561,0),(127,167,219,0),(307,426,561,0),(22,39,55,0),(19,1,46,0),(3680,4640,80,30721),(13280,18240,24800,114241),(229,271,423,0),(107,143,174,0),(155,216,301,0),(12800,16000,80,109921),(16160,21120,18560,137761),(20800,30000,26000,180721),(5200,7920,8480,46081),(9120,14800,15760,81601),(4964,7548,68,51409),(198,219,310,0),(190,243,291,0),(43,59,80,0),(82,179,164,0),(6400,8000,80,55201),(13520,17120,14960,114721),(13040,17920,14240,112081),(19840,29440,28800,174721),(16640,26560,27600,149281),(6460,8568,68,65281),(352,1848,44,5689),(552,644,1,0),(697,871,1476,0),(626,820,1208,0),(555,708,1263,0),(729,933,1905,0),(401,623,981,0),(346,610,903,0),(19683,26244,81,151471),(32805,45927,78732,259282),(1224,1448,2128,0),(1215,1663,1878,0),(927,1179,1799,0),(1230,1665,2383,0),(12960,19197,81,105139),(39366,52488,81,304723),(10935,15147,23976,86428),(4425,5369,59,46080),(215,256,461,0),(1273,1669,1846,0),(2024,2852,3680,0),(1442,2331,2699,0),(28674,31023,81,211168),(54918,69741,87723,425899),(64152,87723,94527,505198),(10500,16030,70,97791),(2537,4071,59,27259),(466,647,787,0),(438,720,782,0),(288,431,575,0),(2788,4592,82,21321),(7052,9348,82,49201),(25256,34686,36654,179581),(23698,34850,48790,174251),(26,42,1,0),(117,255,112,0),(276,368,1,0),(375,607,199,0),(1925,4748,1557,0),(592,926,1,0),(653,1843,690,0),(305,405,315,0),(874,1932,713,0),(663,1863,428,0),(45,97,93,0),(2996,7186,3006,0),(1153,1464,1291,0),(449,517,340,0),(539,806,203,0),(617,1641,443,0),(17686,31228,74,289045),(10360,17168,74,165169),(12358,28046,18352,207793),(1,2,2,17),(1,1,1,30),(1672,2174,2933,0),(2134,2483,1745,0),(1343,1785,1400,0),(1246,1551,1121,0),(1352,2056,1304,0),(1055,1903,818,0),(3193,7549,2549,0),(56250,90000,75,838951),(47325,69600,75,682126),(9075,15000,11325,133876),(28425,53025,26250,422026),(121875,286875,106875,1853851),(29925,64125,30150,448801),(1,2,2,16),(97500,240750,79500,1438201),(13950,44100,11925,205276),(17625,17550,46950,271576),(9975,9975,24900,149176),(222,271,204,0),(403,470,331,0),(269,296,297,0),(271,382,232,0),(192,313,192,0),(376,947,435,0),(192,422,148,0),(201,800,367,0),(161,897,299,0),(9348,14972,76,130721),(7220,10108,76,95761),(9652,12692,76,124033),(9652,14668,6536,128897),(3116,5548,2736,42865),(14896,36556,12616,207329),(17480,40280,13680,240161),(18012,49856,16492,248065),(7448,4864,18620,103969),(5396,76,13908,78433),(1,1,1,35),(949,1203,487,0),(3093,4181,2462,0),(1190,1457,1051,0),(300,448,288,0),(362,939,626,0),(1064,4356,2178,0),(644,2208,1104,0),(494,2484,828,0),(25718,43274,77,341881),(17402,24332,77,214831),(14476,17710,77,168631),(13706,21560,23716,175561),(15477,20636,14091,183646),(51282,79618,26488,626011),(47971,89320,48125,613306),(146839,351197,79079,1884961),(76692,164087,54131,970201),(96327,294448,54362,1240471),(14938,38885,13937,192886),(15323,35035,37191,210211),(26488,14476,65373,349966),(2914,62,10106,50296),(1137,1365,682,0),(613,692,743,0),(236,339,216,0),(57,107,55,0),(253,591,444,0),(170,630,555,0),(99,334,224,0),(157,789,349,0),(19578,28080,78,228229),(30420,36504,78,329785),(20124,23088,78,211849),(13026,18330,12324,147421),(27378,33462,27378,292657),(33618,49218,12948,372919),(15990,21996,15990,175813),(37206,64350,22698,426427),(94302,246402,76050,1129129),(57798,136890,48672,682501),(1600,64,4992,24711),(8000,8000,24256,121031),(1,3,2,20),(2870,3367,1771,0),(3030,3900,2620,0),(777,1229,777,0),(1518,3300,2772,0),(644,1380,920,0),(592,3081,942,0),(361,1725,575,0),(40685,67545,49059,455989),(58223,64701,68414,564851),(56169,62410,56169,535068),(65333,85952,34286,650092),(41712,52140,37525,408747),(47084,72364,56169,496042),(219699,385362,140146,2280968),(193471,461834,149784,2119729),(72759,158079,59171,783602),(52140,158079,105386,628525),(6468,9108,66,80653),(26664,41646,1122,332047),(44418,81774,40920,572287),(13596,43560,66,174175),(1,3,3,18),(1219,3498,17278,31097),(1696,53,7632,30369),(8480,8480,37259,148877),(2160,8880,40,53119),(5960,25520,40,152972),(120,40,1080,3160),(1,1,1,52),(1,1,1,51),(716,889,508,0),(488,545,392,0),(49,68,52,0),(281,537,358,0),(191,558,279,0),(146,699,233,0),(179,947,265,0),(188,825,265,0),(92,759,253,0),(1,1,0,9),(7600,10560,11200,72721),(3520,3760,2240,29761),(26320,37920,22640,246001),(18880,32000,13360,179761),(2960,11440,5920,33121),(2992,3808,68,32641),(3468,4624,68,37945),(2312,3604,680,26113),(10880,14960,2380,117301),(7480,12512,5848,84865),(6392,16184,5372,75073),(1,3,3,14),(2744,8624,8624,42925),(4872,17024,11312,76669),(616,56,2408,9457),(1232,2464,4760,18865),(616,1232,2408,9457),(2296,56,8960,35677),(176,616,44,3505),(132,484,44,2725),(308,1100,44,6433),(1760,6908,1760,34381),(1628,6644,1628,33073),(704,3476,704,13777),(352,44,2464,7297),(352,352,2420,7165),(32,224,32,1021),(160,32,2624,5209),(1,1,1,33),(558,787,549,0),(685,1218,812,0),(1128,3076,1538,0),(479,2202,734,0),(247,1012,308,0),(567,2283,810,0),(623,2427,809,0),(238,1746,582,0),(137295,166212,94689,1100386),(45927,52488,45927,362638),(82296,122067,49977,684289),(84888,144504,55566,718147),(45846,116640,77760,454411),(27783,123120,49653,286012),(12312,44550,22275,125632),(28026,138753,46251,274429),(32900,33740,70,301841),(29820,34790,4550,277971),(5880,7350,12740,56981),(14000,15750,2450,125511),(69160,96530,55580,666821),(70420,118440,55440,699161),(50540,111720,37520,519751),(6720,43750,35000,107801),(3776,59,12390,49369),(11328,11328,36403,145421),(11328,5664,35105,140229),(3422,14809,22774,57806),(10679,59,35105,140240),(10679,10679,34456,137644),(8880,28032,8880,139976),(4176,13776,8352,68707),(7824,25920,7824,129438),(7104,27504,3552,109869),(6576,26976,6576,107768),(5328,48,29616,88738),(1776,5328,10080,30130),(5328,5328,28560,85570),(4800,48,28032,83997),(4810,20794,37,103841),(629,2886,37,14312),(1924,10619,3848,42373),(1924,37,22422,44793),(1924,1924,22015,43979),(130,26,5174,5160),(1361,1554,1177,0),(838,1573,934,0),(527,765,534,0),(281,684,342,0),(248,1042,521,0),(310,1272,546,0),(345,1255,605,0),(442,1809,603,0),(119,888,296,0),(16,116,38,0),(72078,92742,42722,519471),(26240,42886,18614,200081),(12136,26732,19926,105781),(14842,61992,30996,141451),(14022,60352,30176,138991),(15170,45428,24190,135301),(16892,50512,25338,151291),(7216,39606,11398,64781),(14596,67404,22468,132021),(2132,82,7052,21001),(22968,33264,22032,200161),(33696,38880,18144,267841),(40104,58248,27216,339841),(35064,67392,23184,311401),(216,2160,2736,4681),(4536,13104,22176,55511),(5952,7130,62,56421),(9982,14136,14260,98891),(4898,22568,22568,70681),(3596,21948,16492,49961),(12772,64356,50716,172981),(1092,3692,2184,14601),(4108,13572,4108,54131),(1924,6552,1924,26061),(1092,52,4992,14851),(3276,3276,14612,43711),(3276,3276,14352,42931),(832,5772,5772,14821),(2236,16796,16796,43681),(1508,52,7072,21101),(1508,3016,7072,21101),(168,588,42,2781),(126,462,42,2161),(294,1050,42,5111),(2688,10962,2688,43721),(2478,10542,2478,42051),(168,42,1512,2961),(672,1344,5922,11781),(336,672,2982,5901),(1134,42,11172,22291),(704,4032,32,16041),(32,32,832,811),(352,352,8672,8651),(618,746,676,0),(253,1655,928,0),(108,814,596,0),(208,1344,450,0),(83747,99932,54780,529624),(117611,154712,87648,758953),(19007,51128,26228,149401),(10292,45484,16019,80677),(9545,54365,24485,89641),(9296,37599,12699,74701),(3901,48721,18841,44821),(41292,52170,23680,295705),(15540,18352,10804,108559),(74888,118104,63344,566101),(76960,163540,130832,649351),(19758,58386,34780,173827),(11470,48692,44030,115948),(33300,193880,77552,315685),(5624,74,34040,68005),(5135,6565,7410,42706),(15535,18265,18590,124021),(36855,56615,32760,314731),(6435,36790,24050,73171),(25350,112450,73645,273196),(11700,61750,38545,138646),(12350,102895,60320,151570),(2632,56,9800,29260),(2632,2632,9632,28756),(2632,2632,9464,28252),(1064,7504,7504,16129),(392,4816,4816,8569),(112,3640,3640,5545),(224,56,896,2557),(2464,2464,9128,27253),(3920,27944,19936,53929),(3416,29176,21728,54937),(2296,56,8792,26254),(1786,5969,7144,23725),(6721,21620,6721,86338),(3149,10622,6298,42355),(188,47,1316,2557),(3572,3572,23735,47395),(3572,1786,22889,45703),(2726,18095,23735,46108),(2444,14993,22795,43147),(3149,47,22889,45712),(3149,3149,22466,44866),(2303,25568,25568,46531),(4408,17480,38,69805),(4066,16796,38,67078),(1102,38,19190,19162),(1102,1102,18848,18820),(1102,1102,18506,18478),(76,1786,3838,3079),(760,38,18164,18145),(760,760,17822,17803),(181,215,210,0),(206,527,313,0),(36,192,158,0),(14,93,77,0),(14,85,43,0),(17,99,34,0),(1,1,103,0),(32088,36456,21840,174721),(6216,14364,8400,43345),(8736,13020,8736,51913),(8904,21084,11928,60481),(4116,18396,6132,28561),(1932,11256,3108,14785),(3612,17388,5796,27553),(3276,14028,4368,24361),(1092,13860,4620,10585),(2772,29988,9996,27217),(31160,36936,16720,190305),(12008,19304,12160,80561),(13300,23180,18620,91961),(14972,36860,22116,109745),(2432,17024,5472,20673),(2584,13224,6156,22041),(836,76,4028,7969),(684,9652,5168,8969),(3264,3876,4148,22577),(11220,13396,10472,75753),(5032,18632,15912,48145),(2040,12512,10744,21537),(1360,9588,5508,14145),(68,68,2380,2369),(1740,2340,60,13801),(2340,60,7140,21265),(780,2340,2460,7225),(2340,2340,6900,20545),(1980,7260,7260,19801),(1860,8820,8820,20881),(1740,8580,8580,20521),(1620,6540,6540,18001),(2220,60,6780,20193),(2220,2220,6660,19833),(1860,11820,7260,19921),(840,6780,3540,10201),(1500,11100,6900,19201),(2100,60,6420,19121),(1740,21060,7020,19321),(572,52,3068,6049),(572,572,3016,5945),(572,572,2964,5841),(1404,6188,9984,17161),(52,988,2132,1665),(1196,5772,9256,16121),(104,52,624,1169),(520,520,2860,5641),(416,3068,3276,5721),(52,1040,1040,1353),(468,52,2756,5441),(44,176,44,577),(132,44,1716,1681),(396,396,4972,4937),(396,396,4884,4849),(308,1716,5764,4841),(836,4796,14388,13553),(308,44,4796,4769),(308,308,4708,4681),(44,836,1452,1233),(843,1065,935,0),(299,1411,750,0),(356,1584,738,0),(328,1740,870,0),(300,1500,750,0),(218,1086,362,0),(15,1,365,0),(4,267,267,0),(1,428,428,0),(41990,51170,36550,203491),(35020,115090,35445,195161),(1955,48705,16235,30941),(31450,109140,36380,186831),(29665,127245,42415,195161),(30090,90525,30175,176121),(32640,96900,32385,192781),(14535,110925,33745,96391),(255,15300,7225,8926),(3655,39355,15555,35701),(65832,65832,32526,324871),(83304,82212,54756,409501),(133848,158184,85176,693421),(96018,96018,62868,470653),(49920,70668,59904,278461),(65754,134082,79482,392575),(84708,169416,100932,502867),(1,2,3,7),(20124,93756,42744,137593),(28080,125970,53118,193285),(25428,126516,47112,184549),(27300,100386,42666,184549),(7800,78,29016,57933),(6708,67860,33930,61153),(5616,57954,27924,55147),(15549,20235,24282,92443),(17750,96205,53250,133736),(20306,111470,55735,157053),(18318,117576,58788,158047),(16330,102524,49061,145125),(781,71,12993,12972),(213,10011,10011,8947),(71,7242,7526,6959),(19200,19840,64,116481),(4864,6272,3072,30913),(9216,15552,6720,61825),(18304,77376,51584,145601),(16960,80832,53888,144705),(15616,68928,45952,133953),(14272,75456,50304,136641),(2176,29760,9920,21057),(1472,23936,6016,16577),(3008,44544,14848,38529),(5700,57,23598,47097),(5700,5700,23199,46299),(1140,2850,4845,9591),(14706,48393,68913,130474),(13908,42921,69597,125287),(13110,40641,62928,119302),(12312,41154,64809,117307),(5301,57,22401,44710),(1767,5301,7638,15184),(4503,27246,27246,45487),(2052,12141,12141,21547),(3705,25650,25650,43891),(4902,57,21204,42323),(1368,19266,8607,15163),(3306,43149,22401,41497),(2150,50,20350,20308),(2150,2150,20000,19958),(2150,2150,19650,19608),(1350,7050,21150,15751),(5050,20000,60000,54951),(2350,10900,32700,28001),(1800,50,19300,19265),(1800,1800,18950,18915),(2900,19100,38200,36751),(2550,18450,38600,36051),(1450,50,18250,18222),(550,11250,11250,10151),(28,113,39,0),(13,1,160,0),(10,199,199,0),(1,67,67,0),(4,187,187,0),(6622,16942,6536,32509),(2666,18920,8084,16255),(2408,16942,7654,15739),(2150,17888,7396,15739),(1892,15910,6880,14965),(53440,60160,53440,234001),(2000,18880,9440,14881),(1760,15200,7600,13441),(1520,17920,8960,14881),(20942,28120,28120,102121),(10360,45584,24272,60865),(3922,19906,11396,25309),(11100,55352,27676,71929),(4292,24124,10730,29749),(9324,44104,25012,64825),(1184,74,11840,11809),(962,14060,14060,13099),(740,13024,13394,12655),(68,1632,2312,1429),(3468,12104,11152,23053),(1632,6324,4488,11017),(1020,4488,5848,8365),(1428,5440,4896,10405),(1768,13804,5780,12037),(1564,13396,5508,11833),(1360,12172,3876,10813),(1156,12580,4964,11425),(1240,1426,62,6697),(6572,9362,496,36457),(868,62,2852,5593),(1736,3472,5642,11173),(62,1736,434,757),(1550,6882,6448,11347),(744,2604,4278,5581),(1426,6634,6386,11347),(682,3348,4340,5953),(1302,3410,5208,9115),(3286,62,10664,21223),(3286,3286,10478,20851),(2914,13702,13702,21577),(2728,13330,13330,21205),(2542,12958,12958,20833),(2356,12586,12586,20461),(1550,62,5084,10069),(682,8122,3038,5395),(1178,11594,6386,10417),(124,4588,1798,2605),(1400,56,9968,9919),(1400,1400,9800,9751),(280,1400,2240,2191),(1232,4424,10808,9577),(392,2408,4872,3697),(1120,3080,9688,8569),(1064,4088,10136,9073),(616,56,4760,4717),(616,1232,4760,4717),(1064,5152,10304,9241),(392,3248,6496,4537),(112,1288,2576,1681),(1064,56,8960,8923),(896,10136,10136,9241),(37,1,271,0),(8,157,157,0),(27,342,342,0),(11,162,142,0),(5829,46197,15399,28711),(8091,47241,18444,39151),(14877,71949,22881,66991),(1131,13833,8004,10441),(9348,56908,28454,47561),(8528,47314,22058,43051),(7708,53628,26814,45921),(539,77,3542,3501),(2849,25949,25949,23101),(1232,13937,15169,12706),(6336,44712,14904,32041),(11592,71712,23904,60121),(5256,42552,14184,32041),(6968,43818,20167,36851),(6298,39329,21239,36181),(1178,62,6262,6206),(3534,3534,18352,18296),(3534,3534,18042,17986),(1612,4278,19282,9611),(9362,19964,59892,50531),(4526,11594,34782,25731),(3224,62,17732,17681),(3224,3224,17422,17371),(5828,18352,36704,33791),(5518,19654,39308,33791),(2914,62,16802,16756),(1302,11284,9548,8681),(12,1,56,0),(11,66,56,0),(10,68,73,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x24c39000000000000a30e4120000000002cd3d14d500000028c39049459800000a30e41251661a0002cd3d14d55d96dd28c39049459869c7a0,0x0,0⟩,
  ⟨[3],0x16,0x10,0⟩,
  ⟨[4],0xc51c92cd3d14d55d9,0xb03602bf804008010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d707a0075306f0067705e80543048803b702d001d300c0,0⟩,
  ⟨[5],0x8418800000000000314724b00000000010620a3500000000c51c92ce45300000418828c3d251700014724b3504d561a10724b34f4545996dd,0x15fabed7caf75eabcd78aef5dabad74ae60a4148290520240480d01b5cab884e0ea1d43a84e09c1382704e09c1382704e04e09c1382704e0240480901202404809012024048090120240480dae15beb7044096188310620881102604c098130260440881104388704e09c13827012024048090280240480901202404809012024048090120500a0090120240480901202404809012024048090135b6b656b0c4188310860881302604c098130220440280500a04c098110220440880500a01401202404809012024048090280500a01401202404809012024048090120240a0140280500a0090120240480901202404809012024048140280500a014012024048090120240480901202404809012026b5569ad02182184308610c2201404e09c1382704e050048090280500a014028050048090120240a0140280500a014012024048090120240a0140280500a01402802404809012024048090120500a0140280500a0140280240480901202404809012024048140280500a0140280500a0090120240480901202404809012024048140280500a0140280500a014012024048090120240480901202404809012026b3d66acb5902204308610c218430280502184308610c218430280500a0140280500a0140280500a0140120240a0140280500a0140280500a009012024048140280500a0140280500a01402802404809012024048140280500a0140280500a01402805004809012024048090120240a0140280500a0140280500a0140280240480901202404809012024048140280500a0140280500a0140280500a0090120240480901202404809012024048140280500a0140280500a0140280500a00901202404809012024048090120240480901358eb1561ac008010020040080018000080100200400801002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212720fb20b920610000000000000000000000000000204020091fbc1f591ee00000000000000000000000001eb41e721e1a1dac1d1d1c6d00000000000000001c4c1c151bc81b651aec1a52199718c6000000000000189a185818001792170e166915a314c713ca000000001393134612e3126a11db112b105a0f730e6b0d4d0d210cd40c710bf80b690ac40a09092d083b072805ff04c0,0⟩,
  ⟨[6],0x851ca0000000000041882cd00000000014728c3d10000000c624c3904940000041ca30e4125160001492ce3d151661a10728c3d04d55d969b,0x55fabd576ae55bab5566ac557aad556aa553aa40780f01e03c0780f00f01e03c07d51aa153ea754da9952ea5549a9151ea3545a8950ea1541a814fc0f01e03c0780f01e01a03c0780fa7c0780f01e03c0780f01e01e03c0780f01f4f69e53ba740e29cd38a6f4da9a8380700b01602c0580b01602c0700e01c0290520a4148290520a41480d01a034068090120244201e03c0780f01e03c0340680d01a03c048090120340680d01a0340680d01a0340680d01e03c07d34a674ca98d30a5f4ba968380580b01602c0580b0160380714b01602c0580b01602c0580b01c03807002404809012024048090520a41c00d01a03406809012024048090120240680d01a0340680d01a03406809012024048090120240680d01a0340680d01a0340680d01a024048090120240480901a0340680d01a0340680d01a0340680d01f4ae9552909c12c2584b09612c1600904e09c1382704e09c138380120269402c0580b01602c0580b0048090700e004809012024048090120240480901a0340680d01202404809012024048090120240680d01a0340680d01202404809012024048090120240680d01a0340680d01a03404809012024048090120240480901a0340680d01a0340680d01a03404809012024048090120240480901a0340680d01a0340680d01a0340680da4f49a92d2407148c2584b09612c2584b0700241382704e09c1382704e09c048090120501382704e09c1382704e09c13809012024048090120240480901202404809012024048090120340480901202404809012024048090120240480901a034068140120240480901202404809012024048090120240680d01a034068140120240480901202404809012024048090120240680d01a0340680d01a0500480901202404809012024048090120240480901a0340680d01a0340680d01a0500480901202404809012024048090120240480901a0340680d01a0340680d01a03406d22a434828fd1e09a1342684d09a0080200400801002004008010000000000000000400801002004004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023a5236e232122b300000000000000000000000000002287224521ed217420e500000000000000000000000020ae20611ff31f6f1eca1e0f00000000000000001dee1dac1d491cc51c2b1b7b1ab519d900000000000019ad196018f2186e17d41724165e1582149000000000145913f6137d12e3123e118310a70fb50ead0d8f0d630d160ca80c240b7f0acf09fe0917081a070705e904c0,0⟩,
  ⟨[7],0x8418800000000000314724b00000000010620b3500000000c51ca34f4530000031892ce41251500010828d3d14d55d90c624c39049459869b,0xa3b4728dd1aa334628bd16a2b45289d1207c0f81f03e0140280500aa2344287d0ea1b43285d0aa1342283d06a0b4128181b03606c0d81b01c0380700e03606c0d81b03606c0700e01c03807502a034002e4ff9fd3f67e05c0b81602c05810a2142e05c0b93ec0d81b03606c0d81b01e03c0700e9f406c0d81b03606c0d81b01e0380700e01c0367c81b03606c0d81b03606c0d80e01c0380700e01d3e27bcf69eb3d279cf20681282504a0941981a03408c1182304608c118230340680d27881e03c0780f01e03c0780f00f01e03c0780d01a0340680d01a0780f01e06803c0780f01e03c0680d01a0340680d01e03c0780f01e03c0780f01e03c0700d01a0340680d01a03c0780f01e03c0780f01e03c0780e01c03a784ef9dd3b6764eb9d53a41a4e89ce198330660cc1181a0349cc1182304608c118230340680d01a4e59c80780f01e03c0780f01e01a0340780f01f38c0680d01a0340680d01a0340680d01e03c0780f01f3880680d01a0340680d01a0340680d01e03c0780f01e03c0788401a0340680d01a0340680d01a0340780f01e03c0780f01e03c0780d01a0340680d01a0340680d01a03c0780f01e03c0780f01e03c0780f9c33826f8389bd3766e4db9b53641c00d0520a4148290520a41483801a0366c0290520a4148290520a41480d01a03406809012024048290520a4148290520340680d01a034048090120240680d01a0340680d01a0340680d01a034078090120240480d01a0340680d01a0340680d01a0340680f01e03c048090120240680d01a0340680d01a0340680d01a0340780f01e03c078090120240480d01a0340680d01a0340680d01a0340680f01e03c0780f01e03c048090120240680d01a0340680d01a0340680d01a0340780f01e03c0780f01e03c07cd79ad3566a4d39a53466800200e01c0380700e01c0380200133c020040080100200400801000000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218a215e211c20c4000000000000000000000000000020a3206c201f1fbc1f430000000000000000000000001f171ed51e7d1e041d751cc500000000000000001ca41c6d1c201bb21b231a7e19c318f200000000000018d1188f182c17b31719166915a314c713e00000000013b4135c12ee125f11ba10ff102e0f470e4a0d370d160cd40c710bed0b530aa309dd0901080f070705e904c0,0⟩,
  ⟨[8],0x314700000000000110620a0000000000851c92ce0000000431882ce41200000210728c3d14d50000c624c39049459804520b39049459869c,0x4ce99b33265cca99332263cc60780f00280500a01662cc498730a60cc097f2fa5ecbc9761582b0560ac0180300600c0540a81502a0540300600c018034ba9732e25bcb696b2d259cb29632c257cae95a0f81f03e07c0f80500a0140280e01c0380700e01c0140280500a0152b00a81502a0540a81502a0280500a014028034ab9552a4184a80b01602c0300601d03a0740b017c180300be06c0d81b03606c0d81b01c0380700e94f2980e01c0380700e01c0380380700e01c0280780f01e03c0781c0380700e03001c0380700a0140280780f01e03c0780e01c0380700e01c0380700a0140280500a94b29251ca20b00c25084a09412819030061280190320640c8190320600c01849f03606c0d81b03606c1800f01e0380700d93c06c0d81b03606c0d81b01e03c0700e01c0380680f01e03c0780f01e03c0780f01e0380700e01c0380700d01e03c0780f01e03c0780f01e03c0700e01c0380700e01c0380680f01e03c0780f01e03c0780f01e0380700e01c0380700e01c0380549d9381724dc9a9332601a03492e1282504a0941281a03406925a4a8320640c8190320640d01a0340612500f01e03c0780f01e03c0780780f01e03c0780d01a0340680d01a0780f01e03c03c0780f01e03c0780d01a0340680d01a03c0780f01e03c0780f01e03c0780f01c0340680d01a0340680f01e03c0780f01e03c0780f01e03c0700e01c0340680d01a0340680f01e03c0780f01e03c0780f01e03c0700e01c0380700d01a0340680d01a03c0780f01e03c0780f01e03c0780f01c0380700e01c038074939252464848f00523810020040080100020000100200400801002004008000000000012340200400801002004008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee61eaf1e6200000000000000000000000000001e571e2b1de91d911d230000000000000000000000001d0d1cd61c891c261bad1b1300000000000000001b081ae71aa51a4d19d4193a188a17c400000000000017ae1782173516c71643159e14e31412132b00000000130a12c8126511e1114710970fd10ef50e030cfb0cf00cb90c610be80b4e0a9e09d808fc080a070205e404b0,0⟩,
  ⟨[9],0x21060000000000000c51c900000000004418828c00000000214724c3d10000010c620b39049400008520a34f4535570041ca34f45355765b,0x123245c8a91322243c8690a0440881102321241c829032023fc7e8fb1f23dc7a01602c0580b0841082104201602c0580b0191e63c4778ed1d63a4738e51c63846f0780f01e03c00c018030050d20f01e03c0780180300500a0140b81702e05c0b81700c0140280500a0163703d8db1b23583d07a184308610c20f41e83d04608c118230460280500a00d1a80a81502a0540a8150140280300600d1a63401502a0540a81502a0540500600c0180300601c0380701502a0540a81502a0280300600c0180300600d19e3346505f1902d05a07a0bc17c6307c0f81f03305e0bc17c620380700e01c0380700700e01402a30c600380700e01c0380701780e0140280500a01e03c0e01c0380700e01c0380380500a0140280500a01e03c0700e01c0380700e01c0380500a0140280500a0140280780f01c0380700e01c0380700e0140280500a0140280500a00c01a2f85f8bd1762e03206116c2d05a0b4168180300600c8190320640c8190300600c01845a03606c0d81b03606c0d83001c0380700e8b206c0d81b03606c0d81b0360380700e01c0380700f01e03c0780f01e03c0781b0360380700e01c0380700e01e03c0780f01e03c0780f01c0380700e01c0380700e01c0280500f01e03c0780f01e03c0780e01c0380700e01c0380700e0140280500a01e03c0780f01e03c0780f01c0380700e01c0380700e01c0280500a014028054588af15801020040080100200040000200400801002004008008000008aa010020040080100200400800000000000000000000000000200400801002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c731c471c05000000000000000000000000000000001be41bad1b601afd0000000000000000000000001af21ac61a841a2c19be193a00000000000000000000192418ed18a0183d17b917141659000000000000164e162d15eb1593151a148013d0130a122e00000000121811e11189111b108c0fe70f2c0e5b0d740c7700000c4b0bfe0b900b010a5c09a108d007e906ec05d904b0,0⟩,
  ⟨[10],0x8500000000000004318800000000000214724b00000000110620a34f00000008418a30f4530000441c930e45355700318930e41251661a,0x22a4538a40740e81d0551462844f89d1362601102204c09c4b8951240881302604c09c4888f11a22c4488710a20c4087e02c0580b01615c2104208402c0580b0180302b8570ae15c2100b0160300600c0180de1f43d06e0de1e06a0d40dc1b8370780f01e03c00c0140280502e05c0b81702e0140280500a0161d81702e05c0b81702e0140280500a01402c3a0320640c8190320640280500a0140280501602e1c8288700f8140280c2184118280500a21b81502a0540a8150140280300686c0540a81502a0540a80a00c0180300686b0d00a81502a0540a8150500180300600c0180300e01c1b00b81702e05c0b81700c0180300600c0180300501c0380500a0140280500a01405c0300600c0180300600a01402c338650c41e82f8610be1742d0660bc17c2c07c0f81f03e05e0bc1782f8560700e01c0380700e02f01c0280500a8540700e01c0380700e01c01c0280500a0140280780f0380700e01c0380700e01c0140280500a0140280500f01e0380700e01c0380700e01c1b00500a0140280500a0140180780f01c0380700e01c0380700e0140280500a0140280500a00c0180300f01e0380700e01c0380700e01c0280500a0140280500a0140180300600c01a14c2800509e134258480080042304008010020006008010028450840380700e01c0380700400801002840010020040080100200400800000000000000000000000000000000000002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f019b90000000000000000000000000000000019ae198d194b18f3000000000000000000000000000018dd18a6185917f6177d0000000000000000000017721746170416ac163e15af150a000000000000000014f414c814861418139412ef12341163000000001158112c10df107c0ff80f5e0ea30dd20ceb0bee00000bcd0b8b0b280aa40a0a095a089407b806c605be04a0,0⟩,
  ⟨[11],0x440000000000000021470000000000010c620a0000000000841c92cd0000000431482cd4120000031482cd4125160021882cd41251661a,0x20f84509e13c28c1e83b0700d01a03a0760dc1a0340740e81d0550660c41782d0560a01102204408c138250440881102204c0985b0b616c2d81102204c0981302704207c0e81b032058420841080580b01602c210420841040580b01602c060180300600c01801602c0580c0180300c0180300600c00b01602c0600c018030060370d40dc1bc0a06e0dc1b8378120f01e02200c0180280581005c0b81702e05c0300500a01402c0702e05c0b81702e05c0280500a0140280580d016020190320640c81900a0140280500a0140580b01402a018190320640c8190320140280500a0140580b01602e01049051006000230500a1ff8560ac158118280500a1ff01502a0540a8150500280500a00cff40a81502a0540a8150500280500600c019fe3fb02a0540a81502a0540a80a0140180300600c0180700e01c1b03601502a0540a8150140180300600c0180300601c0380700a0140280500a0140280500600c0180300600c0180280501c0380700a0140280500a0140280500600c0180300600c0180280500a015fd0037f2fe1fbbf6004009fa82004008010002004009fa00700e01c0380700e00801002004fcc020040080100200400800000000000000000000000100200400801002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017eb17bf00000000000000000000000000000000000017a9177217250000000000000000000000000000171a16f916b7165f15f100000000000000000000000015db15af156214ff148613f7000000000000000013ec13cb1394133c12c31234118410be000000000000109d1066100e0f950f060e560d900cb40bc200000bac0b6a0b120a990a0a095a089407b806c605be04a0,0⟩,
  ⟨[12],0x30000000000000011060000000000000851c900000000004318828c00000000210724b39000000210628c3914d500214728d3d14d55d9,0x1f90730e6fc41b03f07e0fdf803f07e0fc228457defb9f681602c0680d3ec7d60580d01a034069f53e97d00680d01a0340740ebe77ccf95f23e37c4030060110221ac3586b0180440881102216c2d86b0bc04408811022044098310620c4188110220440881102604c09841082f8420841082f803484100a0140580b0320640c81900a02c0580b016f7c0c0180300600580b01602c0580c7bcf740c0180300600580b01602c0580c018031ee3db0300600c01803002c0580b0160300600c0180303502e7b40dc1702e0780f01102e05c0b80a81502a0540a81500c018030067b205c0b81702e05c1700600c018028057b005c0b81702e05c0b82e00c0180280500a015ebbd602e05c0b81702e05c0b80600c0140280500a0140280a014028053d50320640c8190320180280500a0140280500a02c0500a0140280300600c0180300600c0140280500a0140280501602c05bd4006f4de93d100e009e802004008001002004f3c0380700e01c03802004008013ce00801002004008010020020000000000079af3002004008010020040080000000000000000000000000000000000100200400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015b500000000000000000000000000000000000015aa157e153c00000000000000000000000000000000152614ef14a2143f0000000000000000000000001434141313d11379130b1287000000000000000000001271124511f81195111c10820fd20000000000000fbc0f900f4e0ee00e5c0dc20d070c360b4f00000b390b020ab50a4709b809130858078706a005a30490,0⟩,
  ⟨[13],0x20000000000000000c400000000000004414800000000000214624b0000000010c61ca30e0000010c524b35049400110624c3914d55d9,0x796f28320640c0190300600c6f241502a0540b41502a05a0b416bc878e0a81682d05a0d81b3c678af100981302604de181302604c0b0160ca20c418130260580b01602c1943286502604c0b01602c0580d01a0a0140280507841400580c0180302b85d0180300600c018f040f81f03e0300600c01804408bc003e07c0f80c0180300601102204408bbf03e07c0f81f01803006011022044088110220ec2083b076ef81583b0760eddebbc0d21a40b80500a01402bbb0320640c81905c0140280500a02ddd0190320640c81905c0140280501602c05bb97700640c8190320640c80500a0140580b01602c05bb776ced40c0180300600c01800a0140580b01602c0580b0180180300600c0180c0180300600c00501602c0580b01602c0600c01800dda3b300e0081002004000801002764ec41002004000801002004ec0020040080100200400400000000000ebc02004008010020040080080000000000000000000eb8020040080100200400800000000000000000000000000000000000000000000010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013f2000000000000000000000000000000000000000013d113a500000000000000000000000000000000139a136e133712df000000000000000000000000000012c91292125011ed11740000000000000000000011691148110610b9104b0fc70f2d0000000000000f220f010eca0e670dee0d5f0caf0be90b0d00000b020ad60a940a3109ad09130858078706a005a30490,0⟩,
  ⟨[14],0x1060000000000000c51c900000000008418828c00000008420a30f4540010c520b350494598,0x4508a1142784508a1142784f0a20680d01a0340680d01d03aeb40d01a03a0740e81d1040680d01d03a0740e82a054eb1d580c022044088720220440881102616c33811022044098130260c4188110220440981302604c098480901200881102604c098130260580b03b0a01401d8500a0ea9d48420740140580b0160640c8190320640580b01602c05ba80300600c01807602c0580b016030063a774c0600c0180300600580b01602c0600c018031d2ba40300600c0180300600580b0160300600c01803006006746e89d081f03e07c0f81f03e02c0580c0180300600c0180440880374000c0139f73c01c0100273a080100200040080100273801002004008010010000000000039b008010020040080100100000000000000734e6402004008010020040080000000000000000000000000000000000100200400801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100f0fcd000000000000000000000000000000000fac0f750f280ec50000000000000000000000000eaf0e830e410de90d7b0cf700000000000000000ce10cb50c5d0bef0b6b0ac60a0b092f00000924090308cc087407fb076c06bc05f6051a04280320,0⟩,
  ⟨[15],0x4500000000000004418800000000004314724b0000000841c92cd4120000c51ca34f494558,0x600c8180300630c60a81502a05a0b41502a05a0b4168360540a81682d05a0d81b03673004c0981302604c0981602c1bc0981302c0580b0160ca04c0981602c0580b0160341482901302c0580b01602c0680d01a72e179cb05e0bc179cab940ba02c0580c018e4dc905703002c0600c018031c881f03e07c0f80c0180300600c022e400f81f03e07c0600c01803006011022045c7b8e03e07c0f81f03e0300600c01804408811022045c6b8c7160c4188310620c40600c018044088110220440981371400c0138971001c0100270e08010002004008010040080100200400400000000000e18020040080100200400400000000000001c2b840080100200400801001000000000000000000000038300801002004008010020000000000000000000000000000000000000000000000400800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000efc0ec5000000000000000000000000000000000eba0e8e0e4c0df40000000000000000000000000de90dc80d910d440ce10c6800000000000000000c520c260bd90b760afd0a6e09be08f80000000008d708a0085307e5075606b105eb050f04280320,0⟩,
  ⟨[16],0x200000000000000210700000000000314620a00000004318828c39100008418930e452517,0x1cdc103f07e0fc1f84508a0fc1f83f08a1142284f02c0580d01602c0680d01a02c0680d01a0340740b01a0340680d01d03a0744101a0340680d01d03a0740e82a702e00390726fe15c0600c018045bf37d0ce030060110220440f81f03e07c06011022044088116f80c41883101804408811022044098136f60c418831062044088110220440981302604dbd3796f0120240480900440881102204c0981302604c0b377004dd80380200408010007004008013756e808010002000000000006e60100200400801001000000000000006e4010020040080100200200000000000000001b8b706de010020040080100200000000000000000000000000000000200400801002004000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6b0000000000000000000000000000000000000d550d290cdc00000000000000000000000000000cbb0c840c420bea0b7c00000000000000000b710b500b0e0ab60a4809c4092a086f000000000859082d07eb07880704066a05af04e9040d0310,0⟩,
  ⟨[17],0x200000000000000210700000000000010620900000000314724b34f0000431482cd412517,0x204408510a2144288510e213c288510a21c4388640e00740e81d0e00740e81d0540a83801d03a0741502a0540b40e81d03a0a81502a05a0b416b6e6da1bdb601102204408b6b6d40440881102604db4b680620440881302604c09b670901200881102604c09813026059b30480901200881302604c0981302c0580b3656c81482905202604c098130260580b01602c06801003004008100070040080136304008002000000000003620080100200400400000000000001b08040080100200400400000000000000003606be010020040080100200000000000000000000000006bcd740200400801002004000000000000000000000000000000000000000000040080100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8f0000000000000000000000000000000000000c790c4d0c00000000000000000000000000000000000bd40b920b3a0ad7000000000000000000000ab60a7f0a3209cf095608c7082200000000081707f607bf076706ee065f05af04e9040d0310,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x30000000000000031880000000000c51c92ce00004314728c3914d5,0x318636b80b41682d0540b41682d06c0d81502d05a0b41b03606c0fc0981302604c09813026059ad81302604c0b01602cd68098130260580b01602c0682905202604c0b01602c0580d01a034d65ac08010004c0b01602c0580d01a0340680e8020400080102000e008010026ae08003800000000000040080100200200000000000000010020040080100100000000000000000d58020040080100200000000000000000000003556a8010020040080100200000000000000000000000000000000000400801002004008000000000000000000000000000000000000000000000000000400000000000000000000000000000000009d500000000000000000000000000000000000009b40972091a00000000000000000000000008f908c208750812079906ff0000000006f406d3069c064f05e1055d04c3040803370250,0⟩,
  ⟨[19],0x10620a30e412,0xe0080100204001c00000000001a982000800000000000000020040080080000000000000000008010020040000000000000000000000008010020040080000000000000000000000000020040080100200400000000000000000000000000000000000001002004000000000000000000000000000000000041c03da03820314029001f601460080,0⟩,
  ⟨[20],0x10620a30e412,0x6a4008010036a201c00000000001a802000800000000000000020040080080000000000000000008010020040000000000000000000000008010020040080000000000000000000000001a78040080100200400000000000000000000000000000000400801002004000000000000000000000000000000000041c03da03820314029001f601460080,0⟩,
  ⟨[21],0x51c92cd3d1,0x70000000000069c010000000000000000400800800000000000000000080100200000000000000000000000040080100200000000000000000000000000080100200400800000000000000000000000000034d008010020040000000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[22],0x51c92cd3d1,0x70000000000069801c000000000000000400801000000000000000000080100200000000000000000000000040080100200000000000000000000000006960100200400800000000000000000000000000034a008010020040000000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[23],0x18828c390,0x38000000000000069201000000000000000000080100000000000000000000000020040080000000000000000000000000020040080100000000000000000000000000006900100200400000000000000000000000000000000002f4029c022e01aa01100060,0⟩,
  ⟨[24],0xd,0x40000000000000000000000000000000000010,0⟩,
  ⟨[25],0xd,0x40000000000000000000000000000000000010,0⟩,
  ⟨[26],0xc,0x10,0⟩,
  ⟨[27],0xc,0x10,0⟩,
  ⟨[28],0xc,0x10,0⟩,
  ⟨[29],0xb,0x10,0⟩,
  ⟨[30],0xb,0x10,0⟩,
  ⟨[10,10],0x100000000000000210600000000000210724b00000000110728c39100000214728c3914d5,0x280a00c0280300600c0280300600c0180301b01c0cc0700e0140cc1980e01c0280500a0660700700e0140280500a0140700e00e01c0280500a0140280500a0600c80780f01c0c81900f01e0380700e0640c81900f01e0380700e01c039a383306803c0780e01c0380700e01c039a303406803c0780e01c0380700e01c0380700a68ad100780f01e03c0700e01c0380700e01c0380500a014008010030060080000000601c010000000000034300e01c0200000000000000000d08038070040000000000000000000000d040380000400000000000000000000000000000200400000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c630000000000000000000000000000000000000c4d0c210bdf00000000000000000000000000000bc90b9d0b500aed0a74000000000000000000000a690a3d09f0098208fe086407a90000000000000793075c070f06a1061d058304c803f70310,8⟩,
  ⟨[11,9],0x100000000000000210700000000000214724b00000000214724c39000000314828c3d14d5,0x301100506e014028056800640280500a02c0580a01408c0500a014018118230140280300600c0540a80a0140180300600c0199f8170140280300600c0180300600a0bc178330360380700e0660cc0700e01c028050330660380700e0140280500a67c0700e00e01c0380500a0140280500a67a0700700e01c0380500a0140280500a0140299e00e01c0380700e0140280500a0140280500a00c0180380200001c020000000000380700e000000000000019d80700e010000000000000000067401c0000000000000000000000000000fece40100000000000000000000000000000000033800400000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9a0000000000000000000000000000000000000c840c580c0b00000000000000000000000000000bf50bbe0b710b0e0a95000000000000000000000a7f0a4809fb09980914087a07ca00000000000007a90772071a06ac0628058304c803f70310,7⟩,
  ⟨[11,10],0xc50000000000010c620a00000000010624b39000000110624b390494,0x880280566e014028050160280e00a01408c1180a0140180302302a0280500600c0180301502a0280500600c0180300600c1680d80e01c0cc1980e01c038050330660cc0700e01c0280500a0660cc0e00e01c0380500a014028053360660701800e01c0380500a0140280500a014cd59a00e01c0380700e0140280500a0140280500a00c00801802000000038070000000000000e01c0380000000000000000ccc038070000000000000000000000664cc401002000000000000000000000000000198002000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa00a6900000000000000000000000000000a5e0a3d09fb09a30935000000000000000000000000090908c7086407eb075106a10000000000000696066a062805c5054c04b20402033c0260,8⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,11],0x430000000000000841c90000000000c520a34f0000000c620b350495,0xa014028050140281180a0140181e8230140280300600c0540a80a0140180300600c0182f81b01c0cc0d80e01c0382f8330600380700e0140282f8330660380700e0140280500a65e0cc0e03001c0380700a0140280500a014cb80e01c01c0380700e0140280500a0140280500a0060080032d00e0080000000001c0380700000000000000cb00380700e0000000000000000000656008010020000000000000000000000000ca994802004000000000000000000000000000000000ca0010000000000000000000000000000000000000000000000064e000000000000000000000000000000000000000000000000000009e509c40000000000000000000000000000000009ae0982093508d200000000000000000000000008b1087a082207b4072506800000000000000000065f061d05c5054c04bd040d03470260,9⟩,
  ⟨[12,8],0x200000000000000210600000000000214724b00000000314828c39000000318828d3d14d6,0x32602c1041a83a06a030060180300300600c0180180302200c0180280504405c0300500a0140281702e0180280500a0140280564a0640300500a0140280500a02c058230500a01181c0140280532404608c0500a014028033230460540500a0140280300600cc880a81502a0280500a00c0180300600cc840a8150140280500a00c0180300600c0180300e6400280500a0140280300600c0180300600c014028070040098f80700e0080100200e01c020000000000000000e01c03804000000000000000018f00700e01002000000000000000000000031d0000100000000000000000000000000000000018e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd10000000000000000000000000000000000000cbb0c8f0c4d00000000000000000000000000000c370c000bb30b500ad7000000000000000000000ab60a7f0a2709b90935089b07eb00000000000007ca0788073006c20633058e04d304020310,6⟩,
  ⟨[12,9],0xc500000000000110620a00000000110724b34f00000210724c3904d5,0x4106a0300c01801803006006044018030050440180300500a0140b81700c0140280500a0158d81900c0140280500a0140280b05008c0500a014c681182f0140280500a63208c1180a0140280500600cc600a8150140280500a00c0180300662e0540a80a0140280500600c0180300600c0398b00a0140280500a00c0180300600c0180300500e00803802004008038070040000000000001c03804000000000000000018a80700e01c02000000000000000000018a00700800000000000000000000000000000062600001000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae20aab00000000000000000000000000000aa00a740a3209da096c000000000000000000000961093508e80885080c077d06d800000000000006c20696064905e6056204c8041803470260,7⟩,
  ⟨[12,10],0x430000000000000851c90000000000c520a34f0000010c620b34f494,0x6a0600600c00c0181102200c0140282202e0180280500a0140b81700c0140280500a0140283d0380281182f014028050230460bc0500a014028030230460540500a0140280300600cc481181502a0280500a0140180300600c0198880e02a0280500a0140280300600c0180300600cc4001002004c3c038020000000000700e008000000000000030e00e01c03800000000000000000018680700e00800000000000000000000000030c0000080100000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e509c40000000000000000000000000000000009ae0977092a08c700000000000000000000000008a6086f081707a9071a0675000000000000066a0649060705af053604a70402033c0260,8⟩,
  ⟨[12,11],0x10000000000000431880000000000841c930e00000008520a34f454,0xc00c018030050920880300500a0140b81700c0140280500a0141e80a0460bc0500a07a08c1780a0140280503d0460bc0500a0140280300661608c0a8150140280500a00c018030066140540a80a0140280500a00c0180300600c0180100261200801000000c200380700400000000000c1c03807004000000000000000030660a01c03802000000000000000000000060801c0100200400000000000000000000000000000200000000000000000000000000000000000000000000606000000000000000000000000000000000000000000000000000009040000000000000000000000000000000008f908d80896083e000000000000000000000000082807fc07af074c06c8062e0000000000000000061805e10589051b048c03e7032c0250,9⟩,
  ⟨[12,12],0x210600000000004314828d0000000441c930e413,0x300600c0180280502e0180280500a0141783d0140281e82f0140280503d0460bc0500a0140280303d0460bc0500a0140280300600cc080a8150140280500a0140180300600c01801003004008000030060080100000000001803004008000000000000030100601c01002000000000000000000030000601c010020000000000000000000000000008000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000075c073006ee00000000000000000000000006e306c2068b063305c505360000000000000000052b04ff04b2044f03cb0331028101b0,10⟩,
  ⟨[13,8],0x10000000000000010c500000000000110620a00000000210724b35000000314728c390493,0x1d5fe17823811062044088130260141580501602d7f00501602c0580b5fa0600580b01602c0580c5f80600c00b01602c0580c0180301402e044018030065f60881400600c018032fa04405c0300600c018030055f205c0b80600c0180300600a01402af802e05c0b80600c0180300500a014028055eebd80501900c0180300600c0140280500a0140280b00e0080102000e0080100200e01c00000000000002f500e01c0200000000000000000bd0038040080000000000000000000000bcc038000000000000000000000000000000002f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd40000000000000000000000000000000000000bc90ba80b7100000000000000000000000000000b660b3a0af80aa00a32000000000000000000000a1c09f009a3094008c7083807880000000000000767073006e3067505f1055704a703e10310,6⟩,
  ⟨[13,9],0x840000000000000c51c90000000010c620a30f00000210624b350494,0x5e211c1881102204c158050160ac0280b01602c0c80501602c0580b016bc00c00b01602c0580b0180301400a00c0197782200c018030065dc0881400600c018030065da05c0b80600c0180300600a0157601702e0180300600c0180280500a01575aea01405c0300600c0180300500a0140280500a01c010070040080100700e00000000000ba403807000000000000000017400700e0100000000000000000000b9c038000000000000000000000000000001732e5004000000000000000000000000000000000001720020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a320a060000000000000000000000000000000009e509ae096108fe0000000000000000000008f308d20890083807ca074606a1000000000000068b065f061d05ba054104b20402033c0260,7⟩,
  ⟨[13,10],0x20000000000000441880000000000841c930e0000000c520a30f453,0x881100a0ac0280b0160ac0c80b01602c05ae30300600580b01602c0602300c0881400600c0881102800c018030060440881400600c0180300600ab881101702e0180300600c0180280500ab840b80a02e0180300600c0180280500a0140280300400803802000000002e000e01c00000000000002df00e01c0000000000000000000b78038040000000000000000000000000b756e0020040000000000000000000000000000005b600800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009040000000000000000000000000000000008f908cd088b0833000000000000000000000000081d07f107a4074106bd06230000000000000000060205cb05730505048103dc03210250,8⟩,
  ⟨[13,11],0x21470000000000441892cd0000000841ca30e453,0x140583700a02c0580b0320640580b01602c0580a04608c030060920881400600c0196d0490440a00300600c018032d904405c1400600c0180300600a0156c01701405c0300600c0180300500a0140280300401c0100000001c03802000000000005ae00c03807000000000000000016b00300e01c00000000000000000000016a8020040080000000000000000000000000000feb5001000000000000000000000000000000000000000b4c000000000000000000000000000000000000000000000000007bf0788073b0000000000000000000000000730070406c2065f05e6055700000000000000000541051504c8045a03d6033c028101b0,9⟩,
  ⟨[13,12],0x10c500000000000210728c0000000041882cd412,0xa0140580b00a02c0580b0160280302300c018030490440a00300600c019690490440a00300600c018030055a205c0500600c0180300600c0140280509a01c0100000601c010000000000180700400000000000001680030040080000000000000000000b3c018020040000000000000000000000001672cd004008000000000000000000000000000000001660000000000000000000000000000000000000000000000006cd06ac06750000000000000000000000000000065f063305e6057804f40000000000000000000004c80486042e03b50326027601b0,10⟩,
  ⟨[13,13],0x830000000000010c624b0000000031482cd412,0x501602c0580b59608c1400659408c1400600c01964ac80920a00300600c018032c702e0280300600c0180300600a01426807000b18018020000016280300e00800000000001622c30060080100000000000000000b09608030040080000000000000000000001602bf006008010000000000000000000000000000000002be00000000000000000000000000000000000000000000063906180000000000000000000000000000060d05ec05aa054704ce0000000000000000000004ad0476041e03a50316026601a0,11⟩,
  ⟨[14,7],0x10000000000000010c500000000000110620900000000314724b34f00000314828c390453,0x3f57a1bc0b0160a40580b01a0340d55e0350180300c0350180300600c57607c0600c018030088115740300600c018044088110220881702e5720180300500aae01580600a0140280502e05c0b80500a0140280500aadc0c81900a0140280500a0140580b56c0ac0c81900a0140280500a02c0580b016ad55a0060300600280500a0140580b01602c0580c00e0080100700e0080100256601c0200200000000000564ac4038040000000000000000158004008010020000000000000000000157804008000000000000000000000000000000000ab8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd40000000000000000000000000000000000000bc90ba80b7100000000000000000000000000000b660b3a0af80aa00a3d000000000000000000000a1c09e50998093508bc082d07880000000000000767073006d8066a05e6054c049c03e10310,5⟩,
  ⟨[14,8],0x840000000000000c51c900000000210620a30f00000210724b390493,0xab40b05202c0580d03a06a03156035018030062ab03e0300600c0180455501f0180300600c0220440882205c0880300600aaa41580600a01402aa802e0180280500a01402aa70320180280500a01402805016a980c81900a0140280500a0140580b016a955201900c0640280500a0140280b01602c0580b00e00803802004008038070080000000000001c0380700000000000000001518070080100000000000000000000a89508040080100000000000000000000000002a000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a530a27000000000000000000000000000000000a0609cf0982091f00000000000000000000090908dd089b084307d5075106ac0000000000000696066a061d05ba054104a703f703310260,6⟩,
  ⟨[14,9],0x430000000000000841880000000000c51c92ce0000010c620a30e411,0x53e1200b0160740d41d0350180300c0180180300600c53c07c0600c018030088110440180302200c0180280553a0ac0300500a0140281702e0180280500a014028055380640300500a0140280500a02c05a9b5340640300500a0140280500a02c0580b0160080380200401c038020000000000700e008000000000000000700e01c0000000000000000000a64020040080000000000000000000000a60020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093509140000000000000000000000000000000008fe08d208900838000000000000000000000000081707e00793073006b7061d000000000000061205f105af055704e9046503cb031b0260,7⟩,
  ⟨[14,10],0x10000000000000031470000000000841892ce0000000851c930e412,0x160740d40603a06a0300600c52e07c0600c0180300885600c0881100600a0881100600a01402a9605605c0300500a0140280552a0ac0c80600a0140280500a01405a945260640c80600a0140280500a0140580b01600c012920040080000000e01c010000000000000700e008000000000000000052201c038040000000000000000000000520a3c0200200000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000880000000000000000000000000000000000000085f082807db00000000000000000000000007c50799075706f4067b05e1000000000000000005cb0594054704e4046003c603160250,8⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,11],0x110600000000000314828c00000004418930d3d1,0x1a84106a030060180300300600c018088030060440880300500aa381102200c0140280500aa340b82800c0140280500a01402a8c0320640300500a0140280500a02c058035160080100000e008010000000014500700e008000000000000028951001c03802000000000000000000000700e0100100000000000000000000000000040000100000000000000000000000000000000000000000000000000000000000000000000000000000000070f06e306a100000000000000000000000000000680064905f1058304ff000000000000000004f404c804860423039f0310026b01b0,9⟩,
  ⟨[14,12],0x8400000000000210624b00000000314828d3d2,0x1d00c0300300600c50e0194300600c0141102200c0140280550a0881400600a0140280500aa100c80600c0140280500a0140280b09a008000030040080000050600c010020000000000050401c010020000000000000000140a8000e00801000000000000000000000027f0040100100000000000000000000000000000013f00000000000000000000000000000000000000000000000064406180000000000000000000000000000060205d60594053104b800000000000000000000049704600408039a030b026601a0,10⟩,
  ⟨[14,13],0x20000000000000c520a00000000210728c391,0x600c09205403049044018028054fa1241400600a0140280502e05c0300600a0140280500a014038020060080100000600c010020000000027c00600c01002000000000000009ec01803004008000000000000000000000c0100400400000000000000000000000000027a000000000000000000000000000000000000000000000584000000000000000000000000000000000563052c04d40466000000000000000000000450042403d7036902e5024b0190,11⟩,
  ⟨[14,14],0x441ca0000000010c624b350,0x494f2124030054f09dc1400600a0140281702e05c0300600a0140280500a00c018020049d801802004000002754e800c01002000000000004e69c80180200400000000000000000070040100100000000000000000000000004e2000000000000000000000000000000000000000000470044403f7038900000000000000000000037e035d031b02b8023f01b00100,12⟩,
  ⟨[15,7],0x840000000000000851c800000000210620a30e00000314724b34e412,0x4e00740e81d0540a8340114de11c088110269b82381102204c098134da0440881302604c098160560ec1580500a0153600500a0140580b0320640280501602c0580b4d60600280501602c0580b0160313503a0300140580b01602c0580c018031348180300600580b01602c0580c0180300600c4d00080126700e008010024cc01c010000000000026500e01000000000000000004c80100200400000000000000000002630080000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0609da0000000000000000000000000000000009c4098d094008e80000000000000000000008d208a60864080c079e071a0680000000000000065f062805db057804ff047003d603260260,5⟩,
  ⟨[15,8],0x30000000000000441880000000010c51c92cd00000110620a34e3d1,0x740e82a0d0988238110229842381102204c09a600620440881302604c0983b0560140282b00a0140280b4be0640280501602c058190320140280b01602c0580b4bc0600280501602c0580b0160300625d0300600280b01602c0580b0180300600c00401c0100200401c038000000000000700e0000000000000000007008010000000000000000000097003804008000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009040000000000000000000000000000000008f908cd088b0833000000000000000000000828080707d00783072006a70618000000000000060d05e1059f054704d9044a03b0030b0250,6⟩,
  ⟨[15,9],0x200000000000004314700000000008418928d0000000c51ca30d411,0x1d03a11d2d8470229682381102204d2c831022044098130260ac0282b00a0140282b00a0140280b0169600c82e00a0140580b01602d2b81800a0140580b01602c0580c4ac9540c00500a02c0580b01602c0600c01801c0100200e0080000000001c03800000000000004a801c0380000000000000000001298070080100000000000000000000000038000000000000000000000000000000002520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087500000000000000000000000000000000086a0849081207c500000000000000000000000007af0783074106de067005e1000000000000000005c00589053c04ce044a03bb030b0250,7⟩,
  ⟨[15,10],0x210600000000004314828d0000000841892cd3d0,0xba11d2884702204528011022044098130760ac028050560ac028050160ac1582e00a0140580b01693c0c82e00a0140580b01602c05a4e49a0600c00500a02c0580b01602c0600c00600803802000000038020000000000049801c038000000000000000092c03804000000000000000000000049401c0100000000000000000000000000009240000000000000000000000000000000000000000000000000000000000000000000000000000000000071a06ee06ac00000000000000000000000006a10680064905f1058304f4000000000000000004de04b20470040d03940305026001b0,8⟩,
  ⟨[15,11],0x8500000000000210624c00000004318828c3d2,0x470229200881102204c15805056014028050560b80280501602c1581905c0140280b01602c05a4748c0600280500a02c0580b01602c0600300e0080000700e0080000000000c038020000000000000000c03807000000000000000000000700e00800000000000000000000000024500400800000000000000000000000000000000000244000000000000000000000000000000000000000000000665062e0000000000000000000000000000061805ec05aa054704c3000000000000000004b80497045503fd038f030b026601a0,9⟩,
  ⟨[15,12],0x30000000000010c520b00000000314728c390,0xf8110220dc1700500a0ac0280500a02c1b82b05c0140280b01602d218190320140280501602c0580b0161340380000601c0100000000c038020000000000048400c01002000000000000000012080300400800000000000000000000012000700400000000000000000000000000000047e0000000000000000000000000000000000000000005a50000000000000000000000000000059a0579054204ea0471000000000000000000000450041903cc035e02da02400190,10⟩,
  ⟨[15,13],0x10000000000000841ca00000000210624c350,0x883700a0dc1700500a8f81b82e00a0140580b47a0640c80500a0140580b01602c2680247800c0100000601c010000000011d803004008000000000000023a47200c01002000000000000000000000300e00800000000000000000000000000000001000000000000000000000000000000000000000053700000000000000000000000000000000052104f504a8043a00000000000000000000042403f803b6035302cf02400190,11⟩,
  ⟨[15,14],0x31890000000010c51ca30f,0x8e01700546e8d81700500a02c0c8190320140280501602c05a3546800c0123300600800000464008010000000000023146000801000000000000000000100200200000000000000000000000000000200000000000000000000000000000000000003dc039a033700000000000000000000032c030b02d402870219019500f0,12⟩,
  ⟨[15,15],0x21480000000000c520b30e,0x45e0b91722d05c01402a2c0320140280500a02c05a2b45400d14a280060080022744c894010020000000022444688910802004000000000000011000700400000000000000000000000000000000000000000000000000000000000000003c6038f0337000000000000000000000000031602df0287020e018a00f0,13⟩,
  ⟨[16,6],0x840000000000000841880000000010c51c930f00000214724b34f452,0xd81b03606c0d81f81302604c0981602c04c0981602c0580d21f0260580b0160340680d05001602c0580b01602c0600c03002c0580c0180300605d01602c0600c0180300601143c1740f80b0180300600c0180440881143a8700f81f03e0300600c018030088110220440880200486c038020040090d0040040000000000086402004004000000000000010c004008010000000000000000000085c0380400801000000000000000000000010b00700000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cf09a300000000000000000000000000000000098d0961091f08c70000000000000000000008bc089b0864081707b40730068b0000000000000675063e05f1058e0515048603e103260260,4⟩,
  ⟨[16,7],0x30000000000000841870000000010c51c92cd00000110620a30e3d1,0x1b03606c8543721402604c0b21302604c0b01602c04c0981602c0580d01a4240e80580b07402c0580b0180600580b0160300600c0300600580b0180300600c0188442e80b0160300600c0180300881142007c0f80b0180300600c0180440881102200803802004008038040000000000041e01c0100000000000000008010020000000000000000000002004008010000000000000000000000107007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f90000000000000000000000000000000008e308b70875082800000000000000000000081d07fc07c507780715069c060d000000000000060205d60594053c04ce044a03b0030b0250,5⟩,
  ⟨[16,8],0x200000000000000214700000000008418928d0000000851c930e410,0x3606c1b809a0d02604c0b01641804c0981602c0580d0350160e80580b0160e80580b0160300620b0300ec0580b0180300600c41407c0580b0180300600c01804504a0803e02c0580c0180300600c0220440880200401c01000000000038070000000000000001c02000000000000000000010380400801000000000000000000000010300700801000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000000000849000000000000000000000000000000000000083307fc07af0000000000000000000000000799076d072b06c8065a05cb000000000000000005b5057e053104ce044a03b003000250,6⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,9],0x210600000000004418824c0000000851c92cd3d0,0x3406e40a04c0981640804c0981602c0581aa0307402c05a0207602c0580b0188040c00b01602c0600c0180601d80b0160300600c018031001ff03e02c0580c0180300600c0220440100200e01c0000000001c038020000000000000e01c01000000000000000007f80200400000000000000000000003fa01002004000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000000000000000000000730070406c200000000000000000000000006b7068b064905f1058e050a000000000000000004f404bd0470040d03940305026001b0,7⟩,
  ⟨[16,10],0x8500000000000210624c00000004318828c391,0x4c099fc02604c0b01606a02c1d00b01602c1d03b01602c0600c0740601d80b0160300600c0187ecfd01f01602c0580c0180300600c02200c0380200001c010020000000000700e008000000000000000700e00800000000000000000007e40200400000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000064f06180000000000000000000000000000060205d60594053104ad000000000000000004a20481043f03e7037902f5025b01a0,8⟩,
  ⟨[16,11],0x4400000000000110620b00000000314728c390,0x341f802604c0b0350820ec0580b0820e80580b0160301d01807602c0580c018030fb81803002c0580b0180300600c0187d80380000e0080100000001c01002000000000003ea01c0380200000000000000000038070080080000000000000000000000010040080000000000000000000000000000000000000000000000000000000000000000000000000005f705cb000000000000000000000000000005c00594055204fa0481000000000000000000000460042903dc036e02ea025001a0,9⟩,
  ⟨[16,12],0x10000000000000451ca00000000210620a350,0x4c0584107602c0580b0820e80580b016030061f40300600580b0160300600c01813401003004000000030040080000000001c010020000000000000001c0100200000000000000000000070080080000000000000000000000000003e600000000000000000000000000000000000000000051600000000000000000000000000000000050b04d40487041900000000000000000000040303d70395033d02cf02400190,10⟩,
  ⟨[16,13],0xc51c930f,0xc010020060080100000000c0100200000000000006008010000000000000000001c020020000000000000000000000000010000000000000000000000000000000000000000270023901ec018901050060,11⟩,
  ⟨[16,14],0x51c92ce,0xf9003004008001f100600801000000000f80030040080000000000000004008008000000000000000000000002000000000000000000000000000000000000021301c6016300ea0050,12⟩,
  ⟨[16,15],0x841882ce,0x1ef0067b8018020047b401802004000001ec00600801000000000000030040000000000000000000000000020000000000000000000000000000000000000239020d01cb017300fa0060,13⟩,
  ⟨[16,16],0x418828d,0x1eb3d400c011e93d000c0100200079cf30030040080000000000c01000000000000000000000000400000000000000000000000000000000001e701a5014d00df0050,14⟩,
  ⟨[17,6],0x20000000000000021460000000010c51c92cd0000010c520a34e3d1,0x2784f034068f281a0340740e81a0340740e81d03a7900c00c0180d40600c018030f180c018030060110227880f80c01803008811022044f0867018030060110220440881302678018831018030088110220440981302604c01002004008010000000000000400800800000000000001df0080100100000000000000000778ee8040080100000000000000000000000ee000000010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ac0000000000000000000000000000000000000896085f081d00000000000000000000081207f107ba076d070a0691060200000000000005f705d6059f054704d9044a03b0030b0250,4⟩,
  ⟨[17,7],0x100000000000000110500000000008418828d00000008620a34e410,0x13c0d01a0340680e81a0340740e81d08e0301a80c0180301a80c0180300601103e0300600c018044088113b619c0600c0180440881102204ced1d90620300600c0220440881102604c0980200476003800000000001d700e00800000000000001d60080100000000000000000000754ea0040080100000000000000000000000e99d20000000100000000000000000000000003a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000083e0000000000000000000000000000000000000833080707d000000000000000000000000007ba078e074c06f4068605f7000000000000000005e1059f054704d9044a03b003000250,5⟩,
  ⟨[17,8],0x314724b34f,0x8000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,6⟩,
  ⟨[17,9],0x314724b34f,0x40000000000001c0000000000000000008000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,7⟩,
  ⟨[17,10],0x314724b34f,0x1c0100000e0080000000001c010000000000000000e010000000000000000000001c02000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,8⟩,
  ⟨[17,11],0x210620a30e,0xe00003802000000038020000000000000e008000000000000000000e00800000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000002c20296025401fc018e010a0070,9⟩,
  ⟨[17,12],0x10620a30e,0x1807000000018070040000000000600801000000000000000060080100000000000000000000038020000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,10⟩,
  ⟨[17,13],0xc51c92cd,0x3a000c0100300e008000000060080100000000000003004008000000000000000000e008000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,11⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,14],0x51c92ce,0xe79ce006008001cd39800801000000000e59ca00400800000000000000040080080000000000000000000000e4804000000000000000000000000000000000021301c6016300ea0050,12⟩,
  ⟨[17,15],0x418828d,0x1c838e00c011c638a00801000000710e18020040000000000001c01000000000000000000000000000000000000000000000000000000000001e701a5014d00df0050,13⟩,
  ⟨[17,16],0x114728d,0x670801802004000e08030040080000000000c03802000000000000000000000400000000000000000000000000000000001d1019a014d00df0050,14⟩,
  ⟨[17,17],0x114728d,0x470001802004000df9be006008010000006f4de003000000000000000000000400800000000000000000000000000000001d1019a014d00df0050,15⟩,
  ⟨[18,6],0x418828c390,0x1000000000000000080080000000000000000008010000000000000000000000002004008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,4⟩,
  ⟨[18,7],0x314724b34f,0x80000000000000000008000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,5⟩,
  ⟨[18,8],0x314724b34f,0x4000000000000080000000000000000008000000000000000000000001002000000000000000000000000000801000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,6⟩,
  ⟨[18,9],0x314724b34f,0x40000000000001c0100000000000000008008000000000000000000001002000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,7⟩,
  ⟨[18,10],0x10620a30e,0x1002000000010020000000000000e00800000000000000000080080000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,8⟩,
  ⟨[18,11],0x10620a30e,0x3802000000038020040000000000e008010000000000000000e0100100000000000000000000020000040000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,9⟩,
  ⟨[18,12],0xc51c92cd,0x6000000030040000000000e00801000000000000070040080000000000000000004000000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,10⟩,
  ⟨[18,13],0x51c92ce,0x18030040080000300600801000000000018030040080000000000000007004000000000000000000000000002000000000000000000000000000000000000021301c6016300ea0050,11⟩,
  ⟨[18,14],0x418828c,0x37600c0100237400c01002000000dc8030040080000000000002002000000000000000000000000000000000000000000000000000000001dc019a014200d40050,12⟩,
  ⟨[18,15],0x114728d,0x46e001802004000db8030040080000000000c01000000000000000000000000400000000000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[18,16],0x114728d,0x66d8da803004008da1b3006008010000006c80180200000000000000000001b100800000000000000000000000000000001d1019a014d00df0050,14⟩,
  ⟨[18,17],0xc624c,0x18020006c0d7803004008001ae35a00000000000000000000080100000000000000000000000000000169012700c40040,15⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,18],0x8620b,0xc019ac35600c018020046a801802000000000000000100000000000000000000000000000153011100b90040,16⟩,
  ⟨[19,5],0x418828c390,0x1000000000000000080080000000000000000008010000000000000000000000002004008000000000000000000000000000004008008000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,3⟩,
  ⟨[19,6],0x314724b34f,0x80000000000000000008000000000000000000000001002000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,4⟩,
  ⟨[19,7],0x314724b34f,0x80000000000000000008000000000000000000000001002000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,5⟩,
  ⟨[19,8],0x10620a30e,0x80000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,6⟩,
  ⟨[19,9],0x10620a30e,0x10000000000000000800000000000000000000080000000000000000000000000020040000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,7⟩,
  ⟨[19,10],0x10620a30e,0x3802000000038020000000000000e008000000000000000000e0080000000000000000000000020040000000000000000000000000000d48000000000000000000000000000000000000286024401ec017e00fa0060,8⟩,
  ⟨[19,11],0xc51c92cd,0xe000000070040000000000400800000000000000040040000000000000000000008008000000000000000000000000004000000000000000000000000000000000024f021801cb016800ef0060,9⟩,
  ⟨[19,12],0x51c92cd,0x300e0000000000e0080100000000000003004008000000000000000000e008000000000000000000000000004000000000000000000000000000000000020801bb015800df0050,10⟩,
  ⟨[19,13],0x418828c,0x601c0100000600801000000000018020040000000000000002002000000000000000000000000800000000000000000000000000000001dc019a014200d40050,11⟩,
  ⟨[19,14],0x418828c,0x35069c0180234c69401002000000d21a30040080000000000002004004000000000000000000000000000000000000000000000000000001dc019a014200d40050,12⟩,
  ⟨[19,15],0x114728d,0x668801802004000d08030040080000000000c03802000000000000000000000400000000000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[19,16],0x14724b,0x34067c01802004678ce8030040080000000601c01000000000000000000000000000000000000000000000000169011c00b90040,14⟩,
  ⟨[19,17],0x9,0x10,15⟩,
  ⟨[19,18],0x9,0x10,16⟩,
  ⟨[19,19],0x8,0x10,17⟩]
def gateData7 : Array RowGate := #[
  ⟨[20,5],0x314724b34f,0x80000000000000000008000000000000000000000001002000000000000000000000000000801002000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,3⟩,
  ⟨[20,6],0x14724b34f,0x8000000000000000000800000000000000000000000100200000000000000000000000000080100100000000000000000000000000000000000000000000000000000000000000000000002bd0270020d019401050060,4⟩,
  ⟨[20,7],0x10620a30e,0x80000000000000000000000000020020000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,5⟩,
  ⟨[20,8],0x10620a30e,0x10000000000000000400000000000000000000080000000000000000000000000020040000000000000000000000000000020040000000000000000000000000000000000286024401ec017e00fa0060,6⟩,
  ⟨[20,9],0x10620a30e,0x10000000000000000800800000000000000000080080000000000000000000000038040000000000000000000000000000000040080000000000000000000000000000000286024401ec017e00fa0060,7⟩,
  ⟨[20,10],0x51c92cd,0x20040000000000400800000000000000040040000000000000000000008008000000000000000000000000000008000000000000000000000000000000020801bb015800df0050,8⟩,
  ⟨[20,11],0x51c92cd,0x70040000000000e00801000000000000070040080000000000000000008010000000000000000000000000004000000000000000000000000000000000020801bb015800df0050,9⟩,
  ⟨[20,12],0x418828c,0x60000000000e00800000000000038020040000000000000001000000000000000000000000000000000000000000000000000000000001dc019a014200d40050,10⟩,
  ⟨[20,13],0xa,0x10,11⟩,
  ⟨[20,14],0xa,0x10,12⟩,
  ⟨[20,15],0x9,0x10,13⟩,
  ⟨[20,16],0x9,0x10,14⟩,
  ⟨[20,17],0x9,0x10,15⟩,
  ⟨[20,18],0x8,0x10,16⟩,
  ⟨[20,19],0x8,0x10,17⟩,
  ⟨[20,20],0x8,0x10,18⟩]
def gateData8 : Array RowGate := #[
  ⟨[21,5],0x14724b34f,0x8000000000000000000800000000000000000000000100200000000000000000000000000080100200000000000000000000000000000000200400000000000000000000000000000000002bd0270020d019401050060,3⟩,
  ⟨[21,6],0x10620a30e,0x80000000000000000000000000020040000000000000000000000000000000040000000000000000000000000000000000286024401ec017e00fa0060,4⟩,
  ⟨[21,7],0x10620a30e,0x80000000000000000000000000020040000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,5⟩,
  ⟨[21,8],0x51c92cd,0x8000000000000000000000000000004000000000000000000000000000000000020801bb015800df0050,6⟩,
  ⟨[21,9],0xb,0x10,7⟩,
  ⟨[21,10],0xb,0x10,8⟩,
  ⟨[21,11],0xa,0x10,9⟩,
  ⟨[21,12],0xa,0x10,10⟩,
  ⟨[21,13],0xa,0x10,11⟩,
  ⟨[21,14],0x9,0x10,12⟩,
  ⟨[21,15],0x9,0x10,13⟩,
  ⟨[21,16],0x9,0x10,14⟩,
  ⟨[21,17],0x8,0x10,15⟩,
  ⟨[21,18],0x8,0x10,16⟩,
  ⟨[21,19],0x8,0x10,17⟩,
  ⟨[21,20],0x8,0x10,18⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,21],0x7,0x10,19⟩,
  ⟨[22,5],0xc,0x10,3⟩,
  ⟨[22,6],0xc,0x10,4⟩,
  ⟨[22,7],0xb,0x10,5⟩,
  ⟨[22,8],0xb,0x10,6⟩,
  ⟨[22,9],0xb,0x10,7⟩,
  ⟨[22,10],0xa,0x10,8⟩,
  ⟨[22,11],0xa,0x10,9⟩,
  ⟨[22,12],0xa,0x10,10⟩,
  ⟨[22,13],0x9,0x10,11⟩,
  ⟨[22,14],0x9,0x10,12⟩,
  ⟨[22,15],0x9,0x10,13⟩,
  ⟨[22,16],0x8,0x10,14⟩,
  ⟨[22,17],0x8,0x10,15⟩,
  ⟨[22,18],0x8,0x10,16⟩,
  ⟨[22,19],0x8,0x10,17⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,20],0x7,0x10,18⟩,
  ⟨[22,21],0x7,0x10,19⟩,
  ⟨[22,22],0x7,0x10,20⟩,
  ⟨[23,4],0xc,0x10,2⟩,
  ⟨[23,5],0xc,0x10,3⟩,
  ⟨[23,6],0xb,0x10,4⟩,
  ⟨[23,7],0xb,0x10,5⟩,
  ⟨[23,8],0xb,0x10,6⟩,
  ⟨[23,9],0xa,0x10,7⟩,
  ⟨[23,10],0xa,0x10,8⟩,
  ⟨[23,11],0xa,0x10,9⟩,
  ⟨[23,12],0x9,0x10,10⟩,
  ⟨[23,13],0x9,0x10,11⟩,
  ⟨[23,14],0x9,0x10,12⟩,
  ⟨[23,15],0x8,0x10,13⟩,
  ⟨[23,16],0x8,0x10,14⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,17],0x8,0x10,15⟩,
  ⟨[23,18],0x8,0x10,16⟩,
  ⟨[23,19],0x7,0x10,17⟩,
  ⟨[23,20],0x7,0x10,18⟩,
  ⟨[23,21],0x7,0x10,19⟩,
  ⟨[23,22],0x7,0x10,20⟩,
  ⟨[23,23],0x6,0x10,21⟩,
  ⟨[24,4],0xc,0x10,2⟩,
  ⟨[24,5],0xb,0x10,3⟩,
  ⟨[24,6],0xb,0x10,4⟩,
  ⟨[24,7],0xb,0x10,5⟩,
  ⟨[24,8],0xa,0x10,6⟩,
  ⟨[24,9],0xa,0x10,7⟩,
  ⟨[24,10],0xa,0x10,8⟩,
  ⟨[24,11],0x9,0x10,9⟩,
  ⟨[24,12],0x9,0x10,10⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,13],0x9,0x10,11⟩,
  ⟨[24,14],0x8,0x10,12⟩,
  ⟨[24,15],0x8,0x10,13⟩,
  ⟨[24,16],0x8,0x10,14⟩,
  ⟨[24,17],0x8,0x10,15⟩,
  ⟨[24,18],0x7,0x10,16⟩,
  ⟨[24,19],0x7,0x10,17⟩,
  ⟨[24,20],0x7,0x10,18⟩,
  ⟨[25,4],0xb,0x10,2⟩,
  ⟨[25,5],0xb,0x10,3⟩,
  ⟨[25,6],0xb,0x10,4⟩,
  ⟨[25,7],0xa,0x10,5⟩,
  ⟨[25,8],0xa,0x10,6⟩,
  ⟨[25,9],0xa,0x10,7⟩,
  ⟨[25,10],0x9,0x10,8⟩,
  ⟨[25,11],0x9,0x10,9⟩]
def gateData13 : Array RowGate := #[
  ⟨[25,12],0x9,0x10,10⟩,
  ⟨[25,13],0x8,0x10,11⟩,
  ⟨[25,14],0x8,0x10,12⟩,
  ⟨[25,15],0x8,0x10,13⟩,
  ⟨[25,16],0x8,0x10,14⟩,
  ⟨[25,17],0x7,0x10,15⟩,
  ⟨[26,4],0xb,0x10,2⟩,
  ⟨[26,5],0xb,0x10,3⟩,
  ⟨[26,6],0xa,0x10,4⟩,
  ⟨[26,7],0xa,0x10,5⟩,
  ⟨[26,8],0xa,0x10,6⟩,
  ⟨[26,9],0x9,0x10,7⟩,
  ⟨[26,10],0x9,0x10,8⟩,
  ⟨[26,11],0x9,0x10,9⟩,
  ⟨[26,12],0x8,0x10,10⟩,
  ⟨[26,13],0x8,0x10,11⟩]
def gateData14 : Array RowGate := #[
  ⟨[26,14],0x8,0x10,12⟩,
  ⟨[27,4],0xb,0x10,2⟩,
  ⟨[27,5],0xa,0x10,3⟩,
  ⟨[27,6],0xa,0x10,4⟩,
  ⟨[27,7],0xa,0x10,5⟩,
  ⟨[27,8],0x9,0x10,6⟩,
  ⟨[27,9],0x9,0x10,7⟩,
  ⟨[27,10],0x9,0x10,8⟩,
  ⟨[27,11],0x8,0x10,9⟩,
  ⟨[28,4],0xa,0x10,2⟩,
  ⟨[28,5],0xa,0x10,3⟩,
  ⟨[28,6],0xa,0x10,4⟩,
  ⟨[28,7],0x9,0x10,5⟩,
  ⟨[28,8],0x9,0x10,6⟩,
  ⟨[29,4],0xa,0x10,2⟩,
  ⟨[29,5],0xa,0x10,3⟩]
def gateData15 : Array RowGate := #[
  ⟨[10,10,10],0x110624b390,0x300600c0100200600c01002004008ce00300400801000000000000030040080100000000000000000000cd80700400000000000000000000000000000033400000000000000000000000000000000000000000030402d80296023301ba01200070,29⟩,
  ⟨[11,10,10],0xc620a34f,0xc0100233200c03802004008cc00300e0080100000000001003004008000000000000000032e00800000000000000000000000000000000000000000000000000000000000000000000000029c025a0202019401050060,29⟩,
  ⟨[11,11,9],0x10c620b34f,0x3006008011960060080100200400c03802004008000000006540100200000800000000000000003280080000000000000000000000000000000000000000000000000000000000000000000000002d802b70275021d01a401150070,30⟩,
  ⟨[11,11,10],0x851ca30f,0xc019930060080100200600c038020040000019200401c010020000000000000064401000000000000000000000000000064000000000000000000000000000000000000000027b024401f7018901050060,31⟩,
  ⟨[11,11,11],0x841c930e,0x31e00cc7003006008c680300600c010020046300100700400800000000000c5802004000000000000000000000000002000000000000000000000000000000000000025a022e01e1017e00fa0060,32⟩,
  ⟨[12,10,10],0xc51ca30f,0x600c010030060080100200600c0100200000000003006008010000000000000000001c0100200000000000000000000000001f802000000000000000000000000000000000000027b024401f7018901050060,29⟩,
  ⟨[12,11,9],0x10c520a30f,0x180300600801802004008010030060080100200000000003004008010000000000000000000c0100000000000000000000000000001f80000000000000000000000000000000000000002b70296025f0207019901150070,30⟩,
  ⟨[12,11,10],0x841c930e,0x600c0180200e008018030060080100000000c0180200400000000000000c50070040000000000000000000000000c4804000000000000000000000000000000000025a022e01e1017e00fa0060,31⟩,
  ⟨[12,11,11],0x441892ce,0x331000c0180300600c01802004008c3803006008010000000000000300e0080000000000000000000000020040000000000000000000000000000000000244021801d6017300fa0060,32⟩,
  ⟨[12,12,8],0x10c620b30f,0x600c0180200600c010020040080180300400801000000000c300300400801000000000000000000080100000000000000000000000000000100000000000000000000000000000000000000002cd02ac026a0212019901150070,33⟩,
  ⟨[12,12,9],0x851ca30e,0x180300600c0100700400c018020040080000030a00c0100200400000000000000c20030040000000000000000000000000020000000000000000000000000000000000000270023901ec017e00fa0060,34⟩,
  ⟨[12,12,10],0x441892ce,0x300600c0180300600c01802004008c1803004008010000000000000300e0080000000000000000000000c10040000000000000000000000000000000000244021801d6017300fa0060,35⟩,
  ⟨[12,12,11],0x31482cd,0x30200c0180300600c0180330000c01802004000000002fe00c03802000000000000000000000000800000000000000000000000000000001e701b0015800df0050,36⟩,
  ⟨[12,12,12],0x214728d,0x17e0065f4be00300600cbd97a006008010000005e401807004000000000000000017800001000000000000000000000000000001d1019a014d00df0050,37⟩,
  ⟨[13,10,10],0x841c930e,0x600801802004008bb80300e0080100000000c0180700400000000000000bb0020040000100000000000000000000ba800000000000000000000000000000000000025a022e01e1017e00fa0060,29⟩,
  ⟨[13,11,9],0x851ca30c,0x6008ba0030040080100300e00801002000000b980200600801000000000000002e4008000000000000000000000000000000000000000000000000000000000000025a022301d6016800e40060,30⟩]
def gateData16 : Array RowGate := #[
  ⟨[13,11,10],0x4418928d,0xcb880300e00801803004008010002e000c038070040000000000000800000004000000000000000016f000000000000000000000000000000000022e020201c0015d00ef0060,31⟩,
  ⟨[13,11,11],0x31482cd,0x2dc00c0180300600c010022da00c03802004000000002d801c01000000000000000000000000400000000000000000000000000000000001e701b0015800df0050,32⟩,
  ⟨[13,12,8],0x851ca30c,0x6008018030040080100300600801002000000b58020060080100000000000000004008000000000000000000000000000000000000000000000000000000000000025a022301d6016800e40060,33⟩,
  ⟨[13,12,9],0x8418928c,0x5a80180300601c01003006008010020005a40100700400800000000000010000000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,34⟩,
  ⟨[13,12,10],0x31482cd,0x600c0180300600c010022d000803802004000000002ce01c01000000000000000000000016600000000000000000000000000000000001e701b0015800df0050,35⟩,
  ⟨[13,12,11],0x214828d,0x180300600c018030065940180300e0080100000000c03802000000000000000000000400800000000000000000000000000000001dc01a5014d00df0050,36⟩,
  ⟨[13,12,12],0x10624c,0x5900180300658c018030040080000300e00800000000000000000080100000000000000000000000000000169012700c40040,37⟩,
  ⟨[13,13,8],0x8418928c,0xc0180300600801003006008010020005880100200400800000000000010000000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,38⟩,
  ⟨[13,13,9],0x4418828d,0x196100600c0116000600c0100200457c010020040000000000000801000000000000000000000015e000000000000000000000000000000000022301f701b5015d00ef0060,39⟩,
  ⟨[13,13,10],0x314828d,0xc0180300600c018030045740180200e0080000000000c03802000000000000000000015c00800000000000000000000000000000001dc01a5014d00df0050,40⟩,
  ⟨[13,13,11],0x214728c,0x2b600cad00300600c0195900600c03802000000ac003004008000000000000000000801000000000000000000000000000001c6018f014200d40050,41⟩,
  ⟨[13,13,12],0xc624b,0x15700600cab15500600c010022a800c0380200000000000000010000000000000000000000000000015e011c00b90040,42⟩,
  ⟨[13,13,13],0xc624a,0x2a6548019512a053ca7003006534a600300e008000000000000200000000000000000000000000153011100ae0040,43⟩,
  ⟨[14,10,10],0x8418928c,0xc0180300400c010030060080100000000c0180700400000000000000020020040000000000000000000000000000000000000000000000000000022301f701b5015200e40060,29⟩,
  ⟨[14,11,9],0x8418928c,0xc0180300400c010030040080100000000c0180200400000000000000010020000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,30⟩,
  ⟨[14,11,10],0x431482cd,0x300600c018030040080100000600c038020000000000029601c02002004000000000000000014a008000000000000000000000000000000021801f701c0016800ef0060,31⟩]
def gateData17 : Array RowGate := #[
  ⟨[14,11,11],0x31482cd,0x29200c0180300600c0100229000c018020040000000028e00c03804004000000000000000000400001000000000000000000000000000001e701b0015800df0050,32⟩,
  ⟨[14,12,8],0x8418928c,0xc01803004008010030040080100000000c0180200400000000000000010000000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,33⟩,
  ⟨[14,12,9],0x4418928d,0xc0180300600c018030040080100028c00c018020040000000000000c010020000000000000000000000008000000000000000000000000000000022e020201c0015d00ef0060,34⟩,
  ⟨[14,12,10],0x314828d,0xc0180300600c01802004514018030040080000000000c03802004000000000000000014400001000000000000000000000000000001dc01a5014d00df0050,35⟩,
  ⟨[14,12,11],0x210620b,0x50c0180300600c018030060080100000001c0100000000000000000000020000000000000000000000000018f0163012100c90050,36⟩,
  ⟨[14,12,12],0x10620b,0x14228200c0194027e00c0100200000c02002000000000000000100000400000000000000000000000153011100b90040,37⟩,
  ⟨[14,13,8],0x8418928c,0xc0180300600801003006008010020004f80180200400800000000000038020000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,38⟩,
  ⟨[14,13,9],0x431482cd,0x300600c010030060080100227a00c010020000000000027800c03802000000000000000000013b000000000000000000000000000000000021801f701c0016800ef0060,39⟩,
  ⟨[14,13,10],0x210620b,0xc0180300600c010030060080000000001c0100000000000000000000000000000000000000000000000018f0163012100c90050,40⟩,
  ⟨[14,13,11],0x210620a,0x9d13927000c0180326e00c03802000000018040040000000000000000000000000000000000000000001840158011600be0050,41⟩,
  ⟨[14,13,12],0xc51ca,0x13626a00c9a1330060080100700800800000000000000000080000000000000000000013200fb00ae0040,42⟩,
  ⟨[14,13,13],0xc51c9,0x2644c40193025e4b80180300601c02002000000000000000000000000000000000012700f000a30040,43⟩,
  ⟨[14,14,7],0x8418928c,0xc0180300600801003006008010020004b49600300400800000000000010000000000000000000000000000000000000000000000000000000000022301f701b5015200e40060,44⟩,
  ⟨[14,14,8],0x431482cd,0x300600c010030060080100225600c010020000000000025400c010000000000000000000000000000000000000000000000000000000000021801f701c0016800ef0060,45⟩,
  ⟨[14,14,9],0x210620b,0xc0180300600801003004008000000000080100000000000000000000000000000000000000000000000018f0163012100c90050,46⟩,
  ⟨[14,14,10],0x10620b,0x12900600c0192800601c0100000001001000000000000000000000000000000000000000000000000153011100b90040,47⟩]
def gateData18 : Array RowGate := #[
  ⟨[14,14,11],0x10620a,0x24e4980180324a4900180700400091807008000000000000000000000000000000000000000000148010600ae0040,48⟩,
  ⟨[14,14,12],0x451ca,0xc9112100600c0100300e00800000000000020000000000000000000000000013200fb00ae0040,49⟩,
  ⟨[14,14,13],0x441ca,0x9011f23c4740191c00601c01000000000020040000000000000000000000012700fb00ae0040,50⟩,
  ⟨[14,14,14],0x4189,0x46c8d11923000c0380400400000004008000000000000000000000d500930030,51⟩,
  ⟨[15,10,10],0x314724b,0xc018020060080100200001c0380000000000000004008000000000000000000000000000000000000000000000000001b00179012c00c90050,29⟩,
  ⟨[15,11,9],0x314724b,0xc0180200e008010020000080100000000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,30⟩,
  ⟨[15,11,10],0x314724b,0x45c0180300600c0380200400c0380200000000000008008010000000000000000000000000000000000000000000000001b00179012c00c90050,31⟩,
  ⟨[15,11,11],0x210620b,0xc0180300600c01003004008000000000100100000000000000000010000000000000000000000000000018f0163012100c90050,32⟩,
  ⟨[15,12,8],0x314724b,0xc01002006008010020000080100000000000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,33⟩,
  ⟨[15,12,9],0x314724b,0xc0180300600c0380200400c0100200000000000004008000000000000000000000000000000000000000000000000001b00179012c00c90050,34⟩,
  ⟨[15,12,10],0x314724b,0xc0180300600c0180300400c018020040000000000e008010000000000000000001000000000000000000000000000001b00179012c00c90050,35⟩,
  ⟨[15,12,11],0x10620b,0x300600c018030060080100000001c01000000000000000000100200000000000000000000000000153011100b90040,36⟩,
  ⟨[15,12,12],0xc51ca,0x11600600c8a8030040080000700400000000000000020040000000000000000000000013200fb00ae0040,37⟩,
  ⟨[15,13,8],0x314724b,0xc0180200600c010020040080100200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,38⟩,
  ⟨[15,13,9],0x314724b,0xc0180300600c0180200400c010020000000000000e008000000000000000000000000000000000000000000000000001b00179012c00c90050,39⟩,
  ⟨[15,13,10],0x210620a,0x180300600c0180300600c01000000000038020000000000000000000000000000000000000000000001840158011600be0050,40⟩]
def gateData19 : Array RowGate := #[
  ⟨[15,13,11],0x10620a,0x22800c0180322600c0180200000001807004000000000000000200000000000000000000000000148010600ae0040,41⟩,
  ⟨[15,13,12],0xc51c9,0x2244440191021e00c0100200601c01000000000000040080000000000000000000012700f000a30040,42⟩,
  ⟨[15,13,13],0x441ca,0x3e90e21a4300190b00601001000000000020040080000000000000000000012700fb00ae0040,43⟩,
  ⟨[15,14,7],0x314724b,0xc0180200600c010020044280100200000000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,44⟩,
  ⟨[15,14,8],0x314724b,0xc0180300600c0180200400c0100200000000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,45⟩,
  ⟨[15,14,9],0x210620a,0x180300600c0180200600801000000000010020000000000000000000000000000000000000000000001840158011600be0050,46⟩,
  ⟨[15,14,10],0x10620a,0x21200c0180321000c0180200000003802000000000000000000200000000000000000000000000148010600ae0040,47⟩,
  ⟨[15,14,11],0xc51c9,0x20e00c0190600600c0100000601c00000000000000040000000000000000000000012700f000a30040,48⟩,
  ⟨[15,14,12],0x441ca,0x8290420600c0110200600800000000000020040080000000000000000000012700fb00ae0040,49⟩,
  ⟨[15,14,13],0x4189,0x404800ff1fc3f40380200000000004008000000000000000000000d500930030,50⟩,
  ⟨[15,14,14],0x3189,0x7e0fb0f800c0380400400000004008010000000000000000000d500930030,51⟩,
  ⟨[15,15,7],0x314724b,0xc0180300600c018020043e80180200400000000004000000000000000000000000000000000000000000000000000001b00179012c00c90050,52⟩,
  ⟨[15,15,8],0x210620a,0x180300600c0180200600c01000000000010000000000000000000000000000000000000000000000001840158011600be0050,53⟩,
  ⟨[15,15,9],0x10620a,0x1f200c018031f000c0100200000001802000000000000000000000000000000000000000000000148010600ae0040,54⟩,
  ⟨[15,15,10],0xc51c9,0x1ee00c018f60060080100000e00800000000000000000000000000000000000000012700f000a30040,55⟩,
  ⟨[15,15,11],0x441ca,0x3e8f500601c0100300800800000000000020040000000000000000000000012700fb00ae0040,56⟩]
def gateData20 : Array RowGate := #[
  ⟨[15,15,12],0x4189,0x3d0798f200601c0200200000000000008000000000000000000000d500930030,57⟩,
  ⟨[15,15,13],0x4189,0x3c4780ef1dc00c0380400400000004000000000000000000000000d500930030,58⟩,
  ⟨[15,15,14],0x2148,0x3b47600300e01000000008000000000000000000000bf00880030,59⟩,
  ⟨[15,15,15],0x3147,0x3ac7507c1d200c03802000010000000000000000000b4007d0030,60⟩,
  ⟨[16,10,10],0x314724b,0xc018030060080100200000c0380200000000000008010010000000000000000001000000000000000000000000000001b00179012c00c90050,29⟩,
  ⟨[16,11,9],0x314724b,0xc018030060080100200000c010020000000000000e008000000000000000000000000000000000000000000000000001b00179012c00c90050,30⟩,
  ⟨[16,11,10],0x10620b,0x3006008010030040080000000001002000000000000000000000200000000000000000000000000153011100b90040,31⟩,
  ⟨[16,11,11],0x10620a,0xf600c0180200600c0100200000003804000000000000000000000400000000000000000000000148010600ae0040,32⟩,
  ⟨[16,12,8],0x314724b,0xc010020060080100200000c010020000000000000e008000000000000000000000000000000000000000000000000001b00179012c00c90050,33⟩,
  ⟨[16,12,9],0x314724b,0xc0180300600c0180200400c018020000000000000601c010000000000000000000000000000000000000000000000001b00179012c00c90050,34⟩,
  ⟨[16,12,10],0x10620a,0xf600c0180200600c0100000000003804000000000000000000000000000000000000000000000148010600ae0040,35⟩,
  ⟨[16,12,11],0x10620a,0x1d039c730031ca00c0380200000001804004000000000000000200000000000000000000000000148010600ae0040,36⟩,
  ⟨[16,12,12],0xc51c9,0x1c838c3d0e21c200c0100200e01001000000000000040000000000000000000000012700f000a30040,37⟩,
  ⟨[16,13,8],0x314724b,0xc0180200600c0100200400c018020000000000000e008000000000000000000000000000000000000000000000000001b00179012c00c90050,38⟩,
  ⟨[16,13,9],0x10620a,0x600c0100200600c0100000000003802000000000000000000000000000000000000000000000148010600ae0040,39⟩,
  ⟨[16,13,10],0x10620a,0x1c037c018031bc00c0380200000001804004000000000000000000000000000000000000000000148010600ae0040,40⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,13,11],0xc51c9,0x1ba3703d0db00601c0100000e01000000000000000000000000000000000000000012700f000a30040,41⟩,
  ⟨[16,13,12],0x441ca,0x18da00600c0100300e01001000000000020040080000000000000000000012700fb00ae0040,42⟩,
  ⟨[16,13,13],0x4189,0x3646c0d700600c0380400000000004008000000000000000000000d500930030,43⟩,
  ⟨[16,14,7],0x314724b,0xc0180200600c010020043580180200400000000000008000000000000000000000000000000000000000000000000001b00179012c00c90050,44⟩,
  ⟨[16,14,8],0x10620a,0x600c0100200600c0100000000000000000000000000000000000000000000000000000000000148010600ae0040,45⟩,
  ⟨[16,14,9],0x10620a,0x1aa00c018021a800c0100200000001004000000000000000000000000000000000000000000000148010600ae0040,46⟩,
  ⟨[16,14,10],0xc51c9,0x1a6348018d10060080100000400000000000000000000000000000000000000000012700f000a30040,47⟩,
  ⟨[16,14,11],0xc51c9,0x1a000c018cf00600c0100200601c00000000000000040000000000000000000000012700f000a30040,48⟩,
  ⟨[16,14,12],0x4189,0x3386680300600c0100000000000004008000000000000000000000d500930030,49⟩,
  ⟨[16,14,13],0x4188,0x660cb1943246400300400000000008000000000000000000000ca00880030,50⟩,
  ⟨[16,14,14],0x2148,0x31c6300300e00800000008010000000000000000000bf00880030,51⟩,
  ⟨[16,15,7],0x10620a,0x600c0100218a00c0100200000000000000000000000000000000000000000000000000000000148010600ae0040,52⟩,
  ⟨[16,15,8],0x10620a,0x18800c0180218600c0380200000001000000000000000000000000000000000000000000000000148010600ae0040,53⟩,
  ⟨[16,15,9],0xc51c9,0x18400c018c10060080100000400000000000000000000000000000000000000000012700f000a30040,54⟩,
  ⟨[16,15,10],0xc51c9,0x18000c018bf00600c0100200e00800000000000000000000000000000000000000012700f000a30040,55⟩,
  ⟨[16,15,11],0x4189,0x2f80180300401c0100000000000004000000000000000000000000d500930030,56⟩]
def gateData22 : Array RowGate := #[
  ⟨[16,15,12],0x4188,0x5e8bc17600c0180700400000000008000000000000000000000ca00880030,57⟩,
  ⟨[16,15,13],0x2148,0x2e85c80300e00800000008000000000000000000000bf00880030,58⟩,
  ⟨[16,15,14],0x7,0x1000000000000000000010,59⟩,
  ⟨[16,15,15],0x6,0x10,60⟩,
  ⟨[16,16,6],0x10620a,0x17000c0100216e00c0100200000003802000000000000000000000000000000000000000000000148010600ae0040,61⟩,
  ⟨[16,16,7],0x10620a,0x16c00c0180216a2d00180200400001000000000000000000000000000000000000000000000000148010600ae0040,62⟩,
  ⟨[16,16,8],0xc51c9,0x16600c018b200601c0100000400000000000000000000000000000000000000000012700f000a30040,63⟩,
  ⟨[16,16,9],0xc51c9,0x16200c018b000600c0100200600800000000000000000000000000000000000000012700f000a30040,64⟩,
  ⟨[16,16,10],0x4189,0x2bc0180300401c0100000000000004000000000000000000000000d500930030,65⟩,
  ⟨[16,16,11],0x4188,0x570ad00600c0180700000000000008000000000000000000000ca00880030,66⟩,
  ⟨[16,16,12],0x2148,0x2b05580300e00000000008000000000000000000000bf00880030,67⟩,
  ⟨[16,16,13],0x7,0x1000000000000000000010,68⟩,
  ⟨[16,16,14],0x6,0x2000000000000000010,69⟩,
  ⟨[16,16,15],0x6,0x10,70⟩,
  ⟨[16,16,16],0x6,0x2000000000000000010,71⟩,
  ⟨[17,10,10],0x10620a,0x60080100200e0080000000000002002000000000000000000000000000000000000000000000148010600ae0040,29⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,11,9],0x10620a,0xe008010000040080000000000001000000000000000000000000000000000000000000000000148010600ae0040,30⟩,
  ⟨[17,11,10],0x10620a,0x600c010020060080100000000002004000000000000000000200000000000000000000000000148010600ae0040,31⟩,
  ⟨[17,11,11],0x10620a,0xf200c0180300600c0100200000003804000000000000000000200400000000000000000000000148010600ae0040,32⟩,
  ⟨[17,12,8],0x10620a,0x6008010020040080000000000001000000000000000000000000000000000000000000000000148010600ae0040,33⟩,
  ⟨[17,12,9],0x10620a,0x600c010020060080000000000003802000000000000000000000000000000000000000000000148010600ae0040,34⟩,
  ⟨[17,12,10],0x10620a,0xf200c0180300600c0100000000003804000000000000000000200000000000000000000000000148010600ae0040,35⟩,
  ⟨[17,12,11],0xc51c9,0x1542a4018030060080000000e00800000000000000040000000000000000000000012700f000a30040,36⟩,
  ⟨[17,12,12],0xc51c9,0x15029c3c0a614a00c0100200601c01000000000000040080000000000000000000012700f000a30040,37⟩,
  ⟨[17,13,8],0x10620a,0x600c010020060080000000000001000000000000000000000000000000000000000000000000148010600ae0040,38⟩,
  ⟨[17,13,9],0x10620a,0x600c0180200600c0100000000003802000000000000000000000000000000000000000000000148010600ae0040,39⟩,
  ⟨[17,13,10],0xc51c9,0x14800c018030060080000000e00800000000000000040000000000000000000000012700f000a30040,40⟩,
  ⟨[17,13,11],0xc51c9,0x1462883c0a100600c0100000601c00000000000000000000000000000000000000012700f000a30040,41⟩,
  ⟨[17,13,12],0x7,0x10,42⟩,
  ⟨[17,13,13],0x7,0x10,43⟩,
  ⟨[17,14,7],0x10620a,0x600c010020060080100000000001000000000000000000000000000000000000000000000000148010600ae0040,44⟩,
  ⟨[17,14,8],0x10620a,0x600c0180200600c0100000000001000000000000000000000000000000000000000000000000148010600ae0040,45⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,14,9],0xc51c9,0x600c018030040080000000e00000000000000000000000000000000000000000012700f000a30040,46⟩,
  ⟨[17,14,10],0xc51c9,0x14027c0189e0060080100000e00800000000000000000000000000000000000000012700f000a30040,47⟩,
  ⟨[17,14,11],0x7,0x10,48⟩,
  ⟨[17,14,12],0x7,0x10,49⟩,
  ⟨[17,14,13],0x7,0x10,50⟩,
  ⟨[17,14,14],0x7,0x1000000000000000000010,51⟩,
  ⟨[17,15,7],0x10620a,0x600c0180213a00c0100200000001000000000000000000000000000000000000000000000000148010600ae0040,52⟩,
  ⟨[17,15,8],0xc51c9,0x600c018030060080000000400000000000000000000000000000000000000000012700f000a30040,53⟩,
  ⟨[17,15,9],0xc51c9,0x13800c0189b0060080100000600800000000000000000000000000000000000000012700f000a30040,54⟩,
  ⟨[17,15,10],0x7,0x10,55⟩,
  ⟨[17,15,11],0x7,0x10,56⟩,
  ⟨[17,15,12],0x7,0x10,57⟩,
  ⟨[17,15,13],0x7,0x10,58⟩,
  ⟨[17,15,14],0x6,0x10,59⟩,
  ⟨[17,15,15],0x6,0x10,60⟩,
  ⟨[17,16,6],0x10620a,0x13400c0180213200c0100200000003802000000000000000000000000000000000000000000000148010600ae0040,61⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,16,7],0xc51c9,0x600c018980060080100000400000000000000000000000000000000000000000012700f000a30040,62⟩,
  ⟨[17,16,8],0xc51c9,0x12e00c0189600600c0100000600800000000000000000000000000000000000000012700f000a30040,63⟩,
  ⟨[17,16,9],0x7,0x10,64⟩,
  ⟨[17,16,10],0x7,0x10,65⟩,
  ⟨[17,16,11],0x7,0x10,66⟩,
  ⟨[17,16,12],0x7,0x10,67⟩,
  ⟨[17,16,13],0x6,0x10,68⟩,
  ⟨[17,16,14],0x6,0x2000000000000000010,69⟩,
  ⟨[17,16,15],0x6,0x2000000000000000010,70⟩,
  ⟨[17,16,16],0x6,0x2000000000000000010,71⟩,
  ⟨[17,17,6],0xc51c9,0x12a00c0189412600c0180200400000000000000000000000000000000000000000012700f000a30040,72⟩,
  ⟨[17,17,7],0xc51c9,0x1242440189011e2380180300600800000000000000000000000000000000000000012700f000a30040,73⟩,
  ⟨[17,17,8],0x7,0x10,74⟩,
  ⟨[17,17,9],0x7,0x10,75⟩,
  ⟨[17,17,10],0x7,0x10,76⟩,
  ⟨[17,17,11],0x7,0x10,77⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,17,12],0x6,0x10,78⟩,
  ⟨[17,17,13],0x6,0x10,79⟩,
  ⟨[17,17,14],0x6,0x2000000000000000010,80⟩,
  ⟨[17,17,15],0x6,0x2000000000000000010,81⟩,
  ⟨[17,17,16],0x5,0x4000000000000010,82⟩,
  ⟨[17,17,17],0x5,0x4000000000000010,83⟩,
  ⟨[18,10,10],0x10620a,0x6008010020060080100000000002004000000000000000000000000000000000000000000000148010600ae0040,29⟩,
  ⟨[18,11,9],0x10620a,0xe008010000060080000000000003802000000000000000000000000000000000000000000000148010600ae0040,30⟩,
  ⟨[18,11,10],0x8,0x10,31⟩,
  ⟨[18,11,11],0x8,0x10,32⟩,
  ⟨[18,12,8],0x10620a,0x6008010020060080000000000003800000000000000000000000000000000000000000000000148010600ae0040,33⟩,
  ⟨[18,12,9],0x8,0x10,34⟩,
  ⟨[18,12,10],0x8,0x10,35⟩,
  ⟨[18,12,11],0x8,0x10,36⟩,
  ⟨[18,12,12],0x7,0x10,37⟩,
  ⟨[18,13,8],0x8,0x10,38⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,13,9],0x8,0x10,39⟩,
  ⟨[18,13,10],0x8,0x10,40⟩,
  ⟨[18,13,11],0x7,0x10,41⟩,
  ⟨[18,13,12],0x7,0x10,42⟩,
  ⟨[18,13,13],0x7,0x10,43⟩,
  ⟨[18,14,7],0x8,0x10,44⟩,
  ⟨[18,14,8],0x8,0x10,45⟩,
  ⟨[18,14,9],0x8,0x10,46⟩,
  ⟨[18,14,10],0x7,0x10,47⟩,
  ⟨[18,14,11],0x7,0x10,48⟩,
  ⟨[18,14,12],0x7,0x10,49⟩,
  ⟨[18,14,13],0x7,0x1000000000000000000010,50⟩,
  ⟨[18,14,14],0x6,0x2000000000000000010,51⟩,
  ⟨[18,15,7],0x8,0x10,52⟩,
  ⟨[18,15,8],0x8,0x10,53⟩,
  ⟨[18,15,9],0x7,0x10,54⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,15,10],0x7,0x10,55⟩,
  ⟨[18,15,11],0x7,0x10,56⟩,
  ⟨[18,15,12],0x7,0x10,57⟩,
  ⟨[18,15,13],0x6,0x10,58⟩,
  ⟨[18,15,14],0x6,0x10,59⟩,
  ⟨[18,15,15],0x6,0x10,60⟩,
  ⟨[18,16,6],0x8,0x10,61⟩,
  ⟨[18,16,7],0x8,0x10,62⟩,
  ⟨[18,16,8],0x7,0x10,63⟩,
  ⟨[18,16,9],0x7,0x10,64⟩,
  ⟨[18,16,10],0x7,0x10,65⟩,
  ⟨[18,16,11],0x7,0x10,66⟩,
  ⟨[18,16,12],0x6,0x10,67⟩,
  ⟨[18,16,13],0x6,0x10,68⟩,
  ⟨[18,16,14],0x6,0x2000000000000000010,69⟩,
  ⟨[18,16,15],0x6,0x2000000000000000010,70⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,16,16],0x5,0x10,71⟩,
  ⟨[18,17,6],0x8,0x10,72⟩,
  ⟨[18,17,7],0x7,0x10,73⟩,
  ⟨[18,17,8],0x7,0x10,74⟩,
  ⟨[18,17,9],0x7,0x10,75⟩,
  ⟨[18,17,10],0x7,0x10,76⟩,
  ⟨[18,17,11],0x6,0x10,77⟩,
  ⟨[18,17,12],0x6,0x10,78⟩,
  ⟨[18,17,13],0x6,0x10,79⟩,
  ⟨[18,17,14],0x6,0x2000000000000000010,80⟩,
  ⟨[18,17,15],0x5,0x10,81⟩,
  ⟨[18,17,16],0x5,0x4000000000000010,82⟩,
  ⟨[18,17,17],0x5,0x4000000000000010,83⟩,
  ⟨[18,18,6],0x7,0x10,84⟩,
  ⟨[18,18,7],0x7,0x10,85⟩,
  ⟨[18,18,8],0x7,0x10,86⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,18,9],0x7,0x10,87⟩,
  ⟨[18,18,10],0x6,0x10,88⟩,
  ⟨[18,18,11],0x6,0x10,89⟩,
  ⟨[18,18,12],0x6,0x10,90⟩,
  ⟨[18,18,13],0x6,0x2000000000000000010,91⟩,
  ⟨[18,18,14],0x5,0x10,92⟩,
  ⟨[18,18,15],0x5,0x4000000000000010,93⟩,
  ⟨[18,18,16],0x5,0x4000000000000010,94⟩,
  ⟨[18,18,17],0x5,0x4008000000000010,95⟩,
  ⟨[18,18,18],0x4,0x8000000000010,96⟩,
  ⟨[19,10,10],0x8,0x10,29⟩,
  ⟨[19,11,9],0x8,0x10,30⟩,
  ⟨[19,11,10],0x8,0x10,31⟩,
  ⟨[19,11,11],0x8,0x10,32⟩,
  ⟨[19,12,8],0x8,0x10,33⟩,
  ⟨[19,12,9],0x8,0x10,34⟩]
def gateData31 : Array RowGate := #[
  ⟨[19,12,10],0x8,0x10,35⟩,
  ⟨[19,12,11],0x7,0x10,36⟩,
  ⟨[19,12,12],0x7,0x10,37⟩,
  ⟨[19,13,8],0x8,0x10,38⟩,
  ⟨[19,13,9],0x8,0x10,39⟩,
  ⟨[19,13,10],0x7,0x10,40⟩,
  ⟨[19,13,11],0x7,0x10,41⟩,
  ⟨[19,13,12],0x7,0x10,42⟩,
  ⟨[19,13,13],0x7,0x10,43⟩,
  ⟨[19,14,7],0x8,0x10,44⟩,
  ⟨[19,14,8],0x8,0x10,45⟩,
  ⟨[19,14,9],0x7,0x10,46⟩,
  ⟨[19,14,10],0x7,0x10,47⟩,
  ⟨[19,14,11],0x7,0x10,48⟩,
  ⟨[19,14,12],0x7,0x10,49⟩,
  ⟨[19,14,13],0x6,0x10,50⟩]
def gateData32 : Array RowGate := #[
  ⟨[19,14,14],0x6,0x2000000000000000010,51⟩,
  ⟨[19,15,7],0x8,0x10,52⟩,
  ⟨[19,15,8],0x7,0x10,53⟩,
  ⟨[19,15,9],0x7,0x10,54⟩,
  ⟨[19,15,10],0x7,0x10,55⟩,
  ⟨[19,15,11],0x7,0x10,56⟩,
  ⟨[19,15,12],0x6,0x10,57⟩,
  ⟨[19,15,13],0x6,0x10,58⟩,
  ⟨[19,15,14],0x6,0x2000000000000000010,59⟩,
  ⟨[19,15,15],0x6,0x10,60⟩,
  ⟨[19,16,6],0x8,0x10,61⟩,
  ⟨[19,16,7],0x7,0x10,62⟩,
  ⟨[19,16,8],0x7,0x10,63⟩,
  ⟨[19,16,9],0x7,0x10,64⟩,
  ⟨[19,16,10],0x7,0x10,65⟩,
  ⟨[19,16,11],0x6,0x10,66⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,16,12],0x6,0x10,67⟩,
  ⟨[19,16,13],0x6,0x2000000000000000010,68⟩,
  ⟨[19,16,14],0x6,0x2000000000000000010,69⟩,
  ⟨[19,16,15],0x5,0x10,70⟩,
  ⟨[19,16,16],0x5,0x10,71⟩,
  ⟨[19,17,6],0x7,0x10,72⟩,
  ⟨[19,17,7],0x7,0x10,73⟩,
  ⟨[19,17,8],0x7,0x10,74⟩,
  ⟨[19,17,9],0x7,0x10,75⟩,
  ⟨[19,17,10],0x6,0x10,76⟩,
  ⟨[19,17,11],0x6,0x10,77⟩,
  ⟨[19,17,12],0x6,0x10,78⟩,
  ⟨[19,17,13],0x6,0x10,79⟩,
  ⟨[19,17,14],0x5,0x10,80⟩,
  ⟨[19,17,15],0x5,0x10,81⟩,
  ⟨[19,17,16],0x5,0x4000000000000010,82⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,17,17],0x5,0x4000000000000010,83⟩,
  ⟨[19,18,6],0x7,0x10,84⟩,
  ⟨[19,18,7],0x7,0x10,85⟩,
  ⟨[19,18,8],0x7,0x10,86⟩,
  ⟨[19,18,9],0x6,0x10,87⟩,
  ⟨[19,18,10],0x6,0x10,88⟩,
  ⟨[19,18,11],0x6,0x10,89⟩,
  ⟨[19,18,12],0x6,0x10,90⟩,
  ⟨[19,18,13],0x5,0x10,91⟩,
  ⟨[19,18,14],0x5,0x10,92⟩,
  ⟨[19,18,15],0x5,0x4000000000000010,93⟩,
  ⟨[19,18,16],0x5,0x4000000000000010,94⟩,
  ⟨[19,18,17],0x4,0x8000000000010,95⟩,
  ⟨[19,19,5],0x7,0x10,97⟩,
  ⟨[19,19,6],0x7,0x10,98⟩,
  ⟨[19,19,7],0x7,0x10,99⟩]
def gateData35 : Array RowGate := #[
  ⟨[19,19,8],0x6,0x10,100⟩,
  ⟨[19,19,9],0x6,0x10,101⟩,
  ⟨[19,19,10],0x6,0x10,102⟩,
  ⟨[19,19,11],0x6,0x10,103⟩,
  ⟨[19,19,12],0x5,0x10,104⟩,
  ⟨[19,19,13],0x5,0x10,105⟩,
  ⟨[19,19,14],0x5,0x10,106⟩,
  ⟨[19,19,15],0x5,0x4000000000000010,107⟩,
  ⟨[19,19,16],0x4,0x10,108⟩,
  ⟨[20,10,10],0x8,0x10,29⟩,
  ⟨[20,11,9],0x8,0x10,30⟩,
  ⟨[20,11,10],0x8,0x10,31⟩,
  ⟨[20,11,11],0x7,0x10,32⟩,
  ⟨[20,12,8],0x8,0x10,33⟩,
  ⟨[20,12,9],0x8,0x10,34⟩,
  ⟨[20,12,10],0x7,0x10,35⟩]
def gateData36 : Array RowGate := #[
  ⟨[20,12,11],0x7,0x10,36⟩,
  ⟨[20,12,12],0x7,0x10,37⟩,
  ⟨[20,13,8],0x8,0x10,38⟩,
  ⟨[20,13,9],0x7,0x10,39⟩,
  ⟨[20,13,10],0x7,0x10,40⟩,
  ⟨[20,13,11],0x7,0x10,41⟩,
  ⟨[20,13,12],0x7,0x10,42⟩,
  ⟨[20,13,13],0x6,0x10,43⟩,
  ⟨[20,14,7],0x8,0x10,44⟩,
  ⟨[20,14,8],0x7,0x10,45⟩,
  ⟨[20,14,9],0x7,0x10,46⟩,
  ⟨[20,14,10],0x7,0x10,47⟩,
  ⟨[20,14,11],0x7,0x10,48⟩,
  ⟨[20,14,12],0x6,0x10,49⟩,
  ⟨[20,14,13],0x6,0x10,50⟩,
  ⟨[20,14,14],0x6,0x2000000000000000010,51⟩]
def gateData37 : Array RowGate := #[
  ⟨[20,15,7],0x7,0x10,52⟩,
  ⟨[20,15,8],0x7,0x10,53⟩,
  ⟨[20,15,9],0x7,0x10,54⟩,
  ⟨[20,15,10],0x7,0x10,55⟩,
  ⟨[20,15,11],0x6,0x10,56⟩,
  ⟨[20,15,12],0x6,0x10,57⟩,
  ⟨[20,15,13],0x6,0x10,58⟩,
  ⟨[20,15,14],0x6,0x2000000000000000010,59⟩,
  ⟨[20,15,15],0x5,0x10,60⟩,
  ⟨[20,16,6],0x7,0x10,61⟩,
  ⟨[20,16,7],0x7,0x10,62⟩,
  ⟨[20,16,8],0x7,0x10,63⟩,
  ⟨[20,16,9],0x7,0x10,64⟩,
  ⟨[20,16,10],0x6,0x10,65⟩,
  ⟨[20,16,11],0x6,0x10,66⟩,
  ⟨[20,16,12],0x6,0x10,67⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,16,13],0x6,0x2000000000000000010,68⟩,
  ⟨[20,16,14],0x5,0x10,69⟩,
  ⟨[20,16,15],0x5,0x4000000000000010,70⟩,
  ⟨[20,16,16],0x5,0x10,71⟩,
  ⟨[20,17,6],0x7,0x10,72⟩,
  ⟨[20,17,7],0x7,0x10,73⟩,
  ⟨[20,17,8],0x7,0x10,74⟩,
  ⟨[20,17,9],0x6,0x10,75⟩,
  ⟨[20,17,10],0x6,0x10,76⟩,
  ⟨[20,17,11],0x6,0x10,77⟩,
  ⟨[20,17,12],0x6,0x10,78⟩,
  ⟨[20,17,13],0x5,0x10,79⟩,
  ⟨[20,17,14],0x5,0x10,80⟩,
  ⟨[20,17,15],0x5,0x10,81⟩,
  ⟨[20,18,6],0x7,0x10,84⟩,
  ⟨[20,18,7],0x7,0x10,85⟩]
def gateData39 : Array RowGate := #[
  ⟨[20,18,8],0x6,0x10,86⟩,
  ⟨[20,18,9],0x6,0x10,87⟩,
  ⟨[20,18,10],0x6,0x10,88⟩,
  ⟨[20,18,11],0x6,0x10,89⟩,
  ⟨[20,18,12],0x5,0x10,90⟩,
  ⟨[20,18,13],0x5,0x10,91⟩,
  ⟨[20,18,14],0x5,0x10,92⟩,
  ⟨[20,19,5],0x7,0x10,97⟩,
  ⟨[20,19,6],0x7,0x10,98⟩,
  ⟨[20,19,7],0x6,0x10,99⟩,
  ⟨[20,19,8],0x6,0x10,100⟩,
  ⟨[20,19,9],0x6,0x10,101⟩,
  ⟨[20,19,10],0x6,0x10,102⟩,
  ⟨[20,19,11],0x5,0x10,103⟩,
  ⟨[20,19,12],0x5,0x10,104⟩,
  ⟨[20,19,13],0x5,0x10,105⟩]
def gateData40 : Array RowGate := #[
  ⟨[20,20,5],0x7,0x10,112⟩,
  ⟨[20,20,6],0x6,0x10,113⟩,
  ⟨[20,20,7],0x6,0x10,114⟩,
  ⟨[20,20,8],0x6,0x10,115⟩,
  ⟨[20,20,9],0x6,0x10,116⟩,
  ⟨[20,20,10],0x5,0x10,117⟩,
  ⟨[20,20,11],0x5,0x10,118⟩,
  ⟨[20,20,12],0x5,0x10,119⟩,
  ⟨[21,10,10],0x8,0x10,29⟩,
  ⟨[21,11,9],0x8,0x10,30⟩,
  ⟨[21,11,10],0x7,0x10,31⟩,
  ⟨[21,11,11],0x7,0x10,32⟩,
  ⟨[21,12,8],0x8,0x10,33⟩,
  ⟨[21,12,9],0x7,0x10,34⟩,
  ⟨[21,12,10],0x7,0x10,35⟩,
  ⟨[21,12,11],0x7,0x10,36⟩]
def gateData41 : Array RowGate := #[
  ⟨[21,12,12],0x7,0x10,37⟩,
  ⟨[21,13,8],0x7,0x10,38⟩,
  ⟨[21,13,9],0x7,0x10,39⟩,
  ⟨[21,13,10],0x7,0x10,40⟩,
  ⟨[21,13,11],0x7,0x10,41⟩,
  ⟨[21,13,12],0x6,0x10,42⟩,
  ⟨[21,13,13],0x6,0x10,43⟩,
  ⟨[21,14,7],0x7,0x10,44⟩,
  ⟨[21,14,8],0x7,0x10,45⟩,
  ⟨[21,14,9],0x7,0x10,46⟩,
  ⟨[21,14,10],0x7,0x10,47⟩,
  ⟨[21,14,11],0x6,0x10,48⟩,
  ⟨[21,14,12],0x6,0x10,49⟩,
  ⟨[21,14,13],0x6,0x10,50⟩,
  ⟨[21,14,14],0x6,0x2000000000000000010,51⟩,
  ⟨[21,15,7],0x7,0x10,52⟩]
def gateData42 : Array RowGate := #[
  ⟨[21,15,8],0x7,0x10,53⟩,
  ⟨[21,15,9],0x7,0x10,54⟩,
  ⟨[21,15,10],0x6,0x10,55⟩,
  ⟨[21,15,11],0x6,0x10,56⟩,
  ⟨[21,15,12],0x6,0x10,57⟩,
  ⟨[21,15,13],0x6,0x10,58⟩,
  ⟨[21,15,14],0x5,0x10,59⟩,
  ⟨[21,16,6],0x7,0x10,61⟩,
  ⟨[21,16,7],0x7,0x10,62⟩,
  ⟨[21,16,8],0x7,0x10,63⟩,
  ⟨[21,16,9],0x6,0x10,64⟩,
  ⟨[21,16,10],0x6,0x10,65⟩,
  ⟨[21,16,11],0x6,0x10,66⟩,
  ⟨[21,16,12],0x6,0x10,67⟩,
  ⟨[21,16,13],0x5,0x10,68⟩,
  ⟨[21,17,6],0x7,0x10,72⟩]
def gateData43 : Array RowGate := #[
  ⟨[21,17,7],0x7,0x10,73⟩,
  ⟨[21,17,8],0x6,0x10,74⟩,
  ⟨[21,17,9],0x6,0x10,75⟩,
  ⟨[21,17,10],0x6,0x10,76⟩,
  ⟨[21,17,11],0x6,0x10,77⟩,
  ⟨[21,17,12],0x5,0x10,78⟩,
  ⟨[21,18,6],0x7,0x10,84⟩,
  ⟨[21,18,7],0x6,0x10,85⟩,
  ⟨[21,18,8],0x6,0x10,86⟩,
  ⟨[21,18,9],0x6,0x10,87⟩,
  ⟨[21,18,10],0x6,0x10,88⟩,
  ⟨[21,18,11],0x5,0x10,89⟩,
  ⟨[21,19,5],0x7,0x10,97⟩,
  ⟨[21,19,6],0x6,0x10,98⟩,
  ⟨[21,19,7],0x6,0x10,99⟩,
  ⟨[21,19,8],0x6,0x10,100⟩]
def gateData44 : Array RowGate := #[
  ⟨[21,19,9],0x6,0x10,101⟩,
  ⟨[21,19,10],0x5,0x10,102⟩,
  ⟨[21,20,5],0x6,0x10,112⟩,
  ⟨[21,20,6],0x6,0x10,113⟩,
  ⟨[21,20,7],0x6,0x10,114⟩,
  ⟨[21,20,8],0x6,0x10,115⟩,
  ⟨[21,20,9],0x5,0x10,116⟩,
  ⟨[21,21,5],0x6,0x10,128⟩,
  ⟨[21,21,6],0x6,0x10,129⟩,
  ⟨[21,21,7],0x6,0x10,130⟩,
  ⟨[21,21,8],0x5,0x10,131⟩,
  ⟨[22,10,10],0x7,0x10,29⟩,
  ⟨[22,11,9],0x7,0x10,30⟩,
  ⟨[22,11,10],0x7,0x10,31⟩,
  ⟨[22,11,11],0x7,0x10,32⟩,
  ⟨[22,12,8],0x7,0x10,33⟩]
def gateData45 : Array RowGate := #[
  ⟨[22,12,9],0x7,0x10,34⟩,
  ⟨[22,12,10],0x7,0x10,35⟩,
  ⟨[22,12,11],0x7,0x10,36⟩,
  ⟨[22,12,12],0x6,0x10,37⟩,
  ⟨[22,13,8],0x7,0x10,38⟩,
  ⟨[22,13,9],0x7,0x10,39⟩,
  ⟨[22,13,10],0x7,0x10,40⟩,
  ⟨[22,13,11],0x6,0x10,41⟩,
  ⟨[22,13,12],0x6,0x10,42⟩,
  ⟨[22,13,13],0x6,0x10,43⟩,
  ⟨[22,14,7],0x7,0x10,44⟩,
  ⟨[22,14,8],0x7,0x10,45⟩,
  ⟨[22,14,9],0x7,0x10,46⟩,
  ⟨[22,14,10],0x6,0x10,47⟩,
  ⟨[22,14,11],0x6,0x10,48⟩,
  ⟨[22,14,12],0x6,0x10,49⟩]
def gateData46 : Array RowGate := #[
  ⟨[22,15,7],0x7,0x10,52⟩,
  ⟨[22,15,8],0x7,0x10,53⟩,
  ⟨[22,15,9],0x6,0x10,54⟩,
  ⟨[22,15,10],0x6,0x10,55⟩,
  ⟨[22,15,11],0x6,0x10,56⟩,
  ⟨[22,16,6],0x7,0x10,61⟩,
  ⟨[22,16,7],0x7,0x10,62⟩,
  ⟨[22,16,8],0x6,0x10,63⟩,
  ⟨[22,16,9],0x6,0x10,64⟩,
  ⟨[22,16,10],0x6,0x10,65⟩,
  ⟨[22,17,6],0x7,0x10,72⟩,
  ⟨[22,17,7],0x6,0x10,73⟩,
  ⟨[22,17,8],0x6,0x10,74⟩,
  ⟨[22,17,9],0x6,0x10,75⟩,
  ⟨[22,18,6],0x6,0x10,84⟩,
  ⟨[22,18,7],0x6,0x10,85⟩]
def gateData47 : Array RowGate := #[
  ⟨[22,18,8],0x6,0x10,86⟩,
  ⟨[22,19,5],0x6,0x10,97⟩,
  ⟨[22,19,6],0x6,0x10,98⟩,
  ⟨[22,19,7],0x6,0x10,99⟩,
  ⟨[22,20,5],0x6,0x10,112⟩,
  ⟨[22,20,6],0x6,0x10,113⟩,
  ⟨[22,21,5],0x6,0x10,128⟩,
  ⟨[23,10,10],0x7,0x10,29⟩,
  ⟨[23,11,9],0x7,0x10,30⟩,
  ⟨[23,11,10],0x7,0x10,31⟩,
  ⟨[23,11,11],0x7,0x10,32⟩,
  ⟨[23,12,8],0x7,0x10,33⟩,
  ⟨[23,12,9],0x7,0x10,34⟩,
  ⟨[23,12,10],0x7,0x10,35⟩,
  ⟨[23,12,11],0x6,0x10,36⟩,
  ⟨[23,13,8],0x7,0x10,38⟩]
def gateData48 : Array RowGate := #[
  ⟨[23,13,9],0x7,0x10,39⟩,
  ⟨[23,13,10],0x6,0x10,40⟩,
  ⟨[23,14,7],0x7,0x10,44⟩,
  ⟨[23,14,8],0x7,0x10,45⟩,
  ⟨[23,14,9],0x6,0x10,46⟩,
  ⟨[23,15,7],0x7,0x10,52⟩,
  ⟨[23,15,8],0x6,0x10,53⟩,
  ⟨[23,16,6],0x7,0x10,61⟩,
  ⟨[23,16,7],0x6,0x10,62⟩,
  ⟨[23,17,6],0x6,0x10,72⟩,
  ⟨[24,10,10],0x7,0x10,29⟩,
  ⟨[24,11,9],0x7,0x10,30⟩,
  ⟨[24,12,8],0x7,0x10,33⟩,
  ⟨[10,10,10,10],0xc520b,0x980801004c0900801002014c29824048090120240480200080100200400801002004008010148011100b90040,240⟩,
  ⟨[11,10,10,10],0x8520a,0x250241b4080100200481302604809008010020040040010020040080100200400801013d010600ae0040,240⟩,
  ⟨[11,11,10,10],0x441ca,0x90260200400802604c09012010020040008080020040080100200400801012700fb00ae0040,241⟩]
def gateData49 : Array RowGate := #[
  ⟨[11,11,11,9],0x4520a,0x24098130100200403b82604809012010020040008080020040080100200400801013d010600ae0040,242⟩,
  ⟨[11,11,11,10],0x41c9,0x4c040080100ee0981202404804008001010004008010020040080100e000930030,243⟩,
  ⟨[11,11,11,11],0x3189,0x130100200981202404809008008002004008010020040080100d500930030,244⟩,
  ⟨[12,10,10,10],0x41c9,0x4a0480901204a0940801002004009001002004008010020040080100e000930030,240⟩,
  ⟨[12,11,10,10],0x31c9,0x480901204c0980801002004008008002004008010020040080100e000930030,241⟩,
  ⟨[12,11,11,9],0x4189,0x94090120240980801002004008008002004008010020040080100d500930030,242⟩,
  ⟨[12,11,11,10],0x3189,0x128120240981301002004008008010004008010020040080100d500930030,243⟩,
  ⟨[12,11,11,11],0x2148,0x480902602004008010010004008010020040080100bf00880030,244⟩,
  ⟨[12,12,10,10],0x3189,0x128120240980801002004008008002004008010020040080100d500930030,245⟩,
  ⟨[12,12,11,9],0x3189,0x128120240980801002004008008002004008010020040080100d500930030,246⟩,
  ⟨[12,12,11,10],0x2148,0x480902602004008010010004008010020040080100bf00880030,247⟩,
  ⟨[12,12,11,11],0x2148,0x400902602004008010010020008010020040080100bf00880030,248⟩,
  ⟨[12,12,12,8],0x4189,0x94090120240980801002004008008002004008010020040080100d500930030,249⟩,
  ⟨[12,12,12,9],0x3148,0x200480902602004008010010004008010020040080100bf00880030,250⟩,
  ⟨[12,12,12,10],0x2148,0x400902602004008010010020008010020040080100bf00880030,251⟩,
  ⟨[12,12,12,11],0x1107,0x2009008010020020040010020040080100a9007d0030,252⟩]
def gateData50 : Array RowGate := #[
  ⟨[12,12,12,12],0x1107,0x2009812010020020040010020040080100a9007d0030,253⟩,
  ⟨[13,10,10,10],0x3189,0x2c8210420940801202404809001002004008010020040080100d500930030,240⟩,
  ⟨[13,11,10,10],0x3189,0x90210420940801002404809008002004008010020040080100d500930030,241⟩,
  ⟨[13,11,11,9],0x3189,0x90210420940801002404809008002004008010020040080100d500930030,242⟩,
  ⟨[13,11,11,10],0x2148,0x481082502004009012010004008010020040080100bf00880030,243⟩,
  ⟨[13,11,11,11],0x2148,0x480902502004008012010004008010020040080100bf00880030,244⟩,
  ⟨[13,12,10,10],0x2148,0x481081002004009012002004008010020040080100bf00880030,245⟩,
  ⟨[13,12,11,9],0x3148,0x11a0481081002004009012002004008010020040080100bf00880030,246⟩,
  ⟨[13,12,11,10],0x2148,0x480902502004008012010004008010020040080100bf00880030,247⟩,
  ⟨[13,12,11,11],0x1107,0x2404008010020020008010020040080100a9007d0030,248⟩,
  ⟨[13,12,12,8],0x3148,0x240481081002004009012002004008010020040080100bf00880030,249⟩,
  ⟨[13,12,12,9],0x3147,0x940901204a04008010024004008010020040080100b4007d0030,250⟩,
  ⟨[13,12,12,10],0x1107,0x2404008010020020008010020040080100a9007d0030,251⟩,
  ⟨[13,12,12,11],0x1107,0x2409808010020020040010020040080100a9007d0030,252⟩,
  ⟨[13,12,12,12],0x107,0x98080100200200400100200400801006d0020,253⟩,
  ⟨[13,13,10,10],0x2148,0x480902502004008012010004008010020040080100bf00880030,254⟩]
def gateData51 : Array RowGate := #[
  ⟨[13,13,11,9],0x3147,0x940901204a04008010024004008010020040080100b4007d0030,255⟩,
  ⟨[13,13,11,10],0x1107,0x2404008010020020008010020040080100a9007d0030,256⟩,
  ⟨[13,13,11,11],0x1107,0x2409808010020020040010020040080100a9007d0030,257⟩,
  ⟨[13,13,12,8],0x3147,0x940901204a04008010024004008010020040080100b4007d0030,258⟩,
  ⟨[13,13,12,9],0x1107,0x2404008010020004008010020040080100a9007d0030,259⟩,
  ⟨[13,13,12,10],0x1107,0x2409808010020020040010020040080100a9007d0030,260⟩,
  ⟨[13,13,12,11],0x1107,0x2409808010020020040010020040080100a9007d0030,261⟩,
  ⟨[13,13,12,12],0xc7,0x130100200200400800200400801006d0020,262⟩,
  ⟨[13,13,13,8],0x1107,0x2404008010020004008010020040080100a9007d0030,263⟩,
  ⟨[13,13,13,9],0x1107,0x2404008010020020008010020040080100a9007d0030,264⟩,
  ⟨[13,13,13,10],0x1107,0x2409808010020020040010020040080100a9007d0030,265⟩,
  ⟨[13,13,13,11],0x107,0x98080100200200400100200400801006d0020,266⟩,
  ⟨[13,13,13,12],0xc6,0x26020040040080020040080100620020,267⟩,
  ⟨[13,13,13,13],0xc5,0x4c090080080020040080100570020,268⟩,
  ⟨[14,10,10,10],0x3189,0x460210aa1640901202404810808010004008010020040080100d500930030,240⟩,
  ⟨[14,11,10,10],0x2148,0x841082502404809012010020008010020040080100bf00880030,241⟩]
def gateData52 : Array RowGate := #[
  ⟨[14,11,11,9],0x3147,0x1641082104a04809012024004008010020040080100b4007d0030,242⟩,
  ⟨[14,11,11,10],0x2148,0x1641082502404809012010020008010020040080100bf00880030,243⟩,
  ⟨[14,11,11,11],0x1107,0x4209409012024004008010020040080100a9007d0030,244⟩,
  ⟨[14,12,10,10],0x2148,0x1641082502404809012002020008010020040080100bf00880030,245⟩,
  ⟨[14,12,11,9],0x2148,0x841082502404809012002004008010020040080100bf00880030,246⟩,
  ⟨[14,12,11,10],0x1107,0x4209409012024004008010020040080100a9007d0030,247⟩,
  ⟨[14,12,11,11],0x1107,0x4204009012024020008010020040080100a9007d0030,248⟩,
  ⟨[14,12,12,8],0x3147,0x1641082104a04809012024004008010020040080100b4007d0030,249⟩,
  ⟨[14,12,12,9],0x1107,0x4204809012024004008010020040080100a9007d0030,250⟩,
  ⟨[14,12,12,10],0x1107,0x4204009012024020008010020040080100a9007d0030,251⟩,
  ⟨[14,12,12,11],0x107,0x94080120240200400100200400801006d0020,252⟩,
  ⟨[14,12,12,12],0xc7,0x80100240200400100200400801006d0020,253⟩,
  ⟨[14,13,10,10],0x1107,0x4209409012024004008010020040080100a9007d0030,254⟩,
  ⟨[14,13,11,9],0x1107,0x4204809012024004008010020040080100a9007d0030,255⟩,
  ⟨[14,13,11,10],0x1107,0x4204009012024020008010020040080100a9007d0030,256⟩,
  ⟨[14,13,11,11],0x107,0x94080120240200400100200400801006d0020,257⟩]
def gateData53 : Array RowGate := #[
  ⟨[14,13,12,8],0x1107,0x4204809012024004008010020040080100a9007d0030,258⟩,
  ⟨[14,13,12,9],0x1107,0x4204009012024004008010020040080100a9007d0030,259⟩,
  ⟨[14,13,12,10],0x107,0x94080120240200400100200400801006d0020,260⟩,
  ⟨[14,13,12,11],0x1107,0x2422c08010024020040010020040080100a9007d0030,261⟩,
  ⟨[14,13,12,12],0x5,0x8002004008010010,262⟩,
  ⟨[14,13,13,8],0x1107,0x4204009012024004008010020040080100a9007d0030,263⟩,
  ⟨[14,13,13,9],0x107,0x40080120240200080100200400801006d0020,264⟩,
  ⟨[14,13,13,10],0x1107,0x241b408010024020040010020040080100a9007d0030,265⟩,
  ⟨[14,13,13,11],0x5,0x1002004008010010,266⟩,
  ⟨[14,13,13,12],0x5,0x8002004008010010,267⟩,
  ⟨[14,13,13,13],0x5,0x8002004008010010,268⟩,
  ⟨[14,14,10,10],0x1107,0x4204009012024004008010020040080100a9007d0030,269⟩,
  ⟨[14,14,11,9],0x1107,0x4204009012024004008010020040080100a9007d0030,270⟩,
  ⟨[14,14,11,10],0x107,0x94080120240200080100200400801006d0020,271⟩,
  ⟨[14,14,11,11],0x1107,0x2409408010024020040010020040080100a9007d0030,272⟩,
  ⟨[14,14,12,8],0x1107,0x4204009012024004008010020040080100a9007d0030,273⟩]
def gateData54 : Array RowGate := #[
  ⟨[14,14,12,9],0x1107,0x4204008012024020008010020040080100a9007d0030,274⟩,
  ⟨[14,14,12,10],0x1107,0x241b408010024020040010020040080100a9007d0030,275⟩,
  ⟨[14,14,12,11],0x5,0x1002004008010010,276⟩,
  ⟨[14,14,12,12],0x5,0x8002004008010010,277⟩,
  ⟨[14,14,13,8],0x1107,0x4204008012024004008010020040080100a9007d0030,278⟩,
  ⟨[14,14,13,9],0x1107,0x2409408010024020008010020040080100a9007d0030,279⟩,
  ⟨[14,14,13,10],0x5,0x1002004008010010,280⟩,
  ⟨[14,14,13,11],0x5,0x1002004008010010,281⟩,
  ⟨[14,14,13,12],0x5,0x8002004008010010,282⟩,
  ⟨[14,14,13,13],0x4,0x2004008010010,283⟩,
  ⟨[14,14,14,7],0x1107,0x4204008012024004008010020040080100a9007d0030,284⟩,
  ⟨[14,14,14,8],0x1107,0x2409408010024020008010020040080100a9007d0030,285⟩,
  ⟨[14,14,14,9],0x5,0x1002004008010010,286⟩,
  ⟨[14,14,14,10],0x5,0x8002004008010010,287⟩,
  ⟨[14,14,14,11],0x5,0x8002004008010010,288⟩,
  ⟨[14,14,14,12],0x4,0x10004008010010,289⟩]
def gateData55 : Array RowGate := #[
  ⟨[14,14,14,13],0x4,0x10004008010010,290⟩,
  ⟨[14,14,14,14],0x4,0x10004008010010,291⟩,
  ⟨[15,10,10,10],0x2148,0x1542a81202408410821010004008010020040080100bf00880030,240⟩,
  ⟨[15,11,10,10],0x108,0x2404810821010020008010020040080100780020,241⟩,
  ⟨[15,11,11,9],0x2148,0x2282a85902404810821010004008010020040080100bf00880030,242⟩,
  ⟨[15,11,11,10],0x1107,0xaa04809012042020008010020040080100a9007d0030,243⟩,
  ⟨[15,11,11,11],0x6,0x801002004008010010,244⟩,
  ⟨[15,12,10,10],0x1107,0xaa04809012042020008010020040080100a9007d0030,245⟩,
  ⟨[15,12,11,9],0x1107,0xaa04809012042004008010020040080100a9007d0030,246⟩,
  ⟨[15,12,11,10],0x6,0x801002004008010010,247⟩,
  ⟨[15,12,11,11],0x6,0x4001002004008010010,248⟩,
  ⟨[15,12,12,8],0x1107,0xaa04809012042004008010020040080100a9007d0030,249⟩,
  ⟨[15,12,12,9],0x6,0x801002004008010010,250⟩,
  ⟨[15,12,12,10],0x6,0x4001002004008010010,251⟩,
  ⟨[15,12,12,11],0x5,0x1002004008010010,252⟩,
  ⟨[15,12,12,12],0x5,0x8002004008010010,253⟩]
def gateData56 : Array RowGate := #[
  ⟨[15,13,10,10],0x6,0x801002004008010010,254⟩,
  ⟨[15,13,11,9],0x6,0x801002004008010010,255⟩,
  ⟨[15,13,11,10],0x6,0x4001002004008010010,256⟩,
  ⟨[15,13,11,11],0x5,0x1002004008010010,257⟩,
  ⟨[15,13,12,8],0x6,0x801002004008010010,258⟩,
  ⟨[15,13,12,9],0x6,0x801002004008010010,259⟩,
  ⟨[15,13,12,10],0x5,0x1002004008010010,260⟩,
  ⟨[15,13,12,11],0x5,0x8002004008010010,261⟩,
  ⟨[15,13,12,12],0x5,0x8002004008010010,262⟩,
  ⟨[15,13,13,8],0x6,0x801002004008010010,263⟩,
  ⟨[15,13,13,9],0x5,0x1002004008010010,264⟩,
  ⟨[15,13,13,10],0x5,0x1002004008010010,265⟩,
  ⟨[15,13,13,11],0x5,0x1002004008010010,266⟩,
  ⟨[15,13,13,12],0x5,0x8002004008010010,267⟩,
  ⟨[15,13,13,13],0x4,0x2004008010010,268⟩,
  ⟨[15,14,10,10],0x6,0x801002004008010010,269⟩]
def gateData57 : Array RowGate := #[
  ⟨[15,14,11,9],0x6,0x801002004008010010,270⟩,
  ⟨[15,14,11,10],0x5,0x1002004008010010,271⟩,
  ⟨[15,14,11,11],0x5,0x1002004008010010,272⟩,
  ⟨[15,14,12,8],0x6,0x801002004008010010,273⟩,
  ⟨[15,14,12,9],0x5,0x1002004008010010,274⟩,
  ⟨[15,14,12,10],0x5,0x1002004008010010,275⟩,
  ⟨[15,14,12,11],0x5,0x1002004008010010,276⟩,
  ⟨[15,14,12,12],0x5,0x8002004008010010,277⟩,
  ⟨[15,14,13,8],0x5,0x1002004008010010,278⟩,
  ⟨[15,14,13,9],0x5,0x1002004008010010,279⟩,
  ⟨[15,14,13,10],0x5,0x1002004008010010,280⟩,
  ⟨[15,14,13,11],0x5,0x1002004008010010,281⟩,
  ⟨[15,14,13,12],0x4,0x2004008010010,282⟩,
  ⟨[15,14,13,13],0x4,0x2004008010010,283⟩,
  ⟨[15,14,14,7],0x5,0x1002004008010010,284⟩,
  ⟨[15,14,14,8],0x5,0x1002004008010010,285⟩]
def gateData58 : Array RowGate := #[
  ⟨[15,14,14,9],0x5,0x1002004008010010,286⟩,
  ⟨[15,14,14,10],0x5,0x8002004008010010,287⟩,
  ⟨[15,14,14,11],0x4,0x2004008010010,288⟩,
  ⟨[15,14,14,12],0x4,0x10004008010010,289⟩,
  ⟨[15,14,14,13],0x4,0x10004008010010,290⟩,
  ⟨[15,14,14,14],0x4,0x10004008010010,291⟩,
  ⟨[15,15,10,10],0x5,0x1002004008010010,292⟩,
  ⟨[15,15,11,9],0x5,0x1002004008010010,293⟩,
  ⟨[15,15,11,10],0x5,0x1002004008010010,294⟩,
  ⟨[15,15,11,11],0x5,0x1002004008010010,295⟩,
  ⟨[15,15,12,8],0x5,0x1002004008010010,296⟩,
  ⟨[15,15,12,9],0x5,0x1002004008010010,297⟩,
  ⟨[15,15,12,10],0x5,0x1002004008010010,298⟩,
  ⟨[15,15,12,11],0x5,0x8002004008010010,299⟩,
  ⟨[15,15,12,12],0x4,0x2004008010010,300⟩,
  ⟨[15,15,13,8],0x5,0x1002004008010010,301⟩]
def gateData59 : Array RowGate := #[
  ⟨[15,15,13,9],0x5,0x1002004008010010,302⟩,
  ⟨[15,15,13,10],0x5,0x1002004008010010,303⟩,
  ⟨[15,15,13,11],0x4,0x2004008010010,304⟩,
  ⟨[15,15,13,12],0x4,0x2004008010010,305⟩,
  ⟨[15,15,13,13],0x4,0x10004008010010,306⟩,
  ⟨[15,15,14,7],0x5,0x1002004008010010,307⟩,
  ⟨[15,15,14,8],0x5,0x1002004008010010,308⟩,
  ⟨[15,15,14,9],0x5,0x1002004008010010,309⟩,
  ⟨[15,15,14,10],0x4,0x2004008010010,310⟩,
  ⟨[15,15,14,11],0x4,0x2004008010010,311⟩,
  ⟨[15,15,14,12],0x4,0x10004008010010,312⟩,
  ⟨[15,15,14,13],0x4,0x10004008010010,313⟩,
  ⟨[15,15,14,14],0x4,0x10020008010010,314⟩,
  ⟨[15,15,15,7],0x5,0x1002004008010010,315⟩,
  ⟨[15,15,15,8],0x5,0x1002004008010010,316⟩,
  ⟨[15,15,15,9],0x4,0x2004008010010,317⟩]
def gateData60 : Array RowGate := #[
  ⟨[15,15,15,10],0x4,0x2004008010010,318⟩,
  ⟨[15,15,15,11],0x4,0x10004008010010,319⟩,
  ⟨[15,15,15,12],0x4,0x10004008010010,320⟩,
  ⟨[15,15,15,13],0x4,0x10004008010010,321⟩,
  ⟨[15,15,15,14],0x3,0x20008010010,322⟩,
  ⟨[15,15,15,15],0x3,0x4008010010,323⟩,
  ⟨[16,10,10,10],0x6,0x801002004008010010,240⟩,
  ⟨[16,11,10,10],0x6,0x801002004008010010,241⟩,
  ⟨[16,11,11,9],0x6,0x801002004008010010,242⟩,
  ⟨[16,11,11,10],0x6,0x801002004008010010,243⟩,
  ⟨[16,11,11,11],0x6,0x801002004008010010,244⟩,
  ⟨[16,12,10,10],0x6,0x801002004008010010,245⟩,
  ⟨[16,12,11,9],0x6,0x801002004008010010,246⟩,
  ⟨[16,12,11,10],0x6,0x801002004008010010,247⟩,
  ⟨[16,12,11,11],0x5,0x1002004008010010,248⟩,
  ⟨[16,12,12,8],0x6,0x801002004008010010,249⟩]
def gateData61 : Array RowGate := #[
  ⟨[16,12,12,9],0x6,0x801002004008010010,250⟩,
  ⟨[16,12,12,10],0x5,0x1002004008010010,251⟩,
  ⟨[16,12,12,11],0x5,0x1002004008010010,252⟩,
  ⟨[16,12,12,12],0x5,0x8002004008010010,253⟩,
  ⟨[16,13,10,10],0x6,0x801002004008010010,254⟩,
  ⟨[16,13,11,9],0x6,0x801002004008010010,255⟩,
  ⟨[16,13,11,10],0x5,0x1002004008010010,256⟩,
  ⟨[16,13,11,11],0x5,0x1002004008010010,257⟩,
  ⟨[16,13,12,8],0x6,0x801002004008010010,258⟩,
  ⟨[16,13,12,9],0x5,0x1002004008010010,259⟩,
  ⟨[16,13,12,10],0x5,0x1002004008010010,260⟩,
  ⟨[16,13,12,11],0x5,0x8002004008010010,261⟩,
  ⟨[16,13,12,12],0x5,0x8002004008010010,262⟩,
  ⟨[16,13,13,8],0x5,0x1002004008010010,263⟩,
  ⟨[16,13,13,9],0x5,0x1002004008010010,264⟩,
  ⟨[16,13,13,10],0x5,0x1002004008010010,265⟩]
def gateData62 : Array RowGate := #[
  ⟨[16,13,13,11],0x5,0x8002004008010010,266⟩,
  ⟨[16,13,13,12],0x4,0x10004008010010,267⟩,
  ⟨[16,13,13,13],0x4,0x2004008010010,268⟩,
  ⟨[16,14,10,10],0x5,0x1002004008010010,269⟩,
  ⟨[16,14,11,9],0x5,0x1002004008010010,270⟩,
  ⟨[16,14,11,10],0x5,0x1002004008010010,271⟩,
  ⟨[16,14,11,11],0x5,0x1002004008010010,272⟩,
  ⟨[16,14,12,8],0x5,0x1002004008010010,273⟩,
  ⟨[16,14,12,9],0x5,0x1002004008010010,274⟩,
  ⟨[16,14,12,10],0x5,0x1002004008010010,275⟩,
  ⟨[16,14,12,11],0x5,0x8002004008010010,276⟩,
  ⟨[16,14,12,12],0x4,0x2004008010010,277⟩,
  ⟨[16,14,13,8],0x5,0x1002004008010010,278⟩,
  ⟨[16,14,13,9],0x5,0x1002004008010010,279⟩,
  ⟨[16,14,13,10],0x5,0x8002004008010010,280⟩,
  ⟨[16,14,13,11],0x4,0x2004008010010,281⟩]
def gateData63 : Array RowGate := #[
  ⟨[16,14,13,12],0x4,0x2004008010010,282⟩,
  ⟨[16,14,13,13],0x4,0x2004008010010,283⟩,
  ⟨[16,14,14,7],0x5,0x1002004008010010,284⟩,
  ⟨[16,14,14,8],0x5,0x1002004008010010,285⟩,
  ⟨[16,14,14,9],0x5,0x8002004008010010,286⟩,
  ⟨[16,14,14,10],0x4,0x2004008010010,287⟩,
  ⟨[16,14,14,11],0x4,0x2004008010010,288⟩,
  ⟨[16,14,14,12],0x4,0x10004008010010,289⟩,
  ⟨[16,14,14,13],0x4,0x10004008010010,290⟩,
  ⟨[16,14,14,14],0x4,0x10004008010010,291⟩,
  ⟨[16,15,10,10],0x5,0x1002004008010010,292⟩,
  ⟨[16,15,11,9],0x5,0x1002004008010010,293⟩,
  ⟨[16,15,11,10],0x5,0x1002004008010010,294⟩,
  ⟨[16,15,11,11],0x5,0x8002004008010010,295⟩,
  ⟨[16,15,12,8],0x5,0x1002004008010010,296⟩,
  ⟨[16,15,12,9],0x5,0x1002004008010010,297⟩]
def gateData64 : Array RowGate := #[
  ⟨[16,15,12,10],0x5,0x1002004008010010,298⟩,
  ⟨[16,15,12,11],0x4,0x2004008010010,299⟩,
  ⟨[16,15,12,12],0x4,0x2004008010010,300⟩,
  ⟨[16,15,13,8],0x5,0x1002004008010010,301⟩,
  ⟨[16,15,13,9],0x5,0x1002004008010010,302⟩,
  ⟨[16,15,13,10],0x4,0x2004008010010,303⟩,
  ⟨[16,15,13,11],0x4,0x2004008010010,304⟩,
  ⟨[16,15,13,12],0x4,0x2004008010010,305⟩,
  ⟨[16,15,13,13],0x4,0x10004008010010,306⟩,
  ⟨[16,15,14,7],0x5,0x1002004008010010,307⟩,
  ⟨[16,15,14,8],0x5,0x1002004008010010,308⟩,
  ⟨[16,15,14,9],0x4,0x2004008010010,309⟩,
  ⟨[16,15,14,10],0x4,0x2004008010010,310⟩,
  ⟨[16,15,14,11],0x4,0x2004008010010,311⟩,
  ⟨[16,15,14,12],0x4,0x10004008010010,312⟩,
  ⟨[16,15,14,13],0x4,0x10004008010010,313⟩]
def gateData65 : Array RowGate := #[
  ⟨[16,15,14,14],0x3,0x20008010010,314⟩,
  ⟨[16,15,15,7],0x5,0x1002004008010010,315⟩,
  ⟨[16,15,15,8],0x4,0x2004008010010,316⟩,
  ⟨[16,15,15,9],0x4,0x2004008010010,317⟩,
  ⟨[16,15,15,10],0x4,0x2004008010010,318⟩,
  ⟨[16,15,15,11],0x4,0x10004008010010,319⟩,
  ⟨[16,15,15,12],0x4,0x10004008010010,320⟩,
  ⟨[16,15,15,13],0x3,0x4008010010,321⟩,
  ⟨[16,15,15,14],0x3,0x20008010010,322⟩,
  ⟨[16,16,10,10],0x5,0x1002004008010010,324⟩,
  ⟨[16,16,11,9],0x5,0x1002004008010010,325⟩,
  ⟨[16,16,11,10],0x5,0x8002004008010010,326⟩,
  ⟨[16,16,11,11],0x4,0x2004008010010,327⟩,
  ⟨[16,16,12,8],0x5,0x1002004008010010,328⟩,
  ⟨[16,16,12,9],0x5,0x1002004008010010,329⟩,
  ⟨[16,16,12,10],0x4,0x2004008010010,330⟩]
def gateData66 : Array RowGate := #[
  ⟨[16,16,12,11],0x4,0x2004008010010,331⟩,
  ⟨[16,16,12,12],0x4,0x2004008010010,332⟩,
  ⟨[16,16,13,8],0x5,0x1002004008010010,333⟩,
  ⟨[16,16,13,9],0x4,0x2004008010010,334⟩,
  ⟨[16,16,13,10],0x4,0x2004008010010,335⟩,
  ⟨[16,16,13,11],0x4,0x2004008010010,336⟩,
  ⟨[16,16,13,12],0x4,0x10004008010010,337⟩,
  ⟨[16,16,13,13],0x4,0x10004008010010,338⟩,
  ⟨[16,16,14,7],0x5,0x1002004008010010,339⟩,
  ⟨[16,16,14,8],0x4,0x2004008010010,340⟩,
  ⟨[16,16,14,9],0x4,0x2004008010010,341⟩,
  ⟨[16,16,14,10],0x4,0x2004008010010,342⟩,
  ⟨[16,16,14,11],0x4,0x2004008010010,343⟩,
  ⟨[16,16,14,12],0x4,0x10004008010010,344⟩,
  ⟨[16,16,14,13],0x3,0x4008010010,345⟩,
  ⟨[16,16,14,14],0x3,0x20008010010,346⟩]
def gateData67 : Array RowGate := #[
  ⟨[16,16,15,7],0x4,0x2004008010010,347⟩,
  ⟨[16,16,15,8],0x4,0x2004008010010,348⟩,
  ⟨[16,16,15,9],0x4,0x2004008010010,349⟩,
  ⟨[16,16,15,10],0x4,0x2004008010010,350⟩,
  ⟨[16,16,15,11],0x4,0x10004008010010,351⟩,
  ⟨[16,16,15,12],0x3,0x4008010010,352⟩,
  ⟨[16,16,15,13],0x3,0x20008010010,353⟩,
  ⟨[16,16,16,6],0x4,0x2004008010010,356⟩,
  ⟨[16,16,16,7],0x4,0x2004008010010,357⟩,
  ⟨[16,16,16,8],0x4,0x2004008010010,358⟩,
  ⟨[16,16,16,9],0x4,0x2004008010010,359⟩,
  ⟨[16,16,16,10],0x4,0x10004008010010,360⟩,
  ⟨[16,16,16,11],0x3,0x4008010010,361⟩,
  ⟨[16,16,16,12],0x3,0x20008010010,362⟩,
  ⟨[17,10,10,10],0x6,0x801002004008010010,240⟩,
  ⟨[17,11,10,10],0x6,0x801002004008010010,241⟩]
def gateData68 : Array RowGate := #[
  ⟨[17,11,11,9],0x6,0x801002004008010010,242⟩,
  ⟨[17,11,11,10],0x6,0x4001002004008010010,243⟩,
  ⟨[17,11,11,11],0x5,0x1002004008010010,244⟩,
  ⟨[17,12,10,10],0x6,0x801002004008010010,245⟩,
  ⟨[17,12,11,9],0x6,0x801002004008010010,246⟩,
  ⟨[17,12,11,10],0x5,0x1002004008010010,247⟩,
  ⟨[17,12,11,11],0x5,0x1002004008010010,248⟩,
  ⟨[17,12,12,8],0x6,0x801002004008010010,249⟩,
  ⟨[17,12,12,9],0x5,0x1002004008010010,250⟩,
  ⟨[17,12,12,10],0x5,0x1002004008010010,251⟩,
  ⟨[17,12,12,11],0x5,0x1002004008010010,252⟩,
  ⟨[17,12,12,12],0x5,0x8002004008010010,253⟩,
  ⟨[17,13,10,10],0x5,0x1002004008010010,254⟩,
  ⟨[17,13,11,9],0x5,0x1002004008010010,255⟩,
  ⟨[17,13,11,10],0x5,0x1002004008010010,256⟩,
  ⟨[17,13,11,11],0x5,0x1002004008010010,257⟩]
def gateData69 : Array RowGate := #[
  ⟨[17,13,12,8],0x5,0x1002004008010010,258⟩,
  ⟨[17,13,12,9],0x5,0x1002004008010010,259⟩,
  ⟨[17,13,12,10],0x5,0x1002004008010010,260⟩,
  ⟨[17,13,12,11],0x5,0x8002004008010010,261⟩,
  ⟨[17,13,12,12],0x4,0x2004008010010,262⟩,
  ⟨[17,13,13,8],0x5,0x1002004008010010,263⟩,
  ⟨[17,13,13,9],0x5,0x1002004008010010,264⟩,
  ⟨[17,13,13,10],0x5,0x1002004008010010,265⟩,
  ⟨[17,13,13,11],0x4,0x2004008010010,266⟩,
  ⟨[17,13,13,12],0x4,0x10004008010010,267⟩,
  ⟨[17,13,13,13],0x4,0x10004008010010,268⟩,
  ⟨[17,14,10,10],0x5,0x1002004008010010,269⟩,
  ⟨[17,14,11,9],0x5,0x1002004008010010,270⟩,
  ⟨[17,14,11,10],0x5,0x1002004008010010,271⟩,
  ⟨[17,14,11,11],0x5,0x1002004008010010,272⟩,
  ⟨[17,14,12,8],0x5,0x1002004008010010,273⟩]
def gateData70 : Array RowGate := #[
  ⟨[17,14,12,9],0x5,0x1002004008010010,274⟩,
  ⟨[17,14,12,10],0x5,0x1002004008010010,275⟩,
  ⟨[17,14,12,11],0x4,0x2004008010010,276⟩,
  ⟨[17,14,12,12],0x4,0x2004008010010,277⟩,
  ⟨[17,14,13,8],0x5,0x1002004008010010,278⟩,
  ⟨[17,14,13,9],0x5,0x1002004008010010,279⟩,
  ⟨[17,14,13,10],0x4,0x2004008010010,280⟩,
  ⟨[17,14,13,11],0x4,0x2004008010010,281⟩,
  ⟨[17,14,13,12],0x4,0x10004008010010,282⟩,
  ⟨[17,14,13,13],0x4,0x2004008010010,283⟩,
  ⟨[17,14,14,7],0x5,0x1002004008010010,284⟩,
  ⟨[17,14,14,8],0x5,0x1002004008010010,285⟩,
  ⟨[17,14,14,9],0x4,0x2004008010010,286⟩,
  ⟨[17,14,14,10],0x4,0x2004008010010,287⟩,
  ⟨[17,14,14,11],0x4,0x2004008010010,288⟩,
  ⟨[17,14,14,12],0x4,0x10004008010010,289⟩]
def gateData71 : Array RowGate := #[
  ⟨[17,14,14,13],0x4,0x10004008010010,290⟩,
  ⟨[17,15,10,10],0x5,0x1002004008010010,292⟩,
  ⟨[17,15,11,9],0x5,0x1002004008010010,293⟩,
  ⟨[17,15,11,10],0x5,0x1002004008010010,294⟩,
  ⟨[17,15,11,11],0x4,0x2004008010010,295⟩,
  ⟨[17,15,12,8],0x5,0x1002004008010010,296⟩,
  ⟨[17,15,12,9],0x5,0x1002004008010010,297⟩,
  ⟨[17,15,12,10],0x4,0x2004008010010,298⟩,
  ⟨[17,15,12,11],0x4,0x2004008010010,299⟩,
  ⟨[17,15,12,12],0x4,0x10004008010010,300⟩,
  ⟨[17,15,13,8],0x5,0x1002004008010010,301⟩,
  ⟨[17,15,13,9],0x4,0x2004008010010,302⟩,
  ⟨[17,15,13,10],0x4,0x2004008010010,303⟩,
  ⟨[17,15,13,11],0x4,0x2004008010010,304⟩,
  ⟨[17,15,13,12],0x4,0x2004008010010,305⟩,
  ⟨[17,15,13,13],0x4,0x10004008010010,306⟩]
def gateData72 : Array RowGate := #[
  ⟨[17,15,14,7],0x5,0x1002004008010010,307⟩,
  ⟨[17,15,14,8],0x4,0x2004008010010,308⟩,
  ⟨[17,15,14,9],0x4,0x2004008010010,309⟩,
  ⟨[17,15,14,10],0x4,0x2004008010010,310⟩,
  ⟨[17,15,14,11],0x4,0x2004008010010,311⟩,
  ⟨[17,15,14,12],0x4,0x10004008010010,312⟩,
  ⟨[17,15,15,7],0x4,0x2004008010010,315⟩,
  ⟨[17,15,15,8],0x4,0x2004008010010,316⟩,
  ⟨[17,15,15,9],0x4,0x2004008010010,317⟩,
  ⟨[17,15,15,10],0x4,0x2004008010010,318⟩,
  ⟨[17,15,15,11],0x4,0x10004008010010,319⟩,
  ⟨[17,16,10,10],0x5,0x1002004008010010,324⟩,
  ⟨[17,16,11,9],0x5,0x1002004008010010,325⟩,
  ⟨[17,16,11,10],0x4,0x2004008010010,326⟩,
  ⟨[17,16,11,11],0x4,0x2004008010010,327⟩,
  ⟨[17,16,12,8],0x5,0x1002004008010010,328⟩]
def gateData73 : Array RowGate := #[
  ⟨[17,16,12,9],0x4,0x2004008010010,329⟩,
  ⟨[17,16,12,10],0x4,0x2004008010010,330⟩,
  ⟨[17,16,12,11],0x4,0x2004008010010,331⟩,
  ⟨[17,16,12,12],0x4,0x2004008010010,332⟩,
  ⟨[17,16,13,8],0x4,0x2004008010010,333⟩,
  ⟨[17,16,13,9],0x4,0x2004008010010,334⟩,
  ⟨[17,16,13,10],0x4,0x2004008010010,335⟩,
  ⟨[17,16,13,11],0x4,0x2004008010010,336⟩,
  ⟨[17,16,13,12],0x4,0x10004008010010,337⟩,
  ⟨[17,16,14,7],0x4,0x2004008010010,339⟩,
  ⟨[17,16,14,8],0x4,0x2004008010010,340⟩,
  ⟨[17,16,14,9],0x4,0x2004008010010,341⟩,
  ⟨[17,16,14,10],0x4,0x2004008010010,342⟩,
  ⟨[17,16,14,11],0x4,0x2004008010010,343⟩,
  ⟨[17,16,15,7],0x4,0x2004008010010,347⟩,
  ⟨[17,16,15,8],0x4,0x2004008010010,348⟩]
def gateData74 : Array RowGate := #[
  ⟨[17,16,15,9],0x4,0x2004008010010,349⟩,
  ⟨[17,16,15,10],0x4,0x2004008010010,350⟩,
  ⟨[17,16,16,6],0x4,0x2004008010010,356⟩,
  ⟨[17,16,16,7],0x4,0x2004008010010,357⟩,
  ⟨[17,16,16,8],0x4,0x2004008010010,358⟩,
  ⟨[17,16,16,9],0x4,0x2004008010010,359⟩,
  ⟨[17,17,10,10],0x4,0x2004008010010,367⟩,
  ⟨[17,17,11,9],0x4,0x2004008010010,368⟩,
  ⟨[17,17,11,10],0x4,0x2004008010010,369⟩,
  ⟨[17,17,11,11],0x4,0x2004008010010,370⟩,
  ⟨[17,17,12,8],0x4,0x2004008010010,371⟩,
  ⟨[17,17,12,9],0x4,0x2004008010010,372⟩,
  ⟨[17,17,12,10],0x4,0x2004008010010,373⟩,
  ⟨[17,17,12,11],0x4,0x2004008010010,374⟩,
  ⟨[17,17,12,12],0x4,0x2004008010010,375⟩,
  ⟨[17,17,13,8],0x4,0x2004008010010,376⟩]
def gateData75 : Array RowGate := #[
  ⟨[17,17,13,9],0x4,0x2004008010010,377⟩,
  ⟨[17,17,13,10],0x4,0x2004008010010,378⟩,
  ⟨[17,17,13,11],0x4,0x2004008010010,379⟩,
  ⟨[17,17,14,7],0x4,0x2004008010010,382⟩,
  ⟨[17,17,14,8],0x4,0x2004008010010,383⟩,
  ⟨[17,17,14,9],0x4,0x2004008010010,384⟩,
  ⟨[17,17,14,10],0x4,0x2004008010010,385⟩,
  ⟨[17,17,15,7],0x4,0x2004008010010,390⟩,
  ⟨[17,17,15,8],0x4,0x2004008010010,391⟩,
  ⟨[17,17,15,9],0x4,0x2004008010010,392⟩,
  ⟨[17,17,16,6],0x4,0x2004008010010,399⟩,
  ⟨[17,17,16,7],0x4,0x2004008010010,400⟩,
  ⟨[17,17,16,8],0x4,0x2004008010010,401⟩,
  ⟨[17,17,17,6],0x4,0x2004008010010,410⟩,
  ⟨[17,17,17,7],0x4,0x2004008010010,411⟩,
  ⟨[18,10,10,10],0x6,0x801002004008010010,240⟩]
def gateData76 : Array RowGate := #[
  ⟨[18,11,10,10],0x6,0x801002004008010010,241⟩,
  ⟨[18,11,11,9],0x6,0x801002004008010010,242⟩,
  ⟨[18,11,11,10],0x5,0x1002004008010010,243⟩,
  ⟨[18,11,11,11],0x5,0x1002004008010010,244⟩,
  ⟨[18,12,10,10],0x5,0x1002004008010010,245⟩,
  ⟨[18,12,11,9],0x5,0x1002004008010010,246⟩,
  ⟨[18,12,11,10],0x5,0x1002004008010010,247⟩,
  ⟨[18,12,11,11],0x5,0x1002004008010010,248⟩,
  ⟨[18,12,12,8],0x5,0x1002004008010010,249⟩,
  ⟨[18,12,12,9],0x5,0x1002004008010010,250⟩,
  ⟨[18,12,12,10],0x5,0x1002004008010010,251⟩,
  ⟨[18,12,12,11],0x5,0x1002004008010010,252⟩,
  ⟨[18,12,12,12],0x4,0x2004008010010,253⟩,
  ⟨[18,13,10,10],0x5,0x1002004008010010,254⟩,
  ⟨[18,13,11,9],0x5,0x1002004008010010,255⟩,
  ⟨[18,13,11,10],0x5,0x1002004008010010,256⟩]
def gateData77 : Array RowGate := #[
  ⟨[18,13,11,11],0x5,0x1002004008010010,257⟩,
  ⟨[18,13,12,8],0x5,0x1002004008010010,258⟩,
  ⟨[18,13,12,9],0x5,0x1002004008010010,259⟩,
  ⟨[18,13,12,10],0x5,0x1002004008010010,260⟩,
  ⟨[18,13,12,11],0x4,0x2004008010010,261⟩,
  ⟨[18,13,12,12],0x4,0x2004008010010,262⟩,
  ⟨[18,13,13,8],0x5,0x1002004008010010,263⟩,
  ⟨[18,13,13,9],0x5,0x1002004008010010,264⟩,
  ⟨[18,13,13,10],0x4,0x2004008010010,265⟩,
  ⟨[18,13,13,11],0x4,0x2004008010010,266⟩,
  ⟨[18,13,13,12],0x4,0x10004008010010,267⟩,
  ⟨[18,14,10,10],0x5,0x1002004008010010,269⟩,
  ⟨[18,14,11,9],0x5,0x1002004008010010,270⟩,
  ⟨[18,14,11,10],0x5,0x1002004008010010,271⟩,
  ⟨[18,14,11,11],0x4,0x2004008010010,272⟩,
  ⟨[18,14,12,8],0x5,0x1002004008010010,273⟩]
def gateData78 : Array RowGate := #[
  ⟨[18,14,12,9],0x5,0x1002004008010010,274⟩,
  ⟨[18,14,12,10],0x4,0x2004008010010,275⟩,
  ⟨[18,14,12,11],0x4,0x2004008010010,276⟩,
  ⟨[18,14,12,12],0x4,0x2004008010010,277⟩,
  ⟨[18,14,13,8],0x5,0x1002004008010010,278⟩,
  ⟨[18,14,13,9],0x4,0x2004008010010,279⟩,
  ⟨[18,14,13,10],0x4,0x2004008010010,280⟩,
  ⟨[18,14,13,11],0x4,0x2004008010010,281⟩,
  ⟨[18,14,14,7],0x5,0x1002004008010010,284⟩,
  ⟨[18,14,14,8],0x4,0x2004008010010,285⟩,
  ⟨[18,14,14,9],0x4,0x2004008010010,286⟩,
  ⟨[18,14,14,10],0x4,0x2004008010010,287⟩,
  ⟨[18,15,10,10],0x5,0x1002004008010010,292⟩,
  ⟨[18,15,11,9],0x5,0x1002004008010010,293⟩,
  ⟨[18,15,11,10],0x4,0x2004008010010,294⟩,
  ⟨[18,15,11,11],0x4,0x2004008010010,295⟩]
def gateData79 : Array RowGate := #[
  ⟨[18,15,12,8],0x5,0x1002004008010010,296⟩,
  ⟨[18,15,12,9],0x4,0x2004008010010,297⟩,
  ⟨[18,15,12,10],0x4,0x2004008010010,298⟩,
  ⟨[18,15,12,11],0x4,0x2004008010010,299⟩,
  ⟨[18,15,13,8],0x4,0x2004008010010,301⟩,
  ⟨[18,15,13,9],0x4,0x2004008010010,302⟩,
  ⟨[18,15,13,10],0x4,0x2004008010010,303⟩,
  ⟨[18,15,14,7],0x4,0x2004008010010,307⟩,
  ⟨[18,15,14,8],0x4,0x2004008010010,308⟩,
  ⟨[18,15,14,9],0x4,0x2004008010010,309⟩,
  ⟨[18,15,15,7],0x4,0x2004008010010,315⟩,
  ⟨[18,15,15,8],0x4,0x2004008010010,316⟩,
  ⟨[18,16,10,10],0x4,0x2004008010010,324⟩,
  ⟨[18,16,11,9],0x4,0x2004008010010,325⟩,
  ⟨[18,16,11,10],0x4,0x2004008010010,326⟩,
  ⟨[18,16,11,11],0x4,0x2004008010010,327⟩]
def gateData80 : Array RowGate := #[
  ⟨[18,16,12,8],0x4,0x2004008010010,328⟩,
  ⟨[18,16,12,9],0x4,0x2004008010010,329⟩,
  ⟨[18,16,12,10],0x4,0x2004008010010,330⟩,
  ⟨[18,16,13,8],0x4,0x2004008010010,333⟩,
  ⟨[18,16,13,9],0x4,0x2004008010010,334⟩,
  ⟨[18,16,14,7],0x4,0x2004008010010,339⟩,
  ⟨[18,16,14,8],0x4,0x2004008010010,340⟩,
  ⟨[18,16,15,7],0x4,0x2004008010010,347⟩,
  ⟨[18,16,16,6],0x4,0x2004008010010,356⟩,
  ⟨[18,17,10,10],0x4,0x2004008010010,367⟩,
  ⟨[18,17,11,9],0x4,0x2004008010010,368⟩,
  ⟨[18,17,11,10],0x4,0x2004008010010,369⟩,
  ⟨[18,17,12,8],0x4,0x2004008010010,371⟩,
  ⟨[18,17,12,9],0x4,0x2004008010010,372⟩,
  ⟨[18,17,13,8],0x4,0x2004008010010,376⟩,
  ⟨[18,17,14,7],0x4,0x2004008010010,382⟩]
def gateData81 : Array RowGate := #[
  ⟨[18,18,10,10],0x4,0x2004008010010,422⟩,
  ⟨[18,18,11,9],0x4,0x2004008010010,423⟩,
  ⟨[18,18,12,8],0x4,0x2004008010010,426⟩,
  ⟨[19,10,10,10],0x6,0x801002004008010010,240⟩,
  ⟨[19,11,10,10],0x5,0x1002004008010010,241⟩,
  ⟨[19,11,11,9],0x5,0x1002004008010010,242⟩,
  ⟨[19,11,11,10],0x5,0x1002004008010010,243⟩,
  ⟨[19,11,11,11],0x5,0x1002004008010010,244⟩,
  ⟨[19,12,10,10],0x5,0x1002004008010010,245⟩,
  ⟨[19,12,11,9],0x5,0x1002004008010010,246⟩,
  ⟨[19,12,11,10],0x5,0x1002004008010010,247⟩,
  ⟨[19,12,11,11],0x5,0x1002004008010010,248⟩,
  ⟨[19,12,12,8],0x5,0x1002004008010010,249⟩,
  ⟨[19,12,12,9],0x5,0x1002004008010010,250⟩,
  ⟨[19,12,12,10],0x5,0x1002004008010010,251⟩,
  ⟨[19,12,12,11],0x4,0x2004008010010,252⟩]
def gateData82 : Array RowGate := #[
  ⟨[19,13,10,10],0x5,0x1002004008010010,254⟩,
  ⟨[19,13,11,9],0x5,0x1002004008010010,255⟩,
  ⟨[19,13,11,10],0x5,0x1002004008010010,256⟩,
  ⟨[19,13,11,11],0x4,0x2004008010010,257⟩,
  ⟨[19,13,12,8],0x5,0x1002004008010010,258⟩,
  ⟨[19,13,12,9],0x5,0x1002004008010010,259⟩,
  ⟨[19,13,12,10],0x4,0x2004008010010,260⟩,
  ⟨[19,13,13,8],0x5,0x1002004008010010,263⟩,
  ⟨[19,13,13,9],0x4,0x2004008010010,264⟩,
  ⟨[19,14,10,10],0x5,0x1002004008010010,269⟩,
  ⟨[19,14,11,9],0x5,0x1002004008010010,270⟩,
  ⟨[19,14,11,10],0x4,0x2004008010010,271⟩,
  ⟨[19,14,12,8],0x5,0x1002004008010010,273⟩,
  ⟨[19,14,12,9],0x4,0x2004008010010,274⟩,
  ⟨[19,14,13,8],0x4,0x2004008010010,278⟩,
  ⟨[19,14,14,7],0x4,0x2004008010010,284⟩]
def gateData83 : Array RowGate := #[
  ⟨[19,15,10,10],0x4,0x2004008010010,292⟩,
  ⟨[19,15,11,9],0x4,0x2004008010010,293⟩,
  ⟨[19,15,12,8],0x4,0x2004008010010,296⟩,
  ⟨[20,10,10,10],0x5,0x1002004008010010,240⟩,
  ⟨[20,11,10,10],0x5,0x1002004008010010,241⟩,
  ⟨[20,11,11,9],0x5,0x1002004008010010,242⟩,
  ⟨[20,11,11,10],0x5,0x1002004008010010,243⟩,
  ⟨[20,12,10,10],0x5,0x1002004008010010,245⟩,
  ⟨[20,12,11,9],0x5,0x1002004008010010,246⟩,
  ⟨[20,12,12,8],0x5,0x1002004008010010,249⟩,
  ⟨[10,10,10,10,10],0x107,0x1501c8390720200400800200400801006d0020,781⟩,
  ⟨[11,10,10,10,10],0xc6,0x39048090040080020040080100620020,781⟩,
  ⟨[11,11,10,10,10],0xc6,0x53072090040080020040080100620020,782⟩,
  ⟨[11,11,11,10,10],0xc6,0x540720e4040080100040080100620020,783⟩,
  ⟨[11,11,11,11,9],0xc6,0x540720e4040080100040080100620020,784⟩,
  ⟨[11,11,11,11,10],0xc5,0x1120e41c8080100040080100570020,785⟩]
def gateData84 : Array RowGate := #[
  ⟨[11,11,11,11,11],0x85,0x1501c8080100040080100570020,786⟩,
  ⟨[12,10,10,10,10],0xc6,0x53048090040080020040080100620020,781⟩,
  ⟨[12,11,10,10,10],0xc5,0xa6090120080020040080100570020,782⟩,
  ⟨[12,11,11,10,10],0x85,0x14c120080100040080100570020,783⟩,
  ⟨[12,11,11,11,9],0xc5,0xec090120080100040080100570020,784⟩,
  ⟨[12,11,11,11,10],0x85,0xe4120080100040080100570020,785⟩,
  ⟨[12,11,11,11,11],0x85,0x1501c8080100040080100570020,786⟩,
  ⟨[12,12,10,10,10],0x85,0x14c120080100040080100570020,787⟩,
  ⟨[12,12,11,10,10],0x85,0x1d8120080100040080100570020,788⟩,
  ⟨[12,12,11,11,9],0x85,0xe4120080100040080100570020,789⟩,
  ⟨[12,12,11,11,10],0x85,0x1501c8080100040080100570020,790⟩,
  ⟨[12,12,11,11,11],0x4,0x10020008010010,791⟩,
  ⟨[12,12,12,10,10],0x85,0x1501c8080100040080100570020,792⟩,
  ⟨[12,12,12,11,9],0x85,0x1501c8080100040080100570020,793⟩,
  ⟨[12,12,12,11,10],0x4,0x10020008010010,794⟩,
  ⟨[12,12,12,11,11],0x4,0x10020008010010,795⟩]
def gateData85 : Array RowGate := #[
  ⟨[12,12,12,12,8],0x85,0xe41c8080100040080100570020,796⟩,
  ⟨[12,12,12,12,9],0x4,0x10004008010010,797⟩,
  ⟨[12,12,12,12,10],0x4,0x10020008010010,798⟩,
  ⟨[12,12,12,12,11],0x3,0x20008010010,799⟩,
  ⟨[12,12,12,12,12],0x3,0x20008010010,800⟩,
  ⟨[13,10,10,10,10],0xc5,0xa6090120080020040080100570020,781⟩,
  ⟨[13,11,10,10,10],0x4,0x2004008010010,782⟩,
  ⟨[13,11,11,10,10],0x4,0x10004008010010,783⟩,
  ⟨[13,11,11,11,9],0x4,0x10004008010010,784⟩,
  ⟨[13,11,11,11,10],0x4,0x10004008010010,785⟩,
  ⟨[13,11,11,11,11],0x4,0x10004008010010,786⟩,
  ⟨[13,12,10,10,10],0x4,0x10004008010010,787⟩,
  ⟨[13,12,11,10,10],0x4,0x10004008010010,788⟩,
  ⟨[13,12,11,11,9],0x4,0x10004008010010,789⟩,
  ⟨[13,12,11,11,10],0x4,0x10004008010010,790⟩,
  ⟨[13,12,11,11,11],0x4,0x10020008010010,791⟩]
def gateData86 : Array RowGate := #[
  ⟨[13,12,12,10,10],0x4,0x10004008010010,792⟩,
  ⟨[13,12,12,11,9],0x4,0x10004008010010,793⟩,
  ⟨[13,12,12,11,10],0x4,0x10020008010010,794⟩,
  ⟨[13,12,12,11,11],0x3,0x20008010010,795⟩,
  ⟨[13,12,12,12,8],0x4,0x10004008010010,796⟩,
  ⟨[13,12,12,12,9],0x4,0x10004008010010,797⟩,
  ⟨[13,12,12,12,10],0x3,0x20008010010,798⟩,
  ⟨[13,12,12,12,11],0x3,0x20008010010,799⟩,
  ⟨[13,12,12,12,12],0x3,0x20008010010,800⟩,
  ⟨[13,13,10,10,10],0x4,0x10004008010010,801⟩,
  ⟨[13,13,11,10,10],0x4,0x10004008010010,802⟩,
  ⟨[13,13,11,11,9],0x4,0x10004008010010,803⟩,
  ⟨[13,13,11,11,10],0x4,0x10020008010010,804⟩,
  ⟨[13,13,11,11,11],0x3,0x20008010010,805⟩,
  ⟨[13,13,12,10,10],0x4,0x10020008010010,806⟩,
  ⟨[13,13,12,11,9],0x4,0x10004008010010,807⟩]
def gateData87 : Array RowGate := #[
  ⟨[13,13,12,11,10],0x3,0x20008010010,808⟩,
  ⟨[13,13,12,11,11],0x3,0x20008010010,809⟩,
  ⟨[13,13,12,12,8],0x4,0x10004008010010,810⟩,
  ⟨[13,13,12,12,9],0x3,0x4008010010,811⟩,
  ⟨[13,13,12,12,10],0x3,0x20008010010,812⟩,
  ⟨[13,13,12,12,11],0x3,0x20008010010,813⟩,
  ⟨[13,13,12,12,12],0x3,0x100008010010,814⟩,
  ⟨[13,13,13,10,10],0x3,0x20008010010,815⟩,
  ⟨[13,13,13,11,9],0x3,0x4008010010,816⟩,
  ⟨[13,13,13,11,10],0x3,0x20008010010,817⟩,
  ⟨[13,13,13,11,11],0x3,0x20008010010,818⟩,
  ⟨[13,13,13,12,8],0x3,0x4008010010,819⟩,
  ⟨[13,13,13,12,9],0x3,0x20008010010,820⟩,
  ⟨[13,13,13,12,10],0x3,0x20008010010,821⟩,
  ⟨[13,13,13,12,11],0x3,0x20008010010,822⟩,
  ⟨[13,13,13,12,12],0x3,0x100008010010,823⟩]
def gateData88 : Array RowGate := #[
  ⟨[13,13,13,13,8],0x3,0x20008010010,824⟩,
  ⟨[13,13,13,13,9],0x3,0x20008010010,825⟩,
  ⟨[13,13,13,13,10],0x3,0x20008010010,826⟩,
  ⟨[13,13,13,13,11],0x3,0x100008010010,827⟩,
  ⟨[13,13,13,13,12],0x3,0x20008010010,828⟩,
  ⟨[13,13,13,13,13],0x2,0x8010010,829⟩,
  ⟨[14,10,10,10,10],0x4,0x2004008010010,781⟩,
  ⟨[14,11,10,10,10],0x4,0x10004008010010,782⟩,
  ⟨[14,11,11,10,10],0x4,0x10004008010010,783⟩,
  ⟨[14,11,11,11,9],0x4,0x10004008010010,784⟩,
  ⟨[14,11,11,11,10],0x4,0x10004008010010,785⟩,
  ⟨[14,11,11,11,11],0x4,0x10004008010010,786⟩,
  ⟨[14,12,10,10,10],0x4,0x10004008010010,787⟩,
  ⟨[14,12,11,10,10],0x4,0x10020008010010,788⟩,
  ⟨[14,12,11,11,9],0x4,0x10004008010010,789⟩,
  ⟨[14,12,11,11,10],0x4,0x10004008010010,790⟩]
def gateData89 : Array RowGate := #[
  ⟨[14,12,11,11,11],0x3,0x20008010010,791⟩,
  ⟨[14,12,12,10,10],0x4,0x10004008010010,792⟩,
  ⟨[14,12,12,11,9],0x4,0x10004008010010,793⟩,
  ⟨[14,12,12,11,10],0x3,0x20008010010,794⟩,
  ⟨[14,12,12,11,11],0x3,0x20008010010,795⟩,
  ⟨[14,12,12,12,8],0x4,0x10004008010010,796⟩,
  ⟨[14,12,12,12,9],0x3,0x4008010010,797⟩,
  ⟨[14,12,12,12,10],0x3,0x20008010010,798⟩,
  ⟨[14,12,12,12,11],0x3,0x20008010010,799⟩,
  ⟨[14,12,12,12,12],0x3,0x20008010010,800⟩,
  ⟨[14,13,10,10,10],0x4,0x10020008010010,801⟩,
  ⟨[14,13,11,10,10],0x4,0x10004008010010,802⟩,
  ⟨[14,13,11,11,9],0x4,0x10004008010010,803⟩,
  ⟨[14,13,11,11,10],0x3,0x20008010010,804⟩,
  ⟨[14,13,11,11,11],0x3,0x20008010010,805⟩,
  ⟨[14,13,12,10,10],0x3,0x20008010010,806⟩]
def gateData90 : Array RowGate := #[
  ⟨[14,13,12,11,9],0x3,0x4008010010,807⟩,
  ⟨[14,13,12,11,10],0x3,0x20008010010,808⟩,
  ⟨[14,13,12,11,11],0x3,0x20008010010,809⟩,
  ⟨[14,13,12,12,8],0x3,0x4008010010,810⟩,
  ⟨[14,13,12,12,9],0x3,0x4008010010,811⟩,
  ⟨[14,13,12,12,10],0x3,0x20008010010,812⟩,
  ⟨[14,13,12,12,11],0x3,0x20008010010,813⟩,
  ⟨[14,13,12,12,12],0x3,0x100008010010,814⟩,
  ⟨[14,13,13,10,10],0x3,0x20008010010,815⟩,
  ⟨[14,13,13,11,9],0x3,0x4008010010,816⟩,
  ⟨[14,13,13,11,10],0x3,0x20008010010,817⟩,
  ⟨[14,13,13,11,11],0x3,0x20008010010,818⟩,
  ⟨[14,13,13,12,8],0x3,0x4008010010,819⟩,
  ⟨[14,13,13,12,9],0x3,0x20008010010,820⟩,
  ⟨[14,13,13,12,10],0x3,0x20008010010,821⟩,
  ⟨[14,13,13,12,11],0x3,0x20008010010,822⟩]
def gateData91 : Array RowGate := #[
  ⟨[14,13,13,12,12],0x3,0x100040010010,823⟩,
  ⟨[14,13,13,13,8],0x3,0x20008010010,824⟩,
  ⟨[14,13,13,13,9],0x3,0x20008010010,825⟩,
  ⟨[14,13,13,13,10],0x3,0x20008010010,826⟩,
  ⟨[14,13,13,13,11],0x3,0x100008010010,827⟩,
  ⟨[14,14,10,10,10],0x4,0x10004008010010,830⟩,
  ⟨[14,14,11,10,10],0x3,0x20008010010,831⟩,
  ⟨[14,14,11,11,9],0x3,0x4008010010,832⟩,
  ⟨[14,14,11,11,10],0x3,0x20008010010,833⟩,
  ⟨[14,14,11,11,11],0x3,0x20008010010,834⟩,
  ⟨[14,14,12,10,10],0x3,0x20008010010,835⟩,
  ⟨[14,14,12,11,9],0x3,0x20008010010,836⟩,
  ⟨[14,14,12,11,10],0x3,0x20008010010,837⟩,
  ⟨[14,14,12,11,11],0x3,0x20008010010,838⟩,
  ⟨[14,14,12,12,8],0x3,0x4008010010,839⟩,
  ⟨[14,14,12,12,9],0x3,0x20008010010,840⟩]
def gateData92 : Array RowGate := #[
  ⟨[14,14,12,12,10],0x3,0x20008010010,841⟩,
  ⟨[14,14,12,12,11],0x3,0x100008010010,842⟩,
  ⟨[14,14,12,12,12],0x3,0x100040010010,843⟩,
  ⟨[14,14,13,10,10],0x3,0x20008010010,844⟩,
  ⟨[14,14,13,11,9],0x3,0x20008010010,845⟩,
  ⟨[14,14,13,11,10],0x3,0x20008010010,846⟩,
  ⟨[14,14,13,11,11],0x3,0x100008010010,847⟩,
  ⟨[14,14,13,12,8],0x3,0x20008010010,848⟩,
  ⟨[14,14,13,12,9],0x3,0x20008010010,849⟩,
  ⟨[14,14,13,12,10],0x3,0x100008010010,850⟩,
  ⟨[14,14,13,12,11],0x3,0x20008010010,851⟩,
  ⟨[14,14,13,13,8],0x3,0x20008010010,853⟩,
  ⟨[14,14,13,13,9],0x3,0x100008010010,854⟩,
  ⟨[14,14,13,13,10],0x3,0x20008010010,855⟩,
  ⟨[14,14,14,10,10],0x3,0x20008010010,859⟩,
  ⟨[14,14,14,11,9],0x3,0x20008010010,860⟩]
def gateData93 : Array RowGate := #[
  ⟨[14,14,14,11,10],0x3,0x100008010010,861⟩,
  ⟨[14,14,14,11,11],0x3,0x20008010010,862⟩,
  ⟨[14,14,14,12,8],0x3,0x20008010010,863⟩,
  ⟨[14,14,14,12,9],0x3,0x20008010010,864⟩,
  ⟨[14,14,14,12,10],0x3,0x20008010010,865⟩,
  ⟨[14,14,14,13,8],0x3,0x20008010010,868⟩,
  ⟨[14,14,14,13,9],0x3,0x20008010010,869⟩,
  ⟨[14,14,14,14,7],0x3,0x20008010010,874⟩,
  ⟨[14,14,14,14,8],0x3,0x20008010010,875⟩,
  ⟨[15,10,10,10,10],0x4,0x2004008010010,781⟩,
  ⟨[15,11,10,10,10],0x4,0x10004008010010,782⟩,
  ⟨[15,11,11,10,10],0x4,0x10004008010010,783⟩,
  ⟨[15,11,11,11,9],0x4,0x10004008010010,784⟩,
  ⟨[15,11,11,11,10],0x4,0x10004008010010,785⟩,
  ⟨[15,11,11,11,11],0x3,0x20008010010,786⟩,
  ⟨[15,12,10,10,10],0x4,0x10004008010010,787⟩]
def gateData94 : Array RowGate := #[
  ⟨[15,12,11,10,10],0x4,0x10020008010010,788⟩,
  ⟨[15,12,11,11,9],0x4,0x10004008010010,789⟩,
  ⟨[15,12,11,11,10],0x3,0x20008010010,790⟩,
  ⟨[15,12,11,11,11],0x3,0x20008010010,791⟩,
  ⟨[15,12,12,10,10],0x3,0x20008010010,792⟩,
  ⟨[15,12,12,11,9],0x3,0x20008010010,793⟩,
  ⟨[15,12,12,11,10],0x3,0x20008010010,794⟩,
  ⟨[15,12,12,11,11],0x3,0x20008010010,795⟩,
  ⟨[15,12,12,12,8],0x3,0x4008010010,796⟩,
  ⟨[15,12,12,12,9],0x3,0x4008010010,797⟩,
  ⟨[15,12,12,12,10],0x3,0x20008010010,798⟩,
  ⟨[15,12,12,12,11],0x3,0x20008010010,799⟩,
  ⟨[15,13,10,10,10],0x4,0x10020008010010,801⟩,
  ⟨[15,13,11,10,10],0x3,0x20008010010,802⟩,
  ⟨[15,13,11,11,9],0x3,0x20008010010,803⟩,
  ⟨[15,13,11,11,10],0x3,0x20008010010,804⟩]
def gateData95 : Array RowGate := #[
  ⟨[15,13,11,11,11],0x3,0x20008010010,805⟩,
  ⟨[15,13,12,10,10],0x3,0x20008010010,806⟩,
  ⟨[15,13,12,11,9],0x3,0x4008010010,807⟩,
  ⟨[15,13,12,11,10],0x3,0x20008010010,808⟩,
  ⟨[15,13,12,11,11],0x3,0x20008010010,809⟩,
  ⟨[15,13,12,12,8],0x3,0x4008010010,810⟩,
  ⟨[15,13,12,12,9],0x3,0x4008010010,811⟩,
  ⟨[15,13,12,12,10],0x3,0x20008010010,812⟩,
  ⟨[15,13,13,10,10],0x3,0x20008010010,815⟩,
  ⟨[15,13,13,11,9],0x3,0x4008010010,816⟩,
  ⟨[15,13,13,11,10],0x3,0x20008010010,817⟩,
  ⟨[15,13,13,12,8],0x3,0x4008010010,819⟩,
  ⟨[15,13,13,12,9],0x3,0x20008010010,820⟩,
  ⟨[15,13,13,13,8],0x3,0x20008010010,824⟩,
  ⟨[15,14,10,10,10],0x3,0x20008010010,830⟩,
  ⟨[15,14,11,10,10],0x3,0x20008010010,831⟩]
def gateData96 : Array RowGate := #[
  ⟨[15,14,11,11,9],0x3,0x4008010010,832⟩,
  ⟨[15,14,11,11,10],0x3,0x20008010010,833⟩,
  ⟨[15,14,11,11,11],0x3,0x20008010010,834⟩,
  ⟨[15,14,12,10,10],0x3,0x20008010010,835⟩,
  ⟨[15,14,12,11,9],0x3,0x20008010010,836⟩,
  ⟨[15,14,12,11,10],0x3,0x20008010010,837⟩,
  ⟨[15,14,12,12,8],0x3,0x4008010010,839⟩,
  ⟨[15,14,12,12,9],0x3,0x20008010010,840⟩,
  ⟨[15,14,13,10,10],0x3,0x20008010010,844⟩,
  ⟨[15,14,13,11,9],0x3,0x20008010010,845⟩,
  ⟨[15,14,13,12,8],0x3,0x20008010010,848⟩,
  ⟨[15,15,10,10,10],0x3,0x20008010010,882⟩,
  ⟨[15,15,11,10,10],0x3,0x100008010010,883⟩,
  ⟨[15,15,11,11,9],0x3,0x20008010010,884⟩,
  ⟨[15,15,11,11,10],0x3,0x20008010010,885⟩,
  ⟨[15,15,12,10,10],0x3,0x20008010010,887⟩]
def gateData97 : Array RowGate := #[
  ⟨[15,15,12,11,9],0x3,0x20008010010,888⟩,
  ⟨[15,15,12,12,8],0x3,0x20008010010,891⟩,
  ⟨[16,10,10,10,10],0x4,0x2004008010010,781⟩,
  ⟨[16,11,10,10,10],0x4,0x10004008010010,782⟩,
  ⟨[16,11,11,10,10],0x4,0x10004008010010,783⟩,
  ⟨[16,11,11,11,9],0x4,0x10004008010010,784⟩,
  ⟨[16,11,11,11,10],0x3,0x4008010010,785⟩,
  ⟨[16,11,11,11,11],0x3,0x20008010010,786⟩,
  ⟨[16,12,10,10,10],0x4,0x10004008010010,787⟩,
  ⟨[16,12,11,10,10],0x3,0x20008010010,788⟩,
  ⟨[16,12,11,11,9],0x3,0x4008010010,789⟩,
  ⟨[16,12,11,11,10],0x3,0x20008010010,790⟩,
  ⟨[16,12,12,10,10],0x3,0x20008010010,792⟩,
  ⟨[16,12,12,11,9],0x3,0x20008010010,793⟩,
  ⟨[16,12,12,12,8],0x3,0x4008010010,796⟩,
  ⟨[16,13,10,10,10],0x3,0x20008010010,801⟩]
def gateData98 : Array RowGate := #[
  ⟨[16,13,11,10,10],0x3,0x20008010010,802⟩,
  ⟨[16,13,11,11,9],0x3,0x20008010010,803⟩,
  ⟨[16,14,10,10,10],0x3,0x20008010010,830⟩,
  ⟨[17,10,10,10,10],0x4,0x2004008010010,781⟩,
  ⟨[17,11,10,10,10],0x4,0x10004008010010,782⟩,
  ⟨[10,10,10,10,10,10],0x44,0x8801002000801004c0020,1338⟩,
  ⟨[11,10,10,10,10,10],0x3,0x20008010010,1338⟩,
  ⟨[11,11,10,10,10,10],0x3,0x20008010010,1339⟩,
  ⟨[11,11,11,10,10,10],0x3,0x20008010010,1340⟩,
  ⟨[11,11,11,11,10,10],0x3,0x20008010010,1341⟩,
  ⟨[11,11,11,11,11,9],0x3,0x20008010010,1342⟩,
  ⟨[11,11,11,11,11,10],0x2,0x8010010,1343⟩,
  ⟨[11,11,11,11,11,11],0x2,0x8010010,1344⟩,
  ⟨[12,10,10,10,10,10],0x3,0x20008010010,1338⟩,
  ⟨[12,11,10,10,10,10],0x3,0x20008010010,1339⟩,
  ⟨[12,11,11,10,10,10],0x3,0x20008010010,1340⟩]
def gateData99 : Array RowGate := #[
  ⟨[12,11,11,11,10,10],0x2,0x8010010,1341⟩,
  ⟨[12,11,11,11,11,9],0x2,0x8010010,1342⟩,
  ⟨[12,11,11,11,11,10],0x2,0x8010010,1343⟩,
  ⟨[12,11,11,11,11,11],0x2,0x40010010,1344⟩,
  ⟨[12,12,10,10,10,10],0x3,0x20008010010,1345⟩,
  ⟨[12,12,11,10,10,10],0x2,0x8010010,1346⟩,
  ⟨[12,12,11,11,10,10],0x2,0x40010010,1347⟩,
  ⟨[12,12,11,11,11,9],0x2,0x8010010,1348⟩,
  ⟨[12,12,11,11,11,10],0x2,0x40010010,1349⟩,
  ⟨[12,12,11,11,11,11],0x2,0x40010010,1350⟩,
  ⟨[12,12,12,10,10,10],0x2,0x40010010,1351⟩,
  ⟨[12,12,12,11,10,10],0x2,0x40010010,1352⟩,
  ⟨[12,12,12,11,11,9],0x2,0x40010010,1353⟩,
  ⟨[12,12,12,11,11,10],0x2,0x40010010,1354⟩,
  ⟨[12,12,12,12,10,10],0x2,0x40010010,1356⟩,
  ⟨[12,12,12,12,11,9],0x2,0x40010010,1357⟩]
def gateData100 : Array RowGate := #[
  ⟨[12,12,12,12,12,8],0x2,0x40010010,1360⟩,
  ⟨[13,10,10,10,10,10],0x3,0x100008010010,1338⟩,
  ⟨[13,11,10,10,10,10],0x3,0x20008010010,1339⟩,
  ⟨[13,11,11,10,10,10],0x2,0x8010010,1340⟩,
  ⟨[13,11,11,11,10,10],0x2,0x8010010,1341⟩,
  ⟨[13,11,11,11,11,9],0x2,0x8010010,1342⟩,
  ⟨[13,12,10,10,10,10],0x2,0x8010010,1345⟩,
  ⟨[13,12,11,10,10,10],0x2,0x8010010,1346⟩,
  ⟨[13,13,10,10,10,10],0x2,0x8010010,1365⟩,
  ⟨[14,10,10,10,10,10],0x3,0x100008010010,1338⟩,
  ⟨[10,10,10,10,10,10,10],0x2,0x40010010,1573⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 1611
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [163,163,163,163,163,163,163,163,163,163,2,183,183,183,183,183,183,183,183,183,2,200,200,200,200,200,200,200,2,214,214,214,214,214,214,2,225,225,225,225,2,233,233,233,2,238,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [557,557,557,557,557,557,97,631,631,631,631,631,97,700,700,700,97,753,753,97,97,97,97,97,97,97,97,97,97,97,97,97,3,640,640,640,640,112,706,706,706,112,756,112,112,112,112,112,112,112,112,112,112,112,112,3,711,711,128,758,128,128,128,128,128,128,128,128,128,128,128,128,3,145,145,145,145,145,145,145,145,145,145,145,3,164,164,164,164,164,164,164,164,164,164,3,184,184,184,184,184,184,184,184,3,201,201,201,201,201,201,201,3,215,215,215,215,215,3,226,226,226,226,3,234,234,3,239,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [1079,1079,1079,1079,356,1186,1186,356,1288,356,356,356,356,356,356,356,356,356,356,61,1210,1210,399,399,399,399,399,399,399,399,399,399,61,454,454,454,454,454,454,454,454,454,61,522,522,522,522,522,522,522,61,601,601,601,601,601,601,61,679,679,679,679,61,741,741,741,61,775,61,61,61,61,61,61,61,61,61,61,61,61,61,4,1213,410,410,410,410,410,410,410,410,410,410,72,465,465,465,465,465,465,465,465,72,533,533,533,533,533,533,533,72,612,612,612,612,612,72,687,687,687,687,72,746,746,72,777,72,72,72,72,72,72,72,72,72,72,72,72,4,477,477,477,477,477,477,477,477,84,545,545,545,545,545,545,84,622,622,622,622,622,84,694,694,694,84,750,750,84,84,84,84,84,84,84,84,84,84,84,84,84,4,558,558,558,558,558,558,98,632,632,632,632,98,701,701,701,98,754,98,98,98,98,98,98,98,98,98,98,98,98,4,641,641,641,641,113,707,707,113,757,113,113,113,113,113,113,113,113,113,113,113,113,4,712,712,129,129,129,129,129,129,129,129,129,129,129,129,4,146,146,146,146,146,146,146,146,146,146,146,4,165,165,165,165,165,165,165,165,165,4,185,185,185,185,185,185,185,185,4,202,202,202,202,202,202,4,216,216,216,216,216,4,227,227,227,4,235,235,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [1495,874,874,874,874,874,874,874,874,284,926,926,926,926,926,926,926,284,1010,1010,1010,1010,1010,284,1130,1130,1130,1130,284,1256,1256,284,1327,284,284,284,284,284,284,284,284,284,284,44,949,949,949,949,949,949,307,1033,1033,1033,1033,1033,307,1152,1152,1152,307,1271,1271,307,307,307,307,307,307,307,307,307,307,307,44,1064,1064,1064,1064,339,1177,1177,1177,339,1285,339,339,339,339,339,339,339,339,339,339,44,1203,1203,382,1295,382,382,382,382,382,382,382,382,382,382,44,437,437,437,437,437,437,437,437,437,44,505,505,505,505,505,505,505,505,44,584,584,584,584,584,584,44,663,663,663,663,663,44,730,730,730,44,770,770,44,44,44,44,44,44,44,44,44,44,44,44,44,5,957,957,957,957,957,957,315,1041,1041,1041,1041,315,1158,1158,1158,315,1274,315,315,315,315,315,315,315,315,315,315,52,1072,1072,1072,1072,347,1182,1182,347,1287,347,347,347,347,347,347,347,347,347,347,52,1207,1207,390,390,390,390,390,390,390,390,390,390,52,445,445,445,445,445,445,445,445,445,52,513,513,513,513,513,513,513,52,592,592,592,592,592,592,52,671,671,671,671,52,736,736,736,52,773,52,52,52,52,52,52,52,52,52,52,52,52,52,5,1080,1080,1080,357,1187,1187,357,357,357,357,357,357,357,357,357,357,62,1211,400,400,400,400,400,400,400,400,400,400,62,455,455,455,455,455,455,455,455,62,523,523,523,523,523,523,523,62,602,602,602,602,602,62,680,680,680,680,62,742,742,62,776,62,62,62,62,62,62,62,62,62,62,62,62,5,1214,411,411,411,411,411,411,411,411,411,73,466,466,466,466,466,466,466,466,73,534,534,534,534,534,534,73,613,613,613,613,613,73,688,688,688,73,747,747,73,73,73,73,73,73,73,73,73,73,73,73,73,5,478,478,478,478,478,478,478,85,546,546,546,546,546,546,85,623,623,623,623,85,695,695,695,85,751,85,85,85,85,85,85,85,85,85,85,85,85,5,559,559,559,559,559,99,633,633,633,633,99,702,702,99,755,99,99,99,99,99,99,99,99,99,99,99,99,5,642,642,642,114,708,708,114,114,114,114,114,114,114,114,114,114,114,114,5,713,130,130,130,130,130,130,130,130,130,130,130,130,5,147,147,147,147,147,147,147,147,147,147,5,166,166,166,166,166,166,166,166,166,5,186,186,186,186,186,186,186,5,203,203,203,203,203,203,5,217,217,217,217,5,228,228,228,5,236,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [1600,1360,1360,1360,1360,1360,1360,1360,796,1380,1380,1380,1380,1380,796,1429,1429,1429,1429,796,1512,1512,796,1566,796,796,796,796,796,796,796,796,796,249,1394,1394,1394,1394,1394,810,1443,1443,1443,810,1525,1525,810,810,810,810,810,810,810,810,810,249,1470,1470,1470,839,1542,839,839,839,839,839,839,839,839,839,249,1553,891,891,891,891,891,891,891,891,249,975,975,975,975,975,975,975,249,1095,1095,1095,1095,1095,249,1224,1224,1224,1224,249,1308,1308,249,1337,249,249,249,249,249,249,249,249,249,249,249,33,1403,1403,1403,1403,819,1452,1452,1452,819,1531,819,819,819,819,819,819,819,819,819,258,1479,1479,848,1546,848,848,848,848,848,848,848,848,258,900,900,900,900,900,900,900,900,258,984,984,984,984,984,984,258,1104,1104,1104,1104,1104,258,1233,1233,1233,258,1316,1316,258,258,258,258,258,258,258,258,258,258,258,33,1490,1490,863,863,863,863,863,863,863,863,863,273,915,915,915,915,915,915,915,273,999,999,999,999,999,999,273,1119,1119,1119,1119,273,1247,1247,1247,273,1324,273,273,273,273,273,273,273,273,273,273,273,33,938,938,938,938,938,938,938,296,1022,1022,1022,1022,1022,296,1141,1141,1141,1141,296,1264,1264,296,1330,296,296,296,296,296,296,296,296,296,296,33,1053,1053,1053,1053,1053,328,1167,1167,1167,328,1280,1280,328,328,328,328,328,328,328,328,328,328,328,33,1194,1194,1194,371,1292,371,371,371,371,371,371,371,371,371,371,33,1298,426,426,426,426,426,426,426,426,426,426,33,494,494,494,494,494,494,494,494,33,573,573,573,573,573,573,573,33,652,652,652,652,652,33,719,719,719,719,33,763,763,33,780,33,33,33,33,33,33,33,33,33,33,33,33,33,6,1408,1408,1408,1408,824,1457,1457,824,1533,824,824,824,824,824,824,824,824,263,1483,1483,853,853,853,853,853,853,853,853,853,263,905,905,905,905,905,905,905,263,989,989,989,989,989,989,263,1109,1109,1109,1109,263,1238,1238,1238,263,1319,263,263,263,263,263,263,263,263,263,263,263,38,1493,868,868,868,868,868,868,868,868,278,920,920,920,920,920,920,920,278,1004,1004,1004,1004,1004,278,1124,1124,1124,1124,278,1252,1252,278,1326,278,278,278,278,278,278,278,278,278,278,38,943,943,943,943,943,943,301,1027,1027,1027,1027,1027,301,1146,1146,1146,301,1268,1268,301,301,301,301,301,301,301,301,301,301,301,38,1058,1058,1058,1058,333,1172,1172,1172,333,1283,333,333,333,333,333,333,333,333,333,333,38,1199,1199,376,1294,376,376,376,376,376,376,376,376,376,376,38,431,431,431,431,431,431,431,431,431,38,499,499,499,499,499,499,499,499,38,578,578,578,578,578,578,38,657,657,657,657,657,38,724,724,724,38,767,767,38,38,38,38,38,38,38,38,38,38,38,38,38,6,1496,875,875,875,875,875,875,875,875,285,927,927,927,927,927,927,285,1011,1011,1011,1011,1011,285,1131,1131,1131,285,1257,1257,285,285,285,285,285,285,285,285,285,285,285,45,950,950,950,950,950,950,308,1034,1034,1034,1034,308,1153,1153,1153,308,1272,308,308,308,308,308,308,308,308,308,308,45,1065,1065,1065,1065,340,1178,1178,340,1286,340,340,340,340,340,340,340,340,340,340,45,1204,1204,383,383,383,383,383,383,383,383,383,383,45,438,438,438,438,438,438,438,438,438,45,506,506,506,506,506,506,506,45,585,585,585,585,585,585,45,664,664,664,664,45,731,731,731,45,771,45,45,45,45,45,45,45,45,45,45,45,45,45,6,958,958,958,958,958,316,1042,1042,1042,1042,316,1159,1159,316,1275,316,316,316,316,316,316,316,316,316,316,53,1073,1073,1073,348,1183,1183,348,348,348,348,348,348,348,348,348,348,53,1208,391,391,391,391,391,391,391,391,391,391,53,446,446,446,446,446,446,446,446,53,514,514,514,514,514,514,514,53,593,593,593,593,593,53,672,672,672,672,53,737,737,53,774,53,53,53,53,53,53,53,53,53,53,53,53,6,1081,1081,1081,358,1188,358,358,358,358,358,358,358,358,358,358,63,1212,401,401,401,401,401,401,401,401,401,63,456,456,456,456,456,456,456,456,63,524,524,524,524,524,524,63,603,603,603,603,603,63,681,681,681,63,743,743,63,63,63,63,63,63,63,63,63,63,63,63,63,6,412,412,412,412,412,412,412,412,412,74,467,467,467,467,467,467,467,74,535,535,535,535,535,535,74,614,614,614,614,74,689,689,689,74,748,74,74,74,74,74,74,74,74,74,74,74,74,6,479,479,479,479,479,479,479,86,547,547,547,547,547,86,624,624,624,624,86,696,696,86,752,86,86,86,86,86,86,86,86,86,86,86,86,6,560,560,560,560,560,100,634,634,634,100,703,703,100,100,100,100,100,100,100,100,100,100,100,100,6,643,643,643,115,709,115,115,115,115,115,115,115,115,115,115,115,115,6,714,131,131,131,131,131,131,131,131,131,131,131,6,148,148,148,148,148,148,148,148,148,148,6,167,167,167,167,167,167,167,167,6,187,187,187,187,187,187,187,6,204,204,204,204,204,6,218,218,218,218,6,229,229,6,237,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [1578,1578,1578,1578,1342,1585,1585,1342,1605,1342,1342,1342,1342,1342,1342,1342,784,1591,1591,1348,1348,1348,1348,1348,1348,1348,1348,784,1368,1368,1368,1368,1368,1368,784,1417,1417,1417,1417,1417,784,1500,1500,1500,784,1557,1557,784,784,784,784,784,784,784,784,784,784,242,1596,1353,1353,1353,1353,1353,1353,1353,789,1373,1373,1373,1373,1373,1373,789,1422,1422,1422,1422,789,1505,1505,1505,789,1562,789,789,789,789,789,789,789,789,789,242,1387,1387,1387,1387,1387,803,1436,1436,1436,1436,803,1518,1518,803,1569,803,803,803,803,803,803,803,803,803,242,1463,1463,1463,832,1536,1536,832,832,832,832,832,832,832,832,832,242,1549,884,884,884,884,884,884,884,884,884,242,968,968,968,968,968,968,968,242,1088,1088,1088,1088,1088,1088,242,1217,1217,1217,1217,242,1301,1301,1301,242,1333,242,242,242,242,242,242,242,242,242,242,242,30,1599,1357,1357,1357,1357,1357,1357,1357,793,1377,1377,1377,1377,1377,793,1426,1426,1426,1426,793,1509,1509,793,1565,793,793,793,793,793,793,793,793,793,246,1391,1391,1391,1391,1391,807,1440,1440,1440,807,1522,1522,807,807,807,807,807,807,807,807,807,246,1467,1467,1467,836,1540,836,836,836,836,836,836,836,836,836,246,1552,888,888,888,888,888,888,888,888,246,972,972,972,972,972,972,972,246,1092,1092,1092,1092,1092,246,1221,1221,1221,1221,246,1305,1305,246,1336,246,246,246,246,246,246,246,246,246,246,246,30,1400,1400,1400,1400,816,1449,1449,1449,816,1529,816,816,816,816,816,816,816,816,816,255,1476,1476,845,1545,845,845,845,845,845,845,845,845,255,897,897,897,897,897,897,897,897,255,981,981,981,981,981,981,255,1101,1101,1101,1101,1101,255,1230,1230,1230,255,1313,1313,255,255,255,255,255,255,255,255,255,255,255,30,1487,1487,860,860,860,860,860,860,860,860,860,270,912,912,912,912,912,912,912,270,996,996,996,996,996,996,270,1116,1116,1116,1116,270,1244,1244,1244,270,1322,270,270,270,270,270,270,270,270,270,270,270,30,935,935,935,935,935,935,935,293,1019,1019,1019,1019,1019,293,1138,1138,1138,1138,293,1261,1261,293,1329,293,293,293,293,293,293,293,293,293,293,30,1050,1050,1050,1050,1050,325,1164,1164,1164,325,1277,1277,325,325,325,325,325,325,325,325,325,325,325,30,1191,1191,1191,368,1290,368,368,368,368,368,368,368,368,368,368,30,1297,423,423,423,423,423,423,423,423,423,423,30,491,491,491,491,491,491,491,491,30,570,570,570,570,570,570,570,30,649,649,649,649,649,30,716,716,716,716,30,760,760,30,779,30,30,30,30,30,30,30,30,30,30,30,30,30,7,1361,1361,1361,1361,1361,1361,797,1381,1381,1381,1381,1381,797,1430,1430,1430,797,1513,1513,797,797,797,797,797,797,797,797,797,250,1395,1395,1395,1395,811,1444,1444,1444,811,1526,811,811,811,811,811,811,811,811,811,250,1471,1471,840,1543,840,840,840,840,840,840,840,840,250,892,892,892,892,892,892,892,892,250,976,976,976,976,976,976,250,1096,1096,1096,1096,1096,250,1225,1225,1225,250,1309,1309,250,250,250,250,250,250,250,250,250,250,250,34,1404,1404,1404,1404,820,1453,1453,820,1532,820,820,820,820,820,820,820,820,259,1480,1480,849,849,849,849,849,849,849,849,849,259,901,901,901,901,901,901,901,259,985,985,985,985,985,985,259,1105,1105,1105,1105,259,1234,1234,1234,259,1317,259,259,259,259,259,259,259,259,259,259,259,34,1491,864,864,864,864,864,864,864,864,274,916,916,916,916,916,916,916,274,1000,1000,1000,1000,1000,274,1120,1120,1120,1120,274,1248,1248,274,1325,274,274,274,274,274,274,274,274,274,274,34,939,939,939,939,939,939,297,1023,1023,1023,1023,1023,297,1142,1142,1142,297,1265,1265,297,297,297,297,297,297,297,297,297,297,297,34,1054,1054,1054,1054,329,1168,1168,1168,329,1281,329,329,329,329,329,329,329,329,329,329,34,1195,1195,372,1293,372,372,372,372,372,372,372,372,372,372,34,427,427,427,427,427,427,427,427,427,34,495,495,495,495,495,495,495,495,34,574,574,574,574,574,574,34,653,653,653,653,653,34,720,720,720,34,764,764,34,34,34,34,34,34,34,34,34,34,34,34,34,7,1409,1409,1409,825,1458,1458,825,825,825,825,825,825,825,825,825,264,1484,854,854,854,854,854,854,854,854,264,906,906,906,906,906,906,906,264,990,990,990,990,990,264,1110,1110,1110,1110,264,1239,1239,264,1320,264,264,264,264,264,264,264,264,264,264,39,1494,869,869,869,869,869,869,869,869,279,921,921,921,921,921,921,279,1005,1005,1005,1005,1005,279,1125,1125,1125,279,1253,1253,279,279,279,279,279,279,279,279,279,279,279,39,944,944,944,944,944,944,302,1028,1028,1028,1028,302,1147,1147,1147,302,1269,302,302,302,302,302,302,302,302,302,302,39,1059,1059,1059,1059,334,1173,1173,334,1284,334,334,334,334,334,334,334,334,334,334,39,1200,1200,377,377,377,377,377,377,377,377,377,377,39,432,432,432,432,432,432,432,432,432,39,500,500,500,500,500,500,500,39,579,579,579,579,579,579,39,658,658,658,658,39,725,725,725,39,768,39,39,39,39,39,39,39,39,39,39,39,39,39,7,876,876,876,876,876,876,876,286,928,928,928,928,928,928,286,1012,1012,1012,1012,286,1132,1132,1132,286,1258,286,286,286,286,286,286,286,286,286,286,46,951,951,951,951,951,309,1035,1035,1035,1035,309,1154,1154,309,1273,309,309,309,309,309,309,309,309,309,309,46,1066,1066,1066,341,1179,1179,341,341,341,341,341,341,341,341,341,341,46,1205,384,384,384,384,384,384,384,384,384,384,46,439,439,439,439,439,439,439,439,46,507,507,507,507,507,507,507,46,586,586,586,586,586,46,665,665,665,665,46,732,732,46,772,46,46,46,46,46,46,46,46,46,46,46,46,7,959,959,959,959,959,317,1043,1043,1043,317,1160,1160,317,317,317,317,317,317,317,317,317,317,54,1074,1074,1074,349,1184,349,349,349,349,349,349,349,349,349,349,54,1209,392,392,392,392,392,392,392,392,392,54,447,447,447,447,447,447,447,447,54,515,515,515,515,515,515,54,594,594,594,594,594,54,673,673,673,54,738,738,54,54,54,54,54,54,54,54,54,54,54,54,54,7,1082,1082,359,1189,359,359,359,359,359,359,359,359,359,64,402,402,402,402,402,402,402,402,402,64,457,457,457,457,457,457,457,64,525,525,525,525,525,525,64,604,604,604,604,64,682,682,682,64,744,64,64,64,64,64,64,64,64,64,64,64,64,7,413,413,413,413,413,413,413,413,75,468,468,468,468,468,468,468,75,536,536,536,536,536,75,615,615,615,615,75,690,690,75,749,75,75,75,75,75,75,75,75,75,75,75,75,7,480,480,480,480,480,480,87,548,548,548,548,548,87,625,625,625,87,697,697,87,87,87,87,87,87,87,87,87,87,87,87,7,561,561,561,561,101,635,635,635,101,704,101,101,101,101,101,101,101,101,101,101,101,101,7,644,644,116,710,116,116,116,116,116,116,116,116,116,116,116,7,132,132,132,132,132,132,132,132,132,132,132,7,149,149,149,149,149,149,149,149,149,7,168,168,168,168,168,168,168,168,7,188,188,188,188,188,188,7,205,205,205,205,205,7,219,219,219,7,230,230,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [1610,1610,1573,1573,1573,1573,1573,1573,1573,1338,1574,1574,1574,1574,1574,1338,1581,1581,1581,1581,1338,1601,1601,1338,1609,1338,1338,1338,1338,1338,1338,1338,1338,781,1575,1575,1575,1575,1575,1339,1582,1582,1582,1339,1602,1602,1339,1339,1339,1339,1339,1339,1339,1339,781,1588,1588,1588,1345,1606,1345,1345,1345,1345,1345,1345,1345,1345,781,1608,1365,1365,1365,1365,1365,1365,1365,781,1414,1414,1414,1414,1414,1414,781,1497,1497,1497,1497,781,1554,1554,1554,781,1571,781,781,781,781,781,781,781,781,781,781,240,1576,1576,1576,1576,1340,1583,1583,1583,1340,1603,1340,1340,1340,1340,1340,1340,1340,1340,782,1589,1589,1346,1607,1346,1346,1346,1346,1346,1346,1346,782,1366,1366,1366,1366,1366,1366,1366,782,1415,1415,1415,1415,1415,782,1498,1498,1498,1498,782,1555,1555,782,1572,782,782,782,782,782,782,782,782,782,240,1594,1594,1351,1351,1351,1351,1351,1351,1351,1351,787,1371,1371,1371,1371,1371,1371,787,1420,1420,1420,1420,1420,787,1503,1503,1503,787,1560,1560,787,787,787,787,787,787,787,787,787,787,240,1385,1385,1385,1385,1385,1385,801,1434,1434,1434,1434,801,1516,1516,1516,801,1567,801,801,801,801,801,801,801,801,801,240,1461,1461,1461,1461,830,1534,1534,830,1570,830,830,830,830,830,830,830,830,830,240,1547,1547,882,882,882,882,882,882,882,882,882,240,966,966,966,966,966,966,966,966,240,1086,1086,1086,1086,1086,1086,240,1215,1215,1215,1215,1215,240,1299,1299,1299,240,1331,1331,240,240,240,240,240,240,240,240,240,240,240,240,29,1577,1577,1577,1577,1341,1584,1584,1341,1604,1341,1341,1341,1341,1341,1341,1341,783,1590,1590,1347,1347,1347,1347,1347,1347,1347,1347,783,1367,1367,1367,1367,1367,1367,783,1416,1416,1416,1416,1416,783,1499,1499,1499,783,1556,1556,783,783,783,783,783,783,783,783,783,783,241,1595,1352,1352,1352,1352,1352,1352,1352,788,1372,1372,1372,1372,1372,1372,788,1421,1421,1421,1421,788,1504,1504,1504,788,1561,788,788,788,788,788,788,788,788,788,241,1386,1386,1386,1386,1386,802,1435,1435,1435,1435,802,1517,1517,802,1568,802,802,802,802,802,802,802,802,802,241,1462,1462,1462,831,1535,1535,831,831,831,831,831,831,831,831,831,241,1548,883,883,883,883,883,883,883,883,883,241,967,967,967,967,967,967,967,241,1087,1087,1087,1087,1087,1087,241,1216,1216,1216,1216,241,1300,1300,1300,241,1332,241,241,241,241,241,241,241,241,241,241,241,29,1598,1356,1356,1356,1356,1356,1356,1356,792,1376,1376,1376,1376,1376,792,1425,1425,1425,1425,792,1508,1508,792,1564,792,792,792,792,792,792,792,792,792,245,1390,1390,1390,1390,1390,806,1439,1439,1439,806,1521,1521,806,806,806,806,806,806,806,806,806,245,1466,1466,1466,835,1539,835,835,835,835,835,835,835,835,835,245,1551,887,887,887,887,887,887,887,887,245,971,971,971,971,971,971,971,245,1091,1091,1091,1091,1091,245,1220,1220,1220,1220,245,1304,1304,245,1335,245,245,245,245,245,245,245,245,245,245,245,29,1399,1399,1399,1399,815,1448,1448,1448,815,1528,815,815,815,815,815,815,815,815,815,254,1475,1475,844,1544,844,844,844,844,844,844,844,844,254,896,896,896,896,896,896,896,896,254,980,980,980,980,980,980,254,1100,1100,1100,1100,1100,254,1229,1229,1229,254,1312,1312,254,254,254,254,254,254,254,254,254,254,254,29,1486,1486,859,859,859,859,859,859,859,859,859,269,911,911,911,911,911,911,911,269,995,995,995,995,995,995,269,1115,1115,1115,1115,269,1243,1243,1243,269,1321,269,269,269,269,269,269,269,269,269,269,269,29,934,934,934,934,934,934,934,292,1018,1018,1018,1018,1018,292,1137,1137,1137,1137,292,1260,1260,292,1328,292,292,292,292,292,292,292,292,292,292,29,1049,1049,1049,1049,1049,324,1163,1163,1163,324,1276,1276,324,324,324,324,324,324,324,324,324,324,324,29,1190,1190,1190,367,1289,367,367,367,367,367,367,367,367,367,367,29,1296,422,422,422,422,422,422,422,422,422,422,29,490,490,490,490,490,490,490,490,29,569,569,569,569,569,569,569,29,648,648,648,648,648,29,715,715,715,715,29,759,759,29,778,29,29,29,29,29,29,29,29,29,29,29,29,29,8,1579,1579,1579,1343,1586,1586,1343,1343,1343,1343,1343,1343,1343,1343,785,1592,1349,1349,1349,1349,1349,1349,1349,785,1369,1369,1369,1369,1369,1369,785,1418,1418,1418,1418,785,1501,1501,1501,785,1558,785,785,785,785,785,785,785,785,785,243,1597,1354,1354,1354,1354,1354,1354,1354,790,1374,1374,1374,1374,1374,790,1423,1423,1423,1423,790,1506,1506,790,1563,790,790,790,790,790,790,790,790,790,243,1388,1388,1388,1388,1388,804,1437,1437,1437,804,1519,1519,804,804,804,804,804,804,804,804,804,243,1464,1464,1464,833,1537,833,833,833,833,833,833,833,833,833,243,1550,885,885,885,885,885,885,885,885,243,969,969,969,969,969,969,969,243,1089,1089,1089,1089,1089,243,1218,1218,1218,1218,243,1302,1302,243,1334,243,243,243,243,243,243,243,243,243,243,243,31,1358,1358,1358,1358,1358,1358,794,1378,1378,1378,1378,1378,794,1427,1427,1427,794,1510,1510,794,794,794,794,794,794,794,794,794,247,1392,1392,1392,1392,808,1441,1441,1441,808,1523,808,808,808,808,808,808,808,808,808,247,1468,1468,837,1541,837,837,837,837,837,837,837,837,247,889,889,889,889,889,889,889,889,247,973,973,973,973,973,973,247,1093,1093,1093,1093,1093,247,1222,1222,1222,247,1306,1306,247,247,247,247,247,247,247,247,247,247,247,31,1401,1401,1401,1401,817,1450,1450,817,1530,817,817,817,817,817,817,817,817,256,1477,1477,846,846,846,846,846,846,846,846,846,256,898,898,898,898,898,898,898,256,982,982,982,982,982,982,256,1102,1102,1102,1102,256,1231,1231,1231,256,1314,256,256,256,256,256,256,256,256,256,256,256,31,1488,861,861,861,861,861,861,861,861,271,913,913,913,913,913,913,913,271,997,997,997,997,997,271,1117,1117,1117,1117,271,1245,1245,271,1323,271,271,271,271,271,271,271,271,271,271,31,936,936,936,936,936,936,294,1020,1020,1020,1020,1020,294,1139,1139,1139,294,1262,1262,294,294,294,294,294,294,294,294,294,294,294,31,1051,1051,1051,1051,326,1165,1165,1165,326,1278,326,326,326,326,326,326,326,326,326,326,31,1192,1192,369,1291,369,369,369,369,369,369,369,369,369,369,31,424,424,424,424,424,424,424,424,424,31,492,492,492,492,492,492,492,492,31,571,571,571,571,571,571,31,650,650,650,650,650,31,717,717,717,31,761,761,31,31,31,31,31,31,31,31,31,31,31,31,31,8,1362,1362,1362,1362,1362,1362,798,1382,1382,1382,1382,798,1431,1431,1431,798,1514,798,798,798,798,798,798,798,798,798,251,1396,1396,1396,1396,812,1445,1445,812,1527,812,812,812,812,812,812,812,812,251,1472,1472,841,841,841,841,841,841,841,841,841,251,893,893,893,893,893,893,893,251,977,977,977,977,977,977,251,1097,1097,1097,1097,251,1226,1226,1226,251,1310,251,251,251,251,251,251,251,251,251,251,251,35,1405,1405,1405,821,1454,1454,821,821,821,821,821,821,821,821,821,260,1481,850,850,850,850,850,850,850,850,260,902,902,902,902,902,902,902,260,986,986,986,986,986,260,1106,1106,1106,1106,260,1235,1235,260,1318,260,260,260,260,260,260,260,260,260,260,35,1492,865,865,865,865,865,865,865,865,275,917,917,917,917,917,917,275,1001,1001,1001,1001,1001,275,1121,1121,1121,275,1249,1249,275,275,275,275,275,275,275,275,275,275,275,35,940,940,940,940,940,940,298,1024,1024,1024,1024,298,1143,1143,1143,298,1266,298,298,298,298,298,298,298,298,298,298,35,1055,1055,1055,1055,330,1169,1169,330,1282,330,330,330,330,330,330,330,330,330,330,35,1196,1196,373,373,373,373,373,373,373,373,373,373,35,428,428,428,428,428,428,428,428,428,35,496,496,496,496,496,496,496,35,575,575,575,575,575,575,35,654,654,654,654,35,721,721,721,35,765,35,35,35,35,35,35,35,35,35,35,35,35,35,8,1410,1410,1410,826,1459,826,826,826,826,826,826,826,826,265,1485,855,855,855,855,855,855,855,855,265,907,907,907,907,907,907,265,991,991,991,991,991,265,1111,1111,1111,265,1240,1240,265,265,265,265,265,265,265,265,265,265,265,40,870,870,870,870,870,870,870,280,922,922,922,922,922,922,280,1006,1006,1006,1006,280,1126,1126,1126,280,1254,280,280,280,280,280,280,280,280,280,280,40,945,945,945,945,945,303,1029,1029,1029,1029,303,1148,1148,303,1270,303,303,303,303,303,303,303,303,303,303,40,1060,1060,1060,335,1174,1174,335,335,335,335,335,335,335,335,335,335,40,1201,378,378,378,378,378,378,378,378,378,378,40,433,433,433,433,433,433,433,433,40,501,501,501,501,501,501,501,40,580,580,580,580,580,40,659,659,659,659,40,726,726,40,769,40,40,40,40,40,40,40,40,40,40,40,40,8,877,877,877,877,877,877,877,287,929,929,929,929,929,287,1013,1013,1013,1013,287,1133,1133,287,1259,287,287,287,287,287,287,287,287,287,287,47,952,952,952,952,952,310,1036,1036,1036,310,1155,1155,310,310,310,310,310,310,310,310,310,310,47,1067,1067,1067,342,1180,342,342,342,342,342,342,342,342,342,342,47,1206,385,385,385,385,385,385,385,385,385,47,440,440,440,440,440,440,440,440,47,508,508,508,508,508,508,47,587,587,587,587,587,47,666,666,666,47,733,733,47,47,47,47,47,47,47,47,47,47,47,47,47,8,960,960,960,960,318,1044,1044,1044,318,1161,318,318,318,318,318,318,318,318,318,318,55,1075,1075,350,1185,350,350,350,350,350,350,350,350,350,55,393,393,393,393,393,393,393,393,393,55,448,448,448,448,448,448,448,55,516,516,516,516,516,516,55,595,595,595,595,55,674,674,674,55,739,55,55,55,55,55,55,55,55,55,55,55,55,8,1083,1083,360,360,360,360,360,360,360,360,360,360,65,403,403,403,403,403,403,403,403,65,458,458,458,458,458,458,458,65,526,526,526,526,526,65,605,605,605,605,65,683,683,65,745,65,65,65,65,65,65,65,65,65,65,65,65,8,414,414,414,414,414,414,414,414,76,469,469,469,469,469,469,76,537,537,537,537,537,76,616,616,616,76,691,691,76,76,76,76,76,76,76,76,76,76,76,76,8,481,481,481,481,481,481,88,549,549,549,549,88,626,626,626,88,698,88,88,88,88,88,88,88,88,88,88,88,88,8,562,562,562,562,102,636,636,102,705,102,102,102,102,102,102,102,102,102,102,102,8,645,645,117,117,117,117,117,117,117,117,117,117,117,117,8,133,133,133,133,133,133,133,133,133,133,8,150,150,150,150,150,150,150,150,150,8,169,169,169,169,169,169,169,8,189,189,189,189,189,189,8,206,206,206,206,8,220,220,220,8,231,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [1580,1580,1580,1344,1587,1344,1344,1344,1344,1344,1344,1344,786,1593,1350,1350,1350,1350,1350,1350,1350,786,1370,1370,1370,1370,1370,786,1419,1419,1419,1419,786,1502,1502,786,1559,786,786,786,786,786,786,786,786,786,244,1355,1355,1355,1355,1355,1355,791,1375,1375,1375,1375,1375,791,1424,1424,1424,791,1507,1507,791,791,791,791,791,791,791,791,791,244,1389,1389,1389,1389,805,1438,1438,1438,805,1520,805,805,805,805,805,805,805,805,805,244,1465,1465,834,1538,834,834,834,834,834,834,834,834,244,886,886,886,886,886,886,886,886,244,970,970,970,970,970,970,244,1090,1090,1090,1090,1090,244,1219,1219,1219,244,1303,1303,244,244,244,244,244,244,244,244,244,244,244,32,1359,1359,1359,1359,1359,1359,795,1379,1379,1379,1379,795,1428,1428,1428,795,1511,795,795,795,795,795,795,795,795,795,248,1393,1393,1393,1393,809,1442,1442,809,1524,809,809,809,809,809,809,809,809,248,1469,1469,838,838,838,838,838,838,838,838,838,248,890,890,890,890,890,890,890,248,974,974,974,974,974,974,248,1094,1094,1094,1094,248,1223,1223,1223,248,1307,248,248,248,248,248,248,248,248,248,248,248,32,1402,1402,1402,818,1451,1451,818,818,818,818,818,818,818,818,818,257,1478,847,847,847,847,847,847,847,847,257,899,899,899,899,899,899,899,257,983,983,983,983,983,257,1103,1103,1103,1103,257,1232,1232,257,1315,257,257,257,257,257,257,257,257,257,257,32,1489,862,862,862,862,862,862,862,862,272,914,914,914,914,914,914,272,998,998,998,998,998,272,1118,1118,1118,272,1246,1246,272,272,272,272,272,272,272,272,272,272,272,32,937,937,937,937,937,937,295,1021,1021,1021,1021,295,1140,1140,1140,295,1263,295,295,295,295,295,295,295,295,295,295,32,1052,1052,1052,1052,327,1166,1166,327,1279,327,327,327,327,327,327,327,327,327,327,32,1193,1193,370,370,370,370,370,370,370,370,370,370,32,425,425,425,425,425,425,425,425,425,32,493,493,493,493,493,493,493,32,572,572,572,572,572,572,32,651,651,651,651,32,718,718,718,32,762,32,32,32,32,32,32,32,32,32,32,32,32,32,9,1363,1363,1363,1363,1363,799,1383,1383,1383,1383,799,1432,1432,799,1515,799,799,799,799,799,799,799,799,252,1397,1397,1397,813,1446,1446,813,813,813,813,813,813,813,813,813,252,1473,842,842,842,842,842,842,842,842,252,894,894,894,894,894,894,894,252,978,978,978,978,978,252,1098,1098,1098,1098,252,1227,1227,252,1311,252,252,252,252,252,252,252,252,252,252,36,1406,1406,1406,822,1455,822,822,822,822,822,822,822,822,261,1482,851,851,851,851,851,851,851,851,261,903,903,903,903,903,903,261,987,987,987,987,987,261,1107,1107,1107,261,1236,1236,261,261,261,261,261,261,261,261,261,261,261,36,866,866,866,866,866,866,866,276,918,918,918,918,918,918,276,1002,1002,1002,1002,276,1122,1122,1122,276,1250,276,276,276,276,276,276,276,276,276,276,36,941,941,941,941,941,299,1025,1025,1025,1025,299,1144,1144,299,1267,299,299,299,299,299,299,299,299,299,299,36,1056,1056,1056,331,1170,1170,331,331,331,331,331,331,331,331,331,331,36,1197,374,374,374,374,374,374,374,374,374,374,36,429,429,429,429,429,429,429,429,36,497,497,497,497,497,497,497,36,576,576,576,576,576,36,655,655,655,655,36,722,722,36,766,36,36,36,36,36,36,36,36,36,36,36,36,9,1411,1411,827,1460,827,827,827,827,827,827,827,827,266,856,856,856,856,856,856,856,266,908,908,908,908,908,908,266,992,992,992,992,266,1112,1112,1112,266,1241,266,266,266,266,266,266,266,266,266,266,41,871,871,871,871,871,871,871,281,923,923,923,923,923,281,1007,1007,1007,1007,281,1127,1127,281,1255,281,281,281,281,281,281,281,281,281,281,41,946,946,946,946,946,304,1030,1030,1030,304,1149,1149,304,304,304,304,304,304,304,304,304,304,41,1061,1061,1061,336,1175,336,336,336,336,336,336,336,336,336,336,41,1202,379,379,379,379,379,379,379,379,379,41,434,434,434,434,434,434,434,434,41,502,502,502,502,502,502,41,581,581,581,581,581,41,660,660,660,41,727,727,41,41,41,41,41,41,41,41,41,41,41,41,41,9,878,878,878,878,878,878,288,930,930,930,930,930,288,1014,1014,1014,288,1134,1134,288,288,288,288,288,288,288,288,288,288,48,953,953,953,953,311,1037,1037,1037,311,1156,311,311,311,311,311,311,311,311,311,311,48,1068,1068,343,1181,343,343,343,343,343,343,343,343,343,48,386,386,386,386,386,386,386,386,386,48,441,441,441,441,441,441,441,48,509,509,509,509,509,509,48,588,588,588,588,48,667,667,667,48,734,48,48,48,48,48,48,48,48,48,48,48,48,9,961,961,961,961,319,1045,1045,319,1162,319,319,319,319,319,319,319,319,319,56,1076,1076,351,351,351,351,351,351,351,351,351,351,56,394,394,394,394,394,394,394,394,56,449,449,449,449,449,449,449,56,517,517,517,517,517,56,596,596,596,596,56,675,675,56,740,56,56,56,56,56,56,56,56,56,56,56,56,9,1084,361,361,361,361,361,361,361,361,361,66,404,404,404,404,404,404,404,404,66,459,459,459,459,459,459,66,527,527,527,527,527,66,606,606,606,66,684,684,66,66,66,66,66,66,66,66,66,66,66,66,9,415,415,415,415,415,415,415,77,470,470,470,470,470,470,77,538,538,538,538,77,617,617,617,77,692,77,77,77,77,77,77,77,77,77,77,77,77,9,482,482,482,482,482,89,550,550,550,550,89,627,627,89,699,89,89,89,89,89,89,89,89,89,89,89,9,563,563,563,103,637,637,103,103,103,103,103,103,103,103,103,103,103,103,9,646,118,118,118,118,118,118,118,118,118,118,118,9,134,134,134,134,134,134,134,134,134,134,9,151,151,151,151,151,151,151,151,9,170,170,170,170,170,170,170,9,190,190,190,190,190,9,207,207,207,207,9,221,221,9,232,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [1364,1364,1364,1364,1364,800,1384,1384,1384,800,1433,1433,800,800,800,800,800,800,800,800,800,253,1398,1398,1398,814,1447,814,814,814,814,814,814,814,814,253,1474,843,843,843,843,843,843,843,843,253,895,895,895,895,895,895,253,979,979,979,979,979,253,1099,1099,1099,253,1228,1228,253,253,253,253,253,253,253,253,253,253,253,37,1407,1407,823,1456,823,823,823,823,823,823,823,823,262,852,852,852,852,852,852,852,262,904,904,904,904,904,904,262,988,988,988,988,262,1108,1108,1108,262,1237,262,262,262,262,262,262,262,262,262,262,37,867,867,867,867,867,867,867,277,919,919,919,919,919,277,1003,1003,1003,1003,277,1123,1123,277,1251,277,277,277,277,277,277,277,277,277,277,37,942,942,942,942,942,300,1026,1026,1026,300,1145,1145,300,300,300,300,300,300,300,300,300,300,37,1057,1057,1057,332,1171,332,332,332,332,332,332,332,332,332,332,37,1198,375,375,375,375,375,375,375,375,375,37,430,430,430,430,430,430,430,430,37,498,498,498,498,498,498,37,577,577,577,577,577,37,656,656,656,37,723,723,37,37,37,37,37,37,37,37,37,37,37,37,37,10,1412,1412,828,828,828,828,828,828,828,828,267,857,857,857,857,857,857,857,267,909,909,909,909,909,267,993,993,993,993,267,1113,1113,267,1242,267,267,267,267,267,267,267,267,267,267,42,872,872,872,872,872,872,282,924,924,924,924,924,282,1008,1008,1008,282,1128,1128,282,282,282,282,282,282,282,282,282,282,42,947,947,947,947,305,1031,1031,1031,305,1150,305,305,305,305,305,305,305,305,305,305,42,1062,1062,337,1176,337,337,337,337,337,337,337,337,337,42,380,380,380,380,380,380,380,380,380,42,435,435,435,435,435,435,435,42,503,503,503,503,503,503,42,582,582,582,582,42,661,661,661,42,728,42,42,42,42,42,42,42,42,42,42,42,42,10,879,879,879,879,879,879,289,931,931,931,931,289,1015,1015,1015,289,1135,289,289,289,289,289,289,289,289,289,289,49,954,954,954,954,312,1038,1038,312,1157,312,312,312,312,312,312,312,312,312,49,1069,1069,344,344,344,344,344,344,344,344,344,344,49,387,387,387,387,387,387,387,387,49,442,442,442,442,442,442,442,49,510,510,510,510,510,49,589,589,589,589,49,668,668,49,735,49,49,49,49,49,49,49,49,49,49,49,49,10,962,962,962,320,1046,1046,320,320,320,320,320,320,320,320,320,320,57,1077,352,352,352,352,352,352,352,352,352,57,395,395,395,395,395,395,395,395,57,450,450,450,450,450,450,57,518,518,518,518,518,57,597,597,597,57,676,676,57,57,57,57,57,57,57,57,57,57,57,57,10,1085,362,362,362,362,362,362,362,362,362,67,405,405,405,405,405,405,405,67,460,460,460,460,460,460,67,528,528,528,528,67,607,607,607,67,685,67,67,67,67,67,67,67,67,67,67,67,67,10,416,416,416,416,416,416,416,78,471,471,471,471,471,78,539,539,539,539,78,618,618,78,693,78,78,78,78,78,78,78,78,78,78,78,10,483,483,483,483,483,90,551,551,551,90,628,628,90,90,90,90,90,90,90,90,90,90,90,90,10,564,564,564,104,638,104,104,104,104,104,104,104,104,104,104,104,10,647,119,119,119,119,119,119,119,119,119,119,119,10,135,135,135,135,135,135,135,135,135,10,152,152,152,152,152,152,152,152,10,171,171,171,171,171,171,10,191,191,191,191,191,10,208,208,208,10,222,222,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [1413,829,829,829,829,829,829,829,829,268,858,858,858,858,858,858,268,910,910,910,910,910,268,994,994,994,268,1114,1114,268,268,268,268,268,268,268,268,268,268,43,873,873,873,873,873,873,283,925,925,925,925,283,1009,1009,1009,283,1129,283,283,283,283,283,283,283,283,283,283,43,948,948,948,948,306,1032,1032,306,1151,306,306,306,306,306,306,306,306,306,43,1063,1063,338,338,338,338,338,338,338,338,338,338,43,381,381,381,381,381,381,381,381,43,436,436,436,436,436,436,436,43,504,504,504,504,504,43,583,583,583,583,43,662,662,43,729,43,43,43,43,43,43,43,43,43,43,43,43,11,880,880,880,880,880,290,932,932,932,932,290,1016,1016,290,1136,290,290,290,290,290,290,290,290,290,50,955,955,955,313,1039,1039,313,313,313,313,313,313,313,313,313,313,50,1070,345,345,345,345,345,345,345,345,345,50,388,388,388,388,388,388,388,388,50,443,443,443,443,443,443,50,511,511,511,511,511,50,590,590,590,50,669,669,50,50,50,50,50,50,50,50,50,50,50,50,11,963,963,963,321,1047,321,321,321,321,321,321,321,321,321,58,1078,353,353,353,353,353,353,353,353,353,58,396,396,396,396,396,396,396,58,451,451,451,451,451,451,58,519,519,519,519,58,598,598,598,58,677,58,58,58,58,58,58,58,58,58,58,58,58,11,363,363,363,363,363,363,363,363,68,406,406,406,406,406,406,406,68,461,461,461,461,461,68,529,529,529,529,68,608,608,68,686,68,68,68,68,68,68,68,68,68,68,68,11,417,417,417,417,417,417,79,472,472,472,472,472,79,540,540,540,79,619,619,79,79,79,79,79,79,79,79,79,79,79,79,11,484,484,484,484,91,552,552,552,91,629,91,91,91,91,91,91,91,91,91,91,91,11,565,565,105,639,105,105,105,105,105,105,105,105,105,105,105,11,120,120,120,120,120,120,120,120,120,120,11,136,136,136,136,136,136,136,136,136,11,153,153,153,153,153,153,153,11,172,172,172,172,172,172,11,192,192,192,192,11,209,209,209,11,223,11,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [881,881,881,881,881,291,933,933,933,291,1017,1017,291,291,291,291,291,291,291,291,291,291,51,956,956,956,314,1040,314,314,314,314,314,314,314,314,314,51,1071,346,346,346,346,346,346,346,346,346,51,389,389,389,389,389,389,389,51,444,444,444,444,444,444,51,512,512,512,512,51,591,591,591,51,670,51,51,51,51,51,51,51,51,51,51,51,51,12,964,964,322,1048,322,322,322,322,322,322,322,322,322,59,354,354,354,354,354,354,354,354,59,397,397,397,397,397,397,397,59,452,452,452,452,452,59,520,520,520,520,59,599,599,59,678,59,59,59,59,59,59,59,59,59,59,59,12,364,364,364,364,364,364,364,364,69,407,407,407,407,407,407,69,462,462,462,462,462,69,530,530,530,69,609,609,69,69,69,69,69,69,69,69,69,69,69,69,12,418,418,418,418,418,418,80,473,473,473,473,80,541,541,541,80,620,80,80,80,80,80,80,80,80,80,80,80,12,485,485,485,485,92,553,553,92,630,92,92,92,92,92,92,92,92,92,92,92,12,566,566,106,106,106,106,106,106,106,106,106,106,106,12,121,121,121,121,121,121,121,121,121,121,12,137,137,137,137,137,137,137,137,12,154,154,154,154,154,154,154,12,173,173,173,173,173,12,193,193,193,193,12,210,210,12,224,12,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [965,965,323,323,323,323,323,323,323,323,323,60,355,355,355,355,355,355,355,355,60,398,398,398,398,398,398,60,453,453,453,453,453,60,521,521,521,60,600,600,60,60,60,60,60,60,60,60,60,60,60,60,13,365,365,365,365,365,365,365,70,408,408,408,408,408,408,70,463,463,463,463,70,531,531,531,70,610,70,70,70,70,70,70,70,70,70,70,70,13,419,419,419,419,419,81,474,474,474,474,81,542,542,81,621,81,81,81,81,81,81,81,81,81,81,81,13,486,486,486,93,554,554,93,93,93,93,93,93,93,93,93,93,93,13,567,107,107,107,107,107,107,107,107,107,107,107,13,122,122,122,122,122,122,122,122,122,13,138,138,138,138,138,138,138,138,13,155,155,155,155,155,155,13,174,174,174,174,174,13,194,194,194,13,211,211,13,13,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [366,366,366,366,366,366,366,71,409,409,409,409,409,71,464,464,464,464,71,532,532,71,611,71,71,71,71,71,71,71,71,71,71,71,14,420,420,420,420,420,82,475,475,475,82,543,543,82,82,82,82,82,82,82,82,82,82,82,14,487,487,487,94,555,94,94,94,94,94,94,94,94,94,94,94,14,568,108,108,108,108,108,108,108,108,108,108,14,123,123,123,123,123,123,123,123,123,14,139,139,139,139,139,139,139,14,156,156,156,156,156,156,14,175,175,175,175,14,195,195,195,14,212,14,14,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [421,421,421,421,83,476,476,476,83,544,83,83,83,83,83,83,83,83,83,83,83,15,488,488,95,556,95,95,95,95,95,95,95,95,95,95,15,109,109,109,109,109,109,109,109,109,109,15,124,124,124,124,124,124,124,124,15,140,140,140,140,140,140,140,15,157,157,157,157,157,15,176,176,176,176,15,196,196,15,213,15,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [489,489,96,96,96,96,96,96,96,96,96,96,96,16,110,110,110,110,110,110,110,110,110,16,125,125,125,125,125,125,125,125,16,141,141,141,141,141,141,16,158,158,158,158,158,16,177,177,177,16,197,197,16,16,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [111,111,111,111,111,111,111,111,111,17,126,126,126,126,126,126,126,17,142,142,142,142,142,142,17,159,159,159,159,17,178,178,178,17,198,17,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [127,127,127,127,127,127,127,18,143,143,143,143,143,18,160,160,160,160,18,179,179,18,199,18,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [144,144,144,144,144,19,161,161,161,19,180,180,19,19,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [162,162,162,20,181,20,20,20,20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [182,21,21,21,21,21,21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,23,23,23,23,0]
  | 26 => [24,24,24,24,24,24,24,24,0]
  | 27 => [25,25,25,25,25,25,0]
  | 28 => [26,26,26,26,26,0]
  | 29 => [27,27,27,0]
  | 30 => [28,28,0]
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
  | 46 => [0]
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
  | 90 => []
  | 91 => []
  | 92 => [0]
  | _ => []


end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 2).all (fun j=> if 2*b+j < gateCount then gateOK gateData coeffId (2*b+j) else true)


end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock776 : gateBlock 776=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock777 : gateBlock 777=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock778 : gateBlock 778=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock779 : gateBlock 779=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock780 : gateBlock 780=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock781 : gateBlock 781=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock782 : gateBlock 782=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock783 : gateBlock 783=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock784 : gateBlock 784=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock785 : gateBlock 785=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock786 : gateBlock 786=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock787 : gateBlock 787=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock788 : gateBlock 788=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock789 : gateBlock 789=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock790 : gateBlock 790=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock791 : gateBlock 791=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock792 : gateBlock 792=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock793 : gateBlock 793=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock794 : gateBlock 794=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock795 : gateBlock 795=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock796 : gateBlock 796=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock797 : gateBlock 797=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock798 : gateBlock 798=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock799 : gateBlock 799=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock800 : gateBlock 800=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock801 : gateBlock 801=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock802 : gateBlock 802=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock803 : gateBlock 803=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock804 : gateBlock 804=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock805 : gateBlock 805=true := by decide +kernel
end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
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

private theorem gateBlocks_12_25 (b : ℕ) (low : 12 ≤ b) (high : b < 25) : gateBlock b=true := by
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
  · exact gateBlock24

private theorem gateBlocks_0_25 (b : ℕ) (low : 0 ≤ b) (high : b < 25) : gateBlock b=true := by
  by_cases bound : b < 12
  · exact gateBlocks_0_12 b low bound
  · exact gateBlocks_12_25 b (by omega) high

private theorem gateBlocks_25_37 (b : ℕ) (low : 25 ≤ b) (high : b < 37) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_37_50 (b : ℕ) (low : 37 ≤ b) (high : b < 50) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_25_50 (b : ℕ) (low : 25 ≤ b) (high : b < 50) : gateBlock b=true := by
  by_cases bound : b < 37
  · exact gateBlocks_25_37 b low bound
  · exact gateBlocks_37_50 b (by omega) high

private theorem gateBlocks_0_50 (b : ℕ) (low : 0 ≤ b) (high : b < 50) : gateBlock b=true := by
  by_cases bound : b < 25
  · exact gateBlocks_0_25 b low bound
  · exact gateBlocks_25_50 b (by omega) high

private theorem gateBlocks_50_62 (b : ℕ) (low : 50 ≤ b) (high : b < 62) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_62_75 (b : ℕ) (low : 62 ≤ b) (high : b < 75) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_50_75 (b : ℕ) (low : 50 ≤ b) (high : b < 75) : gateBlock b=true := by
  by_cases bound : b < 62
  · exact gateBlocks_50_62 b low bound
  · exact gateBlocks_62_75 b (by omega) high

private theorem gateBlocks_75_87 (b : ℕ) (low : 75 ≤ b) (high : b < 87) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_87_100 (b : ℕ) (low : 87 ≤ b) (high : b < 100) : gateBlock b=true := by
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
  · exact gateBlock97
  · exact gateBlock98
  · exact gateBlock99

private theorem gateBlocks_75_100 (b : ℕ) (low : 75 ≤ b) (high : b < 100) : gateBlock b=true := by
  by_cases bound : b < 87
  · exact gateBlocks_75_87 b low bound
  · exact gateBlocks_87_100 b (by omega) high

private theorem gateBlocks_50_100 (b : ℕ) (low : 50 ≤ b) (high : b < 100) : gateBlock b=true := by
  by_cases bound : b < 75
  · exact gateBlocks_50_75 b low bound
  · exact gateBlocks_75_100 b (by omega) high

private theorem gateBlocks_0_100 (b : ℕ) (low : 0 ≤ b) (high : b < 100) : gateBlock b=true := by
  by_cases bound : b < 50
  · exact gateBlocks_0_50 b low bound
  · exact gateBlocks_50_100 b (by omega) high

private theorem gateBlocks_100_112 (b : ℕ) (low : 100 ≤ b) (high : b < 112) : gateBlock b=true := by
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
  · exact gateBlock111

private theorem gateBlocks_112_125 (b : ℕ) (low : 112 ≤ b) (high : b < 125) : gateBlock b=true := by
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
  · exact gateBlock123
  · exact gateBlock124

private theorem gateBlocks_100_125 (b : ℕ) (low : 100 ≤ b) (high : b < 125) : gateBlock b=true := by
  by_cases bound : b < 112
  · exact gateBlocks_100_112 b low bound
  · exact gateBlocks_112_125 b (by omega) high

private theorem gateBlocks_125_137 (b : ℕ) (low : 125 ≤ b) (high : b < 137) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_137_150 (b : ℕ) (low : 137 ≤ b) (high : b < 150) : gateBlock b=true := by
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
  · exact gateBlock147
  · exact gateBlock148
  · exact gateBlock149

private theorem gateBlocks_125_150 (b : ℕ) (low : 125 ≤ b) (high : b < 150) : gateBlock b=true := by
  by_cases bound : b < 137
  · exact gateBlocks_125_137 b low bound
  · exact gateBlocks_137_150 b (by omega) high

private theorem gateBlocks_100_150 (b : ℕ) (low : 100 ≤ b) (high : b < 150) : gateBlock b=true := by
  by_cases bound : b < 125
  · exact gateBlocks_100_125 b low bound
  · exact gateBlocks_125_150 b (by omega) high

private theorem gateBlocks_150_162 (b : ℕ) (low : 150 ≤ b) (high : b < 162) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_162_175 (b : ℕ) (low : 162 ≤ b) (high : b < 175) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_150_175 (b : ℕ) (low : 150 ≤ b) (high : b < 175) : gateBlock b=true := by
  by_cases bound : b < 162
  · exact gateBlocks_150_162 b low bound
  · exact gateBlocks_162_175 b (by omega) high

private theorem gateBlocks_175_188 (b : ℕ) (low : 175 ≤ b) (high : b < 188) : gateBlock b=true := by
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
  · exact gateBlock185
  · exact gateBlock186
  · exact gateBlock187

private theorem gateBlocks_188_201 (b : ℕ) (low : 188 ≤ b) (high : b < 201) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock188
  · exact gateBlock189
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

private theorem gateBlocks_175_201 (b : ℕ) (low : 175 ≤ b) (high : b < 201) : gateBlock b=true := by
  by_cases bound : b < 188
  · exact gateBlocks_175_188 b low bound
  · exact gateBlocks_188_201 b (by omega) high

private theorem gateBlocks_150_201 (b : ℕ) (low : 150 ≤ b) (high : b < 201) : gateBlock b=true := by
  by_cases bound : b < 175
  · exact gateBlocks_150_175 b low bound
  · exact gateBlocks_175_201 b (by omega) high

private theorem gateBlocks_100_201 (b : ℕ) (low : 100 ≤ b) (high : b < 201) : gateBlock b=true := by
  by_cases bound : b < 150
  · exact gateBlocks_100_150 b low bound
  · exact gateBlocks_150_201 b (by omega) high

private theorem gateBlocks_0_201 (b : ℕ) (low : 0 ≤ b) (high : b < 201) : gateBlock b=true := by
  by_cases bound : b < 100
  · exact gateBlocks_0_100 b low bound
  · exact gateBlocks_100_201 b (by omega) high

private theorem gateBlocks_201_213 (b : ℕ) (low : 201 ≤ b) (high : b < 213) : gateBlock b=true := by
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
  · exact gateBlock212

private theorem gateBlocks_213_226 (b : ℕ) (low : 213 ≤ b) (high : b < 226) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock223
  · exact gateBlock224
  · exact gateBlock225

private theorem gateBlocks_201_226 (b : ℕ) (low : 201 ≤ b) (high : b < 226) : gateBlock b=true := by
  by_cases bound : b < 213
  · exact gateBlocks_201_213 b low bound
  · exact gateBlocks_213_226 b (by omega) high

private theorem gateBlocks_226_238 (b : ℕ) (low : 226 ≤ b) (high : b < 238) : gateBlock b=true := by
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
  · exact gateBlock236
  · exact gateBlock237

private theorem gateBlocks_238_251 (b : ℕ) (low : 238 ≤ b) (high : b < 251) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock238
  · exact gateBlock239
  · exact gateBlock240
  · exact gateBlock241
  · exact gateBlock242
  · exact gateBlock243
  · exact gateBlock244
  · exact gateBlock245
  · exact gateBlock246
  · exact gateBlock247
  · exact gateBlock248
  · exact gateBlock249
  · exact gateBlock250

private theorem gateBlocks_226_251 (b : ℕ) (low : 226 ≤ b) (high : b < 251) : gateBlock b=true := by
  by_cases bound : b < 238
  · exact gateBlocks_226_238 b low bound
  · exact gateBlocks_238_251 b (by omega) high

private theorem gateBlocks_201_251 (b : ℕ) (low : 201 ≤ b) (high : b < 251) : gateBlock b=true := by
  by_cases bound : b < 226
  · exact gateBlocks_201_226 b low bound
  · exact gateBlocks_226_251 b (by omega) high

private theorem gateBlocks_251_263 (b : ℕ) (low : 251 ≤ b) (high : b < 263) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock251
  · exact gateBlock252
  · exact gateBlock253
  · exact gateBlock254
  · exact gateBlock255
  · exact gateBlock256
  · exact gateBlock257
  · exact gateBlock258
  · exact gateBlock259
  · exact gateBlock260
  · exact gateBlock261
  · exact gateBlock262

private theorem gateBlocks_263_276 (b : ℕ) (low : 263 ≤ b) (high : b < 276) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock263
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
  · exact gateBlock274
  · exact gateBlock275

private theorem gateBlocks_251_276 (b : ℕ) (low : 251 ≤ b) (high : b < 276) : gateBlock b=true := by
  by_cases bound : b < 263
  · exact gateBlocks_251_263 b low bound
  · exact gateBlocks_263_276 b (by omega) high

private theorem gateBlocks_276_289 (b : ℕ) (low : 276 ≤ b) (high : b < 289) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock276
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
  · exact gateBlock288

private theorem gateBlocks_289_302 (b : ℕ) (low : 289 ≤ b) (high : b < 302) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock289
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
  · exact gateBlock301

private theorem gateBlocks_276_302 (b : ℕ) (low : 276 ≤ b) (high : b < 302) : gateBlock b=true := by
  by_cases bound : b < 289
  · exact gateBlocks_276_289 b low bound
  · exact gateBlocks_289_302 b (by omega) high

private theorem gateBlocks_251_302 (b : ℕ) (low : 251 ≤ b) (high : b < 302) : gateBlock b=true := by
  by_cases bound : b < 276
  · exact gateBlocks_251_276 b low bound
  · exact gateBlocks_276_302 b (by omega) high

private theorem gateBlocks_201_302 (b : ℕ) (low : 201 ≤ b) (high : b < 302) : gateBlock b=true := by
  by_cases bound : b < 251
  · exact gateBlocks_201_251 b low bound
  · exact gateBlocks_251_302 b (by omega) high

private theorem gateBlocks_302_314 (b : ℕ) (low : 302 ≤ b) (high : b < 314) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock313

private theorem gateBlocks_314_327 (b : ℕ) (low : 314 ≤ b) (high : b < 327) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock324
  · exact gateBlock325
  · exact gateBlock326

private theorem gateBlocks_302_327 (b : ℕ) (low : 302 ≤ b) (high : b < 327) : gateBlock b=true := by
  by_cases bound : b < 314
  · exact gateBlocks_302_314 b low bound
  · exact gateBlocks_314_327 b (by omega) high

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

private theorem gateBlocks_339_352 (b : ℕ) (low : 339 ≤ b) (high : b < 352) : gateBlock b=true := by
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
  · exact gateBlock351

private theorem gateBlocks_327_352 (b : ℕ) (low : 327 ≤ b) (high : b < 352) : gateBlock b=true := by
  by_cases bound : b < 339
  · exact gateBlocks_327_339 b low bound
  · exact gateBlocks_339_352 b (by omega) high

private theorem gateBlocks_302_352 (b : ℕ) (low : 302 ≤ b) (high : b < 352) : gateBlock b=true := by
  by_cases bound : b < 327
  · exact gateBlocks_302_327 b low bound
  · exact gateBlocks_327_352 b (by omega) high

private theorem gateBlocks_352_364 (b : ℕ) (low : 352 ≤ b) (high : b < 364) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock363

private theorem gateBlocks_364_377 (b : ℕ) (low : 364 ≤ b) (high : b < 377) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock375
  · exact gateBlock376

private theorem gateBlocks_352_377 (b : ℕ) (low : 352 ≤ b) (high : b < 377) : gateBlock b=true := by
  by_cases bound : b < 364
  · exact gateBlocks_352_364 b low bound
  · exact gateBlocks_364_377 b (by omega) high

private theorem gateBlocks_377_390 (b : ℕ) (low : 377 ≤ b) (high : b < 390) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock388
  · exact gateBlock389

private theorem gateBlocks_390_403 (b : ℕ) (low : 390 ≤ b) (high : b < 403) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock400
  · exact gateBlock401
  · exact gateBlock402

private theorem gateBlocks_377_403 (b : ℕ) (low : 377 ≤ b) (high : b < 403) : gateBlock b=true := by
  by_cases bound : b < 390
  · exact gateBlocks_377_390 b low bound
  · exact gateBlocks_390_403 b (by omega) high

private theorem gateBlocks_352_403 (b : ℕ) (low : 352 ≤ b) (high : b < 403) : gateBlock b=true := by
  by_cases bound : b < 377
  · exact gateBlocks_352_377 b low bound
  · exact gateBlocks_377_403 b (by omega) high

private theorem gateBlocks_302_403 (b : ℕ) (low : 302 ≤ b) (high : b < 403) : gateBlock b=true := by
  by_cases bound : b < 352
  · exact gateBlocks_302_352 b low bound
  · exact gateBlocks_352_403 b (by omega) high

private theorem gateBlocks_201_403 (b : ℕ) (low : 201 ≤ b) (high : b < 403) : gateBlock b=true := by
  by_cases bound : b < 302
  · exact gateBlocks_201_302 b low bound
  · exact gateBlocks_302_403 b (by omega) high

private theorem gateBlocks_0_403 (b : ℕ) (low : 0 ≤ b) (high : b < 403) : gateBlock b=true := by
  by_cases bound : b < 201
  · exact gateBlocks_0_201 b low bound
  · exact gateBlocks_201_403 b (by omega) high

private theorem gateBlocks_403_415 (b : ℕ) (low : 403 ≤ b) (high : b < 415) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock403
  · exact gateBlock404
  · exact gateBlock405
  · exact gateBlock406
  · exact gateBlock407
  · exact gateBlock408
  · exact gateBlock409
  · exact gateBlock410
  · exact gateBlock411
  · exact gateBlock412
  · exact gateBlock413
  · exact gateBlock414

private theorem gateBlocks_415_428 (b : ℕ) (low : 415 ≤ b) (high : b < 428) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock415
  · exact gateBlock416
  · exact gateBlock417
  · exact gateBlock418
  · exact gateBlock419
  · exact gateBlock420
  · exact gateBlock421
  · exact gateBlock422
  · exact gateBlock423
  · exact gateBlock424
  · exact gateBlock425
  · exact gateBlock426
  · exact gateBlock427

private theorem gateBlocks_403_428 (b : ℕ) (low : 403 ≤ b) (high : b < 428) : gateBlock b=true := by
  by_cases bound : b < 415
  · exact gateBlocks_403_415 b low bound
  · exact gateBlocks_415_428 b (by omega) high

private theorem gateBlocks_428_440 (b : ℕ) (low : 428 ≤ b) (high : b < 440) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock428
  · exact gateBlock429
  · exact gateBlock430
  · exact gateBlock431
  · exact gateBlock432
  · exact gateBlock433
  · exact gateBlock434
  · exact gateBlock435
  · exact gateBlock436
  · exact gateBlock437
  · exact gateBlock438
  · exact gateBlock439

private theorem gateBlocks_440_453 (b : ℕ) (low : 440 ≤ b) (high : b < 453) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock440
  · exact gateBlock441
  · exact gateBlock442
  · exact gateBlock443
  · exact gateBlock444
  · exact gateBlock445
  · exact gateBlock446
  · exact gateBlock447
  · exact gateBlock448
  · exact gateBlock449
  · exact gateBlock450
  · exact gateBlock451
  · exact gateBlock452

private theorem gateBlocks_428_453 (b : ℕ) (low : 428 ≤ b) (high : b < 453) : gateBlock b=true := by
  by_cases bound : b < 440
  · exact gateBlocks_428_440 b low bound
  · exact gateBlocks_440_453 b (by omega) high

private theorem gateBlocks_403_453 (b : ℕ) (low : 403 ≤ b) (high : b < 453) : gateBlock b=true := by
  by_cases bound : b < 428
  · exact gateBlocks_403_428 b low bound
  · exact gateBlocks_428_453 b (by omega) high

private theorem gateBlocks_453_465 (b : ℕ) (low : 453 ≤ b) (high : b < 465) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock453
  · exact gateBlock454
  · exact gateBlock455
  · exact gateBlock456
  · exact gateBlock457
  · exact gateBlock458
  · exact gateBlock459
  · exact gateBlock460
  · exact gateBlock461
  · exact gateBlock462
  · exact gateBlock463
  · exact gateBlock464

private theorem gateBlocks_465_478 (b : ℕ) (low : 465 ≤ b) (high : b < 478) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock465
  · exact gateBlock466
  · exact gateBlock467
  · exact gateBlock468
  · exact gateBlock469
  · exact gateBlock470
  · exact gateBlock471
  · exact gateBlock472
  · exact gateBlock473
  · exact gateBlock474
  · exact gateBlock475
  · exact gateBlock476
  · exact gateBlock477

private theorem gateBlocks_453_478 (b : ℕ) (low : 453 ≤ b) (high : b < 478) : gateBlock b=true := by
  by_cases bound : b < 465
  · exact gateBlocks_453_465 b low bound
  · exact gateBlocks_465_478 b (by omega) high

private theorem gateBlocks_478_490 (b : ℕ) (low : 478 ≤ b) (high : b < 490) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock478
  · exact gateBlock479
  · exact gateBlock480
  · exact gateBlock481
  · exact gateBlock482
  · exact gateBlock483
  · exact gateBlock484
  · exact gateBlock485
  · exact gateBlock486
  · exact gateBlock487
  · exact gateBlock488
  · exact gateBlock489

private theorem gateBlocks_490_503 (b : ℕ) (low : 490 ≤ b) (high : b < 503) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock490
  · exact gateBlock491
  · exact gateBlock492
  · exact gateBlock493
  · exact gateBlock494
  · exact gateBlock495
  · exact gateBlock496
  · exact gateBlock497
  · exact gateBlock498
  · exact gateBlock499
  · exact gateBlock500
  · exact gateBlock501
  · exact gateBlock502

private theorem gateBlocks_478_503 (b : ℕ) (low : 478 ≤ b) (high : b < 503) : gateBlock b=true := by
  by_cases bound : b < 490
  · exact gateBlocks_478_490 b low bound
  · exact gateBlocks_490_503 b (by omega) high

private theorem gateBlocks_453_503 (b : ℕ) (low : 453 ≤ b) (high : b < 503) : gateBlock b=true := by
  by_cases bound : b < 478
  · exact gateBlocks_453_478 b low bound
  · exact gateBlocks_478_503 b (by omega) high

private theorem gateBlocks_403_503 (b : ℕ) (low : 403 ≤ b) (high : b < 503) : gateBlock b=true := by
  by_cases bound : b < 453
  · exact gateBlocks_403_453 b low bound
  · exact gateBlocks_453_503 b (by omega) high

private theorem gateBlocks_503_515 (b : ℕ) (low : 503 ≤ b) (high : b < 515) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock503
  · exact gateBlock504
  · exact gateBlock505
  · exact gateBlock506
  · exact gateBlock507
  · exact gateBlock508
  · exact gateBlock509
  · exact gateBlock510
  · exact gateBlock511
  · exact gateBlock512
  · exact gateBlock513
  · exact gateBlock514

private theorem gateBlocks_515_528 (b : ℕ) (low : 515 ≤ b) (high : b < 528) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock515
  · exact gateBlock516
  · exact gateBlock517
  · exact gateBlock518
  · exact gateBlock519
  · exact gateBlock520
  · exact gateBlock521
  · exact gateBlock522
  · exact gateBlock523
  · exact gateBlock524
  · exact gateBlock525
  · exact gateBlock526
  · exact gateBlock527

private theorem gateBlocks_503_528 (b : ℕ) (low : 503 ≤ b) (high : b < 528) : gateBlock b=true := by
  by_cases bound : b < 515
  · exact gateBlocks_503_515 b low bound
  · exact gateBlocks_515_528 b (by omega) high

private theorem gateBlocks_528_540 (b : ℕ) (low : 528 ≤ b) (high : b < 540) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock528
  · exact gateBlock529
  · exact gateBlock530
  · exact gateBlock531
  · exact gateBlock532
  · exact gateBlock533
  · exact gateBlock534
  · exact gateBlock535
  · exact gateBlock536
  · exact gateBlock537
  · exact gateBlock538
  · exact gateBlock539

private theorem gateBlocks_540_553 (b : ℕ) (low : 540 ≤ b) (high : b < 553) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock540
  · exact gateBlock541
  · exact gateBlock542
  · exact gateBlock543
  · exact gateBlock544
  · exact gateBlock545
  · exact gateBlock546
  · exact gateBlock547
  · exact gateBlock548
  · exact gateBlock549
  · exact gateBlock550
  · exact gateBlock551
  · exact gateBlock552

private theorem gateBlocks_528_553 (b : ℕ) (low : 528 ≤ b) (high : b < 553) : gateBlock b=true := by
  by_cases bound : b < 540
  · exact gateBlocks_528_540 b low bound
  · exact gateBlocks_540_553 b (by omega) high

private theorem gateBlocks_503_553 (b : ℕ) (low : 503 ≤ b) (high : b < 553) : gateBlock b=true := by
  by_cases bound : b < 528
  · exact gateBlocks_503_528 b low bound
  · exact gateBlocks_528_553 b (by omega) high

private theorem gateBlocks_553_565 (b : ℕ) (low : 553 ≤ b) (high : b < 565) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock553
  · exact gateBlock554
  · exact gateBlock555
  · exact gateBlock556
  · exact gateBlock557
  · exact gateBlock558
  · exact gateBlock559
  · exact gateBlock560
  · exact gateBlock561
  · exact gateBlock562
  · exact gateBlock563
  · exact gateBlock564

private theorem gateBlocks_565_578 (b : ℕ) (low : 565 ≤ b) (high : b < 578) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock565
  · exact gateBlock566
  · exact gateBlock567
  · exact gateBlock568
  · exact gateBlock569
  · exact gateBlock570
  · exact gateBlock571
  · exact gateBlock572
  · exact gateBlock573
  · exact gateBlock574
  · exact gateBlock575
  · exact gateBlock576
  · exact gateBlock577

private theorem gateBlocks_553_578 (b : ℕ) (low : 553 ≤ b) (high : b < 578) : gateBlock b=true := by
  by_cases bound : b < 565
  · exact gateBlocks_553_565 b low bound
  · exact gateBlocks_565_578 b (by omega) high

private theorem gateBlocks_578_591 (b : ℕ) (low : 578 ≤ b) (high : b < 591) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock578
  · exact gateBlock579
  · exact gateBlock580
  · exact gateBlock581
  · exact gateBlock582
  · exact gateBlock583
  · exact gateBlock584
  · exact gateBlock585
  · exact gateBlock586
  · exact gateBlock587
  · exact gateBlock588
  · exact gateBlock589
  · exact gateBlock590

private theorem gateBlocks_591_604 (b : ℕ) (low : 591 ≤ b) (high : b < 604) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock591
  · exact gateBlock592
  · exact gateBlock593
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

private theorem gateBlocks_578_604 (b : ℕ) (low : 578 ≤ b) (high : b < 604) : gateBlock b=true := by
  by_cases bound : b < 591
  · exact gateBlocks_578_591 b low bound
  · exact gateBlocks_591_604 b (by omega) high

private theorem gateBlocks_553_604 (b : ℕ) (low : 553 ≤ b) (high : b < 604) : gateBlock b=true := by
  by_cases bound : b < 578
  · exact gateBlocks_553_578 b low bound
  · exact gateBlocks_578_604 b (by omega) high

private theorem gateBlocks_503_604 (b : ℕ) (low : 503 ≤ b) (high : b < 604) : gateBlock b=true := by
  by_cases bound : b < 553
  · exact gateBlocks_503_553 b low bound
  · exact gateBlocks_553_604 b (by omega) high

private theorem gateBlocks_403_604 (b : ℕ) (low : 403 ≤ b) (high : b < 604) : gateBlock b=true := by
  by_cases bound : b < 503
  · exact gateBlocks_403_503 b low bound
  · exact gateBlocks_503_604 b (by omega) high

private theorem gateBlocks_604_616 (b : ℕ) (low : 604 ≤ b) (high : b < 616) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock604
  · exact gateBlock605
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

private theorem gateBlocks_616_629 (b : ℕ) (low : 616 ≤ b) (high : b < 629) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock616
  · exact gateBlock617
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

private theorem gateBlocks_604_629 (b : ℕ) (low : 604 ≤ b) (high : b < 629) : gateBlock b=true := by
  by_cases bound : b < 616
  · exact gateBlocks_604_616 b low bound
  · exact gateBlocks_616_629 b (by omega) high

private theorem gateBlocks_629_641 (b : ℕ) (low : 629 ≤ b) (high : b < 641) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock629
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

private theorem gateBlocks_641_654 (b : ℕ) (low : 641 ≤ b) (high : b < 654) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock641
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

private theorem gateBlocks_629_654 (b : ℕ) (low : 629 ≤ b) (high : b < 654) : gateBlock b=true := by
  by_cases bound : b < 641
  · exact gateBlocks_629_641 b low bound
  · exact gateBlocks_641_654 b (by omega) high

private theorem gateBlocks_604_654 (b : ℕ) (low : 604 ≤ b) (high : b < 654) : gateBlock b=true := by
  by_cases bound : b < 629
  · exact gateBlocks_604_629 b low bound
  · exact gateBlocks_629_654 b (by omega) high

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

private theorem gateBlocks_679_692 (b : ℕ) (low : 679 ≤ b) (high : b < 692) : gateBlock b=true := by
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
  · exact gateBlock691

private theorem gateBlocks_692_705 (b : ℕ) (low : 692 ≤ b) (high : b < 705) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock703
  · exact gateBlock704

private theorem gateBlocks_679_705 (b : ℕ) (low : 679 ≤ b) (high : b < 705) : gateBlock b=true := by
  by_cases bound : b < 692
  · exact gateBlocks_679_692 b low bound
  · exact gateBlocks_692_705 b (by omega) high

private theorem gateBlocks_654_705 (b : ℕ) (low : 654 ≤ b) (high : b < 705) : gateBlock b=true := by
  by_cases bound : b < 679
  · exact gateBlocks_654_679 b low bound
  · exact gateBlocks_679_705 b (by omega) high

private theorem gateBlocks_604_705 (b : ℕ) (low : 604 ≤ b) (high : b < 705) : gateBlock b=true := by
  by_cases bound : b < 654
  · exact gateBlocks_604_654 b low bound
  · exact gateBlocks_654_705 b (by omega) high

private theorem gateBlocks_705_717 (b : ℕ) (low : 705 ≤ b) (high : b < 717) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock715
  · exact gateBlock716

private theorem gateBlocks_717_730 (b : ℕ) (low : 717 ≤ b) (high : b < 730) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock727
  · exact gateBlock728
  · exact gateBlock729

private theorem gateBlocks_705_730 (b : ℕ) (low : 705 ≤ b) (high : b < 730) : gateBlock b=true := by
  by_cases bound : b < 717
  · exact gateBlocks_705_717 b low bound
  · exact gateBlocks_717_730 b (by omega) high

private theorem gateBlocks_730_742 (b : ℕ) (low : 730 ≤ b) (high : b < 742) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock730
  · exact gateBlock731
  · exact gateBlock732
  · exact gateBlock733
  · exact gateBlock734
  · exact gateBlock735
  · exact gateBlock736
  · exact gateBlock737
  · exact gateBlock738
  · exact gateBlock739
  · exact gateBlock740
  · exact gateBlock741

private theorem gateBlocks_742_755 (b : ℕ) (low : 742 ≤ b) (high : b < 755) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock742
  · exact gateBlock743
  · exact gateBlock744
  · exact gateBlock745
  · exact gateBlock746
  · exact gateBlock747
  · exact gateBlock748
  · exact gateBlock749
  · exact gateBlock750
  · exact gateBlock751
  · exact gateBlock752
  · exact gateBlock753
  · exact gateBlock754

private theorem gateBlocks_730_755 (b : ℕ) (low : 730 ≤ b) (high : b < 755) : gateBlock b=true := by
  by_cases bound : b < 742
  · exact gateBlocks_730_742 b low bound
  · exact gateBlocks_742_755 b (by omega) high

private theorem gateBlocks_705_755 (b : ℕ) (low : 705 ≤ b) (high : b < 755) : gateBlock b=true := by
  by_cases bound : b < 730
  · exact gateBlocks_705_730 b low bound
  · exact gateBlocks_730_755 b (by omega) high

private theorem gateBlocks_755_767 (b : ℕ) (low : 755 ≤ b) (high : b < 767) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock755
  · exact gateBlock756
  · exact gateBlock757
  · exact gateBlock758
  · exact gateBlock759
  · exact gateBlock760
  · exact gateBlock761
  · exact gateBlock762
  · exact gateBlock763
  · exact gateBlock764
  · exact gateBlock765
  · exact gateBlock766

private theorem gateBlocks_767_780 (b : ℕ) (low : 767 ≤ b) (high : b < 780) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock767
  · exact gateBlock768
  · exact gateBlock769
  · exact gateBlock770
  · exact gateBlock771
  · exact gateBlock772
  · exact gateBlock773
  · exact gateBlock774
  · exact gateBlock775
  · exact gateBlock776
  · exact gateBlock777
  · exact gateBlock778
  · exact gateBlock779

private theorem gateBlocks_755_780 (b : ℕ) (low : 755 ≤ b) (high : b < 780) : gateBlock b=true := by
  by_cases bound : b < 767
  · exact gateBlocks_755_767 b low bound
  · exact gateBlocks_767_780 b (by omega) high

private theorem gateBlocks_780_793 (b : ℕ) (low : 780 ≤ b) (high : b < 793) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock780
  · exact gateBlock781
  · exact gateBlock782
  · exact gateBlock783
  · exact gateBlock784
  · exact gateBlock785
  · exact gateBlock786
  · exact gateBlock787
  · exact gateBlock788
  · exact gateBlock789
  · exact gateBlock790
  · exact gateBlock791
  · exact gateBlock792

private theorem gateBlocks_793_806 (b : ℕ) (low : 793 ≤ b) (high : b < 806) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock793
  · exact gateBlock794
  · exact gateBlock795
  · exact gateBlock796
  · exact gateBlock797
  · exact gateBlock798
  · exact gateBlock799
  · exact gateBlock800
  · exact gateBlock801
  · exact gateBlock802
  · exact gateBlock803
  · exact gateBlock804
  · exact gateBlock805

private theorem gateBlocks_780_806 (b : ℕ) (low : 780 ≤ b) (high : b < 806) : gateBlock b=true := by
  by_cases bound : b < 793
  · exact gateBlocks_780_793 b low bound
  · exact gateBlocks_793_806 b (by omega) high

private theorem gateBlocks_755_806 (b : ℕ) (low : 755 ≤ b) (high : b < 806) : gateBlock b=true := by
  by_cases bound : b < 780
  · exact gateBlocks_755_780 b low bound
  · exact gateBlocks_780_806 b (by omega) high

private theorem gateBlocks_705_806 (b : ℕ) (low : 705 ≤ b) (high : b < 806) : gateBlock b=true := by
  by_cases bound : b < 755
  · exact gateBlocks_705_755 b low bound
  · exact gateBlocks_755_806 b (by omega) high

private theorem gateBlocks_604_806 (b : ℕ) (low : 604 ≤ b) (high : b < 806) : gateBlock b=true := by
  by_cases bound : b < 705
  · exact gateBlocks_604_705 b low bound
  · exact gateBlocks_705_806 b (by omega) high

private theorem gateBlocks_403_806 (b : ℕ) (low : 403 ≤ b) (high : b < 806) : gateBlock b=true := by
  by_cases bound : b < 604
  · exact gateBlocks_403_604 b low bound
  · exact gateBlocks_604_806 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 806) : gateBlock b=true := by
  by_cases bound : b < 403
  · exact gateBlocks_0_403 b low bound
  · exact gateBlocks_403_806 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 1611:=hi
  have group:=gateBlocks (i/2) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%2) (List.mem_range.mpr (by omega))
  rw [show 2*(i/2)+i%2=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 92 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 46 2 0 92

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 92 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 92 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=92) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 92 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 46 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
open ToroidalSide92Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 92)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=92 ∧ b*a/92 < width (gateData id).cap 0 0)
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
  (enum 45 b b (92-b)).map (b::·)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first91 : cover (initial 91) (origins 91) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first92 : cover (initial 92) (origins 92) = true := by decide +kernel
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

private theorem byFirst_35_47 (b : ℕ) (low : 35 ≤ b) (high : b < 47) : cover (initial b) (origins b) = true := by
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
  · exact first46

private theorem byFirst_24_47 (b : ℕ) (low : 24 ≤ b) (high : b < 47) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 35
  · exact byFirst_24_35 b low bound
  · exact byFirst_35_47 b (by omega) high

private theorem byFirst_2_47 (b : ℕ) (low : 2 ≤ b) (high : b < 47) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 24
  · exact byFirst_2_24 b low bound
  · exact byFirst_24_47 b (by omega) high

private theorem byFirst_47_58 (b : ℕ) (low : 47 ≤ b) (high : b < 58) : cover (initial b) (origins b) = true := by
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
  · exact first56
  · exact first57

private theorem byFirst_58_70 (b : ℕ) (low : 58 ≤ b) (high : b < 70) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first68
  · exact first69

private theorem byFirst_47_70 (b : ℕ) (low : 47 ≤ b) (high : b < 70) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 58
  · exact byFirst_47_58 b low bound
  · exact byFirst_58_70 b (by omega) high

private theorem byFirst_70_81 (b : ℕ) (low : 70 ≤ b) (high : b < 81) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first70
  · exact first71
  · exact first72
  · exact first73
  · exact first74
  · exact first75
  · exact first76
  · exact first77
  · exact first78
  · exact first79
  · exact first80

private theorem byFirst_81_93 (b : ℕ) (low : 81 ≤ b) (high : b < 93) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first91
  · exact first92

private theorem byFirst_70_93 (b : ℕ) (low : 70 ≤ b) (high : b < 93) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 81
  · exact byFirst_70_81 b low bound
  · exact byFirst_81_93 b (by omega) high

private theorem byFirst_47_93 (b : ℕ) (low : 47 ≤ b) (high : b < 93) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 70
  · exact byFirst_47_70 b low bound
  · exact byFirst_70_93 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 93) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 47
  · exact byFirst_2_47 b low bound
  · exact byFirst_47_93 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [92,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  unfold rootOK at h
  generalize s.reverse = w at h ⊢
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 92 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=92 ∧
      b*a/92 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide92Irreducible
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
namespace ToroidalSide92Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 92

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

end ToroidalSide92Strong
end

section
namespace ToroidalSide92Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 92 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [92,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[92,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [92,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide92Strong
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
namespace ToroidalSide92Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide92Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→92 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 92 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [92,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=92)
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
  change c.sum=92 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 92 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=92)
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

end ToroidalSide92Irreducible
end

section
namespace ToroidalSide92Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide92Strong
theorem shape92 (A : K→Finset K) (mass : (∑i,(A i).card)=92)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide92Irreducible
end
end ToroidalR8Vertical92

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical92.ToroidalSide92Irreducible.shape92
