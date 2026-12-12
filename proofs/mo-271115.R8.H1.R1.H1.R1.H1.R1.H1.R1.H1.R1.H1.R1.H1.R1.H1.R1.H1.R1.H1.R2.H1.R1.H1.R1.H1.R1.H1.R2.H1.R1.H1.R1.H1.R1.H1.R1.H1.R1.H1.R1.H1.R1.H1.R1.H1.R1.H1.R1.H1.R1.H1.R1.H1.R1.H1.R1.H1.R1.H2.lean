import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 100 by 100 board to meet the bounds for rows of size two to four.
Ordinary orders begin with two columns meeting in at most their mean overlap.
The table checks all later moves. The last four columns may hit triple rows.
All offsets satisfying the chosen cost bound lead to certified states.
Three columns of size ten always contain a pair admitting disjoint translates.
Indeed, otherwise each pair would enumerate all differences exactly once.
The sum of those differences is nonzero modulo 100, which rules out three.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical100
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
namespace ToroidalSide100Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (100*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 100+15 ∧ 3*(3*t+4*q) ≤ 100+8 ∧ 3*p+2*(3*t+4*q) ≤ 100+1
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

end ToroidalSide100Strong
end

section
namespace ToroidalSide100Irreducible
open ToroidalSide100Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  /-- Price indices follow one another in slice order, with no gaps. -/
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 1024 then 1 else if word < 1361129467683753853853498429727072845824 then 13 else 104

def width (word t q : ℕ) : ℕ :=
  if t < 13 ∧ t+13*q < spanCells word then (word >>> (10*(t+13*q)))%1024 else 0

def shape (r p t q : ℕ) : State :=
  let y:=100-r-2*p-3*t-4*q
  [100-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=100-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 100 ∧ (q=0 ∨ bound < 100*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 100*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 100*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((100*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(100*(e:ℤ)-a*x)+(b:ℤ)*(100*f-a*y)+(c:ℤ)*(100*g-a*p)+(d:ℤ)*(100*k-a*t)+(u:ℤ)*(100*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=100-(a+rest.sum)-2*p-3*t-4*q
  let x:=100-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 100 ∧ (q=0 ∨ bound < 100*u) := of_decide_eq_true ok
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
  have sc : 100*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((100*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 100*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 100*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [100-a,a,0,0,0]) : Wins (a::rest) [100,0,0,0,0] := by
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
  change Wins rest [100-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=100)
    (later : ∀ f : ℕ, f ≤ b*a/100 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [100,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 100-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 100*f ≤ b*a := by
    change score 4 b [100-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((100*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [100-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [100-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [100] [100,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,100,0,0,0] = true)

def cellsOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) : Bool :=
  (List.range (spanCells word)).all (fun l =>
    (List.range (width word (l%13) (l/13))).all (fun p => test p (l%13) (l/13)))

private theorem cellOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) (ok : cellsOK word test=true)
    (p t q : ℕ) (fits : p < width word t q) : test p t q=true := by
  have ht : t < 13 ∧ t+13*q < spanCells word := by
    by_contra h
    simp only [width,if_neg h] at fits
    omega
  have all:=List.all_eq_true.mp ok (t+13*q) (List.mem_range.mpr ht.2)
  have rem : (t+13*q)%13=t := by omega
  have div : (t+13*q)/13=q := by omega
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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (12*(p+((row.cap % (1 <<< (10*(t+13*q))))%1023))))%4096)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (12*(p+(((get i).cap % (1 <<< (10*(t+13*q))))%1023))))%4096)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide100Irreducible

end

section
namespace ToroidalSide100Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,2,1,0),(1,1,2,0),(1,1,0,0),(1,2,3,0),(1,1,1,10),(1,1,1,9),(1,1,1,11),(1,2,2,0),(1,1,1,13),(1,1,1,12),(1,1,1,5),(1,1,1,8),(1,2,0,0),(1,1,1,14),(1,1,1,6),(1,1,1,7),(1,1,1,15),(1,1,1,16),(1,1,1,4),(1,1,1,17),(1,2,1,10),(1,1,1,18),(1,2,1,13),(1,2,1,9),(1,2,1,11),(1,1,6,0),(1,2,1,12),(1,2,1,14),(1,2,3,10),(1,2,1,8),(1,1,1,19),(1,1,2,9),(1,2,1,7),(1,2,1,15),(1,2,3,11),(1,1,2,10),(1,2,1,6),(1,1,1,20),(1,2,3,9),(1,1,2,13),(1,1,2,11),(1,1,2,12),(1,1,2,8),(1,3,2,0),(1,2,1,5),(1,1,1,21),(1,2,2,11),(1,2,2,10),(1,2,1,16),(1,2,6,0),(1,2,2,12),(1,2,2,13),(1,1,1,22),(1,2,2,9),(1,2,3,12),(1,1,1,24),(1,2,2,14),(1,2,2,8),(1,1,2,14),(1,2,3,13),(1,1,1,23),(1,3,2,8),(1,2,2,6),(1,2,3,14),(1,1,1,25),(1,3,2,10),(1,1,7,0),(1,3,2,12),(1,1,2,6),(1,2,3,8),(1,1,2,7),(1,2,1,17),(1,2,1,4),(1,2,1,18),(1,1,1,29),(1,2,2,15),(1,3,2,6),(1,1,1,26),(1,3,2,16),(1,3,2,11),(1,1,2,5),(1,3,2,15),(1,3,2,14),(1,1,2,15),(1,3,2,13),(1,3,0,0),(2,3,0,0),(1,1,2,16),(1,2,2,16),(1,1,1,30),(1,3,2,17),(1,3,2,9),(1,2,3,16),(1,2,2,5),(1,3,3,9),(1,2,3,6),(1,3,2,5),(20,1,80,0),(100,1,400,0),(1,3,3,0),(1,2,3,15),(1,1,1,27),(1,3,3,12),(800,1000,1,0),(1,2,2,7),(1,1,5,0),(50,100,200,0),(400,500,1,0),(1,2,1,19),(1,1,1,28),(36,1,142,0),(200,300,1,0),(600,800,1,0),(1,2,3,17),(1,2,3,18),(1,1,0,10),(1,1,0,9),(1,3,2,18),(1,1,1,35),(1,1,1,31),(1,3,2,20),(1,1,1,38),(1,1,1,37),(1,3,2,19),(1,2,3,7),(1,3,3,7),(76,83,301,0),(20,1,90,0),(80,80,280,0),(59,29,226,0),(20,30,1,0),(100,140,1,0),(200,1,800,0),(400,600,1,0),(50,1,200,0),(300,400,1,0),(200,1,1000,0),(200,1,900,0),(800,1100,1,0),(1,2,1,20),(1,1,1,36),(1,3,3,6),(1,1,4,0),(100,200,400,0),(300,600,1200,0),(40,1,140,0),(51,46,197,0),(20,40,80,0),(80,100,1,0),(48,71,1,0),(27,63,110,0),(41,138,180,0),(500,700,1,0),(374,383,1245,0),(50,100,175,0),(500,500,1500,0),(900,1100,1,0),(82,1,320,0),(300,1,1200,0),(22,1,73,0),(150,200,1,0),(125,175,1,0),(4,1,22,0),(5525,5525,18785,56356),(50,75,1,0),(9632,9632,34228,95117),(11745,87,38628,110839),(1,2,2,18),(1,1,2,17),(1,1,1,34),(1,3,2,22),(1,3,3,15),(1,1,0,5),(1,1,0,4),(1,2,7,0),(300,500,0,0),(150,300,600,0),(96,117,359,0),(37,52,145,0),(29,51,98,0),(55,85,215,0),(98,121,1,0),(101,130,1,0),(65,86,216,0),(38,54,130,0),(27,49,108,0),(40,1,160,0),(50,50,175,0),(80,120,1,0),(26,44,109,0),(40,80,160,0),(18,1,62,0),(57,44,228,0),(34,58,119,0),(16,34,65,0),(40,60,1,0),(9,16,34,0),(37,74,146,0),(28,62,101,0),(19,1,70,0),(50,1,225,0),(157,200,628,0),(37,49,1,0),(126,152,454,0),(131,93,493,0),(162,280,561,0),(169,219,526,0),(69,149,331,0),(322,415,1059,0),(467,560,1420,0),(190,250,1,0),(187,286,649,0),(54,116,190,0),(44,1,152,0),(300,400,1100,0),(125,150,1,0),(432,518,1801,0),(100,150,425,0),(692,650,2248,0),(150,1,600,0),(68,1,368,0),(100,125,1,0),(1230,1068,3992,0),(200,250,1,0),(728,1100,2656,0),(400,800,1400,0),(466,300,1788,0),(134,1,756,0),(100,150,1,0),(700,900,1,0),(104,150,541,0),(25,1,125,0),(175,225,1,0),(75,100,1,0),(202,322,697,0),(69,17,230,0),(13,1,71,0),(67,67,219,0),(40,1,200,0),(2550,85,8670,26011),(4335,5440,14620,44371),(11560,14450,85,108121),(7225,10115,85,68086),(38,28,119,0),(69,68,205,0),(5780,5780,20230,61711),(250,350,1,0),(300,400,800,0),(100,1,350,0),(16082,22188,86,141471),(54,1,152,0),(20184,20184,70644,185485),(1444,76,5776,13453),(1672,3256,5808,14785),(600,900,1400,0),(20,25,1,0),(160,200,1,0),(1500,2100,3500,0),(1800,3000,3200,0),(1,1,1,33),(1,2,2,17),(1,1,1,42),(1,3,2,23),(1,3,3,14),(1,3,2,7),(1,2,3,5),(1,1,8,0),(22707,37845,135721,0),(2,3,10,0),(3,4,0,0),(1,2,5,0),(400,700,1,0),(36,72,146,0),(70,77,274,0),(50,100,225,0),(84,78,284,0),(49,77,183,0),(42,37,165,0),(29,40,109,0),(96,121,357,0),(98,127,362,0),(83,119,329,0),(115,163,432,0),(118,98,492,0),(138,209,527,0),(101,114,354,0),(40,59,139,0),(152,202,533,0),(170,252,592,0),(42,60,1,0),(50,75,175,0),(63,79,1,0),(60,75,1,0),(45,42,189,0),(30,51,129,0),(54,90,206,0),(36,1,122,0),(64,112,224,0),(69,129,311,0),(18,32,77,0),(57,57,193,0),(108,95,419,0),(34,51,126,0),(51,44,176,0),(89,122,356,0),(34,1,142,0),(37,73,148,0),(53,46,184,0),(108,152,422,0),(52,99,187,0),(66,116,234,0),(53,56,194,0),(38,58,172,0),(32,1,112,0),(57,56,228,0),(60,100,1,0),(117,194,375,0),(37,74,123,0),(54,40,193,0),(34,61,136,0),(57,67,203,0),(55,91,201,0),(25,55,90,0),(19,36,74,0),(20,40,70,0),(160,240,560,0),(27,38,93,0),(130,180,370,0),(60,60,180,0),(31,67,131,0),(174,278,678,0),(145,257,624,0),(224,317,890,0),(300,450,1100,0),(136,111,519,0),(175,238,618,0),(74,128,278,0),(76,108,260,0),(158,266,674,0),(169,188,557,0),(152,160,1,0),(272,272,952,0),(129,205,552,0),(86,1,346,0),(93,164,372,0),(286,293,1044,0),(178,318,674,0),(101,151,404,0),(56,80,1,0),(20,34,74,0),(240,343,655,0),(252,351,908,0),(458,496,1546,0),(107,96,439,0),(281,468,863,0),(144,200,501,0),(94,144,351,0),(202,260,1,0),(238,280,766,0),(488,588,1558,0),(55,90,180,0),(101,133,1,0),(87,216,411,0),(322,365,1009,0),(166,288,698,0),(140,200,1,0),(36,136,208,0),(146,166,1,0),(100,200,350,0),(102,176,1,0),(109,274,471,0),(42,1,218,0),(262,431,920,0),(287,387,1023,0),(476,764,1668,0),(250,200,1000,0),(300,500,1100,0),(56,126,219,0),(116,294,639,0),(522,772,1927,0),(287,202,1148,0),(93,148,328,0),(187,374,711,0),(202,378,682,0),(30,63,142,0),(574,737,2196,0),(242,426,842,0),(129,244,504,0),(126,195,453,0),(187,374,699,0),(522,847,1827,0),(424,549,1272,0),(265,428,958,0),(54,62,190,0),(343,508,1153,0),(112,276,508,0),(95,103,333,0),(174,249,609,0),(274,349,822,0),(635,624,1894,0),(132,248,480,0),(922,1072,2830,0),(87,156,348,0),(313,524,1039,0),(343,508,910,0),(700,900,2200,0),(617,880,1760,0),(31,81,143,0),(82,122,162,0),(68,102,236,0),(91,91,307,0),(40,59,1,0),(13,27,61,0),(47,65,188,0),(17,34,70,0),(65,106,236,0),(91,182,308,0),(75,90,1,0),(223,360,669,0),(246,344,846,0),(567,1034,1775,0),(207,393,671,0),(423,560,946,0),(334,497,996,0),(252,528,944,0),(95,124,278,0),(16,31,90,0),(11,21,66,0),(35,45,1,0),(70,85,165,0),(384,474,1796,0),(619,645,2948,0),(279,445,1178,0),(410,454,1706,0),(704,681,2463,0),(400,354,1615,0),(1343,1343,4374,0),(518,640,1808,0),(1111,1292,3739,0),(1229,1057,3994,0),(936,913,3183,0),(441,526,1453,0),(492,636,1564,0),(486,676,1620,0),(1100,1183,3517,0),(841,896,2598,0),(652,986,2073,0),(827,727,2986,0),(1029,1357,3394,0),(860,953,2656,0),(535,994,1765,0),(967,950,2884,0),(178,481,776,0),(813,879,2768,0),(572,749,1760,0),(2200,2900,6000,0),(600,900,1700,0),(431,661,1418,0),(913,1368,881,0),(2000,2600,4800,0),(895,1165,2280,0),(128,138,1,0),(203,215,888,0),(282,300,1169,0),(186,446,739,0),(220,192,871,0),(555,640,2225,0),(300,447,1151,0),(185,206,761,0),(131,225,618,0),(188,194,670,0),(541,577,2117,0),(225,203,748,0),(373,418,1360,0),(400,400,1625,0),(323,338,1322,0),(341,391,1457,0),(368,379,1394,0),(492,382,1766,0),(246,328,1084,0),(129,96,482,0),(91,136,364,0),(151,162,1035,0),(182,370,992,0),(25,1,175,0),(510,521,1953,0),(350,450,1275,0),(778,878,2756,0),(210,199,704,0),(258,270,1018,0),(424,460,1628,0),(969,969,3142,0),(146,177,542,0),(78,88,1,0),(405,482,1597,0),(546,632,2143,0),(341,441,1182,0),(755,955,2535,0),(360,314,1244,0),(473,557,1671,0),(492,392,1606,0),(472,531,1731,0),(602,641,1984,0),(346,365,1148,0),(176,200,728,0),(468,568,1995,0),(182,273,814,0),(514,655,1978,0),(332,426,1126,0),(613,895,2021,0),(354,293,1196,0),(446,462,1544,0),(260,290,1,0),(879,814,2842,0),(182,202,605,0),(182,206,790,0),(151,344,688,0),(100,1,450,0),(338,500,1433,0),(100,165,445,0),(265,384,967,0),(522,804,1889,0),(227,305,901,0),(241,167,904,0),(308,433,1105,0),(160,190,1,0),(623,686,1951,0),(769,809,2372,0),(114,214,380,0),(282,401,1026,0),(80,35,345,0),(210,240,1,0),(390,184,1294,0),(78,125,307,0),(742,782,2236,0),(110,140,1,0),(235,220,795,0),(61,127,232,0),(483,407,1559,0),(68,136,250,0),(33,51,1,0),(148,181,1,0),(1074,1220,2606,0),(464,600,1146,0),(500,800,1,0),(400,800,2400,0),(400,700,2500,0),(100,1,700,0),(100,200,700,0),(200,1,1200,0),(300,500,1600,0),(100,1,500,0),(317,382,1585,0),(183,242,915,0),(600,900,1,0),(551,860,2202,0),(317,365,1585,0),(532,550,2412,0),(329,479,1687,0),(464,544,1,0),(700,1000,2600,0),(366,375,1523,0),(564,516,2382,0),(617,917,2609,0),(498,782,2027,0),(649,749,2373,0),(1200,1600,4400,0),(394,737,1430,0),(434,742,1582,0),(498,626,1736,0),(1396,1531,4589,0),(1045,1037,3554,0),(468,585,1917,0),(1730,1694,5578,0),(416,466,1341,0),(485,865,2440,0),(200,1,1100,0),(266,184,1289,0),(600,1200,2900,0),(100,1,600,0),(245,448,1386,0),(84,152,484,0),(417,665,2085,0),(566,701,2730,0),(849,1367,4145,0),(300,548,1276,0),(300,326,1474,0),(498,606,2333,0),(266,425,1280,0),(583,883,2291,0),(166,1,588,0),(632,741,2396,0),(800,1200,2800,0),(1213,1317,4130,0),(640,812,2444,0),(1083,903,3813,0),(368,810,1568,0),(535,709,1929,0),(566,719,1981,0),(82,129,1,0),(451,482,1733,0),(1369,1693,4587,0),(516,566,1691,0),(166,236,1,0),(251,730,1312,0),(300,500,1400,0),(800,1200,3600,0),(400,600,1800,0),(766,746,3312,0),(90,155,445,0),(650,900,2500,0),(1500,2000,5400,0),(403,911,1682,0),(600,1000,2200,0),(244,356,1,0),(1196,1200,4024,0),(1530,1831,4442,0),(911,1069,2954,0),(501,475,1670,0),(566,663,1884,0),(786,840,2040,0),(1781,1881,5731,0),(538,720,1814,0),(416,416,1341,0),(385,434,1282,0),(719,1081,2199,0),(812,784,2408,0),(600,900,2700,0),(517,879,2416,0),(464,724,1990,0),(166,1,688,0),(298,441,1046,0),(983,1566,4125,0),(401,630,1719,0),(383,446,1573,0),(400,600,1700,0),(6889,83,41334,77606),(780,1212,2730,0),(466,283,1627,0),(932,738,3428,0),(913,1117,3230,0),(832,1066,2496,0),(883,1001,2815,0),(195,297,674,0),(88,136,1,0),(1200,1550,3600,0),(450,590,1380,0),(1363,1703,4313,0),(1133,1447,3485,0),(768,1250,2831,0),(500,750,2000,0),(549,818,2196,0),(334,214,1296,0),(898,627,3112,0),(300,400,1000,0),(902,1353,3250,0),(577,960,1946,0),(385,507,1334,0),(66,77,1,0),(900,1175,2125,0),(1217,1601,3655,0),(538,986,1758,0),(963,949,2861,0),(900,1200,3100,0),(459,622,1646,0),(1164,967,3673,0),(962,1091,3190,0),(216,384,1,0),(60,112,300,0),(29,1,183,0),(50,25,250,0),(71,109,350,0),(92,145,1,0),(62,127,360,0),(22,1,108,0),(52,65,310,0),(84,102,417,0),(49,65,228,0),(114,151,541,0),(49,29,281,0),(146,169,695,0),(75,114,372,0),(31,1,158,0),(40,51,1,0),(70,94,292,0),(37,57,151,0),(143,207,549,0),(96,203,327,0),(108,169,236,0),(65,87,230,0),(68,114,228,0),(369,362,1087,0),(325,331,1069,0),(61,90,201,0),(167,273,584,0),(95,164,348,0),(280,281,864,0),(308,340,938,0),(89,123,301,0),(25,35,83,0),(98,133,1,0),(104,177,457,0),(50,1,300,0),(28,21,158,0),(79,108,429,0),(56,119,271,0),(113,129,527,0),(155,232,696,0),(50,1,250,0),(52,60,266,0),(185,239,737,0),(41,93,179,0),(30,46,131,0),(155,186,583,0),(92,110,311,0),(78,106,322,0),(98,263,363,0),(106,151,363,0),(135,155,1,0),(315,285,1020,0),(143,171,1,0),(365,398,1121,0),(172,188,564,0),(315,351,1005,0),(317,323,1050,0),(51,46,167,0),(195,225,885,0),(97,143,427,0),(23,1,98,0),(56,54,242,0),(1764,84,10584,18481),(92,94,464,0),(170,235,775,0),(86,123,332,0),(250,325,675,0),(91,117,334,0),(73,22,249,0),(168,239,578,0),(171,231,614,0),(118,65,439,0),(271,314,853,0),(82,140,282,0),(93,121,1,0),(392,423,1184,0),(75,150,275,0),(25,55,85,0),(453,486,1373,0),(49,97,163,0),(125,168,480,0),(61,124,244,0),(58,74,228,0),(110,130,1,0),(37,18,177,0),(137,183,494,0),(252,263,766,0),(22,34,1,0),(146,147,488,0),(408,444,1260,0),(63,1,219,0),(125,120,445,0),(527,616,1590,0),(204,230,577,0),(88,89,260,0),(68,96,1,0),(215,235,765,0),(396,432,1198,0),(167,270,574,0),(27,52,1,0),(53,78,1,0),(134,121,353,0),(149,176,1,0),(206,250,464,0),(205,248,522,0),(72,100,182,0),(23,1,57,0),(756,1176,84,8065),(32,58,132,0),(40,1,240,0),(43,25,237,0),(114,108,587,0),(109,173,577,0),(28,54,138,0),(60,100,280,0),(142,228,624,0),(42,61,186,0),(37,60,185,0),(166,206,736,0),(204,247,800,0),(80,163,359,0),(87,134,368,0),(62,88,1,0),(155,206,570,0),(80,80,320,0),(141,183,556,0),(50,62,169,0),(54,78,200,0),(108,116,1,0),(15,20,1,0),(93,137,326,0),(136,112,488,0),(94,117,290,0),(5950,9605,25330,58906),(2890,85,11560,29581),(116,134,1,0),(270,290,780,0),(216,217,736,0),(79,93,239,0),(50,67,174,0),(89,123,276,0),(1615,3060,85,16066),(3910,5695,16320,39016),(1445,2125,5950,14281),(130,156,510,0),(72,88,242,0),(19,30,75,0),(1870,3315,85,18616),(2210,3315,8585,22186),(263,265,659,0),(68,86,216,0),(5355,7140,18530,53041),(158,282,662,0),(156,205,636,0),(40,1,180,0),(80,83,359,0),(1445,85,8670,14281),(97,148,370,0),(217,314,878,0),(114,171,476,0),(53,77,210,0),(1275,85,5780,12496),(2890,4335,15895,28561),(84,112,220,0),(224,282,742,0),(4080,4590,18955,39526),(12,14,1,0),(140,200,490,0),(215,284,706,0),(80,49,314,0),(111,139,456,0),(170,260,610,0),(3740,5610,15470,36721),(1105,85,5610,11731),(76,94,1,0),(213,239,577,0),(219,220,688,0),(35,59,144,0),(86,113,276,0),(7225,10115,85,67321),(8160,10880,29410,80071),(3400,4505,13430,33151),(3145,4590,13855,32896),(74,92,1,0),(272,286,838,0),(81,104,251,0),(10115,13005,85,94606),(8160,9520,30685,79816),(56,70,193,0),(84,117,350,0),(196,220,598,0),(8925,12155,28645,88231),(62,89,222,0),(111,150,442,0),(3485,5440,15470,34171),(88,96,1,0),(16,22,1,0),(130,162,332,0),(67,94,201,0),(28,20,136,0),(78,45,288,0),(51,76,179,0),(49,61,163,0),(36,68,134,0),(24,36,1,0),(269,363,845,0),(117,115,391,0),(210,205,640,0),(34,38,136,0),(78,95,245,0),(6630,8500,29070,65791),(6205,9180,24650,61201),(1360,85,5780,14281),(44,52,1,0),(222,262,502,0),(263,277,782,0),(7225,10115,85,68596),(1955,2210,9265,20911),(3485,5525,14875,36721),(189,227,461,0),(111,147,304,0),(121,160,406,0),(7565,9350,22865,73696),(28,37,83,0),(155,224,499,0),(8670,11560,85,82621),(10710,13515,35190,105571),(7735,8840,26520,79561),(56,74,1,0),(204,252,616,0),(153,158,576,0),(210,211,632,0),(1445,85,5780,15046),(54,72,1,0),(119,106,407,0),(220,286,710,0),(5950,8840,85,57121),(6460,9010,24480,64261),(1105,85,7395,12751),(2040,3060,8160,21421),(1360,2890,6375,14791),(94,114,1,0),(174,234,314,0),(38,48,112,0),(10115,14450,85,97156),(5355,5185,18955,54826),(3060,5355,11815,32386),(111,148,291,0),(114,134,1,0),(129,169,279,0),(84,126,245,0),(103,159,340,0),(5355,8245,85,52276),(9265,14620,31025,93586),(2890,4335,10115,30091),(225,270,495,0),(66,96,174,0),(6205,9095,85,60436),(112,134,1,0),(58,83,80,0),(175,222,392,0),(246,342,588,0),(5610,8500,85,55591),(182,268,1,0),(308,476,980,0),(178,292,743,0),(223,350,944,0),(465,744,1950,0),(86,1,312,0),(214,253,963,0),(47,108,223,0),(546,567,2006,0),(629,879,2554,0),(279,359,1166,0),(199,277,821,0),(46,62,1,0),(350,475,1200,0),(236,437,818,0),(200,200,700,0),(6450,9460,31132,59599),(3698,86,18490,36121),(650,900,2200,0),(138,153,546,0),(10664,13502,46698,97525),(6794,86,28294,65619),(122,161,366,0),(21844,29326,87462,200467),(14190,18748,57448,137257),(16082,24080,66994,155317),(149,199,449,0),(4988,7396,86,44549),(23478,27864,82388,211905),(3440,5332,13932,33713),(2236,86,8342,22275),(25542,28294,97180,230567),(4472,5504,17544,43345),(104,138,1,0),(322,508,1114,0),(350,440,1310,0),(135,214,563,0),(75,150,300,0),(68,135,272,0),(10148,17630,44376,93913),(244,306,1,0),(86,129,293,0),(15480,20726,86,133645),(3698,86,18490,36723),(169,275,545,0),(149,236,534,0),(11352,16340,86,99933),(12298,19780,49192,114983),(6794,86,26746,66221),(7052,20038,33712,71639),(5590,10922,25026,55385),(92,142,1,0),(350,450,650,0),(17286,22102,70262,167959),(12556,21242,52116,123411),(6192,86,26230,63211),(5504,7826,20726,53579),(244,292,682,0),(181,455,621,0),(600,750,1650,0),(852,968,2506,0),(408,526,1224,0),(172,170,515,0),(6106,7998,23564,59599),(17028,17028,60114,167959),(7396,11094,86,65619),(7396,86,29584,72241),(11094,11094,44376,106555),(18576,25972,69574,171571),(15996,25112,67682,158929),(15394,19092,64156,149899),(3440,4902,86,30703),(4472,7826,19608,45151),(60,80,1,0),(400,550,1000,0),(419,628,1152,0),(750,1050,1950,0),(5074,7998,19694,49967),(250,300,1,0),(450,600,650,0),(190,255,445,0),(398,600,1028,0),(169,198,496,0),(67,111,1,0),(276,450,644,0),(624,810,1461,0),(310,500,790,0),(136,272,337,0),(19178,27434,86,175785),(9288,86,24424,91505),(685,1059,2401,0),(361,471,1444,0),(274,493,1096,0),(29319,51765,125280,252214),(15138,87,75690,137983),(248,298,1,0),(735,973,2005,0),(394,580,1286,0),(202,312,721,0),(110,1,426,0),(15138,87,75690,140245),(7569,15138,37845,70123),(144,190,1,0),(800,1100,2200,0),(600,810,2160,0),(1000,1400,3300,0),(802,1002,2626,0),(200,400,700,0),(43152,64728,166431,369838),(30276,58812,129543,278227),(30276,38628,127890,271441),(774,1060,2050,0),(336,386,968,0),(21924,41151,104661,206974),(5046,87,22707,48634),(12876,25752,56115,123280),(926,1152,2433,0),(1400,1800,3800,0),(27927,33930,87,225070),(45762,63423,165039,412816),(13833,19053,49329,123280),(678,904,1946,0),(404,550,1083,0),(45414,60552,87,375493),(58899,82650,177045,508951),(78735,83781,251343,689911),(27057,35670,98397,242035),(35322,35322,123627,324598),(5476,74,21904,56759),(156,242,410,0),(1122,1496,2915,0),(659,639,1957,0),(13050,16530,52548,117625),(26883,25839,106488,236380),(116,176,296,0),(678,904,1972,0),(287,357,861,0),(46197,68034,177219,398113),(18531,31146,88392,174175),(37497,55071,156600,340432),(5046,87,20184,47503),(297,404,666,0),(645,903,1763,0),(600,900,1600,0),(37845,52983,87,314419),(36714,41586,128064,325729),(78735,115188,292233,709138),(240,384,1,0),(148,218,490,0),(847,1178,2283,0),(30276,37845,87,246559),(28188,38193,76386,240904),(263,396,654,0),(740,974,2100,0),(45414,68121,87,383410),(50721,79170,181569,446746),(45762,63423,157470,410554),(28014,42021,97788,251083),(16008,23838,55767,148162),(10952,16428,74,107745),(228,327,555,0),(343,535,919,0),(37845,52983,87,316681),(28101,43500,99876,263524),(826,1139,1105,0),(651,888,1618,0),(1644,2192,3789,0),(45414,68121,87,390196),(4312,5808,88,32209),(5896,7392,23056,49105),(3784,3168,14520,30625),(3168,88,11968,26929),(9680,13552,88,73393),(5280,7920,17424,41977),(8272,10472,38016,70753),(11616,19360,50336,99265),(2464,3872,10824,20857),(1232,88,7040,11617),(4928,4400,19008,41977),(2508,3572,76,22117),(55,78,1,0),(1144,1584,88,8713),(7216,10824,25168,57553),(5456,7744,22000,45937),(5104,7920,19624,42769),(3432,4840,11704,29041),(1496,88,5016,12937),(80,126,1,0),(33,45,1,0),(74,107,206,0),(21,36,60,0),(108,142,276,0),(20,40,57,0),(14,21,41,0),(8624,11792,21824,67585),(47,66,103,0),(2816,4048,88,21649),(5280,8448,18832,43033),(6160,8360,19360,50161),(1056,1936,4048,9241),(2432,3572,76,21661),(85,107,1,0),(100,125,150,0),(40,64,136,0),(153,205,379,0),(113,129,323,0),(32,44,92,0),(9680,13552,88,74449),(7040,9680,24816,60193),(57,78,1,0),(39,56,87,0),(94,150,234,0),(85,165,210,0),(1936,2904,88,15313),(555,777,1654,0),(33286,49840,116946,244751),(79210,126736,277235,606981),(2028,7098,11154,18019),(300,400,700,0),(61,91,160,0),(858,1065,1966,0),(1950,78,8190,17161),(488,610,1238,0),(542,766,1308,0),(6764,11214,89,50909),(32663,55981,88733,255520),(1200,1500,1,0),(1300,1600,1,0),(1771,2117,1626,0),(86,140,1,0),(614,780,866,0),(790,1065,585,0),(1197,1848,1965,0),(726,943,1062,0),(550,700,1,0),(300,375,1,0),(600,750,1,0),(598,767,513,0),(272,360,536,0),(624,906,173,0),(344,372,944,0),(687,829,2128,0),(834,629,2940,0),(535,752,1900,0),(618,732,1,0),(1403,1556,3938,0),(610,755,1925,0),(866,938,1,0),(1142,1322,2100,0),(741,798,1664,0),(424,460,1,0),(740,848,1438,0),(1064,1300,2104,0),(812,872,1,0),(490,590,340,0),(166,184,1,0),(1796,2195,1029,0),(1848,2572,1396,0),(1227,1438,607,0),(30,35,1,0),(19,28,1,0),(30,29,151,0),(46,53,236,0),(33,44,190,0),(31,49,145,0),(35,55,190,0),(30,43,160,0),(19,23,82,0),(15,20,85,0),(40,55,1,0),(30,40,1,0),(17,27,90,0),(31,49,159,0),(34,42,152,0),(40,49,175,0),(23,31,95,0),(16,27,76,0),(18,24,75,0),(10,1,40,0),(34,44,1,0),(28,45,147,0),(34,57,148,0),(29,43,113,0),(20,41,89,0),(41,48,156,0),(32,36,1,0),(20,25,75,0),(35,60,150,0),(44,46,169,0),(44,66,183,0),(22,33,1,0),(45,60,150,0),(25,43,120,0),(40,50,1,0),(29,40,83,0),(66,83,197,0),(29,43,102,0),(19,30,78,0),(26,42,93,0),(41,59,164,0),(13,19,53,0),(16,30,65,0),(20,20,70,0),(2240,3520,80,32481),(640,960,3200,9921),(1360,1920,6400,20721),(320,80,1600,5201),(50,65,1,0),(50,74,107,0),(80,98,150,0),(120,166,284,0),(110,150,250,0),(75,110,167,0),(42,44,1,0),(4,6,1,0),(40,56,72,0),(147,193,124,0),(114,151,148,0),(150,210,240,0),(27,37,45,0),(55,70,1,0),(88,94,113,0),(114,140,159,0),(324,424,1,0),(624,986,2680,0),(237,513,1666,0),(678,1106,3291,0),(245,409,1133,0),(538,612,2226,0),(629,828,2561,0),(838,1260,3065,0),(581,857,2559,0),(962,1201,3848,0),(360,529,1505,0),(476,787,1891,0),(1724,2248,6004,0),(1019,1196,4141,0),(234,467,1145,0),(188,278,780,0),(743,878,2772,0),(917,1258,2482,0),(1405,1669,4196,0),(524,786,1890,0),(905,1302,3620,0),(395,561,1538,0),(326,520,1,0),(286,338,1,0),(505,606,1666,0),(1193,1670,4465,0),(314,531,1258,0),(181,289,623,0),(880,1520,2240,0),(1736,2508,4058,0),(1510,2215,3276,0),(2100,3300,4900,0),(302,443,659,0),(606,932,1388,0),(1824,2226,1854,0),(292,358,1,0),(274,358,986,0),(128,261,598,0),(303,458,1306,0),(429,507,1503,0),(380,523,1545,0),(150,143,541,0),(107,158,426,0),(814,1078,2812,0),(228,305,878,0),(237,454,976,0),(171,247,718,0),(200,275,1,0),(228,305,764,0),(446,663,1784,0),(118,197,471,0),(246,244,860,0),(820,974,2304,0),(155,291,733,0),(719,883,2576,0),(437,654,1748,0),(564,817,2006,0),(274,464,1025,0),(219,334,784,0),(291,461,938,0),(73,146,250,0),(152,218,370,0),(734,926,718,0),(245,394,288,0),(840,1052,1754,0),(1022,1330,2093,0),(116,157,249,0),(57,96,140,0),(92,95,1,0),(132,145,158,0),(392,498,42,0),(142,193,60,0),(365,488,453,0),(659,914,941,0),(843,1164,1311,0),(96,132,130,0),(280,420,406,0),(16810,23534,82,224353),(8192,10240,64,138817),(1,1,2,18),(398,434,1,0),(403,453,435,0),(359,485,188,0),(857,1186,1020,0),(572,808,733,0),(944,1507,1283,0),(436,644,660,0),(31570,39934,82,422137),(21238,28782,82,285607),(33948,48216,30586,455347),(32718,43706,53136,437635),(25010,35096,40672,336529),(16974,23370,33456,232471),(17958,26076,35916,247969),(6016,7168,10240,103681),(345,449,132,0),(368,492,536,0),(966,1324,1288,0),(723,995,721,0),(663,946,881,0),(1240,2015,1612,0),(516,897,644,0),(31078,39442,82,417709),(33620,43706,82,449443),(56826,78884,41328,760879),(15908,25830,23862,222139),(117670,164738,164738,1575631),(83394,120048,133496,1127665),(40836,63632,62566,549811),(1140,1334,467,0),(350,467,232,0),(883,1087,883,0),(1170,1509,925,0),(778,1062,805,0),(1314,2200,1395,0),(30586,38950,82,413281),(36818,53054,5576,501103),(8692,15580,11398,125461),(9472,11264,13824,163585),(981,1104,525,0),(440,572,308,0),(674,828,674,0),(247,344,348,0),(273,374,273,0),(920,1303,920,0),(338,704,360,0),(680,1128,1142,0),(30094,38458,82,408853),(5576,7954,6642,77491),(6478,10332,7790,91513),(7298,13694,15006,109225),(20090,82,41902,289297),(615,841,2623,0),(1060,1688,4112,0),(899,1165,3112,0),(107,182,684,0),(245,378,1110,0),(887,1399,3672,0),(779,1053,3109,0),(200,300,900,0),(558,700,2229,0),(166,249,642,0),(302,297,1101,0),(28967,35856,127654,362628),(1596,1848,4398,0),(847,1129,3388,0),(536,938,2264,0),(440,440,1540,0),(298,320,1,0),(630,764,1,0),(668,1028,2628,0),(379,483,1326,0),(1068,1513,4183,0),(1064,1552,3699,0),(532,862,1862,0),(10292,15521,83,125580),(35856,48223,173221,464220),(42745,55112,196710,543236),(37101,61835,194635,488207),(16600,26560,76360,225761),(16517,19173,68807,215884),(6889,83,27556,94538),(1030,1279,2073,0),(906,1326,2834,0),(600,1000,2100,0),(41168,62748,83,507961),(47144,79016,166913,610964),(24817,37765,94205,328764),(224,318,1,0),(617,835,1247,0),(1000,1400,2600,0),(1400,2000,3900,0),(55112,82668,83,682925),(38761,63993,153218,509372),(14359,14691,44322,186253),(765,1054,844,0),(1696,2125,3432,0),(1873,2279,4459,0),(659,1005,1624,0),(2107,3055,5075,0),(2100,3000,4900,0),(1040,1622,2430,0),(968,1453,2258,0),(571,999,1211,0),(55112,75779,83,678692),(17424,26136,66,273769),(6600,6732,19932,105469),(400,450,1,0),(1313,1576,1053,0),(2400,3200,4000,0),(685,1039,1562,0),(178,308,551,0),(245,500,595,0),(426,685,1044,0),(271,612,677,0),(62001,82668,83,761941),(21780,30492,66,342211),(900,1000,1,0),(870,957,1045,0),(1400,1800,1600,0),(2547,3410,3972,0),(3000,4200,4800,0),(1050,1685,1701,0),(1500,2400,2700,0),(68890,96446,83,871999),(40172,55776,83,502317),(26136,34848,66,410653),(26136,34848,69696,417385),(1632,1838,1044,0),(568,755,655,0),(2504,3764,2908,0),(1572,2174,2420,0),(832,1188,1319,0),(56191,65902,83,691391),(68890,89557,83,859300),(83083,118192,119935,1049785),(3300,3696,66,51613),(26136,34848,66,412897),(43560,60984,87120,695641),(1398,1685,1231,0),(1612,2037,795,0),(1049,1359,1478,0),(2400,3300,3200,0),(3482,4727,3051,0),(3020,4288,4053,0),(1064,1703,1657,0),(3000,5500,4200,0),(68890,89557,83,873410),(59013,75115,83,735132),(100015,128069,73538,1245914),(41998,68060,112133,575689),(23100,25476,66,361285),(34848,47916,66,556513),(17424,23232,34848,278257),(1133,1550,1315,0),(3032,3639,2327,0),(2782,3672,2891,0),(4388,6064,4488,0),(3824,6252,4530,0),(993,2041,1230,0),(2208,4064,3180,0),(59013,72376,83,739365),(115370,149483,62001,1443454),(97193,145831,121678,1264257),(93292,163261,123836,1241681),(13200,14388,66,206449),(39204,52272,66,626077),(969,1087,263,0),(1336,1626,1540,0),(1600,2100,1500,0),(3720,4407,3034,0),(2688,3541,2350,0),(3370,4755,3362,0),(2920,4665,2920,0),(68890,89557,83,881876),(57602,73704,83,725255),(61835,86569,94371,807093),(38180,66815,72957,527715),(10824,13200,66,172789),(41580,49104,72864,664225),(15180,16632,17952,237865),(65,87,1,0),(143,198,374,0),(103,126,317,0),(102,141,378,0),(89,122,322,0),(218,345,872,0),(105,168,420,0),(3528,5292,84,39985),(8316,7896,35700,96769),(10668,12264,45528,123985),(2604,4116,12012,32929),(1764,3528,8820,22849),(1764,84,7056,22513),(65,86,1,0),(101,118,1,0),(139,195,363,0),(353,449,937,0),(70,86,215,0),(134,201,510,0),(379,489,1356,0),(41,66,181,0),(214,341,856,0),(216,319,732,0),(97,154,384,0),(108,152,327,0),(36,44,107,0),(10920,14112,51324,131377),(4788,7980,23184,59137),(2520,3192,11340,31585),(3528,3528,14112,45025),(49,68,1,0),(175,200,1,0),(163,207,270,0),(248,388,658,0),(138,184,411,0),(267,385,868,0),(318,494,1025,0),(156,212,474,0),(26,46,85,0),(9576,14616,84,110881),(15876,26460,61740,194209),(12348,19404,47628,154225),(35,40,1,0),(85,100,1,0),(189,247,288,0),(114,184,284,0),(75,100,200,0),(329,445,919,0),(202,319,628,0),(133,189,322,0),(85,165,215,0),(2772,4032,84,31921),(8652,14616,34944,107521),(89,110,79,0),(362,465,808,0),(104,129,219,0),(128,173,272,0),(525,750,1225,0),(221,350,491,0),(208,330,502,0),(103,205,257,0),(3024,4200,84,34945),(2448,4080,68,35905),(3128,3060,9792,45697),(443,554,830,0),(64,95,139,0),(525,825,1225,0),(226,388,533,0),(5292,7056,84,61489),(12600,16128,84,143137),(3528,4368,10416,45697),(4284,6664,68,62833),(3808,5712,13124,56849),(322,415,253,0),(112,150,110,0),(186,324,296,0),(642,828,1014,0),(750,1050,1200,0),(675,1050,1100,0),(15876,21168,84,185473),(1764,2268,84,20161),(22092,32256,41076,264769),(2772,84,7140,35617),(6936,9248,68,100097),(9248,12716,23120,135729),(52,312,52,1057),(326,420,277,0),(122,193,195,0),(226,296,304,0),(465,643,750,0),(729,1068,1056,0),(61,121,109,0),(11004,15372,84,132385),(11760,13524,84,132385),(27888,37296,25032,327265),(39228,54432,60060,467377),(3060,4624,68,45425),(10472,14416,20944,153409),(11152,16524,21692,164833),(630,768,440,0),(546,756,587,0),(399,504,511,0),(900,1275,1175,0),(397,567,529,0),(273,429,365,0),(445,851,623,0),(328,617,440,0),(5292,8820,84,67873),(4032,4704,84,45697),(20076,26880,24696,238225),(25200,35700,42756,305089),(4284,8064,6636,54433),(7140,8500,68,103361),(4148,5984,68,61473),(5236,7616,11424,78065),(9520,13328,19720,141441),(5440,7548,9248,79697),(4624,6936,6936,66913),(358,443,451,0),(352,386,148,0),(854,995,574,0),(108,135,105,0),(437,596,357,0),(899,1128,845,0),(415,606,427,0),(258,462,351,0),(334,498,384,0),(485,977,615,0),(360,606,564,0),(11340,15708,84,137761),(29484,38892,22848,347761),(42756,57960,53676,508369),(6804,11844,11256,86353),(12348,23604,23520,159937),(8568,10404,68,124849),(12920,15300,18700,187681),(4216,5712,8704,63105),(32,40,1,0),(54,58,1,0),(121,180,341,0),(95,112,260,0),(183,254,650,0),(81,120,320,0),(140,184,476,0),(173,265,692,0),(90,116,291,0),(113,188,433,0),(56,102,196,0),(31,62,108,0),(7905,13175,35105,91291),(935,1785,6715,11476),(3740,5950,16575,44371),(3485,3315,13770,41056),(106,114,1,0),(150,183,298,0),(61,78,112,0),(256,349,708,0),(330,473,1010,0),(150,240,500,0),(8585,13430,85,93586),(2635,4165,11815,30091),(7395,11305,26945,85426),(36,38,1,0),(150,185,295,0),(146,196,346,0),(280,400,780,0),(2210,2975,85,23461),(5780,8670,85,62731),(17765,25840,49470,197116),(5950,9095,21335,67066),(4165,8160,15980,51001),(15810,20060,44540,180031),(124,134,1,0),(93,135,155,0),(194,222,196,0),(351,471,603,0),(105,140,230,0),(196,280,478,0),(120,180,280,0),(5270,6970,85,56611),(11560,15895,85,124186),(9180,11900,22270,99451),(122,132,1,0),(232,275,212,0),(192,220,196,0),(240,320,400,0),(315,420,655,0),(348,500,812,0),(98,140,236,0),(93,155,190,0),(258,428,602,0),(99,198,239,0),(2720,3910,85,30091),(10115,13005,85,107101),(12240,16320,29750,134131),(16660,23970,40715,187681),(3740,6375,9010,43861),(5880,8820,70,78751),(4480,7070,15330,61741),(1260,1330,4060,17431),(167,202,80,0),(268,345,271,0),(208,252,224,0),(600,780,960,0),(444,610,722,0),(372,544,592,0),(78,138,137,0),(4335,5780,85,47176),(10115,13005,85,107611),(6970,9010,12920,75481),(16150,23035,30090,179521),(7840,10780,70,104161),(7840,10780,19600,105421),(2660,3990,7770,36961),(275,1320,55,5146),(99,107,71,0),(229,292,290,0),(384,454,558,0),(421,586,588,0),(204,312,308,0),(48,82,79,0),(60,1,100,0),(10030,10795,85,104551),(4335,5780,85,47431),(6460,8500,6120,70381),(15640,19975,20060,168046),(29920,39270,37400,325381),(23120,31790,36125,253981),(3230,4590,4590,35701),(13260,19210,18700,145861),(7840,10780,70,104791),(11760,16660,22540,158341),(9870,14420,18970,133561),(440,660,1870,7771),(436,518,294,0),(702,856,796,0),(445,526,592,0),(272,380,387,0),(150,223,214,0),(262,456,361,0),(280,559,418,0),(79,136,128,0),(2550,2805,85,26776),(3230,3825,85,34171),(16065,21930,6545,176206),(11135,13770,14365,119086),(15045,20060,21505,166006),(28900,40545,30090,314926),(29750,48450,41055,335581),(16235,23715,20995,176971),(9800,13720,70,132301),(8960,12110,15680,120121),(8680,12530,13020,116551),(6300,9450,11480,85681),(639,745,537,0),(394,488,384,0),(385,556,445,0),(81,127,100,0),(416,740,460,0),(58,125,84,0),(232,513,310,0),(14450,18785,85,161926),(5865,6460,85,61711),(11560,13005,85,120616),(7140,9180,2295,77266),(12325,15555,12750,132601),(34170,43010,36380,369241),(3910,6205,5440,44881),(10370,16660,12155,116281),(7735,15300,10370,89506),(23630,39950,36720,267241),(840,1190,70,11551),(9800,13720,70,133141),(4200,6580,8400,58591),(13720,19880,26460,188161),(7560,10360,16240,104161),(9800,14700,15680,132091),(71,83,1,0),(146,209,171,0),(193,316,551,0),(537,716,1481,0),(265,398,725,0),(209,305,641,0),(200,406,814,0),(237,424,742,0),(5074,8514,86,52977),(17028,27434,76970,183009),(18490,29584,73960,195651),(21070,31132,71380,225149),(18490,29584,73960,202273),(13330,24682,49880,151103),(7396,7396,29584,85485),(236,351,266,0),(577,857,1451,0),(242,465,657,0),(425,617,1193,0),(216,312,500,0),(102,228,264,0),(10836,18490,86,114983),(25972,38184,91246,271503),(17114,27778,65618,183009),(10750,21930,42398,124615),(13674,21758,45236,151103),(7224,9890,21586,78863),(487,768,706,0),(224,327,356,0),(1137,1466,2411,0),(150,200,350,0),(222,424,529,0),(760,1140,1654,0),(492,794,1183,0),(251,502,621,0),(39,1,100,0),(9804,16598,86,105351),(21672,27434,86,210701),(9890,17114,21242,106555),(34142,49966,97438,360599),(32766,52202,98298,358191),(9360,14040,32472,116425),(780,1056,968,0),(366,494,508,0),(795,1060,1530,0),(338,448,752,0),(330,558,770,0),(331,597,812,0),(298,544,746,0),(75,155,190,0),(21672,25886,86,210701),(13244,17544,86,131237),(25714,37496,79034,270299),(45924,64500,119712,480397),(15552,23328,72,190513),(12960,20736,44064,163801),(5472,6912,18000,69553),(3456,3456,10368,44353),(254,352,302,0),(1356,1746,1830,0),(304,428,474,0),(308,488,442,0),(552,752,911,0),(150,1,250,0),(13244,19866,86,139063),(10234,13244,86,101137),(37840,51686,82474,387689),(66736,93224,134332,688689),(16684,27176,41710,182407),(20736,28512,72,251497),(22896,31968,44496,279217),(13752,19728,36360,172369),(464,1740,58,7757),(700,900,800,0),(912,1314,1038,0),(651,873,846,0),(828,1186,1075,0),(516,679,774,0),(177,248,246,0),(33282,40678,86,332305),(14620,17544,86,143277),(52976,68370,49278,532169),(27176,33970,39732,269697),(59512,84968,101824,621265),(74476,101394,109478,759725),(28380,48504,45752,302205),(36722,56330,65962,386485),(16704,21312,72,200593),(24552,33192,36144,297361),(17280,25632,31968,213697),(623,719,413,0),(1065,1460,1065,0),(154,209,203,0),(433,663,477,0),(1524,1982,1881,0),(980,1324,1234,0),(687,1145,902,0),(171,401,285,0),(33282,40678,86,333509),(16684,19694,86,163143),(57276,72670,47644,574309),(53062,67252,58824,527955),(18146,23994,33712,187825),(28466,43860,40678,299797),(16856,27262,25284,178193),(76712,136482,115068,813905),(20984,36378,37152,223945),(15696,19872,72,189001),(13176,18792,32832,164809),(37440,53568,51984,457129),(44064,67392,72576,544825),(600,700,1,0),(770,954,1506,0),(253,327,580,0),(184,254,542,0),(722,1041,2102,0),(431,645,1287,0),(355,572,885,0),(13224,20880,87,126673),(65859,102573,229941,645802),(17661,32538,68034,185485),(20619,33669,75255,214891),(8140,12284,74,89467),(1200,1400,1400,0),(1496,1889,3009,0),(1031,1185,1908,0),(561,748,1254,0),(451,737,1092,0),(52983,68121,87,482938),(23751,34800,73863,229594),(40890,61335,120582,402637),(10952,16428,74,120251),(22570,35002,78440,256855),(359,412,601,0),(1112,1526,2115,0),(600,700,1050,0),(1683,2244,3575,0),(1540,2310,3538,0),(9657,13833,87,91612),(48981,69165,105531,464842),(95178,137895,262305,930814),(1644,1898,1958,0),(281,355,561,0),(1800,2100,2900,0),(2544,3392,4049,0),(1660,2490,2590,0),(1318,2364,2636,0),(52983,68121,87,487462),(35757,47676,78735,335908),(51591,77865,130413,510082),(31581,48285,79779,315550),(43808,60236,74,482925),(43808,60236,74,478115),(4884,7918,15984,57721),(1200,1400,1300,0),(1367,1790,2131,0),(417,490,629,0),(226,290,407,0),(1670,2505,2408,0),(732,1178,1228,0),(673,1245,1235,0),(27492,31929,87,245428),(43326,55245,65685,403768),(160167,209496,252735,1504231),(62640,88218,118668,606217),(51243,78387,82737,495379),(34188,42476,74,370371),(17094,23458,74,187591),(58016,78292,110556,642617),(1726,2026,1885,0),(1710,2044,2280,0),(860,1009,1192,0),(2360,3200,2910,0),(2740,4110,3642,0),(3000,4800,4200,0),(1818,3217,2727,0),(483,966,776,0),(16791,18705,87,148162),(65250,85434,72819,611872),(35235,41673,43152,316681),(71427,97353,109794,680863),(105357,152772,167823,1019032),(124671,179394,178785,1186420),(90828,151380,136242,884443),(43808,60236,74,488697),(52836,71706,98124,588745),(45880,67266,60754,510823),(358,455,565,0),(111,130,214,0),(141,188,325,0),(172,205,383,0),(213,305,440,0),(240,352,533,0),(55,112,131,0),(30,48,69,0),(10032,11792,88,81577),(12408,16632,28512,106129),(7524,11248,76,74785),(6460,10412,22192,67033),(346,369,526,0),(213,292,464,0),(269,333,555,0),(249,351,502,0),(253,435,545,0),(153,300,366,0),(20,30,45,0),(10736,13024,88,88441),(16896,22440,33264,144145),(8272,11528,23056,73657),(196,197,289,0),(152,237,261,0),(414,483,613,0),(27,36,46,0),(290,401,494,0),(43,86,73,0),(10560,12848,88,87385),(15400,19360,22968,128833),(11616,15664,25960,101377),(20064,26928,42944,177409),(2112,3872,5720,20593),(5808,11088,14784,56233),(11552,15884,76,115141),(3648,4788,76,35569),(2736,4788,9424,29869),(6384,9576,15580,66349),(1216,1472,1024,14017),(478,553,519,0),(144,182,220,0),(105,115,120,0),(121,173,185,0),(163,239,270,0),(65,138,121,0),(16280,18832,26928,135433),(22000,28512,30888,187969),(36696,49632,61952,319969),(9504,14256,16368,84745),(9500,12008,76,93253),(8664,11552,76,85273),(17328,24548,33212,175333),(4224,5760,64,49537),(2816,4160,5312,33409),(460,586,879,0),(1701,2268,3569,0),(318,380,666,0),(750,1050,1750,0),(600,1000,1400,0),(28925,43877,89,236919),(12460,13083,89,89090),(59986,76985,129050,467963),(34532,47170,70755,271184),(55269,83660,167320,466005),(85440,124422,236384,716629),(35689,63279,87576,309365),(8576,9581,4623,84756),(1437,1655,2265,0),(908,1366,1591,0),(1500,1800,2500,0),(1880,2692,2952,0),(55447,71289,89,430761),(39605,47526,89,296638),(76273,99057,110805,593275),(23763,31684,47526,186011),(73781,97188,178089,592296),(130830,188324,284444,1072985),(34176,52332,76006,285869),(13973,25632,33820,122376),(36504,48672,78,324325),(36504,48672,78,320893),(46176,66222,103506,422995),(31356,47034,76908,293437),(12864,16750,67,131187),(51,79,88,0),(140,168,219,0),(150,210,250,0),(108,162,195,0),(30,60,50,0),(4050,4860,90,27361),(3240,4770,7110,24031),(6480,8100,12960,44821),(6480,8550,13860,46621),(5940,8910,14220,45001),(2880,3200,80,21761),(1920,2560,80,15041),(640,960,2400,5521),(3280,4880,8000,27361),(630,840,770,5601),(980,1470,980,8681),(52,72,1,0),(52,68,1,0),(21,31,18,0),(72,106,78,0),(106,172,83,0),(105,182,98,0),(123,291,69,0),(30,88,25,0),(245,295,1,0),(325,425,1,0),(321,485,122,0),(477,757,748,0),(675,1555,548,0),(1300,1700,1,0),(932,1016,1,0),(1584,2344,2644,0),(1184,1536,1396,0),(2008,2871,2581,0),(2435,3925,1720,0),(3865,9540,2580,0),(4786,10453,3124,0),(3750,9539,2536,0),(2779,9407,2140,0),(650,850,1,0),(325,400,1,0),(656,887,750,0),(366,604,145,0),(714,1742,646,0),(577,736,536,0),(2354,5645,1614,0),(101,123,86,0),(62,78,49,0),(82,111,81,0),(97,127,92,0),(117,147,58,0),(106,161,111,0),(63,84,69,0),(239,387,165,0),(120,185,80,0),(29,56,20,0),(133,308,77,0),(120,293,104,0),(104,226,73,0),(105,297,115,0),(91,237,83,0),(72,190,135,0),(2560,4160,80,45521),(1600,2880,1600,28641),(5040,10400,5040,91441),(1,2,2,19),(2252,2790,3012,0),(2594,3230,1868,0),(2278,2566,1535,0),(1697,2468,2060,0),(2519,3331,1979,0),(4987,7559,3148,0),(4157,7332,2328,0),(2406,5916,2549,0),(3184,7169,2250,0),(1078,3409,965,0),(1602,4471,1554,0),(72171,118098,81,1217350),(72171,111537,81,1188109),(65610,111537,65610,1094230),(101169,190026,101169,1700596),(218538,476118,156168,3668977),(91125,193104,91125,1540540),(55161,134622,60021,937252),(32805,91854,32805,546346),(13284,81,38070,237007),(45927,45927,111537,775657),(501,746,835,0),(1472,1814,1298,0),(1241,1462,759,0),(832,930,814,0),(1934,2882,772,0),(923,1260,436,0),(624,994,378,0),(1655,4592,1379,0),(717,1722,571,0),(268,818,491,0),(8692,13202,82,135055),(31078,43870,82,467893),(16400,22222,82,241327),(29438,44526,13612,443539),(6806,12546,6806,107749),(44280,111930,31160,704791),(20582,46822,20582,326197),(71504,205984,38622,1100359),(30340,80524,25584,473797),(19188,61172,20418,299629),(29438,33292,70848,471583),(54202,66092,122098,847225),(20582,82,46822,326197),(1,3,2,24),(1,1,1,43),(1656,1635,814,0),(1672,2213,1279,0),(2663,3073,1262,0),(3073,3554,2254,0),(1833,1896,1206,0),(5092,7056,2890,0),(2994,3826,2289,0),(5184,8142,3120,0),(1488,2188,992,0),(4390,8099,2860,0),(2676,7302,2134,0),(3162,7349,2308,0),(3200,9100,5200,0),(1064,4025,1725,0),(649,3661,1194,0),(75779,110224,83,1090704),(41251,61005,83,592621),(75779,96446,83,1022976),(75779,89557,83,984879),(30295,50381,34528,447288),(61835,86569,55112,852245),(88727,144254,66981,1265668),(188825,412759,182185,2798014),(83747,178118,83747,1237448),(185422,475175,155044,2717587),(78103,191813,65072,1141500),(40753,123255,40006,601087),(89557,96446,206670,1326341),(18675,83,48140,289256),(1,2,3,20),(1117,1469,459,0),(1089,1389,788,0),(240,280,205,0),(808,1192,472,0),(688,1169,424,0),(681,1885,573,0),(307,726,209,0),(368,770,255,0),(122,479,249,0),(175,975,325,0),(19404,26460,84,255697),(16380,19740,84,204961),(19404,22932,84,238225),(14364,15372,84,168001),(15036,21168,7812,194881),(11676,15540,11676,148177),(13524,20412,13524,178081),(16296,23604,17472,210673),(21168,35364,13188,277873),(51576,126084,31584,699217),(18816,42588,14532,254353),(50232,161616,39144,696193),(30744,85260,28980,423361),(34356,99624,72156,499969),(1,3,2,25),(3744,11492,11492,91649),(1,1,1,52),(136,136,66,0),(226,226,146,0),(575,685,245,0),(852,940,392,0),(334,346,208,0),(584,813,283,0),(329,423,296,0),(156,241,120,0),(426,1053,601,0),(172,819,351,0),(52,181,84,0),(124,633,211,0),(15895,20230,85,190486),(18445,23885,23630,219046),(11475,13175,3400,127501),(14450,15895,14450,157846),(6885,9350,6885,81856),(6290,8245,5440,72931),(22525,35870,22270,276931),(23120,52105,15470,291211),(13005,27625,10965,163711),(25160,75310,27285,335071),(16575,42585,15810,212671),(935,3080,1870,20086),(1100,55,4840,24001),(280,1360,40,9346),(1,1,1,40),(1,1,1,39),(1817,2401,1251,0),(2150,2500,1500,0),(318,459,175,0),(1527,2116,1018,0),(1609,2954,965,0),(1600,3850,2200,0),(934,3113,1251,0),(1032,3309,1548,0),(1123,3607,1532,0),(87,438,190,0),(53234,72584,87032,605011),(24854,31218,13330,263677),(33282,40678,33282,350967),(73530,102426,31390,787417),(50138,68370,50138,542403),(86774,138718,44806,949957),(63898,175182,47730,766347),(5934,14362,6106,71037),(11524,37754,22188,149297),(6480,8640,72,85681),(12960,16848,72,168337),(7704,11664,4824,103825),(32688,56736,26784,449569),(580,464,22388,24473),(6380,58,24012,119841),(6380,6380,23606,117811),(660,2508,44,17347),(308,1232,44,8429),(792,3740,3960,22261),(1320,44,8976,35785),(1,1,1,55),(1,1,1,54),(1,1,1,53),(5467,6798,2816,0),(2905,3460,2178,0),(3520,4682,2529,0),(1107,1874,854,0),(3440,8228,4843,0),(2264,4753,2746,0),(1086,3169,1362,0),(908,5133,1711,0),(463,2199,809,0),(146856,155295,133197,1357201),(125541,166779,122844,1254280),(46110,58725,50460,452401),(325902,471714,204798,3230137),(170172,404550,162429,1875199),(65511,143202,65511,711400),(146160,432999,247428,1717990),(98049,294147,167736,1171717),(111969,440307,188703,1309699),(6090,38367,12180,71254),(40552,47212,74,467533),(29156,36852,74,340549),(17390,24124,4884,206831),(43512,58016,35964,510823),(100492,158138,58164,1218855),(63788,137640,60014,807119),(80660,223628,73408,1037037),(9089,45689,44347,183288),(244,61,854,4031),(7320,14640,23851,119016),(24766,29524,89670,403703),(13847,61,45262,226084),(11760,35616,48,249068),(11136,34368,48,240345),(10512,33120,48,231622),(720,3168,10080,18799),(9456,34368,9456,206012),(1680,8160,8400,40626),(1440,5040,5040,30031),(6720,48,36864,147317),(6720,6720,36240,144821),(420,2310,35,13729),(1155,35,13230,39625),(1,1,1,86),(716,869,379,0),(490,558,393,0),(546,777,364,0),(610,1169,668,0),(266,787,366,0),(143,624,208,0),(173,948,316,0),(136,575,190,0),(100,825,275,0),(42064,47696,21648,359569),(19272,20416,15224,161305),(13376,18128,10120,120385),(14520,18304,13640,128041),(12232,20768,8888,115105),(14080,38720,23408,153385),(9592,45408,16720,107449),(5280,20152,8360,57553),(3520,20240,7040,39601),(7980,11172,3192,86185),(11096,13832,7144,114913),(6916,7752,6916,68857),(8360,11932,4104,89149),(14592,19912,13072,154129),(28880,44764,24548,310765),(34124,84588,31692,393301),(1976,7448,6612,27817),(3344,10716,16948,51157),(1536,4992,4096,22945),(13760,45760,24896,200893),(3456,18240,21760,66301),(988,2964,988,17557),(936,2860,936,16945),(1300,4576,1300,22681),(2444,8788,2444,43753),(1,3,3,18),(2392,11960,4940,44821),(104,52,520,1921),(1040,2080,4732,18769),(2392,5408,11856,44353),(1924,52,8944,35629),(40,200,40,1033),(520,2200,40,13045),(280,1480,1400,7261),(80,360,520,1981),(280,40,2400,7117),(280,280,2360,6997),(112,28,2464,4897),(1,1,1,46),(1,1,1,45),(2577,3437,1624,0),(2571,3240,1714,0),(2430,4081,2430,0),(1227,3528,1512,0),(524,2115,705,0),(515,1885,655,0),(942,4317,1439,0),(975,3783,1261,0),(47,375,117,0),(207103,244038,151656,1628078),(95230,107423,95230,742083),(28747,45479,24831,244751),(60520,105821,50463,517892),(36134,94073,56604,356357),(122286,428446,174885,1163053),(115433,418656,179424,1140536),(113831,373177,159933,1106271),(166341,554470,237630,1653532),(3649,59274,12460,52867),(9612,50641,17355,99859),(13973,89,53934,161646),(133068,161772,78858,1208923),(41808,47034,39000,370657),(194688,273780,133848,1821535),(95784,158496,75270,923209),(138528,310284,105300,1401115),(25350,129168,64584,311455),(26286,165126,95316,334709),(29547,34907,67,313963),(12060,60032,43550,176199),(33567,127769,115240,476103),(3082,34237,50183,88507),(12797,67,41339,165166),(11984,34552,5992,172547),(11368,33936,11368,169478),(3584,11144,5376,55529),(30128,112784,37856,442333),(10752,51800,15008,173768),(27552,114016,40880,439891),(10080,56,37632,150349),(10080,10080,37016,147885),(25872,40152,106008,388741),(22848,141344,109816,416417),(9464,56,35784,142968),(10752,26712,52416,175000),(3060,9450,45,56497),(8685,27270,45,163428),(8190,26280,45,157499),(2565,8460,45,50590),(3825,14400,7650,71831),(2385,9450,7155,47092),(1665,6975,6660,34728),(4590,9450,28260,84701),(6345,38655,8505,127260),(765,45,4995,14884),(2295,4590,14895,44584),(3150,4275,32220,68839),(4095,45,28260,84690),(782,4148,34,20626),(3128,20978,20978,83821),(1564,34,22100,44155),(1564,1564,21726,43407),(138,23,7360,7349),(146,187,153,0),(306,470,262,0),(177,371,177,0),(27,114,30,0),(34,138,100,0),(38,161,88,0),(19,78,26,0),(26,195,65,0),(28,205,66,0),(21060,25740,14760,148861),(14580,21600,10800,107281),(22680,51030,29160,192151),(1620,9450,2430,15391),(12330,39690,17010,106741),(450,2610,1620,5491),(13500,42300,17550,118801),(7200,22410,9180,63991),(3510,19710,6570,32401),(3240,15930,5310,29701),(2070,10260,3690,19981),(1530,90,5130,15221),(630,9270,2880,8011),(5200,7280,4080,43521),(1760,2000,1680,13841),(9440,13840,6080,78081),(8160,14560,6560,70241),(7680,19200,12800,74401),(560,5120,1360,6961),(2640,12320,6160,29041),(5360,17920,9040,53281),(2400,16000,5200,24001),(1840,12400,4960,20481),(560,80,4480,8891),(6580,8540,4830,61951),(3710,5390,4550,35981),(2800,5530,350,27651),(1820,9870,8050,24281),(1750,10290,4830,22051),(1260,13020,3990,15751),(900,3840,1260,11741),(4020,13440,4440,50271),(3780,12840,3540,48001),(1620,6360,2040,22211),(600,60,1920,7481),(60,1200,300,1001),(1560,2340,5340,19421),(360,3120,2340,6481),(1320,6900,5340,20041),(600,3600,3180,10321),(1140,60,3600,14211),(1140,2280,4680,15111),(180,2520,900,3241),(180,60,900,2581),(950,2850,950,14061),(900,2750,900,13571),(50,250,850,1081),(1300,5700,1800,19841),(950,4200,2100,15301),(600,50,3100,9181),(600,600,3050,9031),(1450,3150,8650,22981),(450,3000,3000,8551),(550,50,2950,8741),(400,1950,2900,7191),(600,2280,40,11251),(280,1120,40,5461),(40,200,40,871),(160,800,800,3081),(360,2480,680,7601),(40,40,440,821),(120,240,1240,2421),(240,1240,3440,5701),(200,40,2320,4591),(90,870,30,2551),(60,30,1800,1781),(60,60,1770,1751),(2252,2835,1643,0),(138,1057,766,0),(330,2344,1172,0),(67,433,147,0),(60697,70616,55055,384112),(196378,255437,154973,1255528),(177814,308581,177814,1232596),(88543,249158,101192,688780),(12467,67340,30758,109747),(5824,43589,22295,63883),(10829,64064,28574,106471),(2821,12467,5005,24571),(4732,54691,19019,49960),(3913,57148,21658,53236),(111110,152274,70602,797041),(15908,18778,15416,110701),(174824,275684,134480,1289287),(18532,37392,25174,149077),(9840,28372,13940,83395),(33046,153914,84952,298225),(23616,140056,48052,215497),(37638,229190,91676,374905),(6806,82,41410,82738),(5330,93152,46576,87823),(9490,12410,5402,76213),(68620,81322,61028,536113),(11899,19564,2555,97894),(20148,97601,40807,195841),(22119,107675,52487,228637),(20586,105266,53509,226009),(7738,71905,37522,94672),(17520,163228,81614,227323),(73,73,36208,36208),(11776,58624,38080,140545),(11008,45952,33088,129601),(10240,44288,34240,126721),(1600,23296,7168,24193),(10048,78592,39296,137089),(2944,64,11008,32887),(2368,38080,14272,35713),(18700,57310,36850,227251),(19305,61765,30800,238150),(16390,52030,33880,207469),(1265,55,5170,15373),(1265,2530,5170,15373),(6930,6050,38500,86653),(2035,12265,12265,30691),(935,6215,7150,15841),(2365,55,9790,29242),(6270,11770,37840,85177),(3740,30085,19745,56431),(3575,55,27775,55486),(3404,8050,24058,48061),(7176,27508,29992,106021),(4416,19090,17572,68770),(5888,23782,27508,93205),(3404,46,25300,50527),(3404,3404,24886,49699),(7268,25300,71254,118837),(2576,18860,25714,48853),(2990,46,24058,48052),(920,3404,24058,24868),(1036,6364,37,19009),(185,1258,37,3700),(814,5920,37,17695),(259,37,5032,5005),(518,1036,10027,10000),(703,10175,21053,19648),(37,37,1036,1018),(150,150,75,0),(392,392,260,0),(434,434,286,0),(430,430,282,0),(501,501,328,0),(497,497,324,0),(208,238,224,0),(450,475,300,0),(153,408,170,0),(13,96,59,0),(15,120,85,0),(41,226,109,0),(20,117,42,0),(1,1,113,0),(14536,15640,10580,77649),(4232,6348,4232,25025),(34500,74428,34500,220249),(1656,8280,2484,11593),(4692,17848,6992,32569),(4416,16836,6716,31465),(1380,5888,1840,10121),(1932,8096,3128,14905),(3956,37260,12420,33305),(3404,36156,12052,32753),(2852,35052,11684,32201),(20832,29316,20160,132385),(9576,17892,11424,65521),(1008,2772,1512,7561),(2184,16884,5628,19153),(7140,39564,12600,57625),(504,10500,2940,8737),(336,84,1680,3265),(168,4368,2604,3529),(672,10920,5964,10585),(7144,8360,7752,47729),(16720,26524,10944,116281),(2508,15352,13148,26353),(532,6232,3116,6689),(2356,19000,9500,26145),(228,76,8588,8577),(76,9652,9652,9577),(6052,6188,68,42977),(2788,3604,2108,20945),(4012,6324,3876,31553),(2652,9112,9044,25569),(2516,9180,8772,25025),(2380,8296,8364,23937),(2244,7956,8024,23121),(2108,9384,8092,23937),(1700,9792,4216,16185),(1564,9792,4896,16457),(1428,9520,4760,16185),(2244,25772,8092,23529),(68,4284,1428,2449),(780,60,2580,7585),(2340,2340,7500,22345),(2940,5880,10920,29065),(660,3180,3180,7561),(1860,9300,9300,22321),(1740,9060,9060,21961),(540,2940,2940,7201),(2220,60,7260,21633),(2760,9180,10620,28233),(1860,12540,7740,21361),(840,7140,3780,10921),(600,60,3480,6881),(480,7800,4140,7321),(572,52,3276,6465),(572,572,3224,6361),(988,2080,9204,12289),(1404,6604,10608,18409),(1300,6396,10244,17889),(1196,6188,9880,17369),(520,52,3120,6161),(520,1508,7020,8033),(416,3276,3484,6137),(260,52,5876,5857),(1188,5148,44,15337),(1100,4972,44,14817),(1012,4796,44,14297),(924,4620,44,13777),(396,44,5412,5377),(396,396,5324,5289),(308,2948,5588,5281),(264,2596,5280,5017),(220,2772,5324,5105),(308,44,5148,5121),(220,5412,5412,5193),(1774,2419,1315,0),(174,932,617,0),(390,1968,984,0),(147,1030,452,0),(334,1856,928,0),(131,657,215,0),(16,1,400,0),(9,429,423,0),(2,421,421,0),(38037,47802,40083,188140),(42129,165168,55056,246079),(5022,30969,10323,35155),(12741,87048,29016,97651),(1395,18972,15996,23437),(34317,113646,35340,204415),(8277,32922,10974,54685),(41478,123504,41478,246079),(17484,134013,41757,116530),(15531,133362,44454,117832),(13578,126201,39804,112624),(11625,120342,37014,108718),(88838,97868,82044,455113),(50912,190060,76024,316653),(47902,202530,81012,316653),(44892,176214,66564,294379),(41882,190490,76196,301001),(39904,151790,60544,272707),(9374,86,35002,69896),(8170,82216,41108,74047),(258,12384,3096,5419),(5762,77400,38700,71639),(79711,104359,74260,455120),(23305,63674,31837,157606),(10902,69204,32706,82447),(25280,148836,74418,197975),(6162,40764,31284,59725),(20856,139988,69994,189127),(1817,79,31600,31578),(1264,32785,31679,31522),(711,35550,35550,34840),(1,1,0,6),(18144,22464,10800,109873),(16200,77184,32112,121969),(15192,77184,38592,123985),(14184,75168,37584,121969),(13176,73152,36576,119953),(12168,71136,35568,117937),(3672,44280,14760,33265),(864,15336,5112,10585),(7992,85320,28440,82657),(19435,21125,65,126036),(7150,9750,6175,48686),(18980,89115,54665,159251),(17615,87750,58500,157886),(16250,84110,53365,151971),(14885,82290,54860,149696),(6175,65,26455,52816),(5265,59410,29705,54146),(4355,57590,28795,53236),(1972,58,8584,17067),(5916,5916,25230,50359),(13572,26912,72326,120597),(5104,18212,32422,49533),(2900,12296,18444,29639),(13688,49764,74646,135605),(4292,15196,24940,43443),(1102,58,4930,9766),(4698,17284,35786,47930),(4698,28652,25520,47909),(2146,17690,17690,26797),(3886,27840,27840,47909),(580,58,7772,7743),(1334,25694,25694,24361),(6732,21114,51,63211),(6375,20400,51,61076),(6018,19686,51,58941),(5661,18972,51,56806),(5304,18258,51,54671),(1122,51,11118,11075),(561,2244,5763,5720),(1887,11832,25551,21778),(3417,22593,45186,41770),(510,4131,10557,7498),(2703,21165,42330,39628),(1887,51,21114,21078),(510,9027,8262,7498),(1173,22236,22236,21064),(816,21165,20757,20350),(118,467,156,0),(7,1,88,0),(11,218,218,0),(4,97,95,0),(5,206,206,0),(15134,37318,15134,73603),(1598,13066,4888,9871),(2914,22090,9306,19177),(1316,12502,4606,9871),(2350,18706,5922,16357),(1034,11938,4324,9871),(8008,10736,11440,37489),(4840,37840,18920,33001),(4312,36784,18392,32473),(3784,35728,17864,31945),(3256,34672,17336,31417),(22714,27470,24272,105781),(12628,55268,29356,73597),(14760,69536,34768,89545),(13776,67568,33784,87577),(12792,64124,27880,82657),(11808,63632,31816,83641),(1394,82,14350,14317),(82,3362,2788,2215),(902,16646,16646,15745),(164,4838,4264,4183),(9044,37544,18772,57001),(8588,36632,18316,56089),(8132,35720,17860,55177),(7676,34808,17404,54265),(7220,32984,13604,51529),(76,4256,2888,2053),(988,8284,3420,7297),(1748,16112,6536,14365),(380,4256,2052,3877),(11830,16590,7840,63631),(1,3,3,8),(1960,8470,5320,13021),(3710,14770,12320,25831),(1750,8260,6090,13021),(3290,13930,11480,24571),(1540,7630,4830,12181),(3850,70,12460,24811),(3430,28840,14420,25411),(3010,28000,14000,24991),(2590,27160,13580,24571),(4096,4608,64,22849),(6656,9920,9856,39553),(1856,64,6208,12301),(1856,3712,6208,12301),(1536,3008,8320,10765),(1664,7552,8000,12673),(1600,5504,6656,11713),(512,4992,4416,5761),(1472,5248,6400,11329),(1408,7040,7744,12673),(3520,64,11776,23443),(4800,14848,22912,34387),(3136,15040,15040,23809),(2944,14656,14656,23425),(2752,14272,14272,23041),(2560,11072,13120,21121),(640,64,5632,5593),(1088,12800,12800,11713),(1508,58,11020,10969),(1508,1508,10846,10795),(2668,11194,23722,21055),(2494,11600,23200,20707),(464,2842,6844,4525),(2146,10904,21808,19663),(116,1450,3886,1915),(1334,58,10498,10453),(580,6554,5974,5395),(986,11426,11426,10441),(406,6206,5800,5395),(638,10730,10730,10093),(8,1,60,0),(7,77,77,0),(6,61,59,0),(5,73,73,0),(4,56,56,0),(4180,21755,6555,17576),(3895,21660,7220,17766),(3610,20615,6270,17006),(3325,19760,5700,16436),(3040,19475,5985,16436),(2250,13680,6840,11431),(2070,13320,6660,11251),(630,4320,2160,3691),(765,85,5100,5056),(680,5695,5100,5016),(595,6120,6120,5526),(3120,17680,5200,14561),(960,6480,2160,5041),(240,2800,1520,1921),(2400,14480,4560,13281),(1725,10950,5475,9226),(225,3450,1725,1876),(1425,10350,5175,8926),(700,70,4200,4151),(210,2310,2310,1681),(560,4270,4130,3991),(195,65,1105,1046),(390,780,2145,2086),(715,2405,5525,4096),(1365,4095,9100,7736),(325,1170,3315,2016),(1235,4355,8710,7476),(715,65,4030,3976),(650,4615,4290,3966),(195,2080,2080,1496),(520,4355,4095,3836),(13,1,61,0),(6,43,32,0),(11,81,81,0),(5,46,41,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x2c0e040000000000000000000000a0300e040120000000000000000000b0340f044130540000000000000000c03810048140581800000000000280c038100481405818068000000002c0d03c1104c1505c1906c1d000000300e04012050160601a0701e0800a0300e04012050160601a0701e08022,0x0,0⟩,
  ⟨[3],0x18,0x0,0⟩,
  ⟨[4],0x4018080280c0381004814058180681c,0xb45b44b43b42001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x10060200000000000000000000003014070240b00000000000000000004018080280d0400000000000000000501c0902c0e04413000000000000c060200a0300f048140580000000010070240b0341004c1505c19000000180902c0d03c11050160601a070050200b0340f04412054170641b0741f,0xb41b40b3fb3eb3db3cb3bb3ab39b3802502502502502500f00f00fb37b36b3508e08e08e08e06006006006006006006006002d02d02d02d02d05100b00b00b00b00b00b00b00b00b00b00b00b00f00fb34b33b3206004d04d06106105105105e05e05e05e05e05105105102d02d02d02d02d02d00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00fb31b30b2fb2e05104d06106106106105105105e05e05e05e05e05e0510510510130ae0ae0ae02d02d02d00b00b00b00b01301300b00b00b00b00b00b00b00b00b00b00b00b01301301300b00b00b00b00b00b00b00b00b00b00b00b00b00b01301301300b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00bb2db2cb2b06106106106110a05102d02d02d02d02d02d00b00b01301301301302d02d05100b00b00b01301301301300b00b00b00b00b00b00b00b01301301301301300b00b00b00b00b00b00b00b00b00b01301301301301301300b00b00b00b00b00b00b00b00b00b00b00b01301301301301301300b00b00b00b00b00b00b00b00b00b00b00b00b00b01301301301301301300b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00bb2ab29b2810a04904904904904905101302d02d02d02d02d02d01300b00b01301301301301301301300b00b00b00b01301301301301301301300b00b00b00b00b00b01301301301301301301301300b00b00b00b00b00b00b00b01301301301301301301301301300b00b00b00b00b00b00b00b00b00b01301301301301301301301301300b00b00b00b00b00b00b00b00b00b00b00b01301301301301301301301301300b00b00b00b00b00b00b00b00b00b00b00b00b00b01301301301301301301301301300b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00bb27b26b25b24b2305104904904904904904904901301304904904904904904904904901301301301301301301301301301301301301301300b00b01301301301301301301301301301301300b00b00b00b01301301301301301301301301301301300b00b00b00b00b00b01301301301301301301301301301301301300b00b00b00b00b00b00b00b01301301301301301301301301301301301300b00b00b00b00b00b00b00b00b00b01301301301301301301301301301301301300b00b00b00b00b00b00b00b00b00b00b00b01301301301301301301301301301301301300b00b00b00b00b00b00b00b00b00b00b00b00b00b01301301301301301301301301301301301300b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00bb22b21b20b1fb1e02c02c02c02c02c02c004000001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x140702800000000000000000000020180802c0d0000000000000000000401c090300e040000000000000000050200b0340f044130000000000010060240c038100481405800000000140802c0d03c1104c1505c19000000180a0300f04012054170641b0740401c0a0340f04413054170641b0741f,0xb1db1cb1bb1ab19b18b17b16b15b14b13b1203e03e03e03e03e03e03e010010010b11b10b0fb0eb0db0cb0bb0ab09b08b07b06b05b04b03b02b01021021021021021021021010010010b00021021021021021021021010010010010010affafeafdafcafbafaaf9af8af707d07daf607e07e07e07e07e04507d07daf502102102102102102102104500f00f0100ad02102102102102102102102100f00f01001001000f00f00f00f00f00f00f00f00f00f00f010010010010010af4af3af2af1045af0aefaeeaedaec04d04504503f03f03f03f03f03f03f03f04504504502502502502502502502502502500f00f00f00f00b00b00b00b0ad0ad02502502502500f00f00f00f00f00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00f01000b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00f010010010aebaeaae9ae8ae7ae6ae5ae4ae304503f03f03f03f03f03f03f045045ae203f03f03f03f03f03f03f03f04504504500b00b00b00b00b00b00b00b02504500f00f00f00f00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00f00f010ae1ae0adfade06004d04d04d04d04d04d03f00b02d02d02d02d02d02d02d02d04500b00badd02502502502502502502502500b00b00b00f00b00b00b00b00b00b00b00b00b00b00b00b00f00f00f00b00b00b00b00b00b00b00b00b00b00b00b00f00f00f00f00f00b00b00b00b00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00f00fadcadbadaad9ad8045ad704d04d04d04d04d04d04d04500b02d02d02d02d02d02d02d02d02d00b00b00b01302d02d02d02d02d02d02d02d02d02d00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00f00f01300b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00f00f00f00f01300b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00f00f00f00f00f00f01300b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00f01300b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00f00f00f01300b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00fad6ad5ad4ad3ad2064064064064064002001001001001001001001001000000000000000001001001001001001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x10060200000000000000000000002014070240b00000000000000000003018080280d03c0000000000000000401c090300e04012000000000000c050200a0340f044130540000000010070280c03c1104c1505c19000000140902c0e04012050160601a07003018090300e04012050160601a0701e,0xad1ad0acfaceacdaccacbacaac9ac8ac7ac6ac5ac4ac3006006006ac2ac1ac0abfabeabdabcabbabaab9ab8ab7ab6ab504204205c05c05c02700c00c00601801801801801801800c00c006006006ab4ab3ab2ab1ab0aafaae04604605f05f05f05f05f04604604601e01e01e01e01e01e01e00c00c00caad01e01e01e01e01e01e01e00c00c00c00c00caac01e01e01e01e01e01e01e01e00c00c00c00c00c00caabaaaaa9046aa8aa7aa6aa5aa404702b03e03e03e03e03e03e04702b02b021021021021021021021021047010010010aa301e01e01e01e01e01e01e01e01001001000c00c00f00faa201e01e01e01e01e01e01e01001000c00c00c00c00f00f01001001001001001001001001001000c00c00c00c00c00caa1aa0a9fa9ea9da9ca9b047a9a03e03e03e109109047047069069069069069069069047047047a9902102102102102102102102101001001001000f00f00f00f00f00f00f02102104701001001001001000f00f00f00f00f00f00f01001001001001001001001001001000f00f00f00f00f00f00f01001001001001001001001001001001000c00f00f00f00f00f00f00f01001001001001001001001001001001000c00c00ca98a97a96a95a94a93a92a91a9007d04702502502502502502502502500f00f02502502502502502502502504700f00f00f00ba8f02102102102102102102102100f00f00f01001000b00f00f00f00f00f00f00f00f00f00f00f00f01001001001000b00f00f00f00f00f00f00f00f00f00f00f00f01001001001001001000b00f00f00f00f00f00f00f00f00f00f00f00f01001001001001001001001000b00f00f00f00f00f00f00f00f00f00f00f00f01001001001001001001001001001000b00f00f00f00f00f00f00f00f00f00f00f00f010010010010010010010010010010010010a8ea8da8ca8b045a8aa89a88a87a86a85a8404500f02502502502502502502502504500f00fa8302502502502502502502502502500f00f00f00f00b00b00b00b00b02502502502502502500f00f00f00f00f00b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00f00f00b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00f00f01001000b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00f00f01001001001000b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00f00f01001001001001001000b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00f00f01001001001001001001001000b00b00b00b00b00f00f00f00f00f00f00f00f00f00f00f00f00f010010010010010010010010010010a82a81a80a7fa7ea7da7ca7b002008008008008008008008002000a7a001001001001001001001001000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x80501c000000000000000000000100c060200a00000000000000000002010070240b03400000000000000003014080280d03c11000000000000804018090300e04012050000000000c050200b03410048140581800000010070280d03c1104c1505c1906c010140802c0e04012050160601a0701d,0xa79a78a77a76a75a74a73a72a71a70a6f00a00a00aa6ea6da6ca6ba6aa69a68a67a66a65067067067050050005007007044044044044044005007007007007a64a63a62a61a60a5fa5ea5da5ca5ba5aa59a58050050050050042030006006005015015015015015015006006005005005015015015015015015015006005005005005005a57a56027a55a54a53027027a52a51a50a4fa4e027027027042042042042042042020006006006a4d018018018018018018018006006006006006a4c018018018018018018018018006006006006006006a4b018018018018018018018018018006006006006006006006a4aa49a48a47a4602b05f05f05f05f02b02b03a03a03a03a03a03a02b02b02ba4501e01e01e01e01e01e01e02b00c00c00ca4401e01e01e01e01e01e01e01e00c00c00c00c00c01001001001001001001801801802b00c00c00c00c00c00601001001001001001000c00c00c00c00c00c00c00c00c00600600601001001001001001000c00c00c00c00c00c00c00c00c006006006006006a43a42a41a40a3fa3e05f02ba3d03e03e03e03e03a02b02ba3c03a03a03a03a03a03a03a02b02b02ba3b01e01e01e01e01e01e01e02b01001001000c00f00f01e01e01e01e01e01e01e01e01001001000c00c00c00f00f01001001001001001001001001001001000c00c00c00c00c00f00f01001001001001001001001001001001000c00c00c00c00c00c00c00f00f01001001001001001001001001001001000c00c00c00c00c00c00c00c00c00f00f01001001001001001001001001001001000c00c00c00c00c00c00c00c00c00c006a3aa39a38046a37a36a35a34a33047047a3203e03e03e03e03e03e047010010a31021021021021021021021021047010010010a3002102102102102102102102102101001001001001000f00f00f00f00f00f00f02102102102101001001001001001000f00f00f00f00f00f00f01001001001001001001001001001001001000f00f00f00f00f00f00f01001001001001001001001001001001001000c00c00f00f00f00f00f00f00f01001001001001001001001001001001001000c00c00c00c00f00f00f00f00f00f00f01001001001001001001001001001001001000c00c00c00c00c00c00f00f00f00f00f00f00f01001001001001001001001001001001001000c00c00c00c00c00c00c00ca2fa2ea2da2ca2b002a2a02c02c02c02c02c002000001001001001001001001001000000000a29a28001001001001001001001001000000000000a27000000000000000000000000000000000000000000000a26000000000000000000000000000000000000000000000000000a25000000000000000000000000000000000000000000000000000000000a24000000000000000000000000000000000000000000000000000000000000000a23000000000000000000000000000000000000000000000000000000000000000000000a22000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x40301800000000000000000000000080401c090000000000000000000100c050200a03000000000000000002010060240b0340f000000000000403014070280c03c1104c00000000080401c090300f04413054170000000c060240c03810048140581806800010070280d03c1104c1505c1906c1d,0xa21a20a1fa1ea1da1ca1b011012012a1aa19a18a17a16a15a14a13a12a1100900900905205205205200900900900900ea10a0fa0ea0da0ca0ba0aa09a08a07a06a0504403700700700705505505505505500700700700a00a01b01b01b01b01b01b00700700a00a00a00aa04a03a02a01023023a009ff9fe02302302304404405005005002f0050050050150150150150150150050050050050050190190190190190190190050050050050070070190190190190190190190190050050050070070070079fd9fc9fb01d9fa9f99f80200240420420420420200240240180180180180180180200060060069f70150150150150150150060060060060059f69f501501501501501501501500600600600500500500c00c00c00c01501501501501502000600600500500500500500c00c00c00c0060060060060060060060060050050050050050050059f49f39f29f19f00209ef05c05c05c01d0200209ee04204204205c0360200200209ed01801801801801801801800c00c00c0069ec9eb01801801801801801801802000c00c00600600601001001001801801801801801801800c00c00600600600600601001001000c00c00c00c00c00c00c00c00c00600600600600600600601001001000c00c00c00c00c00c00c00c00c00600600600600600600600600601001001000c00c00c00c00c00c00c00c00c0060060060060060060060060060050059ea9e90279e89e79e69e503a02b9e405c05c05c05c05c02b01002b9e303a03a03a03a03a03a03a02b02b02b02b9e201e01e01e01e01e01e01e01e02b00c00c00c00c9e101e01e01e01e01e01e01e01e01e00c00c00c00c00c00c01001001001001001001001001001e01e00c00c00c00c00c00c00c01001001001001001001001001000c00c00c00c00c00c00c00c00c00c00601001001001001001001001001000c00c00c00c00c00c00c00c00c00c00600600601001001001001001001001001000c00c00c00c00c00c00c00c00c00c00600600600600601001001001001001001001001000c00c00c00c00c00c00c00c00c00c0060060060060060060069e09df9de00202c02c02c02c02c0020000010010010010010010010020000009dd001001001001001001001001000000000000000000000000001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x20100000000000000000000000004030140800000000000000000000008040180902c0000000000000000100c060200a0300e000000000000002010060200b0340f0480000000004030180802c0d040120501600000008050200a0340f04814058180680000c060240c0381004814058180681c,0x9dc9db9da02e02e02e9d99d89d79d69d59d40120120149d39d29d10120120140140149d09cf9ce9cd9cc9cb9ca9c90ac00900e00e9c89c79c605200900e00e00e00e05b04f04f04f04f00e00e00e00e00e0119c59c49c39c29c19c09bf9be9bd9bc9bb9ba9b99b803300a00a00a05305305305305500a00a00a00a00a05205305305305305300a00a00a00a00a00901701701701701701701700a00a00a00a0090090099b70379b69b50370370670670670370370370440440440440290050050079b40190190190190190050050070070079b30190190190190190190050070070070070079b201901901901901901901900700700700700700700700600601b01b01b01b01b01b01b00700700700700700700700a00a9b19b09af0249ae9ad9ac0420240249ab0500500500300240240249aa0150150150150150150240060060059a90150150150150150150150060060050050059a89a701501501501501501501502400600500500500500500c00c00c01501501501501501501500600500500500500500500500c00c00c00600600600600600600600600500500500500500500500500700c00c00c0060060060060060060060060050050050050050050050050070070079a69a59a49a39a201d0209a19a099f99e99d03602002099c04204204204204202002002002099b01801801801801801801802000c00600600699a01801801801801801801801800c00600600600600601001001801801801801801801801801800600600600600600600601001000c00c00c00c00c00c00c00c00c01800600600600600600600600601001000c00c00c00c00c00c00c00c00c00600600600600600600600600600500501001000c00c00c00c00c00c00c00c00c00600600600600600600600600600500500500501001000c00c00c00c00c00c00c00c00c00600600600600600600600600600500500500500500599999800299799699599400200299302c02c02c02c02c002000000992001001001001001001001002000000000991001001001001001001001001000000000000000000000000000000000000001001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x100c00000000000000000000000000201006000000000000000000000040301408028000000000000000000080401c0902c0d00000000000000100c0501c0902c0d040000000000002010060240c0381104c15000000040401c090300e044130541706400008060200b0381004814058180681c,0x99004b04b05a98f98e98d02602e02e98c02602e02e02e03598b98a98998898798601201201298598498301201201201401498298198097f01201201401401401497e97d97c97b97a97997897797606500900900e97597497305200900900e00e00e05b04f04f04f04f00900e00e00e00e00e05b05b05b05b04f04f00e00e00e00e00e01101197297103c03c97096f03c03c03c05505505503300a00a00a05305305303c00a00a00a00a00a01b01b01b01b01b00a00a00a00a00a00a01701701701701701700a00a00a00a00a00900996e01701701701701701700a00a00a00a00a00900900900996d03796c06702902904404403702902902996b04404404402f02900500500796a01901901901901901900500500700700796901901901901901901901900500700700700700796896701901901901901901901902900700700700700700700700600600607501b01b01b01b01b01b00700700700700700700700a00a00600600600500500500500500500501b00700700700700700700a00a00a00a96696596402302496396296196003002402495f05005005005003002402402495e01501501501501501502400600600600595d01501501501501501501502400600600500500595c95b01501501501501501501501500600600500500500500500c00c00c00c01501501501501501501500600500500500500500500500c00c00c00c00600600600600600600600600500500500500500500500500700c00c00c00c00600600600600600600600600500500500500500500500500700700700c00c00c00c00600600600600600600600600500500500500500500500500700700700700795a00495995895795600200295502c02c02c02c002000000954008008008008008008002000000002953952001001001001001001001000000000000000000000001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0x800000000000000000000000000100c050000000000000000000000002010060200000000000000000000403014070240b00000000000000000804018080280c03800000000000100c050200a0340f0481400000000030140802c0d0401205016060000080501c0a0340f04413054170641b,0x95195094f04e06606604e06606606e06e94e94d94c01f01f02694b01f01f02602602694a94901f02602602602e02e94894794694594494301101201294294101101201201201294093f07601201201201201201407c07c07c07c0120120120120140140140ac06593e06506506593d93c03900900900904f05205200900900900900e03903903903900900900900e00e00e01c01c01c01c01c00900900e00e00e00e00e02202202202202200900900e00e00e00e00e01101103c93b03302a93a10802a02a02a93905505503302a00700700a01b01b01b01b01b00700700a00a00a93801b01b01b01b01b01b00700a00a00a00a00a93793601701701701701701700a00a00a00a00a00a00993593493301701701701701701700a00a00a00a00a00a00900900900500500501701701701701701701700a00a00a00a00a00900900900900993206702993193003702902992f04404404402f02902902901501501501501501501502900500500592e01901901901901901902900500500500500792d92c01901901901901901901902900500500500700700792b92a01901901901901901901901900500500500700700700700700600600600600607507501901901901900500500700700700700700700700600600600600600500500500500500500500500700700700700700700700a00a00600600600600600500500500500500500500500700700700700700700700a00a00a00a92900492892792600800292502c02c02c002002002924008008008008008002002002002923001001001001001001001002000000000000922921001001001001001001001000000000000000000000000000000000001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0x400000000000000000000000000000804000000000000000000000000100c0501c0000000000000000000002010060200a00000000000000000403014070240b0340000000000000080401c0902c0d040120000000002010070280c0381105016060000040401c090300e04413054170641b,0x92008d07b08d07b07b07a91f03d03803803d03803803804191e03803803804104104191d91c91b01601601691a01601601601601f91991801601601601f01f01f91791691501601601f01f01f01f02691491391291191005d00e01101105b05b00e01101101101107607605b0110110110110110120590590590590110110110110120120120310310310310110110110110120120120120120400400ac04004004090f05304002800a00a00990e05205203900a00a00900900901701701701701700a00900900900900990d01c01c01c01c01c00900900900900900e00e90c90b01c01c01c01c01c00900900900900900e00e00e00e90a90901c01c01c01c01c01c00900900900900e00e00e00e00e00e90802a90703c02a02a90690504403302a02a02a90490305505505501902a00700700701901901901901901902900700700700700790201b01b01b01b01b01b02900700700700700a00a90190001b01b01b01b01b01b01b02900700700700a00a00a00a0068ff07501b01b01b01b01b01b01b01b00700700700a00a00a00a00a00a00600500500500500500507401701701701700700700a00a00a00a00a00a00a00900600500500500500500500700700700700700700700a00a00a00a00a00a00a0090090090048fe8fd0040028fc02c02c02c0020020028fb8fa02c02c02c0020020020028f90010010010010010010020000000000008f80010010010010010010010020000000000000000008f78f6001001001001001001001000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0x3000000000000000000000000000804018000000000000000000000100c0501c0900000000000000000002010060200a03000000000000000403014070240c03811000000000100c050240b034100481505c00000030180802c0e04012050160601a,0x8f58f48f304b04b04b04b05a05a04b04b05a05a0780788f202602e02e02602e02e02e0358f102e02e02e0350350358f08ef02e02e03503503503503d8ee8ed0730120120128ec01201201201401407907c01201201401401401407907907901201401401401401601604a04a04a01201401401401401601601601605d05d05d05d05204c00900e00e04f05d00900e00e00e00e05b04f04c00e00e00e00e00e0118eb02202202202200e00e00e00e0110110118ea02202202202200e00e00e00e0110110110110118e98e803103103103103100e00e00e01101101101101101101202a10802a0288e704002a0280288e68e505305303402a00a00a00a01b01b01b01b01b01b00a00a00a00a00a8e401701701701701702a00a00a00a00a00a0098e38e201701701701701701702a00a00a00a00a0090090098e18e001701701701701701701700a00a00a00a0090090090090090050050748df01c01c01c01c01c01c01c00a00a00a00900900900900900900e00500500700700700700700701c01c01c01c00a00a00900900900900900900e00e00e8de0040028dd8dc8db0080020028da02c02c02c0020020020028d90010010010010010020000000000008d88d70010010010010010010020000000000000008d68d5001001001001001001001000000000000000000000000000000000001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0x3014000000000000000000000000804018080000000000000000000100c0501c0902c00000000000000002010060200a0300e0000000000008040200a0300e044140580000003014070280d03c120501606019,0x7b07a07a07b07a07a8d48d303803803803804104103803804104104104e8d203804104104104e04e04e8d101601601601601601601f01f8d001601601f01f01f01f0ab0ab01601f01f01f01f02602610710701601f01f01f01f02602602602607207205900e01101105b00e01101101101107605901101101101101201203103103101101101101201201201204804804801101101101201201201201201404804804804801101101201201201201201401401402802806502802803b8cf8ce05203902800a0090098cd8cc05205201700a0090090090090170170170170170170090090090090090098cb01c01c01c01c01c02800900900900900900e00e8ca8c901c01c01c01c01c01c00900900900900900e00e00e00e8c88c78c601c01c01c01c01c01c01c00900900900900e00e00e00e00e00e0070070078c502202202202202202202200900900900e00e00e00e00e00e0110118c40040028c38c20080020028c102c02c0080020020020010010010010010020020000000008c00010010010010010010020000000000000008bf8be0010010010010010010020000000000000000008bd8bc8bb0010010010010010010010000000000000000000000008ba0000000000000000000010010010020000000000000000000000000008b9000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[16],0x4000000000000000000000000001014070000000000000000000000404018080280000000000000000100c0501c0902c0d00000000000080401c0902c0d040120540000002010060280c0381104c1505c19,0x8b804b06e04b04b04b05a06e04b04b04b05a05a07802602602602e02e02602602e02e02e02e8b702602e02e02e02e0350358b602602e02e02e02e03503503503d0730120120120120120120120140730120120120140140140790a801201201401401401401404a04a01201201401401401401401601604a04a04a01201401401401401401601601601603903b8b503b03b03b8b48b305d03b0090090098b28b104f04c00900900900e00e01c01c01c01c01c00900900e00e00e00e8b002202202202202200900e00e00e00e00e0118af8ae02202202202202200900e00e00e00e00e0110110118ad8ac02202202202202202200e00e00e00e00e0110110110110118ab8aa8a98a803103103103103103100e00e00e00e0110110110110110120128a70028a600400200202c02c0080020020028a58a48a302c02c0020020000000008a20010010010010010020000000000000008a10010010010010010010020000000000000000008a089f89e001001001001001001002000000000000000000000000000000001001001001001001001000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[17],0x8060000000000000000000000002014070240000000000000000000804018080280c000000000000403018080280c038110500000002010060240b0381004c1505c18,0x770771040aa07707708d08d03d03d03503d03d03d03803503d03d03d03803803803503d03d03d03803803804104101401401401401601601401401601601601689d01401601601601601f01f0ab01401601601601601f01f01f01f08c08c01601601601601f01f01f01f02602689c89b07207289a04f05400e00e00e89989805900e00e00e00e01189789605b02200e00e00e01101101102202202202202200e00e01101101101101189503103103103100e00e01101101101101101201289489303103103103103100e01101101101101101201201201289289189088f04804804804804801101101101101101201201201201201488e00288d02c00200288c02c00800200200288b88a02c02c001002000000000889001001001001002000000000000000888887001001001001001002000000000000000000886885001001001001001001002000000000000000000000884883882881001001001001001001000000000000000000000000000880000000000000000001001001001001000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x3000000000000000000000000000c050200000000000000000000003014070240b000000000000403014070240b0340f048000000100c050200a0340f0481305818,0x10610687f04e04e04e04e04e04e06606604104e04e04e06606606e06e01f01f01f01f01f01f01f02601f01f01f01f02602602601f01f01f01f02602602602602e87e01f01f01f02602602602602e02e02e87d87c87b07387a05901101101187987801101101101101187787610501101101101101201203103103103101101101101201201201287504804804801101101101201201201201401487404804804804801101101201201201201401401401487387287104a04a04a04a01101201201201201401401401401401600202c00200287000800200200286f86e02c00800200000000000100100100100200000000000000086d00100100100100100200000000000000000086c86b00100100100100100200000000000000000000086a869868001001001001001001000000000000000000000000000000000867001001001001001001000000000000000000000000000000000000000000000000000000001001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[19],0x30180000000000000000000001010060200a000000000000002010060200a0300e04000000000080401c090300e0401305817,0x4b05a05a04b04b05a05a07807802602602602e02e02602602e02e02e03502602602e02e02e03503503502602602e02e02e03503503503d03d8668651050110120128640110120120120128630a801201201201201201486286104801201201201201401401486004a04a01201201201201401401401401685f04a04a04a01201201201401401401401601601685e85d06d06d06d01201201401401401401601601601601f00200200800200200285c85b00800200000000085a85902c001000000000000000858001001001001002000000000000000000857001001001001001002000000000000000000000856855001001001001001000000000000000000000000000854853852001001001001001001000000000000000000000000000000003000000000000000001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[20],0x1000000000000000000000000000301c0900000000000000000404018080280d03800000000080401c0902c0e0401205417,0x1040aa0aa07703d03d03d03503503d03d03d03803803503503d03d03d03803803804101401201401401401201401401401401685101401401401401601601685001401401401401601601601601f84f06d06d01401401401601601601601f01f01f84e08c08c01401401601601601601f01f01f01f02600200284d00200200284c84b00800200000000084a84984800100000000000000084700100100100200000000000000000084684500100100100100200000000000000000000084484300100100100100100000000000000000000000000084284184000100100100100100000000000000000000000000000000000083f83e001001001001001001000000000000000000000000000000000000000000000000000000001001001000000000000000000000000000000000000000,0⟩,
  ⟨[21],0x3014070240b0340f04413,0x200200200800200000000083d00800000000000000000100100100000000000000000000100100100200000000000000000000000100100100100000000000000000000000000000100100100100100000000000000000000000000000083c001001001001001000000000000000000000000000000000000001001001001001000000000000000000000000000000000000000,0⟩,
  ⟨[22],0x14070240b0340f04413,0x800200000000083b00800000000000000000100100100000000000000000000100100100200000000000000000000000100100100100000000000000000000000000083a001001001001000000000000000000000000000000839001001001001001000000000000000000000000000000000838837001001001001000000000000000000000000000000000000000,0⟩,
  ⟨[23],0x14070240b0340f04413,0x83600200000000083500800000000000000083483300100000000000000000000100100100100000000000000000000083200100100100000000000000000000000000083100100100100100000000000000000000000000000083082f00100100100100000000000000000000000000000000082e82d001001001001000000000000000000000000000000000000000,0⟩,
  ⟨[24],0x60200a0300e04012,0x800000000000000082c00100000000000000000000100100100000000000000000000000100100100000000000000000000000000082b00100100100000000000000000000000000000082a001001001001000000000000000000000000000000000829828001001001000000000000000000000000000000000000000,0⟩,
  ⟨[25],0x60200a0300e04012,0x827000000000000000826008000000000000000000001001001000000000000000000000825001001000000000000000000000000000824001001001000000000000000000000000000000823822001001001000000000000000000000000000000000821820001001001000000000000000000000000000000000000000,0⟩,
  ⟨[26],0xe,0x1000000000000000000000000000000000000000,0⟩,
  ⟨[27],0xe,0x1000000000000000000000000000000000000000,0⟩,
  ⟨[28],0xd,0x0,0⟩,
  ⟨[29],0xd,0x0,0⟩,
  ⟨[30],0xd,0x0,0⟩,
  ⟨[31],0xc,0x0,0⟩,
  ⟨[32],0xc,0x0,0⟩,
  ⟨[33],0xc,0x0,0⟩]
def gateData2 : Array RowGate := #[
  ⟨[10,10],0x80400000000000000000000000030140702400000000000000000008050200a0300f000000000000403014080280d03c12050000000000c0501c0a0300e0401305417,0x700700700700700701800600681f00600600500581e00600600500500500501500600600500500500500500500c00c03600c00c00c00681d03600c00c00c00600600681c03600c00c00c00600600600600603601800c00c00c00600600600600600600681b81a00c00c00c00c00600600600600600600600600502b03a01001003a01001000c00c03a03a01001000c00c00c00c02703601001000c00c00c00c00c00c81902703601001000c00c00c00c00c00c00c00c81804704701001000c00c00c00c00c00c00c00c00c00681781601001001001000c00c00c00c00c00c00c00c00c00600600681501001001001001000c00c00c00c00c00c00c00c00c006006006006006814008000008008000000000008008000000000000000813008001001000000000000000000812008008000000000000000000000000000811008002000000000000000000000000000000000810002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,10],0x403000000000000000000000000100c05020000000000000000000040401c0902c0e000000000000002014070280c0381104c00000000080501c0902c0e0401205016,0xa00a00900900701900700707400700700700780f01b00700700700700700a00601800600600680e03000600600600500580d03000600600600500500500503001500600600600500500500500500580c80b01900600600600500500500500500500500702002080a03600c00c00c03603600c00c00c00c00680903603600c00c00c00c00600600680803603600c00c00c00c00600600600600680703002b00c00c00c00c00600600600600600600680680502b00c00c00c00c00c00600600600600600600600600580480300c00c00c00c00c00c0060060060060060060060060050050050080000080080000000000080080000000000000001030080010000000000000000008020080000000000000000000000000008018000080000000000000000000000000000000007ff002000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,11],0x20000000000000000000000000008040180000000000000000000003014070280c00000000000000000c060200b034100480000000004030180902c0d0401205016,0xa0097fe00707400700700701900700700700700701d00600601d00600600600501d00600600600500500501d03000600600600500500500500501501500600600600500500500500500500503600c00c7fd03600c00c00c00c01d03600c00c00c00c0060067fc01d03600c00c00c00c0060060060067fb03602b00c00c00c00c0060060060060060067fa7f902b02b00c00c00c00c0060060060060060060060067f87f700c00c00c00c00c00c0060060060060060060060060050050020020000000080080000000000007f60080080000000000000000000ff0040080000000000000000000000007f50020080000000000000000000000000000007f47f30020020000000000000000000000000000000000007f2002000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,9],0x403000000000000000000000000100c06020000000000000000000080401c0902c0e000000000000002014070280c0381004c00000000080501c090300e0401305417,0x1101101101100a00a00a00a7f103400a00a0090097f001700a00a00900900900901500501500500500502f02f00500500500700702f02f0050050050070070070077ef0190050050050070070070070070077ee7ed01b00500500500700700700700700700a00a0240240300180060060060300180060060060060067ec0300300060060060060060050057eb0300300150060060060060050050050057ea0300150060060060060060050050050050050057e901500600600600600600600500500500500500500500500c00c0060060060060060060060050050050050050050050050070070080007e80080000000000080010000000000000000080080010000000000000000007e70080080010010000000000000000000007e67e50080000000000000000000000000000000007e47e3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,10],0x20000000000000000000000000008040180000000000000000000003018080280d000000000000001010060240b038100480000000008040180802c0d03c1205016,0x1101100a00a7e200a00a00901700a00a0090090090150050057e10240050050050077e002f00500500500700700702f0190050050050070070070070077df7de01b00500500500700700700700700700a0247dd0240060060300200060060060067dc0300300060060060060060057db0300300060060060060060050050057da0300300150060060060060060050050050050057d90300150060060060060060060050050050050050050057d800c0060060060060060060060050050050050050050050050077d70020080080000000080080000000000000080010000000000000000007d60080080010000000000000000000007d50080080000000000000000000000000000007d47d30020000000000000000000000000000000000007d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[12,11],0x20100000000000000000000002010060240b00000000000000000c050200a0340f044000000000003018080280c03c1105016,0xa00a00a00a00900902300502300500500502300500500500700702302f00500500500700700700701901900500500500700700700700700701d03000601d02000600600601d01d02000600600600600601d01d0300060060060060060050057d101d0300300060060060060060050050050057d00300150200060060060060060050050050050050057cf00c0060060060060060060060050050050050050050050057ce0020007cd0080020000000007cc0080080000000000000007cb0080080000000000000000000007ca0080080000000000000000000000000007c90080020020000000000000000000000000000000007c8000002000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,12],0x100c000000000000000000000000c050200b0000000000000000080401c0902c0e040000000000002014070240b0381004c15,0xa00a00a0090240050050230050050050077c70230050050050070070077c601901900500500500700700700700701d02401d02000600601d01d02000600600600601d01d02000600600600600600501d01d0300060060060060060050050057c50300150200060060060060060050050050050057c400c0150060060060060060060050050050050050050057c30027c20020020000007c10080020000000000007c00080020000000000000000007bf0080020000000000000000000000007be7bd0020020000000000000000000000000000007bc008002000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,8],0x404000000000000000000000000100c0501c000000000000000000080501c0902c0d000000000000003014080280c0381104c000000000c050200a0300e0441305416,0x1407601401401603b03b00e00e01c00e00e00e00e02200e00e00e00e01101100700703303300700700a03303300700700a00a00a7bb01b00700700a00a00a00a00a7ba03400700700a00a00a00a00a00a0097b901701700700a00a00a00a00a00a00900900902f02902902f0060050050057b802f0150050050050050057b702f02f0240050050050050050077b602f0190190050050050050050070070077b502f0060190750050050050050070070070070077b47b30060060050050050050050050070070070070070070077b200600600600500500500500500500700700700700700700700a00a7b100000002c0080000020027b00080010000000000000007af0080010010000000000000000007ae0080010010010000000000000000000007ad0080000000010000000000000000000000000007ac7ab0000000000000000000000000000000000000000000007aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,9],0x20000000000000000000000000008040180000000000000000000403018080280d000000000000002010060240b0340f04800000000080401c0902c0d0401205016,0x1401403900e03900e00e00e02200e00e00e00e01100701900700703303300700700a00a03303300700700a00a00a00a7a901b00700700a00a00a00a00a00a7a87a701700700700a00a00a00a00a00a00900902402902f00600500502f0060050050050057a602f0060050050050050050057a502f02f0050050050050050050070077a402f0060190050050050050050070070070077a30060060050050050050050050070070070070070077a200600600600500500500500500500700700700700700700700a0080000080000000027a10080000000000000007a000800100000000000000000079f00800100100000000000000000000079e00800000000100000000000000000000000079d79c00000000000000000000000000000000000000000079b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[13,10],0x20140000000000000000000002010070240c00000000000000100c050200b0340f044000000000404018080280c03c1104c15,0xe00e01c00e00e00e00e01900703300700700a79a02900700700a00a00a03301b00700700a00a00a00a00a79979801700700700a00a00a00a00a00a00902402400600502f00600500500502302f00600500500500500579702302f00600500500500500500500779602f02f00600500500500500500500700700779502f00600600500500500500500500700700700700779400600600600500500500500500500700700700700700700700200800800000079300800000000000010300800000000000000000079200800100000000000000000000079100800000000000000000000000000000079078f00800000000000000000000000000000000000078e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[13,11],0xc000000000000000000000100c050200a0000000000000000080401c090300e040000000000002014070280c0381104c15,0x1c00e00e03703700700703700700700a00a03703300700700a00a00a00a01b01b00700700a00a00a00a00a00a03000602300600500502302300600500500500502302300600500500500500500578d02302f00600500500500500500500700778c02f02000600500500500500500500700700700778b00600600600500500500500500500700700700700700700200000800200000000000400800000000000000078a004008000000000000000000000102004008000000000000000000000000000789002008000000000000000000000000000000000788787002000000000000000000000000000000000000000000786000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[13,12],0x400000000000000000000000080401c0a000000000000000004030180802c0d03c000000000001010060240b0341004814,0xe03700702900700700a78503700700700a00a00a78401b01b00700700a00a00a00a00a02403000600502302300600500500502302300600500500500500578302302300600500500500500500500778202f02000600500500500500500500700700778101900600600500500500500500500700700700700700200800200000000800200000000000078000400800000000000000000010200400800000000000000000000000077f00200800000000000000000000000000000077e77d00200000000000000000000000000000000000000077c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,13],0x30140800000000000000000002010070280c03c00000000000000c060200b0340f04814,0x2900700702900700700a00a77b01b00700700a00a00a00a02400603000600500577a023006005005005005779023023006005005005005005005778023020006005005005005005005007007777019019006006005005005005005005007007007007008002000776008002000000000004008002000000000000000775004004008000000000000000000000774004002008000000000000000000000000000773002002000000000000000000000000000000000000772771000000000000000000000000000000000000000000000000770000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,8],0x20000000000000000000000000008040180000000000000000000404018080280c000000000000003014070240b0341004800000000080501c0902c0e0401205016,0x2602605801105401101201203101101201201201200a03400a00a00976f03900a00900900976e01700a00900900900900976d03900a00900900900900900e00e76c01c00a00900900900900900e00e00e00e02f02902976b03300500500776a03300500500700700776903301900500700700700700776803301b00500700700700700700700a76703301b01b00700700700700700700a00a00a76676501b00500507400700700700700700a00a00a00a00a76476300500500500700700700700700700a00a00a00a00a00a00900800276200800200200200800100100000000000076100800100000000000000000076000800100100000000000000000000075f75e00100100100000000000000000000000000075d75c00800000000000000000000000000000000000000000075b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[14,9],0x10000000000000000000000000004030140000000000000000000002014070240b000000000000001010060200a0300f044000000000404018080280d03c1105016,0x2605d05d01101203101101201201200a00a03403400a00900975a03900a00900900900975903900a00900900900900900e75801c00a00900900900900900e00e00e02902f02900500575703300500500700775603300500500700700700775503300500500700700700700700775403301b00500700700700700700700a00a75375201b00500500700700700700700700a00a00a00a75175000500500500700700700700700700a00a00a00a00a00a00200800800200200800100000000000000800800000000000000000074f00800100000000000000000000074e74d00800100100000000000000000000000074c74b00100000000000000000000000000000000000000074a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[14,10],0x1010000000000000000000000100c060200a0000000000000000080501c0a0300e044000000000403014070240c0381004c15,0x1174901101201200a03400a00974803400a00900900974702a00a00900900900900974601c00a00900900900900900e00e02900502f02900500500703703300500500700700774503703300500500700700700700774403303300500500700700700700700700a74303301b00500500700700700700700700a00a00a74274101b00500500500700700700700700700a00a00a00a00a74000800200200800800000000000800100000000000000000800800000000000000000000073f73e00800100000000000000000000000073d73c00100000000000000000000000000000000000073b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,11],0x800000000000000000000000080401c09000000000000000004030180802c0d040000000000002010070240b0381004815,0x4f01273a00a73900a00900973803400a00900900900973701c00a00900900900900900e02902f00500503702f00500500700703703700500500700700700773603703300500500700700700700700773503301b00500500700700700700700700a00a73473301b00500500500700700700700700700a00a00a00a73200200800200000073100800200000000000073000800800000000000000000072f00800800000000000000000000000072e72d00800800000000000000000000000000000072c72b002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[14,12],0x4030180800000000000000000002014080280c03c000000000001010060200a0340f04414,0x3c03c00a00972a02a00a00900900901701700a00900900900900902900503702f00500500772903702f00500500700700772803702400500500700700700700772703301b00500500700700700700700700a72672501b00500500500700700700700700700a00a00a72472300800200072200200200000000072100800200000000000000072000800200000000000000000000071f71e00800200000000000000000000000000071d71c002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[14,13],0x10100600000000000000000001010060240c03800000000000000c0501c0a0300f04413,0xa02a00a00900900a00a00900900900902971b02900500571a02f00500500700771903702400500500700700700771871703702400500500700700700700700771601b01b00500500500700700700700700700a00a7150080027140020020000000040020020000000000007130040080020000000000000000007120040080020000000000000000000000000f8711008002002000000000000000000000000000000710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,14],0x80500000000000000000000008050200b034000000000000004040180902c0e04013,0xa00901700a00900900970f00570e02f00500500770d70c02400500500700700770b70a02f02400500500700700700700770901b01b00500500500700700700700700700a004708002002000707002002000000000706004002002000000000000000705004008002000000000000000000000704703008002002000000000000000000000000000702000000002000000000000000000000000000000000000701000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,7],0x20000000000000000000000000008040180000000000000000000804018080280c000000000000003014070240b03410048000000000c0501c0902c0d03c1104c15,0x3d03801401401401401601606d01401601601601f03900970000900e00e6ff00900e00e00e00e6fe04c00e00e00e00e00e0116fd04c03b00e00e00e00e0110110116fc6fb03100e00e00e00e01101101101101203302a02a6fa02a0070070076f903400700700700a00a6f801b01b00700700a00a00a00a6f703401702a00700a00a00a00a00a0096f603401701700700a00a00a00a00a0090090096f56f401701701701700a00a00a00a00a0090090090090096f36f26f100700700701c00a00a00a00a00900900900900900900e6f00080026ef0080020020026ee0010010000000000006ed0010010020000000000000006ec0010010010000000000000000000006eb0010010010020000000000000000000000006ea000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0x10000000000000000000000000004030140000000000000000000003014070240b000000000000002010060200a0300f04400000000080401c0902c0d03c1104c15,0x3d07301401401601401401601601603900900e6e900900e00e00e6e801c00e00e00e00e00e6e704c03b00e00e00e00e0110116e602202200e00e00e00e01101101101103302a03302a0070076e503400700700700a6e403400700700700a00a00a6e301b01b00700700a00a00a00a00a6e203401700700700a00a00a00a00a0090096e16e001701701700700a00a00a00a00a0090090090096df6de01700700700700a00a00a00a00a0090090090090090096dd0020080080020026dc0080010000000000006db0080010020000000000000006da0080080010000000000000000000006d90080010010010000000000000000000000006d86d70000010010000000000000000000000000000006d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0x20100000000000000000000001010060200a00000000000000000c0501c090300e040000000000403014080280c0381004c15,0x6d501404a01401601600903900900e00e6d404c00e00e00e00e6d304c03b00e00e00e00e0116d202200e00e00e00e00e01101101103302a00703302a0070070076d103400700700700a00a6d003400700700700a00a00a00a6cf6ce03400700700700a00a00a00a00a0096cd6cc01701700700700a00a00a00a00a0090090096cb6ca01700700700700a00a00a00a00a0090090090090096c90080020020080000000000006c80080000000000000000006c70080010000000000000000000006c60080080010000000000000000000000006c50080000010010000000000000000000000000006c40000000000000000000000000000000000000000000006c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0xc00000000000000000000000080501c09000000000000000004040180802c0d040000000000002010070240b0341004814,0x6c201401600900e6c103900e00e00e6c001c03b00e00e00e00e6bf00900e00e00e00e00e01101102a03302a00700703302a00700700700a03c02900700700700a00a00a6be03401b00700700700a00a00a00a00a6bd03401700700700700a00a00a00a00a0090096bc6bb01701700700700700a00a00a00a00a0090090090090020020080000000006ba0080000000000000006b90080000000000000000000006b80080080000000000000000000000006b70080000010000000000000000000000000006b66b50000000000000000000000000000000000000000006b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0x40000000000000000000000000030180800000000000000000003014070280c03c000000000001010060200b0340f04814,0x146b303b00e6b203903b00e00e00e6b102200e00e00e00e00e0116b002a00703c03300700700703c02900700700700a00a6af03c02900700700700a00a00a00a6ae03401700700700700a00a00a00a00a0096ad6ac01701700700700700a00a00a00a00a0090090090026ab0020000006aa0020000000000006a90080000000000000000006a86a70080000000000000000000000006a60080080000000000000000000000000000006a50020010000000000000000000000000000000000006a46a30000000000000000000000000000000000000000000000006a2000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,12],0x20100700000000000000000001010060200b03800000000000000c050200a0300e04413,0x4003b04003b00e00e01c00900e00e00e00e00e02a03c02a00700703c02900700700700a03c02900700700700a00a00a6a101b02900700700700a00a00a00a00a6a069f01701700700700700a00a00a00a00a00900900800200000400200000000069e00400200000000000000069d00400800000000000000000000069c00400800000000000000000000000000069b00200100000000000000000000000000000000069a699000000000000000000000000000000000000000000000698000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[15,13],0xc050000000000000000000000c050200b0380000000000000080401c090300e04013,0x4003b00e00900e00e00e00e02902a00769702900700700769603c02900700700700a00a69569403302900700700700a00a00a00a69369201701700700700700700a00a00a00a00a00900800200800200000000400400200000000000000400400200000000000000000069100400400800000000000000000000000069000400200800000000000000000000000000000068f00200000000000000000000000000000000000000000068e101000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[15,14],0x404000000000000000000000040401c0a034000000000000004030180802c0d04012,0x3b01c00e00e00e03703702900700768d03702900700700700a68c03703302900700700700a00a00a68b01b01b01b00700700700700a00a00a00a00a00400400200068a004002000000000004004002000000000000000689004004002000000000000000000000688004002008000000000000000000000000000687686002002000000000000000000000000000000000000685101000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,15],0x30140802c00000000000000003014080280d03c11,0x68402900768302900700700768268102900700700700a00a01b01b01b00700700700700a00a00a00a68000400267f00400200000067e67d00400200000000000067c67b00400200000000000000000067a679678002002000000000000000000000000677008002002000000000000000000000000000000000676675000000000000000000000000000000000000000000000,13⟩,
  ⟨[16,7],0x4030140000000000000000000002014060200a000000000000002010060200a0300e0400000000008040180902c0d03c1104c16,0x1f01f02602601f02602602602e05801167405401101101105401101101101201267301101101101201201201267201101101101201201201201401403402803400a00a00a03402800a00a00a00967101700a00a00a00900900967001701700a00a00900900900900966f03901c00a00a00900900900900900900e66e01c01c01c00a00900900900900900900e00e00e66d01c01c01c01c00900900900900900900e00e00e00e00e00800266c00200200266b00100000000000066a669001002000000000000000668001001001000000000000000000000667666001001001000000000000000000000000665664001000000000000000000000000000000000000663662000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[16,8],0x20100000000000000000000002010060200a00000000000000100c0501c0902c0d040000000000404018080280d03c1004c14,0x1f02601f02602602666105866005401101165f05401101101101265e05901101101101201201265d65c01101101101201201201201402803400a00a03402800a00a00a03403400a00a00a00900965b01700a00a00a00900900900965a01700a00a00a00900900900900900965901c01c00a00a00900900900900900900e00e65865701c01c01c00a00900900900900900900e00e00e00e00200800800200265600100000000000065500800100000000000000065400800100000000000000000000065365200100100100000000000000000000000065165000800100100000000000000000000000000000064f001000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[16,9],0xc00000000000000000000000080501c0900000000000000000804018080280c03c000000000003014070240b0380f04813,0x1f02602605401164e05401101101164d05901101101101201264c03101101101101201201201203400a03402800a00a03402800a00a00a00903402a00a00a00a00900900964b01700a00a00a00900900900900964a01c00a00a00a00900900900900900900e64964801c01c00a00a00900900900900900900e00e00e008002002008001000000000647008000000000000000646008000000000000000000000645008001000000000000000000000000644643008001001000000000000000000000000000642001000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,10],0x80000000000000000000000000030180800000000000000000403014070280c03c000000000002010060200a0340f04414,0x64102605401101164005901101101101263f03101101101101201201263e03402800a02a02800a00a00a03402a00a00a00a00900903403402a00a00a00a00900900900963d01701700a00a00a00900900900900900963c63b01c01c00a00a00a00900900900900900900e00e00800200800200000000800100000000000063a008000000000000000000639008000000000000000000000000638637001001000000000000000000000000000636635001000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0x10140700000000000000000002010060200b03800000000000000c050200a0300e04013,0x5463405d05401101163303101101101101201263202804002800a00a04002a00a00a00a00903402a00a00a00a00900900903401702a00a00a00a00900900900900963163001c01c00a00a00a00900900900900900900e00800200000800200000000062f00800200000000000000062e00400800000000000000000000062d00800800000000000000000000000000062c008001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0xc0600000000000000000000010060200a03400000000000000c0501c0902c0e04012,0x62b05401162a03101101101101203c02a02800a03c03c02a00a00a00a03c03c02a00a00a00a00900903401702a00a00a00a00900900900962901701700a00a00a00a009009009009009009628008002627008002000000626002002000000000000625008002000000000000000000624004002000000000000000000000000623622001002000000000000000000000000000000621000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[16,13],0x404000000000000000000000080401c0a034000000000000008040180902c0e04013,0x5402201101101102a02802a02a00a00a03c03c02a00a00a00a00962003c03402a00a00a00a00900900961f01701701700a00a00a00a00900900900900961e00261d00800200000400200200000000061c00400200200000000000000061b00400800200000000000000000000061a619004008002000000000000000000000000000618002000002000000000000000000000000000000000000617616000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[16,14],0x300000000000000000000000030180903000000000000000003014080280d03c12,0x2201101103c02a00a61503c02a00a00a00a61403c03402a00a00a00a00900961301701701700a00a00a00a00900900900961200400261100200200000061000400200200000000000060f00400200200000000000000000060e60d00800800200000000000000000000000060c00200100200000000000000000000000000000000060b60a000000000000000000000000000000000000000000000000,12⟩,
  ⟨[16,15],0x20100702800000000000000002010070280c03c11,0x60902a60802a00a00a60760602a00a00a00a00901701701700a00a00a00a0090090096050046040020020006036020020020000000006016005ff0020020000000000000005fe5fd5fc0020020000000000000000000005fb0080020010020000000000000000000000000000005fa5f9000000000000000000000000000000000000000000000,13⟩,
  ⟨[16,16],0x1010060280000000000000000000c060240b03811,0x5f85f75f602a00a5f55f402a00a00a00a5f301700700a00a00a00a00a0090090040020025f20040020020000005f15f00040020020000000000005ef5ee0040020020000000000000000005ed0080020000000000000000000000000000000000d85ec001000000000000000000000000000000000000000000,14⟩,
  ⟨[17,6],0x30140000000000000000000002010060200a00000000000000100c0501c0a02c0e04400000000040401c0902c0d03c1105015,0x3503503503503503503d03d0120125eb0120120140580120120140140145ea0120120140140140160165e901201201401401401601601601603b00900900903b00900900900901c00900900900900e00e5e801c02800900900900e00e00e00e04c02200900900900e00e00e00e00e0115e704c02202200900900e00e00e00e00e0110110115e65e502202202202200900e00e00e00e00e0110110110110110020080020020020010010010020000000005e40010010020000000000000005e30010010010020000000000000000005e20010010010010000000000000000000000005e15e00010010010010000000000000000000000000005df0000010000000000000000000000000000000000000000005de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[17,7],0x10000000000000000000000100c0501c0a00000000000000100c0501c0902c0d03c000000000404018080280c0381004814,0x3503503503d0a90a90120120580120120140140580120120140140140165dd5dc01201201401401401601601603b00a00900902800900900900903902800900900900900e5db01c00900900900900e00e00e5da01c00900900900900e00e00e00e00e5d902202200900900900e00e00e00e00e0110115d802202202200900900e00e00e00e00e0110110110110025d70080020025d60010020000000005d50010010000000000000005d40010010020000000000000000005d30010010010000000000000000000000005d20010010010020000000000000000000000000005d1000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[17,8],0xc00000000000000000000000080401c0900000000000000000804018080280c03c000000000003014080280c0380f04813,0x350350350a90120580120120145d00580120120140140145cf5ce01201201401401401601600a00902800900900903902800900900900903902800900900900900e00e5cd01c00900900900900e00e00e00e5cc02200900900900900e00e00e00e00e0115cb5ca02202200900900900e00e00e00e00e0110110110080020020080000000000005c90080010000000000000005c80080080020000000000000000005c75c60010010000000000000000000000005c55c40010010010000000000000000000000000005c30000010030000000000000000000000000000000005c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[17,9],0x80000000000000000000000000030180800000000000000000403014070280b038000000000002010060200b0340f04412,0x350350580120125c10580120120140145c05bf01201201401401401600a02800900902802800900900903902800900900900900e5be03902800900900900900e00e00e01c01c00900900900900e00e00e00e00e5bd5bc02200900900900900e00e00e00e00e0110110080020080000000000080000000000000000080000000000000000000005bb0080080000000000000000000000005ba5b90010010000000000000000000000000005b80010000010030000000000000000000000000000005b7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[17,10],0x40000000000000000000000000000140700000000000000000002010060200b03800000000000100c060200a0300e04013,0x355b60580120120145b501201201201401401402800902802800900902802800900900900903902800900900900900e00e03901c02800900900900900e00e00e00e5b45b302202200900900900900e00e00e00e00e0110020020000005b20080000000000005b10080000000000000000005b00080000000000000000000000005af0080010000000000000000000000000005ae0010000010000000000000000000000000000005ad0000000000000000000000000000000000000000000005ac000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[17,11],0xc0600000000000000000000010060200a03400000000000000c0501c090300e04013,0x720580125ab01201201201401404002802800904004002800900900904003902800900900900900e03901c02800900900900900e00e00e5aa01c01c00900900900900900e00e00e00e00e5a90020005a80020000000005a70020000000000000005a60080000000000000000000005a50080080000000000000000000000000005a40080010000000000000000000000000000000005a30000000000000000000000000000000000000000000005a209d000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[17,12],0x8050000000000000000000000c0501c090300000000000000080401c0902c0d03c11,0x5a10585a001201201201404002802804002802800900904004002800900900900903901c02800900900900900e00e59f01c00a00900900900900900e00e00e00e00800259e00200000059d59c00200000000000059b59a00200000000000000000059959800800000000000000000000000059700800100000000000000000000000000000059600200000000000000000000000000000000000000009d000000000000000000000000000000000000000000000000,10⟩,
  ⟨[17,13],0x403000000000000000000000000401809030000000000000004030180802c0d03c12,0x5d03101201259502802800904002802800900900959404003900900900900900900e59301c01c00a00900900900900900e00e00e00200800200000400400200000000000400400200000000000000059200400400200000000000000000000059100400800800000000000000000000000000059000100200000000000000000000000000000000000006858f000000000000000000000000000000000000000000000000,11⟩,
  ⟨[17,14],0x20140802c00000000000000002014070240c03811,0x3402858e03402800900958d04001702800900900900958c01c01c00a00900900900900900e00e00400258b00400200000000400400200000000000000400400200000000000000000058a004008002000000000000000000000000589001002000000000000000000000000000000000068068000000000000000000000000000000000000000000000,12⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,15],0x10100702800000000000000000010060200b03410,0x58858758602800958558458302800900900958201c01c00a00900900900900900e58100400200058000400200000000057f00400200000000000000057e57d00200200000000000000000000000800100200000000000000000000000000000057c57b000000000000000000000000000000000000000000,13⟩,
  ⟨[17,16],0xc0501c090300f,0x57a00400257900400200000057800400200000000000057700200200000000000000000000800200000000000000000000000000000008b001000000000000000000000000000000000000000,14⟩,
  ⟨[17,17],0x40402000000000000000000008050200b0340f,0x3c57603c02800901700a00a00a00900900900957500457457300400200057257157000400200000000056f56e56d56c00200200000000000000056b00400100200000000000000000000000000006c068000000000000000000000000000000000000000,15⟩,
  ⟨[18,6],0x2010000000000000000000000100c050180800000000000000100c0501c0902c0d03c0000000004040180802c0d03c1004413,0x3804103804104104e01401401601601401601601601f01601601601f01f01f01601601601f01f01f01f02656a00900900e03b00900e00e00e04c00900e00e00e00e01156902200e00e00e00e01101101156802200e00e00e00e01101101101101156705903100e00e00e01101101101101101201256603103103100e00e01101101101101101201201201200256500200200256400100200000000000100100200000000000000056300100100100200000000000000000056256100100100100000000000000000000000056055f00100100100100000000000000000000000000055e001000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[18,7],0xc0000000000000000000000008040180800000000000000000804018080280c038000000000002014070240c0380f04012,0x3804104101401601401601601655d01601601601f01f01401601601601f01f01f01f00900900900900e00e03b00900e00e00e00e04c00900e00e00e00e01101155c00900e00e00e00e01101101101155b03100e00e00e00e01101101101101101255a03103100e00e00e011011011011011012012012002002001002000000000559001000000000000000001001002000000000000000000558557001001000000000000000000000000556555001001001000000000000000000000000000554001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[18,8],0x80000000000000000000000000030140700000000000000000804018080280c038000000000002010070240c0380f04012,0x3804101401601601401601601601f01401601601601f01f01f03b00955300900900e55203b00900e00e00e55104c00900e00e00e00e01155004c00900e00e00e00e01101101154f02200900e00e00e00e01101101101101154e54d03100e00e00e00e01101101101101101201200200200100000000054c00800000000000000054b00800100000000000000000054a549001001000000000000000000000000548547008001001000000000000000000000000000546001001001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[18,9],0x40000000000000000000000000000100600000000000000000403014070240b034000000000002010060200a0300e04012,0x3854501601601601401601601601f01f03b54400900954303b00900e00e54203b00900e00e00e00e54104c00900e00e00e00e01101154002200900e00e00e00e01101101101153f53e00900e00e00e00e01101101101101101200800200800200000053d00100000000000053c00800000000000000000053b00800000000000000000000000053a008001000000000000000000000000000539001001001000000000000000000000000000000538001000000000000000000000000000000000000000000537000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[18,10],0xc0600000000000000000002010060200a03400000000000100c0501c090300e04012,0xa853601653501401601601601f03900906503b00900e06503b00900e00e00e04c03b00900e00e00e00e01104c02800900e00e00e00e01101101153402202200900e00e00e00e01101101101101100200800200000800200000000053300800000000000000053200800000000000000000000053153000100000000000000000000000000052f52e00100100000000000000000000000000000052d52c00100000000000000000000000000000000000000000052b000000000000000000000000000000000000000000000000,8⟩,
  ⟨[18,11],0x804018080280c03810,0x8002008002000000002002000000000000004002000000000000000000008008000000000000000000000000008001000000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[18,12],0x4018080280c03810,0x52a008002000529002002000000000528002002000000000000000527004002000000000000000000000526001002000000000000000000000000000525001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[18,13],0x3014070240b0340f,0x524002002004002002000000004002002000000000000004002002000000000000000000004008002000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[18,14],0x2010060200a03410,0x52300452200200200000400200200000000000400200200000000000000000800200200000000000000000000000100100100000000000000000000000000000006c000000000000000000000000000000000000000000000,12⟩,
  ⟨[18,15],0xc060200a0300f,0x52100200252051f00200200000051e51d00200200000000000051c51b00200200000000000000000000100100200000000000000000000000000006c000000000000000000000000000000000000000000,13⟩,
  ⟨[18,16],0xc0501c090300f,0x51a004002519004002002000518004002002000000000517004002002000000000000000008002000000000000000000000000000000516001000000000000000000000000000000000000000,14⟩,
  ⟨[18,17],0x4018090300f,0x51500400200251400400200200000051351200400200200000000000000400800200000000000000000000000000006c06c000000000000000000000000000000000000000,15⟩,
  ⟨[18,18],0x40180802c0e,0x51151000400250f50e00400200200050d50c00400200200000000050b00200000000000000000000000000050a001000000000000000000000000000000000000,16⟩]
def gateData6 : Array RowGate := #[
  ⟨[19,6],0x10060200a0300e04012,0x2000000000001000000000000000001002000000000000000000001001002000000000000000000000001001001000000000000000000000000000001001001002000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[19,7],0xc0501c0902c0d03c11,0x2000000000000000000001002000000000000000000000001001000000000000000000000000000001001002000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[19,8],0xc0501c0902c0d03c11,0x1000000000000000000001002000000000000000000000001001000000000000000000000000000001001001000000000000000000000000000000000003001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[19,9],0x804018080280c03810,0x1000000000000000000000000000001001000000000000000000000000000000000003001000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[19,10],0x4018080280c03810,0x2000000000008000000000000000008000000000000000000000008000000000000000000000000000001001000000000000000000000000000000509000003000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[19,11],0x4018080280c03810,0x508002000000507002000000000000506002000000000000000000008008000000000000000000000000008001000000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[19,12],0x3014070240b0340f,0x8002000505002000000000504002000000000000000503002000000000000000000000008001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[19,13],0x14070240b03410,0x4008002000000004004002000000000000004004002000000000000000000004008002000000000000000000000000001001000000000000000000000000000000000068001000000000000000000000000000000000000000000,11⟩,
  ⟨[19,14],0x60200a0300f,0x4008002000000000004004002000000000000000004002002000000000000000000000001001000000000000000000000000000000068001000000000000000000000000000000000000000,12⟩,
  ⟨[19,15],0xc0501c090300f,0x5020040025010040020000005000040020000000000004ff0020020000000000000000000080010020000000000000000000000000004fe4fd000000000000000000000000000000000000000,13⟩,
  ⟨[19,16],0x4018090300f,0x4fc0040020004fb0040020000000004fa4f90020020000000000000004f800100200000000000000000000000000008b08b001000000000000000000000000000000000000,14⟩,
  ⟨[19,17],0x40180802c0e,0x4f74f60040024f54f40040020000004f34f2002002000000000000008001002000000000000000000000000068000000000000000000000000000000000000000,15⟩,
  ⟨[19,18],0x1018080280d,0x44f14f00040040020004ef4ee004002002000000000004002000000000000000000000000001000000000000000000000000000000000000,16⟩,
  ⟨[19,19],0x1014070280d,0x44ed4ec0040040024eb4ea0040020020000004e94e80020000000000000000000004e7001000000000000000000000000000000000,17⟩,
  ⟨[20,5],0x10060200a0300e04012,0x20000000000020000000000000000010020000000000000000000010010020000000000000000000000010010010000000000000000000000000004e6001001001000000000000000000000000000000000000001001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[20,6],0xc0501c0902c0d03c11,0x2000000000000000000001002000000000000000000000001001000000000000000000000000000001001001000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩]
def gateData7 : Array RowGate := #[
  ⟨[20,7],0xc0501c0902c0d03c11,0x10000000000000000000010020000000000000000000000010010000000000000000000000000000010010010000000000000000000000000000004e5000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[20,8],0x4018080280c03810,0x1000000000000000000000001000000000000000000000000000001001000000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[20,9],0x4018080280c03810,0x20000000000080000000000000000080000000000000000000000080000000000000000000000000000010010000000000000000000000000000000010010010000000000000000000000000000000004e4000000000000000000000000000000000000000000000,7⟩,
  ⟨[20,10],0x4018080280c03810,0x80020000004e30020000000000004e20080000000000000000004e10010000000000000000000000004e00010000000000000000000000000000004df0010010000000000000000000000000000000004de4dd000000000000000000000000000000000000000000,8⟩,
  ⟨[20,11],0x3014070240b0340f,0x8002000008002000000000002002000000000000000008002000000000000000000000008001000000000000000000000000000001001000000000000000000000000000000000001001000000000000000000000000000000000000000,9⟩,
  ⟨[20,12],0x14070240b0340f,0x4dc0080020000004db0020020000000000004da0020020000000000000000004d90010020000000000000000000000004d8001002000000000000000000000000000000000001000000000000000000000000000000000000000,10⟩,
  ⟨[20,13],0x10060200a0300e,0x4002002000004002002000000000004002002000000000000000004002002000000000000000000000001001000000000000000000000000000000000001000000000000000000000000000000000000,11⟩,
  ⟨[20,14],0x501c090300f,0x40020020000000040020020000000000000080020020000000000000000000010010020000000000000000000000000001004d7000001000000000000000000000000000000000,12⟩,
  ⟨[20,15],0x404020000000000000000000080501c0a0340f,0x4d64d54d40540114d300e0110110110110120124d20044d14d00020020004cf4ce0020020000000004cd4cc4cb0020020000000000000004ca0080010010020000000000000000000000001004c9000000000000000000000000000000000000000,13⟩,
  ⟨[20,16],0x20180802c0e,0x20024c80040020020000004c70040020020000000000000080020000000000000000000000000004c6001000000000000000000000000000000000000,14⟩,
  ⟨[20,17],0x1018080280d,0x24c54c40040020020004c34c20040020020000000000080020000000000000000000000004c1000000000000000000000000000000000000,15⟩,
  ⟨[20,18],0x1014070280d,0x44c04bf0040020024be4bd0040020020000004bc0020000000000000000000000004bb001000000000000000000000000000000000,16⟩,
  ⟨[20,19],0x1010070280d,0x4ba4b94b80040024b74b64b50040020020004b44b30020000000000000000000004b24b1001000000000000000000000000000000,17⟩,
  ⟨[20,20],0xc060240d,0x4b04af0044ae4ad4ac0040020024ab4aa4a90020000000000000004a84a7001000000000000000000000000000000,18⟩,
  ⟨[21,5],0xc0501c0902c0d03c11,0x20000000000000000000010020000000000000000000000010010000000000000000000000000000010010010000000000000000000000000000004a6001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[21,6],0x501c0902c0d03c11,0x1000000000000000000001002000000000000000000000001001000000000000000000000000000001001001000000000000000000000000000000000001001002000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩]
def gateData8 : Array RowGate := #[
  ⟨[21,7],0x4018080280c03810,0x2000000000000000000000001000000000000000000000000000001001000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[21,8],0x4018080280c03810,0x1000000000000000000000001000000000000000000000000000001001000000000000000000000000000000001001001000000000000000000000000000000000000000001000000000000000000000000000000000000000,6⟩,
  ⟨[21,9],0x4018080280c03810,0x20000000000080000000000000000080000000000000000000004a50000000000000000000000000000010010000000000000000000000000000004a40010010000000000000000000000000000000004a3000000001000000000000000000000000000000000000,7⟩,
  ⟨[21,10],0x14070240b0340f,0x20000000000000080000000000000000000080000000000000000000000000010000000000000000000000000000004a20010000000000000000000000000000000004a1000000000000000000000000000000000000000000,8⟩,
  ⟨[21,11],0x14070240b0340f,0x4a000200000000049f00200000000000000000800200000000000000000000000800100000000000000000000000000000100100000000000000000000000000000000049e001000000000000000000000000000000000000000,9⟩,
  ⟨[21,12],0x10060200a0300e,0x49d00200000049c00200000000000000200200000000000000000000800200000000000000000000000000100200000000000000000000000000000049b000000000000000000000000000000000000000,10⟩,
  ⟨[21,13],0x10060200a0300e,0x4002002000004004002000000000004002002000000000000000004002002000000000000000000000001001000000000000000000000000000000001001000000000000000000000000000000000000,11⟩,
  ⟨[21,14],0x501c0902c0d,0x4008002000000004002002000000000000004002002000000000000000000001002000000000000000000000000000001001000000000000000000000000000000000,12⟩,
  ⟨[21,15],0x20180802c0e,0x200049a002002000000000499002002000000000000000008001002000000000000000000000000498000001000000000000000000000000000000000,13⟩,
  ⟨[21,16],0x1018080280d,0x249749600200200000049549400200200000000000000100200000000000000000000000008b000000000000000000000000000000000000,14⟩,
  ⟨[21,17],0xa,0x0,15⟩,
  ⟨[21,18],0xa,0x0,16⟩,
  ⟨[21,19],0xa,0x0,17⟩,
  ⟨[21,20],0x9,0x0,18⟩,
  ⟨[21,21],0x9,0x0,19⟩,
  ⟨[22,5],0x501c0902c0d03c11,0x2000000000000000000001002000000000000000000000001001000000000000000000000000000493001001000000000000000000000000000000492001001001000000000000000000000000000000000000000000001000000000000000000000000000000000000000,3⟩]
def gateData9 : Array RowGate := #[
  ⟨[22,6],0x4018080280c03810,0x2000000000000000000000001000000000000000000000000000001001000000000000000000000000000000001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[22,7],0x4018080280c03810,0x1000000000000000000000001000000000000000000000000000001001000000000000000000000000000000491001002000000000000000000000000000000000490000000000000000000000000000000000000000000000,5⟩,
  ⟨[22,8],0x14070240b0340f,0x100000000000000000000000000000000100100000000000000000000000000000000048f001000000000000000000000000000000000000000,6⟩,
  ⟨[22,9],0x14070240b0340f,0x200000000000000200000000000000000000100000000000000000000000000100000000000000000000000000000000100100000000000000000000000000000000048e001001000000000000000000000000000000000000,7⟩,
  ⟨[22,10],0x14070240b0340f,0x200200000000048d00200000000000000048c00200000000000000000000048b00100000000000000000000000000048a001000000000000000000000000000000000489001001000000000000000000000000000000000000,8⟩,
  ⟨[22,11],0x10060200a0300e,0x2002000000002002000000000000002002000000000000000000001002000000000000000000000000001001000000000000000000000000000000001001000000000000000000000000000000000000,9⟩,
  ⟨[22,12],0x501c0902c0d,0x2002000000000002002000000000000000002002000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[22,13],0xb,0x0,11⟩,
  ⟨[22,14],0xb,0x0,12⟩,
  ⟨[22,15],0xa,0x0,13⟩,
  ⟨[22,16],0xa,0x0,14⟩,
  ⟨[22,17],0xa,0x0,15⟩,
  ⟨[22,18],0xa,0x0,16⟩,
  ⟨[22,19],0x9,0x0,17⟩,
  ⟨[22,20],0x9,0x0,18⟩,
  ⟨[22,21],0x9,0x0,19⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,22],0x8,0x0,20⟩,
  ⟨[23,5],0x4018080280c03810,0x2000000000000000000000001000000000000000000000000000001001000000000000000000000000000000488001001000000000000000000000000000000000487001001000000000000000000000000000000000000000,3⟩,
  ⟨[23,6],0x14070240b0340f,0x1000000000000000000000000000000001001000000000000000000000000000000000001001000000000000000000000000000000000000000,4⟩,
  ⟨[23,7],0x14070240b0340f,0x1000000000000000000000000000000001001000000000000000000000000000000000000001000000000000000000000000000000000000000,5⟩,
  ⟨[23,8],0x14070240b0340f,0x1000000000000000000000000000000001001000000000000000000000000000000000486001001000000000000000000000000000000000000,6⟩,
  ⟨[23,9],0xc,0x0,7⟩,
  ⟨[23,10],0xc,0x0,8⟩,
  ⟨[23,11],0xb,0x0,9⟩,
  ⟨[23,12],0xb,0x0,10⟩,
  ⟨[23,13],0xb,0x0,11⟩,
  ⟨[23,14],0xa,0x0,12⟩,
  ⟨[23,15],0xa,0x0,13⟩,
  ⟨[23,16],0xa,0x0,14⟩,
  ⟨[23,17],0xa,0x0,15⟩,
  ⟨[23,18],0x9,0x0,16⟩,
  ⟨[23,19],0x9,0x0,17⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,20],0x9,0x0,18⟩,
  ⟨[23,21],0x8,0x0,19⟩,
  ⟨[23,22],0x8,0x0,20⟩,
  ⟨[23,23],0x8,0x0,21⟩,
  ⟨[24,5],0xd,0x0,3⟩,
  ⟨[24,6],0xd,0x0,4⟩,
  ⟨[24,7],0xc,0x0,5⟩,
  ⟨[24,8],0xc,0x0,6⟩,
  ⟨[24,9],0xc,0x0,7⟩,
  ⟨[24,10],0xb,0x0,8⟩,
  ⟨[24,11],0xb,0x0,9⟩,
  ⟨[24,12],0xb,0x0,10⟩,
  ⟨[24,13],0xa,0x0,11⟩,
  ⟨[24,14],0xa,0x0,12⟩,
  ⟨[24,15],0xa,0x0,13⟩,
  ⟨[24,16],0xa,0x0,14⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,17],0x9,0x0,15⟩,
  ⟨[24,18],0x9,0x0,16⟩,
  ⟨[24,19],0x9,0x0,17⟩,
  ⟨[24,20],0x8,0x0,18⟩,
  ⟨[24,21],0x8,0x0,19⟩,
  ⟨[24,22],0x8,0x0,20⟩,
  ⟨[24,23],0x8,0x0,21⟩,
  ⟨[24,24],0x7,0x0,22⟩,
  ⟨[25,4],0xd,0x0,2⟩,
  ⟨[25,5],0xd,0x0,3⟩,
  ⟨[25,6],0xc,0x0,4⟩,
  ⟨[25,7],0xc,0x0,5⟩,
  ⟨[25,8],0xc,0x0,6⟩,
  ⟨[25,9],0xb,0x0,7⟩,
  ⟨[25,10],0xb,0x0,8⟩,
  ⟨[25,11],0xb,0x0,9⟩]
def gateData13 : Array RowGate := #[
  ⟨[25,12],0xa,0x0,10⟩,
  ⟨[25,13],0xa,0x0,11⟩,
  ⟨[25,14],0xa,0x0,12⟩,
  ⟨[25,15],0xa,0x0,13⟩,
  ⟨[25,16],0x9,0x0,14⟩,
  ⟨[25,17],0x9,0x0,15⟩,
  ⟨[25,18],0x9,0x0,16⟩,
  ⟨[25,19],0x8,0x0,17⟩,
  ⟨[25,20],0x8,0x0,18⟩,
  ⟨[25,21],0x8,0x0,19⟩,
  ⟨[25,22],0x8,0x0,20⟩,
  ⟨[25,23],0x7,0x0,21⟩,
  ⟨[25,24],0x7,0x0,22⟩,
  ⟨[25,25],0x7,0x0,23⟩,
  ⟨[26,4],0xd,0x0,2⟩,
  ⟨[26,5],0xc,0x0,3⟩]
def gateData14 : Array RowGate := #[
  ⟨[26,6],0xc,0x0,4⟩,
  ⟨[26,7],0xc,0x0,5⟩,
  ⟨[26,8],0xb,0x0,6⟩,
  ⟨[26,9],0xb,0x0,7⟩,
  ⟨[26,10],0xb,0x0,8⟩,
  ⟨[26,11],0xa,0x0,9⟩,
  ⟨[26,12],0xa,0x0,10⟩,
  ⟨[26,13],0xa,0x0,11⟩,
  ⟨[26,14],0xa,0x0,12⟩,
  ⟨[26,15],0x9,0x0,13⟩,
  ⟨[26,16],0x9,0x0,14⟩,
  ⟨[26,17],0x9,0x0,15⟩,
  ⟨[26,18],0x8,0x0,16⟩,
  ⟨[26,19],0x8,0x0,17⟩,
  ⟨[26,20],0x8,0x0,18⟩,
  ⟨[26,21],0x8,0x0,19⟩]
def gateData15 : Array RowGate := #[
  ⟨[26,22],0x7,0x0,20⟩,
  ⟨[27,4],0xc,0x0,2⟩,
  ⟨[27,5],0xc,0x0,3⟩,
  ⟨[27,6],0xc,0x0,4⟩,
  ⟨[27,7],0xb,0x0,5⟩,
  ⟨[27,8],0xb,0x0,6⟩,
  ⟨[27,9],0xb,0x0,7⟩,
  ⟨[27,10],0xa,0x0,8⟩,
  ⟨[27,11],0xa,0x0,9⟩,
  ⟨[27,12],0xa,0x0,10⟩,
  ⟨[27,13],0xa,0x0,11⟩,
  ⟨[27,14],0x9,0x0,12⟩,
  ⟨[27,15],0x9,0x0,13⟩,
  ⟨[27,16],0x9,0x0,14⟩,
  ⟨[27,17],0x8,0x0,15⟩,
  ⟨[27,18],0x8,0x0,16⟩]
def gateData16 : Array RowGate := #[
  ⟨[27,19],0x8,0x0,17⟩,
  ⟨[28,4],0xc,0x0,2⟩,
  ⟨[28,5],0xc,0x0,3⟩,
  ⟨[28,6],0xb,0x0,4⟩,
  ⟨[28,7],0xb,0x0,5⟩,
  ⟨[28,8],0xb,0x0,6⟩,
  ⟨[28,9],0xa,0x0,7⟩,
  ⟨[28,10],0xa,0x0,8⟩,
  ⟨[28,11],0xa,0x0,9⟩,
  ⟨[28,12],0xa,0x0,10⟩,
  ⟨[28,13],0x9,0x0,11⟩,
  ⟨[28,14],0x9,0x0,12⟩,
  ⟨[28,15],0x9,0x0,13⟩,
  ⟨[28,16],0x8,0x0,14⟩,
  ⟨[29,4],0xc,0x0,2⟩,
  ⟨[29,5],0xb,0x0,3⟩]
def gateData17 : Array RowGate := #[
  ⟨[29,6],0xb,0x0,4⟩,
  ⟨[29,7],0xb,0x0,5⟩,
  ⟨[29,8],0xa,0x0,6⟩,
  ⟨[29,9],0xa,0x0,7⟩,
  ⟨[29,10],0xa,0x0,8⟩,
  ⟨[29,11],0xa,0x0,9⟩,
  ⟨[29,12],0x9,0x0,10⟩,
  ⟨[29,13],0x9,0x0,11⟩,
  ⟨[30,4],0xb,0x0,2⟩,
  ⟨[30,5],0xb,0x0,3⟩,
  ⟨[30,6],0xb,0x0,4⟩,
  ⟨[30,7],0xa,0x0,5⟩,
  ⟨[30,8],0xa,0x0,6⟩,
  ⟨[30,9],0xa,0x0,7⟩,
  ⟨[30,10],0xa,0x0,8⟩,
  ⟨[31,4],0xb,0x0,2⟩]
def gateData18 : Array RowGate := #[
  ⟨[31,5],0xb,0x0,3⟩,
  ⟨[31,6],0xa,0x0,4⟩,
  ⟨[31,7],0xa,0x0,5⟩,
  ⟨[32,4],0xb,0x0,2⟩,
  ⟨[11,10,10],0x2010070000000000000000000000c0501c0a03400000000000000003018080280c03c11,0x2702702702000600601801800600600600600648502702b02702702b02b02b02703a02b00c00c00c00c03a04701e02b00c00c00c00c00c00c48401801001000c00c00c00c00c00c00c00c0060080020020ff004002002002002483004002002002002000000482002002002000000000000000000008002002000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[11,11,10],0x100c06000000000000000000000080401c0a03000000000000000002014070280c03810,0x48102703600601800c00600600600604604604604602b02b04604603a02b02b00c00c04603a04701e02b00c00c00c00c00c01e01001001000c00c00c00c00c00c00c00c00400248000400200200200400400200200200200047f00400200200200200000000000047e002002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[11,11,11],0x80400000000000000000000004030180902c00000000000000002010060240c03810,0x47d02700c00600600604604604602b47c04604602b02b00c47b04603a01e00c00c00c00c00c01e01e01001000c00c00c00c00c00c00c00400400400400200200400400200200200200400400400200200200000000047a004004002002000000000000000000000002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[12,10,10],0x100c06000000000000000000000080501c0a03400000000000000003014070240c03811,0x1d01d02400501500600500500500502702702702702702002002702702b00c00c00600602703601802b00c00c00600600600647901801800c00c00c00c006006006006006006478008002477008002002002476008002002002002000002002002000000000000000000008002002000000000000000000000000000001000000000000000000000000000000000000000475000000000000000000000000000000000000000000000000,32⟩,
  ⟨[12,11,10],0x80500000000000000000000008040180903000000000000000002010070240b03810,0x1d0240150060050050050fe02747402702702002702702b02000c00602703601802b00c00c00600600647301801800c00c00c00c00600600600600647200447100400200247000400400200200200246f00200200200200000000000000200200200000000000000000000000046e00200000000000000000000000000000000000046d000000000000000000000000000000000000000000000,33⟩,
  ⟨[12,11,11],0x40400000000000000000000000030140802c00000000000000002010060240b03810,0xfd46c00600500546b02702746a02702b02000c46902703600c00c00c00600646801801801800c00c00c0060060060060040040040040040020040040040020020020040040040020020020000000000040040020020000000000000000000004670080020000000000000000000000000000000000de000000000000000000000000000000000000000000000,34⟩,
  ⟨[12,12,9],0x80500000000000000000000008040180902c00000000000000002014070240c03811,0x1d0240150060050050050fe02702702702702002702702b02000c00646603602b00c00c00c00600600601801800c00c00c00c00600600600600646500446400400400200246300200800200200200246200200200200200000000000046100200200200000000000000000000000000800200000000000000000000000000000000000046045f000000000000000000000000000000000000000000000,35⟩,
  ⟨[12,12,10],0x40400000000000000000000004030180902c00000000000000001010060200b03410,0xfd00600600500545e45d02702745c45b02702b02000c45a02703601800c00c00c00600645901801800c00c00c00c006006006006004004004004002004004004002002002004004002002002000000000004002002002000000000000000000000008002000000000000000000000000000000000458001000000000000000000000000000000000000000000,36⟩,
  ⟨[12,12,11],0x30000000000000000000000002014070280000000000000000100c050200a03410,0x45700600545645545445345202702745102702b00c00c00c00645001801800c00c00c00c006006006004004004004004004004004002004004004004004002002002004004002002000000000000000000004002002000000000000000000000000000000083001000000000000000000000000000000000000000000,37⟩,
  ⟨[12,12,12],0x3000000000000000000000000100c060240000000000000000000804018090300f,0x1800600644f44e44d02702701e02b00c00c00c44c01800c00c00c00c00c0060060040040040040040040040040040040020020040080020020020000000000000040020020000000000000000000000000000e5001000000000000000000000000000000000000000,38⟩,
  ⟨[13,10,10],0x80500000000000000000000004040180903000000000000000002010070240b03810,0x2302901900500700700701d01d01d02002001d01d02000600600601d03001502000600600600600544b01501500600600600600600600500500500800200400200200244a004002002002002000449004002002002000000000000008002002002000000000000000000000448000002000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[13,11,10],0x40400000000000000000000004030140802c0000000000000000100c060240b0340f,0x230050050070070a744701d02001d03602002000601d018018006006006006006446015015006006006006006006005005004004002002004004002002002002445004004002002002000000000444008002002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩]
def gateData19 : Array RowGate := #[
  ⟨[13,11,11],0x30000000000000000000000002014070280000000000000000100c050200b03410,0x44300500744201d44144001d02002043f03602000600600600643e01501500600600600600600600500400400400200400400200200200400400400200200200000043d00400400200200200000000000000043c002000002000000000000000000000000000095000000000000000000000000000000000000000000000,34⟩,
  ⟨[13,12,9],0x40400000000000000000000004030140802c00000000000000001010060240b03810,0x230050050070070a701d01d02001d03602000600643b01802000600600600600643a015015006006006006006006005005004004004002002004004002002002002439004002002002002000000000004008002002000000000000000000000438002000000000000000000000000000000000000437000000000000000000000000000000000000000000000,35⟩,
  ⟨[13,12,10],0x30000000000000000000000002014070280000000000000000000c060200a0340f,0x50050070fc01d43643501d020020036018020006006006006434015015006006006006006006005004004002433004004002002002432004004002002002000000004002002002002000000000000000431002000000000000000000000000000000000071000000000000000000000000000000000000000000,36⟩,
  ⟨[13,12,11],0x2000000000000000000000000101007024000000000000000000080501c0a0340f,0x500543042f42e02702742d02703602000600600601801800600600600600600600600400442c00400400400200400400400400200200242b00400400200200000000000000042a002002000000000000000000000000000000070000000000000000000000000000000000000000000,37⟩,
  ⟨[13,12,12],0x2000000000000000000000000000c060200000000000000000000404018090300e,0x1500542942802702703601802000600601800c006006006006006006004427004004004004004004004002002426008008002002000000000000425002002000000000000000000000000000086000000000000000000000000000000000000000,38⟩,
  ⟨[13,13,8],0x40400000000000000000000004030180802c00000000000000002010070240c03810,0x4240050050070070a742301d02042242101d02002000642001d02000600600600600641f00c01500600600600600600600500500400400400400200241e00400400200200200000400400400200200200000000041d004002002002000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[13,13,9],0x30000000000000000000000002014070280000000000000000100c060200b03410,0x50050070fc01d41c41b01d02002003601802000600600600641a00c006006006006006006006005004004004002419004004002002002004004004002002002000000418004002002002000000000000000000002002000000000000000000000000000000000095000000000000000000000000000000000000000000000,40⟩,
  ⟨[13,13,10],0x3000000000000000000000000201007024000000000000000000080501c0a0300f,0x1500500541741641502702702002703601802000600600601800c0060060060060060060060040044140040040040020040040040080020020004130040080020020000000000000000020020000000000000000000000000000000e0000000000000000000000000000000000000000000,41⟩,
  ⟨[13,13,11],0x1000000000000000000000000000c06020000000000000000000080401c090300f,0x541241102741002703602000600601800c00600600600600600640f00440e00400400440d00400400400400800240c00400800200200000000000040b00200200000000000000000000000000040a071000000000000000000000000000000000000000,42⟩,
  ⟨[13,13,12],0x100000000000000000000000000080501c00000000000000000004030180802c0e,0x540940802703601800600601800c006006006006006407406004004405004004004004004004008008002002000000000404002002000000000000000000000000088403000000000000000000000000000000000000,43⟩,
  ⟨[13,13,13],0x40401c00000000000000000000030140802c0d,0x40240102703600601801800c0060060060064000040043ff0040040040043fe004004008008002000000004008001002000000000000000000000001000000000000000000000000000000000000,44⟩,
  ⟨[14,10,10],0x40400000000000000000000004030140802c00000000000000002010060200b03410,0x3700700700a00a3fd0230230240230240240050050300150150050050050050053fc0190060060050050050050050050073fb0043fa0040020023f90040020020020023f80020020020000000000000080020020020000000000000000000000010020000000000000000000000000000000000a13f7000000000000000000000000000000000000000000,32⟩,
  ⟨[14,11,10],0x30000000000000000000000002014070280000000000000000100c050200b0340f,0x700700a01d01d01d01d0300240050300150060050050050050150150060060050050050050050050fb3f60040020040040020020023f50040020020020000000003f40080020020020000000000000000003f30020000000000000000000000000000000003f2000000000000000000000000000000000000000000,33⟩,
  ⟨[14,11,11],0x20000000000000000000000001010060240000000000000000100c050200a0300f,0x700701d3f101d01d02401d0200060050050050150150060060050050050050050040040040040040040040020020040040040020020020000000040040020020020000000000000000080010020000000000000000000000000000a5001000000000000000000000000000000000000000,34⟩,
  ⟨[14,12,9],0x30000000000000000000000003014070280000000000000000100c060200b03410,0x700700a01d01d01d01d01d0300240050300200060050050050050150150060060050050050050050050fb0040040023f00040040020020023ef0020020020020000000003ee0080020020000000000000000000000080020000000000000000000000000000000003ed088000000000000000000000000000000000000000000,35⟩,
  ⟨[14,12,10],0x30000000000000000000000002010070280000000000000000000c0501c0a0300f,0x190070070a601d3ec01d01d02401d0300200060050050053eb0150150060060050050050050050040040040040040040020020040040020020020000000040020020020020000000000000000080020000000000000000000000000000000a1001000000000000000000000000000000000000000,36⟩]
def gateData20 : Array RowGate := #[
  ⟨[14,12,11],0x1000000000000000000000000000c06024000000000000000000080401c090300f,0x73ea3e901d3e801d0200060050050fa015006006006005005005005004004004004004004004004004004004002002004004002002000000000000000004008002000000000000000000000000000070001000000000000000000000000000000000000000,37⟩,
  ⟨[14,12,12],0x100000000000000000000000000080502000000000000000000000030180802c0e,0x73e73e601d0300200060053e5015006006006005005005004004004004004004004004002004008002002000000000000004008002000000000000000000000000070001000000000000000000000000000000000000,38⟩,
  ⟨[14,13,8],0x300000000000000000000000030140702800000000000000002010060240b0340f,0x700700a3e401d01d3e301d01d02402401d0200060050050050050150150060060050050050050050053e20043e10040040023e00040040020020003df3de0040020020020000000003dd002002002000000000000000000000008002000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[14,13,9],0x30000000000000000000000002010060240000000000000000100c050200a0300f,0x190070070a601d3dc01d01d0240300200060050050050150060060060050050050050050040040040040040040040020020040040040020020020000000040020020020000000000000000000080020000000000000000000000000000000a5000000000000000000000000000000000000000000,40⟩,
  ⟨[14,13,10],0x2000000000000000000000000101006024000000000000000000080401c090300e,0x190073db3da3d901d01d01d0300200060050050fa0150060060060050050050050040040040040040040040040040040080020000040080020020000000000000003d80080020000000000000000000000000003d7000000000000000000000000000000000000000,41⟩,
  ⟨[14,13,11],0xc0502000000000000000000000040180902c0e,0x3d63d53d43d301d0200060053d20150060060060050050053d10040040040040040040040040023d0004004002002000000000000004008002000000000000000000000000088001000000000000000000000000000000000000,42⟩,
  ⟨[14,13,12],0x40401c0000000000000000000403014080280d,0x3cf01d0180060063ce0150060060060050050f93cd0040040040040040040040040040080020020000000000040080020000000000000000000003cc001000000000000000000000000000000000,43⟩,
  ⟨[14,13,13],0x30180000000000000000000003014070280d,0x3cb0360060150150060060060053ca3c90043c83c70040040043c60040040080020000000040080010020000000000000000003c5000001000000000000000000000000000000,44⟩,
  ⟨[14,14,8],0x20000000000000000000000002010070240000000000000000100c060200a0300f,0x70070a601d3c401d01d0243c301d0060060050050050150060060060050050050050050040040040040040040040040020020040040040020020020000000040020020020000000000000000000020000000000000000000000000000000000a5000000000000000000000000000000000000000000,45⟩,
  ⟨[14,14,9],0x1000000000000000000000000100c06024000000000000000000080501c0a0300e,0x73c23c101d01d3c001d0060060050053bf0150060060060050050050050040040040040040040020040040040020020020003be004002002002000000000000000004002000000000000000000000000000000001000000000000000000000000000000000000000,46⟩,
  ⟨[14,14,10],0xc0502000000000000000000000040180902c0e,0x3bd3bc01d3bb01d0060060050150150060060060050050050040040040040040040040040080023ba0040040020020000000000000080020020000000000000000000000000f7001000000000000000000000000000000000000,47⟩,
  ⟨[14,14,11],0x40401c0000000000000000000403014080280d,0x3b93b801d0060060150150060060060050050f93b70040040040040040040043b6004004002002000000000008001002000000000000000000000000001000000000000000000000000000000000,48⟩,
  ⟨[14,14,12],0x4030180000000000000000000002014070280d,0x3b53b40200060150060060060060053b30043b20040040040043b10040040020020000000f80080010020000000000000000003b0000000000000000000000000000000000000,49⟩,
  ⟨[14,14,13],0x10060240c,0x3af3ae0040043ad3ac0040080020000040010010020000000000000000f7000000000000000000000000000000000,50⟩,
  ⟨[14,14,14],0xc060240c,0x3ab3aa3a93a83a73a60040080023a50080010010020000000000003a4001000001000000000000000000000000,51⟩,
  ⟨[15,10,10],0x300000000000000000000000030140802c0000000000000000100c060200a0340f,0xa00900902302302302302402900500702302f0190050050070070073a30190190050050050070070070070070040040020023a20040020020020023a10040020020000000000000080080020020000000000000000003a000200000000000000000000000000000000039f000000000000000000000000000000000000000000,32⟩]
def gateData21 : Array RowGate := #[
  ⟨[15,11,10],0x200000000000000000000000020100702800000000000000000008050200a0300e,0xa0090f602302302302f00502302f02400500500700739e01901900500500500700700700700400200400400200200239d00400400200200200000039c008002002002000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[15,11,11],0xc06024000000000000000000080401c0a0300e,0x39b02302339a023024005005007399019019005005005007007007004004004004002002398004004002002002000397004004008002000000000000000396008002000002000000000000000000000395000000000000000000000000000000000000000,34⟩,
  ⟨[15,12,9],0x20000000000000000000000002010060240000000000000000000c050200a0300e,0xa00902302302302302900502f024005005007007019019005005005007007007007004004002004004002002002394004004002002002000000004008002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[15,12,10],0x2000000000000000000000000001006024000000000000000000080401c090300e,0x1b00a39339202302302302f00500500500739101900500500500500700700700400400400400200239000400400200200200000200800200200000000000000038f00200000000000000000000000000000038e000000000000000000000000000000000000000,36⟩,
  ⟨[15,12,11],0xc0502000000000000000000000040180802c0e,0x38d38c38b38a0230240050053890190050050050050070070f50f4004004388387004004002002004004002002000000000000004002000000000000000000000000000386000000000000000000000000000000000000000,37⟩,
  ⟨[15,12,12],0x40401c0000000000000000000001014080280d,0x3850300150050050f3019005005005005007004384383004004002382008008001002000000000004002000000000000000000000000381000000000000000000000000000000000000,38⟩,
  ⟨[15,13,8],0x20000000000000000000000002010070280000000000000000100c050200b0300d,0xa0090f602338002302302937f02300500500500700737e01900500500500500700700700700400400400200400400200200237d00400400200200200000037c002004002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[15,13,9],0x2000000000000000000000000000c06020000000000000000000080401c0a0300e,0x1b00a0a402302337b02f00500500500701900500500500500700700700400400400400200237a004004002002002000379002008002002000000000000000378002000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[15,13,10],0x1000000000000000000000000000c0502000000000000000000000040180802c0e,0xa3773760230230150050050053750190050050050050070070f50f4004004374004004008002002004008002002000000000000373002000000000000000000000000000372000000000000000000000000000000000000000,41⟩,
  ⟨[15,13,11],0x40501c0000000000000000000003014080280d,0x37137036f0300050050f301900500500500500736e36d06236c36b00400400236a004008002002000000000004002000000000000000000000000369000000000000000000000000000000000000,42⟩,
  ⟨[15,13,12],0x40180000000000000000000002014080280d,0x1d0300240050150050050050050053680a3367366365364004363004008008002002000000362008002000000000000000000000361360000000000000000000000000000000000,43⟩,
  ⟨[15,13,13],0x30180000000000000000000000010070280d,0x35f01d02401501500500500500535e00400400435d004004008002002000004008001002000000000000000000084001001000000000000000000000000000000,44⟩,
  ⟨[15,14,8],0xc06024000000000000000000080501c0a0300e,0xa402302335c0240050050050070f200500500500500500700700700400435b00400400200235a004004002002002000359002002002002000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[15,14,9],0x80502000000000000000000000040180802c0e,0xf1023358024005005005357005005005005005007007356004004002355004004002002002002004002002000000000000002000000000000000000000000000000354000000000000000000000000000000000000000,46⟩,
  ⟨[15,14,10],0x8050200000000000000000000003014080280d,0x3530f035235102400500535001900500500500500500734f34e00434d00400400800234c00400800200200000000000200200000000000000000000000034b000000000000000000000000000000000000,47⟩,
  ⟨[15,14,11],0x40401c0000000000000000000001014080280d,0x34a34901d0240050150150050050050050050a3348347346004004345344004008002002000000008001002000000000000000000000343001000000000000000000000000000000000,48⟩]
def gateData22 : Array RowGate := #[
  ⟨[15,14,12],0x30180000000000000000000000010070280c,0x34201d024015015005005005005004004004004341004004008002000000340008001002000000000000000000001000000000000000000000000000000000,49⟩,
  ⟨[15,14,13],0x20140000000000000000000000010060240c,0x33f33e01501500500500533d33c00400433b33a004004002002004008001002000000000000000084001000000000000000000000000000000,50⟩,
  ⟨[15,14,14],0x10100000000000000000000000008050200b,0x339015005005005338337336335004004002004008001002000000000000001001001000000000000000000000000,51⟩,
  ⟨[15,15,7],0xc06024000000000000000000080401c0a0300e,0xa40230233340240050050050070f2005005005005005007007007004004004004002002333004004002002002000332002002000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000,52⟩,
  ⟨[15,15,8],0x80502000000000000000000008040180802c0e,0xf102333102400500500533000500500500500500700732f00432e00400400232d004004002002002002002002000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[15,15,9],0x40501c0000000000000000000004018080280d,0xf032c32b02400500532a005005005005005007329328004004327326004004002002325002008002000000000000002000000000000000000000000000324000000000000000000000000000000000000,54⟩,
  ⟨[15,15,10],0x40401c0000000000000000000001014070280d,0x32332201d0240050150150050050050050050a332132000400400231f00400800200000000000800200200000000000000000000031e31d000000000000000000000000000000000,55⟩,
  ⟨[15,15,11],0x14070240c,0x31c00400400400431b004004008002000000008002002000000000000000000001000000000000000000000000000000000,56⟩,
  ⟨[15,15,12],0x10060240c,0x31a319004004318004004008002000004008001002000000000000000317001000000000000000000000000000000,57⟩,
  ⟨[15,15,13],0xc050200b,0x316315004314313004004002008001001000000000000000001001000000000000000000000000000,58⟩,
  ⟨[15,15,14],0x8050200b,0x3120ef31131030f0040040040080010010000000000000c4001001000000000000000000000000,59⟩,
  ⟨[15,15,15],0x40501c0a,0xef30e30d30c30b30a309004001002000000000084001001000000000000000000000,60⟩,
  ⟨[16,10,10],0x20000000000000000000000001010070280000000000000000100c0501c090300f,0x900e03703702902900703703302900700700700a30801b01b00700700700700a00a00a3073060040023050040020020023040020020000000000000080020020000000000000000000010020000000000000000000000000000000e9303000000000000000000000000000000000000000,32⟩,
  ⟨[16,11,10],0x8040180802c0e,0x302004004004002002004002002002000000002002002000000000000000001002000000000000000000000000000301000000000000000000000000000000000000000,33⟩,
  ⟨[16,11,11],0x804018080280c,0x4004004004004002004004002002002000004008002000000000000000001002002000000000000000000000001000000000000000000000000000000000,34⟩,
  ⟨[16,12,9],0x8040180802c0e,0x4004004004002002004002002002000000002002000000000000000000001002000000000000000000000000000300000000000000000000000000000000000000000,35⟩]
def gateData23 : Array RowGate := #[
  ⟨[16,12,10],0x804018080280c,0x4004004004004002004004002002002000008002002000000000000000002002000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[16,12,11],0x3014070280d,0xee0040042ff004004004002004002002000000000000008001002000000000000000000000000001000000000000000000000000000000000,37⟩,
  ⟨[16,12,12],0x1014070280d,0x42fe2fd0040040040040080010020000000000040080020000000000000000000002fc000001000000000000000000000000000000,38⟩,
  ⟨[16,13,8],0xc0501c0902c0d,0x2fb0040042fa0040040020022f9004002002002000000004002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[16,13,9],0x804018080280c,0x4004004004004002004004002002002000008002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[16,13,10],0x3014070280d,0xee004004004004004008002008002002000000000000008002000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[16,13,11],0x3014070280d,0xb92f82f72f62f50040040040040040020020000000000040080020000000000000000000002f4000001000000000000000000000000000000,42⟩,
  ⟨[16,13,12],0x10060240c,0x2f32f22f10040040080020020000000040080020000000000000000002f0000001000000000000000000000000000,43⟩,
  ⟨[16,13,13],0x10060240c,0x2ef2ee0ec0ed2ed0040080020020000040010010020000000000000000a2001000001000000000000000000000000,44⟩,
  ⟨[16,14,8],0x804018080280c,0x4004004004004002004004002002002000002002002000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[16,14,9],0x4018080280d,0x2ec0040040042eb004004002002002004004002002000000000000008002000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[16,14,10],0x3014070280d,0x2ea2e90042e80040040040020040040020020000000000080010020000000000000000000002e7000000000000000000000000000000000000,47⟩,
  ⟨[16,14,11],0x14070240c,0x2e62e52e40040042e3004004002002000000008001002000000000000000000001000000000000000000000000000000000,48⟩,
  ⟨[16,14,12],0x10060240c,0x2e20eb2e10ed2e00040080020000002df0010010020000000000000000ea000000000000000000000000000000000,49⟩,
  ⟨[16,14,13],0x8050200b,0x2de0a02dd2dc0040020020080010010000000000000000a2000000000000000000000000000000,50⟩,
  ⟨[16,14,14],0x10100000000000000000000000008050200b,0x2db0150050050052da2d92d82d7004004002004008001001000000000000001001001000000000000000000000000,51⟩]
def gateData24 : Array RowGate := #[
  ⟨[16,15,7],0x804018080280c,0x4004004004004002004004002002002000002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000,52⟩,
  ⟨[16,15,8],0x804018080280c,0x2d60042d50040040042d4004004002002002004002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[16,15,9],0x3014070280d,0x2d30040042d20040040020020040040020000000000000040020020000000000000000000002d1000000000000000000000000000000000000,54⟩,
  ⟨[16,15,10],0x10060240c,0x2d00040040020040040020000000000080010020000000000000000002cf000000000000000000000000000000000,55⟩,
  ⟨[16,15,11],0x10060240c,0x2ce2cd0ec0042cc0040080020000000040010010000000000000000000a2000000000000000000000000000000000,56⟩,
  ⟨[16,15,12],0x8050200b,0x2cb0a02ca0040080020000080010010000000000000000a1000000000000000000000000000000,57⟩,
  ⟨[16,15,13],0xc050200b,0x2c92c80042c72c6004004002008001001002000000000000001001000000000000000000000000000,58⟩,
  ⟨[16,15,14],0x40501c0a,0x2c52c42c32c2004004008001001002000000000001001000000000000000000000000,59⟩,
  ⟨[16,15,15],0x40401c0a,0xe80e72c12c02bf2be0040080010020000002bd001001000000000000000000000,60⟩,
  ⟨[16,16,7],0x804018080280c,0x2bc0042bb0040040042ba0040040020020022b9004002002000000000000002000000000000000000000000000000000000000000000000000000000000000,61⟩,
  ⟨[16,16,8],0x3014070280d,0x2b80040042b7004004002002004002002000000000000004002000000000000000000000000000000000000000000000000000000000000000,62⟩,
  ⟨[16,16,9],0x14070240c,0x2b62b50040040022b4004004002000000000004002000000000000000000000000000000000000000000000000000000000,63⟩,
  ⟨[16,16,10],0x10060240c,0x2b30eb0040042b20040080020000002b10010020000000000000000000ea000000000000000000000000000000000,64⟩,
  ⟨[16,16,11],0x8050200b,0x2b00a02af0040080020000080010020000000000000000e9000000000000000000000000000000,65⟩,
  ⟨[16,16,12],0x8050200b,0x2ae0042ad0040040080020040080010000000000000002ac000000000000000000000000000000,66⟩,
  ⟨[16,16,13],0x40501c0a,0x2ab2aa2a92a8004004008001001002000000000001000000000000000000000000000,67⟩]
def gateData25 : Array RowGate := #[
  ⟨[16,16,14],0x40401c0a,0xe80e72a72a6004004008001001000000000001001001000000000000000000000,68⟩,
  ⟨[16,16,15],0x30180a,0x2a52a42a32a20040080010000002a1001001000000000000000000000,69⟩,
  ⟨[16,16,16],0x301809,0x2a029f29e29d064004002000000001001001000000000000000000,70⟩,
  ⟨[17,10,10],0x8040180802c0e,0x40020040020020020040020020000000000080020020000000000000000020000000000000000000000000000000e6000000000000000000000000000000000000000,32⟩,
  ⟨[17,11,10],0x4018080280d,0x4004002002004004002002002000008001002000000000000000002000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[17,11,11],0x3014070280d,0x40040020040040020020020040080020000000000000080020010000000000000000000000e6001000000000000000000000000000000000,34⟩,
  ⟨[17,12,9],0x804018080280c,0x4004004004002002004004002002000000008002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[17,12,10],0x3014070280d,0x400400200400400200200200800100200000000000000200200000000000000000000000029c000000000000000000000000000000000000,36⟩,
  ⟨[17,12,11],0x1014070280d,0x429b29a0040040020040080020020000000000040010020000000000000000000000e5001000000000000000000000000000000000,37⟩,
  ⟨[17,12,12],0x10060240c,0x299298004004008008002002000000008002000000000000000000000086001000000000000000000000000000000,38⟩,
  ⟨[17,13,8],0x804018080280c,0x4004004004002002004004002002002000004002002000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[17,13,9],0x4018080280c,0x297004004002296004004002002002004008002002000000000000002000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[17,13,10],0x1014070280d,0x4295004004008002008008002002000000000294002000000000000000000000000293000000000000000000000000000000000000,41⟩,
  ⟨[17,13,11],0x14070240c,0x2920d7291004004290004008002002000000008002000000000000000000000071001000000000000000000000000000000,42⟩,
  ⟨[17,13,12],0x10060240c,0x28f28e28d004004008008002000000004008002000000000000000000071001001000000000000000000000000000,43⟩,
  ⟨[17,13,13],0x10060200b,0x28c28b0e30e428a004004008002000008001002000000000000000001001001000000000000000000000000,44⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,14,8],0x4018080280c,0x289004004002288004004002002002002004002000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[17,14,9],0x3014070280d,0x287004004286004004002002004008002000000000000004002000000000000000000000000285000000000000000000000000000000000000,46⟩,
  ⟨[17,14,10],0x14070240c,0x284283004004002282004008002000000000001002000000000000000000000099000000000000000000000000000000000,47⟩,
  ⟨[17,14,11],0x10060240c,0x281280004004004004008002000000008001002000000000000000000001001000000000000000000000000000000,48⟩,
  ⟨[17,14,12],0x10060200b,0xe20e127f0e427e004004008000000008001002000000000000000000001000000000000000000000000000,49⟩,
  ⟨[17,14,13],0x1010000000000000000000000000c050240a,0x27d01900700700727c27b09f27a279004004002278004008001000000000000000000001000000000000000000000000,50⟩,
  ⟨[17,14,14],0x40501c0a,0x277276275274004004004008001000000000000001001001000000000000000000000,51⟩,
  ⟨[17,15,7],0x4018080280c,0x273004004002272004004002002002002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000,52⟩,
  ⟨[17,15,8],0x4018080280c,0x27127000400426f26e00400400200226d002008000000000000000002000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[17,15,9],0x3014070240b,0x26c26b00426a0df004004002269004008000000000000002002000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[17,15,10],0x10060240c,0x268004004004004004008000000000008001002000000000000000000267001000000000000000000000000000000,55⟩,
  ⟨[17,15,11],0x10060200b,0x2662650e3004264004004008000000008001000000000000000000000001000000000000000000000000000,56⟩,
  ⟨[17,15,12],0x40501c0a,0x9f263004004008000008001000000000000000000001000000000000000000000000,57⟩,
  ⟨[17,15,13],0x40501c0a,0x8a262261260004004008001002000000000000001000000000000000000000000000,58⟩,
  ⟨[17,15,14],0x40401c0a,0x8925f25e25d00400400100100200000000025c001000000000000000000000000,59⟩,
  ⟨[17,15,15],0x8,0x1000000000000000000000,60⟩]
def gateData27 : Array RowGate := #[
  ⟨[17,16,7],0x3014070280d,0x25b00400425a004004002002259004002002000000000002000000000000000000000000000258000000000000000000000000000000000000,61⟩,
  ⟨[17,16,8],0x3014070240b,0x257256004255254004004002253002002000000000000002000000000000000000000000000000000000000000000000000000000,62⟩,
  ⟨[17,16,9],0x10060240c,0x252004004004004004008000000000004002000000000000000000000000000000000000000000000000000000000,63⟩,
  ⟨[17,16,10],0x10060200b,0xe20e1004004251004004008000000008002000000000000000000000000000000000000000000000000000,64⟩,
  ⟨[17,16,11],0x40501c0a,0x9f250004004002000008002000000000000000000001000000000000000000000000,65⟩,
  ⟨[17,16,12],0x40501c0a,0x24f09124e004004002004008000000000000000000000000000000000000000000000,66⟩,
  ⟨[17,16,13],0x40501c0a,0x8a24d24c24b24a004004001001002000000000001000000000000000000000000000,67⟩,
  ⟨[17,16,14],0x40180a,0x249248247089008001001000000000086001001000000000000000000000,68⟩,
  ⟨[17,16,15],0x301809,0x246245244243004008001000000001001000000000000000000000,69⟩,
  ⟨[17,16,16],0x201408,0x242241240004008002000001001000000000000000000,70⟩,
  ⟨[17,17,6],0x3014070280d,0x23f00400423e00400400200223d0040020020000000000040020000000000000000000000000e0000000000000000000000000000000000000,71⟩,
  ⟨[17,17,7],0x14070240c,0x23c0df00400400223b004008002002000000002000000000000000000000000000000000000000000000000000000000000,72⟩,
  ⟨[17,17,8],0x10060240c,0x23a004004004004004008002000000004002000000000000000000000000000000000000000000000000000000000,73⟩,
  ⟨[17,17,9],0x10060200b,0x239238004004237004004008000000004002000000000000000000000000000000000000000000000000000,74⟩,
  ⟨[17,17,10],0x40501c0a,0x4236004004002000008002000000000000000000000000000000000000000000000,75⟩,
  ⟨[17,17,11],0x40501c0a,0x8a235234004004002004008000000000000000000000000000000000000000000000,76⟩]
def gateData28 : Array RowGate := #[
  ⟨[17,17,12],0x40401c0a,0x8a233232004002231004002000000000000230000000000000000000000000000,77⟩,
  ⟨[17,17,13],0x40401c0a,0x8922f22e22d08922c00800100200000000022b001000000000000000000000000,78⟩,
  ⟨[17,17,14],0x301809,0x22a229228004008001002000000001001000000000000000000000,79⟩,
  ⟨[17,17,15],0x201408,0x227226004008001000000001001000000000000000000,80⟩,
  ⟨[17,17,16],0x7,0x1000000000000000000,81⟩,
  ⟨[17,17,17],0x201408,0x225224223222064004000221001001000000000000000,82⟩,
  ⟨[18,10,10],0x4018080280c,0x22000400200221f002002000000000008002002000000000000000001000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[18,11,10],0x4018080280c,0x4004004002004004002002002000008008002000000000000000001002000000000000000000000000001000000000000000000000000000000000,33⟩,
  ⟨[18,11,11],0x3014070280d,0x400400400400400200200200400800200000000000000800100100000000000000000000021e001001000000000000000000000000000000,34⟩,
  ⟨[18,12,9],0x4018080280c,0x4004004002004004002002000000008002002000000000000000001002000000000000000000000000001000000000000000000000000000000000,35⟩,
  ⟨[18,12,10],0x3014070280d,0x400400400400400200200200800800200000000000000800100200000000000000000000021d000000000000000000000000000000000000,36⟩,
  ⟨[18,12,11],0x14070240c,0x21c21b004004004004004002002000000000008001000000000000000000000001000001000000000000000000000000000,37⟩,
  ⟨[18,12,12],0x10060240c,0x21a219004004004008002002000000004008002000000000000000000218001000000000000000000000000000000,38⟩,
  ⟨[18,13,8],0x4018080280c,0x4004004002004004002002002000004002002000000000000000001002000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[18,13,9],0x3014070280d,0x40040040040040020020020080020020000000000000080020000000000000000000000000de000000000000000000000000000000000000,40⟩,
  ⟨[18,13,10],0x14070240c,0x217004004004002004008002002000000000008002000000000000000000000000000000000000000000000000000000000,41⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,13,11],0x10060240c,0x216215004004004004002002000000004008002000000000000000000214001000000000000000000000000000000,42⟩,
  ⟨[18,13,12],0x8050200b,0x2130dc008008002000000004001002000000000000000088001000000000000000000000000000,43⟩,
  ⟨[18,13,13],0x40501c0a,0xdd212004008002000001001002000000000000001001000000000000000000000000,44⟩,
  ⟨[18,14,8],0x3014070280d,0x4004004004004002002002004002000000000000000000002000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[18,14,9],0x3014070240b,0x211004004210004004002002004004002000000000000008002000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[18,14,10],0x10060240c,0x20f00400400200400400200000000000800100200000000000000000020e000000000000000000000000000000000,47⟩,
  ⟨[18,14,11],0x10060200a,0x20d20c20b00420a004008002000000001001002000000000000000000000000000000000000000000000,48⟩,
  ⟨[18,14,12],0x40501c0a,0xdd209004008002000001001000000000000000001000000000000000000000000000,49⟩,
  ⟨[18,14,13],0x40501c0a,0x87208207004004002008001000000000000000001001000000000000000000000000,50⟩,
  ⟨[18,14,14],0x40401c0a,0x206205204004004004008001000000000000001001001000000000000000000000,51⟩,
  ⟨[18,15,7],0x3014070280d,0x4004004004004002002002002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000,52⟩,
  ⟨[18,15,8],0x3014070240b,0x203004004202004004002002004004002000000000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[18,15,9],0x10060240c,0xdb004004002004004002000000000002008000000000000000000000201000000000000000000000000000000000,54⟩,
  ⟨[18,15,10],0x10060200a,0x2001ff0040041fe004008002000000001001000000000000000000000000000000000000000000000000,55⟩,
  ⟨[18,15,11],0x40501c0a,0xdc1fd004008002000001000000000000000000001000000000000000000000000000,56⟩,
  ⟨[18,15,12],0x40501c0a,0x871fc004004008002008001000000000000000001001000000000000000000000000,57⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,15,13],0x40501c0a,0x9e1fb1fa1f9004004008001002000000000000001001000000000000000000000000,58⟩,
  ⟨[18,15,14],0x8,0x1000000000000000000000,59⟩,
  ⟨[18,15,15],0x7,0x0,60⟩,
  ⟨[18,16,7],0x3014070240b,0x1f80040041f70040040020021f6004002002000000000000000000000000000000000000000000000000000000000000000000000,61⟩,
  ⟨[18,16,8],0x10060240c,0x1f5004004002004002002000000000002000000000000000000000000000000000000000000000000000000000000,62⟩,
  ⟨[18,16,9],0x10060200a,0x1f41f30040041f2004008002000000002000000000000000000000000000000000000000000000000000,63⟩,
  ⟨[18,16,10],0x40501c0a,0x41f1004008002000002000000000000000000000000000000000000000000000000,64⟩,
  ⟨[18,16,11],0x40501c0a,0x871f0004004002002008002000000000000000001001000000000000000000000000,65⟩,
  ⟨[18,16,12],0x40401c0a,0x631ef0040040020040080000000000000001ee001000000000000000000000000,66⟩,
  ⟨[18,16,13],0x8,0x0,67⟩,
  ⟨[18,16,14],0x7,0x0,68⟩,
  ⟨[18,16,15],0x7,0x1000000000000000000,69⟩,
  ⟨[18,16,16],0x7,0x1001000000000000000,70⟩,
  ⟨[18,17,6],0x3014070240b,0x1ed0040041ec0040040020021eb004002002000000000008002000000000000000000000000000000000000000000000000000000,71⟩,
  ⟨[18,17,7],0x10060240c,0xdb004004002004004002002000000002000000000000000000000000000000000000000000000000000000000000,72⟩,
  ⟨[18,17,8],0x10060200a,0x1ea1e90040041e8004008002000000002000000000000000000000000000000000000000000000000000,73⟩]
def gateData31 : Array RowGate := #[
  ⟨[18,17,9],0x40501c0a,0x41e7004008002000002000000000000000000000000000000000000000000000000,74⟩,
  ⟨[18,17,10],0x40501c0a,0x41e6004004002002008002000000000000000001000000000000000000000000000,75⟩,
  ⟨[18,17,11],0x40501c0a,0x9e0da0d9004004002004008000000000000000001001000000000000000000000000,76⟩,
  ⟨[18,17,12],0x8,0x0,77⟩,
  ⟨[18,17,13],0x7,0x0,78⟩,
  ⟨[18,17,14],0x7,0x1000000000000000000,79⟩,
  ⟨[18,17,15],0x7,0x1000000000000000000,80⟩,
  ⟨[18,17,16],0x7,0x1000000000000000000,81⟩,
  ⟨[18,17,17],0x101007,0x1e51e41e3004000001001000000000000000,82⟩,
  ⟨[18,18,6],0x3014070240b,0x1e21e10041e01df1de0040021dd1dc1db004002002000002000000000000000000000000000000000000000000000000000000000,83⟩,
  ⟨[18,18,7],0x10060200a,0x1da1d90040041d81d7004002002000002000000000000000000000000000000000000000000000000000,84⟩,
  ⟨[18,18,8],0x10060200a,0x1d61d51d40041d31d21d1004002002002000000000000000000000000000000000000000000000000000,85⟩,
  ⟨[18,18,9],0x40501c0a,0x41d01cf004004002002000000000000000000000000000000000000000000000000,86⟩,
  ⟨[18,18,10],0x40501c0a,0x9e0da0d90040040020040020000000000000001ce000000000000000000000000000,87⟩,
  ⟨[18,18,11],0x8,0x0,88⟩,
  ⟨[18,18,12],0x7,0x0,89⟩]
def gateData32 : Array RowGate := #[
  ⟨[18,18,13],0x7,0x0,90⟩,
  ⟨[18,18,14],0x7,0x0,91⟩,
  ⟨[18,18,15],0x7,0x1000000000000000000,92⟩,
  ⟨[18,18,16],0x6,0x0,93⟩,
  ⟨[18,18,17],0x6,0x1000000000000000,94⟩,
  ⟨[18,18,18],0x6,0x1000000000000000,95⟩,
  ⟨[19,10,10],0x4018080280c,0x1cd0040020021cc004002002000000008001002000000000000000001000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[19,11,10],0x1014070280d,0x20040080020020000080010000000000000001cb0020000000000000000000000000d809d000000000000000000000000000000000,33⟩,
  ⟨[19,11,11],0x3014070240b,0x9c0040041ca004004002002004008002000000000000001001000000000000000000000001000000000000000000000000000000,34⟩,
  ⟨[19,12,9],0x4018080280c,0x1c90040040021c8004008002002000004002002000000000000000008002000000000000000000000000001000000000000000000000000000000000,35⟩,
  ⟨[19,12,10],0x14070240c,0x1c7004004002002008008002000000000000001002000000000000000000000071000000000000000000000000000000000,36⟩,
  ⟨[19,12,11],0x10060200a,0x1c61c5004004004002002000000000001000000000000000000000001000000000000000000000000000,37⟩,
  ⟨[19,12,12],0x8050200b,0x4004008002002000000008002000000000000000000001001000000000000000000000000000,38⟩,
  ⟨[19,13,8],0x4018080280c,0x1c40040040021c3004004002002002004002002000000000000000008002000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[19,13,9],0x3014070240b,0x9c0040041c2004004002002008002002000000000000002000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[19,13,10],0x10060200a,0x1c1004004002008002002000000000002000000000000000000000000000000000000000000000000000,41⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,13,11],0x10060200a,0xd71c0004004004004002002000000008002000000000000000000001000000000000000000000000000,42⟩,
  ⟨[19,13,12],0x8,0x0,43⟩,
  ⟨[19,13,13],0x8,0x0,44⟩,
  ⟨[19,14,8],0x3014070240b,0x1bf0040041be004004002002004002000000000000000002000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[19,14,9],0x10060200a,0x1bd004004002004002000000000000002000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[19,14,10],0x10060200a,0x1bc004004004004004002000000000001002000000000000000000000000000000000000000000000000,47⟩,
  ⟨[19,14,11],0x8,0x0,48⟩,
  ⟨[19,14,12],0x8,0x0,49⟩,
  ⟨[19,14,13],0x8,0x0,50⟩,
  ⟨[19,14,14],0x8,0x1000000000000000000000,51⟩,
  ⟨[19,15,7],0x3014070240b,0x9c0040041bb004004002002002002000000000000000002000000000000000000000000000000000000000000000000000000000,52⟩,
  ⟨[19,15,8],0x10060200a,0x1ba004004002004002000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[19,15,9],0x10060200a,0x1b9004004004004004002000000000008000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[19,15,10],0x8,0x0,55⟩,
  ⟨[19,15,11],0x8,0x0,56⟩,
  ⟨[19,15,12],0x8,0x0,57⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,15,13],0x8,0x0,58⟩,
  ⟨[19,15,14],0x7,0x0,59⟩,
  ⟨[19,15,15],0x7,0x0,60⟩,
  ⟨[19,16,7],0x10060200a,0x1b80040040021b7002002000000000000000000000000000000000000000000000000000000000000000,61⟩,
  ⟨[19,16,8],0x10060200a,0x1b6004004004004002002000000000002000000000000000000000000000000000000000000000000000,62⟩,
  ⟨[19,16,9],0x8,0x0,63⟩,
  ⟨[19,16,10],0x8,0x0,64⟩,
  ⟨[19,16,11],0x8,0x0,65⟩,
  ⟨[19,16,12],0x8,0x0,66⟩,
  ⟨[19,16,13],0x7,0x0,67⟩,
  ⟨[19,16,14],0x7,0x0,68⟩,
  ⟨[19,16,15],0x7,0x1000000000000000000,69⟩,
  ⟨[19,16,16],0x7,0x1001000000000000000,70⟩,
  ⟨[19,17,6],0x10060200a,0x1b50040040021b4002002000000000002000000000000000000000000000000000000000000000000000,71⟩,
  ⟨[19,17,7],0x10060200a,0x1b3004004004004004002002000000002000000000000000000000000000000000000000000000000000,72⟩,
  ⟨[19,17,8],0x8,0x0,73⟩]
def gateData35 : Array RowGate := #[
  ⟨[19,17,9],0x8,0x0,74⟩,
  ⟨[19,17,10],0x8,0x0,75⟩,
  ⟨[19,17,11],0x8,0x0,76⟩,
  ⟨[19,17,12],0x7,0x0,77⟩,
  ⟨[19,17,13],0x7,0x0,78⟩,
  ⟨[19,17,14],0x7,0x1000000000000000000,79⟩,
  ⟨[19,17,15],0x7,0x1000000000000000000,80⟩,
  ⟨[19,17,16],0x6,0x1000000000000000,81⟩,
  ⟨[19,17,17],0x6,0x1000000000000000,82⟩,
  ⟨[19,18,6],0x10060200a,0x1b21b10040041b01af004004002002002000000000000000000000000000000000000000000000000000,83⟩,
  ⟨[19,18,7],0x8,0x0,84⟩,
  ⟨[19,18,8],0x8,0x0,85⟩,
  ⟨[19,18,9],0x8,0x0,86⟩,
  ⟨[19,18,10],0x8,0x0,87⟩,
  ⟨[19,18,11],0x7,0x0,88⟩,
  ⟨[19,18,12],0x7,0x0,89⟩]
def gateData36 : Array RowGate := #[
  ⟨[19,18,13],0x7,0x0,90⟩,
  ⟨[19,18,14],0x7,0x1000000000000000000,91⟩,
  ⟨[19,18,15],0x6,0x1000000000000000,92⟩,
  ⟨[19,18,16],0x6,0x0,93⟩,
  ⟨[19,18,17],0x6,0x1000000000000000,94⟩,
  ⟨[19,18,18],0x6,0x1000000000000000,95⟩,
  ⟨[19,19,6],0x8,0x0,96⟩,
  ⟨[19,19,7],0x8,0x0,97⟩,
  ⟨[19,19,8],0x8,0x0,98⟩,
  ⟨[19,19,9],0x8,0x0,99⟩,
  ⟨[19,19,10],0x7,0x0,100⟩,
  ⟨[19,19,11],0x7,0x0,101⟩,
  ⟨[19,19,12],0x7,0x0,102⟩,
  ⟨[19,19,13],0x7,0x1000000000000000000,103⟩,
  ⟨[19,19,14],0x6,0x1000000000000000,104⟩,
  ⟨[19,19,15],0x6,0x0,105⟩]
def gateData37 : Array RowGate := #[
  ⟨[19,19,16],0x6,0x1000000000000000,106⟩,
  ⟨[19,19,17],0x6,0x1000000000000000,107⟩,
  ⟨[19,19,18],0x5,0x1000000000000,108⟩,
  ⟨[19,19,19],0x5,0x1000000000000,109⟩,
  ⟨[20,10,10],0x1014070280d,0x21ae0020020000000080020000000000000000010020000000000000000000000001ad000001000000000000000000000000000000,32⟩,
  ⟨[20,11,10],0x9,0x0,33⟩,
  ⟨[20,11,11],0x9,0x0,34⟩,
  ⟨[20,12,9],0x9,0x0,35⟩,
  ⟨[20,12,10],0x9,0x0,36⟩,
  ⟨[20,12,11],0x9,0x0,37⟩,
  ⟨[20,12,12],0x8,0x0,38⟩,
  ⟨[20,13,8],0x9,0x0,39⟩,
  ⟨[20,13,9],0x9,0x0,40⟩,
  ⟨[20,13,10],0x9,0x0,41⟩,
  ⟨[20,13,11],0x8,0x0,42⟩,
  ⟨[20,13,12],0x8,0x0,43⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,13,13],0x8,0x0,44⟩,
  ⟨[20,14,8],0x9,0x0,45⟩,
  ⟨[20,14,9],0x9,0x0,46⟩,
  ⟨[20,14,10],0x8,0x0,47⟩,
  ⟨[20,14,11],0x8,0x0,48⟩,
  ⟨[20,14,12],0x8,0x0,49⟩,
  ⟨[20,14,13],0x8,0x0,50⟩,
  ⟨[20,14,14],0x7,0x0,51⟩,
  ⟨[20,15,7],0x9,0x0,52⟩,
  ⟨[20,15,8],0x9,0x0,53⟩,
  ⟨[20,15,9],0x8,0x0,54⟩,
  ⟨[20,15,10],0x8,0x0,55⟩,
  ⟨[20,15,11],0x8,0x0,56⟩,
  ⟨[20,15,12],0x8,0x0,57⟩,
  ⟨[20,15,13],0x7,0x0,58⟩,
  ⟨[20,15,14],0x7,0x1000000000000000000,59⟩]
def gateData39 : Array RowGate := #[
  ⟨[20,15,15],0x7,0x0,60⟩,
  ⟨[20,16,7],0x9,0x0,61⟩,
  ⟨[20,16,8],0x8,0x0,62⟩,
  ⟨[20,16,9],0x8,0x0,63⟩,
  ⟨[20,16,10],0x8,0x0,64⟩,
  ⟨[20,16,11],0x8,0x0,65⟩,
  ⟨[20,16,12],0x7,0x0,66⟩,
  ⟨[20,16,13],0x7,0x0,67⟩,
  ⟨[20,16,14],0x7,0x0,68⟩,
  ⟨[20,16,15],0x7,0x1000000000000000000,69⟩,
  ⟨[20,16,16],0x6,0x1000000000000000,70⟩,
  ⟨[20,17,6],0x9,0x0,71⟩,
  ⟨[20,17,7],0x8,0x0,72⟩,
  ⟨[20,17,8],0x8,0x0,73⟩,
  ⟨[20,17,9],0x8,0x0,74⟩,
  ⟨[20,17,10],0x8,0x0,75⟩]
def gateData40 : Array RowGate := #[
  ⟨[20,17,11],0x7,0x0,76⟩,
  ⟨[20,17,12],0x7,0x0,77⟩,
  ⟨[20,17,13],0x7,0x0,78⟩,
  ⟨[20,17,14],0x7,0x1000000000000000000,79⟩,
  ⟨[20,17,15],0x6,0x0,80⟩,
  ⟨[20,17,16],0x6,0x1000000000000000,81⟩,
  ⟨[20,17,17],0x6,0x1000000000000000,82⟩,
  ⟨[20,18,6],0x8,0x0,83⟩,
  ⟨[20,18,7],0x8,0x0,84⟩,
  ⟨[20,18,8],0x8,0x0,85⟩,
  ⟨[20,18,9],0x8,0x0,86⟩,
  ⟨[20,18,10],0x7,0x0,87⟩,
  ⟨[20,18,11],0x7,0x0,88⟩,
  ⟨[20,18,12],0x7,0x0,89⟩,
  ⟨[20,18,13],0x7,0x0,90⟩,
  ⟨[20,18,14],0x6,0x0,91⟩]
def gateData41 : Array RowGate := #[
  ⟨[20,18,15],0x6,0x1000000000000000,92⟩,
  ⟨[20,18,16],0x6,0x1000000000000000,93⟩,
  ⟨[20,18,17],0x6,0x1001000000000000,94⟩,
  ⟨[20,18,18],0x5,0x1000000000000,95⟩,
  ⟨[20,19,6],0x8,0x0,96⟩,
  ⟨[20,19,7],0x8,0x0,97⟩,
  ⟨[20,19,8],0x8,0x0,98⟩,
  ⟨[20,19,9],0x7,0x0,99⟩,
  ⟨[20,19,10],0x7,0x0,100⟩,
  ⟨[20,19,11],0x7,0x0,101⟩,
  ⟨[20,19,12],0x7,0x0,102⟩,
  ⟨[20,19,13],0x6,0x0,103⟩,
  ⟨[20,19,14],0x6,0x1000000000000000,104⟩,
  ⟨[20,19,15],0x6,0x1000000000000000,105⟩,
  ⟨[20,19,16],0x6,0x1001000000000000,106⟩,
  ⟨[20,19,17],0x5,0x1000000000000,107⟩]
def gateData42 : Array RowGate := #[
  ⟨[20,19,18],0x5,0x1000000000000,108⟩,
  ⟨[20,19,19],0x5,0x1000000000000,109⟩,
  ⟨[20,20,5],0x8,0x0,110⟩,
  ⟨[20,20,6],0x8,0x0,111⟩,
  ⟨[20,20,7],0x8,0x0,112⟩,
  ⟨[20,20,8],0x7,0x0,113⟩,
  ⟨[20,20,9],0x7,0x0,114⟩,
  ⟨[20,20,10],0x7,0x0,115⟩,
  ⟨[20,20,11],0x7,0x0,116⟩,
  ⟨[20,20,12],0x6,0x0,117⟩,
  ⟨[20,20,13],0x6,0x0,118⟩,
  ⟨[20,20,14],0x6,0x1000000000000000,119⟩,
  ⟨[20,20,15],0x1007,0x1ac1ab064000083001000000000000000,120⟩,
  ⟨[20,20,16],0x5,0x1000000000000,121⟩,
  ⟨[20,20,17],0x5,0x1000000000000,122⟩,
  ⟨[20,20,18],0x5,0x1000000000000,123⟩]
def gateData43 : Array RowGate := #[
  ⟨[20,20,19],0x5,0x1001000000000,124⟩,
  ⟨[20,20,20],0x5,0x2c001000000000,125⟩,
  ⟨[21,10,10],0x9,0x0,32⟩,
  ⟨[21,11,10],0x9,0x0,33⟩,
  ⟨[21,11,11],0x9,0x0,34⟩,
  ⟨[21,12,9],0x9,0x0,35⟩,
  ⟨[21,12,10],0x9,0x0,36⟩,
  ⟨[21,12,11],0x8,0x0,37⟩,
  ⟨[21,12,12],0x8,0x0,38⟩,
  ⟨[21,13,8],0x9,0x0,39⟩,
  ⟨[21,13,9],0x9,0x0,40⟩,
  ⟨[21,13,10],0x8,0x0,41⟩,
  ⟨[21,13,11],0x8,0x0,42⟩,
  ⟨[21,13,12],0x8,0x0,43⟩,
  ⟨[21,13,13],0x8,0x0,44⟩,
  ⟨[21,14,8],0x9,0x0,45⟩]
def gateData44 : Array RowGate := #[
  ⟨[21,14,9],0x8,0x0,46⟩,
  ⟨[21,14,10],0x8,0x0,47⟩,
  ⟨[21,14,11],0x8,0x0,48⟩,
  ⟨[21,14,12],0x8,0x0,49⟩,
  ⟨[21,14,13],0x7,0x0,50⟩,
  ⟨[21,14,14],0x7,0x0,51⟩,
  ⟨[21,15,7],0x9,0x0,52⟩,
  ⟨[21,15,8],0x8,0x0,53⟩,
  ⟨[21,15,9],0x8,0x0,54⟩,
  ⟨[21,15,10],0x8,0x0,55⟩,
  ⟨[21,15,11],0x8,0x0,56⟩,
  ⟨[21,15,12],0x7,0x0,57⟩,
  ⟨[21,15,13],0x7,0x0,58⟩,
  ⟨[21,15,14],0x7,0x1000000000000000000,59⟩,
  ⟨[21,15,15],0x7,0x1000000000000000000,60⟩,
  ⟨[21,16,7],0x8,0x0,61⟩]
def gateData45 : Array RowGate := #[
  ⟨[21,16,8],0x8,0x0,62⟩,
  ⟨[21,16,9],0x8,0x0,63⟩,
  ⟨[21,16,10],0x8,0x0,64⟩,
  ⟨[21,16,11],0x7,0x0,65⟩,
  ⟨[21,16,12],0x7,0x0,66⟩,
  ⟨[21,16,13],0x7,0x0,67⟩,
  ⟨[21,16,14],0x7,0x1000000000000000000,68⟩,
  ⟨[21,16,15],0x6,0x1000000000000000,69⟩,
  ⟨[21,16,16],0x6,0x1000000000000000,70⟩,
  ⟨[21,17,6],0x8,0x0,71⟩,
  ⟨[21,17,7],0x8,0x0,72⟩,
  ⟨[21,17,8],0x8,0x0,73⟩,
  ⟨[21,17,9],0x8,0x0,74⟩,
  ⟨[21,17,10],0x7,0x0,75⟩,
  ⟨[21,17,11],0x7,0x0,76⟩,
  ⟨[21,17,12],0x7,0x0,77⟩]
def gateData46 : Array RowGate := #[
  ⟨[21,17,13],0x7,0x1000000000000000000,78⟩,
  ⟨[21,17,14],0x6,0x0,79⟩,
  ⟨[21,17,15],0x6,0x0,80⟩,
  ⟨[21,17,16],0x6,0x1000000000000000,81⟩,
  ⟨[21,17,17],0x6,0x1000000000000000,82⟩,
  ⟨[21,18,6],0x8,0x0,83⟩,
  ⟨[21,18,7],0x8,0x0,84⟩,
  ⟨[21,18,8],0x8,0x0,85⟩,
  ⟨[21,18,9],0x7,0x0,86⟩,
  ⟨[21,18,10],0x7,0x0,87⟩,
  ⟨[21,18,11],0x7,0x0,88⟩,
  ⟨[21,18,12],0x7,0x0,89⟩,
  ⟨[21,18,13],0x6,0x0,90⟩,
  ⟨[21,18,14],0x6,0x0,91⟩,
  ⟨[21,18,15],0x6,0x1000000000000000,92⟩,
  ⟨[21,18,16],0x6,0x1000000000000000,93⟩]
def gateData47 : Array RowGate := #[
  ⟨[21,18,17],0x5,0x1000000000000,94⟩,
  ⟨[21,18,18],0x5,0x1000000000000,95⟩,
  ⟨[21,19,6],0x8,0x0,96⟩,
  ⟨[21,19,7],0x8,0x0,97⟩,
  ⟨[21,19,8],0x7,0x0,98⟩,
  ⟨[21,19,9],0x7,0x0,99⟩,
  ⟨[21,19,10],0x7,0x0,100⟩,
  ⟨[21,19,11],0x7,0x0,101⟩,
  ⟨[21,19,12],0x6,0x0,102⟩,
  ⟨[21,19,13],0x6,0x0,103⟩,
  ⟨[21,19,14],0x6,0x1000000000000000,104⟩,
  ⟨[21,19,15],0x6,0x1000000000000000,105⟩,
  ⟨[21,19,16],0x5,0x1000000000000,106⟩,
  ⟨[21,19,17],0x5,0x1000000000000,107⟩,
  ⟨[21,19,18],0x5,0x1000000000000,108⟩,
  ⟨[21,20,5],0x8,0x0,110⟩]
def gateData48 : Array RowGate := #[
  ⟨[21,20,6],0x8,0x0,111⟩,
  ⟨[21,20,7],0x7,0x0,112⟩,
  ⟨[21,20,8],0x7,0x0,113⟩,
  ⟨[21,20,9],0x7,0x0,114⟩,
  ⟨[21,20,10],0x7,0x0,115⟩,
  ⟨[21,20,11],0x6,0x0,116⟩,
  ⟨[21,20,12],0x6,0x0,117⟩,
  ⟨[21,20,13],0x6,0x0,118⟩,
  ⟨[21,20,14],0x6,0x1000000000000000,119⟩,
  ⟨[21,20,15],0x5,0x0,120⟩,
  ⟨[21,20,16],0x5,0x1000000000000,121⟩,
  ⟨[21,20,17],0x5,0x1000000000000,122⟩,
  ⟨[21,21,5],0x8,0x0,126⟩,
  ⟨[21,21,6],0x7,0x0,127⟩,
  ⟨[21,21,7],0x7,0x0,128⟩,
  ⟨[21,21,8],0x7,0x0,129⟩]
def gateData49 : Array RowGate := #[
  ⟨[21,21,9],0x7,0x0,130⟩,
  ⟨[21,21,10],0x6,0x0,131⟩,
  ⟨[21,21,11],0x6,0x0,132⟩,
  ⟨[21,21,12],0x6,0x0,133⟩,
  ⟨[21,21,13],0x6,0x0,134⟩,
  ⟨[21,21,14],0x5,0x0,135⟩,
  ⟨[21,21,15],0x5,0x1000000000000,136⟩,
  ⟨[21,21,16],0x5,0x1000000000000,137⟩,
  ⟨[22,10,10],0x9,0x0,32⟩,
  ⟨[22,11,10],0x9,0x0,33⟩,
  ⟨[22,11,11],0x8,0x0,34⟩,
  ⟨[22,12,9],0x9,0x0,35⟩,
  ⟨[22,12,10],0x8,0x0,36⟩,
  ⟨[22,12,11],0x8,0x0,37⟩,
  ⟨[22,12,12],0x8,0x0,38⟩,
  ⟨[22,13,8],0x9,0x0,39⟩]
def gateData50 : Array RowGate := #[
  ⟨[22,13,9],0x8,0x0,40⟩,
  ⟨[22,13,10],0x8,0x0,41⟩,
  ⟨[22,13,11],0x8,0x0,42⟩,
  ⟨[22,13,12],0x8,0x0,43⟩,
  ⟨[22,13,13],0x7,0x0,44⟩,
  ⟨[22,14,8],0x8,0x0,45⟩,
  ⟨[22,14,9],0x8,0x0,46⟩,
  ⟨[22,14,10],0x8,0x0,47⟩,
  ⟨[22,14,11],0x8,0x0,48⟩,
  ⟨[22,14,12],0x7,0x0,49⟩,
  ⟨[22,14,13],0x7,0x0,50⟩,
  ⟨[22,14,14],0x7,0x0,51⟩,
  ⟨[22,15,7],0x8,0x0,52⟩,
  ⟨[22,15,8],0x8,0x0,53⟩,
  ⟨[22,15,9],0x8,0x0,54⟩,
  ⟨[22,15,10],0x8,0x0,55⟩]
def gateData51 : Array RowGate := #[
  ⟨[22,15,11],0x7,0x0,56⟩,
  ⟨[22,15,12],0x7,0x0,57⟩,
  ⟨[22,15,13],0x7,0x0,58⟩,
  ⟨[22,15,14],0x7,0x1000000000000000000,59⟩,
  ⟨[22,15,15],0x6,0x0,60⟩,
  ⟨[22,16,7],0x8,0x0,61⟩,
  ⟨[22,16,8],0x8,0x0,62⟩,
  ⟨[22,16,9],0x8,0x0,63⟩,
  ⟨[22,16,10],0x7,0x0,64⟩,
  ⟨[22,16,11],0x7,0x0,65⟩,
  ⟨[22,16,12],0x7,0x0,66⟩,
  ⟨[22,16,13],0x7,0x0,67⟩,
  ⟨[22,16,14],0x6,0x0,68⟩,
  ⟨[22,16,15],0x6,0x1000000000000000,69⟩,
  ⟨[22,16,16],0x6,0x1000000000000000,70⟩,
  ⟨[22,17,6],0x8,0x0,71⟩]
def gateData52 : Array RowGate := #[
  ⟨[22,17,7],0x8,0x0,72⟩,
  ⟨[22,17,8],0x8,0x0,73⟩,
  ⟨[22,17,9],0x7,0x0,74⟩,
  ⟨[22,17,10],0x7,0x0,75⟩,
  ⟨[22,17,11],0x7,0x0,76⟩,
  ⟨[22,17,12],0x7,0x0,77⟩,
  ⟨[22,17,13],0x6,0x0,78⟩,
  ⟨[22,17,14],0x6,0x0,79⟩,
  ⟨[22,17,15],0x6,0x1000000000000000,80⟩,
  ⟨[22,17,16],0x6,0x1001000000000000,81⟩,
  ⟨[22,17,17],0x5,0x0,82⟩,
  ⟨[22,18,6],0x8,0x0,83⟩,
  ⟨[22,18,7],0x8,0x0,84⟩,
  ⟨[22,18,8],0x7,0x0,85⟩,
  ⟨[22,18,9],0x7,0x0,86⟩,
  ⟨[22,18,10],0x7,0x0,87⟩]
def gateData53 : Array RowGate := #[
  ⟨[22,18,11],0x7,0x0,88⟩,
  ⟨[22,18,12],0x6,0x0,89⟩,
  ⟨[22,18,13],0x6,0x0,90⟩,
  ⟨[22,18,14],0x6,0x1000000000000000,91⟩,
  ⟨[22,18,15],0x6,0x1000000000000000,92⟩,
  ⟨[22,18,16],0x5,0x0,93⟩,
  ⟨[22,19,6],0x8,0x0,96⟩,
  ⟨[22,19,7],0x7,0x0,97⟩,
  ⟨[22,19,8],0x7,0x0,98⟩,
  ⟨[22,19,9],0x7,0x0,99⟩,
  ⟨[22,19,10],0x7,0x0,100⟩,
  ⟨[22,19,11],0x6,0x0,101⟩,
  ⟨[22,19,12],0x6,0x0,102⟩,
  ⟨[22,19,13],0x6,0x0,103⟩,
  ⟨[22,19,14],0x6,0x1000000000000000,104⟩,
  ⟨[22,19,15],0x5,0x0,105⟩]
def gateData54 : Array RowGate := #[
  ⟨[22,20,5],0x8,0x0,110⟩,
  ⟨[22,20,6],0x7,0x0,111⟩,
  ⟨[22,20,7],0x7,0x0,112⟩,
  ⟨[22,20,8],0x7,0x0,113⟩,
  ⟨[22,20,9],0x7,0x0,114⟩,
  ⟨[22,20,10],0x6,0x0,115⟩,
  ⟨[22,20,11],0x6,0x0,116⟩,
  ⟨[22,20,12],0x6,0x0,117⟩,
  ⟨[22,20,13],0x6,0x0,118⟩,
  ⟨[22,20,14],0x5,0x0,119⟩,
  ⟨[22,21,5],0x7,0x0,126⟩,
  ⟨[22,21,6],0x7,0x0,127⟩,
  ⟨[22,21,7],0x7,0x0,128⟩,
  ⟨[22,21,8],0x7,0x0,129⟩,
  ⟨[22,21,9],0x6,0x0,130⟩,
  ⟨[22,21,10],0x6,0x0,131⟩]
def gateData55 : Array RowGate := #[
  ⟨[22,21,11],0x6,0x0,132⟩,
  ⟨[22,21,12],0x6,0x0,133⟩,
  ⟨[22,21,13],0x5,0x0,134⟩,
  ⟨[22,22,5],0x7,0x0,143⟩,
  ⟨[22,22,6],0x7,0x0,144⟩,
  ⟨[22,22,7],0x7,0x0,145⟩,
  ⟨[22,22,8],0x6,0x0,146⟩,
  ⟨[22,22,9],0x6,0x0,147⟩,
  ⟨[22,22,10],0x6,0x0,148⟩,
  ⟨[22,22,11],0x6,0x0,149⟩,
  ⟨[22,22,12],0x5,0x0,150⟩,
  ⟨[23,10,10],0x9,0x0,32⟩,
  ⟨[23,11,10],0x8,0x0,33⟩,
  ⟨[23,11,11],0x8,0x0,34⟩,
  ⟨[23,12,9],0x8,0x0,35⟩,
  ⟨[23,12,10],0x8,0x0,36⟩]
def gateData56 : Array RowGate := #[
  ⟨[23,12,11],0x8,0x0,37⟩,
  ⟨[23,12,12],0x8,0x0,38⟩,
  ⟨[23,13,8],0x8,0x0,39⟩,
  ⟨[23,13,9],0x8,0x0,40⟩,
  ⟨[23,13,10],0x8,0x0,41⟩,
  ⟨[23,13,11],0x8,0x0,42⟩,
  ⟨[23,13,12],0x7,0x0,43⟩,
  ⟨[23,13,13],0x7,0x0,44⟩,
  ⟨[23,14,8],0x8,0x0,45⟩,
  ⟨[23,14,9],0x8,0x0,46⟩,
  ⟨[23,14,10],0x8,0x0,47⟩,
  ⟨[23,14,11],0x7,0x0,48⟩,
  ⟨[23,14,12],0x7,0x0,49⟩,
  ⟨[23,14,13],0x7,0x0,50⟩,
  ⟨[23,14,14],0x7,0x0,51⟩,
  ⟨[23,15,7],0x8,0x0,52⟩]
def gateData57 : Array RowGate := #[
  ⟨[23,15,8],0x8,0x0,53⟩,
  ⟨[23,15,9],0x8,0x0,54⟩,
  ⟨[23,15,10],0x7,0x0,55⟩,
  ⟨[23,15,11],0x7,0x0,56⟩,
  ⟨[23,15,12],0x7,0x0,57⟩,
  ⟨[23,15,13],0x7,0x0,58⟩,
  ⟨[23,15,14],0x6,0x0,59⟩,
  ⟨[23,15,15],0x6,0x0,60⟩,
  ⟨[23,16,7],0x8,0x0,61⟩,
  ⟨[23,16,8],0x8,0x0,62⟩,
  ⟨[23,16,9],0x7,0x0,63⟩,
  ⟨[23,16,10],0x7,0x0,64⟩,
  ⟨[23,16,11],0x7,0x0,65⟩,
  ⟨[23,16,12],0x7,0x0,66⟩,
  ⟨[23,16,13],0x6,0x0,67⟩,
  ⟨[23,16,14],0x6,0x0,68⟩]
def gateData58 : Array RowGate := #[
  ⟨[23,16,15],0x6,0x1000000000000000,69⟩,
  ⟨[23,17,6],0x8,0x0,71⟩,
  ⟨[23,17,7],0x8,0x0,72⟩,
  ⟨[23,17,8],0x7,0x0,73⟩,
  ⟨[23,17,9],0x7,0x0,74⟩,
  ⟨[23,17,10],0x7,0x0,75⟩,
  ⟨[23,17,11],0x7,0x0,76⟩,
  ⟨[23,17,12],0x6,0x0,77⟩,
  ⟨[23,17,13],0x6,0x0,78⟩,
  ⟨[23,17,14],0x6,0x0,79⟩,
  ⟨[23,18,6],0x8,0x0,83⟩,
  ⟨[23,18,7],0x7,0x0,84⟩,
  ⟨[23,18,8],0x7,0x0,85⟩,
  ⟨[23,18,9],0x7,0x0,86⟩,
  ⟨[23,18,10],0x7,0x0,87⟩,
  ⟨[23,18,11],0x6,0x0,88⟩]
def gateData59 : Array RowGate := #[
  ⟨[23,18,12],0x6,0x0,89⟩,
  ⟨[23,18,13],0x6,0x0,90⟩,
  ⟨[23,19,6],0x7,0x0,96⟩,
  ⟨[23,19,7],0x7,0x0,97⟩,
  ⟨[23,19,8],0x7,0x0,98⟩,
  ⟨[23,19,9],0x7,0x0,99⟩,
  ⟨[23,19,10],0x6,0x0,100⟩,
  ⟨[23,19,11],0x6,0x0,101⟩,
  ⟨[23,19,12],0x6,0x0,102⟩,
  ⟨[23,20,5],0x7,0x0,110⟩,
  ⟨[23,20,6],0x7,0x0,111⟩,
  ⟨[23,20,7],0x7,0x0,112⟩,
  ⟨[23,20,8],0x7,0x0,113⟩,
  ⟨[23,20,9],0x6,0x0,114⟩,
  ⟨[23,20,10],0x6,0x0,115⟩,
  ⟨[23,20,11],0x6,0x0,116⟩]
def gateData60 : Array RowGate := #[
  ⟨[23,21,5],0x7,0x0,126⟩,
  ⟨[23,21,6],0x7,0x0,127⟩,
  ⟨[23,21,7],0x7,0x0,128⟩,
  ⟨[23,21,8],0x6,0x0,129⟩,
  ⟨[23,21,9],0x6,0x0,130⟩,
  ⟨[23,21,10],0x6,0x0,131⟩,
  ⟨[23,22,5],0x7,0x0,143⟩,
  ⟨[23,22,6],0x7,0x0,144⟩,
  ⟨[23,22,7],0x6,0x0,145⟩,
  ⟨[23,22,8],0x6,0x0,146⟩,
  ⟨[23,22,9],0x6,0x0,147⟩,
  ⟨[23,23,5],0x7,0x0,161⟩,
  ⟨[23,23,6],0x6,0x0,162⟩,
  ⟨[23,23,7],0x6,0x0,163⟩,
  ⟨[23,23,8],0x6,0x0,164⟩,
  ⟨[24,10,10],0x8,0x0,32⟩]
def gateData61 : Array RowGate := #[
  ⟨[24,11,10],0x8,0x0,33⟩,
  ⟨[24,11,11],0x8,0x0,34⟩,
  ⟨[24,12,9],0x8,0x0,35⟩,
  ⟨[24,12,10],0x8,0x0,36⟩,
  ⟨[24,12,11],0x8,0x0,37⟩,
  ⟨[24,12,12],0x7,0x0,38⟩,
  ⟨[24,13,8],0x8,0x0,39⟩,
  ⟨[24,13,9],0x8,0x0,40⟩,
  ⟨[24,13,10],0x8,0x0,41⟩,
  ⟨[24,13,11],0x7,0x0,42⟩,
  ⟨[24,13,12],0x7,0x0,43⟩,
  ⟨[24,13,13],0x7,0x0,44⟩,
  ⟨[24,14,8],0x8,0x0,45⟩,
  ⟨[24,14,9],0x8,0x0,46⟩,
  ⟨[24,14,10],0x7,0x0,47⟩,
  ⟨[24,14,11],0x7,0x0,48⟩]
def gateData62 : Array RowGate := #[
  ⟨[24,14,12],0x7,0x0,49⟩,
  ⟨[24,14,13],0x7,0x0,50⟩,
  ⟨[24,14,14],0x6,0x0,51⟩,
  ⟨[24,15,7],0x8,0x0,52⟩,
  ⟨[24,15,8],0x8,0x0,53⟩,
  ⟨[24,15,9],0x7,0x0,54⟩,
  ⟨[24,15,10],0x7,0x0,55⟩,
  ⟨[24,15,11],0x7,0x0,56⟩,
  ⟨[24,15,12],0x7,0x0,57⟩,
  ⟨[24,15,13],0x6,0x0,58⟩,
  ⟨[24,16,7],0x8,0x0,61⟩,
  ⟨[24,16,8],0x7,0x0,62⟩,
  ⟨[24,16,9],0x7,0x0,63⟩,
  ⟨[24,16,10],0x7,0x0,64⟩,
  ⟨[24,16,11],0x7,0x0,65⟩,
  ⟨[24,16,12],0x6,0x0,66⟩]
def gateData63 : Array RowGate := #[
  ⟨[24,17,6],0x8,0x0,71⟩,
  ⟨[24,17,7],0x7,0x0,72⟩,
  ⟨[24,17,8],0x7,0x0,73⟩,
  ⟨[24,17,9],0x7,0x0,74⟩,
  ⟨[24,17,10],0x7,0x0,75⟩,
  ⟨[24,17,11],0x6,0x0,76⟩,
  ⟨[24,18,6],0x7,0x0,83⟩,
  ⟨[24,18,7],0x7,0x0,84⟩,
  ⟨[24,18,8],0x7,0x0,85⟩,
  ⟨[24,18,9],0x7,0x0,86⟩,
  ⟨[24,18,10],0x6,0x0,87⟩,
  ⟨[24,19,6],0x7,0x0,96⟩,
  ⟨[24,19,7],0x7,0x0,97⟩,
  ⟨[24,19,8],0x7,0x0,98⟩,
  ⟨[24,19,9],0x6,0x0,99⟩,
  ⟨[24,20,5],0x7,0x0,110⟩]
def gateData64 : Array RowGate := #[
  ⟨[24,20,6],0x7,0x0,111⟩,
  ⟨[24,20,7],0x7,0x0,112⟩,
  ⟨[24,20,8],0x6,0x0,113⟩,
  ⟨[24,21,5],0x7,0x0,126⟩,
  ⟨[24,21,6],0x7,0x0,127⟩,
  ⟨[24,21,7],0x6,0x0,128⟩,
  ⟨[24,22,5],0x7,0x0,143⟩,
  ⟨[24,22,6],0x6,0x0,144⟩,
  ⟨[24,23,5],0x6,0x0,161⟩,
  ⟨[25,10,10],0x8,0x0,32⟩,
  ⟨[25,11,10],0x8,0x0,33⟩,
  ⟨[25,11,11],0x8,0x0,34⟩,
  ⟨[25,12,9],0x8,0x0,35⟩,
  ⟨[25,12,10],0x8,0x0,36⟩,
  ⟨[25,12,11],0x7,0x0,37⟩,
  ⟨[25,12,12],0x7,0x0,38⟩]
def gateData65 : Array RowGate := #[
  ⟨[25,13,8],0x8,0x0,39⟩,
  ⟨[25,13,9],0x8,0x0,40⟩,
  ⟨[25,13,10],0x7,0x0,41⟩,
  ⟨[25,13,11],0x7,0x0,42⟩,
  ⟨[25,13,12],0x7,0x0,43⟩,
  ⟨[25,14,8],0x8,0x0,45⟩,
  ⟨[25,14,9],0x7,0x0,46⟩,
  ⟨[25,14,10],0x7,0x0,47⟩,
  ⟨[25,14,11],0x7,0x0,48⟩,
  ⟨[25,15,7],0x8,0x0,52⟩,
  ⟨[25,15,8],0x7,0x0,53⟩,
  ⟨[25,15,9],0x7,0x0,54⟩,
  ⟨[25,15,10],0x7,0x0,55⟩,
  ⟨[25,16,7],0x7,0x0,61⟩,
  ⟨[25,16,8],0x7,0x0,62⟩,
  ⟨[25,16,9],0x7,0x0,63⟩]
def gateData66 : Array RowGate := #[
  ⟨[25,17,6],0x7,0x0,71⟩,
  ⟨[25,17,7],0x7,0x0,72⟩,
  ⟨[25,17,8],0x7,0x0,73⟩,
  ⟨[25,18,6],0x7,0x0,83⟩,
  ⟨[25,18,7],0x7,0x0,84⟩,
  ⟨[25,19,6],0x7,0x0,96⟩,
  ⟨[25,20,5],0x7,0x0,110⟩,
  ⟨[26,10,10],0x8,0x0,32⟩,
  ⟨[26,11,10],0x8,0x0,33⟩,
  ⟨[26,11,11],0x7,0x0,34⟩,
  ⟨[26,12,9],0x8,0x0,35⟩,
  ⟨[26,12,10],0x7,0x0,36⟩,
  ⟨[26,13,8],0x8,0x0,39⟩,
  ⟨[26,13,9],0x7,0x0,40⟩,
  ⟨[26,14,8],0x7,0x0,45⟩,
  ⟨[26,15,7],0x7,0x0,52⟩]
def gateData67 : Array RowGate := #[
  ⟨[11,11,10,10],0x2010070240c,0x40020040020020041aa004002002000000000008002000000000000000000000070000000000000000000000000000000000,292⟩,
  ⟨[11,11,11,10],0x1010070240b,0x41a90040020021a80040040020020000001a700800200000000000000000006c000000000000000000000000000000,293⟩,
  ⟨[11,11,11,11],0xc060240b,0x1a60040021a51a40040020020001a3004001002000000000000000070001000000000000000000000000000,294⟩,
  ⟨[12,11,10,10],0x2010060200b,0x4004004004004004004008002002000000002000002000000000000000000000000000000000000000000000000,292⟩,
  ⟨[12,11,11,10],0x1010060200b,0x409b0040040040040040080020020000080020000000000000000001a2000000000000000000000000000000,293⟩,
  ⟨[12,11,11,11],0xc060200a,0x9b0040041a106b004004002002004008002000000000000000001000000000000000000000000000,294⟩,
  ⟨[12,12,10,10],0x100c060200b,0x4004004004004004008002002000002002000000000000000000001000000000000000000000000000000,295⟩,
  ⟨[12,12,11,10],0x100c050200a,0xd61a0004004004004008002000008002000000000000000000001000000000000000000000000000,296⟩,
  ⟨[12,12,11,11],0xc050200b,0x19f19e00419d00400400800200400800200200000000000019c001000000000000000000000000000,297⟩,
  ⟨[12,12,12,9],0x100c050200b,0xd619b004004004004008002000004002000000000000000000001000000000000000000000000000000,298⟩,
  ⟨[12,12,12,10],0x8050200a,0xbc00419a004004008002199008002000000000000000001000000000000000000000000000,299⟩,
  ⟨[12,12,12,11],0x80401c0a,0x9b087198004004002004008002000000000000001001000000000000000000000000,300⟩,
  ⟨[12,12,12,12],0x301809,0x4004002004008002000000000001001000000000000000000000,301⟩,
  ⟨[13,11,10,10],0xc060200b,0x4004004197004002002000000008001002000000000000000000001000000000000000000000000000,292⟩,
  ⟨[13,11,11,10],0xc050200a,0x196004004004008002002000195001002000000000000000000001000000000000000000000000,293⟩,
  ⟨[13,11,11,11],0x8050200a,0x194004193192004002002191008001002000000000000086000000000000000000000000000,294⟩]
def gateData68 : Array RowGate := #[
  ⟨[13,12,10,10],0xc050200a,0x190004004004008002002000001001002000000000000000000000000000000000000000000000,295⟩,
  ⟨[13,12,11,10],0x8050200a,0x9a00418f004008002000008001002000000000000000099000000000000000000000000000,296⟩,
  ⟨[13,12,11,11],0x8050200a,0x9800418e004004008002004008001001000000000000001000000000000000000000000000,297⟩,
  ⟨[13,12,12,9],0xc050200a,0x18d09a00418c00400800200018b008002000000000000000000000000000000000000000000000,298⟩,
  ⟨[13,12,12,10],0x80401c0a,0x18a004004004008002008001002000000000000001000000000000000000000000000,299⟩,
  ⟨[13,12,12,11],0x80401c0a,0xd5085189004004002004008001002000000000001001000000000000000000000000,300⟩,
  ⟨[13,12,12,12],0x301809,0x4004002004008001002000000001001000000000000000000000,301⟩,
  ⟨[13,13,10,10],0x8050200a,0x9a004188004008002000008001001002000000000000099000000000000000000000000000,302⟩,
  ⟨[13,13,11,10],0x80501c09,0x98004187004004008002008001002000000000000001000000000000000000000000,303⟩,
  ⟨[13,13,11,11],0x80401c0a,0xd5085186004004002004008001002000000000001001000000000000000000000000,304⟩,
  ⟨[13,13,12,9],0x8050200a,0x98004185004004008002004008001002000000000000001000000000000000000000000000,305⟩,
  ⟨[13,13,12,10],0x80401c09,0xd4085184004004002004008001002000000000001000000000000000000000000,306⟩,
  ⟨[13,13,12,11],0x401c09,0x183182004004181004008001000000000001001000000000000000000000,307⟩,
  ⟨[13,13,12,12],0x301808,0x18000400417f004008000000000001001000000000000000000,308⟩,
  ⟨[13,13,13,8],0xc050200a,0x17e17d00417c004004008002004008001002000000000000001000000000000000000000000000,309⟩,
  ⟨[13,13,13,9],0x80401c0a,0xd408517b004004002004008001002000000000001001000000000000000000000000,310⟩]
def gateData69 : Array RowGate := #[
  ⟨[13,13,13,10],0x401809,0x17a004004002004002000000000000001001000000000000000000000,311⟩,
  ⟨[13,13,13,11],0x301809,0x179178004177004008000000000001001000000000000000000000,312⟩,
  ⟨[13,13,13,12],0x201408,0x176004175004002000000001001000000000000000000,313⟩,
  ⟨[13,13,13,13],0x201408,0xb1174173004001000000172001001000000000000000,314⟩,
  ⟨[14,11,10,10],0xc050200a,0x4004004004008002002000008001002000000000000000001000000000000000000000000000,292⟩,
  ⟨[14,11,11,10],0xc0501c0a,0x171004004004004008002000008002000000000000000170001000000000000000000000000,293⟩,
  ⟨[14,11,11,11],0x40401c0a,0x416f00400400200400800200000000000016e001000000000000000000000000,294⟩,
  ⟨[14,12,10,10],0x40501c0a,0x4004004008002000001002000000000000000001000000000000000000000000000,295⟩,
  ⟨[14,12,11,10],0x40401c0a,0x40040040080000080020000000000000000d3001000000000000000000000000,296⟩,
  ⟨[14,12,11,11],0x80401c09,0x9706316d004004002004008001000000000000001000000000000000000000000,297⟩,
  ⟨[14,12,12,9],0x40401c0a,0x4004004008000004002000000000000000001001000000000000000000000000,298⟩,
  ⟨[14,12,12,10],0x401809,0xd2004004002008002000000000000001001000000000000000000000,299⟩,
  ⟨[14,12,12,11],0x301809,0x16c004002004001002000000000001001000000000000000000000,300⟩,
  ⟨[14,12,12,12],0x201408,0x4002008001002000000001001000000000000000000,301⟩,
  ⟨[14,13,10,10],0x40401c0a,0x40040040080000080010020000000000000d3001000000000000000000000000,302⟩,
  ⟨[14,13,11,10],0x80401809,0x9706316b00400400200800200000000000016a001000000000000000000000,303⟩]
def gateData70 : Array RowGate := #[
  ⟨[14,13,11,11],0x401c09,0x900d1004002169004001002000000000001001000000000000000000000,304⟩,
  ⟨[14,13,12,9],0x80401809,0x97063168004004002008002000000000000001001000000000000000000000,305⟩,
  ⟨[14,13,12,10],0x301809,0x167004002004001002000000000166001001000000000000000000,306⟩,
  ⟨[14,13,12,11],0x301809,0x165164004163008001000000000096001001000000000000000000,307⟩,
  ⟨[14,13,12,12],0x201408,0x4004004008002000000001001001000000000000000,308⟩,
  ⟨[14,13,13,8],0x80401809,0x162063161004004002008002000000000000001000000000000000000000000,309⟩,
  ⟨[14,13,13,9],0x401809,0xd0160004002004001002000000000001001000000000000000000000,310⟩,
  ⟨[14,13,13,10],0x301809,0xcf00400215f008002000000000096001001000000000000000000,311⟩,
  ⟨[14,13,13,11],0x301408,0xce0cd004004008002000000001001000000000000000000,312⟩,
  ⟨[14,13,13,12],0x201408,0xcc00415e004008000000001001001000000000000000,313⟩,
  ⟨[14,13,13,13],0x101007,0x63004008002000001001000000000000000,314⟩,
  ⟨[14,14,10,10],0x401809,0xd2004004002008002000000000000001000000000000000000000000,315⟩,
  ⟨[14,14,11,10],0x401809,0x900d100400200400100200000000015d001000000000000000000000,316⟩,
  ⟨[14,14,11,11],0x301809,0x15c0ca00415b0080010000000000cb001000000000000000000000,317⟩,
  ⟨[14,14,12,9],0x401809,0xd015a004002004001000000000000001001000000000000000000000,318⟩,
  ⟨[14,14,12,10],0x301809,0xcf004002008001002000000000096001001000000000000000000,319⟩]
def gateData71 : Array RowGate := #[
  ⟨[14,14,12,11],0x301808,0xce0cd004004008001002000000001001000000000000000000,320⟩,
  ⟨[14,14,12,12],0x201408,0xcc004004008001000000001001001000000000000000,321⟩,
  ⟨[14,14,13,8],0x80401809,0x159158157156004002004001000000000000155000000000000000000000000,322⟩,
  ⟨[14,14,13,9],0x301809,0x1540040021530080020000000000cb001000000000000000000000,323⟩,
  ⟨[14,14,13,10],0x301408,0x152004004008001000000000001001000000000000000000,324⟩,
  ⟨[14,14,13,11],0x201408,0x6b0c9004008002000000001001001000000000000000,325⟩,
  ⟨[14,14,13,12],0x101007,0x63004008002000001000000000000000000,326⟩,
  ⟨[14,14,13,13],0x101007,0xc8151004008000001001000000000000000,327⟩,
  ⟨[14,14,14,8],0x401809,0x15014f0ca00414e0080020000000000b6001000000000000000000000,328⟩,
  ⟨[14,14,14,9],0x301408,0x14d14c004008001002000000001001000000000000000000,329⟩,
  ⟨[14,14,14,10],0x201408,0x6b0c9004008002000000001001001000000000000000,330⟩,
  ⟨[14,14,14,11],0x101007,0x63004008002000001000000000000000000,331⟩,
  ⟨[14,14,14,12],0x101007,0xc814b004008000001001000000000000000,332⟩,
  ⟨[14,14,14,13],0x6,0x1001000000000000,333⟩,
  ⟨[14,14,14,14],0x5,0x1000000000000,334⟩,
  ⟨[14,16,14,14],0x805,0x4002001001000000000,383⟩]
def gateData72 : Array RowGate := #[
  ⟨[14,17,14,13],0xc05,0x14a004002001000000000000,421⟩,
  ⟨[15,11,10,10],0xc0501c09,0x149004004148008002002000001001000000000000000000001000000000000000000000,292⟩,
  ⟨[15,11,11,10],0x40401c0a,0x4004008002000008001002000000000000095001000000000000000000000000,293⟩,
  ⟨[15,11,11,11],0x401809,0x147004004002008001002000000000001000000000000000000000000,294⟩,
  ⟨[15,12,10,10],0x80501c0a,0x4004004004008002000001001002000000000000001000000000000000000000000000,295⟩,
  ⟨[15,12,11,10],0x80401809,0x81004004004008002002000000000000000001000000000000000000000000,296⟩,
  ⟨[15,12,11,11],0x401809,0x146004004002008001000000000000001000000000000000000000000,297⟩,
  ⟨[15,12,12,9],0x80501c09,0x81004145004004008002004002000000000000000001000000000000000000000000,298⟩,
  ⟨[15,12,12,10],0x401809,0xc7004004002008002000000000000001001000000000000000000000,299⟩,
  ⟨[15,12,12,11],0x301809,0x144004004004008002000000000001001000000000000000000000,300⟩,
  ⟨[15,12,12,12],0x201408,0x4004004008002000000001001000000000000000000,301⟩,
  ⟨[15,13,10,10],0x401809,0x4004008002001001000000000000001000000000000000000000000,302⟩,
  ⟨[15,13,11,10],0x401809,0x143004004002008002000000000000084001000000000000000000000,303⟩,
  ⟨[15,13,11,11],0x401809,0xc60c5004004004008002000000000001001000000000000000000000,304⟩,
  ⟨[15,13,12,9],0x401809,0x142004004002008002000000000000001001000000000000000000000,305⟩,
  ⟨[15,13,12,10],0x301809,0x141004004004008002000000000083001001000000000000000000,306⟩]
def gateData73 : Array RowGate := #[
  ⟨[15,13,12,11],0x301407,0x14013f004004008000000000001000000000000000000,307⟩,
  ⟨[15,13,12,12],0x201408,0x13e00413d00400200000013c001001000000000000000,308⟩,
  ⟨[15,13,13,8],0x80401809,0x13b13a139004004002008002000000000000001000000000000000000000000,309⟩,
  ⟨[15,13,13,9],0x401809,0xc3138004004004008002000000000001001000000000000000000000,310⟩,
  ⟨[15,13,13,10],0x301407,0xc2004004004002000000000001000000000000000000,311⟩,
  ⟨[15,13,13,11],0x201408,0xc10c0137004002000000001001000000000000000000,312⟩,
  ⟨[15,13,13,12],0x101007,0x92136008000000001001000000000000000,313⟩,
  ⟨[15,13,13,13],0x101007,0x62004008002000001001000000000000000,314⟩,
  ⟨[15,14,10,10],0x401809,0xc7004004002008002000000000000001000000000000000000000000,315⟩,
  ⟨[15,14,11,10],0x401809,0xc60c50040040040080020000000000c4001000000000000000000000,316⟩,
  ⟨[15,14,11,11],0x301407,0x135082004004008000000000000000000000000000000,317⟩,
  ⟨[15,14,12,9],0x401809,0xc3134004004004008000000000000001001000000000000000000000,318⟩,
  ⟨[15,14,12,10],0x301407,0xc2004004008002000000000001000000000000000000,319⟩,
  ⟨[15,14,12,11],0x201408,0xc10c0004001002000000001001000000000000000000,320⟩,
  ⟨[15,14,12,12],0x101007,0x92008001000000001001000000000000000,321⟩,
  ⟨[15,14,13,8],0x80401808,0x133132131130004004004008000000000000000000000000000000000000,322⟩]
def gateData74 : Array RowGate := #[
  ⟨[15,14,13,9],0x301407,0x12f004004004002000000000000000000000000000000,323⟩,
  ⟨[15,14,13,10],0x201408,0x810040040010000000000bd001000000000000000000,324⟩,
  ⟨[15,14,13,11],0x101007,0x6f008002000000001001000000000000000,325⟩,
  ⟨[15,14,13,12],0x101007,0x62004008002000001001000000000000000,326⟩,
  ⟨[15,14,13,13],0x1007,0xbf004008000001001000000000000000,327⟩,
  ⟨[15,14,14,8],0x301407,0x12e082004004002000000000000000000000000000000,328⟩,
  ⟨[15,14,14,9],0x301407,0xba093080004001002000000001000000000000000000,329⟩,
  ⟨[15,14,14,10],0x101007,0x6f008002000000001001000000000000000,330⟩,
  ⟨[15,14,14,11],0x101007,0x62004008002000001001000000000000000,331⟩,
  ⟨[15,14,14,12],0x1007,0xbf004008000001001001000000000000,332⟩,
  ⟨[15,14,14,13],0x5,0x1000000000000,333⟩,
  ⟨[15,14,14,14],0x5,0x1001000000000,334⟩,
  ⟨[15,15,10,10],0x301809,0x12d004004008001000000000000083001000000000000000000000,335⟩,
  ⟨[15,15,11,10],0x301407,0xbe082004008002000000000001000000000000000000,336⟩,
  ⟨[15,15,11,11],0x301407,0x94093080004001002000000001000000000000000000,337⟩,
  ⟨[15,15,12,9],0x301407,0xbe082004004002000000000001000000000000000000,338⟩]
def gateData75 : Array RowGate := #[
  ⟨[15,15,12,10],0x201408,0x810040040010000000000bd001000000000000000000,339⟩,
  ⟨[15,15,12,11],0x101007,0x6f008002000000001001000000000000000,340⟩,
  ⟨[15,15,12,12],0x101007,0x62004008002000001001001000000000000,341⟩,
  ⟨[15,15,13,8],0x301407,0x12c12b004008002000000000000000000000000000000,342⟩,
  ⟨[15,15,13,9],0x301407,0x940bc00412a004002000000001000000000000000000,343⟩,
  ⟨[15,15,13,10],0x101007,0x129008002000000001001000000000000000,344⟩,
  ⟨[15,15,13,11],0x101007,0x62004008000000001001000000000000000,345⟩,
  ⟨[15,15,13,12],0x101007,0xbb128004002000001001001000000000000,346⟩,
  ⟨[15,15,13,13],0xc06,0x4008000001001000000000000,347⟩,
  ⟨[15,15,14,8],0x301407,0x127126080004001002000000001000000000000000000,348⟩,
  ⟨[15,15,14,9],0x101007,0x6f008001000000001001000000000000000,349⟩,
  ⟨[15,15,14,10],0x101007,0x62008001000000001001000000000000000,350⟩,
  ⟨[15,15,14,11],0x101007,0xbb004008002000001001001000000000000,351⟩,
  ⟨[15,15,14,12],0xc06,0x4008000001001000000000000,352⟩,
  ⟨[15,15,14,13],0x5,0x1000000000000,353⟩,
  ⟨[15,15,14,14],0x805,0x94004001001000000000,354⟩]
def gateData76 : Array RowGate := #[
  ⟨[15,15,15,7],0x301407,0xba093080004001002000000001000000000000000000,355⟩,
  ⟨[15,15,15,8],0x101007,0x6f008001000000001000000000000000000,356⟩,
  ⟨[15,15,15,9],0x101007,0x62004008000000001001000000000000000,357⟩,
  ⟨[15,15,15,10],0x101007,0x92004008002000001001001000000000000,358⟩,
  ⟨[15,15,15,11],0x5,0x1000000000000,359⟩,
  ⟨[15,15,15,12],0x5,0x1000000000000,360⟩,
  ⟨[15,15,15,13],0x5,0x1000000000000,361⟩,
  ⟨[15,15,15,14],0x5,0x1001000000000,362⟩,
  ⟨[15,15,15,15],0x4,0x1000000000,363⟩,
  ⟨[15,17,17,17],0x3,0x1000000,453⟩,
  ⟨[15,18,17,17],0x3,0x1000000,504⟩,
  ⟨[15,20,20,15],0x3,0x2c000000,684⟩,
  ⟨[16,11,10,10],0x40401c0a,0x4004002002000008001000000000000000125001001000000000000000000000,292⟩,
  ⟨[16,11,11,10],0x401809,0x4004002000008002000000000000124001000000000000000000000,293⟩,
  ⟨[16,11,11,11],0x401809,0x6b123004002004001002000000000122001000000000000000000000,294⟩,
  ⟨[16,12,10,10],0x401809,0x4004002000001002000000000000001001000000000000000000000,295⟩]
def gateData77 : Array RowGate := #[
  ⟨[16,12,11,10],0x401809,0xb80040080020010020000000000000b7001000000000000000000000,296⟩,
  ⟨[16,12,11,11],0x401808,0x1210b5004002008001002000000000000000000000000000000000,297⟩,
  ⟨[16,12,12,9],0x401809,0x120004008002004002000000000000001001000000000000000000000,298⟩,
  ⟨[16,12,12,10],0x201408,0x4002001002000000000001001000000000000000000,299⟩,
  ⟨[16,12,12,11],0x301407,0xb9004004008001000000000000000000000000000000,300⟩,
  ⟨[16,12,12,12],0x201408,0x4004004008001000000001001000000000000000000,301⟩,
  ⟨[16,13,10,10],0x401809,0xb80040080020010010000000000000b7001000000000000000000000,302⟩,
  ⟨[16,13,11,10],0x201408,0x40020010020000000000b6001000000000000000000,303⟩,
  ⟨[16,13,11,11],0x301407,0x6b004004008001000000000000000000000000000000,304⟩,
  ⟨[16,13,12,9],0x401808,0x11f0b5004002008001002000000000001001000000000000000000,305⟩,
  ⟨[16,13,12,10],0x301407,0x11e004004008001000000000001000000000000000000,306⟩,
  ⟨[16,13,12,11],0x201408,0xb2004004008002000000001001000000000000000000,307⟩,
  ⟨[16,13,12,12],0x6,0x1000000000000000,308⟩,
  ⟨[16,13,13,8],0x401808,0x11d11c004002008001002000000000000000000000000000000000,309⟩,
  ⟨[16,13,13,9],0x301407,0x11b004004008001000000000000000000000000000000,310⟩,
  ⟨[16,13,13,10],0x301407,0xb4004004004008002000000001000000000000000000,311⟩]
def gateData78 : Array RowGate := #[
  ⟨[16,13,13,11],0x6,0x0,312⟩,
  ⟨[16,13,13,12],0x6,0x1000000000000000,313⟩,
  ⟨[16,13,13,13],0x6,0x1000000000000000,314⟩,
  ⟨[16,14,10,10],0x201408,0x4002001002000000000000000000000000000000000,315⟩,
  ⟨[16,14,11,10],0x301407,0x6b004004008001000000000000000000000000000000,316⟩,
  ⟨[16,14,11,11],0x301407,0x11a07f004004008002000000000000000000000000000,317⟩,
  ⟨[16,14,12,9],0x301407,0x119004004008002000000000000000000000000000000,318⟩,
  ⟨[16,14,12,10],0x301407,0xb4004004008001002000000001000000000000000000,319⟩,
  ⟨[16,14,12,11],0x6,0x0,320⟩,
  ⟨[16,14,12,12],0x6,0x1000000000000000,321⟩,
  ⟨[16,14,13,8],0x301407,0x118004004008002000000000000000000000000000000,322⟩,
  ⟨[16,14,13,9],0x301407,0x117004004004008002000000000000000000000000000,323⟩,
  ⟨[16,14,13,10],0x6,0x0,324⟩,
  ⟨[16,14,13,11],0x6,0x1000000000000000,325⟩,
  ⟨[16,14,13,12],0x6,0x1000000000000000,326⟩,
  ⟨[16,14,13,13],0x5,0x0,327⟩]
def gateData79 : Array RowGate := #[
  ⟨[16,14,14,8],0x301407,0x11607f004004008002000000000000000000000000000,328⟩,
  ⟨[16,14,14,9],0x6,0x0,329⟩,
  ⟨[16,14,14,10],0x6,0x1000000000000000,330⟩,
  ⟨[16,14,14,11],0x6,0x1000000000000000,331⟩,
  ⟨[16,14,14,12],0xc06,0x115008000001001000000000000,332⟩,
  ⟨[16,14,14,13],0x5,0x1000000000000,333⟩,
  ⟨[16,14,14,14],0x5,0x1001000000000,334⟩,
  ⟨[16,15,10,10],0x301407,0x114004004001002000000000000000000000000000000,335⟩,
  ⟨[16,15,11,10],0x301407,0xb307f004008001002000000001000000000000000000,336⟩,
  ⟨[16,15,11,11],0x6,0x0,337⟩,
  ⟨[16,15,12,9],0x301407,0xb307f004004008002000000001000000000000000000,338⟩,
  ⟨[16,15,12,10],0x6,0x0,339⟩,
  ⟨[16,15,12,11],0x6,0x1000000000000000,340⟩,
  ⟨[16,15,12,12],0x6,0x1001000000000000,341⟩,
  ⟨[16,15,13,8],0x301407,0x113112004008001002000000000000000000000000000,342⟩,
  ⟨[16,15,13,9],0x6,0x0,343⟩]
def gateData80 : Array RowGate := #[
  ⟨[16,15,13,10],0x6,0x1000000000000000,344⟩,
  ⟨[16,15,13,11],0x6,0x1000000000000000,345⟩,
  ⟨[16,15,13,12],0x5,0x1000000000000,346⟩,
  ⟨[16,15,13,13],0xc06,0x4008000001001000000000000,347⟩,
  ⟨[16,15,14,8],0x6,0x0,348⟩,
  ⟨[16,15,14,9],0x6,0x1000000000000000,349⟩,
  ⟨[16,15,14,10],0x6,0x1000000000000000,350⟩,
  ⟨[16,15,14,11],0x5,0x1000000000000,351⟩,
  ⟨[16,15,14,12],0xc06,0x4008000001001000000000000,352⟩,
  ⟨[16,15,14,13],0xc05,0x111004002001000000000000,353⟩,
  ⟨[16,15,14,14],0x5,0x1001000000000,354⟩,
  ⟨[16,15,15,7],0x6,0x0,355⟩,
  ⟨[16,15,15,8],0x6,0x0,356⟩,
  ⟨[16,15,15,9],0x6,0x1000000000000000,357⟩,
  ⟨[16,15,15,10],0x5,0x1000000000000,358⟩,
  ⟨[16,15,15,11],0x5,0x1000000000000,359⟩]
def gateData81 : Array RowGate := #[
  ⟨[16,15,15,12],0x5,0x1000000000000,360⟩,
  ⟨[16,15,15,13],0x5,0x1001000000000,361⟩,
  ⟨[16,15,15,14],0x5,0x1001000000000,362⟩,
  ⟨[16,15,15,15],0x4,0x1000000000,363⟩,
  ⟨[16,16,10,10],0x201408,0xb2004008001002000000001000000000000000000000,364⟩,
  ⟨[16,16,11,10],0x6,0x0,365⟩,
  ⟨[16,16,11,11],0x6,0x0,366⟩,
  ⟨[16,16,12,9],0x6,0x0,367⟩,
  ⟨[16,16,12,10],0x6,0x0,368⟩,
  ⟨[16,16,12,11],0x6,0x1000000000000000,369⟩,
  ⟨[16,16,12,12],0x5,0x1000000000000,370⟩,
  ⟨[16,16,13,8],0x6,0x0,371⟩,
  ⟨[16,16,13,9],0x6,0x0,372⟩,
  ⟨[16,16,13,10],0x6,0x1000000000000000,373⟩,
  ⟨[16,16,13,11],0x5,0x0,374⟩,
  ⟨[16,16,13,12],0x5,0x1000000000000,375⟩]
def gateData82 : Array RowGate := #[
  ⟨[16,16,13,13],0x5,0x1000000000000,376⟩,
  ⟨[16,16,14,8],0x6,0x0,377⟩,
  ⟨[16,16,14,9],0x6,0x1000000000000000,378⟩,
  ⟨[16,16,14,10],0x5,0x0,379⟩,
  ⟨[16,16,14,11],0x5,0x1000000000000,380⟩,
  ⟨[16,16,14,12],0x5,0x1000000000000,381⟩,
  ⟨[16,16,14,13],0x5,0x1001000000000,382⟩,
  ⟨[16,16,14,14],0x5,0x1001000000000,383⟩,
  ⟨[16,16,15,7],0x6,0x0,384⟩,
  ⟨[16,16,15,8],0x6,0x0,385⟩,
  ⟨[16,16,15,9],0x5,0x0,386⟩,
  ⟨[16,16,15,10],0x5,0x1000000000000,387⟩,
  ⟨[16,16,15,11],0x5,0x1000000000000,388⟩,
  ⟨[16,16,15,12],0x5,0x1001000000000,389⟩,
  ⟨[16,16,15,13],0x5,0x1000000000000,390⟩,
  ⟨[16,16,15,14],0x4,0x1000000000,391⟩]
def gateData83 : Array RowGate := #[
  ⟨[16,16,15,15],0x4,0x1000000000,392⟩,
  ⟨[16,16,16,7],0x6,0x0,393⟩,
  ⟨[16,16,16,8],0x5,0x0,394⟩,
  ⟨[16,16,16,9],0x5,0x1000000000000,395⟩,
  ⟨[16,16,16,10],0x5,0x1000000000000,396⟩,
  ⟨[16,16,16,11],0x5,0x1001000000000,397⟩,
  ⟨[16,16,16,12],0x5,0x1001000000000,398⟩,
  ⟨[16,16,16,13],0x4,0x1000000000,399⟩,
  ⟨[16,16,16,14],0x4,0x1000000000,400⟩,
  ⟨[16,16,16,15],0x4,0x1001000000,401⟩,
  ⟨[16,16,16,16],0x4,0x1001000000,402⟩,
  ⟨[17,11,10,10],0x401809,0x4008002000001000000000000000001001000000000000000000000,292⟩,
  ⟨[17,11,11,10],0x401808,0x4004008000008002000000000000001000000000000000000000,293⟩,
  ⟨[17,11,11,11],0x7,0x0,294⟩,
  ⟨[17,12,10,10],0x401808,0x4004008000001002000000000000001000000000000000000000,295⟩,
  ⟨[17,12,11,10],0x7,0x0,296⟩]
def gateData84 : Array RowGate := #[
  ⟨[17,12,11,11],0x7,0x0,297⟩,
  ⟨[17,12,12,9],0x7,0x0,298⟩,
  ⟨[17,12,12,10],0x7,0x1000000000000000000,299⟩,
  ⟨[17,12,12,11],0x6,0x0,300⟩,
  ⟨[17,12,12,12],0x6,0x1000000000000000,301⟩,
  ⟨[17,13,10,10],0x7,0x0,302⟩,
  ⟨[17,13,11,10],0x7,0x1000000000000000000,303⟩,
  ⟨[17,13,11,11],0x6,0x0,304⟩,
  ⟨[17,13,12,9],0x7,0x1000000000000000000,305⟩,
  ⟨[17,13,12,10],0x6,0x0,306⟩,
  ⟨[17,13,12,11],0x6,0x1000000000000000,307⟩,
  ⟨[17,13,12,12],0x6,0x1000000000000000,308⟩,
  ⟨[17,13,13,8],0x7,0x0,309⟩,
  ⟨[17,13,13,9],0x6,0x0,310⟩,
  ⟨[17,13,13,10],0x6,0x1000000000000000,311⟩,
  ⟨[17,13,13,11],0x6,0x0,312⟩]
def gateData85 : Array RowGate := #[
  ⟨[17,13,13,12],0x6,0x1000000000000000,313⟩,
  ⟨[17,13,13,13],0x5,0x0,314⟩,
  ⟨[17,14,10,10],0x7,0x0,315⟩,
  ⟨[17,14,11,10],0x6,0x0,316⟩,
  ⟨[17,14,11,11],0x6,0x0,317⟩,
  ⟨[17,14,12,9],0x6,0x0,318⟩,
  ⟨[17,14,12,10],0x6,0x0,319⟩,
  ⟨[17,14,12,11],0x6,0x0,320⟩,
  ⟨[17,14,12,12],0x6,0x1000000000000000,321⟩,
  ⟨[17,14,13,8],0x6,0x0,322⟩,
  ⟨[17,14,13,9],0x6,0x0,323⟩,
  ⟨[17,14,13,10],0x6,0x0,324⟩,
  ⟨[17,14,13,11],0x6,0x1000000000000000,325⟩,
  ⟨[17,14,13,12],0x5,0x0,326⟩,
  ⟨[17,14,13,13],0x5,0x0,327⟩,
  ⟨[17,14,14,8],0x6,0x0,328⟩]
def gateData86 : Array RowGate := #[
  ⟨[17,14,14,9],0x6,0x0,329⟩,
  ⟨[17,14,14,10],0x6,0x1000000000000000,330⟩,
  ⟨[17,14,14,11],0x5,0x0,331⟩,
  ⟨[17,14,14,12],0xc06,0xb1004000001001000000000000,332⟩,
  ⟨[17,14,14,13],0x5,0x1000000000000,333⟩,
  ⟨[17,14,14,14],0x5,0x1001000000000,334⟩,
  ⟨[17,15,10,10],0x6,0x0,335⟩,
  ⟨[17,15,11,10],0x6,0x1000000000000000,336⟩,
  ⟨[17,15,11,11],0x6,0x0,337⟩,
  ⟨[17,15,12,9],0x6,0x0,338⟩,
  ⟨[17,15,12,10],0x6,0x0,339⟩,
  ⟨[17,15,12,11],0x6,0x1000000000000000,340⟩,
  ⟨[17,15,12,12],0x5,0x1000000000000,341⟩,
  ⟨[17,15,13,8],0x6,0x0,342⟩,
  ⟨[17,15,13,9],0x6,0x0,343⟩,
  ⟨[17,15,13,10],0x6,0x1000000000000000,344⟩]
def gateData87 : Array RowGate := #[
  ⟨[17,15,13,11],0x5,0x0,345⟩,
  ⟨[17,15,13,12],0x5,0x1000000000000,346⟩,
  ⟨[17,15,13,13],0xc06,0x91008000001001000000000000,347⟩,
  ⟨[17,15,14,8],0x6,0x0,348⟩,
  ⟨[17,15,14,9],0x6,0x1000000000000000,349⟩,
  ⟨[17,15,14,10],0x5,0x0,350⟩,
  ⟨[17,15,14,11],0x5,0x1000000000000,351⟩,
  ⟨[17,15,14,12],0xc06,0x91008000110001000000000000,352⟩,
  ⟨[17,15,14,13],0x5,0x1000000000000,353⟩,
  ⟨[17,15,14,14],0x5,0x1001000000000,354⟩,
  ⟨[17,15,15,7],0x6,0x0,355⟩,
  ⟨[17,15,15,8],0x6,0x0,356⟩,
  ⟨[17,15,15,9],0x5,0x0,357⟩,
  ⟨[17,15,15,10],0x5,0x1000000000000,358⟩,
  ⟨[17,15,15,11],0x5,0x1000000000000,359⟩,
  ⟨[17,15,15,12],0x5,0x1000000000000,360⟩]
def gateData88 : Array RowGate := #[
  ⟨[17,15,15,13],0x5,0x1001000000000,361⟩,
  ⟨[17,15,15,14],0x4,0x1000000000,362⟩,
  ⟨[17,15,15,15],0x4,0x1000000000,363⟩,
  ⟨[17,16,10,10],0x6,0x0,364⟩,
  ⟨[17,16,11,10],0x6,0x0,365⟩,
  ⟨[17,16,11,11],0x6,0x0,366⟩,
  ⟨[17,16,12,9],0x6,0x0,367⟩,
  ⟨[17,16,12,10],0x6,0x0,368⟩,
  ⟨[17,16,12,11],0x5,0x0,369⟩,
  ⟨[17,16,12,12],0x5,0x1000000000000,370⟩,
  ⟨[17,16,13,8],0x6,0x0,371⟩,
  ⟨[17,16,13,9],0x6,0x0,372⟩,
  ⟨[17,16,13,10],0x5,0x0,373⟩,
  ⟨[17,16,13,11],0x5,0x0,374⟩,
  ⟨[17,16,13,12],0x5,0x1000000000000,375⟩,
  ⟨[17,16,13,13],0x5,0x1000000000000,376⟩]
def gateData89 : Array RowGate := #[
  ⟨[17,16,14,8],0x6,0x0,377⟩,
  ⟨[17,16,14,9],0x5,0x0,378⟩,
  ⟨[17,16,14,10],0x5,0x0,379⟩,
  ⟨[17,16,14,11],0x5,0x1000000000000,380⟩,
  ⟨[17,16,14,12],0x5,0x1000000000000,381⟩,
  ⟨[17,16,14,13],0x5,0x1001000000000,382⟩,
  ⟨[17,16,14,14],0x4,0x1000000000,383⟩,
  ⟨[17,16,15,7],0x6,0x0,384⟩,
  ⟨[17,16,15,8],0x5,0x0,385⟩,
  ⟨[17,16,15,9],0x5,0x0,386⟩,
  ⟨[17,16,15,10],0x5,0x1000000000000,387⟩,
  ⟨[17,16,15,11],0x5,0x1000000000000,388⟩,
  ⟨[17,16,15,12],0x5,0x1001000000000,389⟩,
  ⟨[17,16,15,13],0x4,0x1000000000,390⟩,
  ⟨[17,16,15,14],0x4,0x1000000000,391⟩,
  ⟨[17,16,15,15],0x4,0x1000000000,392⟩]
def gateData90 : Array RowGate := #[
  ⟨[17,16,16,7],0x5,0x0,393⟩,
  ⟨[17,16,16,8],0x5,0x0,394⟩,
  ⟨[17,16,16,9],0x5,0x1000000000000,395⟩,
  ⟨[17,16,16,10],0x5,0x1000000000000,396⟩,
  ⟨[17,16,16,11],0x5,0x1001000000000,397⟩,
  ⟨[17,16,16,12],0x4,0x1000000000,398⟩,
  ⟨[17,16,16,13],0x4,0x1000000000,399⟩,
  ⟨[17,16,16,14],0x4,0x1000000000,400⟩,
  ⟨[17,16,16,15],0x4,0x2c001000000,401⟩,
  ⟨[17,16,16,16],0x4,0x1001000000,402⟩,
  ⟨[17,17,10,10],0x6,0x0,403⟩,
  ⟨[17,17,11,10],0x6,0x1000000000000000,404⟩,
  ⟨[17,17,11,11],0x5,0x0,405⟩,
  ⟨[17,17,12,9],0x6,0x0,406⟩,
  ⟨[17,17,12,10],0x5,0x0,407⟩,
  ⟨[17,17,12,11],0x5,0x1000000000000,408⟩]
def gateData91 : Array RowGate := #[
  ⟨[17,17,12,12],0x5,0x1000000000000,409⟩,
  ⟨[17,17,13,8],0x6,0x0,410⟩,
  ⟨[17,17,13,9],0x5,0x0,411⟩,
  ⟨[17,17,13,10],0x5,0x1000000000000,412⟩,
  ⟨[17,17,13,11],0x5,0x1000000000000,413⟩,
  ⟨[17,17,13,12],0x5,0x1000000000000,414⟩,
  ⟨[17,17,13,13],0x5,0x1000000000000,415⟩,
  ⟨[17,17,14,8],0x5,0x0,416⟩,
  ⟨[17,17,14,9],0x5,0x0,417⟩,
  ⟨[17,17,14,10],0x5,0x1000000000000,418⟩,
  ⟨[17,17,14,11],0x5,0x1000000000000,419⟩,
  ⟨[17,17,14,12],0x5,0x1000000000000,420⟩,
  ⟨[17,17,14,13],0x4,0x1000000000,421⟩,
  ⟨[17,17,14,14],0x4,0x1000000000,422⟩,
  ⟨[17,17,15,7],0x5,0x0,423⟩,
  ⟨[17,17,15,8],0x5,0x0,424⟩]
def gateData92 : Array RowGate := #[
  ⟨[17,17,15,9],0x5,0x0,425⟩,
  ⟨[17,17,15,10],0x5,0x1000000000000,426⟩,
  ⟨[17,17,15,11],0x5,0x1000000000000,427⟩,
  ⟨[17,17,15,12],0x4,0x1000000000,428⟩,
  ⟨[17,17,15,13],0x4,0x1000000000,429⟩,
  ⟨[17,17,15,14],0x4,0x1000000000,430⟩,
  ⟨[17,17,16,7],0x5,0x0,432⟩,
  ⟨[17,17,16,8],0x5,0x0,433⟩,
  ⟨[17,17,16,9],0x5,0x1000000000000,434⟩,
  ⟨[17,17,16,10],0x5,0x1000000000000,435⟩,
  ⟨[17,17,16,11],0x4,0x1000000000,436⟩,
  ⟨[17,17,16,12],0x4,0x1000000000,437⟩,
  ⟨[17,17,16,13],0x4,0x1000000000,438⟩,
  ⟨[17,17,16,14],0x4,0x2c000000000,439⟩,
  ⟨[17,17,16,15],0x4,0x1001000000,440⟩,
  ⟨[17,17,16,16],0x3,0x1000000,441⟩]
def gateData93 : Array RowGate := #[
  ⟨[17,17,17,6],0x5,0x0,442⟩,
  ⟨[17,17,17,7],0x5,0x1000000000000,443⟩,
  ⟨[17,17,17,8],0x5,0x1000000000000,444⟩,
  ⟨[17,17,17,9],0x5,0x1000000000000,445⟩,
  ⟨[17,17,17,10],0x4,0x1000000000,446⟩,
  ⟨[17,17,17,11],0x4,0x1000000000,447⟩,
  ⟨[17,17,17,12],0x4,0x1000000000,448⟩,
  ⟨[17,17,17,13],0x4,0x1000000000,449⟩,
  ⟨[17,17,17,14],0x4,0x1001000000,450⟩,
  ⟨[17,17,17,15],0x3,0x1000000,451⟩,
  ⟨[18,11,10,10],0x7,0x0,292⟩,
  ⟨[18,11,11,10],0x7,0x0,293⟩,
  ⟨[18,11,11,11],0x7,0x0,294⟩,
  ⟨[18,12,10,10],0x7,0x0,295⟩,
  ⟨[18,12,11,10],0x7,0x0,296⟩,
  ⟨[18,12,11,11],0x6,0x0,297⟩]
def gateData94 : Array RowGate := #[
  ⟨[18,12,12,9],0x7,0x0,298⟩,
  ⟨[18,12,12,10],0x6,0x0,299⟩,
  ⟨[18,12,12,11],0x6,0x0,300⟩,
  ⟨[18,12,12,12],0x6,0x1000000000000000,301⟩,
  ⟨[18,13,10,10],0x7,0x0,302⟩,
  ⟨[18,13,11,10],0x6,0x0,303⟩,
  ⟨[18,13,11,11],0x6,0x0,304⟩,
  ⟨[18,13,12,9],0x6,0x0,305⟩,
  ⟨[18,13,12,10],0x6,0x0,306⟩,
  ⟨[18,13,12,11],0x6,0x1000000000000000,307⟩,
  ⟨[18,13,12,12],0x6,0x1000000000000000,308⟩,
  ⟨[18,13,13,8],0x6,0x0,309⟩,
  ⟨[18,13,13,9],0x6,0x0,310⟩,
  ⟨[18,13,13,10],0x6,0x1000000000000000,311⟩,
  ⟨[18,13,13,11],0x6,0x1000000000000000,312⟩,
  ⟨[18,13,13,12],0x5,0x1000000000000,313⟩]
def gateData95 : Array RowGate := #[
  ⟨[18,13,13,13],0x5,0x1000000000000,314⟩,
  ⟨[18,14,10,10],0x6,0x0,315⟩,
  ⟨[18,14,11,10],0x6,0x0,316⟩,
  ⟨[18,14,11,11],0x6,0x0,317⟩,
  ⟨[18,14,12,9],0x6,0x0,318⟩,
  ⟨[18,14,12,10],0x6,0x0,319⟩,
  ⟨[18,14,12,11],0x6,0x1000000000000000,320⟩,
  ⟨[18,14,12,12],0x5,0x1000000000000,321⟩,
  ⟨[18,14,13,8],0x6,0x0,322⟩,
  ⟨[18,14,13,9],0x6,0x0,323⟩,
  ⟨[18,14,13,10],0x6,0x1000000000000000,324⟩,
  ⟨[18,14,13,11],0x5,0x0,325⟩,
  ⟨[18,14,13,12],0x5,0x1000000000000,326⟩,
  ⟨[18,14,13,13],0x5,0x0,327⟩,
  ⟨[18,14,14,8],0x6,0x0,328⟩,
  ⟨[18,14,14,9],0x6,0x1000000000000000,329⟩]
def gateData96 : Array RowGate := #[
  ⟨[18,14,14,10],0x5,0x0,330⟩,
  ⟨[18,14,14,11],0x5,0x1000000000000,331⟩,
  ⟨[18,14,14,12],0xc06,0x90004002001001000000000000,332⟩,
  ⟨[18,14,14,13],0x5,0x1000000000000,333⟩,
  ⟨[18,14,14,14],0x5,0x1001000000000,334⟩,
  ⟨[18,15,10,10],0x6,0x0,335⟩,
  ⟨[18,15,11,10],0x6,0x1000000000000000,336⟩,
  ⟨[18,15,11,11],0x6,0x1000000000000000,337⟩,
  ⟨[18,15,12,9],0x6,0x0,338⟩,
  ⟨[18,15,12,10],0x6,0x1000000000000000,339⟩,
  ⟨[18,15,12,11],0x5,0x0,340⟩,
  ⟨[18,15,12,12],0x5,0x1000000000000,341⟩,
  ⟨[18,15,13,8],0x6,0x0,342⟩,
  ⟨[18,15,13,9],0x6,0x1000000000000000,343⟩,
  ⟨[18,15,13,10],0x5,0x0,344⟩,
  ⟨[18,15,13,11],0x5,0x1000000000000,345⟩]
def gateData97 : Array RowGate := #[
  ⟨[18,15,13,12],0x5,0x1000000000000,346⟩,
  ⟨[18,15,13,13],0x5,0x1000000000000,347⟩,
  ⟨[18,15,14,8],0x6,0x1000000000000000,348⟩,
  ⟨[18,15,14,9],0x5,0x0,349⟩,
  ⟨[18,15,14,10],0x5,0x1000000000000,350⟩,
  ⟨[18,15,14,11],0x5,0x1000000000000,351⟩,
  ⟨[18,15,14,12],0x5,0x1000000000000,352⟩,
  ⟨[18,15,14,13],0x5,0x1000000000000,353⟩,
  ⟨[18,15,14,14],0x4,0x1000000000,354⟩,
  ⟨[18,15,15,7],0x6,0x1000000000000000,355⟩,
  ⟨[18,15,15,8],0x5,0x0,356⟩,
  ⟨[18,15,15,9],0x5,0x0,357⟩,
  ⟨[18,15,15,10],0x5,0x1000000000000,358⟩,
  ⟨[18,15,15,11],0x5,0x1000000000000,359⟩,
  ⟨[18,15,15,12],0x5,0x1000000000000,360⟩,
  ⟨[18,15,15,13],0x4,0x1000000000,361⟩]
def gateData98 : Array RowGate := #[
  ⟨[18,15,15,14],0x4,0x1000000000,362⟩,
  ⟨[18,15,15,15],0x4,0x1000000000,363⟩,
  ⟨[18,16,10,10],0x6,0x0,364⟩,
  ⟨[18,16,11,10],0x6,0x1000000000000000,365⟩,
  ⟨[18,16,11,11],0x5,0x0,366⟩,
  ⟨[18,16,12,9],0x6,0x1000000000000000,367⟩,
  ⟨[18,16,12,10],0x5,0x0,368⟩,
  ⟨[18,16,12,11],0x5,0x1000000000000,369⟩,
  ⟨[18,16,12,12],0x5,0x1000000000000,370⟩,
  ⟨[18,16,13,8],0x6,0x0,371⟩,
  ⟨[18,16,13,9],0x5,0x0,372⟩,
  ⟨[18,16,13,10],0x5,0x1000000000000,373⟩,
  ⟨[18,16,13,11],0x5,0x0,374⟩,
  ⟨[18,16,13,12],0x5,0x1000000000000,375⟩,
  ⟨[18,16,13,13],0x5,0x1000000000000,376⟩,
  ⟨[18,16,14,8],0x5,0x0,377⟩]
def gateData99 : Array RowGate := #[
  ⟨[18,16,14,9],0x5,0x0,378⟩,
  ⟨[18,16,14,10],0x5,0x0,379⟩,
  ⟨[18,16,14,11],0x5,0x1000000000000,380⟩,
  ⟨[18,16,14,12],0x5,0x1000000000000,381⟩,
  ⟨[18,16,14,13],0x4,0x1000000000,382⟩,
  ⟨[18,16,14,14],0x4,0x1000000000,383⟩,
  ⟨[18,16,15,7],0x5,0x0,384⟩,
  ⟨[18,16,15,8],0x5,0x0,385⟩,
  ⟨[18,16,15,9],0x5,0x0,386⟩,
  ⟨[18,16,15,10],0x5,0x1000000000000,387⟩,
  ⟨[18,16,15,11],0x5,0x1000000000000,388⟩,
  ⟨[18,16,15,12],0x4,0x1000000000,389⟩,
  ⟨[18,16,15,13],0x4,0x1000000000,390⟩,
  ⟨[18,16,15,14],0x4,0x1000000000,391⟩,
  ⟨[18,16,15,15],0x4,0x1001000000,392⟩,
  ⟨[18,16,16,7],0x5,0x0,393⟩]
def gateData100 : Array RowGate := #[
  ⟨[18,16,16,8],0x5,0x0,394⟩,
  ⟨[18,16,16,9],0x5,0x1000000000000,395⟩,
  ⟨[18,16,16,10],0x5,0x1000000000000,396⟩,
  ⟨[18,16,16,11],0x4,0x1000000000,397⟩,
  ⟨[18,16,16,12],0x4,0x1000000000,398⟩,
  ⟨[18,16,16,13],0x4,0x1000000000,399⟩,
  ⟨[18,16,16,14],0x4,0x1001000000,400⟩,
  ⟨[18,17,10,10],0x6,0x1000000000000000,403⟩,
  ⟨[18,17,11,10],0x5,0x0,404⟩,
  ⟨[18,17,11,11],0x5,0x1000000000000,405⟩,
  ⟨[18,17,12,9],0x5,0x0,406⟩,
  ⟨[18,17,12,10],0x5,0x1000000000000,407⟩,
  ⟨[18,17,12,11],0x5,0x1000000000000,408⟩,
  ⟨[18,17,12,12],0x5,0x1000000000000,409⟩,
  ⟨[18,17,13,8],0x5,0x0,410⟩,
  ⟨[18,17,13,9],0x5,0x0,411⟩]
def gateData101 : Array RowGate := #[
  ⟨[18,17,13,10],0x5,0x1000000000000,412⟩,
  ⟨[18,17,13,11],0x5,0x1000000000000,413⟩,
  ⟨[18,17,13,12],0x5,0x1000000000000,414⟩,
  ⟨[18,17,13,13],0x4,0x0,415⟩,
  ⟨[18,17,14,8],0x5,0x0,416⟩,
  ⟨[18,17,14,9],0x5,0x0,417⟩,
  ⟨[18,17,14,10],0x5,0x1000000000000,418⟩,
  ⟨[18,17,14,11],0x5,0x1000000000000,419⟩,
  ⟨[18,17,14,12],0x4,0x0,420⟩,
  ⟨[18,17,14,13],0x4,0x1000000000,421⟩,
  ⟨[18,17,14,14],0x4,0x1000000000,422⟩,
  ⟨[18,17,15,7],0x5,0x0,423⟩,
  ⟨[18,17,15,8],0x5,0x0,424⟩,
  ⟨[18,17,15,9],0x5,0x0,425⟩,
  ⟨[18,17,15,10],0x5,0x1000000000000,426⟩,
  ⟨[18,17,15,11],0x4,0x0,427⟩]
def gateData102 : Array RowGate := #[
  ⟨[18,17,15,12],0x4,0x1000000000,428⟩,
  ⟨[18,17,15,13],0x4,0x1000000000,429⟩,
  ⟨[18,17,15,14],0x4,0x1001000000,430⟩,
  ⟨[18,17,16,7],0x5,0x0,432⟩,
  ⟨[18,17,16,8],0x5,0x0,433⟩,
  ⟨[18,17,16,9],0x5,0x1000000000000,434⟩,
  ⟨[18,17,16,10],0x4,0x0,435⟩,
  ⟨[18,17,16,11],0x4,0x1000000000,436⟩,
  ⟨[18,17,16,12],0x4,0x1000000000,437⟩,
  ⟨[18,17,16,13],0x4,0x1000000000,438⟩,
  ⟨[18,17,17,6],0x5,0x0,442⟩,
  ⟨[18,17,17,7],0x5,0x1000000000000,443⟩,
  ⟨[18,17,17,8],0x5,0x1000000000000,444⟩,
  ⟨[18,17,17,9],0x4,0x0,445⟩,
  ⟨[18,17,17,10],0x4,0x1000000000,446⟩,
  ⟨[18,17,17,11],0x4,0x1000000000,447⟩]
def gateData103 : Array RowGate := #[
  ⟨[18,17,17,12],0x4,0x1001000000,448⟩,
  ⟨[18,18,10,10],0x5,0x0,454⟩,
  ⟨[18,18,11,10],0x5,0x0,455⟩,
  ⟨[18,18,11,11],0x5,0x0,456⟩,
  ⟨[18,18,12,9],0x5,0x0,457⟩,
  ⟨[18,18,12,10],0x5,0x0,458⟩,
  ⟨[18,18,12,11],0x5,0x1000000000000,459⟩,
  ⟨[18,18,12,12],0x5,0x1000000000000,460⟩,
  ⟨[18,18,13,8],0x5,0x0,461⟩,
  ⟨[18,18,13,9],0x5,0x0,462⟩,
  ⟨[18,18,13,10],0x5,0x1000000000000,463⟩,
  ⟨[18,18,13,11],0x5,0x1000000000000,464⟩,
  ⟨[18,18,13,12],0x4,0x1000000000,465⟩,
  ⟨[18,18,13,13],0x4,0x1000000000,466⟩,
  ⟨[18,18,14,8],0x5,0x0,467⟩,
  ⟨[18,18,14,9],0x5,0x0,468⟩]
def gateData104 : Array RowGate := #[
  ⟨[18,18,14,10],0x5,0x1000000000000,469⟩,
  ⟨[18,18,14,11],0x4,0x0,470⟩,
  ⟨[18,18,14,12],0x4,0x1000000000,471⟩,
  ⟨[18,18,14,13],0x4,0x1000000000,472⟩,
  ⟨[18,18,14,14],0x4,0x1001000000,473⟩,
  ⟨[18,18,15,7],0x5,0x0,474⟩,
  ⟨[18,18,15,8],0x5,0x0,475⟩,
  ⟨[18,18,15,9],0x5,0x1000000000000,476⟩,
  ⟨[18,18,15,10],0x4,0x0,477⟩,
  ⟨[18,18,15,11],0x4,0x1000000000,478⟩,
  ⟨[18,18,15,12],0x4,0x1000000000,479⟩,
  ⟨[18,18,15,13],0x4,0x1000000000,480⟩,
  ⟨[18,18,16,7],0x5,0x0,483⟩,
  ⟨[18,18,16,8],0x5,0x1000000000000,484⟩,
  ⟨[18,18,16,9],0x4,0x0,485⟩,
  ⟨[18,18,16,10],0x4,0x1000000000,486⟩]
def gateData105 : Array RowGate := #[
  ⟨[18,18,16,11],0x4,0x1000000000,487⟩,
  ⟨[18,18,16,12],0x4,0x1001000000,488⟩,
  ⟨[18,18,17,6],0x5,0x0,493⟩,
  ⟨[18,18,17,7],0x5,0x1000000000000,494⟩,
  ⟨[18,18,17,8],0x4,0x0,495⟩,
  ⟨[18,18,17,9],0x4,0x1000000000,496⟩,
  ⟨[18,18,17,10],0x4,0x1000000000,497⟩,
  ⟨[18,18,17,11],0x4,0x1000000000,498⟩,
  ⟨[18,18,18,6],0x5,0x0,505⟩,
  ⟨[18,18,18,7],0x4,0x0,506⟩,
  ⟨[18,18,18,8],0x4,0x0,507⟩,
  ⟨[18,18,18,9],0x4,0x1000000000,508⟩,
  ⟨[18,18,18,10],0x4,0x1000000000,509⟩,
  ⟨[19,11,10,10],0x7,0x0,292⟩,
  ⟨[19,11,11,10],0x7,0x1000000000000000000,293⟩,
  ⟨[19,11,11,11],0x6,0x0,294⟩]
def gateData106 : Array RowGate := #[
  ⟨[19,12,10,10],0x7,0x0,295⟩,
  ⟨[19,12,11,10],0x6,0x0,296⟩,
  ⟨[19,12,11,11],0x6,0x0,297⟩,
  ⟨[19,12,12,9],0x6,0x0,298⟩,
  ⟨[19,12,12,10],0x6,0x0,299⟩,
  ⟨[19,12,12,11],0x6,0x0,300⟩,
  ⟨[19,12,12,12],0x6,0x1000000000000000,301⟩,
  ⟨[19,13,10,10],0x6,0x0,302⟩,
  ⟨[19,13,11,10],0x6,0x0,303⟩,
  ⟨[19,13,11,11],0x6,0x0,304⟩,
  ⟨[19,13,12,9],0x6,0x0,305⟩,
  ⟨[19,13,12,10],0x6,0x0,306⟩,
  ⟨[19,13,12,11],0x6,0x1000000000000000,307⟩,
  ⟨[19,13,12,12],0x5,0x0,308⟩,
  ⟨[19,13,13,8],0x6,0x0,309⟩,
  ⟨[19,13,13,9],0x6,0x0,310⟩]
def gateData107 : Array RowGate := #[
  ⟨[19,13,13,10],0x6,0x1000000000000000,311⟩,
  ⟨[19,13,13,11],0x5,0x0,312⟩,
  ⟨[19,13,13,12],0x5,0x1000000000000,313⟩,
  ⟨[19,13,13,13],0x5,0x1000000000000,314⟩,
  ⟨[19,14,10,10],0x6,0x0,315⟩,
  ⟨[19,14,11,10],0x6,0x0,316⟩,
  ⟨[19,14,11,11],0x6,0x0,317⟩,
  ⟨[19,14,12,9],0x6,0x0,318⟩,
  ⟨[19,14,12,10],0x6,0x0,319⟩,
  ⟨[19,14,12,11],0x5,0x0,320⟩,
  ⟨[19,14,12,12],0x5,0x1000000000000,321⟩,
  ⟨[19,14,13,8],0x6,0x0,322⟩,
  ⟨[19,14,13,9],0x6,0x0,323⟩,
  ⟨[19,14,13,10],0x5,0x0,324⟩,
  ⟨[19,14,13,11],0x5,0x0,325⟩,
  ⟨[19,14,13,12],0x5,0x1000000000000,326⟩]
def gateData108 : Array RowGate := #[
  ⟨[19,14,13,13],0x5,0x1000000000000,327⟩,
  ⟨[19,14,14,8],0x6,0x0,328⟩,
  ⟨[19,14,14,9],0x5,0x0,329⟩,
  ⟨[19,14,14,10],0x5,0x0,330⟩,
  ⟨[19,14,14,11],0x5,0x1000000000000,331⟩,
  ⟨[19,14,14,12],0x5,0x1000000000000,332⟩,
  ⟨[19,14,14,13],0x5,0x1001000000000,333⟩,
  ⟨[19,14,14,14],0x4,0x1000000000,334⟩,
  ⟨[19,15,10,10],0x6,0x0,335⟩,
  ⟨[19,15,11,10],0x6,0x1000000000000000,336⟩,
  ⟨[19,15,11,11],0x5,0x0,337⟩,
  ⟨[19,15,12,9],0x6,0x0,338⟩,
  ⟨[19,15,12,10],0x5,0x0,339⟩,
  ⟨[19,15,12,11],0x5,0x0,340⟩,
  ⟨[19,15,12,12],0x5,0x1000000000000,341⟩,
  ⟨[19,15,13,8],0x6,0x0,342⟩]
def gateData109 : Array RowGate := #[
  ⟨[19,15,13,9],0x5,0x0,343⟩,
  ⟨[19,15,13,10],0x5,0x0,344⟩,
  ⟨[19,15,13,11],0x5,0x1000000000000,345⟩,
  ⟨[19,15,13,12],0x5,0x1000000000000,346⟩,
  ⟨[19,15,13,13],0x5,0x1001000000000,347⟩,
  ⟨[19,15,14,8],0x5,0x0,348⟩,
  ⟨[19,15,14,9],0x5,0x0,349⟩,
  ⟨[19,15,14,10],0x5,0x1000000000000,350⟩,
  ⟨[19,15,14,11],0x5,0x1000000000000,351⟩,
  ⟨[19,15,14,12],0x5,0x1001000000000,352⟩,
  ⟨[19,15,14,13],0x4,0x0,353⟩,
  ⟨[19,15,14,14],0x4,0x1000000000,354⟩,
  ⟨[19,15,15,7],0x5,0x0,355⟩,
  ⟨[19,15,15,8],0x5,0x0,356⟩,
  ⟨[19,15,15,9],0x5,0x0,357⟩,
  ⟨[19,15,15,10],0x5,0x1000000000000,358⟩]
def gateData110 : Array RowGate := #[
  ⟨[19,15,15,11],0x5,0x1000000000000,359⟩,
  ⟨[19,15,15,12],0x4,0x0,360⟩,
  ⟨[19,15,15,13],0x4,0x1000000000,361⟩,
  ⟨[19,16,10,10],0x6,0x0,364⟩,
  ⟨[19,16,11,10],0x5,0x0,365⟩,
  ⟨[19,16,11,11],0x5,0x0,366⟩,
  ⟨[19,16,12,9],0x5,0x0,367⟩,
  ⟨[19,16,12,10],0x5,0x0,368⟩,
  ⟨[19,16,12,11],0x5,0x1000000000000,369⟩,
  ⟨[19,16,12,12],0x5,0x1000000000000,370⟩,
  ⟨[19,16,13,8],0x5,0x0,371⟩,
  ⟨[19,16,13,9],0x5,0x0,372⟩,
  ⟨[19,16,13,10],0x5,0x1000000000000,373⟩,
  ⟨[19,16,13,11],0x5,0x1000000000000,374⟩,
  ⟨[19,16,13,12],0x5,0x1001000000000,375⟩,
  ⟨[19,16,13,13],0x4,0x0,376⟩]
def gateData111 : Array RowGate := #[
  ⟨[19,16,14,8],0x5,0x0,377⟩,
  ⟨[19,16,14,9],0x5,0x0,378⟩,
  ⟨[19,16,14,10],0x5,0x1000000000000,379⟩,
  ⟨[19,16,14,11],0x5,0x1000000000000,380⟩,
  ⟨[19,16,14,12],0x4,0x0,381⟩,
  ⟨[19,16,14,13],0x4,0x1000000000,382⟩,
  ⟨[19,16,15,7],0x5,0x0,384⟩,
  ⟨[19,16,15,8],0x5,0x0,385⟩,
  ⟨[19,16,15,9],0x5,0x1000000000000,386⟩,
  ⟨[19,16,15,10],0x5,0x1001000000000,387⟩,
  ⟨[19,16,15,11],0x4,0x0,388⟩,
  ⟨[19,16,15,12],0x4,0x1000000000,389⟩,
  ⟨[19,16,16,7],0x5,0x0,393⟩,
  ⟨[19,16,16,8],0x5,0x1000000000000,394⟩,
  ⟨[19,16,16,9],0x5,0x1000000000000,395⟩,
  ⟨[19,16,16,10],0x4,0x0,396⟩]
def gateData112 : Array RowGate := #[
  ⟨[19,16,16,11],0x4,0x1000000000,397⟩,
  ⟨[19,17,10,10],0x5,0x0,403⟩,
  ⟨[19,17,11,10],0x5,0x0,404⟩,
  ⟨[19,17,11,11],0x5,0x1000000000000,405⟩,
  ⟨[19,17,12,9],0x5,0x0,406⟩,
  ⟨[19,17,12,10],0x5,0x1000000000000,407⟩,
  ⟨[19,17,12,11],0x5,0x1000000000000,408⟩,
  ⟨[19,17,12,12],0x5,0x1001000000000,409⟩,
  ⟨[19,17,13,8],0x5,0x0,410⟩,
  ⟨[19,17,13,9],0x5,0x0,411⟩,
  ⟨[19,17,13,10],0x5,0x1000000000000,412⟩,
  ⟨[19,17,13,11],0x5,0x1000000000000,413⟩,
  ⟨[19,17,13,12],0x4,0x0,414⟩,
  ⟨[19,17,13,13],0x4,0x0,415⟩,
  ⟨[19,17,14,8],0x5,0x0,416⟩,
  ⟨[19,17,14,9],0x5,0x1000000000000,417⟩]
def gateData113 : Array RowGate := #[
  ⟨[19,17,14,10],0x5,0x1000000000000,418⟩,
  ⟨[19,17,14,11],0x4,0x0,419⟩,
  ⟨[19,17,14,12],0x4,0x0,420⟩,
  ⟨[19,17,15,7],0x5,0x0,423⟩,
  ⟨[19,17,15,8],0x5,0x0,424⟩,
  ⟨[19,17,15,9],0x5,0x0,425⟩,
  ⟨[19,17,15,10],0x4,0x0,426⟩,
  ⟨[19,17,15,11],0x4,0x0,427⟩,
  ⟨[19,17,16,7],0x5,0x1000000000000,432⟩,
  ⟨[19,17,16,8],0x5,0x0,433⟩,
  ⟨[19,17,16,9],0x4,0x0,434⟩,
  ⟨[19,17,16,10],0x4,0x0,435⟩,
  ⟨[19,17,17,6],0x5,0x1000000000000,442⟩,
  ⟨[19,17,17,7],0x5,0x1000000000000,443⟩,
  ⟨[19,17,17,8],0x4,0x0,444⟩,
  ⟨[19,17,17,9],0x4,0x0,445⟩]
def gateData114 : Array RowGate := #[
  ⟨[19,18,10,10],0x5,0x0,454⟩,
  ⟨[19,18,11,10],0x5,0x0,455⟩,
  ⟨[19,18,11,11],0x5,0x1000000000000,456⟩,
  ⟨[19,18,12,9],0x5,0x0,457⟩,
  ⟨[19,18,12,10],0x5,0x1000000000000,458⟩,
  ⟨[19,18,12,11],0x5,0x1000000000000,459⟩,
  ⟨[19,18,12,12],0x4,0x0,460⟩,
  ⟨[19,18,13,8],0x5,0x0,461⟩,
  ⟨[19,18,13,9],0x5,0x1000000000000,462⟩,
  ⟨[19,18,13,10],0x5,0x1000000000000,463⟩,
  ⟨[19,18,13,11],0x4,0x0,464⟩,
  ⟨[19,18,13,12],0x4,0x1000000000,465⟩,
  ⟨[19,18,14,8],0x5,0x1000000000000,467⟩,
  ⟨[19,18,14,9],0x5,0x0,468⟩,
  ⟨[19,18,14,10],0x4,0x0,469⟩,
  ⟨[19,18,14,11],0x4,0x0,470⟩]
def gateData115 : Array RowGate := #[
  ⟨[19,18,15,7],0x5,0x1000000000000,474⟩,
  ⟨[19,18,15,8],0x5,0x0,475⟩,
  ⟨[19,18,15,9],0x4,0x0,476⟩,
  ⟨[19,18,15,10],0x4,0x0,477⟩,
  ⟨[19,18,16,7],0x5,0x0,483⟩,
  ⟨[19,18,16,8],0x4,0x0,484⟩,
  ⟨[19,18,16,9],0x4,0x0,485⟩,
  ⟨[19,18,17,6],0x5,0x0,493⟩,
  ⟨[19,18,17,7],0x4,0x0,494⟩,
  ⟨[19,18,17,8],0x4,0x0,495⟩,
  ⟨[19,18,18,6],0x4,0x0,505⟩,
  ⟨[19,18,18,7],0x4,0x0,506⟩,
  ⟨[19,19,10,10],0x5,0x0,518⟩,
  ⟨[19,19,11,10],0x5,0x1000000000000,519⟩,
  ⟨[19,19,11,11],0x5,0x0,520⟩,
  ⟨[19,19,12,9],0x5,0x0,521⟩]
def gateData116 : Array RowGate := #[
  ⟨[19,19,12,10],0x5,0x1000000000000,522⟩,
  ⟨[19,19,12,11],0x4,0x0,523⟩,
  ⟨[19,19,12,12],0x4,0x1000000000,524⟩,
  ⟨[19,19,13,8],0x5,0x0,525⟩,
  ⟨[19,19,13,9],0x5,0x0,526⟩,
  ⟨[19,19,13,10],0x4,0x0,527⟩,
  ⟨[19,19,13,11],0x4,0x0,528⟩,
  ⟨[19,19,14,8],0x5,0x0,531⟩,
  ⟨[19,19,14,9],0x4,0x0,532⟩,
  ⟨[19,19,14,10],0x4,0x0,533⟩,
  ⟨[19,19,15,7],0x5,0x0,538⟩,
  ⟨[19,19,15,8],0x4,0x0,539⟩,
  ⟨[19,19,15,9],0x4,0x0,540⟩,
  ⟨[19,19,16,7],0x4,0x0,547⟩,
  ⟨[19,19,16,8],0x4,0x0,548⟩,
  ⟨[19,19,17,6],0x4,0x0,557⟩]
def gateData117 : Array RowGate := #[
  ⟨[19,19,17,7],0x4,0x0,558⟩,
  ⟨[19,19,18,6],0x4,0x0,569⟩,
  ⟨[20,11,10,10],0x301808,0x4008002008002000000000000001000000000000000000000,292⟩,
  ⟨[20,11,11,10],0x6,0x0,293⟩,
  ⟨[20,11,11,11],0x6,0x0,294⟩,
  ⟨[20,12,10,10],0x6,0x0,295⟩,
  ⟨[20,12,11,10],0x6,0x0,296⟩,
  ⟨[20,12,11,11],0x6,0x0,297⟩,
  ⟨[20,12,12,9],0x6,0x0,298⟩,
  ⟨[20,12,12,10],0x6,0x0,299⟩,
  ⟨[20,12,12,11],0x6,0x1000000000000000,300⟩,
  ⟨[20,12,12,12],0x5,0x1000000000000,301⟩,
  ⟨[20,13,10,10],0x6,0x0,302⟩,
  ⟨[20,13,11,10],0x6,0x1000000000000000,303⟩,
  ⟨[20,13,11,11],0x6,0x1000000000000000,304⟩,
  ⟨[20,13,12,9],0x6,0x0,305⟩]
def gateData118 : Array RowGate := #[
  ⟨[20,13,12,10],0x6,0x1000000000000000,306⟩,
  ⟨[20,13,12,11],0x5,0x0,307⟩,
  ⟨[20,13,12,12],0x5,0x0,308⟩,
  ⟨[20,13,13,8],0x6,0x0,309⟩,
  ⟨[20,13,13,9],0x6,0x1000000000000000,310⟩,
  ⟨[20,13,13,10],0x5,0x0,311⟩,
  ⟨[20,13,13,11],0x5,0x0,312⟩,
  ⟨[20,13,13,12],0x5,0x1000000000000,313⟩,
  ⟨[20,13,13,13],0x5,0x1000000000000,314⟩,
  ⟨[20,14,10,10],0x6,0x0,315⟩,
  ⟨[20,14,11,10],0x6,0x1000000000000000,316⟩,
  ⟨[20,14,11,11],0x5,0x0,317⟩,
  ⟨[20,14,12,9],0x6,0x1000000000000000,318⟩,
  ⟨[20,14,12,10],0x5,0x0,319⟩,
  ⟨[20,14,12,11],0x5,0x0,320⟩,
  ⟨[20,14,12,12],0x5,0x1000000000000,321⟩]
def gateData119 : Array RowGate := #[
  ⟨[20,14,13,8],0x6,0x0,322⟩,
  ⟨[20,14,13,9],0x5,0x0,323⟩,
  ⟨[20,14,13,10],0x5,0x0,324⟩,
  ⟨[20,14,13,11],0x5,0x0,325⟩,
  ⟨[20,14,13,12],0x5,0x1000000000000,326⟩,
  ⟨[20,14,13,13],0x5,0x1000000000000,327⟩,
  ⟨[20,14,14,8],0x5,0x0,328⟩,
  ⟨[20,14,14,9],0x5,0x0,329⟩,
  ⟨[20,14,14,10],0x5,0x0,330⟩,
  ⟨[20,14,14,11],0x5,0x1000000000000,331⟩,
  ⟨[20,14,14,12],0x5,0x1000000000000,332⟩,
  ⟨[20,15,10,10],0x6,0x1000000000000000,335⟩,
  ⟨[20,15,11,10],0x5,0x0,336⟩,
  ⟨[20,15,11,11],0x5,0x0,337⟩,
  ⟨[20,15,12,9],0x5,0x0,338⟩,
  ⟨[20,15,12,10],0x5,0x0,339⟩]
def gateData120 : Array RowGate := #[
  ⟨[20,15,12,11],0x5,0x0,340⟩,
  ⟨[20,15,12,12],0x5,0x1000000000000,341⟩,
  ⟨[20,15,13,8],0x5,0x0,342⟩,
  ⟨[20,15,13,9],0x5,0x0,343⟩,
  ⟨[20,15,13,10],0x5,0x0,344⟩,
  ⟨[20,15,13,11],0x5,0x1000000000000,345⟩,
  ⟨[20,15,13,12],0x5,0x1000000000000,346⟩,
  ⟨[20,15,14,8],0x5,0x0,348⟩,
  ⟨[20,15,14,9],0x5,0x0,349⟩,
  ⟨[20,15,14,10],0x5,0x1000000000000,350⟩,
  ⟨[20,15,14,11],0x5,0x1000000000000,351⟩,
  ⟨[20,15,15,7],0x5,0x0,355⟩,
  ⟨[20,15,15,8],0x5,0x0,356⟩,
  ⟨[20,15,15,9],0x5,0x0,357⟩,
  ⟨[20,15,15,10],0x5,0x1000000000000,358⟩,
  ⟨[20,16,10,10],0x5,0x0,364⟩]
def gateData121 : Array RowGate := #[
  ⟨[20,16,11,10],0x5,0x0,365⟩,
  ⟨[20,16,11,11],0x5,0x0,366⟩,
  ⟨[20,16,12,9],0x5,0x0,367⟩,
  ⟨[20,16,12,10],0x5,0x0,368⟩,
  ⟨[20,16,12,11],0x5,0x1000000000000,369⟩,
  ⟨[20,16,12,12],0x5,0x1000000000000,370⟩,
  ⟨[20,16,13,8],0x5,0x0,371⟩,
  ⟨[20,16,13,9],0x5,0x0,372⟩,
  ⟨[20,16,13,10],0x5,0x1000000000000,373⟩,
  ⟨[20,16,13,11],0x5,0x1000000000000,374⟩,
  ⟨[20,16,14,8],0x5,0x0,377⟩,
  ⟨[20,16,14,9],0x5,0x0,378⟩,
  ⟨[20,16,14,10],0x5,0x1000000000000,379⟩,
  ⟨[20,16,15,7],0x5,0x0,384⟩,
  ⟨[20,16,15,8],0x5,0x0,385⟩,
  ⟨[20,16,15,9],0x5,0x1000000000000,386⟩]
def gateData122 : Array RowGate := #[
  ⟨[20,16,16,7],0x5,0x0,393⟩,
  ⟨[20,16,16,8],0x5,0x1000000000000,394⟩,
  ⟨[20,17,10,10],0x5,0x0,403⟩,
  ⟨[20,17,11,10],0x5,0x0,404⟩,
  ⟨[20,17,11,11],0x5,0x1000000000000,405⟩,
  ⟨[20,17,12,9],0x5,0x0,406⟩,
  ⟨[20,17,12,10],0x5,0x1000000000000,407⟩,
  ⟨[20,17,12,11],0x5,0x1000000000000,408⟩,
  ⟨[20,17,13,8],0x5,0x0,410⟩,
  ⟨[20,17,13,9],0x5,0x0,411⟩,
  ⟨[20,17,13,10],0x5,0x1000000000000,412⟩,
  ⟨[20,17,14,8],0x5,0x0,416⟩,
  ⟨[20,17,14,9],0x5,0x1000000000000,417⟩,
  ⟨[20,17,15,7],0x5,0x0,423⟩,
  ⟨[20,17,15,8],0x5,0x0,424⟩,
  ⟨[20,17,16,7],0x5,0x1000000000000,432⟩]
def gateData123 : Array RowGate := #[
  ⟨[20,17,17,6],0x5,0x1000000000000,442⟩,
  ⟨[20,18,10,10],0x5,0x0,454⟩,
  ⟨[20,18,11,10],0x5,0x0,455⟩,
  ⟨[20,18,11,11],0x5,0x1000000000000,456⟩,
  ⟨[20,18,12,9],0x5,0x0,457⟩,
  ⟨[20,18,12,10],0x5,0x1000000000000,458⟩,
  ⟨[20,18,13,8],0x5,0x0,461⟩,
  ⟨[20,18,13,9],0x5,0x1000000000000,462⟩,
  ⟨[20,18,14,8],0x5,0x1000000000000,467⟩,
  ⟨[20,18,15,7],0x5,0x1000000000000,474⟩,
  ⟨[20,19,10,10],0x5,0x0,518⟩,
  ⟨[20,19,11,10],0x5,0x1000000000000,519⟩,
  ⟨[20,19,12,9],0x5,0x0,521⟩,
  ⟨[20,19,13,8],0x5,0x0,525⟩,
  ⟨[20,20,10,10],0x5,0x1000000000000,596⟩,
  ⟨[21,11,10,10],0x6,0x0,292⟩]
def gateData124 : Array RowGate := #[
  ⟨[21,11,11,10],0x6,0x0,293⟩,
  ⟨[21,11,11,11],0x6,0x0,294⟩,
  ⟨[21,12,10,10],0x6,0x0,295⟩,
  ⟨[21,12,11,10],0x6,0x0,296⟩,
  ⟨[21,12,11,11],0x6,0x0,297⟩,
  ⟨[21,12,12,9],0x6,0x0,298⟩,
  ⟨[21,12,12,10],0x6,0x0,299⟩,
  ⟨[21,12,12,11],0x5,0x0,300⟩,
  ⟨[21,12,12,12],0x5,0x1000000000000,301⟩,
  ⟨[21,13,10,10],0x6,0x0,302⟩,
  ⟨[21,13,11,10],0x6,0x1000000000000000,303⟩,
  ⟨[21,13,11,11],0x5,0x0,304⟩,
  ⟨[21,13,12,9],0x6,0x0,305⟩,
  ⟨[21,13,12,10],0x5,0x0,306⟩,
  ⟨[21,13,12,11],0x5,0x0,307⟩,
  ⟨[21,13,12,12],0x5,0x0,308⟩]
def gateData125 : Array RowGate := #[
  ⟨[21,13,13,8],0x6,0x0,309⟩,
  ⟨[21,13,13,9],0x5,0x0,310⟩,
  ⟨[21,13,13,10],0x5,0x0,311⟩,
  ⟨[21,13,13,11],0x5,0x0,312⟩,
  ⟨[21,14,10,10],0x6,0x0,315⟩,
  ⟨[21,14,11,10],0x5,0x0,316⟩,
  ⟨[21,14,11,11],0x5,0x0,317⟩,
  ⟨[21,14,12,9],0x5,0x0,318⟩,
  ⟨[21,14,12,10],0x5,0x0,319⟩,
  ⟨[21,14,12,11],0x5,0x0,320⟩,
  ⟨[21,14,13,8],0x5,0x0,322⟩,
  ⟨[21,14,13,9],0x5,0x0,323⟩,
  ⟨[21,14,13,10],0x5,0x0,324⟩,
  ⟨[21,14,14,8],0x5,0x0,328⟩,
  ⟨[21,14,14,9],0x5,0x0,329⟩,
  ⟨[21,15,10,10],0x5,0x0,335⟩]
def gateData126 : Array RowGate := #[
  ⟨[21,15,11,10],0x5,0x0,336⟩,
  ⟨[21,15,11,11],0x5,0x0,337⟩,
  ⟨[21,15,12,9],0x5,0x0,338⟩,
  ⟨[21,15,12,10],0x5,0x0,339⟩,
  ⟨[21,15,13,8],0x5,0x0,342⟩,
  ⟨[21,15,13,9],0x5,0x0,343⟩,
  ⟨[21,15,14,8],0x5,0x0,348⟩,
  ⟨[21,15,15,7],0x5,0x0,355⟩,
  ⟨[21,16,10,10],0x5,0x0,364⟩,
  ⟨[21,16,11,10],0x5,0x0,365⟩,
  ⟨[21,16,12,9],0x5,0x0,367⟩,
  ⟨[21,16,13,8],0x5,0x0,371⟩,
  ⟨[21,17,10,10],0x5,0x0,403⟩,
  ⟨[22,11,10,10],0x6,0x0,292⟩,
  ⟨[22,11,11,10],0x6,0x0,293⟩,
  ⟨[22,11,11,11],0x6,0x0,294⟩]
def gateData127 : Array RowGate := #[
  ⟨[22,12,10,10],0x6,0x0,295⟩,
  ⟨[22,12,11,10],0x6,0x0,296⟩,
  ⟨[22,12,11,11],0x5,0x0,297⟩,
  ⟨[22,12,12,9],0x6,0x0,298⟩,
  ⟨[22,12,12,10],0x5,0x0,299⟩,
  ⟨[22,13,10,10],0x6,0x0,302⟩,
  ⟨[22,13,11,10],0x5,0x0,303⟩,
  ⟨[22,13,12,9],0x5,0x0,305⟩,
  ⟨[22,13,13,8],0x5,0x0,309⟩,
  ⟨[22,14,10,10],0x5,0x0,315⟩,
  ⟨[23,11,10,10],0x6,0x0,292⟩,
  ⟨[11,11,11,10,10],0x201007,0x3201a03201a01a01a00d003003003003003003,1072⟩,
  ⟨[11,11,11,11,10],0x201007,0x3201a03201a01a01a05700d003003003003003,1073⟩,
  ⟨[11,11,11,11,11],0x101007,0x1a03206a01a01a00d00d00d003003003003,1074⟩,
  ⟨[11,20,11,10,10],0x805,0x10f06a05700d003003003,1874⟩,
  ⟨[12,11,11,10,10],0x101007,0x4303201a01a01a00d003003003003003003,1072⟩]
def gateData128 : Array RowGate := #[
  ⟨[12,11,11,11,10],0x101007,0x4303201a01a01a10e00d003003003003003,1073⟩,
  ⟨[12,11,11,11,11],0xc06,0x3201a01a00d00d003003003003,1074⟩,
  ⟨[12,12,11,10,10],0xc06,0x1a01a01a003003003003003003,1075⟩,
  ⟨[12,12,11,11,10],0xc06,0x1a01a01a00d003003003003003,1076⟩,
  ⟨[12,12,11,11,11],0xc06,0x3201a01a05700d003003003003,1077⟩,
  ⟨[12,12,12,10,10],0xc06,0x3201a01a00d003003003003003,1078⟩,
  ⟨[12,12,12,11,10],0xc06,0x3201a01a057003003003003003,1079⟩,
  ⟨[12,12,12,11,11],0xc06,0x3201a01a00d00d003003003003,1080⟩,
  ⟨[12,12,12,12,9],0xc06,0x3201a01a00d003003003003003,1081⟩,
  ⟨[12,12,12,12,10],0xc06,0x3201a01a0b000d003003003003,1082⟩,
  ⟨[12,12,12,12,11],0x806,0x3201a00d00d003003003003,1083⟩,
  ⟨[12,12,12,12,12],0x405,0x1a00d00d003003003,1084⟩,
  ⟨[12,14,14,14,12],0x3,0xd003003,1148⟩,
  ⟨[12,15,12,10,10],0x805,0x1a01a00d003003003003,1156⟩,
  ⟨[12,15,12,11,10],0x805,0x6a01a00d003003003003,1157⟩,
  ⟨[12,15,12,12,9],0xc05,0x10d06a01a00d003003003003,1159⟩]
def gateData129 : Array RowGate := #[
  ⟨[12,15,14,14,12],0x3,0xd003003,1193⟩,
  ⟨[12,15,15,13,13],0x3,0xd003003,1208⟩,
  ⟨[12,15,15,14,12],0x3,0xd003003,1213⟩,
  ⟨[12,16,12,10,10],0x805,0x6a01a00d00d003003003,1231⟩,
  ⟨[12,16,14,14,12],0x3,0xd003003,1268⟩,
  ⟨[12,16,15,13,13],0x3,0xd003003,1283⟩,
  ⟨[12,16,15,14,12],0x3,0xd003003,1288⟩,
  ⟨[12,17,14,14,12],0x3,0xd003003,1379⟩,
  ⟨[12,17,15,13,13],0x3,0xd003003,1394⟩,
  ⟨[12,17,15,14,12],0x3,0xd003003,1399⟩,
  ⟨[12,18,14,14,12],0x3,0xd003003,1538⟩,
  ⟨[13,11,11,10,10],0xc07,0x1a04304300d00d003003003003003,1072⟩,
  ⟨[13,11,11,11,10],0x101006,0x4310c01a01a04300d00d003003003003,1073⟩,
  ⟨[13,11,11,11,11],0xc06,0x3201a01a00d00d003003003003,1074⟩,
  ⟨[13,12,11,10,10],0x5,0x3003003003003,1075⟩,
  ⟨[13,12,11,11,10],0xc06,0x1a01a01a00d00d003003003003,1076⟩]
def gateData130 : Array RowGate := #[
  ⟨[13,12,11,11,11],0xc05,0x3201a01a00d003003003003,1077⟩,
  ⟨[13,12,12,10,10],0xc06,0x3201a01a00d00d003003003003,1078⟩,
  ⟨[13,12,12,11,10],0xc05,0x3201a01a003003003003003,1079⟩,
  ⟨[13,12,12,11,11],0xc05,0x3201a01a00d003003003003,1080⟩,
  ⟨[13,12,12,12,9],0xc06,0x3201a01a00d003003003003003,1081⟩,
  ⟨[13,12,12,12,10],0xc05,0x3201a01a00d003003003003,1082⟩,
  ⟨[13,12,12,12,11],0x805,0x3201a00d003003003003,1083⟩,
  ⟨[13,12,12,12,12],0x4,0xd003003003,1084⟩,
  ⟨[13,13,11,10,10],0xc06,0x3201a01a00d00d003003003003,1085⟩,
  ⟨[13,13,11,11,10],0xc05,0x3201a01a00d003003003003,1086⟩,
  ⟨[13,13,11,11,11],0xc05,0x3201a01a00d003003003003,1087⟩,
  ⟨[13,13,12,10,10],0xc05,0x3201a01a00d003003003003,1088⟩,
  ⟨[13,13,12,11,10],0xc05,0x3201a01a00d003003003003,1089⟩,
  ⟨[13,13,12,11,11],0xc05,0x3201a01a00d003003003003,1090⟩,
  ⟨[13,13,12,12,9],0xc05,0x3201a01a00d003003003003,1091⟩,
  ⟨[13,13,12,12,10],0x805,0x3201a00d003003003003,1092⟩]
def gateData131 : Array RowGate := #[
  ⟨[13,13,12,12,11],0x805,0x3201a00d003003003003,1093⟩,
  ⟨[13,13,12,12,12],0x405,0x1a00d00d003003003,1094⟩,
  ⟨[13,13,13,10,10],0xc05,0x3201a01a00d003003003003,1095⟩,
  ⟨[13,13,13,11,10],0x805,0x1a01a057003003003003,1096⟩,
  ⟨[13,13,13,11,11],0x805,0x3201a00d003003003003,1097⟩,
  ⟨[13,13,13,12,9],0xc05,0x3201a01a00d003003003003,1098⟩,
  ⟨[13,13,13,12,10],0x805,0x3201a057003003003003,1099⟩,
  ⟨[13,13,13,12,11],0x804,0x3201a00d003003003,1100⟩,
  ⟨[13,13,13,12,12],0x404,0x1a00d003003003,1101⟩,
  ⟨[13,13,13,13,8],0xc05,0x3201a01a00d003003003003,1102⟩,
  ⟨[13,13,13,13,9],0x805,0x3201a00d003003003003,1103⟩,
  ⟨[13,13,13,13,10],0x4,0xd003003003,1104⟩,
  ⟨[13,13,13,13,11],0x404,0x1a00d003003003,1105⟩,
  ⟨[13,13,13,13,12],0x404,0x6a00d00d003003,1106⟩,
  ⟨[13,13,13,13,13],0x4,0xd00d003003,1107⟩,
  ⟨[14,11,11,10,10],0x5,0x3003003003003,1072⟩]
def gateData132 : Array RowGate := #[
  ⟨[14,11,11,11,10],0x5,0xd003003003003,1073⟩,
  ⟨[14,11,11,11,11],0xc05,0xaf04304300d003003003003,1074⟩,
  ⟨[14,12,11,10,10],0x5,0x3003003003003,1075⟩,
  ⟨[14,12,11,11,10],0x805,0x4304300d003003003003,1076⟩,
  ⟨[14,12,11,11,11],0x5,0xd003003003003,1077⟩,
  ⟨[14,12,12,10,10],0x805,0x4304300d003003003003,1078⟩,
  ⟨[14,12,12,11,10],0x5,0xd003003003003,1079⟩,
  ⟨[14,12,12,11,11],0x5,0xd003003003003,1080⟩,
  ⟨[14,12,12,12,9],0x5,0xd003003003003,1081⟩,
  ⟨[14,12,12,12,10],0x5,0xd00d003003003,1082⟩,
  ⟨[14,12,12,12,11],0x4,0xd003003003,1083⟩,
  ⟨[14,12,12,12,12],0x4,0xd00d003003,1084⟩,
  ⟨[14,13,11,10,10],0x805,0x4304300d003003003003,1085⟩,
  ⟨[14,13,11,11,10],0x5,0xd003003003003,1086⟩,
  ⟨[14,13,11,11,11],0x5,0xd00d003003003,1087⟩,
  ⟨[14,13,12,10,10],0x5,0xd003003003003,1088⟩]
def gateData133 : Array RowGate := #[
  ⟨[14,13,12,11,10],0x5,0xd00d003003003,1089⟩,
  ⟨[14,13,12,11,11],0x804,0x1a01a00d003003003,1090⟩,
  ⟨[14,13,12,12,9],0x5,0xd003003003003,1091⟩,
  ⟨[14,13,12,12,10],0x4,0xd003003003,1092⟩,
  ⟨[14,13,12,12,11],0x804,0x3201a003003003003,1093⟩,
  ⟨[14,13,12,12,12],0x404,0x1a00d003003003,1094⟩,
  ⟨[14,13,13,10,10],0x5,0xd00d003003003,1095⟩,
  ⟨[14,13,13,11,10],0x4,0xd003003003,1096⟩,
  ⟨[14,13,13,11,11],0x4,0x3003003003,1097⟩,
  ⟨[14,13,13,12,9],0x4,0xd003003003,1098⟩,
  ⟨[14,13,13,12,10],0x4,0x3003003003,1099⟩,
  ⟨[14,13,13,12,11],0x804,0x3201a00d003003003,1100⟩,
  ⟨[14,13,13,12,12],0x404,0x1a0b0003003003,1101⟩,
  ⟨[14,13,13,13,8],0x4,0x3003003003,1102⟩,
  ⟨[14,13,13,13,9],0x4,0x3003003003,1103⟩,
  ⟨[14,13,13,13,10],0x4,0xd003003003,1104⟩]
def gateData134 : Array RowGate := #[
  ⟨[14,13,13,13,11],0x404,0x1a00d003003003,1105⟩,
  ⟨[14,13,13,13,12],0x4,0xd00d003003,1106⟩,
  ⟨[14,13,13,13,13],0x3,0xd003003,1107⟩,
  ⟨[14,14,11,10,10],0x5,0xd003003003003,1108⟩,
  ⟨[14,14,11,11,10],0x5,0xd003003003003,1109⟩,
  ⟨[14,14,11,11,11],0x4,0xd003003003,1110⟩,
  ⟨[14,14,12,10,10],0x5,0xd00d003003003,1111⟩,
  ⟨[14,14,12,11,10],0x4,0xd003003003,1112⟩,
  ⟨[14,14,12,11,11],0x804,0x3201a003003003003,1113⟩,
  ⟨[14,14,12,12,9],0x4,0xd003003003,1114⟩,
  ⟨[14,14,12,12,10],0x4,0xd003003003,1115⟩,
  ⟨[14,14,12,12,11],0x404,0x1a00d003003003,1116⟩,
  ⟨[14,14,13,10,10],0x4,0xd003003003,1118⟩,
  ⟨[14,14,13,11,10],0x4,0x3003003003,1119⟩,
  ⟨[14,14,13,11,11],0x804,0x3201a00d003003003,1120⟩,
  ⟨[14,14,13,12,9],0x4,0x3003003003,1121⟩]
def gateData135 : Array RowGate := #[
  ⟨[14,14,13,12,10],0x4,0xd003003003,1122⟩,
  ⟨[14,14,13,12,11],0x404,0x1a00d003003003,1123⟩,
  ⟨[14,14,13,12,12],0x4,0xd00d003003,1124⟩,
  ⟨[14,14,13,13,8],0x4,0x3003003003,1125⟩,
  ⟨[14,14,13,13,9],0x4,0xd003003003,1126⟩,
  ⟨[14,14,13,13,10],0x4,0xd003003003,1127⟩,
  ⟨[14,14,13,13,11],0x4,0xd003003003,1128⟩,
  ⟨[14,14,13,13,12],0x3,0xd003003,1129⟩,
  ⟨[14,14,13,13,13],0x3,0xd003003,1130⟩,
  ⟨[14,14,14,10,10],0x4,0xd003003003,1131⟩,
  ⟨[14,14,14,11,10],0x4,0xd003003003,1132⟩,
  ⟨[14,14,14,11,11],0x404,0x1a00d003003003,1133⟩,
  ⟨[14,14,14,12,9],0x4,0xd003003003,1134⟩,
  ⟨[14,14,14,12,10],0x4,0xd003003003,1135⟩,
  ⟨[14,14,14,12,11],0x404,0x1a00d003003003,1136⟩,
  ⟨[14,14,14,12,12],0x3,0xd003003,1137⟩]
def gateData136 : Array RowGate := #[
  ⟨[14,14,14,13,8],0x4,0x3003003003,1138⟩,
  ⟨[14,14,14,13,9],0x4,0xd003003003,1139⟩,
  ⟨[14,14,14,13,10],0x4,0xd003003003,1140⟩,
  ⟨[14,14,14,13,11],0x3,0xd003003,1141⟩,
  ⟨[14,14,14,13,12],0x3,0xd003003,1142⟩,
  ⟨[14,14,14,13,13],0x3,0xd003003,1143⟩,
  ⟨[14,14,14,14,8],0x4,0xd003003003,1144⟩,
  ⟨[14,14,14,14,9],0x4,0xd003003003,1145⟩,
  ⟨[14,14,14,14,10],0x3,0xd003003,1146⟩,
  ⟨[14,14,14,14,11],0x3,0xd003003,1147⟩,
  ⟨[14,14,14,14,12],0x3,0xd003003,1148⟩,
  ⟨[14,14,16,14,14],0x2,0xd003,1151⟩,
  ⟨[14,14,17,14,13],0x2,0x3003,1152⟩,
  ⟨[14,15,15,14,14],0x2,0xd003,1215⟩,
  ⟨[14,16,15,14,13],0x2,0x3003,1289⟩,
  ⟨[15,11,11,10,10],0x5,0x3003003003003,1072⟩]
def gateData137 : Array RowGate := #[
  ⟨[15,11,11,11,10],0x5,0xd003003003003,1073⟩,
  ⟨[15,11,11,11,11],0x5,0xd003003003003,1074⟩,
  ⟨[15,12,11,10,10],0x5,0x3003003003003,1075⟩,
  ⟨[15,12,11,11,10],0x5,0xd003003003003,1076⟩,
  ⟨[15,12,11,11,11],0x5,0x57003003003003,1077⟩,
  ⟨[15,12,12,10,10],0x5,0xd003003003003,1078⟩,
  ⟨[15,12,12,11,10],0x5,0x57003003003003,1079⟩,
  ⟨[15,12,12,11,11],0x4,0x3003003003,1080⟩,
  ⟨[15,12,12,12,9],0x5,0xd003003003003,1081⟩,
  ⟨[15,12,12,12,10],0x4,0xd003003003,1082⟩,
  ⟨[15,12,12,12,11],0x4,0xd003003003,1083⟩,
  ⟨[15,12,12,12,12],0x4,0xd00d003003,1084⟩,
  ⟨[15,13,11,10,10],0x5,0xd003003003003,1085⟩,
  ⟨[15,13,11,11,10],0x5,0x57003003003003,1086⟩,
  ⟨[15,13,11,11,11],0x4,0xd003003003,1087⟩,
  ⟨[15,13,12,10,10],0x5,0x57003003003003,1088⟩]
def gateData138 : Array RowGate := #[
  ⟨[15,13,12,11,10],0x4,0xd003003003,1089⟩,
  ⟨[15,13,12,11,11],0x804,0xaf04300d003003003,1090⟩,
  ⟨[15,13,12,12,9],0x4,0x3003003003,1091⟩,
  ⟨[15,13,12,12,10],0x4,0xd003003003,1092⟩,
  ⟨[15,13,12,12,11],0x404,0x4300d003003003,1093⟩,
  ⟨[15,13,12,12,12],0x404,0x1a00d00d003003,1094⟩,
  ⟨[15,13,13,10,10],0x4,0xd003003003,1095⟩,
  ⟨[15,13,13,11,10],0x4,0xd003003003,1096⟩,
  ⟨[15,13,13,11,11],0x4,0xd003003003,1097⟩,
  ⟨[15,13,13,12,9],0x4,0xd003003003,1098⟩,
  ⟨[15,13,13,12,10],0x4,0xd003003003,1099⟩,
  ⟨[15,13,13,12,11],0x804,0x3201a00d003003003,1100⟩,
  ⟨[15,13,13,13,8],0x4,0x3003003003,1102⟩,
  ⟨[15,13,13,13,9],0x4,0xd003003003,1103⟩,
  ⟨[15,13,13,13,10],0x4,0xd003003003,1104⟩,
  ⟨[15,13,13,13,11],0x4,0xd003003003,1105⟩]
def gateData139 : Array RowGate := #[
  ⟨[15,13,13,13,12],0x3,0xd003003,1106⟩,
  ⟨[15,13,13,13,13],0x3,0xd003003,1107⟩,
  ⟨[15,14,11,10,10],0x5,0x57003003003003,1108⟩,
  ⟨[15,14,11,11,10],0x4,0x3003003003,1109⟩,
  ⟨[15,14,11,11,11],0x4,0xd003003003,1110⟩,
  ⟨[15,14,12,10,10],0x4,0xd003003003,1111⟩,
  ⟨[15,14,12,11,10],0x4,0xd003003003,1112⟩,
  ⟨[15,14,12,11,11],0x404,0x4300d003003003,1113⟩,
  ⟨[15,14,12,12,9],0x4,0xd003003003,1114⟩,
  ⟨[15,14,12,12,10],0x4,0xd003003003,1115⟩,
  ⟨[15,14,12,12,11],0x404,0x1a00d00d003003,1116⟩,
  ⟨[15,14,13,10,10],0x4,0xd003003003,1118⟩,
  ⟨[15,14,13,11,10],0x4,0xd003003003,1119⟩,
  ⟨[15,14,13,11,11],0x804,0x3201a00d003003003,1120⟩,
  ⟨[15,14,13,12,9],0x4,0xd003003003,1121⟩,
  ⟨[15,14,13,12,10],0x4,0xd00d003003,1122⟩]
def gateData140 : Array RowGate := #[
  ⟨[15,14,13,12,11],0x404,0x1a00d003003003,1123⟩,
  ⟨[15,14,13,12,12],0x3,0xd003003,1124⟩,
  ⟨[15,14,13,13,8],0x4,0xd003003003,1125⟩,
  ⟨[15,14,13,13,9],0x4,0xd003003003,1126⟩,
  ⟨[15,14,13,13,10],0x4,0xd003003003,1127⟩,
  ⟨[15,14,13,13,11],0x3,0x3003003,1128⟩,
  ⟨[15,14,13,13,12],0x3,0xd003003,1129⟩,
  ⟨[15,14,13,13,13],0x3,0xd003003,1130⟩,
  ⟨[15,14,14,10,10],0x4,0xd003003003,1131⟩,
  ⟨[15,14,14,11,10],0x4,0xd003003003,1132⟩,
  ⟨[15,14,14,11,11],0x404,0x1a00d003003003,1133⟩,
  ⟨[15,14,14,12,9],0x4,0xd003003003,1134⟩,
  ⟨[15,14,14,12,10],0x4,0xd003003003,1135⟩,
  ⟨[15,14,14,12,11],0x3,0x3003003,1136⟩,
  ⟨[15,14,14,12,12],0x3,0xd003003,1137⟩,
  ⟨[15,14,14,13,8],0x4,0x3003003003,1138⟩]
def gateData141 : Array RowGate := #[
  ⟨[15,14,14,13,9],0x4,0xd003003003,1139⟩,
  ⟨[15,14,14,13,10],0x3,0x3003003,1140⟩,
  ⟨[15,14,14,13,11],0x3,0xd003003,1141⟩,
  ⟨[15,14,14,13,12],0x3,0xd003003,1142⟩,
  ⟨[15,14,14,13,13],0x3,0xd003003,1143⟩,
  ⟨[15,14,14,14,8],0x4,0xd003003003,1144⟩,
  ⟨[15,14,14,14,9],0x3,0x3003003,1145⟩,
  ⟨[15,14,14,14,10],0x3,0xd003003,1146⟩,
  ⟨[15,14,14,14,11],0x3,0xd003003,1147⟩,
  ⟨[15,14,14,14,12],0x3,0xd003003,1148⟩,
  ⟨[15,15,11,10,10],0x4,0x3003003003,1153⟩,
  ⟨[15,15,11,11,10],0x4,0xd003003003,1154⟩,
  ⟨[15,15,11,11,11],0x4,0xd003003003,1155⟩,
  ⟨[15,15,12,10,10],0x4,0xd003003003,1156⟩,
  ⟨[15,15,12,11,10],0x4,0xd003003003,1157⟩,
  ⟨[15,15,12,11,11],0x4,0xd003003003,1158⟩]
def gateData142 : Array RowGate := #[
  ⟨[15,15,12,12,9],0x4,0xd003003003,1159⟩,
  ⟨[15,15,12,12,10],0x4,0xd003003003,1160⟩,
  ⟨[15,15,12,12,11],0x404,0x1a00d003003003,1161⟩,
  ⟨[15,15,12,12,12],0x3,0xd003003,1162⟩,
  ⟨[15,15,13,10,10],0x4,0xd003003003,1163⟩,
  ⟨[15,15,13,11,10],0x4,0xd003003003,1164⟩,
  ⟨[15,15,13,11,11],0x4,0xd003003003,1165⟩,
  ⟨[15,15,13,12,9],0x4,0xd003003003,1166⟩,
  ⟨[15,15,13,12,10],0x4,0xd003003003,1167⟩,
  ⟨[15,15,13,12,11],0x3,0x3003003,1168⟩,
  ⟨[15,15,13,12,12],0x3,0xd003003,1169⟩,
  ⟨[15,15,13,13,8],0x4,0x3003003003,1170⟩,
  ⟨[15,15,13,13,9],0x4,0xd003003003,1171⟩,
  ⟨[15,15,13,13,10],0x3,0x3003003,1172⟩,
  ⟨[15,15,13,13,11],0x3,0xd003003,1173⟩,
  ⟨[15,15,13,13,12],0x3,0xd003003,1174⟩]
def gateData143 : Array RowGate := #[
  ⟨[15,15,13,13,13],0x3,0xd003003,1175⟩,
  ⟨[15,15,14,10,10],0x4,0xd003003003,1176⟩,
  ⟨[15,15,14,11,10],0x4,0xd003003003,1177⟩,
  ⟨[15,15,14,11,11],0x3,0x3003003,1178⟩,
  ⟨[15,15,14,12,9],0x4,0xd003003003,1179⟩,
  ⟨[15,15,14,12,10],0x3,0x3003003,1180⟩,
  ⟨[15,15,14,12,11],0x3,0xd003003,1181⟩,
  ⟨[15,15,14,12,12],0x3,0xd003003,1182⟩,
  ⟨[15,15,14,13,8],0x4,0x3003003003,1183⟩,
  ⟨[15,15,14,13,9],0x3,0x3003003,1184⟩,
  ⟨[15,15,14,13,10],0x3,0xd003003,1185⟩,
  ⟨[15,15,14,13,11],0x3,0xd003003,1186⟩,
  ⟨[15,15,14,13,12],0x3,0xd003003,1187⟩,
  ⟨[15,15,14,13,13],0x3,0x56003003,1188⟩,
  ⟨[15,15,14,14,8],0x3,0x3003003,1189⟩,
  ⟨[15,15,14,14,9],0x3,0x3003003,1190⟩]
def gateData144 : Array RowGate := #[
  ⟨[15,15,14,14,10],0x3,0xd003003,1191⟩,
  ⟨[15,15,14,14,11],0x3,0xd003003,1192⟩,
  ⟨[15,15,14,14,12],0x3,0x56003003,1193⟩,
  ⟨[15,15,15,10,10],0x4,0xd003003003,1196⟩,
  ⟨[15,15,15,11,10],0x3,0x3003003,1197⟩,
  ⟨[15,15,15,11,11],0x3,0x3003003,1198⟩,
  ⟨[15,15,15,12,9],0x3,0x3003003,1199⟩,
  ⟨[15,15,15,12,10],0x3,0xd003003,1200⟩,
  ⟨[15,15,15,12,11],0x3,0xd003003,1201⟩,
  ⟨[15,15,15,12,12],0x3,0xd003003,1202⟩,
  ⟨[15,15,15,13,8],0x3,0x3003003,1203⟩,
  ⟨[15,15,15,13,9],0x3,0x3003003,1204⟩,
  ⟨[15,15,15,13,10],0x3,0xd003003,1205⟩,
  ⟨[15,15,15,13,11],0x3,0xd003003,1206⟩,
  ⟨[15,15,15,13,12],0x3,0xd003003,1207⟩,
  ⟨[15,15,15,14,8],0x3,0x3003003,1209⟩]
def gateData145 : Array RowGate := #[
  ⟨[15,15,15,14,9],0x3,0xd003003,1210⟩,
  ⟨[15,15,15,14,10],0x3,0xd003003,1211⟩,
  ⟨[15,15,15,14,11],0x3,0xd003003,1212⟩,
  ⟨[15,15,15,15,7],0x3,0x3003003,1216⟩,
  ⟨[15,15,15,15,8],0x3,0xd003003,1217⟩,
  ⟨[15,15,15,15,9],0x3,0xd003003,1218⟩,
  ⟨[15,15,15,15,10],0x3,0xd003003,1219⟩,
  ⟨[16,11,11,10,10],0x5,0xd003003003003,1072⟩,
  ⟨[16,11,11,11,10],0x5,0xd003003003003,1073⟩,
  ⟨[16,11,11,11,11],0x5,0xd003003003003,1074⟩,
  ⟨[16,12,11,10,10],0x5,0x3003003003003,1075⟩,
  ⟨[16,12,11,11,10],0x5,0xd003003003003,1076⟩,
  ⟨[16,12,11,11,11],0x804,0x43043003003003003,1077⟩,
  ⟨[16,12,12,10,10],0x5,0xd003003003003,1078⟩,
  ⟨[16,12,12,11,10],0x4,0x3003003003,1079⟩,
  ⟨[16,12,12,11,11],0x4,0x3003003003,1080⟩]
def gateData146 : Array RowGate := #[
  ⟨[16,12,12,12,9],0x4,0x3003003003,1081⟩,
  ⟨[16,12,12,12,10],0x4,0xd003003003,1082⟩,
  ⟨[16,12,12,12,11],0x4,0xd003003003,1083⟩,
  ⟨[16,12,12,12,12],0x4,0xd00d003003,1084⟩,
  ⟨[16,13,11,10,10],0x5,0xd003003003003,1085⟩,
  ⟨[16,13,11,11,10],0x4,0x3003003003,1086⟩,
  ⟨[16,13,11,11,11],0x4,0xd003003003,1087⟩,
  ⟨[16,13,12,10,10],0x4,0x3003003003,1088⟩,
  ⟨[16,13,12,11,10],0x4,0xd003003003,1089⟩,
  ⟨[16,13,12,11,11],0x4,0xd003003003,1090⟩,
  ⟨[16,13,12,12,9],0x4,0x3003003003,1091⟩,
  ⟨[16,13,12,12,10],0x4,0xd003003003,1092⟩,
  ⟨[16,13,12,12,11],0x404,0x4300d003003003,1093⟩,
  ⟨[16,13,12,12,12],0x4,0xd00d003003,1094⟩,
  ⟨[16,13,13,10,10],0x4,0xd003003003,1095⟩,
  ⟨[16,13,13,11,10],0x4,0xd003003003,1096⟩]
def gateData147 : Array RowGate := #[
  ⟨[16,13,13,11,11],0x4,0xd003003003,1097⟩,
  ⟨[16,13,13,12,9],0x4,0xd003003003,1098⟩,
  ⟨[16,13,13,12,10],0x4,0xd003003003,1099⟩,
  ⟨[16,13,13,12,11],0x4,0xd003003003,1100⟩,
  ⟨[16,13,13,12,12],0x3,0xd003003,1101⟩,
  ⟨[16,13,13,13,8],0x4,0x3003003003,1102⟩,
  ⟨[16,13,13,13,9],0x4,0xd003003003,1103⟩,
  ⟨[16,13,13,13,10],0x4,0xd003003003,1104⟩,
  ⟨[16,13,13,13,11],0x3,0xd003003,1105⟩,
  ⟨[16,13,13,13,12],0x3,0xd003003,1106⟩,
  ⟨[16,13,13,13,13],0x3,0xd003003,1107⟩,
  ⟨[16,14,11,10,10],0x4,0x3003003003,1108⟩,
  ⟨[16,14,11,11,10],0x4,0x3003003003,1109⟩,
  ⟨[16,14,11,11,11],0x4,0xd003003003,1110⟩,
  ⟨[16,14,12,10,10],0x4,0xd003003003,1111⟩,
  ⟨[16,14,12,11,10],0x4,0xd003003003,1112⟩]
def gateData148 : Array RowGate := #[
  ⟨[16,14,12,11,11],0x4,0xd003003003,1113⟩,
  ⟨[16,14,12,12,9],0x4,0xd003003003,1114⟩,
  ⟨[16,14,12,12,10],0x4,0xd003003003,1115⟩,
  ⟨[16,14,12,12,11],0x4,0xd00d003003,1116⟩,
  ⟨[16,14,12,12,12],0x3,0xd003003,1117⟩,
  ⟨[16,14,13,10,10],0x4,0xd003003003,1118⟩,
  ⟨[16,14,13,11,10],0x4,0xd003003003,1119⟩,
  ⟨[16,14,13,11,11],0x4,0xd003003003,1120⟩,
  ⟨[16,14,13,12,9],0x4,0xd003003003,1121⟩,
  ⟨[16,14,13,12,10],0x4,0xd00d003003,1122⟩,
  ⟨[16,14,13,12,11],0x3,0xd003003,1123⟩,
  ⟨[16,14,13,12,12],0x3,0xd003003,1124⟩,
  ⟨[16,14,13,13,8],0x4,0xd003003003,1125⟩,
  ⟨[16,14,13,13,9],0x4,0xd003003003,1126⟩,
  ⟨[16,14,13,13,10],0x3,0xd003003,1127⟩,
  ⟨[16,14,13,13,11],0x3,0x3003003,1128⟩]
def gateData149 : Array RowGate := #[
  ⟨[16,14,13,13,12],0x3,0xd003003,1129⟩,
  ⟨[16,14,14,10,10],0x4,0xd003003003,1131⟩,
  ⟨[16,14,14,11,10],0x4,0xd003003003,1132⟩,
  ⟨[16,14,14,11,11],0x3,0xd003003,1133⟩,
  ⟨[16,14,14,12,9],0x4,0xd003003003,1134⟩,
  ⟨[16,14,14,12,10],0x3,0xd003003,1135⟩,
  ⟨[16,14,14,12,11],0x3,0x3003003,1136⟩,
  ⟨[16,14,14,12,12],0x3,0xd003003,1137⟩,
  ⟨[16,14,14,13,8],0x4,0xd003003003,1138⟩,
  ⟨[16,14,14,13,9],0x3,0xd003003,1139⟩,
  ⟨[16,14,14,13,10],0x3,0x3003003,1140⟩,
  ⟨[16,14,14,13,11],0x3,0xd003003,1141⟩,
  ⟨[16,14,14,14,8],0x3,0x3003003,1144⟩,
  ⟨[16,14,14,14,9],0x3,0x3003003,1145⟩,
  ⟨[16,14,14,14,10],0x3,0xd003003,1146⟩,
  ⟨[16,15,11,10,10],0x4,0x3003003003,1153⟩]
def gateData150 : Array RowGate := #[
  ⟨[16,15,11,11,10],0x4,0xd003003003,1154⟩,
  ⟨[16,15,11,11,11],0x4,0xd003003003,1155⟩,
  ⟨[16,15,12,10,10],0x4,0xd003003003,1156⟩,
  ⟨[16,15,12,11,10],0x4,0xd003003003,1157⟩,
  ⟨[16,15,12,11,11],0x4,0xd003003003,1158⟩,
  ⟨[16,15,12,12,9],0x4,0xd003003003,1159⟩,
  ⟨[16,15,12,12,10],0x4,0xd003003003,1160⟩,
  ⟨[16,15,12,12,11],0x3,0xd003003,1161⟩,
  ⟨[16,15,12,12,12],0x3,0xd003003,1162⟩,
  ⟨[16,15,13,10,10],0x4,0xd003003003,1163⟩,
  ⟨[16,15,13,11,10],0x4,0xd003003003,1164⟩,
  ⟨[16,15,13,11,11],0x3,0x3003003,1165⟩,
  ⟨[16,15,13,12,9],0x4,0xd003003003,1166⟩,
  ⟨[16,15,13,12,10],0x3,0xd003003,1167⟩,
  ⟨[16,15,13,12,11],0x3,0x3003003,1168⟩,
  ⟨[16,15,13,12,12],0x3,0xd003003,1169⟩]
def gateData151 : Array RowGate := #[
  ⟨[16,15,13,13,8],0x4,0xd003003003,1170⟩,
  ⟨[16,15,13,13,9],0x3,0x3003003,1171⟩,
  ⟨[16,15,13,13,10],0x3,0x3003003,1172⟩,
  ⟨[16,15,13,13,11],0x3,0xd003003,1173⟩,
  ⟨[16,15,14,10,10],0x4,0xd003003003,1176⟩,
  ⟨[16,15,14,11,10],0x3,0x3003003,1177⟩,
  ⟨[16,15,14,11,11],0x3,0x3003003,1178⟩,
  ⟨[16,15,14,12,9],0x3,0x3003003,1179⟩,
  ⟨[16,15,14,12,10],0x3,0x3003003,1180⟩,
  ⟨[16,15,14,12,11],0x3,0xd003003,1181⟩,
  ⟨[16,15,14,13,8],0x3,0x3003003,1183⟩,
  ⟨[16,15,14,13,9],0x3,0x3003003,1184⟩,
  ⟨[16,15,14,13,10],0x3,0xd003003,1185⟩,
  ⟨[16,15,14,14,8],0x3,0x3003003,1189⟩,
  ⟨[16,15,14,14,9],0x3,0x3003003,1190⟩,
  ⟨[16,15,15,10,10],0x3,0xd003003,1196⟩]
def gateData152 : Array RowGate := #[
  ⟨[16,15,15,11,10],0x3,0x3003003,1197⟩,
  ⟨[16,15,15,11,11],0x3,0x3003003,1198⟩,
  ⟨[16,15,15,12,9],0x3,0x3003003,1199⟩,
  ⟨[16,15,15,12,10],0x3,0xd003003,1200⟩,
  ⟨[16,15,15,13,8],0x3,0x3003003,1203⟩,
  ⟨[16,15,15,13,9],0x3,0x3003003,1204⟩,
  ⟨[16,15,15,14,8],0x3,0x3003003,1209⟩,
  ⟨[16,15,15,15,7],0x3,0x3003003,1216⟩,
  ⟨[16,16,11,10,10],0x4,0xd003003003,1228⟩,
  ⟨[16,16,11,11,10],0x4,0xd003003003,1229⟩,
  ⟨[16,16,11,11,11],0x4,0xd003003003,1230⟩,
  ⟨[16,16,12,10,10],0x4,0xd003003003,1231⟩,
  ⟨[16,16,12,11,10],0x4,0xd003003003,1232⟩,
  ⟨[16,16,12,11,11],0x3,0x3003003,1233⟩,
  ⟨[16,16,12,12,9],0x4,0xd003003003,1234⟩,
  ⟨[16,16,12,12,10],0x3,0xd003003,1235⟩]
def gateData153 : Array RowGate := #[
  ⟨[16,16,12,12,11],0x3,0x3003003,1236⟩,
  ⟨[16,16,12,12,12],0x3,0xd003003,1237⟩,
  ⟨[16,16,13,10,10],0x4,0xd003003003,1238⟩,
  ⟨[16,16,13,11,10],0x3,0xd003003,1239⟩,
  ⟨[16,16,13,11,11],0x3,0x3003003,1240⟩,
  ⟨[16,16,13,12,9],0x3,0x3003003,1241⟩,
  ⟨[16,16,13,12,10],0x3,0x3003003,1242⟩,
  ⟨[16,16,13,12,11],0x3,0xd003003,1243⟩,
  ⟨[16,16,13,13,8],0x3,0x3003003,1245⟩,
  ⟨[16,16,13,13,9],0x3,0x3003003,1246⟩,
  ⟨[16,16,13,13,10],0x3,0x3003003,1247⟩,
  ⟨[16,16,14,10,10],0x3,0xd003003,1251⟩,
  ⟨[16,16,14,11,10],0x3,0x3003003,1252⟩,
  ⟨[16,16,14,11,11],0x3,0x3003003,1253⟩,
  ⟨[16,16,14,12,9],0x3,0x3003003,1254⟩,
  ⟨[16,16,14,12,10],0x3,0x3003003,1255⟩]
def gateData154 : Array RowGate := #[
  ⟨[16,16,14,13,8],0x3,0x3003003,1258⟩,
  ⟨[16,16,14,13,9],0x3,0x3003003,1259⟩,
  ⟨[16,16,14,14,8],0x3,0x3003003,1264⟩,
  ⟨[16,16,15,10,10],0x3,0x3003003,1271⟩,
  ⟨[16,16,15,11,10],0x3,0x3003003,1272⟩,
  ⟨[16,16,15,12,9],0x3,0x3003003,1274⟩,
  ⟨[16,16,15,13,8],0x3,0x3003003,1278⟩,
  ⟨[16,16,16,10,10],0x3,0xd003003,1300⟩,
  ⟨[17,11,11,10,10],0x5,0xd003003003003,1072⟩,
  ⟨[17,11,11,11,10],0x5,0xd003003003003,1073⟩,
  ⟨[17,11,11,11,11],0x4,0xd003003003,1074⟩,
  ⟨[17,12,11,10,10],0x5,0xd003003003003,1075⟩,
  ⟨[17,12,11,11,10],0x4,0x3003003003,1076⟩,
  ⟨[17,12,11,11,11],0x804,0x4310b003003003003,1077⟩,
  ⟨[17,12,12,10,10],0x4,0xd003003003,1078⟩,
  ⟨[17,12,12,11,10],0x4,0x3003003003,1079⟩]
def gateData155 : Array RowGate := #[
  ⟨[17,12,12,11,11],0x4,0x3003003003,1080⟩,
  ⟨[17,12,12,12,9],0x4,0x3003003003,1081⟩,
  ⟨[17,12,12,12,10],0x4,0xd003003003,1082⟩,
  ⟨[17,12,12,12,11],0x4,0xd003003003,1083⟩,
  ⟨[17,12,12,12,12],0x4,0xd00d003003,1084⟩,
  ⟨[17,13,11,10,10],0x4,0xd003003003,1085⟩,
  ⟨[17,13,11,11,10],0x4,0x3003003003,1086⟩,
  ⟨[17,13,11,11,11],0x4,0xd003003003,1087⟩,
  ⟨[17,13,12,10,10],0x4,0x3003003003,1088⟩,
  ⟨[17,13,12,11,10],0x4,0xd003003003,1089⟩,
  ⟨[17,13,12,11,11],0x4,0xd003003003,1090⟩,
  ⟨[17,13,12,12,9],0x4,0x3003003003,1091⟩,
  ⟨[17,13,12,12,10],0x4,0xd003003003,1092⟩,
  ⟨[17,13,12,12,11],0x4,0xd003003003,1093⟩,
  ⟨[17,13,12,12,12],0x3,0xd003003,1094⟩,
  ⟨[17,13,13,10,10],0x4,0xd003003003,1095⟩]
def gateData156 : Array RowGate := #[
  ⟨[17,13,13,11,10],0x4,0x57003003003,1096⟩,
  ⟨[17,13,13,11,11],0x4,0xd003003003,1097⟩,
  ⟨[17,13,13,12,9],0x4,0xd003003003,1098⟩,
  ⟨[17,13,13,12,10],0x4,0xd003003003,1099⟩,
  ⟨[17,13,13,12,11],0x3,0x3003003,1100⟩,
  ⟨[17,13,13,13,8],0x4,0x3003003003,1102⟩,
  ⟨[17,13,13,13,9],0x4,0xd003003003,1103⟩,
  ⟨[17,13,13,13,10],0x3,0x3003003,1104⟩,
  ⟨[17,14,11,10,10],0x4,0x3003003003,1108⟩,
  ⟨[17,14,11,11,10],0x4,0x3003003003,1109⟩,
  ⟨[17,14,11,11,11],0x4,0xd003003003,1110⟩,
  ⟨[17,14,12,10,10],0x4,0xd003003003,1111⟩,
  ⟨[17,14,12,11,10],0x4,0xd003003003,1112⟩,
  ⟨[17,14,12,11,11],0x4,0xd003003003,1113⟩,
  ⟨[17,14,12,12,9],0x4,0xd003003003,1114⟩,
  ⟨[17,14,12,12,10],0x4,0xd003003003,1115⟩]
def gateData157 : Array RowGate := #[
  ⟨[17,14,12,12,11],0x3,0xd003003,1116⟩,
  ⟨[17,14,13,10,10],0x4,0xd003003003,1118⟩,
  ⟨[17,14,13,11,10],0x4,0xd003003003,1119⟩,
  ⟨[17,14,13,11,11],0x3,0x3003003,1120⟩,
  ⟨[17,14,13,12,9],0x4,0xd003003003,1121⟩,
  ⟨[17,14,13,12,10],0x3,0xd003003,1122⟩,
  ⟨[17,14,13,13,8],0x4,0xd003003003,1125⟩,
  ⟨[17,14,13,13,9],0x3,0x3003003,1126⟩,
  ⟨[17,14,14,10,10],0x4,0xd003003003,1131⟩,
  ⟨[17,14,14,11,10],0x3,0x3003003,1132⟩,
  ⟨[17,14,14,12,9],0x3,0x3003003,1134⟩,
  ⟨[17,14,14,13,8],0x3,0x3003003,1138⟩,
  ⟨[17,15,11,10,10],0x4,0x3003003003,1153⟩,
  ⟨[17,15,11,11,10],0x4,0xd003003003,1154⟩,
  ⟨[17,15,11,11,11],0x4,0xd003003003,1155⟩,
  ⟨[17,15,12,10,10],0x4,0xd003003003,1156⟩]
def gateData158 : Array RowGate := #[
  ⟨[17,15,12,11,10],0x4,0xd003003003,1157⟩,
  ⟨[17,15,12,11,11],0x3,0x3003003,1158⟩,
  ⟨[17,15,12,12,9],0x4,0xd003003003,1159⟩,
  ⟨[17,15,12,12,10],0x3,0x3003003,1160⟩,
  ⟨[17,15,13,10,10],0x4,0xd003003003,1163⟩,
  ⟨[17,15,13,11,10],0x3,0x3003003,1164⟩,
  ⟨[17,15,13,12,9],0x3,0x3003003,1166⟩,
  ⟨[17,15,13,13,8],0x3,0x3003003,1170⟩,
  ⟨[17,15,14,10,10],0x3,0x3003003,1176⟩,
  ⟨[17,16,11,10,10],0x4,0xd003003003,1228⟩,
  ⟨[17,16,11,11,10],0x4,0xd003003003,1229⟩,
  ⟨[17,16,11,11,11],0x3,0x3003003,1230⟩,
  ⟨[17,16,12,10,10],0x4,0xd003003003,1231⟩,
  ⟨[17,16,12,11,10],0x3,0x3003003,1232⟩,
  ⟨[17,16,12,12,9],0x3,0x3003003,1234⟩,
  ⟨[17,16,13,10,10],0x3,0x3003003,1238⟩]
def gateData159 : Array RowGate := #[
  ⟨[17,17,11,10,10],0x4,0xd003003003,1339⟩,
  ⟨[17,17,11,11,10],0x3,0x3003003,1340⟩,
  ⟨[17,17,12,10,10],0x3,0x3003003,1342⟩,
  ⟨[18,11,11,10,10],0x5,0xd003003003003,1072⟩,
  ⟨[18,11,11,11,10],0x4,0x3003003003,1073⟩,
  ⟨[18,11,11,11,11],0x4,0xd003003003,1074⟩,
  ⟨[18,12,11,10,10],0x4,0x3003003003,1075⟩,
  ⟨[18,12,11,11,10],0x4,0x3003003003,1076⟩,
  ⟨[18,12,11,11,11],0x4,0xd003003003,1077⟩,
  ⟨[18,12,12,10,10],0x4,0xd003003003,1078⟩,
  ⟨[18,12,12,11,10],0x4,0xd003003003,1079⟩,
  ⟨[18,12,12,11,11],0x4,0x3003003003,1080⟩,
  ⟨[18,12,12,12,9],0x4,0xd003003003,1081⟩,
  ⟨[18,12,12,12,10],0x4,0xd003003003,1082⟩,
  ⟨[18,13,11,10,10],0x4,0xd003003003,1085⟩,
  ⟨[18,13,11,11,10],0x4,0xd003003003,1086⟩]
def gateData160 : Array RowGate := #[
  ⟨[18,13,11,11,11],0x4,0xd003003003,1087⟩,
  ⟨[18,13,12,10,10],0x4,0xd003003003,1088⟩,
  ⟨[18,13,12,11,10],0x4,0xd003003003,1089⟩,
  ⟨[18,13,12,12,9],0x4,0x3003003003,1091⟩,
  ⟨[18,13,13,10,10],0x4,0xd003003003,1095⟩,
  ⟨[18,14,11,10,10],0x4,0xd003003003,1108⟩,
  ⟨[18,14,11,11,10],0x4,0x3003003003,1109⟩,
  ⟨[18,14,12,10,10],0x4,0xd003003003,1111⟩,
  ⟨[18,15,11,10,10],0x4,0x3003003003,1153⟩,
  ⟨[19,11,11,10,10],0x4,0x3003003003,1072⟩,
  ⟨[19,11,11,11,10],0x4,0x3003003003,1073⟩,
  ⟨[19,12,11,10,10],0x4,0x3003003003,1075⟩,
  ⟨[10,13,13,12,12,11],0x2,0x3003,2096⟩,
  ⟨[10,13,13,12,12,12],0x2,0xd003,2097⟩,
  ⟨[10,13,13,13,12,11],0x2,0x3003,2103⟩,
  ⟨[10,13,13,13,13,12],0x2,0xd003,2109⟩]
def gateData161 : Array RowGate := #[
  ⟨[10,14,13,12,12,11],0x2,0x3003,2132⟩,
  ⟨[10,14,13,12,12,12],0x2,0xd003,2133⟩,
  ⟨[10,14,13,13,12,11],0x2,0x3003,2139⟩,
  ⟨[10,14,13,13,13,12],0x2,0x56003,2145⟩,
  ⟨[10,14,14,12,12,11],0x2,0xd003,2155⟩,
  ⟨[10,14,14,13,12,11],0x2,0xd003,2161⟩,
  ⟨[10,14,14,13,12,12],0x2,0x56003,2162⟩,
  ⟨[10,14,14,13,13,11],0x2,0x56003,2166⟩,
  ⟨[10,14,14,14,11,11],0x2,0xd003,2171⟩,
  ⟨[10,14,14,14,12,11],0x2,0xd003,2174⟩,
  ⟨[10,15,13,12,12,11],0x2,0xd003,2212⟩,
  ⟨[10,15,13,12,12,12],0x2,0xd003,2213⟩,
  ⟨[10,15,13,13,12,11],0x2,0x3003,2219⟩,
  ⟨[10,15,14,12,12,11],0x2,0xd003,2234⟩,
  ⟨[10,15,14,13,12,11],0x2,0xd003,2240⟩,
  ⟨[10,15,14,14,11,11],0x2,0xd003,2250⟩]
def gateData162 : Array RowGate := #[
  ⟨[10,15,15,12,12,11],0x2,0xd003,2274⟩,
  ⟨[10,16,12,11,11,11],0x2,0x3003,2332⟩,
  ⟨[10,16,13,12,12,11],0x2,0xd003,2348⟩,
  ⟨[10,17,12,11,11,11],0x2,0x3003,2477⟩,
  ⟨[11,11,11,11,10,10],0x4,0xd003003003,2043⟩,
  ⟨[11,11,11,11,11,10],0x404,0x8f00d003003003,2044⟩,
  ⟨[11,11,11,11,11,11],0x404,0x8f00d00d003003,2045⟩,
  ⟨[11,12,11,11,10,10],0x404,0x8f00d00d003003,2047⟩,
  ⟨[11,13,13,12,11,11],0x2,0x3003,2093⟩,
  ⟨[11,13,13,12,12,11],0x2,0x3003,2096⟩,
  ⟨[11,13,13,13,12,11],0x2,0x3003,2103⟩,
  ⟨[11,13,13,13,12,12],0x2,0xd003,2104⟩,
  ⟨[11,13,13,13,13,11],0x2,0xd003,2108⟩,
  ⟨[11,14,13,12,11,11],0x2,0x3003,2129⟩,
  ⟨[11,14,13,12,12,11],0x2,0x3003,2132⟩,
  ⟨[11,14,13,13,12,11],0x2,0x3003,2139⟩]
def gateData163 : Array RowGate := #[
  ⟨[11,14,13,13,12,12],0x2,0xd003,2140⟩,
  ⟨[11,14,13,13,13,11],0x2,0xd003,2144⟩,
  ⟨[11,14,14,12,11,11],0x2,0x3003,2152⟩,
  ⟨[11,14,14,12,12,11],0x2,0xd003,2155⟩,
  ⟨[11,14,14,13,11,11],0x2,0x3003,2158⟩,
  ⟨[11,14,14,13,12,11],0x2,0xd003,2161⟩,
  ⟨[11,14,14,14,11,11],0x2,0xd003,2171⟩,
  ⟨[11,15,13,12,11,11],0x2,0x3003,2209⟩,
  ⟨[11,15,13,12,12,11],0x2,0xd003,2212⟩,
  ⟨[11,15,14,12,11,11],0x2,0xd003,2231⟩,
  ⟨[11,15,14,12,12,11],0x2,0xd003,2234⟩,
  ⟨[11,15,14,13,11,11],0x2,0x3003,2237⟩,
  ⟨[12,11,11,11,10,10],0x3,0x3003003,2043⟩,
  ⟨[12,11,11,11,11,10],0x3,0x3003003,2044⟩,
  ⟨[12,11,11,11,11,11],0x3,0xd003003,2045⟩,
  ⟨[12,11,20,11,10,10],0x2,0xd003,2046⟩]
def gateData164 : Array RowGate := #[
  ⟨[12,12,11,11,10,10],0x3,0xd003003,2047⟩,
  ⟨[12,12,11,11,11,10],0x3,0xd003003,2048⟩,
  ⟨[12,12,11,11,11,11],0x3,0xd003003,2049⟩,
  ⟨[12,12,12,11,10,10],0x3,0xd003003,2050⟩,
  ⟨[12,12,12,11,11,10],0x3,0xd003003,2051⟩,
  ⟨[12,12,12,11,11,11],0x3,0xd003003,2052⟩,
  ⟨[12,12,12,12,10,10],0x3,0xd003003,2053⟩,
  ⟨[12,12,12,12,11,10],0x3,0xd003003,2054⟩,
  ⟨[12,12,12,12,11,11],0x3,0xd003003,2055⟩,
  ⟨[12,12,12,12,12,9],0x3,0xd003003,2056⟩,
  ⟨[12,12,12,12,12,10],0x3,0xd003003,2057⟩,
  ⟨[12,12,12,12,12,11],0x3,0x5600d003,2058⟩,
  ⟨[12,12,12,12,12,12],0x2,0x56003,2059⟩,
  ⟨[13,11,11,11,10,10],0x3,0xd003003,2043⟩,
  ⟨[13,11,11,11,11,10],0x3,0xd003003,2044⟩,
  ⟨[13,11,11,11,11,11],0x3,0xd003003,2045⟩]
def gateData165 : Array RowGate := #[
  ⟨[13,12,11,11,10,10],0x3,0xd003003,2047⟩,
  ⟨[13,12,11,11,11,10],0x3,0xd003003,2048⟩,
  ⟨[13,12,12,11,11,11],0x3,0xd003003,2052⟩,
  ⟨[13,12,12,12,11,10],0x3,0xd003003,2054⟩,
  ⟨[13,12,12,12,11,11],0x3,0xd003003,2055⟩,
  ⟨[13,12,12,12,12,9],0x3,0xd003003,2056⟩,
  ⟨[13,12,12,12,12,10],0x3,0xd003003,2057⟩,
  ⟨[13,12,12,12,12,11],0x2,0xd003,2058⟩,
  ⟨[13,12,12,12,12,12],0x2,0x56003,2059⟩,
  ⟨[13,13,11,11,10,10],0x3,0x5600d003,2075⟩,
  ⟨[13,13,11,11,11,10],0x3,0x57003003,2076⟩,
  ⟨[13,13,11,11,11,11],0x3,0xd003003,2077⟩,
  ⟨[13,13,12,11,11,10],0x3,0xd003003,2079⟩,
  ⟨[13,13,12,12,10,10],0x3,0xd003003,2081⟩,
  ⟨[13,13,12,12,11,11],0x2,0x3003,2083⟩,
  ⟨[13,13,12,12,12,9],0x3,0xd003003,2084⟩]
def gateData166 : Array RowGate := #[
  ⟨[13,13,12,12,12,10],0x2,0x3003,2085⟩,
  ⟨[13,13,12,12,12,11],0x2,0xd003,2086⟩,
  ⟨[13,13,13,11,10,10],0x3,0xd003003,2088⟩,
  ⟨[13,13,13,11,11,11],0x2,0x3003,2090⟩,
  ⟨[13,13,13,12,11,10],0x2,0x3003,2092⟩,
  ⟨[13,13,13,12,11,11],0x2,0x3003,2093⟩,
  ⟨[13,13,13,12,12,9],0x2,0x3003,2094⟩,
  ⟨[13,13,13,12,12,10],0x2,0xd003,2095⟩,
  ⟨[13,13,13,12,12,11],0x2,0xd003,2096⟩,
  ⟨[13,13,13,12,12,12],0x2,0x56003,2097⟩,
  ⟨[13,13,13,13,10,10],0x2,0x3003,2098⟩,
  ⟨[13,13,13,13,11,10],0x2,0xd003,2099⟩,
  ⟨[13,13,13,13,11,11],0x2,0xd003,2100⟩,
  ⟨[13,13,13,13,12,9],0x2,0x3003,2101⟩,
  ⟨[13,13,13,13,12,10],0x2,0xd003,2102⟩,
  ⟨[13,13,13,13,13,8],0x2,0x3003,2105⟩]
def gateData167 : Array RowGate := #[
  ⟨[13,13,13,13,13,9],0x2,0xd003,2106⟩,
  ⟨[14,11,11,11,10,10],0x3,0xd003003,2043⟩,
  ⟨[14,11,11,11,11,10],0x3,0xd003003,2044⟩,
  ⟨[14,11,11,11,11,11],0x3,0xd003003,2045⟩,
  ⟨[14,12,11,11,10,10],0x3,0xd003003,2047⟩,
  ⟨[14,12,11,11,11,10],0x3,0xd003003,2048⟩,
  ⟨[14,12,12,12,11,11],0x2,0x3003,2055⟩,
  ⟨[14,12,12,12,12,10],0x2,0x3003,2057⟩,
  ⟨[14,12,15,12,10,10],0x2,0xd003,2061⟩,
  ⟨[14,12,15,12,11,10],0x2,0xd003,2062⟩,
  ⟨[14,12,15,12,12,9],0x2,0x3003,2063⟩,
  ⟨[14,12,16,12,10,10],0x2,0xd003,2067⟩,
  ⟨[14,13,11,11,10,10],0x3,0x5600d003,2075⟩,
  ⟨[14,13,12,11,11,11],0x2,0x3003,2080⟩,
  ⟨[14,13,12,12,11,10],0x2,0x3003,2082⟩,
  ⟨[14,13,12,12,12,9],0x2,0x3003,2084⟩]
def gateData168 : Array RowGate := #[
  ⟨[14,13,13,11,11,10],0x2,0x3003,2089⟩,
  ⟨[14,13,13,12,10,10],0x2,0x3003,2091⟩,
  ⟨[14,14,11,11,11,11],0x2,0x3003,2113⟩,
  ⟨[14,14,12,11,11,10],0x2,0xd003,2115⟩,
  ⟨[14,14,12,12,10,10],0x2,0xd003,2117⟩,
  ⟨[14,14,13,11,10,10],0x2,0xd003,2124⟩,
  ⟨[15,11,11,11,10,10],0x3,0xd003003,2043⟩,
  ⟨[15,11,11,11,11,10],0x3,0xd003003,2044⟩,
  ⟨[15,11,11,11,11,11],0x3,0xd003003,2045⟩,
  ⟨[15,12,11,11,10,10],0x3,0xd003003,2047⟩,
  ⟨[15,12,11,11,11,10],0x3,0xd003003,2048⟩,
  ⟨[15,13,11,11,10,10],0x3,0x5600d003,2075⟩,
  ⟨[11,11,11,11,11,10,10],0x2,0x56003,2596⟩,
  ⟨[11,11,11,11,11,11,10],0x2,0xd003,2597⟩,
  ⟨[11,11,11,11,11,11,11],0x2,0xd003,2598⟩,
  ⟨[12,11,12,11,11,10,10],0x2,0xd003,2599⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 2704
def originRuns : ℕ → List ℕ
  | 2 => [0]
  | 3 => [30,0]
  | 4 => [3210,32,3561,32,3863,32,4118,32,4324,32,4483,32,4593,32,4656,47,32,0]
  | 5 => [10791,1760,12278,1760,13828,1760,15251,1760,16369,1760,16992,1772,48,12485,2016,13988,2016,15362,2016,16433,2029,48,14131,2288,15458,2288,16480,2300,48,15537,2576,16512,2588,48,2891,48,3226,48,3576,48,3879,48,4133,48,4340,48,4498,48,4609,63,48,0]
  | 6 => [23812,7072,26275,7072,29121,7072,31488,7082,1136,26914,7888,29553,7898,1136,29936,8922,1136,10168,1136,11671,1136,13301,1136,14868,1136,16130,1136,16897,1149,64,27010,8080,29600,8090,1328,29968,9113,1328,10360,1328,11862,1328,13493,1328,15011,1328,16226,1328,16944,1341,64,9321,1536,10567,1536,12070,1536,13668,1536,15139,1536,16305,1536,16976,1548,64,10807,1776,12293,1776,13844,1776,15266,1776,16385,1789,64,12501,2032,14003,2032,15378,2032,16448,2044,64,14147,2304,15473,2304,16496,2316,64,15553,2604,64,2907,64,3241,64,3592,64,3894,64,4149,64,4355,64,4514,64,4624,79,64,0]
  | 7 => [37169,19456,39024,19464,5680,20663,5680,22438,5680,24980,5680,28099,5680,30897,5680,32368,5690,832,21127,6144,22901,6144,25444,6144,28514,6144,31185,6155,832,23525,6768,26035,6768,28978,6768,31440,6778,832,26707,7584,29441,7584,31632,7594,832,29857,8618,832,9865,832,11367,832,12998,832,14580,832,15923,832,16785,832,17136,845,80,21270,6288,23045,6288,25587,6288,28610,6288,31232,6298,976,23652,6912,26163,6912,29057,6912,31472,6922,976,26818,7728,29505,7738,976,29904,8762,976,10008,976,11511,976,13141,976,14724,976,16034,976,16849,989,80,23828,7088,26290,7088,29137,7098,1152,26930,7904,29568,7914,1152,29952,8937,1152,10184,1152,11686,1152,13317,1152,14883,1152,16146,1152,16912,1165,80,27025,8096,29616,8105,1344,9129,1344,10375,1344,11878,1344,13508,1344,15027,1344,16241,1344,16960,1356,80,9336,1552,10583,1552,12085,1552,13684,1552,15154,1552,16321,1565,80,10822,1792,12309,1792,13859,1792,15282,1792,16400,1804,80,12516,2048,14019,2048,15393,2048,16464,2060,80,14162,2320,15489,2332,80,15568,2620,80,2922,80,3257,80,3607,80,3910,80,4164,80,4371,80,4529,80,4640,95,0]
  | 8 => [42736,33687,17632,34261,17632,35524,17632,37714,17632,40017,17641,4944,34613,18000,35875,18000,38082,18000,40288,18009,4944,36531,18720,38657,18720,40560,18728,4944,39297,19929,4944,21703,4944,24246,4944,27364,4944,30259,4944,32001,4944,32640,4955,624,34820,18208,36083,18208,38273,18208,40368,18216,5152,36738,18928,38817,18937,5152,39424,20136,5152,21911,5152,24453,5152,27572,5152,30466,5152,32161,5163,624,37026,19248,38976,19256,5472,39520,20456,5472,22230,5472,24773,5472,27891,5472,30754,5472,32320,5483,624,20919,5936,22694,5936,25236,5936,28323,5936,31073,5936,32432,5946,624,23317,6560,25828,6560,28802,6560,31361,6571,624,26499,7376,29298,7376,31584,7386,624,29745,8400,31696,8410,624,9657,624,11160,624,12790,624,14373,624,15715,624,16642,624,17088,637,96,34916,18304,36178,18304,38337,18313,5248,36834,19024,38864,19032,5248,39456,20232,5248,22006,5248,24549,5248,27667,5248,30562,5248,32208,5259,720,37105,19344,39008,19352,5568,20551,5568,22326,5568,24868,5568,27987,5568,30833,5568,32352,5578,720,21015,6032,22789,6032,25332,6032,28418,6032,31137,6043,720,23413,6656,25923,6656,28898,6656,31408,6666,720,26595,7472,29377,7472,31616,7482,720,29809,8506,720,9753,720,11255,720,12886,720,14468,720,15811,720,16721,720,17120,733,96,37185,19480,5696,20679,5696,22453,5696,24996,5696,28114,5696,30913,5707,848,21142,6160,22917,6160,25459,6160,28530,6160,31200,6170,848,23540,6784,26051,6784,28993,6784,31456,6794,848,26722,7600,29457,7610,848,29872,8634,848,9880,848,11383,848,13013,848,14596,848,15938,848,16801,861,96,21286,6304,23060,6304,25603,6304,28625,6304,31248,6314,992,23668,6928,26178,6928,29073,6938,992,26834,7744,29520,7754,992,29920,8777,992,10024,992,11526,992,13157,992,14739,992,16050,992,16864,1005,96,23843,7104,26306,7104,29152,7114,1168,26945,7920,29584,7929,1168,8953,1168,10199,1168,11702,1168,13332,1168,14899,1168,16161,1168,16928,1180,96,27041,8122,1360,9144,1360,10391,1360,11893,1360,13524,1360,15042,1360,16257,1373,96,9352,1568,10598,1568,12101,1568,13699,1568,15170,1568,16336,1580,96,10838,1808,12324,1808,13875,1808,15297,1808,16416,1820,96,12532,2064,14034,2064,15409,2076,96,14178,2336,15504,2348,96,15584,2635,96,2938,96,3272,96,3623,96,3925,96,4180,96,4386,96,4545,111,96,0]
  | 9 => [42131,32896,42322,32896,42912,32903,17296,42481,33344,42992,33351,17296,33926,17296,35205,17296,37379,17296,39698,17296,40896,17305,4768,42593,33511,17456,34086,17456,35364,17456,37539,17456,39857,17456,41008,17465,4768,34453,17824,35716,17824,37906,17824,40161,17833,4768,36355,18544,38482,18544,40480,18553,4768,39137,19744,40672,19752,4768,21528,4768,24070,4768,27189,4768,30083,4768,31826,4768,32560,4779,560,42704,33623,17568,34197,17568,35476,17568,37650,17568,39969,17577,4880,34549,17936,35811,17936,38018,17936,40256,17945,4880,36467,18656,38593,18656,40544,18664,4880,39249,19865,4880,21639,4880,24182,4880,27300,4880,30195,4880,31937,4880,32624,4891,560,34756,18144,36019,18144,38209,18144,40352,18152,5088,36674,18864,38769,18873,5088,39392,20072,5088,21847,5088,24389,5088,27508,5088,30402,5088,32113,5099,560,36962,19184,38944,19192,5408,39504,20392,5408,22166,5408,24709,5408,27827,5408,30690,5408,32288,5419,560,20855,5872,22630,5872,25172,5872,28259,5872,31009,5872,32416,5882,560,23253,6496,25764,6496,28738,6496,31313,6507,560,26435,7312,29234,7312,31552,7322,560,29681,8336,31680,8346,560,9593,560,11096,560,12726,560,14309,560,15651,560,16578,560,17056,573,112,42752,33702,17648,34277,17648,35539,17648,37730,17648,40032,17657,4960,34628,18016,35891,18016,38097,18016,40304,18024,4960,36546,18736,38673,18745,4960,39312,19944,4960,21719,4960,24261,4960,27380,4960,30274,4960,32017,4971,640,34836,18224,36098,18224,38289,18233,5168,36754,18944,38832,18952,5168,39440,20152,5168,21926,5168,24469,5168,27587,5168,30482,5168,32176,5179,640,37041,19264,38992,19272,5488,20471,5488,22246,5488,24788,5488,27907,5488,30769,5488,32336,5498,640,20935,5952,22709,5952,25252,5952,28338,5952,31089,5963,640,23333,6576,25843,6576,28818,6576,31376,6586,640,26515,7392,29313,7392,31600,7402,640,29761,8426,640,9673,640,11175,640,12806,640,14388,640,15731,640,16657,640,17104,653,112,34931,18320,36194,18320,38352,18328,5264,36849,19040,38880,19048,5264,20247,5264,22022,5264,24564,5264,27683,5264,30577,5264,32224,5274,736,37121,19368,5584,20567,5584,22341,5584,24884,5584,28002,5584,30849,5595,736,21030,6048,22805,6048,25347,6048,28434,6048,31152,6058,736,23428,6672,25939,6672,28913,6672,31424,6682,736,26610,7488,29393,7498,736,29824,8522,736,9768,736,11271,736,12901,736,14484,736,15826,736,16737,749,112,37200,19496,5712,20694,5712,22469,5712,25011,5712,28130,5712,30928,5722,864,21158,6176,22932,6176,25475,6176,28545,6176,31216,6186,864,23556,6800,26066,6800,29009,6810,864,26738,7616,29472,7626,864,29888,8649,864,9896,864,11398,864,13029,864,14611,864,15954,864,16816,877,112,21301,6320,23076,6320,25618,6320,28641,6330,1008,23683,6944,26194,6944,29088,6954,1008,26849,7760,29536,7769,1008,8793,1008,10039,1008,11542,1008,13172,1008,14755,1008,16065,1008,16880,1020,112,23859,7120,26321,7120,29168,7129,1184,26961,7946,1184,8968,1184,10215,1184,11717,1184,13348,1184,14914,1184,16177,1197,112,27056,8137,1376,9160,1376,10406,1376,11909,1376,13539,1376,15058,1376,16272,1388,112,9367,1584,10614,1584,12116,1584,13715,1584,15185,1584,16352,1596,112,10853,1824,12340,1824,13890,1824,15313,1836,112,12547,2080,14050,2080,15424,2092,112,14193,2352,15520,2363,112,2651,112,2953,112,3288,112,3638,112,3941,112,4195,112,4402,112,4560,127,0]
  | 10 => [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,1,43201,41536,43248,41542,32688,41922,41968,41488,41520,32688,42196,32688,42770,32688,43105,32696,17152,41989,32752,42243,32752,42818,32752,43152,32760,17152,42387,33200,42945,33200,43184,33207,17152,41344,41456,33784,17152,35062,17152,37237,17152,39555,17152,40754,17152,41104,17162,4672,42036,32800,41152,41216,41376,41504,32800,41280,41424,32800,41472,32807,17200,41184,41248,41408,33248,41296,41440,33256,17200,41360,33831,17200,35110,17200,37284,17200,39603,17200,40801,17200,41136,17209,4672,42530,33408,41328,33415,17360,43088,33991,17360,35269,17360,37444,17360,39762,17360,40929,17370,4672,34358,17728,35621,17728,37811,17728,40066,17728,41040,17737,4672,36260,18448,38387,18448,40385,18448,41088,18457,4672,39042,19648,40593,19657,4672,40704,21433,4672,23975,4672,27094,4672,29988,4672,31731,4672,32465,4672,32672,4683,512,42084,32848,41168,41232,41392,32848,42928,42880,32856,17248,42450,33296,41312,33303,17248,43072,33879,17248,35157,17248,37332,17248,39650,17248,40849,17258,4720,41200,41264,33456,43024,33463,17408,34038,17408,35317,17408,37491,17408,39810,17408,40976,17417,4720,34406,17776,35668,17776,37859,17776,40113,17776,41072,17785,4720,36308,18496,38434,18496,40433,18505,4720,39090,19696,40640,19705,4720,40736,21480,4720,24023,4720,27141,4720,30036,4720,31778,4720,32513,4732,512,42657,33575,17520,34150,17520,35428,17520,37603,17520,39921,17520,41024,17529,4832,34501,17888,35764,17888,37970,17888,40209,17897,4832,36419,18608,38546,18608,40512,18617,4832,39201,19808,40688,19816,4832,21592,4832,24134,4832,27253,4832,30147,4832,31890,4832,32592,4843,512,34709,18096,35971,18096,38162,18096,40320,18105,5040,36627,18816,38721,18816,40576,18824,5040,39345,20025,5040,21799,5040,24342,5040,27460,5040,30355,5040,32065,5040,32656,5051,512,36914,19136,38897,19145,5360,39472,20344,5360,22119,5360,24661,5360,27780,5360,30642,5360,32241,5371,512,39536,20808,5824,22582,5824,25125,5824,28211,5824,30962,5824,32384,5835,512,23206,6448,25716,6448,28691,6448,31265,6448,32448,6458,512,26388,7264,29186,7264,31505,7275,512,29634,8288,31648,8298,512,31712,9546,512,11048,512,12679,512,14261,512,15604,512,16530,512,17009,526,128,43217,41558,32704,41941,32704,42211,32704,42786,32704,43120,32712,17168,42004,32768,42259,32768,42833,32768,43168,32775,17168,42402,33216,41792,41904,33224,17168,41824,33799,17168,35078,17168,37252,17168,39571,17168,40769,17168,41120,17177,4688,42052,32816,41616,41696,41856,32816,41776,41888,32824,17216,42434,33264,41808,33271,17216,43056,33847,17216,35125,17216,37300,17216,39618,17216,40817,17226,4688,41664,41744,33424,43008,33431,17376,34006,17376,35285,17376,37459,17376,39778,17376,40944,17385,4688,34374,17744,35636,17744,37827,17744,40081,17744,41056,17753,4688,36276,18464,38402,18464,40401,18473,4688,39058,19664,40608,19673,4688,40720,21448,4688,23991,4688,27109,4688,30004,4688,31746,4688,32481,4700,528,42099,32864,42290,32864,42896,32871,17264,41648,41728,33312,42976,33319,17264,33894,17264,35173,17264,37347,17264,39666,17264,40864,17273,4736,42561,33479,17424,34054,17424,35332,17424,37507,17424,39825,17424,40992,17433,4736,34421,17792,35684,17792,37874,17792,40129,17801,4736,36323,18512,38450,18512,40448,18521,4736,39105,19712,40656,19720,4736,21496,4736,24038,4736,27157,4736,30051,4736,31794,4736,32528,4747,528,42672,33591,17536,34165,17536,35444,17536,37618,17536,39937,17545,4848,34517,17904,35779,17904,37986,17904,40224,17913,4848,36435,18624,38561,18624,40528,18632,4848,39217,19833,4848,21607,4848,24150,4848,27268,4848,30163,4848,31905,4848,32608,4859,528,34724,18112,35987,18112,38177,18112,40336,18120,5056,36642,18832,38737,18841,5056,39360,20040,5056,21815,5056,24357,5056,27476,5056,30370,5056,32081,5067,528,36930,19152,38912,19160,5376,39488,20360,5376,22134,5376,24677,5376,27795,5376,30658,5376,32256,5387,528,20823,5840,22598,5840,25140,5840,28227,5840,30977,5840,32400,5850,528,23221,6464,25732,6464,28706,6464,31281,6475,528,26403,7280,29202,7280,31520,7290,528,29649,8304,31664,8314,528,9561,528,11064,528,12694,528,14277,528,15619,528,16546,528,17024,541,128,42147,32912,42337,32912,42864,32919,17312,42497,33367,17312,33942,17312,35220,17312,37395,17312,39713,17312,40912,17321,4784,42608,33527,17472,34101,17472,35380,17472,37554,17472,39873,17481,4784,34469,17840,35731,17840,37922,17840,40176,17849,4784,36371,18560,38497,18560,40496,18568,4784,39153,19769,4784,21543,4784,24086,4784,27204,4784,30099,4784,31841,4784,32576,4795,576,42720,33638,17584,34213,17584,35491,17584,37666,17584,39984,17593,4896,34564,17952,35827,17952,38033,17952,40272,17960,4896,36482,18672,38609,18681,4896,39264,19880,4896,21655,4896,24197,4896,27316,4896,30210,4896,31953,4907,576,34772,18160,36034,18160,38225,18169,5104,36690,18880,38784,18888,5104,39408,20088,5104,21862,5104,24405,5104,27523,5104,30418,5104,32128,5115,576,36977,19200,38960,19208,5424,20407,5424,22182,5424,24724,5424,27843,5424,30705,5424,32304,5434,576,20871,5888,22645,5888,25188,5888,28274,5888,31025,5899,576,23269,6512,25779,6512,28754,6512,31328,6522,576,26451,7328,29249,7328,31568,7338,576,29697,8362,576,9609,576,11111,576,12742,576,14324,576,15667,576,16593,576,17072,589,128,33718,17664,34292,17664,35555,17664,37745,17664,40048,17672,4976,34644,18032,35906,18032,38113,18041,4976,36562,18752,38688,18760,4976,39328,19960,4976,21734,4976,24277,4976,27395,4976,30290,4976,32032,4987,656,34851,18240,36114,18240,38304,18248,5184,36769,18960,38848,18968,5184,20167,5184,21942,5184,24484,5184,27603,5184,30497,5184,32192,5194,656,37057,19288,5504,20487,5504,22261,5504,24804,5504,27922,5504,30785,5515,656,20950,5968,22725,5968,25267,5968,28354,5968,31104,5978,656,23348,6592,25859,6592,28833,6592,31392,6602,656,26530,7408,29329,7418,656,29776,8442,656,9688,656,11191,656,12821,656,14404,656,15746,656,16673,669,128,34947,18336,36209,18336,38368,18344,5280,36865,19064,5280,20263,5280,22037,5280,24580,5280,27698,5280,30593,5291,752,37136,19384,5600,20582,5600,22357,5600,24899,5600,28018,5600,30864,5610,752,21046,6064,22820,6064,25363,6064,28449,6064,31168,6074,752,23444,6688,25954,6688,28929,6698,752,26626,7504,29408,7514,752,29840,8537,752,9784,752,11286,752,12917,752,14499,752,15842,752,16752,765,128,37216,19511,5728,20710,5728,22484,5728,25027,5728,28145,5728,30944,5738,880,21173,6192,22948,6192,25490,6192,28561,6202,880,23571,6816,26082,6816,29024,6826,880,26753,7632,29488,7641,880,8665,880,9911,880,11414,880,13044,880,14627,880,15969,880,16832,892,128,21317,6336,23091,6336,25634,6336,28656,6346,1024,23699,6960,26209,6960,29104,6969,1024,26865,7786,1024,8808,1024,10055,1024,11557,1024,13188,1024,14770,1024,16081,1037,128,23874,7136,26337,7146,1200,26976,7961,1200,8984,1200,10230,1200,11733,1200,13363,1200,14930,1200,16192,1212,128,27072,8153,1392,9175,1392,10422,1392,11924,1392,13555,1392,15073,1392,16288,1404,128,9383,1600,10629,1600,12132,1600,13730,1600,15201,1612,128,10869,1840,12355,1840,13906,1840,15328,1852,128,12563,2096,14065,2096,15440,2107,128,14209,2380,128,2666,128,2969,128,3303,128,3654,128,3956,128,4211,128,4417,128,4576,143,0]
  | 11 => [43232,41574,32720,41956,32720,42227,32720,42801,32720,43136,32727,17184,42020,32784,41600,41680,41840,32784,41760,41872,32792,17184,42418,33232,41792,33239,17184,43040,33815,17184,35093,17184,37268,17184,39586,17184,40785,17194,4704,42067,32832,42274,32832,41776,32839,17232,41632,41712,33280,42960,33287,17232,33862,17232,35141,17232,37315,17232,39634,17232,40832,17241,4704,42545,33447,17392,34022,17392,35300,17392,37475,17392,39793,17392,40960,17401,4704,34389,17760,35652,17760,37842,17760,40097,17769,4704,36291,18480,38418,18480,40416,18489,4704,39073,19680,40624,19688,4704,21464,4704,24006,4704,27125,4704,30019,4704,31762,4704,32496,4715,544,42115,32880,42305,32880,42848,32887,17280,42465,33335,17280,33910,17280,35188,17280,37363,17280,39681,17280,40880,17289,4752,42576,33495,17440,34069,17440,35348,17440,37522,17440,39841,17449,4752,34437,17808,35699,17808,37890,17808,40144,17817,4752,36339,18528,38465,18528,40464,18536,4752,39121,19737,4752,21511,4752,24054,4752,27172,4752,30067,4752,31809,4752,32544,4763,544,42688,33606,17552,34181,17552,35459,17552,37634,17552,39952,17561,4864,34532,17920,35795,17920,38001,17920,40240,17928,4864,36450,18640,38577,18649,4864,39232,19848,4864,21623,4864,24165,4864,27284,4864,30178,4864,31921,4875,544,34740,18128,36002,18128,38193,18137,5072,36658,18848,38752,18856,5072,39376,20056,5072,21830,5072,24373,5072,27491,5072,30386,5072,32096,5083,544,36945,19168,38928,19176,5392,20375,5392,22150,5392,24692,5392,27811,5392,30673,5392,32272,5402,544,20839,5856,22613,5856,25156,5856,28242,5856,30993,5867,544,23237,6480,25747,6480,28722,6480,31296,6490,544,26419,7296,29217,7296,31536,7306,544,29665,8330,544,9577,544,11079,544,12710,544,14292,544,15635,544,16561,544,17040,557,144,42162,32928,42353,32935,17328,42512,33383,17328,33957,17328,35236,17328,37410,17328,39729,17337,4800,42624,33542,17488,34117,17488,35395,17488,37570,17488,39888,17497,4800,34484,17856,35747,17856,37937,17856,40192,17864,4800,36386,18576,38513,18585,4800,39168,19784,4800,21559,4800,24101,4800,27220,4800,30114,4800,31857,4811,592,33654,17600,34228,17600,35507,17600,37681,17600,40000,17608,4912,34580,17968,35842,17968,38049,17977,4912,36498,18688,38624,18696,4912,39280,19896,4912,21670,4912,24213,4912,27331,4912,30226,4912,31968,4923,592,34787,18176,36050,18176,38240,18184,5120,36705,18896,38800,18904,5120,20103,5120,21878,5120,24420,5120,27539,5120,30433,5120,32144,5130,592,36993,19224,5440,20423,5440,22197,5440,24740,5440,27858,5440,30721,5451,592,20886,5904,22661,5904,25203,5904,28290,5904,31040,5914,592,23284,6528,25795,6528,28769,6528,31344,6538,592,26466,7344,29265,7354,592,29712,8378,592,9624,592,11127,592,12757,592,14340,592,15682,592,16609,605,144,33733,17680,34308,17680,35570,17680,37761,17689,4992,34659,18048,35922,18048,38128,18056,4992,36577,18768,38704,18776,4992,19975,4992,21750,4992,24292,4992,27411,4992,30305,4992,32048,5002,672,34867,18256,36129,18256,38320,18264,5200,36785,18984,5200,20183,5200,21957,5200,24500,5200,27618,5200,30513,5211,672,37072,19304,5520,20502,5520,22277,5520,24819,5520,27938,5520,30800,5530,672,20966,5984,22740,5984,25283,5984,28369,5984,31120,5994,672,23364,6608,25874,6608,28849,6618,672,26546,7424,29344,7434,672,29792,8457,672,9704,672,11206,672,12837,672,14419,672,15762,672,16688,685,144,34962,18352,36225,18360,5296,36880,19080,5296,20278,5296,22053,5296,24595,5296,27714,5296,30608,5306,768,37152,19399,5616,20598,5616,22372,5616,24915,5616,28033,5616,30880,5626,768,21061,6080,22836,6080,25378,6080,28465,6090,768,23459,6704,25970,6704,28944,6714,768,26641,7520,29424,7529,768,8553,768,9799,768,11302,768,12932,768,14515,768,15857,768,16768,780,144,19527,5744,20725,5744,22500,5744,25042,5744,28161,5754,896,21189,6208,22963,6208,25506,6208,28576,6218,896,23587,6832,26097,6832,29040,6841,896,26769,7658,896,8680,896,9927,896,11429,896,13060,896,14642,896,15985,909,144,21332,6352,23107,6352,25649,6352,28672,6361,1040,23714,6976,26225,6986,1040,26880,7801,1040,8824,1040,10070,1040,11573,1040,13203,1040,14786,1040,16096,1052,144,23890,7152,26352,7161,1216,26992,7977,1216,8999,1216,10246,1216,11748,1216,13379,1216,14945,1216,16208,1228,144,8168,1408,9191,1408,10437,1408,11940,1408,13570,1408,15089,1420,144,9398,1616,10645,1616,12147,1616,13746,1616,15216,1628,144,10884,1856,12371,1856,13921,1856,15344,1867,144,12578,2112,14081,2124,144,14224,2395,144,2682,144,2984,144,3319,144,3669,144,3972,144,4226,144,4433,159,0]
  | 12 => [42178,32944,42368,32951,17344,42640,33398,17344,33973,17344,35251,17344,37426,17344,39744,17353,4816,33558,17504,34132,17504,35411,17504,37585,17504,39904,17512,4816,32960,33024,33088,33136,33184,17872,33056,33120,33168,17872,37953,17881,4816,36402,18592,38528,18600,4816,39184,19800,4816,21574,4816,24117,4816,27235,4816,30130,4816,31872,4827,608,33669,17616,34244,17616,33040,33104,33152,17616,37697,17625,4928,34595,17984,35858,17984,38064,17992,4928,36513,18704,38640,18712,4928,19911,4928,21686,4928,24228,4928,27347,4928,30241,4928,31984,4938,608,34803,18192,36065,18192,38256,18200,5136,36721,18920,5136,20119,5136,21893,5136,24436,5136,27554,5136,30449,5147,608,37008,19240,5456,20438,5456,22213,5456,24755,5456,27874,5456,30736,5466,608,20902,5920,22676,5920,25219,5920,28305,5920,31056,5930,608,23300,6544,25810,6544,28785,6554,608,26482,7360,29280,7370,608,29728,8393,608,9640,608,11142,608,12773,608,14355,608,15698,608,16624,621,160,33749,17696,34323,17696,35586,17696,37776,17704,5008,34675,18064,35937,18064,38144,18072,5008,36593,18792,5008,19991,5008,21765,5008,24308,5008,27426,5008,30321,5019,688,34882,18272,36145,18280,5216,36800,19000,5216,20198,5216,21973,5216,24515,5216,27634,5216,30528,5226,688,37088,19319,5536,20518,5536,22292,5536,24835,5536,27953,5536,30816,5546,688,20981,6000,22756,6000,25298,6000,28385,6010,688,23379,6624,25890,6624,28864,6634,688,26561,7440,29360,7449,688,8473,688,9719,688,11222,688,12852,688,14435,688,15777,688,16704,700,160,34978,18368,36240,18376,5312,36896,19095,5312,20294,5312,22068,5312,24611,5312,27729,5312,30624,5322,784,19415,5632,20613,5632,22388,5632,24930,5632,28049,5642,784,21077,6096,22851,6096,25394,6096,28480,6106,784,23475,6720,25985,6720,28960,6729,784,26657,7546,784,8568,784,9815,784,11317,784,12948,784,14530,784,15873,797,160,19542,5760,20741,5760,22515,5760,25058,5760,28176,5770,912,21204,6224,22979,6224,25521,6224,28592,6233,912,23602,6848,26113,6858,912,26784,7673,912,8696,912,9942,912,11445,912,13075,912,14658,912,16000,924,160,21348,6368,23122,6368,25665,6378,1056,23730,6992,26240,7001,1056,26896,7817,1056,8839,1056,10086,1056,11588,1056,13219,1056,14801,1056,16112,1068,160,23905,7168,26368,7177,1232,7992,1232,9015,1232,10261,1232,11764,1232,13394,1232,14961,1244,160,8184,1424,9206,1424,10453,1424,11955,1424,13586,1424,15104,1436,160,9414,1632,10660,1632,12163,1632,13761,1632,15232,1643,160,10900,1872,12386,1872,13937,1884,160,12594,2128,14096,2139,160,14240,2411,160,2697,160,3000,160,3334,160,3685,160,3987,160,4242,160,4448,175,0]
  | 13 => [33764,17712,34339,17712,35601,17712,37792,17720,5024,34690,18080,35953,18088,5024,36608,18808,5024,20006,5024,21781,5024,24323,5024,27442,5024,30336,5034,704,34898,18288,36160,18296,5232,36816,19015,5232,20214,5232,21988,5232,24531,5232,27649,5232,30544,5242,704,19335,5552,20533,5552,22308,5552,24850,5552,27969,5562,704,20997,6016,22771,6016,25314,6016,28400,6026,704,23395,6640,25905,6640,28880,6649,704,26577,7466,704,8488,704,9735,704,11237,704,12868,704,14450,704,15793,717,176,35008,35040,18384,35024,18391,5328,19111,5328,20309,5328,22084,5328,24626,5328,27745,5338,800,19430,5648,20629,5648,22403,5648,24946,5648,28064,5658,800,21092,6112,22867,6112,25409,6112,28496,6121,800,23490,6736,26001,6746,800,26672,7561,800,8584,800,9830,800,11333,800,12963,800,14546,800,15888,812,176,19558,5776,20756,5776,22531,5776,25073,5776,28192,5785,928,21220,6240,22994,6240,25537,6250,928,23618,6864,26128,6873,928,26800,7689,928,8711,928,9958,928,11460,928,13091,928,14673,928,16016,940,176,21363,6384,23138,6384,25680,6393,1072,23745,7008,26256,7017,1072,7832,1072,8855,1072,10101,1072,11604,1072,13234,1072,14817,1084,176,23921,7193,1248,8008,1248,9030,1248,10277,1248,11779,1248,13410,1248,14976,1260,176,8199,1440,9222,1440,10468,1440,11971,1440,13601,1440,15120,1451,176,9429,1648,10676,1648,12178,1648,13777,1660,176,10915,1888,12402,1888,13952,1899,176,12609,2144,14112,2155,176,2426,176,2713,176,3015,176,3350,176,3700,176,4003,176,4257,176,4464,190,0]
  | 14 => [34992,35024,18408,5344,19126,5344,20325,5344,22099,5344,24642,5344,27760,5354,816,19446,5664,20644,5664,22419,5664,24961,5664,28080,5673,816,21108,6128,22882,6128,25425,6138,816,23506,6752,26016,6761,816,26688,7577,816,8599,816,9846,816,11348,816,12979,816,14561,816,15904,828,192,19573,5792,20772,5792,22546,5792,25089,5802,944,21235,6256,23010,6256,25552,6265,944,23633,6880,26144,6889,944,7704,944,8727,944,9973,944,11476,944,13106,944,14689,956,192,21379,6400,23153,6400,25696,6409,1088,23761,7033,1088,7848,1088,8870,1088,10117,1088,11619,1088,13250,1088,14832,1100,192,23936,7209,1264,8023,1264,9046,1264,10292,1264,11795,1264,13425,1264,14992,1275,192,8215,1456,9237,1456,10484,1456,11986,1456,13617,1468,192,9445,1664,10691,1664,12194,1664,13792,1675,192,10931,1904,12417,1904,13968,1915,192,12625,2171,192,2442,192,2728,192,3031,192,3365,192,3716,192,4018,192,4273,207,0]
  | 15 => [19588,19632,5808,20787,5808,22562,5808,25104,5817,960,21251,6272,23025,6272,25568,6281,960,19600,19616,6905,960,7720,960,8742,960,9989,960,11491,960,13122,960,14704,972,208,21394,6416,23169,6425,1104,23776,7049,1104,7863,1104,8886,1104,10132,1104,11635,1104,13265,1104,14848,1115,208,23952,7224,1280,8039,1280,9061,1280,10308,1280,11810,1280,13441,1292,208,8230,1472,9253,1472,10499,1472,12002,1472,13632,1483,208,9460,1680,10707,1680,12209,1680,13808,1691,208,10946,1920,12433,1931,208,12640,2187,208,2457,208,2744,208,3046,208,3381,208,3731,208,4034,208,4288,222,0]
  | 16 => [21410,6432,23184,6441,1120,23792,7064,1120,7879,1120,8901,1120,10148,1120,11650,1120,13281,1132,224,7240,1296,8054,1296,9077,1296,10323,1296,11826,1296,13456,1307,224,8246,1488,9268,1488,10515,1488,12017,1488,13648,1499,224,9476,1696,10722,1696,12225,1707,224,10962,1936,12448,1947,224,12656,2202,224,2473,224,2759,224,3062,224,3396,224,3747,224,4049,224,4304,238,0]
  | 17 => [7255,1312,8070,1312,9092,1312,10339,1312,11841,1312,13472,1323,240,8261,1504,9284,1504,10530,1504,12033,1515,240,9491,1712,10738,1712,12240,1723,240,10977,1952,12464,1962,240,2218,240,2488,240,2775,240,3077,240,3412,240,3762,240,4065,254,0]
  | 18 => [8277,1520,9299,1520,10546,1520,12048,1531,256,9507,1728,10753,1728,12256,1738,256,10993,1979,256,2233,256,2504,256,2790,256,3093,256,3427,256,3778,256,4080,270,0]
  | 19 => [9522,1744,10769,1755,272,11008,1994,272,2249,272,2519,272,2806,272,3108,272,3443,272,3793,272,4096,285,0]
  | 20 => [11024,2010,288,2264,288,2535,288,2821,288,3124,288,3458,288,3809,302,0]
  | 21 => [2280,304,2550,304,2837,304,3139,304,3474,304,3824,317,0]
  | 22 => [2566,320,2852,320,3155,320,3489,320,3840,333,0]
  | 23 => [2868,336,3170,336,3505,349,0]
  | 24 => [3186,352,3520,365,0]
  | 25 => [3536,380,0]
  | 26 => [395,0]
  | 27 => [409,0]
  | 28 => [424,0]
  | 29 => [438,0]
  | 30 => [453,0]
  | 31 => [467,0]
  | 32 => [482,0]
  | 33 => [496,0]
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
  | 47 => [0]
  | 48 => [0]
  | 49 => [0]
  | 50 => [0]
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
  | 92 => []
  | 93 => []
  | 94 => []
  | 95 => []
  | 96 => []
  | 97 => []
  | 98 => []
  | 99 => []
  | 100 => [0]
  | _ => []

def origins (b : ℕ) : List ℕ :=
  (originRuns b).flatMap (fun z => List.replicate (z%16+1) (z/16))


end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
def gateBlock (b : ℕ) : Bool :=
  let size := if b < 64 then 1 else 8
  let start := if b < 64 then 1*b else 64+8*(b-64)
  (List.range size).all (fun j=> if start+j < gateCount then gateOK gateData coeffId (start+j) else true)


end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock5 : gateBlock 5=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock6 : gateBlock 6=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock7 : gateBlock 7=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock8 : gateBlock 8=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock9 : gateBlock 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock10 : gateBlock 10=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock11 : gateBlock 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock12 : gateBlock 12=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock64 : gateBlock 64=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock65 : gateBlock 65=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock66 : gateBlock 66=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock67 : gateBlock 67=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock94 : gateBlock 94=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock95 : gateBlock 95=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock96 : gateBlock 96=true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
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

private theorem gateBlocks_258_270 (b : ℕ) (low : 258 ≤ b) (high : b < 270) : gateBlock b=true := by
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

private theorem gateBlocks_246_270 (b : ℕ) (low : 246 ≤ b) (high : b < 270) : gateBlock b=true := by
  by_cases bound : b < 258
  · exact gateBlocks_246_258 b low bound
  · exact gateBlocks_258_270 b (by omega) high

private theorem gateBlocks_270_282 (b : ℕ) (low : 270 ≤ b) (high : b < 282) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock270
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

private theorem gateBlocks_282_295 (b : ℕ) (low : 282 ≤ b) (high : b < 295) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock282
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

private theorem gateBlocks_270_295 (b : ℕ) (low : 270 ≤ b) (high : b < 295) : gateBlock b=true := by
  by_cases bound : b < 282
  · exact gateBlocks_270_282 b low bound
  · exact gateBlocks_282_295 b (by omega) high

private theorem gateBlocks_246_295 (b : ℕ) (low : 246 ≤ b) (high : b < 295) : gateBlock b=true := by
  by_cases bound : b < 270
  · exact gateBlocks_246_270 b low bound
  · exact gateBlocks_270_295 b (by omega) high

private theorem gateBlocks_197_295 (b : ℕ) (low : 197 ≤ b) (high : b < 295) : gateBlock b=true := by
  by_cases bound : b < 246
  · exact gateBlocks_197_246 b low bound
  · exact gateBlocks_246_295 b (by omega) high

private theorem gateBlocks_295_307 (b : ℕ) (low : 295 ≤ b) (high : b < 307) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock295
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

private theorem gateBlocks_307_319 (b : ℕ) (low : 307 ≤ b) (high : b < 319) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock307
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

private theorem gateBlocks_295_319 (b : ℕ) (low : 295 ≤ b) (high : b < 319) : gateBlock b=true := by
  by_cases bound : b < 307
  · exact gateBlocks_295_307 b low bound
  · exact gateBlocks_307_319 b (by omega) high

private theorem gateBlocks_319_331 (b : ℕ) (low : 319 ≤ b) (high : b < 331) : gateBlock b=true := by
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
  · exact gateBlock330

private theorem gateBlocks_331_344 (b : ℕ) (low : 331 ≤ b) (high : b < 344) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock331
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

private theorem gateBlocks_319_344 (b : ℕ) (low : 319 ≤ b) (high : b < 344) : gateBlock b=true := by
  by_cases bound : b < 331
  · exact gateBlocks_319_331 b low bound
  · exact gateBlocks_331_344 b (by omega) high

private theorem gateBlocks_295_344 (b : ℕ) (low : 295 ≤ b) (high : b < 344) : gateBlock b=true := by
  by_cases bound : b < 319
  · exact gateBlocks_295_319 b low bound
  · exact gateBlocks_319_344 b (by omega) high

private theorem gateBlocks_344_356 (b : ℕ) (low : 344 ≤ b) (high : b < 356) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock344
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

private theorem gateBlocks_356_369 (b : ℕ) (low : 356 ≤ b) (high : b < 369) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock356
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

private theorem gateBlocks_344_369 (b : ℕ) (low : 344 ≤ b) (high : b < 369) : gateBlock b=true := by
  by_cases bound : b < 356
  · exact gateBlocks_344_356 b low bound
  · exact gateBlocks_356_369 b (by omega) high

private theorem gateBlocks_369_381 (b : ℕ) (low : 369 ≤ b) (high : b < 381) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock369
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

private theorem gateBlocks_381_394 (b : ℕ) (low : 381 ≤ b) (high : b < 394) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock381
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

private theorem gateBlocks_369_394 (b : ℕ) (low : 369 ≤ b) (high : b < 394) : gateBlock b=true := by
  by_cases bound : b < 381
  · exact gateBlocks_369_381 b low bound
  · exact gateBlocks_381_394 b (by omega) high

private theorem gateBlocks_344_394 (b : ℕ) (low : 344 ≤ b) (high : b < 394) : gateBlock b=true := by
  by_cases bound : b < 369
  · exact gateBlocks_344_369 b low bound
  · exact gateBlocks_369_394 b (by omega) high

private theorem gateBlocks_295_394 (b : ℕ) (low : 295 ≤ b) (high : b < 394) : gateBlock b=true := by
  by_cases bound : b < 344
  · exact gateBlocks_295_344 b low bound
  · exact gateBlocks_344_394 b (by omega) high

private theorem gateBlocks_197_394 (b : ℕ) (low : 197 ≤ b) (high : b < 394) : gateBlock b=true := by
  by_cases bound : b < 295
  · exact gateBlocks_197_295 b low bound
  · exact gateBlocks_295_394 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 394) : gateBlock b=true := by
  by_cases bound : b < 197
  · exact gateBlocks_0_197 b low bound
  · exact gateBlocks_197_394 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 2704 := hi
  by_cases early : i < 64
  · have group := gateBlocks (i/1) (Nat.zero_le _) (by omega)
    simp only [gateBlock, if_pos (show i/1 < 64 by omega)] at group
    have bit := List.all_eq_true.mp group (i%1) (List.mem_range.mpr (by omega))
    rw [show 1*(i/1)+i%1=i by omega,if_pos hi] at bit
    exact bit
  have group := gateBlocks (64+(i-64)/8) (Nat.zero_le _) (by omega)
  simp only [gateBlock, if_neg (show ¬64+(i-64)/8 < 64 by omega)] at group
  have bit := List.all_eq_true.mp group ((i-64)%8) (List.mem_range.mpr (by omega))
  rw [show 64+8*(64+(i-64)/8-64)+(i-64)%8=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 100 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 50 2 0 100

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 100 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 100 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=100) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 100 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 50 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
open ToroidalSide100Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 100)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=100 ∧ b*a/100 < width (gateData id).cap 0 0)
  | [],_ => false

def nextFirst : List ℕ → List ℕ
  | a::b::xs =>
    match xs.reverse with
    | [] => [a,b]
    | c::cs => a::c::b::cs
  | xs => xs

theorem nextFirst_perm (s : List ℕ) : (nextFirst s).Perm s := by
  rcases s with _|⟨a,_|⟨b,xs⟩⟩
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  have p := ((List.reverse_perm xs).cons b).cons a
  cases eq : xs.reverse with
  | nil => rw [eq] at p; simpa only [nextFirst,eq] using p
  | cons c cs =>
    rw [eq] at p
    simp only [nextFirst,eq]
    exact ((List.Perm.swap b c cs).cons a).trans p

def firstFifth : List ℕ → List ℕ
  | a::b::c::d::e::xs => e::b::c::d::a::xs
  | xs => xs

theorem firstFifth_perm (s : List ℕ) : (firstFifth s).Perm s := by
  rcases s with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,xs⟩⟩⟩⟩⟩
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  have cycle (x : ℕ) : (x::b::c::d::xs).Perm (b::c::d::x::xs) :=
    (List.Perm.swap b x (c::d::xs)).trans
      (((List.Perm.swap c x (d::xs)).cons b).trans (((List.Perm.swap d x xs).cons c).cons b))
  exact ((cycle a).symm.cons e).trans
    ((List.Perm.swap a e (b::c::d::xs)).trans ((cycle e).cons a))

def rotateFive : List ℕ → List ℕ
  | a::b::c::d::e::xs => c::d::e::a::b::xs
  | xs => xs

theorem rotateFive_perm (s : List ℕ) : (rotateFive s).Perm s := by
  rcases s with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,xs⟩⟩⟩⟩⟩
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  have cycle (x : ℕ) (t : List ℕ) : (x::c::d::e::t).Perm (c::d::e::x::t) :=
    (List.Perm.swap c x (d::e::t)).trans
      (((List.Perm.swap d x (e::t)).cons c).trans (((List.Perm.swap e x t).cons d).cons c))
  exact (((cycle b xs).cons a).trans (cycle a (b::xs))).symm

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  if 3 ≤ s.count 10 then true else
    canStart s.reverse id || (canStart (nextFirst s) id || (canStart (firstFifth s.reverse) id ||
      canStart (rotateFive s.reverse) id))

def cover : List (List ℕ)→List ℕ→Bool
  | [],ids => ids.isEmpty
  | _::_,[] => false
  | s::ss,id::ids => rootOK s id && cover ss ids

theorem cover_mem (ss : List (List ℕ)) (ids : List ℕ) (ok : cover ss ids=true)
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
  (enum 49 b b (100-b)).map (b::·)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first2 : cover (initial 2) (origins 2) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first3 : cover (initial 3) (origins 3) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first4 : cover (initial 4) (origins 4) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first5 : cover (initial 5) (origins 5) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first6 : cover (initial 6) (origins 6) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first7 : cover (initial 7) (origins 7) = true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
open ToroidalSide100Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first8 : cover (initial 8) (origins 8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first9 : cover (initial 9) (origins 9) = true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
open ToroidalSide100Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first10Left : cover ((initial 10).take 2400) ((origins 10).take 2400) = true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
open ToroidalSide100Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first10Right : cover ((initial 10).drop 2400) ((origins 10).drop 2400) = true := by decide +kernel

theorem cover_append (xs ys : List (List ℕ)) (is js : List ℕ)
    (a : cover xs is = true) (b : cover ys js = true) : cover (xs ++ ys) (is ++ js) = true := by
  induction xs generalizing is with
  | nil =>
    cases is with
    | nil => exact b
    | cons i is => simp [cover] at a
  | cons x xs ih =>
    cases is with
    | nil => simp [cover] at a
    | cons i is =>
      obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp a
      exact Bool.and_eq_true_iff.mpr ⟨hx,ih is ht⟩

theorem first10 : cover (initial 10) (origins 10) = true := by
  have h := cover_append _ _ _ _ first10Left first10Right
  rw [List.take_append_drop, List.take_append_drop] at h
  exact h

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
open ToroidalSide100Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first11 : cover (initial 11) (origins 11) = true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
open ToroidalSide100Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first12 : cover (initial 12) (origins 12) = true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
open ToroidalSide100Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first13 : cover (initial 13) (origins 13) = true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
open ToroidalSide100Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first14 : cover (initial 14) (origins 14) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first15 : cover (initial 15) (origins 15) = true := by decide +kernel

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
open ToroidalSide100Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first16 : cover (initial 16) (origins 16) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first17 : cover (initial 17) (origins 17) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first18 : cover (initial 18) (origins 18) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first19 : cover (initial 19) (origins 19) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first20 : cover (initial 20) (origins 20) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first21 : cover (initial 21) (origins 21) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first22 : cover (initial 22) (origins 22) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first23 : cover (initial 23) (origins 23) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first24 : cover (initial 24) (origins 24) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first25 : cover (initial 25) (origins 25) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first26 : cover (initial 26) (origins 26) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first27 : cover (initial 27) (origins 27) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first28 : cover (initial 28) (origins 28) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first29 : cover (initial 29) (origins 29) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first30 : cover (initial 30) (origins 30) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first31 : cover (initial 31) (origins 31) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first32 : cover (initial 32) (origins 32) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first33 : cover (initial 33) (origins 33) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first34 : cover (initial 34) (origins 34) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first35 : cover (initial 35) (origins 35) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first36 : cover (initial 36) (origins 36) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first37 : cover (initial 37) (origins 37) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first38 : cover (initial 38) (origins 38) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first39 : cover (initial 39) (origins 39) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first40 : cover (initial 40) (origins 40) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first41 : cover (initial 41) (origins 41) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first42 : cover (initial 42) (origins 42) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first43 : cover (initial 43) (origins 43) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first44 : cover (initial 44) (origins 44) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first45 : cover (initial 45) (origins 45) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first46 : cover (initial 46) (origins 46) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first47 : cover (initial 47) (origins 47) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first48 : cover (initial 48) (origins 48) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first49 : cover (initial 49) (origins 49) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first50 : cover (initial 50) (origins 50) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first51 : cover (initial 51) (origins 51) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first52 : cover (initial 52) (origins 52) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first53 : cover (initial 53) (origins 53) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first54 : cover (initial 54) (origins 54) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first55 : cover (initial 55) (origins 55) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first56 : cover (initial 56) (origins 56) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first57 : cover (initial 57) (origins 57) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first58 : cover (initial 58) (origins 58) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first59 : cover (initial 59) (origins 59) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first60 : cover (initial 60) (origins 60) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first61 : cover (initial 61) (origins 61) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first62 : cover (initial 62) (origins 62) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first63 : cover (initial 63) (origins 63) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first64 : cover (initial 64) (origins 64) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first65 : cover (initial 65) (origins 65) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first66 : cover (initial 66) (origins 66) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first67 : cover (initial 67) (origins 67) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first68 : cover (initial 68) (origins 68) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first69 : cover (initial 69) (origins 69) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first70 : cover (initial 70) (origins 70) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first71 : cover (initial 71) (origins 71) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first72 : cover (initial 72) (origins 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first73 : cover (initial 73) (origins 73) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first74 : cover (initial 74) (origins 74) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first75 : cover (initial 75) (origins 75) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first76 : cover (initial 76) (origins 76) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first77 : cover (initial 77) (origins 77) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first78 : cover (initial 78) (origins 78) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first79 : cover (initial 79) (origins 79) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first80 : cover (initial 80) (origins 80) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first81 : cover (initial 81) (origins 81) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first82 : cover (initial 82) (origins 82) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first83 : cover (initial 83) (origins 83) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first84 : cover (initial 84) (origins 84) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first85 : cover (initial 85) (origins 85) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first86 : cover (initial 86) (origins 86) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first87 : cover (initial 87) (origins 87) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first88 : cover (initial 88) (origins 88) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first89 : cover (initial 89) (origins 89) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first90 : cover (initial 90) (origins 90) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first91 : cover (initial 91) (origins 91) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first92 : cover (initial 92) (origins 92) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first93 : cover (initial 93) (origins 93) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first94 : cover (initial 94) (origins 94) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first95 : cover (initial 95) (origins 95) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first96 : cover (initial 96) (origins 96) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first97 : cover (initial 97) (origins 97) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first98 : cover (initial 98) (origins 98) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first99 : cover (initial 99) (origins 99) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first100 : cover (initial 100) (origins 100) = true := by decide +kernel
private theorem byFirst_2_14 (b : ℕ) (low : 2 ≤ b) (high : b < 14) : cover (initial b) (origins b) = true := by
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
  · exact first13

private theorem byFirst_14_26 (b : ℕ) (low : 14 ≤ b) (high : b < 26) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first24
  · exact first25

private theorem byFirst_2_26 (b : ℕ) (low : 2 ≤ b) (high : b < 26) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 14
  · exact byFirst_2_14 b low bound
  · exact byFirst_14_26 b (by omega) high

private theorem byFirst_26_38 (b : ℕ) (low : 26 ≤ b) (high : b < 38) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first26
  · exact first27
  · exact first28
  · exact first29
  · exact first30
  · exact first31
  · exact first32
  · exact first33
  · exact first34
  · exact first35
  · exact first36
  · exact first37

private theorem byFirst_38_51 (b : ℕ) (low : 38 ≤ b) (high : b < 51) : cover (initial b) (origins b) = true := by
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
  · exact first47
  · exact first48
  · exact first49
  · exact first50

private theorem byFirst_26_51 (b : ℕ) (low : 26 ≤ b) (high : b < 51) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 38
  · exact byFirst_26_38 b low bound
  · exact byFirst_38_51 b (by omega) high

private theorem byFirst_2_51 (b : ℕ) (low : 2 ≤ b) (high : b < 51) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 26
  · exact byFirst_2_26 b low bound
  · exact byFirst_26_51 b (by omega) high

private theorem byFirst_51_63 (b : ℕ) (low : 51 ≤ b) (high : b < 63) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first51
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
  · exact first62

private theorem byFirst_63_76 (b : ℕ) (low : 63 ≤ b) (high : b < 76) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first63
  · exact first64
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
  · exact first75

private theorem byFirst_51_76 (b : ℕ) (low : 51 ≤ b) (high : b < 76) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 63
  · exact byFirst_51_63 b low bound
  · exact byFirst_63_76 b (by omega) high

private theorem byFirst_76_88 (b : ℕ) (low : 76 ≤ b) (high : b < 88) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first86
  · exact first87

private theorem byFirst_88_101 (b : ℕ) (low : 88 ≤ b) (high : b < 101) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first88
  · exact first89
  · exact first90
  · exact first91
  · exact first92
  · exact first93
  · exact first94
  · exact first95
  · exact first96
  · exact first97
  · exact first98
  · exact first99
  · exact first100

private theorem byFirst_76_101 (b : ℕ) (low : 76 ≤ b) (high : b < 101) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 88
  · exact byFirst_76_88 b low bound
  · exact byFirst_88_101 b (by omega) high

private theorem byFirst_51_101 (b : ℕ) (low : 51 ≤ b) (high : b < 101) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 76
  · exact byFirst_51_76 b low bound
  · exact byFirst_76_101 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 101) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 51
  · exact byFirst_2_51 b low bound
  · exact byFirst_51_101 b (by omega) high

private theorem launch (s : List ℕ) (mem : s∈profiles) : ∃id,rootOK s id=true := by
  unfold profiles at mem
  rw [enum, if_neg (by decide)] at mem
  obtain ⟨b,hb,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨less,ok⟩ := List.mem_filter.mp hb
  have lo : 2 ≤ b := (of_decide_eq_true ok).1
  exact cover_mem (initial b) (origins b) (byFirst b lo (List.mem_range.mp less)) s here

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) (ne : ¬ 3 ≤ s.count 10) :
    ∃w,w.Perm s ∧ Wins w [100,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  rw [rootOK, if_neg ne] at h
  have chosen : ∃w,w.Perm s ∧ canStart w id=true := by
    rcases Bool.or_eq_true_iff.mp h with deflt|alt
    · exact ⟨_,List.reverse_perm s,deflt⟩
    · rcases Bool.or_eq_true_iff.mp alt with nxt|other
      · exact ⟨_,nextFirst_perm s,nxt⟩
      · rcases Bool.or_eq_true_iff.mp other with fifth|rot
        · exact ⟨_,(firstFifth_perm s.reverse).trans (List.reverse_perm s),fifth⟩
        · exact ⟨_,(rotateFive_perm s.reverse).trans (List.reverse_perm s),rot⟩
  obtain ⟨w,ord,good⟩ := chosen
  refine ⟨_,ord,?_⟩
  clear h
  have h := good
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 100 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=100 ∧
      b*a/100 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide100Irreducible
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
namespace ToroidalSide100Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 100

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

end ToroidalSide100Strong
end

section
namespace ToroidalSide100Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 100 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [100,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[100,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [100,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide100Strong
end

namespace ToroidalSquareOrder
open Finset ToroidalSide40Reshift
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- If all shifts hit and the mean overlap is one, the differences enumerate
the group once. Their sum is determined by the two column sums. -/
theorem sumDifferences (A B : Finset G) (m : ℕ) (a : A.card=m) (b : B.card=m)
    (size : Fintype.card G=m*m) (meet : ∀ z:G, hits A B z ≠ 0) :
    (∑ z : G, z) = m • (∑ x∈A,x) - m • (∑ y∈B,y) := by
  let f (p : G × G) := p.1-p.2
  have onto : (A ×ˢ B).image f = univ := by
    apply eq_univ_of_forall
    intro d
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero (meet d))
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨(x,x-d),mem_product.mpr ⟨ha,hb⟩,sub_sub_cancel x d⟩
  have count : ((A ×ˢ B).image f).card = (A ×ˢ B).card := by
    rw [onto,card_univ,size,card_product,a,b]
  calc
    _ = ∑ z∈(A ×ˢ B).image f, z := by rw [onto]
    _ = ∑ p∈A ×ˢ B, f p := sum_image (card_image_iff.mp count)
    _ = (∑ x∈A, ∑ _y∈B, x) - ∑ _x∈A, ∑ y∈B, y := by
      rw [sum_product]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      rw [← sum_sub_distrib]
    _ = _ := by rw [sum_comm (s:=A) (t:=B),sum_const,sum_const,a,b]

/-- No three equal-size columns meet under every shift on a square-order
group whose elements have nonzero sum. -/
theorem noThree (A B C : Finset G) (m : ℕ) (a : A.card=m) (b : B.card=m) (c : C.card=m)
    (size : Fintype.card G=m*m) (nonzero : (∑ z : G, z) ≠ 0)
    (ab : ∀ z:G,hits A B z ≠ 0) (bc : ∀ z:G,hits B C z ≠ 0)
    (ac : ∀ z:G,hits A C z ≠ 0) : False := by
  have e := sumDifferences A B m a b size ab
  have f := sumDifferences B C m b c size bc
  have g := sumDifferences A C m a c size ac
  have two := congrArg₂ (· + ·) e f
  rw [sub_add_sub_cancel,←g] at two
  exact nonzero (add_left_cancel (two.trans (add_zero _).symm))

/-- Summing the representatives 0 through n-1 gives a nonzero residue
when n is even. Pair each representative with its reflection. -/
theorem evenSum {n : ℕ} [NeZero n] (even : n%2=0) : (∑ x : Fin n, x) ≠ 0 := by
  have vals (s : Finset (Fin n)) :
      (∑ i∈s, i).val = (∑ i∈s, i.val)%n := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha,Fin.val_add,ih,Nat.add_mod_mod]
  let e : Equiv.Perm (Fin n) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  have rev : (∑ i : Fin n, i.rev.val) = ∑ i : Fin n, i.val :=
    Equiv.sum_comp e Fin.val
  have sum : (∑ i : Fin n, i.val) + (∑ i : Fin n, i.val) = n*(n-1) := by
    calc
      _ = ∑ i : Fin n, (i.val+i.rev.val) := by rw [sum_add_distrib,rev]
      _ = ∑ _i : Fin n, (n-1) := by
        apply sum_congr rfl
        intro i _
        rw [Fin.val_rev]
        omega
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  intro zero
  have h := vals univ
  rw [zero,Fin.val_zero] at h
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h.symm
  rw [hk,←mul_add] at sum
  have eq := Nat.eq_of_mul_eq_mul_left (NeZero.pos n) sum
  have := NeZero.pos n
  omega

end ToroidalSquareOrder

namespace ToroidalSide100Irreducible
open Finset ToroidalSide40Reshift ToroidalSide100Strong

private theorem sumNe : (∑ x : K, x) ≠ 0 := ToroidalSquareOrder.evenSum (by decide)


theorem atMostTwo (B : K → Finset K) (C : Finset K) (s : List ℕ)
    (order : s.Perm (C.toList.map (fun i => (B i).card)))
    (meet : ∀ i j, i≠j → (B i).Nonempty → (B j).Nonempty → ∀ z:K, hits (B i) (B j) z ≠ 0) :
    ¬ 3 ≤ s.count 10 := by
  intro three
  let T := C.filter (fun i => (B i).card=10)
  have count : s.count 10=T.card := by
    unfold T
    rw [←show ((C.toList.toFinset.filter (fun i => (B i).card=10))) =
      C.filter (fun i => (B i).card=10) by simp,C.nodup_toList.card_eq_countP,order.count_eq]
    simp [List.count,List.countP_map,Function.comp_def,Bool.beq_eq_decide_eq]
  have ten (i) (hi : i∈T) := (mem_filter.mp hi).2
  have live (i) (hi : i∈T) : (B i).Nonempty := card_pos.mp (by rw [ten i hi]; decide)
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨b,hb,ba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset K).card < T.card by rw [card_singleton]; omega)
  have ab : a≠b := fun eq => ba (mem_singleton.mpr eq.symm)
  have pair : ({a,b}:Finset K).card ≤ 2 := by
    simpa using card_insert_le a ({b}:Finset K)
  obtain ⟨c,hc,out⟩ := exists_mem_notMem_of_card_lt_card (pair.trans_lt (by omega : 2 < T.card))
  have ac : a≠c := fun eq => out (mem_insert.mpr (Or.inl eq.symm))
  have bc : b≠c := fun eq => out (by simp [eq])
  exact ToroidalSquareOrder.noThree (B a) (B b) (B c) 10 (ten a ha) (ten b hb) (ten c hc)
    (by rw [Fintype.card_fin]) sumNe (meet a b ab (live a ha) (live b hb))
    (meet b c bc (live b hb) (live c hc)) (meet a c ac (live a ha) (live c hc))

end ToroidalSide100Irreducible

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
namespace ToroidalSide100Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide100Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→100 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 100 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,¬ 3 ≤ s.count 10 → ∃w,w.Perm s ∧ Wins w [100,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=100)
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
  change c.sum=100 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 100 ≤ x*y) := by
    rw [eq]
    apply sizes_pairwise _ _ (p.nodup_iff.mpr C.nodup_toList)
    intro i hi j hj ne
    have h : (∑ _z:K, 1) ≤ ∑ z:K,hits (B i) (B j) z :=
      sum_le_sum (fun z _ => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (separated i j ne (on i hi) (on j hj) z)))
    rw [sum_hits] at h
    simpa [f,K] using h
  have mem := listed s (order.sum_eq.trans data.1) (fun x h=> data.2 _ (order.mem_iff.mp h)) sorted large
  obtain ⟨w,ord,win⟩:=winner s mem (atMostTwo B C s order separated)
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=100)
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

end ToroidalSide100Irreducible
end

section
namespace ToroidalSide100Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide100Strong
theorem shape100 (A : K→Finset K) (mass : (∑i,(A i).card)=100)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide100Irreducible
end
end ToroidalR8Vertical100

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical100.ToroidalSide100Irreducible.shape100
