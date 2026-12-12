import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-! Rotate columns of a 60 by 60 board to meet the bounds for rows of size two to four.
Only the final column may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical60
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
namespace ToroidalSide60Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (60*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 60+15 ∧ 3*(3*t+4*q) ≤ 60+8 ∧ 3*p+2*(3*t+4*q) ≤ 60+1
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

end ToroidalSide60Strong
end

section
namespace ToroidalSide60Irreducible
open ToroidalSide60Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t < 8 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=60-r-2*p-3*t
  [60-(y+p+t),y,p,t,0]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=60-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 60 ∧ (t=0 ∨ bound < 60*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound < 60*(b*first+c*j)))
/-- All permitted last moves are bounded by the greatest affordable number of
single hits. Hits on triple rows now create rows of size four. -/
def finalMove (a p t : ℕ) (prices : ℕ×ℕ×ℕ) : Bool :=
  let y:=60-a-2*p-3*t
  let (b,c,d):=prices
  let limit:=a*(b*y+c*p+d*t)/60
  decide (0 < b) &&
    (List.range (min t a+1)).all (fun k =>
      (List.range (min p (a-k)+1)).all (fun g =>
        let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
        decide (limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k)))

def stepOK (rest : List ℕ) (a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  if rest=[] then finalMove a p t prices else smallMove (a+rest.sum) a p t prices nextCap

private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 4 a [x,y,p,t,0] [e,f,g,k,0] [0,b,c,d,0] =
      ((60*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(60*(e:ℤ)-a*x)+(b:ℤ)*(60*f-a*y)+(c:ℤ)*(60*g-a*p)+(d:ℤ)*(60*k-a*t)+0*(60*0-a*0)=_
  push_cast
  ring

private theorem final_bound (a p t e f g k b c d : ℕ)
    (check : finalMove a p t (b,c,d)=true)
    (mass : e+(f+(g+(k+0)))=a) (hy : f ≤ 60-a-2*p-3*t) (hp : g ≤ p) (ht : k ≤ t)
    (sc : 60*(b*f+c*g+d*k) ≤ a*(b*(60-a-2*p-3*t)+c*p+d*t)) :
    permitted (p-g+f) (t-k+g) k := by
  let y:=60-a-2*p-3*t
  let limit:=a*(b*y+c*p+d*t)/60
  let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
  obtain ⟨bpos,all⟩:=Bool.and_eq_true_iff.mp check
  have hb : 0 < b := of_decide_eq_true bpos
  have ik : k∈List.range (min t a+1) := List.mem_range.mpr (by omega)
  have ig : g∈List.range (min p (a-k)+1) := List.mem_range.mpr (by omega)
  have rule : limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k ik) g ig)
  have cost : b*f+c*g+d*k ≤ limit := by
    change 60*(b*f+c*g+d*k) ≤ a*(b*y+c*p+d*t) at sc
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
  let y:=60-(a+rest.sum)-2*p-3*t
  let x:=60-(y+p+t)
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
  have sc : 60*(b*f+c*g+d*k) ≤ bound := by
    have z : ((60*(b*f+c*g+d*k):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  have input : a+rest.sum+2*p+3*t ≤ 60 ∧ (t=0 ∨ bound < 60*d) := of_decide_eq_true ok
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound < 60*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
        stepOK tail a p t (prices ((row.coeff >>> (7*(p+18*t)))%128)) child.cap))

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
      apply move_wins a tail p t ((prices (((get i).coeff >>> (7*(p+18*t)))%128)).1)
        ((prices (((get i).coeff >>> (7*(p+18*t)))%128)).2.1)
        ((prices (((get i).coeff >>> (7*(p+18*t)))%128)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide60Irreducible
end

section
namespace ToroidalSide60Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,1,8),(1,1,9),(1,1,7),(1,1,10),(1,3,0),(1,1,6),(1,1,2),(1,1,11),(1,1,12),(1,2,6),(1,2,8),(1,3,7),(1,2,2),(1,4,0),(1,2,3),(1,1,5),(1,2,7),(1,1,13),(1,2,9),(1,1,14),(1,2,10),(2,3,18),(2,5,0),(1,3,8),(2,3,0),(2,3,15),(1,1,4),(1,2,4),(1,3,6),(2,5,12),(360,420,0),(1,2,11),(2,3,20),(3,4,30),(2,3,14),(12500,17500,85501),(3,4,21),(12500,15000,84501),(2,3,13),(13005,15606,77572),(2,3,16),(3,4,0),(20,32,60),(35,89,26),(50,135,90),(419,591,263),(41,45,36),(102,138,76),(42,73,36),(90,240,144),(14,78,23),(392,438,210),(130,186,97),(67,285,127),(140,350,196),(162,637,248),(185,385,257),(201,469,247),(155,292,176),(51,249,82),(264,330,210),(192,328,228),(402,1209,470),(477,1611,579),(72,1,228),(26,35,27),(34,103,36),(28,92,34),(24,58,26),(19,112,57),(15,88,44),(24,120,60),(7,46,14)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x0,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0xe,0x81020408102040810204081,0⟩,
  ⟨[4],0x8418828c390,0x9828000000000000000000000000060c081000000000000000000000020408102040000000000000000002040810204081000000000000000204081020408102040000000000020408102040810204081000000002040810204081020408102040000204081020408102040810204081,0⟩,
  ⟨[5],0xc620a30e412,0x4b9448000000000000000000000183060c501000000000000000000183060c18102040000000000000008102040810204081000000000000810204081020408102040000000081020408102040810204081000008102040810204081020408102040810204081020408102040810204081,0⟩,
  ⟨[6],0x8520a30e412,0x92480000000000000000000000488f18501000000000000000002283060c18a020400000000000000081020c1830204081000000000000810204081020408102040000000081020408102040810204081000008102040810204081020408102040810204081020408102040810204081,0⟩,
  ⟨[7],0x441c92cd3d1,0x1100000000000000000000000008708801000000000000000000041204080a022800000000000000040060c1830204081000000000000010204081020408102040000000001020408102040810204081000000102040810204081020408102040010204081020408102040810204081,0⟩,
  ⟨[8],0x31882cd3d1,0xfc90a0000000000000000000007cf5e10142800000000000000000060c183140408100000000000001020c183060408102040000000001020408102040810204081000000102040810204081020408102040010204081020408102040810204081,0⟩,
  ⟨[9],0x314828c390,0xec90a00000000000000000000000e9c90142800000000000000000700c1831404081000000000000006e0c1830628081020400000000000204081060c0810204081000000002040810204081020408102040000204081020408102040810204081,0⟩,
  ⟨[10],0x210724c390,0x1b0a0000000000000000000000001a9014280000000000000000000d018306040810000000000000000cc18306280810204000000000002c8183060c0810204081000000002040810204081020408102040000204081020408102040810204081,0⟩,
  ⟨[11],0x10c520a34f,0xa0000000000000000000000000012142800000000000000000000000306040810000000000000000001830628081020400000000000001883060c5010204081000000000040810200181020408102040000004081020408102040810204081,0⟩,
  ⟨[12],0x10c51c92cd,0xa0000000000000000000000000030142800000000000000000000002f2004081000000000000000000003060c081020400000000000000003060c50102040810000000000002e060c181020408102040000000001020408302040810204081,0⟩,
  ⟨[13],0x418828c,0x2004081000000000000000000000060c081020400000000000000000060c501020408100000000000000060c181020408102040000000000020c18302040810204081,0⟩,
  ⟨[14],0x314724b,0x4081000000000000000000000000c081020400000000000000000000c181020408100000000000000000c181020408102040000000000000c18302040810204081,0⟩,
  ⟨[15],0x10620a,0x8102040000000000000000000001810204081000000000000000000181020408102040000000000000018302040810204081,0⟩,
  ⟨[16],0x9,0x302040810204081,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x8,0x2040810204081,0⟩,
  ⟨[18],0x8,0x2040810204081,0⟩,
  ⟨[19],0x8,0x2040810204081,0⟩,
  ⟨[20],0x7,0x40810204081,0⟩,
  ⟨[21],0x1,0x1,0⟩,
  ⟨[22],0x1,0x1,0⟩,
  ⟨[23],0x1,0x1,0⟩,
  ⟨[24],0x1,0x1,0⟩,
  ⟨[25],0x1,0x1,0⟩,
  ⟨[26],0x1,0x1,0⟩,
  ⟨[27],0x1,0x1,0⟩,
  ⟨[28],0x1,0x1,0⟩,
  ⟨[29],0x1,0x1,0⟩,
  ⟨[30],0x1,0x1,0⟩,
  ⟨[60],0x1,0x1,0⟩,
  ⟨[8,8],0x10728d,0x7040810000000000000000000050a060c1830600000000000000265048912244860c18000000002d000000000000000000000,7⟩]
def gateData2 : Array RowGate := #[
  ⟨[9,7],0x8628d,0xe1c00000000000000000000160408102050000000000000056247060c1830608100000000000000000000000000000000,6⟩,
  ⟨[9,8],0x8624c,0x301c00000000000000000000070e08102040000000000000000a848e0c183060c100000000000000000000000000000000,7⟩,
  ⟨[9,9],0x8520b,0xa1c00000000000000000000000608102040000000000000000004890c183060c180000000000000000000000000000000,8⟩,
  ⟨[10,6],0x8628d,0x1830000000000000000000000c850a1c38700000000000000527430408102040a140000000000000000000000000000000,5⟩,
  ⟨[10,7],0x4524c,0x300000000000000000000000190a143870000000000000000a0e86081020408140000000000000000000000000000000,6⟩,
  ⟨[10,8],0x4524b,0x300000000000000000000000190a1428700000000000000009c70e0c1020408100000000000000000000000000000000,7⟩,
  ⟨[10,9],0x41ca,0x2c1428500000000000000000000e0c1820408100000000000000000000000000000000,8⟩,
  ⟨[10,10],0x420a,0x2c1428500000000000000000130e0c1830408100000000000000010000000000000000,9⟩,
  ⟨[11,6],0x4520c,0x5c0000000000000000000000250e2c58b000000000000000000b0408142850a140000000000000000000000000000000,5⟩,
  ⟨[11,7],0x41cb,0xe1c58b00000000000000000001608102850a140000000000000000000000000000000,6⟩,
  ⟨[11,8],0x418a,0x481c38b00000000000000000000008102050a140000000000000000000000000000000,7⟩,
  ⟨[11,9],0x3189,0x1c38700000000000000000000008102040a140000000000000000000000000000000,8⟩,
  ⟨[11,10],0x3189,0x143870000000000000000000000c1020408140000000000000000000000000000000,9⟩,
  ⟨[11,11],0x2188,0x2870000000000000000000001c1820408100000000000000000000000000000000,10⟩,
  ⟨[12,5],0x31cc,0x30a950000000000000000000050a1c3870e2c0000000000000000000000000000000,4⟩,
  ⟨[12,6],0x31cb,0x306150000000000000000000180a143870e1c0000000000000000000000000000000,5⟩]
def gateData3 : Array RowGate := #[
  ⟨[12,7],0x218a,0x60c0000000000000000000000a142870e1c0000000000000000000000000000000,6⟩,
  ⟨[12,8],0x218a,0x60c00000000000000000000030142850e1c00000000000000e0000000000000000,7⟩,
  ⟨[12,9],0x218a,0x58c00000000000000000000008142850a1c00000000000000e0000000000000000,8⟩,
  ⟨[12,10],0x2148,0x118b00000000000000000000000102850a140000000000000000000000000000000,9⟩,
  ⟨[12,11],0x108,0x2050a140000000000000000004000000000000,10⟩,
  ⟨[12,12],0x108,0x2040a140000000000000000000000000000000,11⟩,
  ⟨[13,5],0x118b,0x170000000000000000000000e1c38b162c0000000000000000000000000000000,4⟩,
  ⟨[13,6],0x118b,0x170000000000000000000000e1c387162c0000000000000000000000000000000,5⟩,
  ⟨[13,7],0x18b,0xa1c3870e2c0000000000008800000000000000000,6⟩,
  ⟨[13,8],0x1149,0x1500000000000000000000000143870e1c0000000000000000000000000000000,7⟩,
  ⟨[13,9],0x7,0x0,8⟩,
  ⟨[13,10],0x6,0x0,9⟩,
  ⟨[13,11],0x6,0x0,10⟩,
  ⟨[13,12],0x6,0x0,11⟩,
  ⟨[13,13],0x5,0x0,12⟩,
  ⟨[14,5],0x8,0x0,4⟩]
def gateData4 : Array RowGate := #[
  ⟨[14,6],0x7,0x0,5⟩,
  ⟨[14,7],0x7,0x0,6⟩,
  ⟨[14,8],0x7,0x0,7⟩,
  ⟨[14,9],0x6,0x0,8⟩,
  ⟨[14,10],0x6,0x0,9⟩,
  ⟨[14,11],0x6,0x0,10⟩,
  ⟨[14,12],0x5,0x0,11⟩,
  ⟨[14,13],0x5,0x0,12⟩,
  ⟨[14,14],0x5,0x0,13⟩,
  ⟨[15,4],0x8,0x0,3⟩,
  ⟨[15,5],0x7,0x0,4⟩,
  ⟨[15,6],0x7,0x0,5⟩,
  ⟨[15,7],0x7,0x0,6⟩,
  ⟨[15,8],0x6,0x0,7⟩,
  ⟨[15,9],0x6,0x0,8⟩,
  ⟨[15,10],0x6,0x0,9⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,11],0x5,0x0,10⟩,
  ⟨[15,12],0x5,0x0,11⟩,
  ⟨[15,13],0x5,0x0,12⟩,
  ⟨[15,14],0x5,0x0,13⟩,
  ⟨[15,15],0x4,0x0,14⟩,
  ⟨[16,4],0x7,0x0,3⟩,
  ⟨[16,5],0x7,0x0,4⟩,
  ⟨[16,6],0x7,0x0,5⟩,
  ⟨[16,7],0x6,0x0,6⟩,
  ⟨[16,8],0x6,0x0,7⟩,
  ⟨[16,9],0x6,0x0,8⟩,
  ⟨[16,10],0x5,0x0,9⟩,
  ⟨[16,11],0x5,0x0,10⟩,
  ⟨[16,12],0x5,0x0,11⟩,
  ⟨[16,13],0x1,0x0,12⟩,
  ⟨[16,14],0x1,0x0,13⟩]
def gateData6 : Array RowGate := #[
  ⟨[16,15],0x1,0x0,14⟩,
  ⟨[16,16],0x1,0x0,15⟩,
  ⟨[17,4],0x7,0x0,3⟩,
  ⟨[17,5],0x7,0x0,4⟩,
  ⟨[17,6],0x6,0x0,5⟩,
  ⟨[17,7],0x6,0x0,6⟩,
  ⟨[17,8],0x6,0x0,7⟩,
  ⟨[17,9],0x5,0x0,8⟩,
  ⟨[17,10],0x1,0x0,9⟩,
  ⟨[17,11],0x1,0x0,10⟩,
  ⟨[17,12],0x1,0x0,11⟩,
  ⟨[17,13],0x1,0x0,12⟩,
  ⟨[17,14],0x1,0x0,13⟩,
  ⟨[17,15],0x1,0x0,14⟩,
  ⟨[17,16],0x1,0x0,15⟩,
  ⟨[17,17],0x1,0x0,16⟩]
def gateData7 : Array RowGate := #[
  ⟨[18,4],0x7,0x0,3⟩,
  ⟨[18,5],0x6,0x0,4⟩,
  ⟨[18,6],0x6,0x0,5⟩,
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
  ⟨[19,4],0x1,0x0,3⟩]
def gateData8 : Array RowGate := #[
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
  ⟨[19,19],0x1,0x0,18⟩,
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
  ⟨[20,17],0x1,0x0,16⟩,
  ⟨[20,18],0x1,0x0,17⟩,
  ⟨[20,19],0x1,0x0,18⟩]
def gateData10 : Array RowGate := #[
  ⟨[20,20],0x1,0x0,19⟩,
  ⟨[21,3],0x1,0x0,2⟩,
  ⟨[21,4],0x1,0x0,3⟩,
  ⟨[21,5],0x1,0x0,4⟩,
  ⟨[21,6],0x1,0x0,5⟩,
  ⟨[21,7],0x1,0x0,6⟩,
  ⟨[21,8],0x1,0x0,7⟩,
  ⟨[21,9],0x1,0x0,8⟩,
  ⟨[21,10],0x1,0x0,9⟩,
  ⟨[21,11],0x1,0x0,10⟩,
  ⟨[21,12],0x1,0x0,11⟩,
  ⟨[21,13],0x1,0x0,12⟩,
  ⟨[21,14],0x1,0x0,13⟩,
  ⟨[21,15],0x1,0x0,14⟩,
  ⟨[21,16],0x1,0x0,15⟩,
  ⟨[21,17],0x1,0x0,16⟩]
def gateData11 : Array RowGate := #[
  ⟨[21,18],0x1,0x0,17⟩,
  ⟨[22,3],0x1,0x0,2⟩,
  ⟨[22,4],0x1,0x0,3⟩,
  ⟨[22,5],0x1,0x0,4⟩,
  ⟨[22,6],0x1,0x0,5⟩,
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
  ⟨[23,3],0x1,0x0,2⟩]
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
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩,
  ⟨[24,5],0x1,0x0,4⟩,
  ⟨[24,6],0x1,0x0,5⟩,
  ⟨[24,7],0x1,0x0,6⟩]
def gateData13 : Array RowGate := #[
  ⟨[24,8],0x1,0x0,7⟩,
  ⟨[24,9],0x1,0x0,8⟩,
  ⟨[24,10],0x1,0x0,9⟩,
  ⟨[24,11],0x1,0x0,10⟩,
  ⟨[24,12],0x1,0x0,11⟩,
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[25,6],0x1,0x0,5⟩,
  ⟨[25,7],0x1,0x0,6⟩,
  ⟨[25,8],0x1,0x0,7⟩,
  ⟨[25,9],0x1,0x0,8⟩,
  ⟨[25,10],0x1,0x0,9⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩,
  ⟨[26,5],0x1,0x0,4⟩]
def gateData14 : Array RowGate := #[
  ⟨[26,6],0x1,0x0,5⟩,
  ⟨[26,7],0x1,0x0,6⟩,
  ⟨[26,8],0x1,0x0,7⟩,
  ⟨[27,3],0x1,0x0,2⟩,
  ⟨[27,4],0x1,0x0,3⟩,
  ⟨[27,5],0x1,0x0,4⟩,
  ⟨[27,6],0x1,0x0,5⟩,
  ⟨[28,3],0x1,0x0,2⟩,
  ⟨[28,4],0x1,0x0,3⟩,
  ⟨[30,30],0x1,0x0,29⟩,
  ⟨[31,29],0x1,0x0,28⟩,
  ⟨[32,28],0x1,0x0,27⟩,
  ⟨[33,27],0x1,0x0,26⟩,
  ⟨[34,26],0x1,0x0,25⟩,
  ⟨[35,25],0x1,0x0,24⟩,
  ⟨[36,24],0x1,0x0,23⟩]
def gateData15 : Array RowGate := #[
  ⟨[37,23],0x1,0x0,22⟩,
  ⟨[38,22],0x1,0x0,21⟩,
  ⟨[39,21],0x1,0x0,20⟩,
  ⟨[40,20],0x1,0x0,19⟩,
  ⟨[41,19],0x1,0x0,18⟩,
  ⟨[42,18],0x1,0x0,17⟩,
  ⟨[43,17],0x1,0x0,16⟩,
  ⟨[44,16],0x1,0x0,15⟩,
  ⟨[45,15],0x1,0x0,14⟩,
  ⟨[46,14],0x1,0x0,13⟩,
  ⟨[47,13],0x1,0x0,12⟩,
  ⟨[48,12],0x1,0x0,11⟩,
  ⟨[49,11],0x1,0x0,10⟩,
  ⟨[50,10],0x1,0x0,9⟩,
  ⟨[51,9],0x1,0x0,8⟩,
  ⟨[52,8],0x1,0x0,7⟩]
def gateData16 : Array RowGate := #[
  ⟨[53,7],0x1,0x0,6⟩,
  ⟨[54,6],0x1,0x0,5⟩,
  ⟨[55,5],0x1,0x0,4⟩,
  ⟨[56,4],0x1,0x0,3⟩,
  ⟨[57,3],0x1,0x0,2⟩,
  ⟨[58,2],0x1,0x0,1⟩,
  ⟨[8,8,8],0x2148,0x689000000000000000000000003469326240000000000000000004081020000000,31⟩,
  ⟨[9,8,8],0x1107,0x6000000000000000000000000068912240000000000000000000081020000000,31⟩,
  ⟨[9,9,7],0x107,0x78d12240000000000000000000081020000000,32⟩,
  ⟨[9,9,8],0x107,0x108d12240000000000000000000081020000000,33⟩,
  ⟨[9,9,9],0xc7,0xd12240000000000000000000081020000000,34⟩,
  ⟨[10,8,8],0x107,0x7890c180000000000000000000081020000000,31⟩,
  ⟨[10,9,7],0x107,0x78f0c180000000000000000000081020400000,32⟩,
  ⟨[10,9,8],0xc7,0xf12180000000000000000000081020400000,33⟩,
  ⟨[10,9,9],0xc6,0xd12240000000000000000000001020000000,34⟩,
  ⟨[10,10,6],0x107,0x78f0c180000000000000000000081020400000,35⟩]
def gateData17 : Array RowGate := #[
  ⟨[10,10,7],0xc6,0xf12180000000000000000000001020400000,36⟩,
  ⟨[10,10,8],0xc6,0xf12240000000000000000000001020400000,37⟩,
  ⟨[10,10,9],0x85,0x1a240000000000000000000000020400000,38⟩,
  ⟨[10,10,10],0xc5,0x201a240000000000000000000000020400000,39⟩,
  ⟨[11,8,8],0xc7,0x140c180000000000000000000081020000000,31⟩,
  ⟨[11,9,7],0xc7,0x1b0c180000000000000000000684020400000,32⟩,
  ⟨[11,9,8],0x5,0x20400000,33⟩,
  ⟨[11,9,9],0x5,0x20400000,34⟩,
  ⟨[11,10,6],0xc7,0x1b0c180000000000000000000684020400000,35⟩,
  ⟨[11,10,7],0x5,0x20400000,36⟩,
  ⟨[11,10,8],0x5,0x20400000,37⟩,
  ⟨[11,10,9],0x4,0x400000,38⟩,
  ⟨[11,10,10],0x4,0x400000,39⟩,
  ⟨[11,11,6],0x5,0x20400000,40⟩,
  ⟨[11,11,7],0x5,0x20400000,41⟩,
  ⟨[11,11,8],0x4,0x400000,42⟩]
def gateData18 : Array RowGate := #[
  ⟨[11,11,9],0x4,0x400000,43⟩,
  ⟨[11,11,10],0x4,0x400000,44⟩,
  ⟨[11,11,11],0x44,0x240000000000000000000000000408000,45⟩,
  ⟨[12,8,8],0x5,0x20000000,31⟩,
  ⟨[12,9,7],0x5,0x20400000,32⟩,
  ⟨[12,9,8],0x5,0x20400000,33⟩,
  ⟨[12,9,9],0x4,0x400000,34⟩,
  ⟨[12,10,6],0x5,0x20400000,35⟩,
  ⟨[12,10,7],0x5,0x80400000,36⟩,
  ⟨[12,10,8],0x4,0x400000,37⟩,
  ⟨[12,10,9],0x4,0x400000,38⟩,
  ⟨[12,10,10],0x4,0x400000,39⟩,
  ⟨[12,11,6],0x5,0x80400000,40⟩,
  ⟨[12,11,7],0x4,0x1000000,41⟩,
  ⟨[12,11,8],0x4,0x400000,42⟩,
  ⟨[12,11,9],0x4,0x408000,43⟩]
def gateData19 : Array RowGate := #[
  ⟨[12,11,10],0x4,0x408000,44⟩,
  ⟨[12,11,11],0x3,0x8000,45⟩,
  ⟨[12,12,5],0x5,0x111008000,46⟩,
  ⟨[12,12,6],0x4,0x1008000,47⟩,
  ⟨[12,12,7],0x4,0x1008000,48⟩,
  ⟨[12,12,8],0x4,0x1008000,49⟩,
  ⟨[12,12,9],0x4,0x1008000,50⟩,
  ⟨[12,12,10],0x3,0x8000,51⟩,
  ⟨[12,12,11],0x3,0x20000,52⟩,
  ⟨[12,12,12],0x3,0x20000,53⟩,
  ⟨[13,8,8],0x5,0x20000000,31⟩,
  ⟨[13,9,7],0x5,0x20400000,32⟩,
  ⟨[13,9,8],0x4,0x400000,33⟩,
  ⟨[13,9,9],0x4,0x400000,34⟩,
  ⟨[13,10,6],0x5,0x20400000,35⟩,
  ⟨[13,10,7],0x4,0x400000,36⟩]
def gateData20 : Array RowGate := #[
  ⟨[13,10,8],0x4,0x400000,37⟩,
  ⟨[13,10,9],0x4,0x1000000,38⟩,
  ⟨[13,10,10],0x4,0x400000,39⟩,
  ⟨[13,11,6],0x4,0x400000,40⟩,
  ⟨[13,11,7],0x4,0x1000000,41⟩,
  ⟨[13,11,8],0x4,0x1000000,42⟩,
  ⟨[13,11,9],0x4,0x408000,43⟩,
  ⟨[13,11,10],0x3,0x8000,44⟩,
  ⟨[13,11,11],0x1,0x0,45⟩,
  ⟨[13,12,5],0x4,0x1008000,46⟩,
  ⟨[13,12,6],0x4,0x1008000,47⟩,
  ⟨[13,12,7],0x4,0x1020000,48⟩,
  ⟨[13,12,8],0x4,0x1008000,49⟩,
  ⟨[13,12,9],0x3,0x8000,50⟩,
  ⟨[13,12,10],0x1,0x0,51⟩,
  ⟨[13,12,11],0x1,0x0,52⟩]
def gateData21 : Array RowGate := #[
  ⟨[13,12,12],0x1,0x0,53⟩,
  ⟨[13,13,5],0x4,0x2220000,54⟩,
  ⟨[13,13,6],0x4,0x2220000,55⟩,
  ⟨[13,13,7],0x4,0x2244000,56⟩,
  ⟨[13,13,8],0x3,0x20000,57⟩,
  ⟨[13,13,9],0x1,0x0,58⟩,
  ⟨[13,13,10],0x1,0x0,59⟩,
  ⟨[13,13,11],0x1,0x0,60⟩,
  ⟨[13,13,12],0x1,0x0,61⟩,
  ⟨[13,13,13],0x1,0x0,62⟩,
  ⟨[14,8,8],0x4,0x0,31⟩,
  ⟨[14,9,7],0x4,0x400000,32⟩,
  ⟨[14,9,8],0x4,0x400000,33⟩,
  ⟨[14,9,9],0x4,0x400000,34⟩,
  ⟨[14,10,6],0x4,0x400000,35⟩,
  ⟨[14,10,7],0x4,0x400000,36⟩]
def gateData22 : Array RowGate := #[
  ⟨[14,10,8],0x4,0x400000,37⟩,
  ⟨[14,10,9],0x1,0x0,38⟩,
  ⟨[14,10,10],0x1,0x0,39⟩,
  ⟨[14,11,6],0x4,0x400000,40⟩,
  ⟨[14,11,7],0x4,0x1008000,41⟩,
  ⟨[14,11,8],0x1,0x0,42⟩,
  ⟨[14,11,9],0x1,0x0,43⟩,
  ⟨[14,11,10],0x1,0x0,44⟩,
  ⟨[14,11,11],0x1,0x0,45⟩,
  ⟨[14,12,5],0x4,0x1008000,46⟩,
  ⟨[14,12,6],0x4,0x1008000,47⟩,
  ⟨[14,12,7],0x1,0x0,48⟩,
  ⟨[14,12,8],0x1,0x0,49⟩,
  ⟨[14,12,9],0x1,0x0,50⟩,
  ⟨[14,12,10],0x1,0x0,51⟩,
  ⟨[14,12,11],0x1,0x0,52⟩]
def gateData23 : Array RowGate := #[
  ⟨[14,12,12],0x1,0x0,53⟩,
  ⟨[14,13,5],0x4,0x2244000,54⟩,
  ⟨[14,13,6],0x1,0x0,55⟩,
  ⟨[14,13,7],0x1,0x0,56⟩,
  ⟨[14,13,8],0x1,0x0,57⟩,
  ⟨[14,13,9],0x1,0x0,58⟩,
  ⟨[14,13,10],0x1,0x0,59⟩,
  ⟨[14,13,11],0x1,0x0,60⟩,
  ⟨[14,13,12],0x1,0x0,61⟩,
  ⟨[14,13,13],0x1,0x0,62⟩,
  ⟨[14,14,5],0x1,0x0,63⟩,
  ⟨[14,14,6],0x1,0x0,64⟩,
  ⟨[14,14,7],0x1,0x0,65⟩,
  ⟨[14,14,8],0x1,0x0,66⟩,
  ⟨[14,14,9],0x1,0x0,67⟩,
  ⟨[14,14,10],0x1,0x0,68⟩]
def gateData24 : Array RowGate := #[
  ⟨[14,14,11],0x1,0x0,69⟩,
  ⟨[14,14,12],0x1,0x0,70⟩,
  ⟨[14,14,13],0x1,0x0,71⟩,
  ⟨[14,14,14],0x1,0x0,72⟩,
  ⟨[15,8,8],0x1,0x0,31⟩,
  ⟨[15,9,7],0x1,0x0,32⟩,
  ⟨[15,9,8],0x1,0x0,33⟩,
  ⟨[15,9,9],0x1,0x0,34⟩,
  ⟨[15,10,6],0x1,0x0,35⟩,
  ⟨[15,10,7],0x1,0x0,36⟩,
  ⟨[15,10,8],0x1,0x0,37⟩,
  ⟨[15,10,9],0x1,0x0,38⟩,
  ⟨[15,10,10],0x1,0x0,39⟩,
  ⟨[15,11,6],0x1,0x0,40⟩,
  ⟨[15,11,7],0x1,0x0,41⟩,
  ⟨[15,11,8],0x1,0x0,42⟩]
def gateData25 : Array RowGate := #[
  ⟨[15,11,9],0x1,0x0,43⟩,
  ⟨[15,11,10],0x1,0x0,44⟩,
  ⟨[15,11,11],0x1,0x0,45⟩,
  ⟨[15,12,5],0x1,0x0,46⟩,
  ⟨[15,12,6],0x1,0x0,47⟩,
  ⟨[15,12,7],0x1,0x0,48⟩,
  ⟨[15,12,8],0x1,0x0,49⟩,
  ⟨[15,12,9],0x1,0x0,50⟩,
  ⟨[15,12,10],0x1,0x0,51⟩,
  ⟨[15,12,11],0x1,0x0,52⟩,
  ⟨[15,12,12],0x1,0x0,53⟩,
  ⟨[15,13,5],0x1,0x0,54⟩,
  ⟨[15,13,6],0x1,0x0,55⟩,
  ⟨[15,13,7],0x1,0x0,56⟩,
  ⟨[15,13,8],0x1,0x0,57⟩,
  ⟨[15,13,9],0x1,0x0,58⟩]
def gateData26 : Array RowGate := #[
  ⟨[15,13,10],0x1,0x0,59⟩,
  ⟨[15,13,11],0x1,0x0,60⟩,
  ⟨[15,13,12],0x1,0x0,61⟩,
  ⟨[15,13,13],0x1,0x0,62⟩,
  ⟨[15,14,5],0x1,0x0,63⟩,
  ⟨[15,14,6],0x1,0x0,64⟩,
  ⟨[15,14,7],0x1,0x0,65⟩,
  ⟨[15,14,8],0x1,0x0,66⟩,
  ⟨[15,14,9],0x1,0x0,67⟩,
  ⟨[15,14,10],0x1,0x0,68⟩,
  ⟨[15,14,11],0x1,0x0,69⟩,
  ⟨[15,14,12],0x1,0x0,70⟩,
  ⟨[15,14,13],0x1,0x0,71⟩,
  ⟨[15,14,14],0x1,0x0,72⟩,
  ⟨[15,15,4],0x1,0x0,73⟩,
  ⟨[15,15,5],0x1,0x0,74⟩]
def gateData27 : Array RowGate := #[
  ⟨[15,15,6],0x1,0x0,75⟩,
  ⟨[15,15,7],0x1,0x0,76⟩,
  ⟨[15,15,8],0x1,0x0,77⟩,
  ⟨[15,15,9],0x1,0x0,78⟩,
  ⟨[15,15,10],0x1,0x0,79⟩,
  ⟨[15,15,11],0x1,0x0,80⟩,
  ⟨[15,15,12],0x1,0x0,81⟩,
  ⟨[15,15,13],0x1,0x0,82⟩,
  ⟨[15,15,14],0x1,0x0,83⟩,
  ⟨[15,15,15],0x1,0x0,84⟩,
  ⟨[16,8,8],0x1,0x0,31⟩,
  ⟨[16,9,7],0x1,0x0,32⟩,
  ⟨[16,9,8],0x1,0x0,33⟩,
  ⟨[16,9,9],0x1,0x0,34⟩,
  ⟨[16,10,6],0x1,0x0,35⟩,
  ⟨[16,10,7],0x1,0x0,36⟩]
def gateData28 : Array RowGate := #[
  ⟨[16,10,8],0x1,0x0,37⟩,
  ⟨[16,10,9],0x1,0x0,38⟩,
  ⟨[16,10,10],0x1,0x0,39⟩,
  ⟨[16,11,6],0x1,0x0,40⟩,
  ⟨[16,11,7],0x1,0x0,41⟩,
  ⟨[16,11,8],0x1,0x0,42⟩,
  ⟨[16,11,9],0x1,0x0,43⟩,
  ⟨[16,11,10],0x1,0x0,44⟩,
  ⟨[16,11,11],0x1,0x0,45⟩,
  ⟨[16,12,5],0x1,0x0,46⟩,
  ⟨[16,12,6],0x1,0x0,47⟩,
  ⟨[16,12,7],0x1,0x0,48⟩,
  ⟨[16,12,8],0x1,0x0,49⟩,
  ⟨[16,12,9],0x1,0x0,50⟩,
  ⟨[16,12,10],0x1,0x0,51⟩,
  ⟨[16,12,11],0x1,0x0,52⟩]
def gateData29 : Array RowGate := #[
  ⟨[16,12,12],0x1,0x0,53⟩,
  ⟨[16,13,5],0x1,0x0,54⟩,
  ⟨[16,13,6],0x1,0x0,55⟩,
  ⟨[16,13,7],0x1,0x0,56⟩,
  ⟨[16,13,8],0x1,0x0,57⟩,
  ⟨[16,13,9],0x1,0x0,58⟩,
  ⟨[16,13,10],0x1,0x0,59⟩,
  ⟨[16,13,11],0x1,0x0,60⟩,
  ⟨[16,13,12],0x1,0x0,61⟩,
  ⟨[16,13,13],0x1,0x0,62⟩,
  ⟨[16,14,5],0x1,0x0,63⟩,
  ⟨[16,14,6],0x1,0x0,64⟩,
  ⟨[16,14,7],0x1,0x0,65⟩,
  ⟨[16,14,8],0x1,0x0,66⟩,
  ⟨[16,14,9],0x1,0x0,67⟩,
  ⟨[16,14,10],0x1,0x0,68⟩]
def gateData30 : Array RowGate := #[
  ⟨[16,14,11],0x1,0x0,69⟩,
  ⟨[16,14,12],0x1,0x0,70⟩,
  ⟨[16,14,13],0x1,0x0,71⟩,
  ⟨[16,14,14],0x1,0x0,72⟩,
  ⟨[16,15,4],0x1,0x0,73⟩,
  ⟨[16,15,5],0x1,0x0,74⟩,
  ⟨[16,15,6],0x1,0x0,75⟩,
  ⟨[16,15,7],0x1,0x0,76⟩,
  ⟨[16,15,8],0x1,0x0,77⟩,
  ⟨[16,15,9],0x1,0x0,78⟩,
  ⟨[16,15,10],0x1,0x0,79⟩,
  ⟨[16,15,11],0x1,0x0,80⟩,
  ⟨[16,15,12],0x1,0x0,81⟩,
  ⟨[16,15,13],0x1,0x0,82⟩,
  ⟨[16,16,4],0x1,0x0,85⟩,
  ⟨[16,16,5],0x1,0x0,86⟩]
def gateData31 : Array RowGate := #[
  ⟨[16,16,6],0x1,0x0,87⟩,
  ⟨[16,16,7],0x1,0x0,88⟩,
  ⟨[16,16,8],0x1,0x0,89⟩,
  ⟨[16,16,9],0x1,0x0,90⟩,
  ⟨[16,16,10],0x1,0x0,91⟩,
  ⟨[16,16,11],0x1,0x0,92⟩,
  ⟨[16,16,12],0x1,0x0,93⟩,
  ⟨[17,8,8],0x1,0x0,31⟩,
  ⟨[17,9,7],0x1,0x0,32⟩,
  ⟨[17,9,8],0x1,0x0,33⟩,
  ⟨[17,9,9],0x1,0x0,34⟩,
  ⟨[17,10,6],0x1,0x0,35⟩,
  ⟨[17,10,7],0x1,0x0,36⟩,
  ⟨[17,10,8],0x1,0x0,37⟩,
  ⟨[17,10,9],0x1,0x0,38⟩,
  ⟨[17,10,10],0x1,0x0,39⟩]
def gateData32 : Array RowGate := #[
  ⟨[17,11,6],0x1,0x0,40⟩,
  ⟨[17,11,7],0x1,0x0,41⟩,
  ⟨[17,11,8],0x1,0x0,42⟩,
  ⟨[17,11,9],0x1,0x0,43⟩,
  ⟨[17,11,10],0x1,0x0,44⟩,
  ⟨[17,11,11],0x1,0x0,45⟩,
  ⟨[17,12,5],0x1,0x0,46⟩,
  ⟨[17,12,6],0x1,0x0,47⟩,
  ⟨[17,12,7],0x1,0x0,48⟩,
  ⟨[17,12,8],0x1,0x0,49⟩,
  ⟨[17,12,9],0x1,0x0,50⟩,
  ⟨[17,12,10],0x1,0x0,51⟩,
  ⟨[17,12,11],0x1,0x0,52⟩,
  ⟨[17,12,12],0x1,0x0,53⟩,
  ⟨[17,13,5],0x1,0x0,54⟩,
  ⟨[17,13,6],0x1,0x0,55⟩]
def gateData33 : Array RowGate := #[
  ⟨[17,13,7],0x1,0x0,56⟩,
  ⟨[17,13,8],0x1,0x0,57⟩,
  ⟨[17,13,9],0x1,0x0,58⟩,
  ⟨[17,13,10],0x1,0x0,59⟩,
  ⟨[17,13,11],0x1,0x0,60⟩,
  ⟨[17,13,12],0x1,0x0,61⟩,
  ⟨[17,13,13],0x1,0x0,62⟩,
  ⟨[17,14,5],0x1,0x0,63⟩,
  ⟨[17,14,6],0x1,0x0,64⟩,
  ⟨[17,14,7],0x1,0x0,65⟩,
  ⟨[17,14,8],0x1,0x0,66⟩,
  ⟨[17,14,9],0x1,0x0,67⟩,
  ⟨[17,14,10],0x1,0x0,68⟩,
  ⟨[17,14,11],0x1,0x0,69⟩,
  ⟨[17,14,12],0x1,0x0,70⟩,
  ⟨[17,15,4],0x1,0x0,73⟩]
def gateData34 : Array RowGate := #[
  ⟨[17,15,5],0x1,0x0,74⟩,
  ⟨[17,15,6],0x1,0x0,75⟩,
  ⟨[17,15,7],0x1,0x0,76⟩,
  ⟨[17,15,8],0x1,0x0,77⟩,
  ⟨[17,15,9],0x1,0x0,78⟩,
  ⟨[17,15,10],0x1,0x0,79⟩,
  ⟨[17,15,11],0x1,0x0,80⟩,
  ⟨[17,16,4],0x1,0x0,85⟩,
  ⟨[17,16,5],0x1,0x0,86⟩,
  ⟨[17,16,6],0x1,0x0,87⟩,
  ⟨[17,16,7],0x1,0x0,88⟩,
  ⟨[17,16,8],0x1,0x0,89⟩,
  ⟨[17,16,9],0x1,0x0,90⟩,
  ⟨[17,16,10],0x1,0x0,91⟩,
  ⟨[17,17,4],0x1,0x0,98⟩,
  ⟨[17,17,5],0x1,0x0,99⟩]
def gateData35 : Array RowGate := #[
  ⟨[17,17,6],0x1,0x0,100⟩,
  ⟨[17,17,7],0x1,0x0,101⟩,
  ⟨[17,17,8],0x1,0x0,102⟩,
  ⟨[17,17,9],0x1,0x0,103⟩,
  ⟨[18,8,8],0x1,0x0,31⟩,
  ⟨[18,9,7],0x1,0x0,32⟩,
  ⟨[18,9,8],0x1,0x0,33⟩,
  ⟨[18,9,9],0x1,0x0,34⟩,
  ⟨[18,10,6],0x1,0x0,35⟩,
  ⟨[18,10,7],0x1,0x0,36⟩,
  ⟨[18,10,8],0x1,0x0,37⟩,
  ⟨[18,10,9],0x1,0x0,38⟩,
  ⟨[18,10,10],0x1,0x0,39⟩,
  ⟨[18,11,6],0x1,0x0,40⟩,
  ⟨[18,11,7],0x1,0x0,41⟩,
  ⟨[18,11,8],0x1,0x0,42⟩]
def gateData36 : Array RowGate := #[
  ⟨[18,11,9],0x1,0x0,43⟩,
  ⟨[18,11,10],0x1,0x0,44⟩,
  ⟨[18,11,11],0x1,0x0,45⟩,
  ⟨[18,12,5],0x1,0x0,46⟩,
  ⟨[18,12,6],0x1,0x0,47⟩,
  ⟨[18,12,7],0x1,0x0,48⟩,
  ⟨[18,12,8],0x1,0x0,49⟩,
  ⟨[18,12,9],0x1,0x0,50⟩,
  ⟨[18,12,10],0x1,0x0,51⟩,
  ⟨[18,12,11],0x1,0x0,52⟩,
  ⟨[18,12,12],0x1,0x0,53⟩,
  ⟨[18,13,5],0x1,0x0,54⟩,
  ⟨[18,13,6],0x1,0x0,55⟩,
  ⟨[18,13,7],0x1,0x0,56⟩,
  ⟨[18,13,8],0x1,0x0,57⟩,
  ⟨[18,13,9],0x1,0x0,58⟩]
def gateData37 : Array RowGate := #[
  ⟨[18,13,10],0x1,0x0,59⟩,
  ⟨[18,13,11],0x1,0x0,60⟩,
  ⟨[18,14,5],0x1,0x0,63⟩,
  ⟨[18,14,6],0x1,0x0,64⟩,
  ⟨[18,14,7],0x1,0x0,65⟩,
  ⟨[18,14,8],0x1,0x0,66⟩,
  ⟨[18,14,9],0x1,0x0,67⟩,
  ⟨[18,14,10],0x1,0x0,68⟩,
  ⟨[18,15,4],0x1,0x0,73⟩,
  ⟨[18,15,5],0x1,0x0,74⟩,
  ⟨[18,15,6],0x1,0x0,75⟩,
  ⟨[18,15,7],0x1,0x0,76⟩,
  ⟨[18,15,8],0x1,0x0,77⟩,
  ⟨[18,15,9],0x1,0x0,78⟩,
  ⟨[18,16,4],0x1,0x0,85⟩,
  ⟨[18,16,5],0x1,0x0,86⟩]
def gateData38 : Array RowGate := #[
  ⟨[18,16,6],0x1,0x0,87⟩,
  ⟨[18,16,7],0x1,0x0,88⟩,
  ⟨[18,16,8],0x1,0x0,89⟩,
  ⟨[18,17,4],0x1,0x0,98⟩,
  ⟨[18,17,5],0x1,0x0,99⟩,
  ⟨[18,17,6],0x1,0x0,100⟩,
  ⟨[18,17,7],0x1,0x0,101⟩,
  ⟨[18,18,4],0x1,0x0,112⟩,
  ⟨[18,18,5],0x1,0x0,113⟩,
  ⟨[18,18,6],0x1,0x0,114⟩,
  ⟨[19,8,8],0x1,0x0,31⟩,
  ⟨[19,9,7],0x1,0x0,32⟩,
  ⟨[19,9,8],0x1,0x0,33⟩,
  ⟨[19,9,9],0x1,0x0,34⟩,
  ⟨[19,10,6],0x1,0x0,35⟩,
  ⟨[19,10,7],0x1,0x0,36⟩]
def gateData39 : Array RowGate := #[
  ⟨[19,10,8],0x1,0x0,37⟩,
  ⟨[19,10,9],0x1,0x0,38⟩,
  ⟨[19,10,10],0x1,0x0,39⟩,
  ⟨[19,11,6],0x1,0x0,40⟩,
  ⟨[19,11,7],0x1,0x0,41⟩,
  ⟨[19,11,8],0x1,0x0,42⟩,
  ⟨[19,11,9],0x1,0x0,43⟩,
  ⟨[19,11,10],0x1,0x0,44⟩,
  ⟨[19,11,11],0x1,0x0,45⟩,
  ⟨[19,12,5],0x1,0x0,46⟩,
  ⟨[19,12,6],0x1,0x0,47⟩,
  ⟨[19,12,7],0x1,0x0,48⟩,
  ⟨[19,12,8],0x1,0x0,49⟩,
  ⟨[19,12,9],0x1,0x0,50⟩,
  ⟨[19,12,10],0x1,0x0,51⟩,
  ⟨[19,13,5],0x1,0x0,54⟩]
def gateData40 : Array RowGate := #[
  ⟨[19,13,6],0x1,0x0,55⟩,
  ⟨[19,13,7],0x1,0x0,56⟩,
  ⟨[19,13,8],0x1,0x0,57⟩,
  ⟨[19,13,9],0x1,0x0,58⟩,
  ⟨[19,14,5],0x1,0x0,63⟩,
  ⟨[19,14,6],0x1,0x0,64⟩,
  ⟨[19,14,7],0x1,0x0,65⟩,
  ⟨[19,14,8],0x1,0x0,66⟩,
  ⟨[19,15,4],0x1,0x0,73⟩,
  ⟨[19,15,5],0x1,0x0,74⟩,
  ⟨[19,15,6],0x1,0x0,75⟩,
  ⟨[19,15,7],0x1,0x0,76⟩,
  ⟨[19,16,4],0x1,0x0,85⟩,
  ⟨[19,16,5],0x1,0x0,86⟩,
  ⟨[19,16,6],0x1,0x0,87⟩,
  ⟨[19,17,4],0x1,0x0,98⟩]
def gateData41 : Array RowGate := #[
  ⟨[19,17,5],0x1,0x0,99⟩,
  ⟨[19,18,4],0x1,0x0,112⟩,
  ⟨[20,8,8],0x1,0x0,31⟩,
  ⟨[20,9,7],0x1,0x0,32⟩,
  ⟨[20,9,8],0x1,0x0,33⟩,
  ⟨[20,9,9],0x1,0x0,34⟩,
  ⟨[20,10,6],0x1,0x0,35⟩,
  ⟨[20,10,7],0x1,0x0,36⟩,
  ⟨[20,10,8],0x1,0x0,37⟩,
  ⟨[20,10,9],0x1,0x0,38⟩,
  ⟨[20,10,10],0x1,0x0,39⟩,
  ⟨[20,11,6],0x1,0x0,40⟩,
  ⟨[20,11,7],0x1,0x0,41⟩,
  ⟨[20,11,8],0x1,0x0,42⟩,
  ⟨[20,11,9],0x1,0x0,43⟩,
  ⟨[20,12,5],0x1,0x0,46⟩]
def gateData42 : Array RowGate := #[
  ⟨[20,12,6],0x1,0x0,47⟩,
  ⟨[20,12,7],0x1,0x0,48⟩,
  ⟨[20,12,8],0x1,0x0,49⟩,
  ⟨[20,13,5],0x1,0x0,54⟩,
  ⟨[20,13,6],0x1,0x0,55⟩,
  ⟨[20,13,7],0x1,0x0,56⟩,
  ⟨[20,14,5],0x1,0x0,63⟩,
  ⟨[20,14,6],0x1,0x0,64⟩,
  ⟨[20,15,4],0x1,0x0,73⟩,
  ⟨[20,15,5],0x1,0x0,74⟩,
  ⟨[20,16,4],0x1,0x0,85⟩,
  ⟨[20,20,20],0x1,0x0,160⟩,
  ⟨[21,8,8],0x1,0x0,31⟩,
  ⟨[21,9,7],0x1,0x0,32⟩,
  ⟨[21,9,8],0x1,0x0,33⟩,
  ⟨[21,9,9],0x1,0x0,34⟩]
def gateData43 : Array RowGate := #[
  ⟨[21,10,6],0x1,0x0,35⟩,
  ⟨[21,10,7],0x1,0x0,36⟩,
  ⟨[21,10,8],0x1,0x0,37⟩,
  ⟨[21,11,6],0x1,0x0,40⟩,
  ⟨[21,11,7],0x1,0x0,41⟩,
  ⟨[21,12,5],0x1,0x0,46⟩,
  ⟨[21,12,6],0x1,0x0,47⟩,
  ⟨[21,13,5],0x1,0x0,54⟩,
  ⟨[21,20,19],0x1,0x0,159⟩,
  ⟨[21,21,18],0x1,0x0,176⟩,
  ⟨[22,8,8],0x1,0x0,31⟩,
  ⟨[22,9,7],0x1,0x0,32⟩,
  ⟨[22,10,6],0x1,0x0,35⟩,
  ⟨[22,19,19],0x1,0x0,142⟩,
  ⟨[22,20,18],0x1,0x0,158⟩,
  ⟨[22,21,17],0x1,0x0,175⟩]
def gateData44 : Array RowGate := #[
  ⟨[22,22,16],0x1,0x0,190⟩,
  ⟨[23,19,18],0x1,0x0,141⟩,
  ⟨[23,20,17],0x1,0x0,157⟩,
  ⟨[23,21,16],0x1,0x0,174⟩,
  ⟨[23,22,15],0x1,0x0,189⟩,
  ⟨[23,23,14],0x1,0x0,202⟩,
  ⟨[24,18,18],0x1,0x0,126⟩,
  ⟨[24,19,17],0x1,0x0,140⟩,
  ⟨[24,20,16],0x1,0x0,156⟩,
  ⟨[24,21,15],0x1,0x0,173⟩,
  ⟨[24,22,14],0x1,0x0,188⟩,
  ⟨[24,23,13],0x1,0x0,201⟩,
  ⟨[24,24,12],0x1,0x0,212⟩,
  ⟨[25,18,17],0x1,0x0,125⟩,
  ⟨[25,19,16],0x1,0x0,139⟩,
  ⟨[25,20,15],0x1,0x0,155⟩]
def gateData45 : Array RowGate := #[
  ⟨[25,21,14],0x1,0x0,172⟩,
  ⟨[25,22,13],0x1,0x0,187⟩,
  ⟨[25,23,12],0x1,0x0,200⟩,
  ⟨[25,24,11],0x1,0x0,211⟩,
  ⟨[25,25,10],0x1,0x0,220⟩,
  ⟨[26,17,17],0x1,0x0,111⟩,
  ⟨[26,18,16],0x1,0x0,124⟩,
  ⟨[26,19,15],0x1,0x0,138⟩,
  ⟨[26,20,14],0x1,0x0,154⟩,
  ⟨[26,21,13],0x1,0x0,171⟩,
  ⟨[26,22,12],0x1,0x0,186⟩,
  ⟨[26,23,11],0x1,0x0,199⟩,
  ⟨[26,24,10],0x1,0x0,210⟩,
  ⟨[26,25,9],0x1,0x0,219⟩,
  ⟨[26,26,8],0x1,0x0,226⟩,
  ⟨[27,17,16],0x1,0x0,110⟩]
def gateData46 : Array RowGate := #[
  ⟨[27,18,15],0x1,0x0,123⟩,
  ⟨[27,19,14],0x1,0x0,137⟩,
  ⟨[27,20,13],0x1,0x0,153⟩,
  ⟨[27,21,12],0x1,0x0,170⟩,
  ⟨[27,22,11],0x1,0x0,185⟩,
  ⟨[27,23,10],0x1,0x0,198⟩,
  ⟨[27,24,9],0x1,0x0,209⟩,
  ⟨[27,25,8],0x1,0x0,218⟩,
  ⟨[27,26,7],0x1,0x0,225⟩,
  ⟨[27,27,6],0x1,0x0,230⟩,
  ⟨[28,16,16],0x1,0x0,97⟩,
  ⟨[28,17,15],0x1,0x0,109⟩,
  ⟨[28,18,14],0x1,0x0,122⟩,
  ⟨[28,19,13],0x1,0x0,136⟩,
  ⟨[28,20,12],0x1,0x0,152⟩,
  ⟨[28,21,11],0x1,0x0,169⟩]
def gateData47 : Array RowGate := #[
  ⟨[28,22,10],0x1,0x0,184⟩,
  ⟨[28,23,9],0x1,0x0,197⟩,
  ⟨[28,24,8],0x1,0x0,208⟩,
  ⟨[28,25,7],0x1,0x0,217⟩,
  ⟨[28,26,6],0x1,0x0,224⟩,
  ⟨[28,27,5],0x1,0x0,229⟩,
  ⟨[28,28,4],0x1,0x0,232⟩,
  ⟨[29,16,15],0x1,0x0,96⟩,
  ⟨[29,17,14],0x1,0x0,108⟩,
  ⟨[29,18,13],0x1,0x0,121⟩,
  ⟨[29,19,12],0x1,0x0,135⟩,
  ⟨[29,20,11],0x1,0x0,151⟩,
  ⟨[29,21,10],0x1,0x0,168⟩,
  ⟨[29,22,9],0x1,0x0,183⟩,
  ⟨[29,23,8],0x1,0x0,196⟩,
  ⟨[29,24,7],0x1,0x0,207⟩]
def gateData48 : Array RowGate := #[
  ⟨[29,25,6],0x1,0x0,216⟩,
  ⟨[29,26,5],0x1,0x0,223⟩,
  ⟨[29,27,4],0x1,0x0,228⟩,
  ⟨[29,28,3],0x1,0x0,231⟩,
  ⟨[30,15,15],0x1,0x0,84⟩,
  ⟨[30,16,14],0x1,0x0,95⟩,
  ⟨[30,17,13],0x1,0x0,107⟩,
  ⟨[30,18,12],0x1,0x0,120⟩,
  ⟨[30,19,11],0x1,0x0,134⟩,
  ⟨[30,20,10],0x1,0x0,150⟩,
  ⟨[30,21,9],0x1,0x0,167⟩,
  ⟨[30,22,8],0x1,0x0,182⟩,
  ⟨[30,23,7],0x1,0x0,195⟩,
  ⟨[30,24,6],0x1,0x0,206⟩,
  ⟨[30,25,5],0x1,0x0,215⟩,
  ⟨[30,26,4],0x1,0x0,222⟩]
def gateData49 : Array RowGate := #[
  ⟨[30,27,3],0x1,0x0,227⟩,
  ⟨[31,15,14],0x1,0x0,83⟩,
  ⟨[31,16,13],0x1,0x0,94⟩,
  ⟨[31,17,12],0x1,0x0,106⟩,
  ⟨[31,18,11],0x1,0x0,119⟩,
  ⟨[31,19,10],0x1,0x0,133⟩,
  ⟨[31,20,9],0x1,0x0,149⟩,
  ⟨[31,21,8],0x1,0x0,166⟩,
  ⟨[31,22,7],0x1,0x0,181⟩,
  ⟨[31,23,6],0x1,0x0,194⟩,
  ⟨[31,24,5],0x1,0x0,205⟩,
  ⟨[31,25,4],0x1,0x0,214⟩,
  ⟨[31,26,3],0x1,0x0,221⟩,
  ⟨[32,14,14],0x1,0x0,72⟩,
  ⟨[32,15,13],0x1,0x0,82⟩,
  ⟨[32,16,12],0x1,0x0,93⟩]
def gateData50 : Array RowGate := #[
  ⟨[32,17,11],0x1,0x0,105⟩,
  ⟨[32,18,10],0x1,0x0,118⟩,
  ⟨[32,19,9],0x1,0x0,132⟩,
  ⟨[32,20,8],0x1,0x0,148⟩,
  ⟨[32,21,7],0x1,0x0,165⟩,
  ⟨[32,22,6],0x1,0x0,180⟩,
  ⟨[32,23,5],0x1,0x0,193⟩,
  ⟨[32,24,4],0x1,0x0,204⟩,
  ⟨[32,25,3],0x1,0x0,213⟩,
  ⟨[33,14,13],0x1,0x0,71⟩,
  ⟨[33,15,12],0x1,0x0,81⟩,
  ⟨[33,16,11],0x1,0x0,92⟩,
  ⟨[33,17,10],0x1,0x0,104⟩,
  ⟨[33,18,9],0x1,0x0,117⟩,
  ⟨[33,19,8],0x1,0x0,131⟩,
  ⟨[33,20,7],0x1,0x0,147⟩]
def gateData51 : Array RowGate := #[
  ⟨[33,21,6],0x1,0x0,164⟩,
  ⟨[33,22,5],0x1,0x0,179⟩,
  ⟨[33,23,4],0x1,0x0,192⟩,
  ⟨[33,24,3],0x1,0x0,203⟩,
  ⟨[34,13,13],0x1,0x0,62⟩,
  ⟨[34,14,12],0x1,0x0,70⟩,
  ⟨[34,15,11],0x1,0x0,80⟩,
  ⟨[34,16,10],0x1,0x0,91⟩,
  ⟨[34,17,9],0x1,0x0,103⟩,
  ⟨[34,18,8],0x1,0x0,116⟩,
  ⟨[34,19,7],0x1,0x0,130⟩,
  ⟨[34,20,6],0x1,0x0,146⟩,
  ⟨[34,21,5],0x1,0x0,163⟩,
  ⟨[34,22,4],0x1,0x0,178⟩,
  ⟨[34,23,3],0x1,0x0,191⟩,
  ⟨[35,13,12],0x1,0x0,61⟩]
def gateData52 : Array RowGate := #[
  ⟨[35,14,11],0x1,0x0,69⟩,
  ⟨[35,15,10],0x1,0x0,79⟩,
  ⟨[35,16,9],0x1,0x0,90⟩,
  ⟨[35,17,8],0x1,0x0,102⟩,
  ⟨[35,18,7],0x1,0x0,115⟩,
  ⟨[35,19,6],0x1,0x0,129⟩,
  ⟨[35,20,5],0x1,0x0,145⟩,
  ⟨[35,21,4],0x1,0x0,162⟩,
  ⟨[35,22,3],0x1,0x0,177⟩,
  ⟨[36,12,12],0x1,0x0,53⟩,
  ⟨[36,13,11],0x1,0x0,60⟩,
  ⟨[36,14,10],0x1,0x0,68⟩,
  ⟨[36,15,9],0x1,0x0,78⟩,
  ⟨[36,16,8],0x1,0x0,89⟩,
  ⟨[36,17,7],0x1,0x0,101⟩,
  ⟨[36,18,6],0x1,0x0,114⟩]
def gateData53 : Array RowGate := #[
  ⟨[36,19,5],0x1,0x0,128⟩,
  ⟨[36,20,4],0x1,0x0,144⟩,
  ⟨[36,21,3],0x1,0x0,161⟩,
  ⟨[37,12,11],0x1,0x0,52⟩,
  ⟨[37,13,10],0x1,0x0,59⟩,
  ⟨[37,14,9],0x1,0x0,67⟩,
  ⟨[37,15,8],0x1,0x0,77⟩,
  ⟨[37,16,7],0x1,0x0,88⟩,
  ⟨[37,17,6],0x1,0x0,100⟩,
  ⟨[37,18,5],0x1,0x0,113⟩,
  ⟨[37,19,4],0x1,0x0,127⟩,
  ⟨[37,20,3],0x1,0x0,143⟩,
  ⟨[38,11,11],0x1,0x0,45⟩,
  ⟨[38,12,10],0x1,0x0,51⟩,
  ⟨[38,13,9],0x1,0x0,58⟩,
  ⟨[38,14,8],0x1,0x0,66⟩]
def gateData54 : Array RowGate := #[
  ⟨[38,15,7],0x1,0x0,76⟩,
  ⟨[38,16,6],0x1,0x0,87⟩,
  ⟨[38,17,5],0x1,0x0,99⟩,
  ⟨[38,18,4],0x1,0x0,112⟩,
  ⟨[39,11,10],0x1,0x0,44⟩,
  ⟨[39,12,9],0x1,0x0,50⟩,
  ⟨[39,13,8],0x1,0x0,57⟩,
  ⟨[39,14,7],0x1,0x0,65⟩,
  ⟨[39,15,6],0x1,0x0,75⟩,
  ⟨[39,16,5],0x1,0x0,86⟩,
  ⟨[39,17,4],0x1,0x0,98⟩,
  ⟨[40,10,10],0x1,0x0,39⟩,
  ⟨[40,11,9],0x1,0x0,43⟩,
  ⟨[40,12,8],0x1,0x0,49⟩,
  ⟨[40,13,7],0x1,0x0,56⟩,
  ⟨[40,14,6],0x1,0x0,64⟩]
def gateData55 : Array RowGate := #[
  ⟨[40,15,5],0x1,0x0,74⟩,
  ⟨[40,16,4],0x1,0x0,85⟩,
  ⟨[41,10,9],0x1,0x0,38⟩,
  ⟨[41,11,8],0x1,0x0,42⟩,
  ⟨[41,12,7],0x1,0x0,48⟩,
  ⟨[41,13,6],0x1,0x0,55⟩,
  ⟨[41,14,5],0x1,0x0,63⟩,
  ⟨[41,15,4],0x1,0x0,73⟩,
  ⟨[42,9,9],0x1,0x0,34⟩,
  ⟨[42,10,8],0x1,0x0,37⟩,
  ⟨[42,11,7],0x1,0x0,41⟩,
  ⟨[42,12,6],0x1,0x0,47⟩,
  ⟨[42,13,5],0x1,0x0,54⟩,
  ⟨[43,9,8],0x1,0x0,33⟩,
  ⟨[43,10,7],0x1,0x0,36⟩,
  ⟨[43,11,6],0x1,0x0,40⟩]
def gateData56 : Array RowGate := #[
  ⟨[43,12,5],0x1,0x0,46⟩,
  ⟨[44,8,8],0x1,0x0,31⟩,
  ⟨[44,9,7],0x1,0x0,32⟩,
  ⟨[44,10,6],0x1,0x0,35⟩,
  ⟨[8,8,8,8],0x84,0x3e780000000000000000000000000400000,262⟩,
  ⟨[9,8,8,8],0x44,0x4c0000000000000000000000000400000,262⟩,
  ⟨[9,9,8,8],0x3,0x8000,263⟩,
  ⟨[9,9,9,7],0x3,0x8000,264⟩,
  ⟨[9,9,9,8],0x3,0x8000,265⟩,
  ⟨[9,9,9,9],0x3,0x8000,266⟩,
  ⟨[10,8,8,8],0x3,0x8000,262⟩,
  ⟨[10,9,8,8],0x3,0x8000,263⟩,
  ⟨[10,9,9,7],0x3,0x20000,264⟩,
  ⟨[10,9,9,8],0x3,0x20000,265⟩,
  ⟨[10,9,9,9],0x3,0x8000,266⟩,
  ⟨[10,10,8,8],0x3,0x20000,267⟩]
def gateData57 : Array RowGate := #[
  ⟨[10,10,9,7],0x3,0x20000,268⟩,
  ⟨[10,10,9,8],0x3,0x8000,269⟩,
  ⟨[10,10,9,9],0x3,0x8000,270⟩,
  ⟨[10,10,10,6],0x3,0x20000,271⟩,
  ⟨[10,10,10,7],0x3,0x8000,272⟩,
  ⟨[10,10,10,8],0x3,0x8000,273⟩,
  ⟨[10,10,10,9],0x2,0x100,274⟩,
  ⟨[10,10,10,10],0x2,0x0,275⟩,
  ⟨[10,11,11,11],0x2,0x100,290⟩,
  ⟨[11,8,8,8],0x3,0x8000,262⟩,
  ⟨[11,9,8,8],0x3,0x8000,263⟩,
  ⟨[11,9,9,7],0x3,0x20000,264⟩,
  ⟨[11,9,9,8],0x3,0x20000,265⟩,
  ⟨[11,9,9,9],0x3,0x20000,266⟩,
  ⟨[11,10,8,8],0x3,0x20000,267⟩,
  ⟨[11,10,9,7],0x3,0x20000,268⟩]
def gateData58 : Array RowGate := #[
  ⟨[11,10,9,8],0x3,0x20000,269⟩,
  ⟨[11,10,9,9],0x1,0x0,270⟩,
  ⟨[11,10,10,6],0x3,0x20000,271⟩,
  ⟨[11,10,10,7],0x1,0x0,272⟩,
  ⟨[11,10,10,8],0x1,0x0,273⟩,
  ⟨[11,10,10,9],0x1,0x0,274⟩,
  ⟨[11,10,10,10],0x1,0x0,275⟩,
  ⟨[11,11,8,8],0x3,0x20000,276⟩,
  ⟨[11,11,9,7],0x3,0x20000,277⟩,
  ⟨[11,11,9,8],0x1,0x0,278⟩,
  ⟨[11,11,9,9],0x1,0x0,279⟩,
  ⟨[11,11,10,6],0x3,0x20000,280⟩,
  ⟨[11,11,10,7],0x1,0x0,281⟩,
  ⟨[11,11,10,8],0x1,0x0,282⟩,
  ⟨[11,11,10,9],0x1,0x0,283⟩,
  ⟨[11,11,10,10],0x1,0x0,284⟩]
def gateData59 : Array RowGate := #[
  ⟨[11,11,11,6],0x1,0x0,285⟩,
  ⟨[11,11,11,7],0x1,0x0,286⟩,
  ⟨[11,11,11,8],0x1,0x0,287⟩,
  ⟨[11,11,11,9],0x1,0x0,288⟩,
  ⟨[11,11,11,10],0x1,0x0,289⟩,
  ⟨[11,11,11,11],0x1,0x0,290⟩,
  ⟨[12,8,8,8],0x3,0x8000,262⟩,
  ⟨[12,9,8,8],0x1,0x0,263⟩,
  ⟨[12,9,9,7],0x1,0x0,264⟩,
  ⟨[12,9,9,8],0x1,0x0,265⟩,
  ⟨[12,9,9,9],0x1,0x0,266⟩,
  ⟨[12,10,8,8],0x1,0x0,267⟩,
  ⟨[12,10,9,7],0x1,0x0,268⟩,
  ⟨[12,10,9,8],0x1,0x0,269⟩,
  ⟨[12,10,9,9],0x1,0x0,270⟩,
  ⟨[12,10,10,6],0x1,0x0,271⟩]
def gateData60 : Array RowGate := #[
  ⟨[12,10,10,7],0x1,0x0,272⟩,
  ⟨[12,10,10,8],0x1,0x0,273⟩,
  ⟨[12,10,10,9],0x1,0x0,274⟩,
  ⟨[12,10,10,10],0x1,0x0,275⟩,
  ⟨[12,11,8,8],0x1,0x0,276⟩,
  ⟨[12,11,9,7],0x1,0x0,277⟩,
  ⟨[12,11,9,8],0x1,0x0,278⟩,
  ⟨[12,11,9,9],0x1,0x0,279⟩,
  ⟨[12,11,10,6],0x1,0x0,280⟩,
  ⟨[12,11,10,7],0x1,0x0,281⟩,
  ⟨[12,11,10,8],0x1,0x0,282⟩,
  ⟨[12,11,10,9],0x1,0x0,283⟩,
  ⟨[12,11,10,10],0x1,0x0,284⟩,
  ⟨[12,11,11,6],0x1,0x0,285⟩,
  ⟨[12,11,11,7],0x1,0x0,286⟩,
  ⟨[12,11,11,8],0x1,0x0,287⟩]
def gateData61 : Array RowGate := #[
  ⟨[12,11,11,9],0x1,0x0,288⟩,
  ⟨[12,11,11,10],0x1,0x0,289⟩,
  ⟨[12,11,11,11],0x1,0x0,290⟩,
  ⟨[12,12,8,8],0x1,0x0,291⟩,
  ⟨[12,12,9,7],0x1,0x0,292⟩,
  ⟨[12,12,9,8],0x1,0x0,293⟩,
  ⟨[12,12,9,9],0x1,0x0,294⟩,
  ⟨[12,12,10,6],0x1,0x0,295⟩,
  ⟨[12,12,10,7],0x1,0x0,296⟩,
  ⟨[12,12,10,8],0x1,0x0,297⟩,
  ⟨[12,12,10,9],0x1,0x0,298⟩,
  ⟨[12,12,10,10],0x1,0x0,299⟩,
  ⟨[12,12,11,6],0x1,0x0,300⟩,
  ⟨[12,12,11,7],0x1,0x0,301⟩,
  ⟨[12,12,11,8],0x1,0x0,302⟩,
  ⟨[12,12,11,9],0x1,0x0,303⟩]
def gateData62 : Array RowGate := #[
  ⟨[12,12,11,10],0x1,0x0,304⟩,
  ⟨[12,12,11,11],0x1,0x0,305⟩,
  ⟨[12,12,12,5],0x1,0x0,306⟩,
  ⟨[12,12,12,6],0x1,0x0,307⟩,
  ⟨[12,12,12,7],0x1,0x0,308⟩,
  ⟨[12,12,12,8],0x1,0x0,309⟩,
  ⟨[12,12,12,9],0x1,0x0,310⟩,
  ⟨[12,12,12,10],0x1,0x0,311⟩,
  ⟨[12,12,12,11],0x1,0x0,312⟩,
  ⟨[12,12,12,12],0x1,0x0,313⟩,
  ⟨[13,8,8,8],0x1,0x0,262⟩,
  ⟨[13,9,8,8],0x1,0x0,263⟩,
  ⟨[13,9,9,7],0x1,0x0,264⟩,
  ⟨[13,9,9,8],0x1,0x0,265⟩,
  ⟨[13,9,9,9],0x1,0x0,266⟩,
  ⟨[13,10,8,8],0x1,0x0,267⟩]
def gateData63 : Array RowGate := #[
  ⟨[13,10,9,7],0x1,0x0,268⟩,
  ⟨[13,10,9,8],0x1,0x0,269⟩,
  ⟨[13,10,9,9],0x1,0x0,270⟩,
  ⟨[13,10,10,6],0x1,0x0,271⟩,
  ⟨[13,10,10,7],0x1,0x0,272⟩,
  ⟨[13,10,10,8],0x1,0x0,273⟩,
  ⟨[13,10,10,9],0x1,0x0,274⟩,
  ⟨[13,10,10,10],0x1,0x0,275⟩,
  ⟨[13,11,8,8],0x1,0x0,276⟩,
  ⟨[13,11,9,7],0x1,0x0,277⟩,
  ⟨[13,11,9,8],0x1,0x0,278⟩,
  ⟨[13,11,9,9],0x1,0x0,279⟩,
  ⟨[13,11,10,6],0x1,0x0,280⟩,
  ⟨[13,11,10,7],0x1,0x0,281⟩,
  ⟨[13,11,10,8],0x1,0x0,282⟩,
  ⟨[13,11,10,9],0x1,0x0,283⟩]
def gateData64 : Array RowGate := #[
  ⟨[13,11,10,10],0x1,0x0,284⟩,
  ⟨[13,11,11,6],0x1,0x0,285⟩,
  ⟨[13,11,11,7],0x1,0x0,286⟩,
  ⟨[13,11,11,8],0x1,0x0,287⟩,
  ⟨[13,11,11,9],0x1,0x0,288⟩,
  ⟨[13,11,11,10],0x1,0x0,289⟩,
  ⟨[13,11,11,11],0x1,0x0,290⟩,
  ⟨[13,12,8,8],0x1,0x0,291⟩,
  ⟨[13,12,9,7],0x1,0x0,292⟩,
  ⟨[13,12,9,8],0x1,0x0,293⟩,
  ⟨[13,12,9,9],0x1,0x0,294⟩,
  ⟨[13,12,10,6],0x1,0x0,295⟩,
  ⟨[13,12,10,7],0x1,0x0,296⟩,
  ⟨[13,12,10,8],0x1,0x0,297⟩,
  ⟨[13,12,10,9],0x1,0x0,298⟩,
  ⟨[13,12,10,10],0x1,0x0,299⟩]
def gateData65 : Array RowGate := #[
  ⟨[13,12,11,6],0x1,0x0,300⟩,
  ⟨[13,12,11,7],0x1,0x0,301⟩,
  ⟨[13,12,11,8],0x1,0x0,302⟩,
  ⟨[13,12,11,9],0x1,0x0,303⟩,
  ⟨[13,12,11,10],0x1,0x0,304⟩,
  ⟨[13,12,11,11],0x1,0x0,305⟩,
  ⟨[13,12,12,5],0x1,0x0,306⟩,
  ⟨[13,12,12,6],0x1,0x0,307⟩,
  ⟨[13,12,12,7],0x1,0x0,308⟩,
  ⟨[13,12,12,8],0x1,0x0,309⟩,
  ⟨[13,12,12,9],0x1,0x0,310⟩,
  ⟨[13,12,12,10],0x1,0x0,311⟩,
  ⟨[13,13,8,8],0x1,0x0,314⟩,
  ⟨[13,13,9,7],0x1,0x0,315⟩,
  ⟨[13,13,9,8],0x1,0x0,316⟩,
  ⟨[13,13,9,9],0x1,0x0,317⟩]
def gateData66 : Array RowGate := #[
  ⟨[13,13,10,6],0x1,0x0,318⟩,
  ⟨[13,13,10,7],0x1,0x0,319⟩,
  ⟨[13,13,10,8],0x1,0x0,320⟩,
  ⟨[13,13,10,9],0x1,0x0,321⟩,
  ⟨[13,13,10,10],0x1,0x0,322⟩,
  ⟨[13,13,11,6],0x1,0x0,323⟩,
  ⟨[13,13,11,7],0x1,0x0,324⟩,
  ⟨[13,13,11,8],0x1,0x0,325⟩,
  ⟨[13,13,11,9],0x1,0x0,326⟩,
  ⟨[13,13,11,10],0x1,0x0,327⟩,
  ⟨[13,13,12,5],0x1,0x0,329⟩,
  ⟨[13,13,12,6],0x1,0x0,330⟩,
  ⟨[13,13,12,7],0x1,0x0,331⟩,
  ⟨[13,13,12,8],0x1,0x0,332⟩,
  ⟨[13,13,12,9],0x1,0x0,333⟩,
  ⟨[13,13,13,5],0x1,0x0,337⟩]
def gateData67 : Array RowGate := #[
  ⟨[13,13,13,6],0x1,0x0,338⟩,
  ⟨[13,13,13,7],0x1,0x0,339⟩,
  ⟨[13,13,13,8],0x1,0x0,340⟩,
  ⟨[14,8,8,8],0x1,0x0,262⟩,
  ⟨[14,9,8,8],0x1,0x0,263⟩,
  ⟨[14,9,9,7],0x1,0x0,264⟩,
  ⟨[14,9,9,8],0x1,0x0,265⟩,
  ⟨[14,9,9,9],0x1,0x0,266⟩,
  ⟨[14,10,8,8],0x1,0x0,267⟩,
  ⟨[14,10,9,7],0x1,0x0,268⟩,
  ⟨[14,10,9,8],0x1,0x0,269⟩,
  ⟨[14,10,9,9],0x1,0x0,270⟩,
  ⟨[14,10,10,6],0x1,0x0,271⟩,
  ⟨[14,10,10,7],0x1,0x0,272⟩,
  ⟨[14,10,10,8],0x1,0x0,273⟩,
  ⟨[14,10,10,9],0x1,0x0,274⟩]
def gateData68 : Array RowGate := #[
  ⟨[14,10,10,10],0x1,0x0,275⟩,
  ⟨[14,11,8,8],0x1,0x0,276⟩,
  ⟨[14,11,9,7],0x1,0x0,277⟩,
  ⟨[14,11,9,8],0x1,0x0,278⟩,
  ⟨[14,11,9,9],0x1,0x0,279⟩,
  ⟨[14,11,10,6],0x1,0x0,280⟩,
  ⟨[14,11,10,7],0x1,0x0,281⟩,
  ⟨[14,11,10,8],0x1,0x0,282⟩,
  ⟨[14,11,10,9],0x1,0x0,283⟩,
  ⟨[14,11,10,10],0x1,0x0,284⟩,
  ⟨[14,11,11,6],0x1,0x0,285⟩,
  ⟨[14,11,11,7],0x1,0x0,286⟩,
  ⟨[14,11,11,8],0x1,0x0,287⟩,
  ⟨[14,11,11,9],0x1,0x0,288⟩,
  ⟨[14,11,11,10],0x1,0x0,289⟩,
  ⟨[14,12,8,8],0x1,0x0,291⟩]
def gateData69 : Array RowGate := #[
  ⟨[14,12,9,7],0x1,0x0,292⟩,
  ⟨[14,12,9,8],0x1,0x0,293⟩,
  ⟨[14,12,9,9],0x1,0x0,294⟩,
  ⟨[14,12,10,6],0x1,0x0,295⟩,
  ⟨[14,12,10,7],0x1,0x0,296⟩,
  ⟨[14,12,10,8],0x1,0x0,297⟩,
  ⟨[14,12,10,9],0x1,0x0,298⟩,
  ⟨[14,12,10,10],0x1,0x0,299⟩,
  ⟨[14,12,11,6],0x1,0x0,300⟩,
  ⟨[14,12,11,7],0x1,0x0,301⟩,
  ⟨[14,12,11,8],0x1,0x0,302⟩,
  ⟨[14,12,11,9],0x1,0x0,303⟩,
  ⟨[14,12,12,5],0x1,0x0,306⟩,
  ⟨[14,12,12,6],0x1,0x0,307⟩,
  ⟨[14,12,12,7],0x1,0x0,308⟩,
  ⟨[14,12,12,8],0x1,0x0,309⟩]
def gateData70 : Array RowGate := #[
  ⟨[14,13,8,8],0x1,0x0,314⟩,
  ⟨[14,13,9,7],0x1,0x0,315⟩,
  ⟨[14,13,9,8],0x1,0x0,316⟩,
  ⟨[14,13,9,9],0x1,0x0,317⟩,
  ⟨[14,13,10,6],0x1,0x0,318⟩,
  ⟨[14,13,10,7],0x1,0x0,319⟩,
  ⟨[14,13,10,8],0x1,0x0,320⟩,
  ⟨[14,13,10,9],0x1,0x0,321⟩,
  ⟨[14,13,11,6],0x1,0x0,323⟩,
  ⟨[14,13,11,7],0x1,0x0,324⟩,
  ⟨[14,13,11,8],0x1,0x0,325⟩,
  ⟨[14,13,12,5],0x1,0x0,329⟩,
  ⟨[14,13,12,6],0x1,0x0,330⟩,
  ⟨[14,13,12,7],0x1,0x0,331⟩,
  ⟨[14,13,13,5],0x1,0x0,337⟩,
  ⟨[14,13,13,6],0x1,0x0,338⟩]
def gateData71 : Array RowGate := #[
  ⟨[14,14,8,8],0x1,0x0,346⟩,
  ⟨[14,14,9,7],0x1,0x0,347⟩,
  ⟨[14,14,9,8],0x1,0x0,348⟩,
  ⟨[14,14,9,9],0x1,0x0,349⟩,
  ⟨[14,14,10,6],0x1,0x0,350⟩,
  ⟨[14,14,10,7],0x1,0x0,351⟩,
  ⟨[14,14,10,8],0x1,0x0,352⟩,
  ⟨[14,14,11,6],0x1,0x0,355⟩,
  ⟨[14,14,11,7],0x1,0x0,356⟩,
  ⟨[14,14,12,5],0x1,0x0,361⟩,
  ⟨[14,14,12,6],0x1,0x0,362⟩,
  ⟨[14,14,13,5],0x1,0x0,369⟩,
  ⟨[15,8,8,8],0x1,0x0,262⟩,
  ⟨[15,9,8,8],0x1,0x0,263⟩,
  ⟨[15,9,9,7],0x1,0x0,264⟩,
  ⟨[15,9,9,8],0x1,0x0,265⟩]
def gateData72 : Array RowGate := #[
  ⟨[15,9,9,9],0x1,0x0,266⟩,
  ⟨[15,10,8,8],0x1,0x0,267⟩,
  ⟨[15,10,9,7],0x1,0x0,268⟩,
  ⟨[15,10,9,8],0x1,0x0,269⟩,
  ⟨[15,10,9,9],0x1,0x0,270⟩,
  ⟨[15,10,10,6],0x1,0x0,271⟩,
  ⟨[15,10,10,7],0x1,0x0,272⟩,
  ⟨[15,10,10,8],0x1,0x0,273⟩,
  ⟨[15,10,10,9],0x1,0x0,274⟩,
  ⟨[15,10,10,10],0x1,0x0,275⟩,
  ⟨[15,11,8,8],0x1,0x0,276⟩,
  ⟨[15,11,9,7],0x1,0x0,277⟩,
  ⟨[15,11,9,8],0x1,0x0,278⟩,
  ⟨[15,11,9,9],0x1,0x0,279⟩,
  ⟨[15,11,10,6],0x1,0x0,280⟩,
  ⟨[15,11,10,7],0x1,0x0,281⟩]
def gateData73 : Array RowGate := #[
  ⟨[15,11,10,8],0x1,0x0,282⟩,
  ⟨[15,11,10,9],0x1,0x0,283⟩,
  ⟨[15,11,11,6],0x1,0x0,285⟩,
  ⟨[15,11,11,7],0x1,0x0,286⟩,
  ⟨[15,11,11,8],0x1,0x0,287⟩,
  ⟨[15,12,8,8],0x1,0x0,291⟩,
  ⟨[15,12,9,7],0x1,0x0,292⟩,
  ⟨[15,12,9,8],0x1,0x0,293⟩,
  ⟨[15,12,9,9],0x1,0x0,294⟩,
  ⟨[15,12,10,6],0x1,0x0,295⟩,
  ⟨[15,12,10,7],0x1,0x0,296⟩,
  ⟨[15,12,10,8],0x1,0x0,297⟩,
  ⟨[15,12,11,6],0x1,0x0,300⟩,
  ⟨[15,12,11,7],0x1,0x0,301⟩,
  ⟨[15,12,12,5],0x1,0x0,306⟩,
  ⟨[15,12,12,6],0x1,0x0,307⟩]
def gateData74 : Array RowGate := #[
  ⟨[15,13,8,8],0x1,0x0,314⟩,
  ⟨[15,13,9,7],0x1,0x0,315⟩,
  ⟨[15,13,9,8],0x1,0x0,316⟩,
  ⟨[15,13,10,6],0x1,0x0,318⟩,
  ⟨[15,13,10,7],0x1,0x0,319⟩,
  ⟨[15,13,11,6],0x1,0x0,323⟩,
  ⟨[15,13,12,5],0x1,0x0,329⟩,
  ⟨[15,14,8,8],0x1,0x0,346⟩,
  ⟨[15,14,9,7],0x1,0x0,347⟩,
  ⟨[15,14,10,6],0x1,0x0,350⟩,
  ⟨[15,15,15,15],0x1,0x0,441⟩,
  ⟨[16,8,8,8],0x1,0x0,262⟩,
  ⟨[16,9,8,8],0x1,0x0,263⟩,
  ⟨[16,9,9,7],0x1,0x0,264⟩,
  ⟨[16,9,9,8],0x1,0x0,265⟩,
  ⟨[16,9,9,9],0x1,0x0,266⟩]
def gateData75 : Array RowGate := #[
  ⟨[16,10,8,8],0x1,0x0,267⟩,
  ⟨[16,10,9,7],0x1,0x0,268⟩,
  ⟨[16,10,9,8],0x1,0x0,269⟩,
  ⟨[16,10,9,9],0x1,0x0,270⟩,
  ⟨[16,10,10,6],0x1,0x0,271⟩,
  ⟨[16,10,10,7],0x1,0x0,272⟩,
  ⟨[16,10,10,8],0x1,0x0,273⟩,
  ⟨[16,11,8,8],0x1,0x0,276⟩,
  ⟨[16,11,9,7],0x1,0x0,277⟩,
  ⟨[16,11,9,8],0x1,0x0,278⟩,
  ⟨[16,11,10,6],0x1,0x0,280⟩,
  ⟨[16,11,10,7],0x1,0x0,281⟩,
  ⟨[16,11,11,6],0x1,0x0,285⟩,
  ⟨[16,12,8,8],0x1,0x0,291⟩,
  ⟨[16,12,9,7],0x1,0x0,292⟩,
  ⟨[16,12,10,6],0x1,0x0,295⟩]
def gateData76 : Array RowGate := #[
  ⟨[16,15,15,14],0x1,0x0,440⟩,
  ⟨[16,16,14,14],0x1,0x0,483⟩,
  ⟨[16,16,15,13],0x1,0x0,493⟩,
  ⟨[16,16,16,12],0x1,0x0,502⟩,
  ⟨[17,8,8,8],0x1,0x0,262⟩,
  ⟨[17,9,8,8],0x1,0x0,263⟩,
  ⟨[17,9,9,7],0x1,0x0,264⟩,
  ⟨[17,9,9,8],0x1,0x0,265⟩,
  ⟨[17,10,8,8],0x1,0x0,267⟩,
  ⟨[17,10,9,7],0x1,0x0,268⟩,
  ⟨[17,10,10,6],0x1,0x0,271⟩,
  ⟨[17,15,14,14],0x1,0x0,429⟩,
  ⟨[17,15,15,13],0x1,0x0,439⟩,
  ⟨[17,16,14,13],0x1,0x0,482⟩,
  ⟨[17,16,15,12],0x1,0x0,492⟩,
  ⟨[17,16,16,11],0x1,0x0,501⟩]
def gateData77 : Array RowGate := #[
  ⟨[17,17,13,13],0x1,0x0,534⟩,
  ⟨[17,17,14,12],0x1,0x0,542⟩,
  ⟨[17,17,15,11],0x1,0x0,550⟩,
  ⟨[17,17,16,10],0x1,0x0,557⟩,
  ⟨[17,17,17,9],0x1,0x0,563⟩,
  ⟨[18,8,8,8],0x1,0x0,262⟩,
  ⟨[18,14,14,14],0x1,0x0,387⟩,
  ⟨[18,15,14,13],0x1,0x0,428⟩,
  ⟨[18,15,15,12],0x1,0x0,438⟩,
  ⟨[18,16,13,13],0x1,0x0,473⟩,
  ⟨[18,16,14,12],0x1,0x0,481⟩,
  ⟨[18,16,15,11],0x1,0x0,491⟩,
  ⟨[18,16,16,10],0x1,0x0,500⟩,
  ⟨[18,17,13,12],0x1,0x0,533⟩,
  ⟨[18,17,14,11],0x1,0x0,541⟩,
  ⟨[18,17,15,10],0x1,0x0,549⟩]
def gateData78 : Array RowGate := #[
  ⟨[18,17,16,9],0x1,0x0,556⟩,
  ⟨[18,17,17,8],0x1,0x0,562⟩,
  ⟨[18,18,12,12],0x1,0x0,586⟩,
  ⟨[18,18,13,11],0x1,0x0,593⟩,
  ⟨[18,18,14,10],0x1,0x0,599⟩,
  ⟨[18,18,15,9],0x1,0x0,605⟩,
  ⟨[18,18,16,8],0x1,0x0,610⟩,
  ⟨[18,18,17,7],0x1,0x0,614⟩,
  ⟨[18,18,18,6],0x1,0x0,617⟩,
  ⟨[19,14,14,13],0x1,0x0,386⟩,
  ⟨[19,15,13,13],0x1,0x0,419⟩,
  ⟨[19,15,14,12],0x1,0x0,427⟩,
  ⟨[19,15,15,11],0x1,0x0,437⟩,
  ⟨[19,16,13,12],0x1,0x0,472⟩,
  ⟨[19,16,14,11],0x1,0x0,480⟩,
  ⟨[19,16,15,10],0x1,0x0,490⟩]
def gateData79 : Array RowGate := #[
  ⟨[19,16,16,9],0x1,0x0,499⟩,
  ⟨[19,17,12,12],0x1,0x0,525⟩,
  ⟨[19,17,13,11],0x1,0x0,532⟩,
  ⟨[19,17,14,10],0x1,0x0,540⟩,
  ⟨[19,17,15,9],0x1,0x0,548⟩,
  ⟨[19,17,16,8],0x1,0x0,555⟩,
  ⟨[19,17,17,7],0x1,0x0,561⟩,
  ⟨[19,18,12,11],0x1,0x0,585⟩,
  ⟨[19,18,13,10],0x1,0x0,592⟩,
  ⟨[19,18,14,9],0x1,0x0,598⟩,
  ⟨[19,18,15,8],0x1,0x0,604⟩,
  ⟨[19,18,16,7],0x1,0x0,609⟩,
  ⟨[19,18,17,6],0x1,0x0,613⟩,
  ⟨[19,18,18,5],0x1,0x0,616⟩,
  ⟨[19,19,11,11],0x1,0x0,632⟩,
  ⟨[19,19,12,10],0x1,0x0,638⟩]
def gateData80 : Array RowGate := #[
  ⟨[19,19,13,9],0x1,0x0,643⟩,
  ⟨[19,19,14,8],0x1,0x0,647⟩,
  ⟨[19,19,15,7],0x1,0x0,651⟩,
  ⟨[19,19,16,6],0x1,0x0,654⟩,
  ⟨[19,19,17,5],0x1,0x0,656⟩,
  ⟨[19,19,18,4],0x1,0x0,657⟩,
  ⟨[20,14,13,13],0x1,0x0,377⟩,
  ⟨[20,14,14,12],0x1,0x0,385⟩,
  ⟨[20,15,13,12],0x1,0x0,418⟩,
  ⟨[20,15,14,11],0x1,0x0,426⟩,
  ⟨[20,15,15,10],0x1,0x0,436⟩,
  ⟨[20,16,12,12],0x1,0x0,464⟩,
  ⟨[20,16,13,11],0x1,0x0,471⟩,
  ⟨[20,16,14,10],0x1,0x0,479⟩,
  ⟨[20,16,15,9],0x1,0x0,489⟩,
  ⟨[20,16,16,8],0x1,0x0,498⟩]
def gateData81 : Array RowGate := #[
  ⟨[20,17,12,11],0x1,0x0,524⟩,
  ⟨[20,17,13,10],0x1,0x0,531⟩,
  ⟨[20,17,14,9],0x1,0x0,539⟩,
  ⟨[20,17,15,8],0x1,0x0,547⟩,
  ⟨[20,17,16,7],0x1,0x0,554⟩,
  ⟨[20,17,17,6],0x1,0x0,560⟩,
  ⟨[20,18,11,11],0x1,0x0,578⟩,
  ⟨[20,18,12,10],0x1,0x0,584⟩,
  ⟨[20,18,13,9],0x1,0x0,591⟩,
  ⟨[20,18,14,8],0x1,0x0,597⟩,
  ⟨[20,18,15,7],0x1,0x0,603⟩,
  ⟨[20,18,16,6],0x1,0x0,608⟩,
  ⟨[20,18,17,5],0x1,0x0,612⟩,
  ⟨[20,18,18,4],0x1,0x0,615⟩,
  ⟨[20,19,11,10],0x1,0x0,631⟩,
  ⟨[20,19,12,9],0x1,0x0,637⟩]
def gateData82 : Array RowGate := #[
  ⟨[20,19,13,8],0x1,0x0,642⟩,
  ⟨[20,19,14,7],0x1,0x0,646⟩,
  ⟨[20,19,15,6],0x1,0x0,650⟩,
  ⟨[20,19,16,5],0x1,0x0,653⟩,
  ⟨[20,19,17,4],0x1,0x0,655⟩,
  ⟨[20,20,10,10],0x1,0x0,666⟩,
  ⟨[20,20,11,9],0x1,0x0,670⟩,
  ⟨[20,20,12,8],0x1,0x0,674⟩,
  ⟨[20,20,13,7],0x1,0x0,677⟩,
  ⟨[20,20,14,6],0x1,0x0,679⟩,
  ⟨[20,20,15,5],0x1,0x0,681⟩,
  ⟨[20,20,16,4],0x1,0x0,682⟩,
  ⟨[21,13,13,13],0x1,0x0,345⟩,
  ⟨[21,14,13,12],0x1,0x0,376⟩,
  ⟨[21,14,14,11],0x1,0x0,384⟩,
  ⟨[21,15,12,12],0x1,0x0,410⟩]
def gateData83 : Array RowGate := #[
  ⟨[21,15,13,11],0x1,0x0,417⟩,
  ⟨[21,15,14,10],0x1,0x0,425⟩,
  ⟨[21,15,15,9],0x1,0x0,435⟩,
  ⟨[21,16,12,11],0x1,0x0,463⟩,
  ⟨[21,16,13,10],0x1,0x0,470⟩,
  ⟨[21,16,14,9],0x1,0x0,478⟩,
  ⟨[21,16,15,8],0x1,0x0,488⟩,
  ⟨[21,16,16,7],0x1,0x0,497⟩,
  ⟨[21,17,11,11],0x1,0x0,517⟩,
  ⟨[21,17,12,10],0x1,0x0,523⟩,
  ⟨[21,17,13,9],0x1,0x0,530⟩,
  ⟨[21,17,14,8],0x1,0x0,538⟩,
  ⟨[21,17,15,7],0x1,0x0,546⟩,
  ⟨[21,17,16,6],0x1,0x0,553⟩,
  ⟨[21,17,17,5],0x1,0x0,559⟩,
  ⟨[21,18,11,10],0x1,0x0,577⟩]
def gateData84 : Array RowGate := #[
  ⟨[21,18,12,9],0x1,0x0,583⟩,
  ⟨[21,18,13,8],0x1,0x0,590⟩,
  ⟨[21,18,14,7],0x1,0x0,596⟩,
  ⟨[21,18,15,6],0x1,0x0,602⟩,
  ⟨[21,18,16,5],0x1,0x0,607⟩,
  ⟨[21,18,17,4],0x1,0x0,611⟩,
  ⟨[21,19,10,10],0x1,0x0,626⟩,
  ⟨[21,19,11,9],0x1,0x0,630⟩,
  ⟨[21,19,12,8],0x1,0x0,636⟩,
  ⟨[21,19,13,7],0x1,0x0,641⟩,
  ⟨[21,19,14,6],0x1,0x0,645⟩,
  ⟨[21,19,15,5],0x1,0x0,649⟩,
  ⟨[21,19,16,4],0x1,0x0,652⟩,
  ⟨[21,20,10,9],0x1,0x0,665⟩,
  ⟨[21,20,11,8],0x1,0x0,669⟩,
  ⟨[21,20,12,7],0x1,0x0,673⟩]
def gateData85 : Array RowGate := #[
  ⟨[21,20,13,6],0x1,0x0,676⟩,
  ⟨[21,20,14,5],0x1,0x0,678⟩,
  ⟨[21,20,15,4],0x1,0x0,680⟩,
  ⟨[21,21,9,9],0x1,0x0,687⟩,
  ⟨[21,21,10,8],0x1,0x0,690⟩,
  ⟨[21,21,11,7],0x1,0x0,692⟩,
  ⟨[21,21,12,6],0x1,0x0,694⟩,
  ⟨[21,21,13,5],0x1,0x0,695⟩,
  ⟨[22,13,13,12],0x1,0x0,344⟩,
  ⟨[22,14,12,12],0x1,0x0,368⟩,
  ⟨[22,14,13,11],0x1,0x0,375⟩,
  ⟨[22,14,14,10],0x1,0x0,383⟩,
  ⟨[22,15,12,11],0x1,0x0,409⟩,
  ⟨[22,15,13,10],0x1,0x0,416⟩,
  ⟨[22,15,14,9],0x1,0x0,424⟩,
  ⟨[22,15,15,8],0x1,0x0,434⟩]
def gateData86 : Array RowGate := #[
  ⟨[22,16,11,11],0x1,0x0,456⟩,
  ⟨[22,16,12,10],0x1,0x0,462⟩,
  ⟨[22,16,13,9],0x1,0x0,469⟩,
  ⟨[22,16,14,8],0x1,0x0,477⟩,
  ⟨[22,16,15,7],0x1,0x0,487⟩,
  ⟨[22,16,16,6],0x1,0x0,496⟩,
  ⟨[22,17,11,10],0x1,0x0,516⟩,
  ⟨[22,17,12,9],0x1,0x0,522⟩,
  ⟨[22,17,13,8],0x1,0x0,529⟩,
  ⟨[22,17,14,7],0x1,0x0,537⟩,
  ⟨[22,17,15,6],0x1,0x0,545⟩,
  ⟨[22,17,16,5],0x1,0x0,552⟩,
  ⟨[22,17,17,4],0x1,0x0,558⟩,
  ⟨[22,18,10,10],0x1,0x0,572⟩,
  ⟨[22,18,11,9],0x1,0x0,576⟩,
  ⟨[22,18,12,8],0x1,0x0,582⟩]
def gateData87 : Array RowGate := #[
  ⟨[22,18,13,7],0x1,0x0,589⟩,
  ⟨[22,18,14,6],0x1,0x0,595⟩,
  ⟨[22,18,15,5],0x1,0x0,601⟩,
  ⟨[22,18,16,4],0x1,0x0,606⟩,
  ⟨[22,19,10,9],0x1,0x0,625⟩,
  ⟨[22,19,11,8],0x1,0x0,629⟩,
  ⟨[22,19,12,7],0x1,0x0,635⟩,
  ⟨[22,19,13,6],0x1,0x0,640⟩,
  ⟨[22,19,14,5],0x1,0x0,644⟩,
  ⟨[22,19,15,4],0x1,0x0,648⟩,
  ⟨[22,20,9,9],0x1,0x0,661⟩,
  ⟨[22,20,10,8],0x1,0x0,664⟩,
  ⟨[22,20,11,7],0x1,0x0,668⟩,
  ⟨[22,20,12,6],0x1,0x0,672⟩,
  ⟨[22,20,13,5],0x1,0x0,675⟩,
  ⟨[22,21,9,8],0x1,0x0,686⟩]
def gateData88 : Array RowGate := #[
  ⟨[22,21,10,7],0x1,0x0,689⟩,
  ⟨[22,21,11,6],0x1,0x0,691⟩,
  ⟨[22,21,12,5],0x1,0x0,693⟩,
  ⟨[22,22,8,8],0x1,0x0,698⟩,
  ⟨[22,22,9,7],0x1,0x0,699⟩,
  ⟨[22,22,10,6],0x1,0x0,700⟩,
  ⟨[23,13,12,12],0x1,0x0,336⟩,
  ⟨[23,13,13,11],0x1,0x0,343⟩,
  ⟨[23,14,12,11],0x1,0x0,367⟩,
  ⟨[23,14,13,10],0x1,0x0,374⟩,
  ⟨[23,14,14,9],0x1,0x0,382⟩,
  ⟨[23,15,11,11],0x1,0x0,402⟩,
  ⟨[23,15,12,10],0x1,0x0,408⟩,
  ⟨[23,15,13,9],0x1,0x0,415⟩,
  ⟨[23,15,14,8],0x1,0x0,423⟩,
  ⟨[23,15,15,7],0x1,0x0,433⟩]
def gateData89 : Array RowGate := #[
  ⟨[23,16,11,10],0x1,0x0,455⟩,
  ⟨[23,16,12,9],0x1,0x0,461⟩,
  ⟨[23,16,13,8],0x1,0x0,468⟩,
  ⟨[23,16,14,7],0x1,0x0,476⟩,
  ⟨[23,16,15,6],0x1,0x0,486⟩,
  ⟨[23,16,16,5],0x1,0x0,495⟩,
  ⟨[23,17,10,10],0x1,0x0,511⟩,
  ⟨[23,17,11,9],0x1,0x0,515⟩,
  ⟨[23,17,12,8],0x1,0x0,521⟩,
  ⟨[23,17,13,7],0x1,0x0,528⟩,
  ⟨[23,17,14,6],0x1,0x0,536⟩,
  ⟨[23,17,15,5],0x1,0x0,544⟩,
  ⟨[23,17,16,4],0x1,0x0,551⟩,
  ⟨[23,18,10,9],0x1,0x0,571⟩,
  ⟨[23,18,11,8],0x1,0x0,575⟩,
  ⟨[23,18,12,7],0x1,0x0,581⟩]
def gateData90 : Array RowGate := #[
  ⟨[23,18,13,6],0x1,0x0,588⟩,
  ⟨[23,18,14,5],0x1,0x0,594⟩,
  ⟨[23,18,15,4],0x1,0x0,600⟩,
  ⟨[23,19,9,9],0x1,0x0,621⟩,
  ⟨[23,19,10,8],0x1,0x0,624⟩,
  ⟨[23,19,11,7],0x1,0x0,628⟩,
  ⟨[23,19,12,6],0x1,0x0,634⟩,
  ⟨[23,19,13,5],0x1,0x0,639⟩,
  ⟨[23,20,9,8],0x1,0x0,660⟩,
  ⟨[23,20,10,7],0x1,0x0,663⟩,
  ⟨[23,20,11,6],0x1,0x0,667⟩,
  ⟨[23,20,12,5],0x1,0x0,671⟩,
  ⟨[23,21,8,8],0x1,0x0,684⟩,
  ⟨[23,21,9,7],0x1,0x0,685⟩,
  ⟨[23,21,10,6],0x1,0x0,688⟩,
  ⟨[24,12,12,12],0x1,0x0,313⟩]
def gateData91 : Array RowGate := #[
  ⟨[24,13,12,11],0x1,0x0,335⟩,
  ⟨[24,13,13,10],0x1,0x0,342⟩,
  ⟨[24,14,11,11],0x1,0x0,360⟩,
  ⟨[24,14,12,10],0x1,0x0,366⟩,
  ⟨[24,14,13,9],0x1,0x0,373⟩,
  ⟨[24,14,14,8],0x1,0x0,381⟩,
  ⟨[24,15,11,10],0x1,0x0,401⟩,
  ⟨[24,15,12,9],0x1,0x0,407⟩,
  ⟨[24,15,13,8],0x1,0x0,414⟩,
  ⟨[24,15,14,7],0x1,0x0,422⟩,
  ⟨[24,15,15,6],0x1,0x0,432⟩,
  ⟨[24,16,10,10],0x1,0x0,450⟩,
  ⟨[24,16,11,9],0x1,0x0,454⟩,
  ⟨[24,16,12,8],0x1,0x0,460⟩,
  ⟨[24,16,13,7],0x1,0x0,467⟩,
  ⟨[24,16,14,6],0x1,0x0,475⟩]
def gateData92 : Array RowGate := #[
  ⟨[24,16,15,5],0x1,0x0,485⟩,
  ⟨[24,16,16,4],0x1,0x0,494⟩,
  ⟨[24,17,10,9],0x1,0x0,510⟩,
  ⟨[24,17,11,8],0x1,0x0,514⟩,
  ⟨[24,17,12,7],0x1,0x0,520⟩,
  ⟨[24,17,13,6],0x1,0x0,527⟩,
  ⟨[24,17,14,5],0x1,0x0,535⟩,
  ⟨[24,17,15,4],0x1,0x0,543⟩,
  ⟨[24,18,9,9],0x1,0x0,567⟩,
  ⟨[24,18,10,8],0x1,0x0,570⟩,
  ⟨[24,18,11,7],0x1,0x0,574⟩,
  ⟨[24,18,12,6],0x1,0x0,580⟩,
  ⟨[24,18,13,5],0x1,0x0,587⟩,
  ⟨[24,19,9,8],0x1,0x0,620⟩,
  ⟨[24,19,10,7],0x1,0x0,623⟩,
  ⟨[24,19,11,6],0x1,0x0,627⟩]
def gateData93 : Array RowGate := #[
  ⟨[24,19,12,5],0x1,0x0,633⟩,
  ⟨[24,20,8,8],0x1,0x0,658⟩,
  ⟨[24,20,9,7],0x1,0x0,659⟩,
  ⟨[24,20,10,6],0x1,0x0,662⟩,
  ⟨[25,12,12,11],0x1,0x0,312⟩,
  ⟨[25,13,11,11],0x1,0x0,328⟩,
  ⟨[25,13,12,10],0x1,0x0,334⟩,
  ⟨[25,13,13,9],0x1,0x0,341⟩,
  ⟨[25,14,11,10],0x1,0x0,359⟩,
  ⟨[25,14,12,9],0x1,0x0,365⟩,
  ⟨[25,14,13,8],0x1,0x0,372⟩,
  ⟨[25,14,14,7],0x1,0x0,380⟩,
  ⟨[25,15,10,10],0x1,0x0,396⟩,
  ⟨[25,15,11,9],0x1,0x0,400⟩,
  ⟨[25,15,12,8],0x1,0x0,406⟩,
  ⟨[25,15,13,7],0x1,0x0,413⟩]
def gateData94 : Array RowGate := #[
  ⟨[25,15,14,6],0x1,0x0,421⟩,
  ⟨[25,15,15,5],0x1,0x0,431⟩,
  ⟨[25,16,10,9],0x1,0x0,449⟩,
  ⟨[25,16,11,8],0x1,0x0,453⟩,
  ⟨[25,16,12,7],0x1,0x0,459⟩,
  ⟨[25,16,13,6],0x1,0x0,466⟩,
  ⟨[25,16,14,5],0x1,0x0,474⟩,
  ⟨[25,16,15,4],0x1,0x0,484⟩,
  ⟨[25,17,9,9],0x1,0x0,506⟩,
  ⟨[25,17,10,8],0x1,0x0,509⟩,
  ⟨[25,17,11,7],0x1,0x0,513⟩,
  ⟨[25,17,12,6],0x1,0x0,519⟩,
  ⟨[25,17,13,5],0x1,0x0,526⟩,
  ⟨[25,18,9,8],0x1,0x0,566⟩,
  ⟨[25,18,10,7],0x1,0x0,569⟩,
  ⟨[25,18,11,6],0x1,0x0,573⟩]
def gateData95 : Array RowGate := #[
  ⟨[25,18,12,5],0x1,0x0,579⟩,
  ⟨[25,19,8,8],0x1,0x0,618⟩,
  ⟨[25,19,9,7],0x1,0x0,619⟩,
  ⟨[25,19,10,6],0x1,0x0,622⟩,
  ⟨[26,12,11,11],0x1,0x0,305⟩,
  ⟨[26,12,12,10],0x1,0x0,311⟩,
  ⟨[26,13,11,10],0x1,0x0,327⟩,
  ⟨[26,13,12,9],0x1,0x0,333⟩,
  ⟨[26,13,13,8],0x1,0x0,340⟩,
  ⟨[26,14,10,10],0x1,0x0,354⟩,
  ⟨[26,14,11,9],0x1,0x0,358⟩,
  ⟨[26,14,12,8],0x1,0x0,364⟩,
  ⟨[26,14,13,7],0x1,0x0,371⟩,
  ⟨[26,14,14,6],0x1,0x0,379⟩,
  ⟨[26,15,10,9],0x1,0x0,395⟩,
  ⟨[26,15,11,8],0x1,0x0,399⟩]
def gateData96 : Array RowGate := #[
  ⟨[26,15,12,7],0x1,0x0,405⟩,
  ⟨[26,15,13,6],0x1,0x0,412⟩,
  ⟨[26,15,14,5],0x1,0x0,420⟩,
  ⟨[26,15,15,4],0x1,0x0,430⟩,
  ⟨[26,16,9,9],0x1,0x0,445⟩,
  ⟨[26,16,10,8],0x1,0x0,448⟩,
  ⟨[26,16,11,7],0x1,0x0,452⟩,
  ⟨[26,16,12,6],0x1,0x0,458⟩,
  ⟨[26,16,13,5],0x1,0x0,465⟩,
  ⟨[26,17,9,8],0x1,0x0,505⟩,
  ⟨[26,17,10,7],0x1,0x0,508⟩,
  ⟨[26,17,11,6],0x1,0x0,512⟩,
  ⟨[26,17,12,5],0x1,0x0,518⟩,
  ⟨[26,18,8,8],0x1,0x0,564⟩,
  ⟨[26,18,9,7],0x1,0x0,565⟩,
  ⟨[26,18,10,6],0x1,0x0,568⟩]
def gateData97 : Array RowGate := #[
  ⟨[27,11,11,11],0x1,0x0,290⟩,
  ⟨[27,12,11,10],0x1,0x0,304⟩,
  ⟨[27,12,12,9],0x1,0x0,310⟩,
  ⟨[27,13,10,10],0x1,0x0,322⟩,
  ⟨[27,13,11,9],0x1,0x0,326⟩,
  ⟨[27,13,12,8],0x1,0x0,332⟩,
  ⟨[27,13,13,7],0x1,0x0,339⟩,
  ⟨[27,14,10,9],0x1,0x0,353⟩,
  ⟨[27,14,11,8],0x1,0x0,357⟩,
  ⟨[27,14,12,7],0x1,0x0,363⟩,
  ⟨[27,14,13,6],0x1,0x0,370⟩,
  ⟨[27,14,14,5],0x1,0x0,378⟩,
  ⟨[27,15,9,9],0x1,0x0,391⟩,
  ⟨[27,15,10,8],0x1,0x0,394⟩,
  ⟨[27,15,11,7],0x1,0x0,398⟩,
  ⟨[27,15,12,6],0x1,0x0,404⟩]
def gateData98 : Array RowGate := #[
  ⟨[27,15,13,5],0x1,0x0,411⟩,
  ⟨[27,16,9,8],0x1,0x0,444⟩,
  ⟨[27,16,10,7],0x1,0x0,447⟩,
  ⟨[27,16,11,6],0x1,0x0,451⟩,
  ⟨[27,16,12,5],0x1,0x0,457⟩,
  ⟨[27,17,8,8],0x1,0x0,503⟩,
  ⟨[27,17,9,7],0x1,0x0,504⟩,
  ⟨[27,17,10,6],0x1,0x0,507⟩,
  ⟨[28,11,11,10],0x1,0x0,289⟩,
  ⟨[28,12,10,10],0x1,0x0,299⟩,
  ⟨[28,12,11,9],0x1,0x0,303⟩,
  ⟨[28,12,12,8],0x1,0x0,309⟩,
  ⟨[28,13,10,9],0x1,0x0,321⟩,
  ⟨[28,13,11,8],0x1,0x0,325⟩,
  ⟨[28,13,12,7],0x1,0x0,331⟩,
  ⟨[28,13,13,6],0x1,0x0,338⟩]
def gateData99 : Array RowGate := #[
  ⟨[28,14,9,9],0x1,0x0,349⟩,
  ⟨[28,14,10,8],0x1,0x0,352⟩,
  ⟨[28,14,11,7],0x1,0x0,356⟩,
  ⟨[28,14,12,6],0x1,0x0,362⟩,
  ⟨[28,14,13,5],0x1,0x0,369⟩,
  ⟨[28,15,9,8],0x1,0x0,390⟩,
  ⟨[28,15,10,7],0x1,0x0,393⟩,
  ⟨[28,15,11,6],0x1,0x0,397⟩,
  ⟨[28,15,12,5],0x1,0x0,403⟩,
  ⟨[28,16,8,8],0x1,0x0,442⟩,
  ⟨[28,16,9,7],0x1,0x0,443⟩,
  ⟨[28,16,10,6],0x1,0x0,446⟩,
  ⟨[29,11,10,10],0x1,0x0,284⟩,
  ⟨[29,11,11,9],0x1,0x0,288⟩,
  ⟨[29,12,10,9],0x1,0x0,298⟩,
  ⟨[29,12,11,8],0x1,0x0,302⟩]
def gateData100 : Array RowGate := #[
  ⟨[29,12,12,7],0x1,0x0,308⟩,
  ⟨[29,13,9,9],0x1,0x0,317⟩,
  ⟨[29,13,10,8],0x1,0x0,320⟩,
  ⟨[29,13,11,7],0x1,0x0,324⟩,
  ⟨[29,13,12,6],0x1,0x0,330⟩,
  ⟨[29,13,13,5],0x1,0x0,337⟩,
  ⟨[29,14,9,8],0x1,0x0,348⟩,
  ⟨[29,14,10,7],0x1,0x0,351⟩,
  ⟨[29,14,11,6],0x1,0x0,355⟩,
  ⟨[29,14,12,5],0x1,0x0,361⟩,
  ⟨[29,15,8,8],0x1,0x0,388⟩,
  ⟨[29,15,9,7],0x1,0x0,389⟩,
  ⟨[29,15,10,6],0x1,0x0,392⟩,
  ⟨[30,10,10,10],0x1,0x0,275⟩,
  ⟨[30,11,10,9],0x1,0x0,283⟩,
  ⟨[30,11,11,8],0x1,0x0,287⟩]
def gateData101 : Array RowGate := #[
  ⟨[30,12,9,9],0x1,0x0,294⟩,
  ⟨[30,12,10,8],0x1,0x0,297⟩,
  ⟨[30,12,11,7],0x1,0x0,301⟩,
  ⟨[30,12,12,6],0x1,0x0,307⟩,
  ⟨[30,13,9,8],0x1,0x0,316⟩,
  ⟨[30,13,10,7],0x1,0x0,319⟩,
  ⟨[30,13,11,6],0x1,0x0,323⟩,
  ⟨[30,13,12,5],0x1,0x0,329⟩,
  ⟨[30,14,8,8],0x1,0x0,346⟩,
  ⟨[30,14,9,7],0x1,0x0,347⟩,
  ⟨[30,14,10,6],0x1,0x0,350⟩,
  ⟨[31,10,10,9],0x1,0x0,274⟩,
  ⟨[31,11,9,9],0x1,0x0,279⟩,
  ⟨[31,11,10,8],0x1,0x0,282⟩,
  ⟨[31,11,11,7],0x1,0x0,286⟩,
  ⟨[31,12,9,8],0x1,0x0,293⟩]
def gateData102 : Array RowGate := #[
  ⟨[31,12,10,7],0x1,0x0,296⟩,
  ⟨[31,12,11,6],0x1,0x0,300⟩,
  ⟨[31,12,12,5],0x1,0x0,306⟩,
  ⟨[31,13,8,8],0x1,0x0,314⟩,
  ⟨[31,13,9,7],0x1,0x0,315⟩,
  ⟨[31,13,10,6],0x1,0x0,318⟩,
  ⟨[32,10,9,9],0x1,0x0,270⟩,
  ⟨[32,10,10,8],0x1,0x0,273⟩,
  ⟨[32,11,9,8],0x1,0x0,278⟩,
  ⟨[32,11,10,7],0x1,0x0,281⟩,
  ⟨[32,11,11,6],0x1,0x0,285⟩,
  ⟨[32,12,8,8],0x1,0x0,291⟩,
  ⟨[32,12,9,7],0x1,0x0,292⟩,
  ⟨[32,12,10,6],0x1,0x0,295⟩,
  ⟨[33,9,9,9],0x1,0x0,266⟩,
  ⟨[33,10,9,8],0x1,0x0,269⟩]
def gateData103 : Array RowGate := #[
  ⟨[33,10,10,7],0x1,0x0,272⟩,
  ⟨[33,11,8,8],0x1,0x0,276⟩,
  ⟨[33,11,9,7],0x1,0x0,277⟩,
  ⟨[33,11,10,6],0x1,0x0,280⟩,
  ⟨[34,9,9,8],0x1,0x0,265⟩,
  ⟨[34,10,8,8],0x1,0x0,267⟩,
  ⟨[34,10,9,7],0x1,0x0,268⟩,
  ⟨[34,10,10,6],0x1,0x0,271⟩,
  ⟨[35,9,8,8],0x1,0x0,263⟩,
  ⟨[35,9,9,7],0x1,0x0,264⟩,
  ⟨[36,8,8,8],0x1,0x0,262⟩,
  ⟨[8,8,8,8,8],0x2,0x0,900⟩,
  ⟨[9,8,8,8,8],0x2,0x0,900⟩,
  ⟨[9,9,8,8,8],0x2,0x100,901⟩,
  ⟨[9,9,9,8,8],0x1,0x0,902⟩,
  ⟨[9,9,9,9,7],0x1,0x0,903⟩]
def gateData104 : Array RowGate := #[
  ⟨[9,9,9,9,8],0x1,0x0,904⟩,
  ⟨[9,9,9,9,9],0x1,0x0,905⟩,
  ⟨[10,8,8,8,8],0x1,0x0,900⟩,
  ⟨[10,9,8,8,8],0x1,0x0,901⟩,
  ⟨[10,9,9,8,8],0x1,0x0,902⟩,
  ⟨[10,9,9,9,7],0x1,0x0,903⟩,
  ⟨[10,9,9,9,8],0x1,0x0,904⟩,
  ⟨[10,9,9,9,9],0x1,0x0,905⟩,
  ⟨[10,10,8,8,8],0x1,0x0,906⟩,
  ⟨[10,10,9,8,8],0x1,0x0,907⟩,
  ⟨[10,10,9,9,7],0x1,0x0,908⟩,
  ⟨[10,10,9,9,8],0x1,0x0,909⟩,
  ⟨[10,10,9,9,9],0x1,0x0,910⟩,
  ⟨[10,10,10,8,8],0x1,0x0,911⟩,
  ⟨[10,10,10,9,7],0x1,0x0,912⟩,
  ⟨[10,10,10,9,8],0x1,0x0,913⟩]
def gateData105 : Array RowGate := #[
  ⟨[10,10,10,9,9],0x1,0x0,914⟩,
  ⟨[10,10,10,10,6],0x1,0x0,915⟩,
  ⟨[10,10,10,10,7],0x1,0x0,916⟩,
  ⟨[10,10,10,10,8],0x1,0x0,917⟩,
  ⟨[10,10,10,10,9],0x1,0x0,918⟩,
  ⟨[10,10,10,10,10],0x1,0x0,919⟩,
  ⟨[10,10,11,11,11],0x1,0x0,920⟩,
  ⟨[11,8,8,8,8],0x1,0x0,900⟩,
  ⟨[11,9,8,8,8],0x1,0x0,901⟩,
  ⟨[11,9,9,8,8],0x1,0x0,902⟩,
  ⟨[11,9,9,9,7],0x1,0x0,903⟩,
  ⟨[11,9,9,9,8],0x1,0x0,904⟩,
  ⟨[11,9,9,9,9],0x1,0x0,905⟩,
  ⟨[11,10,8,8,8],0x1,0x0,906⟩,
  ⟨[11,10,9,8,8],0x1,0x0,907⟩,
  ⟨[11,10,9,9,7],0x1,0x0,908⟩]
def gateData106 : Array RowGate := #[
  ⟨[11,10,9,9,8],0x1,0x0,909⟩,
  ⟨[11,10,9,9,9],0x1,0x0,910⟩,
  ⟨[11,10,10,8,8],0x1,0x0,911⟩,
  ⟨[11,10,10,9,7],0x1,0x0,912⟩,
  ⟨[11,10,10,9,8],0x1,0x0,913⟩,
  ⟨[11,10,10,9,9],0x1,0x0,914⟩,
  ⟨[11,10,10,10,6],0x1,0x0,915⟩,
  ⟨[11,10,10,10,7],0x1,0x0,916⟩,
  ⟨[11,10,10,10,8],0x1,0x0,917⟩,
  ⟨[11,11,8,8,8],0x1,0x0,921⟩,
  ⟨[11,11,9,8,8],0x1,0x0,922⟩,
  ⟨[11,11,9,9,7],0x1,0x0,923⟩,
  ⟨[11,11,9,9,8],0x1,0x0,924⟩,
  ⟨[11,11,9,9,9],0x1,0x0,925⟩,
  ⟨[11,11,10,8,8],0x1,0x0,926⟩,
  ⟨[11,11,10,9,7],0x1,0x0,927⟩]
def gateData107 : Array RowGate := #[
  ⟨[11,11,10,9,8],0x1,0x0,928⟩,
  ⟨[11,11,10,10,6],0x1,0x0,930⟩,
  ⟨[11,11,11,8,8],0x1,0x0,935⟩,
  ⟨[11,11,11,9,7],0x1,0x0,936⟩,
  ⟨[11,11,11,10,6],0x1,0x0,939⟩,
  ⟨[12,8,8,8,8],0x1,0x0,900⟩,
  ⟨[12,9,8,8,8],0x1,0x0,901⟩,
  ⟨[12,9,9,8,8],0x1,0x0,902⟩,
  ⟨[12,9,9,9,7],0x1,0x0,903⟩,
  ⟨[12,9,9,9,8],0x1,0x0,904⟩,
  ⟨[12,9,9,9,9],0x1,0x0,905⟩,
  ⟨[12,10,8,8,8],0x1,0x0,906⟩,
  ⟨[12,10,9,8,8],0x1,0x0,907⟩,
  ⟨[12,10,9,9,7],0x1,0x0,908⟩,
  ⟨[12,10,9,9,8],0x1,0x0,909⟩,
  ⟨[12,10,10,8,8],0x1,0x0,911⟩]
def gateData108 : Array RowGate := #[
  ⟨[12,10,10,9,7],0x1,0x0,912⟩,
  ⟨[12,10,10,10,6],0x1,0x0,915⟩,
  ⟨[12,11,8,8,8],0x1,0x0,921⟩,
  ⟨[12,11,9,8,8],0x1,0x0,922⟩,
  ⟨[12,11,9,9,7],0x1,0x0,923⟩,
  ⟨[12,12,8,8,8],0x1,0x0,950⟩,
  ⟨[12,12,12,12,12],0x1,0x0,1001⟩,
  ⟨[13,8,8,8,8],0x1,0x0,900⟩,
  ⟨[13,9,8,8,8],0x1,0x0,901⟩,
  ⟨[13,9,9,8,8],0x1,0x0,902⟩,
  ⟨[13,9,9,9,7],0x1,0x0,903⟩,
  ⟨[13,10,8,8,8],0x1,0x0,906⟩,
  ⟨[13,12,12,12,11],0x1,0x0,1000⟩,
  ⟨[13,13,12,11,11],0x1,0x0,1045⟩,
  ⟨[13,13,12,12,10],0x1,0x0,1051⟩,
  ⟨[13,13,13,11,10],0x1,0x0,1065⟩]
def gateData109 : Array RowGate := #[
  ⟨[13,13,13,12,9],0x1,0x0,1070⟩,
  ⟨[13,13,13,13,8],0x1,0x0,1074⟩,
  ⟨[14,8,8,8,8],0x1,0x0,900⟩,
  ⟨[14,12,12,11,11],0x1,0x0,993⟩,
  ⟨[14,12,12,12,10],0x1,0x0,999⟩,
  ⟨[14,13,11,11,11],0x1,0x0,1030⟩,
  ⟨[14,13,12,11,10],0x1,0x0,1044⟩,
  ⟨[14,13,12,12,9],0x1,0x0,1050⟩,
  ⟨[14,13,13,10,10],0x1,0x0,1060⟩,
  ⟨[14,13,13,11,9],0x1,0x0,1064⟩,
  ⟨[14,13,13,12,8],0x1,0x0,1069⟩,
  ⟨[14,13,13,13,7],0x1,0x0,1073⟩,
  ⟨[14,14,11,11,10],0x1,0x0,1102⟩,
  ⟨[14,14,12,10,10],0x1,0x0,1111⟩,
  ⟨[14,14,12,11,9],0x1,0x0,1115⟩,
  ⟨[14,14,12,12,8],0x1,0x0,1119⟩]
def gateData110 : Array RowGate := #[
  ⟨[14,14,13,10,9],0x1,0x0,1127⟩,
  ⟨[14,14,13,11,8],0x1,0x0,1130⟩,
  ⟨[14,14,13,12,7],0x1,0x0,1133⟩,
  ⟨[14,14,13,13,6],0x1,0x0,1135⟩,
  ⟨[14,14,14,9,9],0x1,0x0,1139⟩,
  ⟨[14,14,14,10,8],0x1,0x0,1142⟩,
  ⟨[14,14,14,11,7],0x1,0x0,1144⟩,
  ⟨[14,14,14,12,6],0x1,0x0,1146⟩,
  ⟨[14,14,14,13,5],0x1,0x0,1147⟩,
  ⟨[15,12,11,11,11],0x1,0x0,978⟩,
  ⟨[15,12,12,11,10],0x1,0x0,992⟩,
  ⟨[15,12,12,12,9],0x1,0x0,998⟩,
  ⟨[15,13,11,11,10],0x1,0x0,1029⟩,
  ⟨[15,13,12,10,10],0x1,0x0,1039⟩,
  ⟨[15,13,12,11,9],0x1,0x0,1043⟩,
  ⟨[15,13,12,12,8],0x1,0x0,1049⟩]
def gateData111 : Array RowGate := #[
  ⟨[15,13,13,10,9],0x1,0x0,1059⟩,
  ⟨[15,13,13,11,8],0x1,0x0,1063⟩,
  ⟨[15,13,13,12,7],0x1,0x0,1068⟩,
  ⟨[15,13,13,13,6],0x1,0x0,1072⟩,
  ⟨[15,14,11,10,10],0x1,0x0,1097⟩,
  ⟨[15,14,11,11,9],0x1,0x0,1101⟩,
  ⟨[15,14,12,10,9],0x1,0x0,1110⟩,
  ⟨[15,14,12,11,8],0x1,0x0,1114⟩,
  ⟨[15,14,12,12,7],0x1,0x0,1118⟩,
  ⟨[15,14,13,9,9],0x1,0x0,1123⟩,
  ⟨[15,14,13,10,8],0x1,0x0,1126⟩,
  ⟨[15,14,13,11,7],0x1,0x0,1129⟩,
  ⟨[15,14,13,12,6],0x1,0x0,1132⟩,
  ⟨[15,14,13,13,5],0x1,0x0,1134⟩,
  ⟨[15,14,14,9,8],0x1,0x0,1138⟩,
  ⟨[15,14,14,10,7],0x1,0x0,1141⟩]
def gateData112 : Array RowGate := #[
  ⟨[15,14,14,11,6],0x1,0x0,1143⟩,
  ⟨[15,14,14,12,5],0x1,0x0,1145⟩,
  ⟨[15,15,10,10,10],0x1,0x0,1161⟩,
  ⟨[15,15,11,10,9],0x1,0x0,1169⟩,
  ⟨[15,15,11,11,8],0x1,0x0,1172⟩,
  ⟨[15,15,12,9,9],0x1,0x0,1176⟩,
  ⟨[15,15,12,10,8],0x1,0x0,1179⟩,
  ⟨[15,15,12,11,7],0x1,0x0,1181⟩,
  ⟨[15,15,12,12,6],0x1,0x0,1183⟩,
  ⟨[15,15,13,9,8],0x1,0x0,1186⟩,
  ⟨[15,15,13,10,7],0x1,0x0,1188⟩,
  ⟨[15,15,13,11,6],0x1,0x0,1189⟩,
  ⟨[15,15,13,12,5],0x1,0x0,1190⟩,
  ⟨[15,15,14,8,8],0x1,0x0,1191⟩,
  ⟨[15,15,14,9,7],0x1,0x0,1192⟩,
  ⟨[15,15,14,10,6],0x1,0x0,1193⟩]
def gateData113 : Array RowGate := #[
  ⟨[16,11,11,11,11],0x1,0x0,949⟩,
  ⟨[16,12,11,11,10],0x1,0x0,977⟩,
  ⟨[16,12,12,10,10],0x1,0x0,987⟩,
  ⟨[16,12,12,11,9],0x1,0x0,991⟩,
  ⟨[16,12,12,12,8],0x1,0x0,997⟩,
  ⟨[16,13,11,10,10],0x1,0x0,1024⟩,
  ⟨[16,13,11,11,9],0x1,0x0,1028⟩,
  ⟨[16,13,12,10,9],0x1,0x0,1038⟩,
  ⟨[16,13,12,11,8],0x1,0x0,1042⟩,
  ⟨[16,13,12,12,7],0x1,0x0,1048⟩,
  ⟨[16,13,13,9,9],0x1,0x0,1055⟩,
  ⟨[16,13,13,10,8],0x1,0x0,1058⟩,
  ⟨[16,13,13,11,7],0x1,0x0,1062⟩,
  ⟨[16,13,13,12,6],0x1,0x0,1067⟩,
  ⟨[16,13,13,13,5],0x1,0x0,1071⟩,
  ⟨[16,14,10,10,10],0x1,0x0,1088⟩]
def gateData114 : Array RowGate := #[
  ⟨[16,14,11,10,9],0x1,0x0,1096⟩,
  ⟨[16,14,11,11,8],0x1,0x0,1100⟩,
  ⟨[16,14,12,9,9],0x1,0x0,1106⟩,
  ⟨[16,14,12,10,8],0x1,0x0,1109⟩,
  ⟨[16,14,12,11,7],0x1,0x0,1113⟩,
  ⟨[16,14,12,12,6],0x1,0x0,1117⟩,
  ⟨[16,14,13,9,8],0x1,0x0,1122⟩,
  ⟨[16,14,13,10,7],0x1,0x0,1125⟩,
  ⟨[16,14,13,11,6],0x1,0x0,1128⟩,
  ⟨[16,14,13,12,5],0x1,0x0,1131⟩,
  ⟨[16,14,14,8,8],0x1,0x0,1136⟩,
  ⟨[16,14,14,9,7],0x1,0x0,1137⟩,
  ⟨[16,14,14,10,6],0x1,0x0,1140⟩,
  ⟨[16,15,10,10,9],0x1,0x0,1160⟩,
  ⟨[16,15,11,9,9],0x1,0x0,1165⟩,
  ⟨[16,15,11,10,8],0x1,0x0,1168⟩]
def gateData115 : Array RowGate := #[
  ⟨[16,15,11,11,7],0x1,0x0,1171⟩,
  ⟨[16,15,12,9,8],0x1,0x0,1175⟩,
  ⟨[16,15,12,10,7],0x1,0x0,1178⟩,
  ⟨[16,15,12,11,6],0x1,0x0,1180⟩,
  ⟨[16,15,12,12,5],0x1,0x0,1182⟩,
  ⟨[16,15,13,8,8],0x1,0x0,1184⟩,
  ⟨[16,15,13,9,7],0x1,0x0,1185⟩,
  ⟨[16,15,13,10,6],0x1,0x0,1187⟩,
  ⟨[16,16,10,9,9],0x1,0x0,1203⟩,
  ⟨[16,16,10,10,8],0x1,0x0,1206⟩,
  ⟨[16,16,11,9,8],0x1,0x0,1209⟩,
  ⟨[16,16,11,10,7],0x1,0x0,1211⟩,
  ⟨[16,16,11,11,6],0x1,0x0,1212⟩,
  ⟨[16,16,12,8,8],0x1,0x0,1213⟩,
  ⟨[16,16,12,9,7],0x1,0x0,1214⟩,
  ⟨[16,16,12,10,6],0x1,0x0,1215⟩]
def gateData116 : Array RowGate := #[
  ⟨[17,11,11,11,10],0x1,0x0,948⟩,
  ⟨[17,12,11,10,10],0x1,0x0,972⟩,
  ⟨[17,12,11,11,9],0x1,0x0,976⟩,
  ⟨[17,12,12,10,9],0x1,0x0,986⟩,
  ⟨[17,12,12,11,8],0x1,0x0,990⟩,
  ⟨[17,12,12,12,7],0x1,0x0,996⟩,
  ⟨[17,13,10,10,10],0x1,0x0,1015⟩,
  ⟨[17,13,11,10,9],0x1,0x0,1023⟩,
  ⟨[17,13,11,11,8],0x1,0x0,1027⟩,
  ⟨[17,13,12,9,9],0x1,0x0,1034⟩,
  ⟨[17,13,12,10,8],0x1,0x0,1037⟩,
  ⟨[17,13,12,11,7],0x1,0x0,1041⟩,
  ⟨[17,13,12,12,6],0x1,0x0,1047⟩,
  ⟨[17,13,13,9,8],0x1,0x0,1054⟩,
  ⟨[17,13,13,10,7],0x1,0x0,1057⟩,
  ⟨[17,13,13,11,6],0x1,0x0,1061⟩]
def gateData117 : Array RowGate := #[
  ⟨[17,13,13,12,5],0x1,0x0,1066⟩,
  ⟨[17,14,10,10,9],0x1,0x0,1087⟩,
  ⟨[17,14,11,9,9],0x1,0x0,1092⟩,
  ⟨[17,14,11,10,8],0x1,0x0,1095⟩,
  ⟨[17,14,11,11,7],0x1,0x0,1099⟩,
  ⟨[17,14,12,9,8],0x1,0x0,1105⟩,
  ⟨[17,14,12,10,7],0x1,0x0,1108⟩,
  ⟨[17,14,12,11,6],0x1,0x0,1112⟩,
  ⟨[17,14,12,12,5],0x1,0x0,1116⟩,
  ⟨[17,14,13,8,8],0x1,0x0,1120⟩,
  ⟨[17,14,13,9,7],0x1,0x0,1121⟩,
  ⟨[17,14,13,10,6],0x1,0x0,1124⟩,
  ⟨[17,15,10,9,9],0x1,0x0,1156⟩,
  ⟨[17,15,10,10,8],0x1,0x0,1159⟩,
  ⟨[17,15,11,9,8],0x1,0x0,1164⟩,
  ⟨[17,15,11,10,7],0x1,0x0,1167⟩]
def gateData118 : Array RowGate := #[
  ⟨[17,15,11,11,6],0x1,0x0,1170⟩,
  ⟨[17,15,12,8,8],0x1,0x0,1173⟩,
  ⟨[17,15,12,9,7],0x1,0x0,1174⟩,
  ⟨[17,15,12,10,6],0x1,0x0,1177⟩,
  ⟨[17,16,9,9,9],0x1,0x0,1199⟩,
  ⟨[17,16,10,9,8],0x1,0x0,1202⟩,
  ⟨[17,16,10,10,7],0x1,0x0,1205⟩,
  ⟨[17,16,11,8,8],0x1,0x0,1207⟩,
  ⟨[17,16,11,9,7],0x1,0x0,1208⟩,
  ⟨[17,16,11,10,6],0x1,0x0,1210⟩,
  ⟨[17,17,9,9,8],0x1,0x0,1223⟩,
  ⟨[17,17,10,8,8],0x1,0x0,1224⟩,
  ⟨[17,17,10,9,7],0x1,0x0,1225⟩,
  ⟨[17,17,10,10,6],0x1,0x0,1226⟩,
  ⟨[18,11,11,10,10],0x1,0x0,943⟩,
  ⟨[18,11,11,11,9],0x1,0x0,947⟩]
def gateData119 : Array RowGate := #[
  ⟨[18,12,10,10,10],0x1,0x0,963⟩,
  ⟨[18,12,11,10,9],0x1,0x0,971⟩,
  ⟨[18,12,11,11,8],0x1,0x0,975⟩,
  ⟨[18,12,12,9,9],0x1,0x0,982⟩,
  ⟨[18,12,12,10,8],0x1,0x0,985⟩,
  ⟨[18,12,12,11,7],0x1,0x0,989⟩,
  ⟨[18,12,12,12,6],0x1,0x0,995⟩,
  ⟨[18,13,10,10,9],0x1,0x0,1014⟩,
  ⟨[18,13,11,9,9],0x1,0x0,1019⟩,
  ⟨[18,13,11,10,8],0x1,0x0,1022⟩,
  ⟨[18,13,11,11,7],0x1,0x0,1026⟩,
  ⟨[18,13,12,9,8],0x1,0x0,1033⟩,
  ⟨[18,13,12,10,7],0x1,0x0,1036⟩,
  ⟨[18,13,12,11,6],0x1,0x0,1040⟩,
  ⟨[18,13,12,12,5],0x1,0x0,1046⟩,
  ⟨[18,13,13,8,8],0x1,0x0,1052⟩]
def gateData120 : Array RowGate := #[
  ⟨[18,13,13,9,7],0x1,0x0,1053⟩,
  ⟨[18,13,13,10,6],0x1,0x0,1056⟩,
  ⟨[18,14,10,9,9],0x1,0x0,1083⟩,
  ⟨[18,14,10,10,8],0x1,0x0,1086⟩,
  ⟨[18,14,11,9,8],0x1,0x0,1091⟩,
  ⟨[18,14,11,10,7],0x1,0x0,1094⟩,
  ⟨[18,14,11,11,6],0x1,0x0,1098⟩,
  ⟨[18,14,12,8,8],0x1,0x0,1103⟩,
  ⟨[18,14,12,9,7],0x1,0x0,1104⟩,
  ⟨[18,14,12,10,6],0x1,0x0,1107⟩,
  ⟨[18,15,9,9,9],0x1,0x0,1152⟩,
  ⟨[18,15,10,9,8],0x1,0x0,1155⟩,
  ⟨[18,15,10,10,7],0x1,0x0,1158⟩,
  ⟨[18,15,11,8,8],0x1,0x0,1162⟩,
  ⟨[18,15,11,9,7],0x1,0x0,1163⟩,
  ⟨[18,15,11,10,6],0x1,0x0,1166⟩]
def gateData121 : Array RowGate := #[
  ⟨[18,16,9,9,8],0x1,0x0,1198⟩,
  ⟨[18,16,10,8,8],0x1,0x0,1200⟩,
  ⟨[18,16,10,9,7],0x1,0x0,1201⟩,
  ⟨[18,16,10,10,6],0x1,0x0,1204⟩,
  ⟨[18,17,9,8,8],0x1,0x0,1221⟩,
  ⟨[18,17,9,9,7],0x1,0x0,1222⟩,
  ⟨[18,18,8,8,8],0x1,0x0,1237⟩,
  ⟨[19,11,10,10,10],0x1,0x0,934⟩,
  ⟨[19,11,11,10,9],0x1,0x0,942⟩,
  ⟨[19,11,11,11,8],0x1,0x0,946⟩,
  ⟨[19,12,10,10,9],0x1,0x0,962⟩,
  ⟨[19,12,11,9,9],0x1,0x0,967⟩,
  ⟨[19,12,11,10,8],0x1,0x0,970⟩,
  ⟨[19,12,11,11,7],0x1,0x0,974⟩,
  ⟨[19,12,12,9,8],0x1,0x0,981⟩,
  ⟨[19,12,12,10,7],0x1,0x0,984⟩]
def gateData122 : Array RowGate := #[
  ⟨[19,12,12,11,6],0x1,0x0,988⟩,
  ⟨[19,12,12,12,5],0x1,0x0,994⟩,
  ⟨[19,13,10,9,9],0x1,0x0,1010⟩,
  ⟨[19,13,10,10,8],0x1,0x0,1013⟩,
  ⟨[19,13,11,9,8],0x1,0x0,1018⟩,
  ⟨[19,13,11,10,7],0x1,0x0,1021⟩,
  ⟨[19,13,11,11,6],0x1,0x0,1025⟩,
  ⟨[19,13,12,8,8],0x1,0x0,1031⟩,
  ⟨[19,13,12,9,7],0x1,0x0,1032⟩,
  ⟨[19,13,12,10,6],0x1,0x0,1035⟩,
  ⟨[19,14,9,9,9],0x1,0x0,1079⟩,
  ⟨[19,14,10,9,8],0x1,0x0,1082⟩,
  ⟨[19,14,10,10,7],0x1,0x0,1085⟩,
  ⟨[19,14,11,8,8],0x1,0x0,1089⟩,
  ⟨[19,14,11,9,7],0x1,0x0,1090⟩,
  ⟨[19,14,11,10,6],0x1,0x0,1093⟩]
def gateData123 : Array RowGate := #[
  ⟨[19,15,9,9,8],0x1,0x0,1151⟩,
  ⟨[19,15,10,8,8],0x1,0x0,1153⟩,
  ⟨[19,15,10,9,7],0x1,0x0,1154⟩,
  ⟨[19,15,10,10,6],0x1,0x0,1157⟩,
  ⟨[19,16,9,8,8],0x1,0x0,1196⟩,
  ⟨[19,16,9,9,7],0x1,0x0,1197⟩,
  ⟨[19,17,8,8,8],0x1,0x0,1220⟩,
  ⟨[20,10,10,10,10],0x1,0x0,919⟩,
  ⟨[20,11,10,10,9],0x1,0x0,933⟩,
  ⟨[20,11,11,9,9],0x1,0x0,938⟩,
  ⟨[20,11,11,10,8],0x1,0x0,941⟩,
  ⟨[20,11,11,11,7],0x1,0x0,945⟩,
  ⟨[20,12,10,9,9],0x1,0x0,958⟩,
  ⟨[20,12,10,10,8],0x1,0x0,961⟩,
  ⟨[20,12,11,9,8],0x1,0x0,966⟩,
  ⟨[20,12,11,10,7],0x1,0x0,969⟩]
def gateData124 : Array RowGate := #[
  ⟨[20,12,11,11,6],0x1,0x0,973⟩,
  ⟨[20,12,12,8,8],0x1,0x0,979⟩,
  ⟨[20,12,12,9,7],0x1,0x0,980⟩,
  ⟨[20,12,12,10,6],0x1,0x0,983⟩,
  ⟨[20,13,9,9,9],0x1,0x0,1006⟩,
  ⟨[20,13,10,9,8],0x1,0x0,1009⟩,
  ⟨[20,13,10,10,7],0x1,0x0,1012⟩,
  ⟨[20,13,11,8,8],0x1,0x0,1016⟩,
  ⟨[20,13,11,9,7],0x1,0x0,1017⟩,
  ⟨[20,13,11,10,6],0x1,0x0,1020⟩,
  ⟨[20,14,9,9,8],0x1,0x0,1078⟩,
  ⟨[20,14,10,8,8],0x1,0x0,1080⟩,
  ⟨[20,14,10,9,7],0x1,0x0,1081⟩,
  ⟨[20,14,10,10,6],0x1,0x0,1084⟩,
  ⟨[20,15,9,8,8],0x1,0x0,1149⟩,
  ⟨[20,15,9,9,7],0x1,0x0,1150⟩]
def gateData125 : Array RowGate := #[
  ⟨[20,16,8,8,8],0x1,0x0,1195⟩,
  ⟨[21,10,10,10,9],0x1,0x0,918⟩,
  ⟨[21,11,10,9,9],0x1,0x0,929⟩,
  ⟨[21,11,10,10,8],0x1,0x0,932⟩,
  ⟨[21,11,11,9,8],0x1,0x0,937⟩,
  ⟨[21,11,11,10,7],0x1,0x0,940⟩,
  ⟨[21,11,11,11,6],0x1,0x0,944⟩,
  ⟨[21,12,9,9,9],0x1,0x0,954⟩,
  ⟨[21,12,10,9,8],0x1,0x0,957⟩,
  ⟨[21,12,10,10,7],0x1,0x0,960⟩,
  ⟨[21,12,11,8,8],0x1,0x0,964⟩,
  ⟨[21,12,11,9,7],0x1,0x0,965⟩,
  ⟨[21,12,11,10,6],0x1,0x0,968⟩,
  ⟨[21,13,9,9,8],0x1,0x0,1005⟩,
  ⟨[21,13,10,8,8],0x1,0x0,1007⟩,
  ⟨[21,13,10,9,7],0x1,0x0,1008⟩]
def gateData126 : Array RowGate := #[
  ⟨[21,13,10,10,6],0x1,0x0,1011⟩,
  ⟨[21,14,9,8,8],0x1,0x0,1076⟩,
  ⟨[21,14,9,9,7],0x1,0x0,1077⟩,
  ⟨[21,15,8,8,8],0x1,0x0,1148⟩,
  ⟨[22,10,10,9,9],0x1,0x0,914⟩,
  ⟨[22,10,10,10,8],0x1,0x0,917⟩,
  ⟨[22,11,9,9,9],0x1,0x0,925⟩,
  ⟨[22,11,10,9,8],0x1,0x0,928⟩,
  ⟨[22,11,10,10,7],0x1,0x0,931⟩,
  ⟨[22,11,11,8,8],0x1,0x0,935⟩,
  ⟨[22,11,11,9,7],0x1,0x0,936⟩,
  ⟨[22,11,11,10,6],0x1,0x0,939⟩,
  ⟨[22,12,9,9,8],0x1,0x0,953⟩,
  ⟨[22,12,10,8,8],0x1,0x0,955⟩,
  ⟨[22,12,10,9,7],0x1,0x0,956⟩,
  ⟨[22,12,10,10,6],0x1,0x0,959⟩]
def gateData127 : Array RowGate := #[
  ⟨[22,13,9,8,8],0x1,0x0,1003⟩,
  ⟨[22,13,9,9,7],0x1,0x0,1004⟩,
  ⟨[22,14,8,8,8],0x1,0x0,1075⟩,
  ⟨[23,10,9,9,9],0x1,0x0,910⟩,
  ⟨[23,10,10,9,8],0x1,0x0,913⟩,
  ⟨[23,10,10,10,7],0x1,0x0,916⟩,
  ⟨[23,11,9,9,8],0x1,0x0,924⟩,
  ⟨[23,11,10,8,8],0x1,0x0,926⟩,
  ⟨[23,11,10,9,7],0x1,0x0,927⟩,
  ⟨[23,11,10,10,6],0x1,0x0,930⟩,
  ⟨[23,12,9,8,8],0x1,0x0,951⟩,
  ⟨[23,12,9,9,7],0x1,0x0,952⟩,
  ⟨[23,13,8,8,8],0x1,0x0,1002⟩,
  ⟨[24,9,9,9,9],0x1,0x0,905⟩,
  ⟨[24,10,9,9,8],0x1,0x0,909⟩,
  ⟨[24,10,10,8,8],0x1,0x0,911⟩]
def gateData128 : Array RowGate := #[
  ⟨[24,10,10,9,7],0x1,0x0,912⟩,
  ⟨[24,10,10,10,6],0x1,0x0,915⟩,
  ⟨[24,11,9,8,8],0x1,0x0,922⟩,
  ⟨[24,11,9,9,7],0x1,0x0,923⟩,
  ⟨[24,12,8,8,8],0x1,0x0,950⟩,
  ⟨[25,9,9,9,8],0x1,0x0,904⟩,
  ⟨[25,10,9,8,8],0x1,0x0,907⟩,
  ⟨[25,10,9,9,7],0x1,0x0,908⟩,
  ⟨[25,11,8,8,8],0x1,0x0,921⟩,
  ⟨[26,9,9,8,8],0x1,0x0,902⟩,
  ⟨[26,9,9,9,7],0x1,0x0,903⟩,
  ⟨[26,10,8,8,8],0x1,0x0,906⟩,
  ⟨[27,9,8,8,8],0x1,0x0,901⟩,
  ⟨[28,8,8,8,8],0x1,0x0,900⟩,
  ⟨[7,10,10,11,11,11],0x1,0x0,1686⟩,
  ⟨[8,8,8,8,8,8],0x1,0x0,1659⟩]
def gateData129 : Array RowGate := #[
  ⟨[9,8,8,8,8,8],0x1,0x0,1659⟩,
  ⟨[9,9,8,8,8,8],0x1,0x0,1660⟩,
  ⟨[9,9,9,8,8,8],0x1,0x0,1661⟩,
  ⟨[10,8,8,8,8,8],0x1,0x0,1659⟩,
  ⟨[10,10,10,10,10,10],0x1,0x0,1685⟩,
  ⟨[11,10,10,10,10,9],0x1,0x0,1684⟩,
  ⟨[11,11,10,10,9,9],0x1,0x0,1701⟩,
  ⟨[11,11,10,10,10,8],0x1,0x0,1704⟩,
  ⟨[11,11,11,9,9,9],0x1,0x0,1709⟩,
  ⟨[11,11,11,10,9,8],0x1,0x0,1712⟩,
  ⟨[11,11,11,11,8,8],0x1,0x0,1714⟩,
  ⟨[11,11,11,11,9,7],0x1,0x0,1715⟩,
  ⟨[11,11,11,11,10,6],0x1,0x0,1716⟩,
  ⟨[12,10,10,10,9,9],0x1,0x0,1680⟩,
  ⟨[12,10,10,10,10,8],0x1,0x0,1683⟩,
  ⟨[12,11,10,9,9,9],0x1,0x0,1697⟩]
def gateData130 : Array RowGate := #[
  ⟨[12,11,10,10,9,8],0x1,0x0,1700⟩,
  ⟨[12,11,10,10,10,7],0x1,0x0,1703⟩,
  ⟨[12,11,11,9,9,8],0x1,0x0,1708⟩,
  ⟨[12,11,11,10,8,8],0x1,0x0,1710⟩,
  ⟨[12,11,11,10,9,7],0x1,0x0,1711⟩,
  ⟨[12,11,11,10,10,6],0x1,0x0,1713⟩,
  ⟨[12,12,9,9,9,9],0x1,0x0,1722⟩,
  ⟨[12,12,10,9,9,8],0x1,0x0,1726⟩,
  ⟨[12,12,10,10,8,8],0x1,0x0,1727⟩,
  ⟨[12,12,10,10,9,7],0x1,0x0,1728⟩,
  ⟨[12,12,10,10,10,6],0x1,0x0,1729⟩,
  ⟨[12,12,11,9,8,8],0x1,0x0,1731⟩,
  ⟨[12,12,11,9,9,7],0x1,0x0,1732⟩,
  ⟨[12,12,12,8,8,8],0x1,0x0,1733⟩,
  ⟨[13,10,10,9,9,9],0x1,0x0,1676⟩,
  ⟨[13,10,10,10,9,8],0x1,0x0,1679⟩]
def gateData131 : Array RowGate := #[
  ⟨[13,10,10,10,10,7],0x1,0x0,1682⟩,
  ⟨[13,11,9,9,9,9],0x1,0x0,1692⟩,
  ⟨[13,11,10,9,9,8],0x1,0x0,1696⟩,
  ⟨[13,11,10,10,8,8],0x1,0x0,1698⟩,
  ⟨[13,11,10,10,9,7],0x1,0x0,1699⟩,
  ⟨[13,11,10,10,10,6],0x1,0x0,1702⟩,
  ⟨[13,11,11,9,8,8],0x1,0x0,1706⟩,
  ⟨[13,11,11,9,9,7],0x1,0x0,1707⟩,
  ⟨[13,12,9,9,9,8],0x1,0x0,1721⟩,
  ⟨[13,12,10,9,8,8],0x1,0x0,1724⟩,
  ⟨[13,12,10,9,9,7],0x1,0x0,1725⟩,
  ⟨[13,12,11,8,8,8],0x1,0x0,1730⟩,
  ⟨[13,13,9,9,8,8],0x1,0x0,1737⟩,
  ⟨[13,13,9,9,9,7],0x1,0x0,1738⟩,
  ⟨[13,13,10,8,8,8],0x1,0x0,1739⟩,
  ⟨[14,10,9,9,9,9],0x1,0x0,1671⟩]
def gateData132 : Array RowGate := #[
  ⟨[14,10,10,9,9,8],0x1,0x0,1675⟩,
  ⟨[14,10,10,10,8,8],0x1,0x0,1677⟩,
  ⟨[14,10,10,10,9,7],0x1,0x0,1678⟩,
  ⟨[14,10,10,10,10,6],0x1,0x0,1681⟩,
  ⟨[14,11,9,9,9,8],0x1,0x0,1691⟩,
  ⟨[14,11,10,9,8,8],0x1,0x0,1694⟩,
  ⟨[14,11,10,9,9,7],0x1,0x0,1695⟩,
  ⟨[14,11,11,8,8,8],0x1,0x0,1705⟩,
  ⟨[14,12,9,9,8,8],0x1,0x0,1719⟩,
  ⟨[14,12,9,9,9,7],0x1,0x0,1720⟩,
  ⟨[14,12,10,8,8,8],0x1,0x0,1723⟩,
  ⟨[14,13,9,8,8,8],0x1,0x0,1736⟩,
  ⟨[14,14,8,8,8,8],0x1,0x0,1746⟩,
  ⟨[15,9,9,9,9,9],0x1,0x0,1665⟩,
  ⟨[15,10,9,9,9,8],0x1,0x0,1670⟩,
  ⟨[15,10,10,9,8,8],0x1,0x0,1673⟩]
def gateData133 : Array RowGate := #[
  ⟨[15,10,10,9,9,7],0x1,0x0,1674⟩,
  ⟨[15,11,9,9,8,8],0x1,0x0,1689⟩,
  ⟨[15,11,9,9,9,7],0x1,0x0,1690⟩,
  ⟨[15,11,10,8,8,8],0x1,0x0,1693⟩,
  ⟨[15,12,9,8,8,8],0x1,0x0,1718⟩,
  ⟨[15,13,8,8,8,8],0x1,0x0,1735⟩,
  ⟨[16,9,9,9,9,8],0x1,0x0,1664⟩,
  ⟨[16,10,9,9,8,8],0x1,0x0,1668⟩,
  ⟨[16,10,9,9,9,7],0x1,0x0,1669⟩,
  ⟨[16,10,10,8,8,8],0x1,0x0,1672⟩,
  ⟨[16,11,9,8,8,8],0x1,0x0,1688⟩,
  ⟨[16,12,8,8,8,8],0x1,0x0,1717⟩,
  ⟨[17,9,9,9,8,8],0x1,0x0,1662⟩,
  ⟨[17,9,9,9,9,7],0x1,0x0,1663⟩,
  ⟨[17,10,9,8,8,8],0x1,0x0,1667⟩,
  ⟨[17,11,8,8,8,8],0x1,0x0,1687⟩]
def gateData134 : Array RowGate := #[
  ⟨[18,9,9,8,8,8],0x1,0x0,1661⟩,
  ⟨[18,10,8,8,8,8],0x1,0x0,1666⟩,
  ⟨[19,9,8,8,8,8],0x1,0x0,1660⟩,
  ⟨[20,8,8,8,8,8],0x1,0x0,1659⟩,
  ⟨[9,9,9,9,8,8,8],0x1,0x0,2066⟩,
  ⟨[10,9,9,8,8,8,8],0x1,0x0,2065⟩,
  ⟨[10,10,8,8,8,8,8],0x1,0x0,2067⟩,
  ⟨[11,9,8,8,8,8,8],0x1,0x0,2064⟩,
  ⟨[12,8,8,8,8,8,8],0x1,0x0,2063⟩]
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
  | _ => default
def gateCount : ℕ := 2153
def rootIDs : List ℕ := [261,859,850,840,830,819,808,796,784,771,260,1539,1511,1479,1442,1401,1362,887,1473,1436,1395,1356,1323,881,1388,1349,1316,874,1309,1285,867,858,849,839,829,818,807,795,783,770,758,259,1953,1918,1880,1844,1634,1872,1833,1804,1623,1793,1609,1592,1572,1548,1520,1488,1451,1410,896,1822,1789,1605,1768,1588,1568,1544,1516,1484,1447,1406,1367,892,1563,1538,1510,1478,1441,1400,1361,886,1505,1472,1435,1394,1355,1322,880,1429,1387,1348,1315,873,1342,1308,1284,866,1277,857,848,838,828,817,806,794,782,769,757,258,2115,2101,2090,2049,2085,2041,2031,2016,1997,1971,1939,1901,1655,2076,2027,2012,1993,1967,1935,1897,1651,1987,1961,1929,1891,1855,1645,1921,1883,1847,1637,1836,1807,1626,1612,1595,1575,1551,1523,1491,1454,1413,899,2006,1984,1958,1926,1888,1852,1642,1952,1917,1879,1843,1633,1871,1832,1803,1622,1792,1608,1591,1571,1547,1519,1487,1450,1409,895,1910,1868,1829,1800,1619,1821,1788,1604,1767,1587,1567,1543,1515,1483,1446,1405,1366,891,1779,1763,1583,1562,1537,1509,1477,1440,1399,1360,885,1533,1504,1471,1434,1393,1354,1321,879,1466,1428,1386,1347,1314,872,1381,1341,1307,1283,865,1301,1276,856,1256,847,837,827,816,805,793,781,768,756,745,257,2141,2136,2130,2121,2109,2058,2128,2118,2106,2055,2103,2092,2051,2043,2033,2018,1999,1973,1941,1657,2114,2100,2089,2048,2084,2040,2030,2015,1996,1970,1938,1900,1654,2075,2026,2011,1992,1966,1934,1896,1650,1986,1960,1928,1890,1854,1644,1920,1882,1846,1636,1835,1806,1625,1611,1594,1574,1550,1522,1490,1453,1412,898,2096,2081,2037,2062,2024,2009,1990,1964,1932,1894,1648,2005,1983,1957,1925,1887,1851,1641,1951,1916,1878,1842,1632,1870,1831,1802,1621,1791,1607,1590,1570,1546,1518,1486,1449,1408,894,1979,1949,1914,1876,1840,1630,1909,1867,1828,1799,1618,1820,1787,1603,1766,1586,1566,1542,1514,1482,1445,1404,1365,890,1861,1817,1784,1600,1778,1762,1582,1561,1536,1508,1476,1439,1398,1359,884,1755,1558,1532,1503,1470,1433,1392,1353,1320,878,1499,1465,1427,1385,1346,1313,871,1423,1380,1340,1306,1282,864,1335,1300,1275,855,1270,1255,846,836,826,815,804,792,780,767,755,744,256,2152,2151,2150,2147,2149,2146,2145,2143,2139,2133,2124,2061,2148,2144,2142,2138,2132,2123,2060,2137,2131,2122,2110,2059,2119,2107,2056,2093,2052,2044,2034,2019,2000,1974,1942,1658,2140,2135,2129,2120,2108,2057,2127,2117,2105,2054,2102,2091,2050,2042,2032,2017,1998,1972,1940,1656,2113,2099,2088,2047,2083,2039,2029,2014,1995,1969,1937,1899,1653,2074,2025,2010,1991,1965,1933,1895,1649,1985,1959,1927,1889,1853,1643,1919,1881,1845,1635,1834,1805,1624,1610,1593,1573,1549,1521,1489,1452,1411,897,2134,2126,2116,2104,2053,2112,2098,2087,2046,2082,2038,2028,2013,1994,1968,1936,1898,1652,2095,2080,2036,2073,2023,2008,1989,1963,1931,1893,1647,2004,1982,1956,1924,1886,1850,1640,1950,1915,1877,1841,1631,1869,1830,1801,1620,1790,1606,1589,1569,1545,1517,1485,1448,1407,893,2078,2071,2021,2003,1981,1955,1923,1885,1849,1639,1978,1948,1913,1875,1839,1629,1908,1866,1827,1798,1617,1819,1786,1602,1765,1585,1565,1541,1513,1481,1444,1403,1364,889,1945,1906,1864,1825,1796,1615,1860,1816,1783,1599,1777,1761,1581,1560,1535,1507,1475,1438,1397,1358,883,1812,1775,1759,1579,1754,1557,1531,1502,1469,1432,1391,1352,1319,877,1745,1528,1498,1464,1426,1384,1345,1312,870,1461,1422,1379,1339,1305,1281,863,1375,1334,1299,1274,854,1295,1269,1254,845,1249,835,825,814,803,791,779,766,754,743,734,255,2125,2111,2097,2086,2045,2094,2079,2035,2072,2022,2007,1988,1962,1930,1892,1646,2077,2070,2020,2002,1980,1954,1922,1884,1848,1638,1977,1947,1912,1874,1838,1628,1907,1865,1826,1797,1616,1818,1785,1601,1764,1584,1564,1540,1512,1480,1443,1402,1363,888,2069,2001,1976,1946,1911,1873,1837,1627,1944,1905,1863,1824,1795,1614,1859,1815,1782,1598,1776,1760,1580,1559,1534,1506,1474,1437,1396,1357,882,1903,1858,1814,1781,1597,1811,1774,1758,1578,1753,1556,1530,1501,1468,1431,1390,1351,1318,876,1771,1751,1554,1744,1527,1497,1463,1425,1383,1344,1311,869,1495,1460,1421,1378,1338,1304,1280,862,1418,1374,1333,1298,1273,853,1330,1294,1268,1253,844,1264,1248,834,1236,824,813,802,790,778,765,753,742,733,254,2068,1975,1943,1904,1862,1823,1794,1613,1902,1857,1813,1780,1596,1810,1773,1757,1577,1752,1555,1529,1500,1467,1430,1389,1350,1317,875,1856,1809,1772,1756,1576,1770,1750,1553,1743,1526,1496,1462,1424,1382,1343,1310,868,1748,1742,1525,1494,1459,1420,1377,1337,1303,1279,861,1457,1417,1373,1332,1297,1272,852,1371,1329,1293,1267,1252,843,1290,1263,1247,833,1244,1235,823,812,801,789,777,764,752,741,732,724,253,1808,1769,1749,1552,1747,1741,1524,1493,1458,1419,1376,1336,1302,1278,860,1740,1492,1456,1416,1372,1331,1296,1271,851,1415,1370,1328,1292,1266,1251,842,1326,1289,1262,1246,832,1260,1243,1234,822,1231,811,800,788,776,763,751,740,731,723,252,1734,1455,1414,1369,1327,1291,1265,1250,841,1368,1325,1288,1261,1245,831,1287,1259,1242,1233,821,1240,1230,810,1219,799,787,775,762,750,739,730,722,716,251,1324,1286,1258,1241,1232,820,1257,1239,1229,809,1228,1218,798,786,774,761,749,738,729,721,715,250,1238,1227,1217,797,1216,785,773,760,748,737,728,720,714,709,249,1194,772,759,747,736,727,719,713,708,248,746,735,726,718,712,707,704,247,725,717,711,706,703,246,710,705,702,697,245,701,696,244,683,243,242,241,240,239,238,237,236,235,234,233,30]

end ToroidalSide60Irreducible
end

section
namespace ToroidalSide60Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide60Irreducible
end

section
namespace ToroidalSide60Irreducible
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
end ToroidalSide60Irreducible
end

section
namespace ToroidalSide60Irreducible
set_option maxRecDepth 16000 in
theorem gateBlocks (b:ℕ) (h:b < 135) : gateBlock b=true := by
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
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 2153:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide60Irreducible
end

section
namespace ToroidalSide60Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 60 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 30 2 0 60

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 60 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 60 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=60) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 60 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 30 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide60Irreducible
end

section
namespace ToroidalSide60Irreducible
open ToroidalSide60Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=60 ∧ 0 < width (gateData id).cap 0)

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
    ∃w,w.Perm s ∧ Wins w [60,0,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=60 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide60Irreducible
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
namespace ToroidalSide60Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 60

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

end ToroidalSide60Strong
end

section
namespace ToroidalSide60Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 60 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [60,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[60,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [60,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide60Strong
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
namespace ToroidalSide60Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide60Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→60 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 60 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [60,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=60)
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
  change c.sum=60 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 60 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=60)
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

end ToroidalSide60Irreducible
end

section
namespace ToroidalSide60Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide60Strong
theorem shape60 (A : K→Finset K) (mass : (∑i,(A i).card)=60)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide60Irreducible
end
end ToroidalR8Vertical60

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H4 :=
  ToroidalR8Vertical60.ToroidalSide60Irreducible.shape60
