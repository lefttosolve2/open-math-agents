import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-! Rotate columns of a 62 by 62 board to meet the bounds for rows of size two to four.
Only the final column may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical62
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
namespace ToroidalSide62Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (62*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 62+15 ∧ 3*(3*t+4*q) ≤ 62+8 ∧ 3*p+2*(3*t+4*q) ≤ 62+1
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

end ToroidalSide62Strong
end

section
namespace ToroidalSide62Irreducible
open ToroidalSide62Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t < 8 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=62-r-2*p-3*t
  [62-(y+p+t),y,p,t,0]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=62-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 62 ∧ (t=0 ∨ bound < 62*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound < 62*(b*first+c*j)))
/-- All permitted last moves are bounded by the greatest affordable number of
single hits. Hits on triple rows now create rows of size four. -/
def finalMove (a p t : ℕ) (prices : ℕ×ℕ×ℕ) : Bool :=
  let y:=62-a-2*p-3*t
  let (b,c,d):=prices
  let limit:=a*(b*y+c*p+d*t)/62
  decide (0 < b) &&
    (List.range (min t a+1)).all (fun k =>
      (List.range (min p (a-k)+1)).all (fun g =>
        let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
        decide (limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k)))

def stepOK (rest : List ℕ) (a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  if rest=[] then finalMove a p t prices else smallMove (a+rest.sum) a p t prices nextCap

private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 4 a [x,y,p,t,0] [e,f,g,k,0] [0,b,c,d,0] =
      ((62*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(62*(e:ℤ)-a*x)+(b:ℤ)*(62*f-a*y)+(c:ℤ)*(62*g-a*p)+(d:ℤ)*(62*k-a*t)+0*(62*0-a*0)=_
  push_cast
  ring

private theorem final_bound (a p t e f g k b c d : ℕ)
    (check : finalMove a p t (b,c,d)=true)
    (mass : e+(f+(g+(k+0)))=a) (hy : f ≤ 62-a-2*p-3*t) (hp : g ≤ p) (ht : k ≤ t)
    (sc : 62*(b*f+c*g+d*k) ≤ a*(b*(62-a-2*p-3*t)+c*p+d*t)) :
    permitted (p-g+f) (t-k+g) k := by
  let y:=62-a-2*p-3*t
  let limit:=a*(b*y+c*p+d*t)/62
  let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
  obtain ⟨bpos,all⟩:=Bool.and_eq_true_iff.mp check
  have hb : 0 < b := of_decide_eq_true bpos
  have ik : k∈List.range (min t a+1) := List.mem_range.mpr (by omega)
  have ig : g∈List.range (min p (a-k)+1) := List.mem_range.mpr (by omega)
  have rule : limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k ik) g ig)
  have cost : b*f+c*g+d*k ≤ limit := by
    change 62*(b*f+c*g+d*k) ≤ a*(b*y+c*p+d*t) at sc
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
  let y:=62-(a+rest.sum)-2*p-3*t
  let x:=62-(y+p+t)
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
  have sc : 62*(b*f+c*g+d*k) ≤ bound := by
    have z : ((62*(b*f+c*g+d*k):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  have input : a+rest.sum+2*p+3*t ≤ 62 ∧ (t=0 ∨ bound < 62*d) := of_decide_eq_true ok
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound < 62*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
        stepOK tail a p t (prices ((row.coeff >>> (7*(p+19*t)))%128)) child.cap))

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
      apply move_wins a tail p t ((prices (((get i).coeff >>> (7*(p+19*t)))%128)).1)
        ((prices (((get i).coeff >>> (7*(p+19*t)))%128)).2.1)
        ((prices (((get i).coeff >>> (7*(p+19*t)))%128)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide62Irreducible
end

section
namespace ToroidalSide62Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,1,8),(1,1,7),(1,1,10),(1,1,9),(1,1,2),(1,1,6),(1,3,0),(1,1,11),(1,1,12),(1,2,6),(1,2,7),(1,2,8),(1,3,7),(1,1,14),(1,2,2),(1,1,5),(1,1,13),(1,4,0),(1,2,9),(1,2,10),(1,2,11),(1,3,8),(2,5,0),(1,3,6),(2,3,0),(2,3,20),(2,3,16),(2,3,17),(2,3,18),(1,2,3),(1,3,5),(1,2,5),(1,1,4),(2,5,12),(1,1,15),(1,2,12),(2,3,22),(1,1,17),(3,4,24),(8000,11200,79201),(2,3,14),(2,3,15),(3,4,21),(2,3,13),(14045,16854,83476),(23,33,24),(79,125,83),(147,378,85),(372,496,372),(623,709,623),(130,435,261),(89,133,89),(213,367,213),(103,309,199),(97,268,184),(24,100,43),(380,421,310),(140,208,135),(65,170,102),(140,499,224),(185,434,266),(566,2264,847),(256,910,364),(115,285,217),(360,775,465),(385,793,539),(117,229,135),(119,383,147),(185,701,259),(433,513,433),(444,723,461),(466,1310,524),(458,1240,496),(578,1734,659),(39,258,86),(58,77,58),(122,401,136),(229,635,254),(115,265,106),(250,563,250),(7,60,16),(27,152,54),(4,201,67),(121,666,222),(69,321,107),(73,303,101),(67,291,97)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x0,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0xf,0x4081020408102040810204081,0⟩,
  ⟨[4],0xc51c92cd3d1,0xb564080000000000000000000000000c18302040000000000000000000000810204081020000000000000000001020408102040810000000000000002040810204081020408000000000004081020408102040810204000000008102040810204081020408102000010204081020408102040810204081,0⟩,
  ⟨[5],0x10620a34f412,0x58af58400000000000000000000000060c183020400000000000000000000c183060c081020000000000000000081020408102040810000000000008102040810204081020408000000010204081020408102040810204000000408102040810204081020408102000810204081020408102040810204081,0⟩,
  ⟨[6],0xc624b34f453,0xab50400000000000000000000000a74a8d01004000000000000000009e0c183060c081020000000000000004081020c18302040810000000000008102040810204081020408000000010204081020408102040810204000020408102040810204081020408102040810204081020408102040810204081,0⟩,
  ⟨[7],0x8520a30e412,0x138400000000000000000000000013664b10040000000000000000001289122448081100000000000000002483060c18302040810000000000000102040810204081020408000000000204081020408102040810204000000408102040810204081020408102000810204081020408102040810204081,0⟩,
  ⟨[8],0x441c930e412,0x108000000000000000000000000024471020000000000000000000002345890c408100000000000000000003060c183020408100000000000001020c183060c081020408000000000204081020408102040810204000000408102040810204081020408102000810204081020408102040810204081,0⟩,
  ⟨[9],0x441892cd3d0,0x1080000000000000000000000000214110200000000000000000000000407ef840810000000000000000003d060c183100408100000000000000780c183060c081020408000000000004081020400002040810204000000008102040810204081020408102000000204081020408102040810204081,0⟩,
  ⟨[10],0x314828d3d1,0x3b242000000000000000000000000074e4408100000000000000000000700c18310040810000000000000000dc183060c081020408000000000004080000c18302040810204000000008102040810204081020408102000010204081020408102040810204081,0⟩,
  ⟨[11],0x210724c30e,0x242000000000000000000000000000d8408100000000000000000000000c1831004081000000000000000000183060c401020408000000000001ab4060c1830204081020400000000000004080060c081020408102000000000081020408102040810204081,0⟩,
  ⟨[12],0x10c524b34f,0x20000000000000000000000000000090810000000000000000000000000331004081000000000000000001903060c401020408000000000000031060c1830204081020400000000000200183060c081020408102000000004081020408302040810204081,0⟩,
  ⟨[13],0x8418828c,0x810000000000000000000000000001004081000000000000000000000000c40102040800000000000000000001830204081020400000000000000003060c081020408102000000000000020c18302040810204081,0⟩,
  ⟨[14],0x418828c,0x2404081000000000000000000000000c40102040800000000000000000001830204081020400000000000000003060c081020408102000000000000060c18302040810204081,0⟩,
  ⟨[15],0x314724b,0x4081000000000000000000000000040102040800000000000000000000030204081020400000000000000000060c081020408102000000000000000c18302040810204081,0⟩,
  ⟨[16],0x9,0x302040810204081,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x9,0x302040810204081,0⟩,
  ⟨[18],0x8,0x2040810204081,0⟩,
  ⟨[19],0x8,0x2040810204081,0⟩,
  ⟨[20],0x8,0x2040810204081,0⟩,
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
  ⟨[31],0x1,0x1,0⟩,
  ⟨[62],0x1,0x1,0⟩]
def gateData2 : Array RowGate := #[
  ⟨[8,8],0x11482cd,0x6000000000000000000000000078f081020000000000000000000070e1c142850a140000000000000098e122448912242850a000000000000000000000000000000000,7⟩,
  ⟨[9,7],0x10c72ce,0xc00000000000000000000000000000c1830000000000000000000001e2c10204081c0000000000000180912142850a1428408000000000000000000000000000000000,6⟩,
  ⟨[9,8],0xc728d,0xe1830000000000000000000000f1e1020408100000000000000002f12242850a1428508000000000000000000000000000000000,7⟩,
  ⟨[9,9],0xc624c,0x401c3000000000000000000000001e1420408100000000000000000012244850a142850a000000000000000000000000000000000,8⟩,
  ⟨[10,7],0x8628d,0x2c600000000000000000000000401c3870c180000000000000002e5a1428408102040e000000000000000000000000000000000,6⟩,
  ⟨[10,8],0x8624c,0x605800000000000000000000003e5c3870e18000000000000000001e3c285081020408000000000000000000000000000000000,7⟩,
  ⟨[10,9],0x4524b,0x58000000000000000000000000103870e1c00000000000000000583c2850a1020408000000000000000000000000000000000,8⟩,
  ⟨[10,10],0x520b,0x582070e1c00000000000000000003c7850a1420408000000000000000800000000000000000,9⟩,
  ⟨[11,6],0x8628e,0x44880000000000000000000000561830b162c0000000000000002a3e5c2040e1c3870c000000000000000000000000000000000,5⟩,
  ⟨[11,7],0x4524b,0x8800000000000000000000000074306162c000000000000000003c58204081c3870e000000000000000000000000000000000,6⟩,
  ⟨[11,8],0x451ca,0xa0000000000000000000000000743060c2c000000000000000000000b0408103870e000000000000000000000000000000000,7⟩,
  ⟨[11,9],0x41cb,0xb860c18000000000000000000000b0408102070e000000000000000000000000000000000,8⟩,
  ⟨[11,10],0x4189,0xb860c1800000000000000000000000408102040e000000000000000000000000000000000,9⟩,
  ⟨[11,11],0x3189,0x70c18000000000000000000000005081020408000000000000000000000000000000000,10⟩,
  ⟨[12,6],0x441cb,0x1480000000000000000000000000060c18500000000000000000000003870e183060c000000000000000000000000000000000,5⟩,
  ⟨[12,7],0x41cb,0x58c1830000000000000000000000b870e1c3060c000000000000000000000000000000000,6⟩]
def gateData3 : Array RowGate := #[
  ⟨[12,8],0x41cb,0x140b1830000000000000000000000b870e1c3860c000000000000007000000000000000000,7⟩,
  ⟨[12,9],0x3189,0xb16300000000000000000000000040e1c3870c000000000000000000000000000000000,8⟩,
  ⟨[12,10],0x3189,0x18162c000000000000000000000004081c3870e000000000000000000000000000000000,9⟩,
  ⟨[12,11],0x2148,0x302c00000000000000000000000008103870e000000000000000000000000000000000,10⟩,
  ⟨[12,12],0x2148,0xc2c0000000000000000000000002c102070e000000000000000000004000000000000,11⟩,
  ⟨[13,5],0x21cc,0x22440000000000000000000003060c2c58b16000000000000000000000000000000000,4⟩,
  ⟨[13,6],0x31cb,0x142244000000000000000000000c060c1858b16000000000000000000000000000000000,5⟩,
  ⟨[13,7],0x218b,0x28440000000000000000000000060c1830b16000000000000000000000000000000000,6⟩,
  ⟨[13,8],0x218a,0x28500000000000000000000000070c1830616000000000000000000000000000000000,7⟩,
  ⟨[13,9],0x2148,0x18500000000000000000000000000e183060c000000000000000000000000000000000,8⟩,
  ⟨[13,10],0x2148,0x4e300000000000000000000000000e1c3060c000000000000000000000000000000000,9⟩,
  ⟨[13,11],0x6,0x0,10⟩,
  ⟨[13,12],0x6,0x0,11⟩,
  ⟨[13,13],0x6,0x0,12⟩,
  ⟨[14,5],0x18b,0xb162c60c18000000000000000000000000000000000,4⟩,
  ⟨[14,6],0x118b,0x98000000000000000000000006162c58c18000000000000007000000000000000000,5⟩]
def gateData4 : Array RowGate := #[
  ⟨[14,7],0x7,0x0,6⟩,
  ⟨[14,8],0x7,0x0,7⟩,
  ⟨[14,9],0x7,0x0,8⟩,
  ⟨[14,10],0x6,0x0,9⟩,
  ⟨[14,11],0x6,0x0,10⟩,
  ⟨[14,12],0x6,0x0,11⟩,
  ⟨[14,13],0x5,0x0,12⟩,
  ⟨[14,14],0x5,0x0,13⟩,
  ⟨[15,5],0x8,0x0,4⟩,
  ⟨[15,6],0x7,0x0,5⟩,
  ⟨[15,7],0x7,0x0,6⟩,
  ⟨[15,8],0x7,0x0,7⟩,
  ⟨[15,9],0x6,0x0,8⟩,
  ⟨[15,10],0x6,0x0,9⟩,
  ⟨[15,11],0x6,0x0,10⟩,
  ⟨[15,12],0x5,0x0,11⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,13],0x5,0x0,12⟩,
  ⟨[15,14],0x5,0x0,13⟩,
  ⟨[15,15],0x5,0x0,14⟩,
  ⟨[16,4],0x8,0x0,3⟩,
  ⟨[16,5],0x7,0x0,4⟩,
  ⟨[16,6],0x7,0x0,5⟩,
  ⟨[16,7],0x7,0x0,6⟩,
  ⟨[16,8],0x6,0x0,7⟩,
  ⟨[16,9],0x6,0x0,8⟩,
  ⟨[16,10],0x6,0x0,9⟩,
  ⟨[16,11],0x5,0x0,10⟩,
  ⟨[16,12],0x5,0x0,11⟩,
  ⟨[16,13],0x5,0x0,12⟩,
  ⟨[16,14],0x5,0x0,13⟩,
  ⟨[16,15],0x1,0x0,14⟩,
  ⟨[16,16],0x1,0x0,15⟩]
def gateData6 : Array RowGate := #[
  ⟨[17,4],0x7,0x0,3⟩,
  ⟨[17,5],0x7,0x0,4⟩,
  ⟨[17,6],0x7,0x0,5⟩,
  ⟨[17,7],0x6,0x0,6⟩,
  ⟨[17,8],0x6,0x0,7⟩,
  ⟨[17,9],0x6,0x0,8⟩,
  ⟨[17,10],0x5,0x0,9⟩,
  ⟨[17,11],0x5,0x0,10⟩,
  ⟨[17,12],0x1,0x0,11⟩,
  ⟨[17,13],0x1,0x0,12⟩,
  ⟨[17,14],0x1,0x0,13⟩,
  ⟨[17,15],0x1,0x0,14⟩,
  ⟨[17,16],0x1,0x0,15⟩,
  ⟨[17,17],0x1,0x0,16⟩,
  ⟨[18,4],0x7,0x0,3⟩,
  ⟨[18,5],0x7,0x0,4⟩]
def gateData7 : Array RowGate := #[
  ⟨[18,6],0x6,0x0,5⟩,
  ⟨[18,7],0x6,0x0,6⟩,
  ⟨[18,8],0x6,0x0,7⟩,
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
  ⟨[19,4],0x7,0x0,3⟩,
  ⟨[19,5],0x6,0x0,4⟩,
  ⟨[19,6],0x1,0x0,5⟩]
def gateData8 : Array RowGate := #[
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
  ⟨[20,4],0x1,0x0,3⟩,
  ⟨[20,5],0x1,0x0,4⟩,
  ⟨[20,6],0x1,0x0,5⟩]
def gateData9 : Array RowGate := #[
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
  ⟨[20,19],0x1,0x0,18⟩,
  ⟨[20,20],0x1,0x0,19⟩,
  ⟨[21,3],0x1,0x0,2⟩,
  ⟨[21,4],0x1,0x0,3⟩]
def gateData10 : Array RowGate := #[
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
  ⟨[21,17],0x1,0x0,16⟩,
  ⟨[21,18],0x1,0x0,17⟩,
  ⟨[21,19],0x1,0x0,18⟩,
  ⟨[21,20],0x1,0x0,19⟩]
def gateData11 : Array RowGate := #[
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
  ⟨[22,17],0x1,0x0,16⟩,
  ⟨[22,18],0x1,0x0,17⟩]
def gateData12 : Array RowGate := #[
  ⟨[23,3],0x1,0x0,2⟩,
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
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩]
def gateData13 : Array RowGate := #[
  ⟨[24,5],0x1,0x0,4⟩,
  ⟨[24,6],0x1,0x0,5⟩,
  ⟨[24,7],0x1,0x0,6⟩,
  ⟨[24,8],0x1,0x0,7⟩,
  ⟨[24,9],0x1,0x0,8⟩,
  ⟨[24,10],0x1,0x0,9⟩,
  ⟨[24,11],0x1,0x0,10⟩,
  ⟨[24,12],0x1,0x0,11⟩,
  ⟨[24,13],0x1,0x0,12⟩,
  ⟨[24,14],0x1,0x0,13⟩,
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[25,6],0x1,0x0,5⟩,
  ⟨[25,7],0x1,0x0,6⟩,
  ⟨[25,8],0x1,0x0,7⟩]
def gateData14 : Array RowGate := #[
  ⟨[25,9],0x1,0x0,8⟩,
  ⟨[25,10],0x1,0x0,9⟩,
  ⟨[25,11],0x1,0x0,10⟩,
  ⟨[25,12],0x1,0x0,11⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩,
  ⟨[26,5],0x1,0x0,4⟩,
  ⟨[26,6],0x1,0x0,5⟩,
  ⟨[26,7],0x1,0x0,6⟩,
  ⟨[26,8],0x1,0x0,7⟩,
  ⟨[26,9],0x1,0x0,8⟩,
  ⟨[26,10],0x1,0x0,9⟩,
  ⟨[27,3],0x1,0x0,2⟩,
  ⟨[27,4],0x1,0x0,3⟩,
  ⟨[27,5],0x1,0x0,4⟩,
  ⟨[27,6],0x1,0x0,5⟩]
def gateData15 : Array RowGate := #[
  ⟨[27,7],0x1,0x0,6⟩,
  ⟨[27,8],0x1,0x0,7⟩,
  ⟨[28,3],0x1,0x0,2⟩,
  ⟨[28,4],0x1,0x0,3⟩,
  ⟨[28,5],0x1,0x0,4⟩,
  ⟨[28,6],0x1,0x0,5⟩,
  ⟨[29,3],0x1,0x0,2⟩,
  ⟨[29,4],0x1,0x0,3⟩,
  ⟨[31,31],0x1,0x0,30⟩,
  ⟨[32,30],0x1,0x0,29⟩,
  ⟨[33,29],0x1,0x0,28⟩,
  ⟨[34,28],0x1,0x0,27⟩,
  ⟨[35,27],0x1,0x0,26⟩,
  ⟨[36,26],0x1,0x0,25⟩,
  ⟨[37,25],0x1,0x0,24⟩,
  ⟨[38,24],0x1,0x0,23⟩]
def gateData16 : Array RowGate := #[
  ⟨[39,23],0x1,0x0,22⟩,
  ⟨[40,22],0x1,0x0,21⟩,
  ⟨[41,21],0x1,0x0,20⟩,
  ⟨[42,20],0x1,0x0,19⟩,
  ⟨[43,19],0x1,0x0,18⟩,
  ⟨[44,18],0x1,0x0,17⟩,
  ⟨[45,17],0x1,0x0,16⟩,
  ⟨[46,16],0x1,0x0,15⟩,
  ⟨[47,15],0x1,0x0,14⟩,
  ⟨[48,14],0x1,0x0,13⟩,
  ⟨[49,13],0x1,0x0,12⟩,
  ⟨[50,12],0x1,0x0,11⟩,
  ⟨[51,11],0x1,0x0,10⟩,
  ⟨[52,10],0x1,0x0,9⟩,
  ⟨[53,9],0x1,0x0,8⟩,
  ⟨[54,8],0x1,0x0,7⟩]
def gateData17 : Array RowGate := #[
  ⟨[55,7],0x1,0x0,6⟩,
  ⟨[56,6],0x1,0x0,5⟩,
  ⟨[57,5],0x1,0x0,4⟩,
  ⟨[58,4],0x1,0x0,3⟩,
  ⟨[59,3],0x1,0x0,2⟩,
  ⟨[60,2],0x1,0x0,1⟩,
  ⟨[8,8,8],0x3188,0x1b122400000000000000000000000d1a3498912000000000000000000004081000000000,32⟩,
  ⟨[9,8,8],0x2188,0x1c1400000000000000000000000d1a3448912000000000000000000004081000000000,32⟩,
  ⟨[9,9,7],0x1148,0x14000000000000000000000000203468912000000000000000000004081000000000,33⟩,
  ⟨[9,9,8],0x1147,0x140000000000000000000000004a3468912000000000000000000000081020000000,34⟩,
  ⟨[9,9,9],0x1107,0x24000000000000000000000000003468912000000000000000000000081020000000,35⟩,
  ⟨[10,8,8],0x1107,0x1000000000000000000000000000384850a000000000000000000000081020000000,32⟩,
  ⟨[10,9,7],0x108,0x407050a000000000000000000004081020000000,33⟩,
  ⟨[10,9,8],0x1107,0x1400000000000000000000000000407090a000000000000000000000081020000000,34⟩,
  ⟨[10,9,9],0xc7,0x68912000000000000000000000081020000000,35⟩,
  ⟨[10,10,7],0x107,0x408090a000000000000000000000081020400000,36⟩]
def gateData18 : Array RowGate := #[
  ⟨[10,10,8],0xc7,0x68912000000000000000000000081020400000,37⟩,
  ⟨[10,10,9],0xc6,0x80912000000000000000000000001020400000,38⟩,
  ⟨[10,10,10],0xc5,0xd8912000000000000000000000000020400000,39⟩,
  ⟨[11,8,8],0x1107,0x1000000000000000000000000000382850a000000000000000000000081020000000,32⟩,
  ⟨[11,9,7],0x107,0x647050a000000000000000000000281020000000,33⟩,
  ⟨[11,9,8],0xc7,0x7050a000000000000000000000681020000000,34⟩,
  ⟨[11,9,9],0xc5,0x7050a000000000000000000000000020000000,35⟩,
  ⟨[11,10,7],0xc7,0xc850a000000000000000000000685020400000,36⟩,
  ⟨[11,10,8],0xc5,0x8050a000000000000000000000000020400000,37⟩,
  ⟨[11,10,9],0x5,0x20400000,38⟩,
  ⟨[11,10,10],0x4,0x400000,39⟩,
  ⟨[11,11,6],0xc7,0xc850a000000000000000000000285020400000,40⟩,
  ⟨[11,11,7],0xc5,0x80e0a000000000000000000000000020400000,41⟩,
  ⟨[11,11,8],0x5,0x20400000,42⟩,
  ⟨[11,11,9],0x4,0x400000,43⟩,
  ⟨[11,11,10],0x4,0x400000,44⟩]
def gateData19 : Array RowGate := #[
  ⟨[11,11,11],0x4,0x400000,45⟩,
  ⟨[12,8,8],0x5,0x20000000,32⟩,
  ⟨[12,9,7],0x5,0x20400000,33⟩,
  ⟨[12,9,8],0x5,0x20000000,34⟩,
  ⟨[12,9,9],0x5,0x20000000,35⟩,
  ⟨[12,10,7],0x5,0x20400000,36⟩,
  ⟨[12,10,8],0x5,0x20400000,37⟩,
  ⟨[12,10,9],0x4,0x400000,38⟩,
  ⟨[12,10,10],0x4,0x400000,39⟩,
  ⟨[12,11,6],0x5,0x20400000,40⟩,
  ⟨[12,11,7],0x5,0xa0400000,41⟩,
  ⟨[12,11,8],0x4,0x400000,42⟩,
  ⟨[12,11,9],0x4,0x400000,43⟩,
  ⟨[12,11,10],0x4,0x400000,44⟩,
  ⟨[12,11,11],0x4,0x408000,45⟩,
  ⟨[12,12,6],0x5,0xa0400000,46⟩]
def gateData20 : Array RowGate := #[
  ⟨[12,12,7],0x4,0x1400000,47⟩,
  ⟨[12,12,8],0x4,0x400000,48⟩,
  ⟨[12,12,9],0x4,0x408000,49⟩,
  ⟨[12,12,10],0x4,0x408000,50⟩,
  ⟨[12,12,11],0x3,0x8000,51⟩,
  ⟨[12,12,12],0x3,0x8000,52⟩,
  ⟨[13,8,8],0x5,0x20000000,32⟩,
  ⟨[13,9,7],0x5,0x20400000,33⟩,
  ⟨[13,9,8],0x5,0x20400000,34⟩,
  ⟨[13,9,9],0x4,0x0,35⟩,
  ⟨[13,10,7],0x5,0x20400000,36⟩,
  ⟨[13,10,8],0x4,0x400000,37⟩,
  ⟨[13,10,9],0x4,0x400000,38⟩,
  ⟨[13,10,10],0x4,0x1400000,39⟩,
  ⟨[13,11,6],0x5,0x20400000,40⟩,
  ⟨[13,11,7],0x4,0x400000,41⟩]
def gateData21 : Array RowGate := #[
  ⟨[13,11,8],0x4,0x400000,42⟩,
  ⟨[13,11,9],0x4,0x1400000,43⟩,
  ⟨[13,11,10],0x4,0x400000,44⟩,
  ⟨[13,11,11],0x3,0x8000,45⟩,
  ⟨[13,12,6],0x4,0x408000,46⟩,
  ⟨[13,12,7],0x4,0x1400000,47⟩,
  ⟨[13,12,8],0x4,0x1400000,48⟩,
  ⟨[13,12,9],0x4,0x408000,49⟩,
  ⟨[13,12,10],0x3,0x8000,50⟩,
  ⟨[13,12,11],0x3,0x8000,51⟩,
  ⟨[13,12,12],0x1,0x0,52⟩,
  ⟨[13,13,5],0x4,0x2a28000,53⟩,
  ⟨[13,13,6],0x4,0x1408000,54⟩,
  ⟨[13,13,7],0x4,0x1428000,55⟩,
  ⟨[13,13,8],0x4,0x1408000,56⟩,
  ⟨[13,13,9],0x3,0x8000,57⟩]
def gateData22 : Array RowGate := #[
  ⟨[13,13,10],0x3,0x8000,58⟩,
  ⟨[13,13,11],0x1,0x0,59⟩,
  ⟨[13,13,12],0x1,0x0,60⟩,
  ⟨[13,13,13],0x1,0x0,61⟩,
  ⟨[14,8,8],0x5,0x20000000,32⟩,
  ⟨[14,9,7],0x5,0x20400000,33⟩,
  ⟨[14,9,8],0x4,0x400000,34⟩,
  ⟨[14,9,9],0x4,0x400000,35⟩,
  ⟨[14,10,7],0x4,0x400000,36⟩,
  ⟨[14,10,8],0x4,0x400000,37⟩,
  ⟨[14,10,9],0x4,0x400000,38⟩,
  ⟨[14,10,10],0x4,0x1400000,39⟩,
  ⟨[14,11,6],0x4,0x400000,40⟩,
  ⟨[14,11,7],0x4,0x400000,41⟩,
  ⟨[14,11,8],0x4,0x400000,42⟩,
  ⟨[14,11,9],0x4,0x1400000,43⟩]
def gateData23 : Array RowGate := #[
  ⟨[14,11,10],0x1,0x0,44⟩,
  ⟨[14,11,11],0x1,0x0,45⟩,
  ⟨[14,12,6],0x4,0x408000,46⟩,
  ⟨[14,12,7],0x4,0x1408000,47⟩,
  ⟨[14,12,8],0x4,0x1400000,48⟩,
  ⟨[14,12,9],0x1,0x0,49⟩,
  ⟨[14,12,10],0x1,0x0,50⟩,
  ⟨[14,12,11],0x1,0x0,51⟩,
  ⟨[14,12,12],0x1,0x0,52⟩,
  ⟨[14,13,5],0x4,0x2a28000,53⟩,
  ⟨[14,13,6],0x4,0x1408000,54⟩,
  ⟨[14,13,7],0x4,0x2a28000,55⟩,
  ⟨[14,13,8],0x1,0x0,56⟩,
  ⟨[14,13,9],0x1,0x0,57⟩,
  ⟨[14,13,10],0x1,0x0,58⟩,
  ⟨[14,13,11],0x1,0x0,59⟩]
def gateData24 : Array RowGate := #[
  ⟨[14,13,12],0x1,0x0,60⟩,
  ⟨[14,13,13],0x1,0x0,61⟩,
  ⟨[14,14,5],0x4,0x2a54000,62⟩,
  ⟨[14,14,6],0x4,0x2a28000,63⟩,
  ⟨[14,14,7],0x1,0x0,64⟩,
  ⟨[14,14,8],0x1,0x0,65⟩,
  ⟨[14,14,9],0x1,0x0,66⟩,
  ⟨[14,14,10],0x1,0x0,67⟩,
  ⟨[14,14,11],0x1,0x0,68⟩,
  ⟨[14,14,12],0x1,0x0,69⟩,
  ⟨[14,14,13],0x1,0x0,70⟩,
  ⟨[14,14,14],0x1,0x0,71⟩,
  ⟨[15,8,8],0x4,0x0,32⟩,
  ⟨[15,9,7],0x4,0x400000,33⟩,
  ⟨[15,9,8],0x4,0x400000,34⟩,
  ⟨[15,9,9],0x1,0x0,35⟩]
def gateData25 : Array RowGate := #[
  ⟨[15,10,7],0x4,0x400000,36⟩,
  ⟨[15,10,8],0x1,0x0,37⟩,
  ⟨[15,10,9],0x1,0x0,38⟩,
  ⟨[15,10,10],0x1,0x0,39⟩,
  ⟨[15,11,6],0x4,0x400000,40⟩,
  ⟨[15,11,7],0x1,0x0,41⟩,
  ⟨[15,11,8],0x1,0x0,42⟩,
  ⟨[15,11,9],0x1,0x0,43⟩,
  ⟨[15,11,10],0x1,0x0,44⟩,
  ⟨[15,11,11],0x1,0x0,45⟩,
  ⟨[15,12,6],0x1,0x0,46⟩,
  ⟨[15,12,7],0x1,0x0,47⟩,
  ⟨[15,12,8],0x1,0x0,48⟩,
  ⟨[15,12,9],0x1,0x0,49⟩,
  ⟨[15,12,10],0x1,0x0,50⟩,
  ⟨[15,12,11],0x1,0x0,51⟩]
def gateData26 : Array RowGate := #[
  ⟨[15,12,12],0x1,0x0,52⟩,
  ⟨[15,13,5],0x1,0x0,53⟩,
  ⟨[15,13,6],0x1,0x0,54⟩,
  ⟨[15,13,7],0x1,0x0,55⟩,
  ⟨[15,13,8],0x1,0x0,56⟩,
  ⟨[15,13,9],0x1,0x0,57⟩,
  ⟨[15,13,10],0x1,0x0,58⟩,
  ⟨[15,13,11],0x1,0x0,59⟩,
  ⟨[15,13,12],0x1,0x0,60⟩,
  ⟨[15,13,13],0x1,0x0,61⟩,
  ⟨[15,14,5],0x1,0x0,62⟩,
  ⟨[15,14,6],0x1,0x0,63⟩,
  ⟨[15,14,7],0x1,0x0,64⟩,
  ⟨[15,14,8],0x1,0x0,65⟩,
  ⟨[15,14,9],0x1,0x0,66⟩,
  ⟨[15,14,10],0x1,0x0,67⟩]
def gateData27 : Array RowGate := #[
  ⟨[15,14,11],0x1,0x0,68⟩,
  ⟨[15,14,12],0x1,0x0,69⟩,
  ⟨[15,14,13],0x1,0x0,70⟩,
  ⟨[15,14,14],0x1,0x0,71⟩,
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
  ⟨[16,8,8],0x1,0x0,32⟩]
def gateData28 : Array RowGate := #[
  ⟨[16,9,7],0x1,0x0,33⟩,
  ⟨[16,9,8],0x1,0x0,34⟩,
  ⟨[16,9,9],0x1,0x0,35⟩,
  ⟨[16,10,7],0x1,0x0,36⟩,
  ⟨[16,10,8],0x1,0x0,37⟩,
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
  ⟨[16,12,8],0x1,0x0,48⟩]
def gateData29 : Array RowGate := #[
  ⟨[16,12,9],0x1,0x0,49⟩,
  ⟨[16,12,10],0x1,0x0,50⟩,
  ⟨[16,12,11],0x1,0x0,51⟩,
  ⟨[16,12,12],0x1,0x0,52⟩,
  ⟨[16,13,5],0x1,0x0,53⟩,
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
  ⟨[16,14,7],0x1,0x0,64⟩]
def gateData30 : Array RowGate := #[
  ⟨[16,14,8],0x1,0x0,65⟩,
  ⟨[16,14,9],0x1,0x0,66⟩,
  ⟨[16,14,10],0x1,0x0,67⟩,
  ⟨[16,14,11],0x1,0x0,68⟩,
  ⟨[16,14,12],0x1,0x0,69⟩,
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
  ⟨[16,15,13],0x1,0x0,80⟩]
def gateData31 : Array RowGate := #[
  ⟨[16,15,14],0x1,0x0,81⟩,
  ⟨[16,15,15],0x1,0x0,82⟩,
  ⟨[16,16,4],0x1,0x0,83⟩,
  ⟨[16,16,5],0x1,0x0,84⟩,
  ⟨[16,16,6],0x1,0x0,85⟩,
  ⟨[16,16,7],0x1,0x0,86⟩,
  ⟨[16,16,8],0x1,0x0,87⟩,
  ⟨[16,16,9],0x1,0x0,88⟩,
  ⟨[16,16,10],0x1,0x0,89⟩,
  ⟨[16,16,11],0x1,0x0,90⟩,
  ⟨[16,16,12],0x1,0x0,91⟩,
  ⟨[16,16,13],0x1,0x0,92⟩,
  ⟨[16,16,14],0x1,0x0,93⟩,
  ⟨[17,8,8],0x1,0x0,32⟩,
  ⟨[17,9,7],0x1,0x0,33⟩,
  ⟨[17,9,8],0x1,0x0,34⟩]
def gateData32 : Array RowGate := #[
  ⟨[17,9,9],0x1,0x0,35⟩,
  ⟨[17,10,7],0x1,0x0,36⟩,
  ⟨[17,10,8],0x1,0x0,37⟩,
  ⟨[17,10,9],0x1,0x0,38⟩,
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
  ⟨[17,12,10],0x1,0x0,50⟩]
def gateData33 : Array RowGate := #[
  ⟨[17,12,11],0x1,0x0,51⟩,
  ⟨[17,12,12],0x1,0x0,52⟩,
  ⟨[17,13,5],0x1,0x0,53⟩,
  ⟨[17,13,6],0x1,0x0,54⟩,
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
  ⟨[17,14,9],0x1,0x0,66⟩]
def gateData34 : Array RowGate := #[
  ⟨[17,14,10],0x1,0x0,67⟩,
  ⟨[17,14,11],0x1,0x0,68⟩,
  ⟨[17,14,12],0x1,0x0,69⟩,
  ⟨[17,14,13],0x1,0x0,70⟩,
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
  ⟨[17,16,4],0x1,0x0,83⟩,
  ⟨[17,16,5],0x1,0x0,84⟩]
def gateData35 : Array RowGate := #[
  ⟨[17,16,6],0x1,0x0,85⟩,
  ⟨[17,16,7],0x1,0x0,86⟩,
  ⟨[17,16,8],0x1,0x0,87⟩,
  ⟨[17,16,9],0x1,0x0,88⟩,
  ⟨[17,16,10],0x1,0x0,89⟩,
  ⟨[17,16,11],0x1,0x0,90⟩,
  ⟨[17,16,12],0x1,0x0,91⟩,
  ⟨[17,17,4],0x1,0x0,96⟩,
  ⟨[17,17,5],0x1,0x0,97⟩,
  ⟨[17,17,6],0x1,0x0,98⟩,
  ⟨[17,17,7],0x1,0x0,99⟩,
  ⟨[17,17,8],0x1,0x0,100⟩,
  ⟨[17,17,9],0x1,0x0,101⟩,
  ⟨[17,17,10],0x1,0x0,102⟩,
  ⟨[17,17,11],0x1,0x0,103⟩,
  ⟨[18,8,8],0x1,0x0,32⟩]
def gateData36 : Array RowGate := #[
  ⟨[18,9,7],0x1,0x0,33⟩,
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
  ⟨[18,12,7],0x1,0x0,47⟩,
  ⟨[18,12,8],0x1,0x0,48⟩]
def gateData37 : Array RowGate := #[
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
  ⟨[18,14,6],0x1,0x0,63⟩,
  ⟨[18,14,7],0x1,0x0,64⟩]
def gateData38 : Array RowGate := #[
  ⟨[18,14,8],0x1,0x0,65⟩,
  ⟨[18,14,9],0x1,0x0,66⟩,
  ⟨[18,14,10],0x1,0x0,67⟩,
  ⟨[18,14,11],0x1,0x0,68⟩,
  ⟨[18,14,12],0x1,0x0,69⟩,
  ⟨[18,15,5],0x1,0x0,72⟩,
  ⟨[18,15,6],0x1,0x0,73⟩,
  ⟨[18,15,7],0x1,0x0,74⟩,
  ⟨[18,15,8],0x1,0x0,75⟩,
  ⟨[18,15,9],0x1,0x0,76⟩,
  ⟨[18,15,10],0x1,0x0,77⟩,
  ⟨[18,15,11],0x1,0x0,78⟩,
  ⟨[18,16,4],0x1,0x0,83⟩,
  ⟨[18,16,5],0x1,0x0,84⟩,
  ⟨[18,16,6],0x1,0x0,85⟩,
  ⟨[18,16,7],0x1,0x0,86⟩]
def gateData39 : Array RowGate := #[
  ⟨[18,16,8],0x1,0x0,87⟩,
  ⟨[18,16,9],0x1,0x0,88⟩,
  ⟨[18,16,10],0x1,0x0,89⟩,
  ⟨[18,17,4],0x1,0x0,96⟩,
  ⟨[18,17,5],0x1,0x0,97⟩,
  ⟨[18,17,6],0x1,0x0,98⟩,
  ⟨[18,17,7],0x1,0x0,99⟩,
  ⟨[18,17,8],0x1,0x0,100⟩,
  ⟨[18,17,9],0x1,0x0,101⟩,
  ⟨[18,18,4],0x1,0x0,110⟩,
  ⟨[18,18,5],0x1,0x0,111⟩,
  ⟨[18,18,6],0x1,0x0,112⟩,
  ⟨[18,18,7],0x1,0x0,113⟩,
  ⟨[18,18,8],0x1,0x0,114⟩,
  ⟨[19,8,8],0x1,0x0,32⟩,
  ⟨[19,9,7],0x1,0x0,33⟩]
def gateData40 : Array RowGate := #[
  ⟨[19,9,8],0x1,0x0,34⟩,
  ⟨[19,9,9],0x1,0x0,35⟩,
  ⟨[19,10,7],0x1,0x0,36⟩,
  ⟨[19,10,8],0x1,0x0,37⟩,
  ⟨[19,10,9],0x1,0x0,38⟩,
  ⟨[19,10,10],0x1,0x0,39⟩,
  ⟨[19,11,6],0x1,0x0,40⟩,
  ⟨[19,11,7],0x1,0x0,41⟩,
  ⟨[19,11,8],0x1,0x0,42⟩,
  ⟨[19,11,9],0x1,0x0,43⟩,
  ⟨[19,11,10],0x1,0x0,44⟩,
  ⟨[19,11,11],0x1,0x0,45⟩,
  ⟨[19,12,6],0x1,0x0,46⟩,
  ⟨[19,12,7],0x1,0x0,47⟩,
  ⟨[19,12,8],0x1,0x0,48⟩,
  ⟨[19,12,9],0x1,0x0,49⟩]
def gateData41 : Array RowGate := #[
  ⟨[19,12,10],0x1,0x0,50⟩,
  ⟨[19,12,11],0x1,0x0,51⟩,
  ⟨[19,12,12],0x1,0x0,52⟩,
  ⟨[19,13,5],0x1,0x0,53⟩,
  ⟨[19,13,6],0x1,0x0,54⟩,
  ⟨[19,13,7],0x1,0x0,55⟩,
  ⟨[19,13,8],0x1,0x0,56⟩,
  ⟨[19,13,9],0x1,0x0,57⟩,
  ⟨[19,13,10],0x1,0x0,58⟩,
  ⟨[19,13,11],0x1,0x0,59⟩,
  ⟨[19,14,5],0x1,0x0,62⟩,
  ⟨[19,14,6],0x1,0x0,63⟩,
  ⟨[19,14,7],0x1,0x0,64⟩,
  ⟨[19,14,8],0x1,0x0,65⟩,
  ⟨[19,14,9],0x1,0x0,66⟩,
  ⟨[19,14,10],0x1,0x0,67⟩]
def gateData42 : Array RowGate := #[
  ⟨[19,15,5],0x1,0x0,72⟩,
  ⟨[19,15,6],0x1,0x0,73⟩,
  ⟨[19,15,7],0x1,0x0,74⟩,
  ⟨[19,15,8],0x1,0x0,75⟩,
  ⟨[19,15,9],0x1,0x0,76⟩,
  ⟨[19,16,4],0x1,0x0,83⟩,
  ⟨[19,16,5],0x1,0x0,84⟩,
  ⟨[19,16,6],0x1,0x0,85⟩,
  ⟨[19,16,7],0x1,0x0,86⟩,
  ⟨[19,16,8],0x1,0x0,87⟩,
  ⟨[19,17,4],0x1,0x0,96⟩,
  ⟨[19,17,5],0x1,0x0,97⟩,
  ⟨[19,17,6],0x1,0x0,98⟩,
  ⟨[19,17,7],0x1,0x0,99⟩,
  ⟨[19,18,4],0x1,0x0,110⟩,
  ⟨[19,18,5],0x1,0x0,111⟩]
def gateData43 : Array RowGate := #[
  ⟨[19,18,6],0x1,0x0,112⟩,
  ⟨[19,19,4],0x1,0x0,125⟩,
  ⟨[19,19,5],0x1,0x0,126⟩,
  ⟨[20,8,8],0x1,0x0,32⟩,
  ⟨[20,9,7],0x1,0x0,33⟩,
  ⟨[20,9,8],0x1,0x0,34⟩,
  ⟨[20,9,9],0x1,0x0,35⟩,
  ⟨[20,10,7],0x1,0x0,36⟩,
  ⟨[20,10,8],0x1,0x0,37⟩,
  ⟨[20,10,9],0x1,0x0,38⟩,
  ⟨[20,10,10],0x1,0x0,39⟩,
  ⟨[20,11,6],0x1,0x0,40⟩,
  ⟨[20,11,7],0x1,0x0,41⟩,
  ⟨[20,11,8],0x1,0x0,42⟩,
  ⟨[20,11,9],0x1,0x0,43⟩,
  ⟨[20,11,10],0x1,0x0,44⟩]
def gateData44 : Array RowGate := #[
  ⟨[20,11,11],0x1,0x0,45⟩,
  ⟨[20,12,6],0x1,0x0,46⟩,
  ⟨[20,12,7],0x1,0x0,47⟩,
  ⟨[20,12,8],0x1,0x0,48⟩,
  ⟨[20,12,9],0x1,0x0,49⟩,
  ⟨[20,12,10],0x1,0x0,50⟩,
  ⟨[20,13,5],0x1,0x0,53⟩,
  ⟨[20,13,6],0x1,0x0,54⟩,
  ⟨[20,13,7],0x1,0x0,55⟩,
  ⟨[20,13,8],0x1,0x0,56⟩,
  ⟨[20,13,9],0x1,0x0,57⟩,
  ⟨[20,14,5],0x1,0x0,62⟩,
  ⟨[20,14,6],0x1,0x0,63⟩,
  ⟨[20,14,7],0x1,0x0,64⟩,
  ⟨[20,14,8],0x1,0x0,65⟩,
  ⟨[20,15,5],0x1,0x0,72⟩]
def gateData45 : Array RowGate := #[
  ⟨[20,15,6],0x1,0x0,73⟩,
  ⟨[20,15,7],0x1,0x0,74⟩,
  ⟨[20,16,4],0x1,0x0,83⟩,
  ⟨[20,16,5],0x1,0x0,84⟩,
  ⟨[20,16,6],0x1,0x0,85⟩,
  ⟨[20,17,4],0x1,0x0,96⟩,
  ⟨[20,17,5],0x1,0x0,97⟩,
  ⟨[20,18,4],0x1,0x0,110⟩,
  ⟨[21,8,8],0x1,0x0,32⟩,
  ⟨[21,9,7],0x1,0x0,33⟩,
  ⟨[21,9,8],0x1,0x0,34⟩,
  ⟨[21,9,9],0x1,0x0,35⟩,
  ⟨[21,10,7],0x1,0x0,36⟩,
  ⟨[21,10,8],0x1,0x0,37⟩,
  ⟨[21,10,9],0x1,0x0,38⟩,
  ⟨[21,10,10],0x1,0x0,39⟩]
def gateData46 : Array RowGate := #[
  ⟨[21,11,6],0x1,0x0,40⟩,
  ⟨[21,11,7],0x1,0x0,41⟩,
  ⟨[21,11,8],0x1,0x0,42⟩,
  ⟨[21,11,9],0x1,0x0,43⟩,
  ⟨[21,12,6],0x1,0x0,46⟩,
  ⟨[21,12,7],0x1,0x0,47⟩,
  ⟨[21,12,8],0x1,0x0,48⟩,
  ⟨[21,13,5],0x1,0x0,53⟩,
  ⟨[21,13,6],0x1,0x0,54⟩,
  ⟨[21,13,7],0x1,0x0,55⟩,
  ⟨[21,14,5],0x1,0x0,62⟩,
  ⟨[21,14,6],0x1,0x0,63⟩,
  ⟨[21,15,5],0x1,0x0,72⟩,
  ⟨[21,16,4],0x1,0x0,83⟩,
  ⟨[21,21,20],0x1,0x0,175⟩,
  ⟨[22,8,8],0x1,0x0,32⟩]
def gateData47 : Array RowGate := #[
  ⟨[22,9,7],0x1,0x0,33⟩,
  ⟨[22,9,8],0x1,0x0,34⟩,
  ⟨[22,9,9],0x1,0x0,35⟩,
  ⟨[22,10,7],0x1,0x0,36⟩,
  ⟨[22,10,8],0x1,0x0,37⟩,
  ⟨[22,11,6],0x1,0x0,40⟩,
  ⟨[22,11,7],0x1,0x0,41⟩,
  ⟨[22,12,6],0x1,0x0,46⟩,
  ⟨[22,13,5],0x1,0x0,53⟩,
  ⟨[22,20,20],0x1,0x0,157⟩,
  ⟨[22,21,19],0x1,0x0,174⟩,
  ⟨[22,22,18],0x1,0x0,191⟩,
  ⟨[23,8,8],0x1,0x0,32⟩,
  ⟨[23,9,7],0x1,0x0,33⟩,
  ⟨[23,20,19],0x1,0x0,156⟩,
  ⟨[23,21,18],0x1,0x0,173⟩]
def gateData48 : Array RowGate := #[
  ⟨[23,22,17],0x1,0x0,190⟩,
  ⟨[23,23,16],0x1,0x0,205⟩,
  ⟨[24,19,19],0x1,0x0,140⟩,
  ⟨[24,20,18],0x1,0x0,155⟩,
  ⟨[24,21,17],0x1,0x0,172⟩,
  ⟨[24,22,16],0x1,0x0,189⟩,
  ⟨[24,23,15],0x1,0x0,204⟩,
  ⟨[24,24,14],0x1,0x0,217⟩,
  ⟨[25,19,18],0x1,0x0,139⟩,
  ⟨[25,20,17],0x1,0x0,154⟩,
  ⟨[25,21,16],0x1,0x0,171⟩,
  ⟨[25,22,15],0x1,0x0,188⟩,
  ⟨[25,23,14],0x1,0x0,203⟩,
  ⟨[25,24,13],0x1,0x0,216⟩,
  ⟨[25,25,12],0x1,0x0,227⟩,
  ⟨[26,18,18],0x1,0x0,124⟩]
def gateData49 : Array RowGate := #[
  ⟨[26,19,17],0x1,0x0,138⟩,
  ⟨[26,20,16],0x1,0x0,153⟩,
  ⟨[26,21,15],0x1,0x0,170⟩,
  ⟨[26,22,14],0x1,0x0,187⟩,
  ⟨[26,23,13],0x1,0x0,202⟩,
  ⟨[26,24,12],0x1,0x0,215⟩,
  ⟨[26,25,11],0x1,0x0,226⟩,
  ⟨[26,26,10],0x1,0x0,235⟩,
  ⟨[27,18,17],0x1,0x0,123⟩,
  ⟨[27,19,16],0x1,0x0,137⟩,
  ⟨[27,20,15],0x1,0x0,152⟩,
  ⟨[27,21,14],0x1,0x0,169⟩,
  ⟨[27,22,13],0x1,0x0,186⟩,
  ⟨[27,23,12],0x1,0x0,201⟩,
  ⟨[27,24,11],0x1,0x0,214⟩,
  ⟨[27,25,10],0x1,0x0,225⟩]
def gateData50 : Array RowGate := #[
  ⟨[27,26,9],0x1,0x0,234⟩,
  ⟨[27,27,8],0x1,0x0,241⟩,
  ⟨[28,17,17],0x1,0x0,109⟩,
  ⟨[28,18,16],0x1,0x0,122⟩,
  ⟨[28,19,15],0x1,0x0,136⟩,
  ⟨[28,20,14],0x1,0x0,151⟩,
  ⟨[28,21,13],0x1,0x0,168⟩,
  ⟨[28,22,12],0x1,0x0,185⟩,
  ⟨[28,23,11],0x1,0x0,200⟩,
  ⟨[28,24,10],0x1,0x0,213⟩,
  ⟨[28,25,9],0x1,0x0,224⟩,
  ⟨[28,26,8],0x1,0x0,233⟩,
  ⟨[28,27,7],0x1,0x0,240⟩,
  ⟨[28,28,6],0x1,0x0,245⟩,
  ⟨[29,17,16],0x1,0x0,108⟩,
  ⟨[29,18,15],0x1,0x0,121⟩]
def gateData51 : Array RowGate := #[
  ⟨[29,19,14],0x1,0x0,135⟩,
  ⟨[29,20,13],0x1,0x0,150⟩,
  ⟨[29,21,12],0x1,0x0,167⟩,
  ⟨[29,22,11],0x1,0x0,184⟩,
  ⟨[29,23,10],0x1,0x0,199⟩,
  ⟨[29,24,9],0x1,0x0,212⟩,
  ⟨[29,25,8],0x1,0x0,223⟩,
  ⟨[29,26,7],0x1,0x0,232⟩,
  ⟨[29,27,6],0x1,0x0,239⟩,
  ⟨[29,28,5],0x1,0x0,244⟩,
  ⟨[29,29,4],0x1,0x0,247⟩,
  ⟨[30,16,16],0x1,0x0,95⟩,
  ⟨[30,17,15],0x1,0x0,107⟩,
  ⟨[30,18,14],0x1,0x0,120⟩,
  ⟨[30,19,13],0x1,0x0,134⟩,
  ⟨[30,20,12],0x1,0x0,149⟩]
def gateData52 : Array RowGate := #[
  ⟨[30,21,11],0x1,0x0,166⟩,
  ⟨[30,22,10],0x1,0x0,183⟩,
  ⟨[30,23,9],0x1,0x0,198⟩,
  ⟨[30,24,8],0x1,0x0,211⟩,
  ⟨[30,25,7],0x1,0x0,222⟩,
  ⟨[30,26,6],0x1,0x0,231⟩,
  ⟨[30,27,5],0x1,0x0,238⟩,
  ⟨[30,28,4],0x1,0x0,243⟩,
  ⟨[30,29,3],0x1,0x0,246⟩,
  ⟨[31,16,15],0x1,0x0,94⟩,
  ⟨[31,17,14],0x1,0x0,106⟩,
  ⟨[31,18,13],0x1,0x0,119⟩,
  ⟨[31,19,12],0x1,0x0,133⟩,
  ⟨[31,20,11],0x1,0x0,148⟩,
  ⟨[31,21,10],0x1,0x0,165⟩,
  ⟨[31,22,9],0x1,0x0,182⟩]
def gateData53 : Array RowGate := #[
  ⟨[31,23,8],0x1,0x0,197⟩,
  ⟨[31,24,7],0x1,0x0,210⟩,
  ⟨[31,25,6],0x1,0x0,221⟩,
  ⟨[31,26,5],0x1,0x0,230⟩,
  ⟨[31,27,4],0x1,0x0,237⟩,
  ⟨[31,28,3],0x1,0x0,242⟩,
  ⟨[32,15,15],0x1,0x0,82⟩,
  ⟨[32,16,14],0x1,0x0,93⟩,
  ⟨[32,17,13],0x1,0x0,105⟩,
  ⟨[32,18,12],0x1,0x0,118⟩,
  ⟨[32,19,11],0x1,0x0,132⟩,
  ⟨[32,20,10],0x1,0x0,147⟩,
  ⟨[32,21,9],0x1,0x0,164⟩,
  ⟨[32,22,8],0x1,0x0,181⟩,
  ⟨[32,23,7],0x1,0x0,196⟩,
  ⟨[32,24,6],0x1,0x0,209⟩]
def gateData54 : Array RowGate := #[
  ⟨[32,25,5],0x1,0x0,220⟩,
  ⟨[32,26,4],0x1,0x0,229⟩,
  ⟨[32,27,3],0x1,0x0,236⟩,
  ⟨[33,15,14],0x1,0x0,81⟩,
  ⟨[33,16,13],0x1,0x0,92⟩,
  ⟨[33,17,12],0x1,0x0,104⟩,
  ⟨[33,18,11],0x1,0x0,117⟩,
  ⟨[33,19,10],0x1,0x0,131⟩,
  ⟨[33,20,9],0x1,0x0,146⟩,
  ⟨[33,21,8],0x1,0x0,163⟩,
  ⟨[33,22,7],0x1,0x0,180⟩,
  ⟨[33,23,6],0x1,0x0,195⟩,
  ⟨[33,24,5],0x1,0x0,208⟩,
  ⟨[33,25,4],0x1,0x0,219⟩,
  ⟨[33,26,3],0x1,0x0,228⟩,
  ⟨[34,14,14],0x1,0x0,71⟩]
def gateData55 : Array RowGate := #[
  ⟨[34,15,13],0x1,0x0,80⟩,
  ⟨[34,16,12],0x1,0x0,91⟩,
  ⟨[34,17,11],0x1,0x0,103⟩,
  ⟨[34,18,10],0x1,0x0,116⟩,
  ⟨[34,19,9],0x1,0x0,130⟩,
  ⟨[34,20,8],0x1,0x0,145⟩,
  ⟨[34,21,7],0x1,0x0,162⟩,
  ⟨[34,22,6],0x1,0x0,179⟩,
  ⟨[34,23,5],0x1,0x0,194⟩,
  ⟨[34,24,4],0x1,0x0,207⟩,
  ⟨[34,25,3],0x1,0x0,218⟩,
  ⟨[35,14,13],0x1,0x0,70⟩,
  ⟨[35,15,12],0x1,0x0,79⟩,
  ⟨[35,16,11],0x1,0x0,90⟩,
  ⟨[35,17,10],0x1,0x0,102⟩,
  ⟨[35,18,9],0x1,0x0,115⟩]
def gateData56 : Array RowGate := #[
  ⟨[35,19,8],0x1,0x0,129⟩,
  ⟨[35,20,7],0x1,0x0,144⟩,
  ⟨[35,21,6],0x1,0x0,161⟩,
  ⟨[35,22,5],0x1,0x0,178⟩,
  ⟨[35,23,4],0x1,0x0,193⟩,
  ⟨[35,24,3],0x1,0x0,206⟩,
  ⟨[36,13,13],0x1,0x0,61⟩,
  ⟨[36,14,12],0x1,0x0,69⟩,
  ⟨[36,15,11],0x1,0x0,78⟩,
  ⟨[36,16,10],0x1,0x0,89⟩,
  ⟨[36,17,9],0x1,0x0,101⟩,
  ⟨[36,18,8],0x1,0x0,114⟩,
  ⟨[36,19,7],0x1,0x0,128⟩,
  ⟨[36,20,6],0x1,0x0,143⟩,
  ⟨[36,21,5],0x1,0x0,160⟩,
  ⟨[36,22,4],0x1,0x0,177⟩]
def gateData57 : Array RowGate := #[
  ⟨[36,23,3],0x1,0x0,192⟩,
  ⟨[37,13,12],0x1,0x0,60⟩,
  ⟨[37,14,11],0x1,0x0,68⟩,
  ⟨[37,15,10],0x1,0x0,77⟩,
  ⟨[37,16,9],0x1,0x0,88⟩,
  ⟨[37,17,8],0x1,0x0,100⟩,
  ⟨[37,18,7],0x1,0x0,113⟩,
  ⟨[37,19,6],0x1,0x0,127⟩,
  ⟨[37,20,5],0x1,0x0,142⟩,
  ⟨[37,21,4],0x1,0x0,159⟩,
  ⟨[37,22,3],0x1,0x0,176⟩,
  ⟨[38,12,12],0x1,0x0,52⟩,
  ⟨[38,13,11],0x1,0x0,59⟩,
  ⟨[38,14,10],0x1,0x0,67⟩,
  ⟨[38,15,9],0x1,0x0,76⟩,
  ⟨[38,16,8],0x1,0x0,87⟩]
def gateData58 : Array RowGate := #[
  ⟨[38,17,7],0x1,0x0,99⟩,
  ⟨[38,18,6],0x1,0x0,112⟩,
  ⟨[38,19,5],0x1,0x0,126⟩,
  ⟨[38,20,4],0x1,0x0,141⟩,
  ⟨[38,21,3],0x1,0x0,158⟩,
  ⟨[39,12,11],0x1,0x0,51⟩,
  ⟨[39,13,10],0x1,0x0,58⟩,
  ⟨[39,14,9],0x1,0x0,66⟩,
  ⟨[39,15,8],0x1,0x0,75⟩,
  ⟨[39,16,7],0x1,0x0,86⟩,
  ⟨[39,17,6],0x1,0x0,98⟩,
  ⟨[39,18,5],0x1,0x0,111⟩,
  ⟨[39,19,4],0x1,0x0,125⟩,
  ⟨[40,11,11],0x1,0x0,45⟩,
  ⟨[40,12,10],0x1,0x0,50⟩,
  ⟨[40,13,9],0x1,0x0,57⟩]
def gateData59 : Array RowGate := #[
  ⟨[40,14,8],0x1,0x0,65⟩,
  ⟨[40,15,7],0x1,0x0,74⟩,
  ⟨[40,16,6],0x1,0x0,85⟩,
  ⟨[40,17,5],0x1,0x0,97⟩,
  ⟨[40,18,4],0x1,0x0,110⟩,
  ⟨[41,11,10],0x1,0x0,44⟩,
  ⟨[41,12,9],0x1,0x0,49⟩,
  ⟨[41,13,8],0x1,0x0,56⟩,
  ⟨[41,14,7],0x1,0x0,64⟩,
  ⟨[41,15,6],0x1,0x0,73⟩,
  ⟨[41,16,5],0x1,0x0,84⟩,
  ⟨[41,17,4],0x1,0x0,96⟩,
  ⟨[42,10,10],0x1,0x0,39⟩,
  ⟨[42,11,9],0x1,0x0,43⟩,
  ⟨[42,12,8],0x1,0x0,48⟩,
  ⟨[42,13,7],0x1,0x0,55⟩]
def gateData60 : Array RowGate := #[
  ⟨[42,14,6],0x1,0x0,63⟩,
  ⟨[42,15,5],0x1,0x0,72⟩,
  ⟨[42,16,4],0x1,0x0,83⟩,
  ⟨[43,10,9],0x1,0x0,38⟩,
  ⟨[43,11,8],0x1,0x0,42⟩,
  ⟨[43,12,7],0x1,0x0,47⟩,
  ⟨[43,13,6],0x1,0x0,54⟩,
  ⟨[43,14,5],0x1,0x0,62⟩,
  ⟨[44,9,9],0x1,0x0,35⟩,
  ⟨[44,10,8],0x1,0x0,37⟩,
  ⟨[44,11,7],0x1,0x0,41⟩,
  ⟨[44,12,6],0x1,0x0,46⟩,
  ⟨[44,13,5],0x1,0x0,53⟩,
  ⟨[45,9,8],0x1,0x0,34⟩,
  ⟨[45,10,7],0x1,0x0,36⟩,
  ⟨[45,11,6],0x1,0x0,40⟩]
def gateData61 : Array RowGate := #[
  ⟨[46,8,8],0x1,0x0,32⟩,
  ⟨[46,9,7],0x1,0x0,33⟩,
  ⟨[8,8,8,8],0x85,0x2426000000000000000000000000020400000,278⟩,
  ⟨[9,8,8,8],0x84,0x2326000000000000000000000000000400000,278⟩,
  ⟨[9,9,8,8],0x84,0x2226000000000000000000000000000400000,279⟩,
  ⟨[9,9,9,7],0x44,0x26000000000000000000000000001408000,280⟩,
  ⟨[9,9,9,8],0x44,0x26000000000000000000000000000408000,281⟩,
  ⟨[9,9,9,9],0x3,0x8000,282⟩,
  ⟨[10,8,8,8],0x4,0x400000,278⟩,
  ⟨[10,9,8,8],0x3,0x8000,279⟩,
  ⟨[10,9,9,7],0x3,0x8000,280⟩,
  ⟨[10,9,9,8],0x3,0x8000,281⟩,
  ⟨[10,9,9,9],0x3,0x8000,282⟩,
  ⟨[10,10,8,8],0x3,0x8000,283⟩,
  ⟨[10,10,9,7],0x3,0x28000,284⟩,
  ⟨[10,10,9,8],0x3,0x8000,285⟩]
def gateData62 : Array RowGate := #[
  ⟨[10,10,9,9],0x3,0x8000,286⟩,
  ⟨[10,10,10,7],0x3,0x28000,287⟩,
  ⟨[10,10,10,8],0x3,0x8000,288⟩,
  ⟨[10,10,10,9],0x3,0x8000,289⟩,
  ⟨[10,10,10,10],0x2,0x0,290⟩,
  ⟨[11,8,8,8],0x3,0x0,278⟩,
  ⟨[11,9,8,8],0x3,0x8000,279⟩,
  ⟨[11,9,9,7],0x3,0x8000,280⟩,
  ⟨[11,9,9,8],0x3,0x8000,281⟩,
  ⟨[11,9,9,9],0x3,0x8000,282⟩,
  ⟨[11,10,8,8],0x3,0x8000,283⟩,
  ⟨[11,10,9,7],0x3,0x28000,284⟩,
  ⟨[11,10,9,8],0x3,0x8000,285⟩,
  ⟨[11,10,9,9],0x3,0x28000,286⟩,
  ⟨[11,10,10,7],0x3,0x28000,287⟩,
  ⟨[11,10,10,8],0x3,0x28000,288⟩]
def gateData63 : Array RowGate := #[
  ⟨[11,10,10,9],0x2,0x0,289⟩,
  ⟨[11,10,10,10],0x1,0x0,290⟩,
  ⟨[11,11,8,8],0x3,0x8000,291⟩,
  ⟨[11,11,9,7],0x3,0x28000,292⟩,
  ⟨[11,11,9,8],0x3,0x28000,293⟩,
  ⟨[11,11,9,9],0x2,0x0,294⟩,
  ⟨[11,11,10,7],0x3,0x28000,295⟩,
  ⟨[11,11,10,8],0x2,0x0,296⟩,
  ⟨[11,11,10,9],0x1,0x0,297⟩,
  ⟨[11,11,10,10],0x1,0x0,298⟩,
  ⟨[11,11,11,6],0x3,0x28000,299⟩,
  ⟨[11,11,11,7],0x2,0x0,300⟩,
  ⟨[11,11,11,8],0x1,0x0,301⟩,
  ⟨[11,11,11,9],0x1,0x0,302⟩,
  ⟨[11,11,11,10],0x1,0x0,303⟩,
  ⟨[11,11,11,11],0x1,0x0,304⟩]
def gateData64 : Array RowGate := #[
  ⟨[12,8,8,8],0x3,0x0,278⟩,
  ⟨[12,9,8,8],0x3,0x8000,279⟩,
  ⟨[12,9,9,7],0x3,0x8000,280⟩,
  ⟨[12,9,9,8],0x3,0x8000,281⟩,
  ⟨[12,9,9,9],0x1,0x0,282⟩,
  ⟨[12,10,8,8],0x3,0x8000,283⟩,
  ⟨[12,10,9,7],0x3,0x28000,284⟩,
  ⟨[12,10,9,8],0x1,0x0,285⟩,
  ⟨[12,10,9,9],0x1,0x0,286⟩,
  ⟨[12,10,10,7],0x1,0x0,287⟩,
  ⟨[12,10,10,8],0x1,0x0,288⟩,
  ⟨[12,10,10,9],0x1,0x0,289⟩,
  ⟨[12,10,10,10],0x1,0x0,290⟩,
  ⟨[12,11,8,8],0x1,0x0,291⟩,
  ⟨[12,11,9,7],0x1,0x0,292⟩,
  ⟨[12,11,9,8],0x1,0x0,293⟩]
def gateData65 : Array RowGate := #[
  ⟨[12,11,9,9],0x1,0x0,294⟩,
  ⟨[12,11,10,7],0x1,0x0,295⟩,
  ⟨[12,11,10,8],0x1,0x0,296⟩,
  ⟨[12,11,10,9],0x1,0x0,297⟩,
  ⟨[12,11,10,10],0x1,0x0,298⟩,
  ⟨[12,11,11,6],0x1,0x0,299⟩,
  ⟨[12,11,11,7],0x1,0x0,300⟩,
  ⟨[12,11,11,8],0x1,0x0,301⟩,
  ⟨[12,11,11,9],0x1,0x0,302⟩,
  ⟨[12,11,11,10],0x1,0x0,303⟩,
  ⟨[12,11,11,11],0x1,0x0,304⟩,
  ⟨[12,12,8,8],0x1,0x0,305⟩,
  ⟨[12,12,9,7],0x1,0x0,306⟩,
  ⟨[12,12,9,8],0x1,0x0,307⟩,
  ⟨[12,12,9,9],0x1,0x0,308⟩,
  ⟨[12,12,10,7],0x1,0x0,309⟩]
def gateData66 : Array RowGate := #[
  ⟨[12,12,10,8],0x1,0x0,310⟩,
  ⟨[12,12,10,9],0x1,0x0,311⟩,
  ⟨[12,12,10,10],0x1,0x0,312⟩,
  ⟨[12,12,11,6],0x1,0x0,313⟩,
  ⟨[12,12,11,7],0x1,0x0,314⟩,
  ⟨[12,12,11,8],0x1,0x0,315⟩,
  ⟨[12,12,11,9],0x1,0x0,316⟩,
  ⟨[12,12,11,10],0x1,0x0,317⟩,
  ⟨[12,12,11,11],0x1,0x0,318⟩,
  ⟨[12,12,12,6],0x1,0x0,319⟩,
  ⟨[12,12,12,7],0x1,0x0,320⟩,
  ⟨[12,12,12,8],0x1,0x0,321⟩,
  ⟨[12,12,12,9],0x1,0x0,322⟩,
  ⟨[12,12,12,10],0x1,0x0,323⟩,
  ⟨[12,12,12,11],0x1,0x0,324⟩,
  ⟨[12,12,12,12],0x1,0x0,325⟩]
def gateData67 : Array RowGate := #[
  ⟨[13,8,8,8],0x1,0x0,278⟩,
  ⟨[13,9,8,8],0x1,0x0,279⟩,
  ⟨[13,9,9,7],0x1,0x0,280⟩,
  ⟨[13,9,9,8],0x1,0x0,281⟩,
  ⟨[13,9,9,9],0x1,0x0,282⟩,
  ⟨[13,10,8,8],0x1,0x0,283⟩,
  ⟨[13,10,9,7],0x1,0x0,284⟩,
  ⟨[13,10,9,8],0x1,0x0,285⟩,
  ⟨[13,10,9,9],0x1,0x0,286⟩,
  ⟨[13,10,10,7],0x1,0x0,287⟩,
  ⟨[13,10,10,8],0x1,0x0,288⟩,
  ⟨[13,10,10,9],0x1,0x0,289⟩,
  ⟨[13,10,10,10],0x1,0x0,290⟩,
  ⟨[13,11,8,8],0x1,0x0,291⟩,
  ⟨[13,11,9,7],0x1,0x0,292⟩,
  ⟨[13,11,9,8],0x1,0x0,293⟩]
def gateData68 : Array RowGate := #[
  ⟨[13,11,9,9],0x1,0x0,294⟩,
  ⟨[13,11,10,7],0x1,0x0,295⟩,
  ⟨[13,11,10,8],0x1,0x0,296⟩,
  ⟨[13,11,10,9],0x1,0x0,297⟩,
  ⟨[13,11,10,10],0x1,0x0,298⟩,
  ⟨[13,11,11,6],0x1,0x0,299⟩,
  ⟨[13,11,11,7],0x1,0x0,300⟩,
  ⟨[13,11,11,8],0x1,0x0,301⟩,
  ⟨[13,11,11,9],0x1,0x0,302⟩,
  ⟨[13,11,11,10],0x1,0x0,303⟩,
  ⟨[13,11,11,11],0x1,0x0,304⟩,
  ⟨[13,12,8,8],0x1,0x0,305⟩,
  ⟨[13,12,9,7],0x1,0x0,306⟩,
  ⟨[13,12,9,8],0x1,0x0,307⟩,
  ⟨[13,12,9,9],0x1,0x0,308⟩,
  ⟨[13,12,10,7],0x1,0x0,309⟩]
def gateData69 : Array RowGate := #[
  ⟨[13,12,10,8],0x1,0x0,310⟩,
  ⟨[13,12,10,9],0x1,0x0,311⟩,
  ⟨[13,12,10,10],0x1,0x0,312⟩,
  ⟨[13,12,11,6],0x1,0x0,313⟩,
  ⟨[13,12,11,7],0x1,0x0,314⟩,
  ⟨[13,12,11,8],0x1,0x0,315⟩,
  ⟨[13,12,11,9],0x1,0x0,316⟩,
  ⟨[13,12,11,10],0x1,0x0,317⟩,
  ⟨[13,12,11,11],0x1,0x0,318⟩,
  ⟨[13,12,12,6],0x1,0x0,319⟩,
  ⟨[13,12,12,7],0x1,0x0,320⟩,
  ⟨[13,12,12,8],0x1,0x0,321⟩,
  ⟨[13,12,12,9],0x1,0x0,322⟩,
  ⟨[13,12,12,10],0x1,0x0,323⟩,
  ⟨[13,12,12,11],0x1,0x0,324⟩,
  ⟨[13,12,12,12],0x1,0x0,325⟩]
def gateData70 : Array RowGate := #[
  ⟨[13,13,8,8],0x1,0x0,326⟩,
  ⟨[13,13,9,7],0x1,0x0,327⟩,
  ⟨[13,13,9,8],0x1,0x0,328⟩,
  ⟨[13,13,9,9],0x1,0x0,329⟩,
  ⟨[13,13,10,7],0x1,0x0,330⟩,
  ⟨[13,13,10,8],0x1,0x0,331⟩,
  ⟨[13,13,10,9],0x1,0x0,332⟩,
  ⟨[13,13,10,10],0x1,0x0,333⟩,
  ⟨[13,13,11,6],0x1,0x0,334⟩,
  ⟨[13,13,11,7],0x1,0x0,335⟩,
  ⟨[13,13,11,8],0x1,0x0,336⟩,
  ⟨[13,13,11,9],0x1,0x0,337⟩,
  ⟨[13,13,11,10],0x1,0x0,338⟩,
  ⟨[13,13,11,11],0x1,0x0,339⟩,
  ⟨[13,13,12,6],0x1,0x0,340⟩,
  ⟨[13,13,12,7],0x1,0x0,341⟩]
def gateData71 : Array RowGate := #[
  ⟨[13,13,12,8],0x1,0x0,342⟩,
  ⟨[13,13,12,9],0x1,0x0,343⟩,
  ⟨[13,13,12,10],0x1,0x0,344⟩,
  ⟨[13,13,12,11],0x1,0x0,345⟩,
  ⟨[13,13,13,5],0x1,0x0,347⟩,
  ⟨[13,13,13,6],0x1,0x0,348⟩,
  ⟨[13,13,13,7],0x1,0x0,349⟩,
  ⟨[13,13,13,8],0x1,0x0,350⟩,
  ⟨[13,13,13,9],0x1,0x0,351⟩,
  ⟨[13,13,13,10],0x1,0x0,352⟩,
  ⟨[14,8,8,8],0x1,0x0,278⟩,
  ⟨[14,9,8,8],0x1,0x0,279⟩,
  ⟨[14,9,9,7],0x1,0x0,280⟩,
  ⟨[14,9,9,8],0x1,0x0,281⟩,
  ⟨[14,9,9,9],0x1,0x0,282⟩,
  ⟨[14,10,8,8],0x1,0x0,283⟩]
def gateData72 : Array RowGate := #[
  ⟨[14,10,9,7],0x1,0x0,284⟩,
  ⟨[14,10,9,8],0x1,0x0,285⟩,
  ⟨[14,10,9,9],0x1,0x0,286⟩,
  ⟨[14,10,10,7],0x1,0x0,287⟩,
  ⟨[14,10,10,8],0x1,0x0,288⟩,
  ⟨[14,10,10,9],0x1,0x0,289⟩,
  ⟨[14,10,10,10],0x1,0x0,290⟩,
  ⟨[14,11,8,8],0x1,0x0,291⟩,
  ⟨[14,11,9,7],0x1,0x0,292⟩,
  ⟨[14,11,9,8],0x1,0x0,293⟩,
  ⟨[14,11,9,9],0x1,0x0,294⟩,
  ⟨[14,11,10,7],0x1,0x0,295⟩,
  ⟨[14,11,10,8],0x1,0x0,296⟩,
  ⟨[14,11,10,9],0x1,0x0,297⟩,
  ⟨[14,11,10,10],0x1,0x0,298⟩,
  ⟨[14,11,11,6],0x1,0x0,299⟩]
def gateData73 : Array RowGate := #[
  ⟨[14,11,11,7],0x1,0x0,300⟩,
  ⟨[14,11,11,8],0x1,0x0,301⟩,
  ⟨[14,11,11,9],0x1,0x0,302⟩,
  ⟨[14,11,11,10],0x1,0x0,303⟩,
  ⟨[14,11,11,11],0x1,0x0,304⟩,
  ⟨[14,12,8,8],0x1,0x0,305⟩,
  ⟨[14,12,9,7],0x1,0x0,306⟩,
  ⟨[14,12,9,8],0x1,0x0,307⟩,
  ⟨[14,12,9,9],0x1,0x0,308⟩,
  ⟨[14,12,10,7],0x1,0x0,309⟩,
  ⟨[14,12,10,8],0x1,0x0,310⟩,
  ⟨[14,12,10,9],0x1,0x0,311⟩,
  ⟨[14,12,10,10],0x1,0x0,312⟩,
  ⟨[14,12,11,6],0x1,0x0,313⟩,
  ⟨[14,12,11,7],0x1,0x0,314⟩,
  ⟨[14,12,11,8],0x1,0x0,315⟩]
def gateData74 : Array RowGate := #[
  ⟨[14,12,11,9],0x1,0x0,316⟩,
  ⟨[14,12,11,10],0x1,0x0,317⟩,
  ⟨[14,12,11,11],0x1,0x0,318⟩,
  ⟨[14,12,12,6],0x1,0x0,319⟩,
  ⟨[14,12,12,7],0x1,0x0,320⟩,
  ⟨[14,12,12,8],0x1,0x0,321⟩,
  ⟨[14,12,12,9],0x1,0x0,322⟩,
  ⟨[14,12,12,10],0x1,0x0,323⟩,
  ⟨[14,13,8,8],0x1,0x0,326⟩,
  ⟨[14,13,9,7],0x1,0x0,327⟩,
  ⟨[14,13,9,8],0x1,0x0,328⟩,
  ⟨[14,13,9,9],0x1,0x0,329⟩,
  ⟨[14,13,10,7],0x1,0x0,330⟩,
  ⟨[14,13,10,8],0x1,0x0,331⟩,
  ⟨[14,13,10,9],0x1,0x0,332⟩,
  ⟨[14,13,10,10],0x1,0x0,333⟩]
def gateData75 : Array RowGate := #[
  ⟨[14,13,11,6],0x1,0x0,334⟩,
  ⟨[14,13,11,7],0x1,0x0,335⟩,
  ⟨[14,13,11,8],0x1,0x0,336⟩,
  ⟨[14,13,11,9],0x1,0x0,337⟩,
  ⟨[14,13,11,10],0x1,0x0,338⟩,
  ⟨[14,13,12,6],0x1,0x0,340⟩,
  ⟨[14,13,12,7],0x1,0x0,341⟩,
  ⟨[14,13,12,8],0x1,0x0,342⟩,
  ⟨[14,13,12,9],0x1,0x0,343⟩,
  ⟨[14,13,13,5],0x1,0x0,347⟩,
  ⟨[14,13,13,6],0x1,0x0,348⟩,
  ⟨[14,13,13,7],0x1,0x0,349⟩,
  ⟨[14,13,13,8],0x1,0x0,350⟩,
  ⟨[14,14,8,8],0x1,0x0,356⟩,
  ⟨[14,14,9,7],0x1,0x0,357⟩,
  ⟨[14,14,9,8],0x1,0x0,358⟩]
def gateData76 : Array RowGate := #[
  ⟨[14,14,9,9],0x1,0x0,359⟩,
  ⟨[14,14,10,7],0x1,0x0,360⟩,
  ⟨[14,14,10,8],0x1,0x0,361⟩,
  ⟨[14,14,10,9],0x1,0x0,362⟩,
  ⟨[14,14,10,10],0x1,0x0,363⟩,
  ⟨[14,14,11,6],0x1,0x0,364⟩,
  ⟨[14,14,11,7],0x1,0x0,365⟩,
  ⟨[14,14,11,8],0x1,0x0,366⟩,
  ⟨[14,14,11,9],0x1,0x0,367⟩,
  ⟨[14,14,12,6],0x1,0x0,370⟩,
  ⟨[14,14,12,7],0x1,0x0,371⟩,
  ⟨[14,14,12,8],0x1,0x0,372⟩,
  ⟨[14,14,13,5],0x1,0x0,377⟩,
  ⟨[14,14,13,6],0x1,0x0,378⟩,
  ⟨[14,14,13,7],0x1,0x0,379⟩,
  ⟨[14,14,14,5],0x1,0x0,386⟩]
def gateData77 : Array RowGate := #[
  ⟨[14,14,14,6],0x1,0x0,387⟩,
  ⟨[15,8,8,8],0x1,0x0,278⟩,
  ⟨[15,9,8,8],0x1,0x0,279⟩,
  ⟨[15,9,9,7],0x1,0x0,280⟩,
  ⟨[15,9,9,8],0x1,0x0,281⟩,
  ⟨[15,9,9,9],0x1,0x0,282⟩,
  ⟨[15,10,8,8],0x1,0x0,283⟩,
  ⟨[15,10,9,7],0x1,0x0,284⟩,
  ⟨[15,10,9,8],0x1,0x0,285⟩,
  ⟨[15,10,9,9],0x1,0x0,286⟩,
  ⟨[15,10,10,7],0x1,0x0,287⟩,
  ⟨[15,10,10,8],0x1,0x0,288⟩,
  ⟨[15,10,10,9],0x1,0x0,289⟩,
  ⟨[15,10,10,10],0x1,0x0,290⟩,
  ⟨[15,11,8,8],0x1,0x0,291⟩,
  ⟨[15,11,9,7],0x1,0x0,292⟩]
def gateData78 : Array RowGate := #[
  ⟨[15,11,9,8],0x1,0x0,293⟩,
  ⟨[15,11,9,9],0x1,0x0,294⟩,
  ⟨[15,11,10,7],0x1,0x0,295⟩,
  ⟨[15,11,10,8],0x1,0x0,296⟩,
  ⟨[15,11,10,9],0x1,0x0,297⟩,
  ⟨[15,11,10,10],0x1,0x0,298⟩,
  ⟨[15,11,11,6],0x1,0x0,299⟩,
  ⟨[15,11,11,7],0x1,0x0,300⟩,
  ⟨[15,11,11,8],0x1,0x0,301⟩,
  ⟨[15,11,11,9],0x1,0x0,302⟩,
  ⟨[15,11,11,10],0x1,0x0,303⟩,
  ⟨[15,12,8,8],0x1,0x0,305⟩,
  ⟨[15,12,9,7],0x1,0x0,306⟩,
  ⟨[15,12,9,8],0x1,0x0,307⟩,
  ⟨[15,12,9,9],0x1,0x0,308⟩,
  ⟨[15,12,10,7],0x1,0x0,309⟩]
def gateData79 : Array RowGate := #[
  ⟨[15,12,10,8],0x1,0x0,310⟩,
  ⟨[15,12,10,9],0x1,0x0,311⟩,
  ⟨[15,12,10,10],0x1,0x0,312⟩,
  ⟨[15,12,11,6],0x1,0x0,313⟩,
  ⟨[15,12,11,7],0x1,0x0,314⟩,
  ⟨[15,12,11,8],0x1,0x0,315⟩,
  ⟨[15,12,11,9],0x1,0x0,316⟩,
  ⟨[15,12,12,6],0x1,0x0,319⟩,
  ⟨[15,12,12,7],0x1,0x0,320⟩,
  ⟨[15,12,12,8],0x1,0x0,321⟩,
  ⟨[15,13,8,8],0x1,0x0,326⟩,
  ⟨[15,13,9,7],0x1,0x0,327⟩,
  ⟨[15,13,9,8],0x1,0x0,328⟩,
  ⟨[15,13,9,9],0x1,0x0,329⟩,
  ⟨[15,13,10,7],0x1,0x0,330⟩,
  ⟨[15,13,10,8],0x1,0x0,331⟩]
def gateData80 : Array RowGate := #[
  ⟨[15,13,10,9],0x1,0x0,332⟩,
  ⟨[15,13,11,6],0x1,0x0,334⟩,
  ⟨[15,13,11,7],0x1,0x0,335⟩,
  ⟨[15,13,11,8],0x1,0x0,336⟩,
  ⟨[15,13,12,6],0x1,0x0,340⟩,
  ⟨[15,13,12,7],0x1,0x0,341⟩,
  ⟨[15,13,13,5],0x1,0x0,347⟩,
  ⟨[15,13,13,6],0x1,0x0,348⟩,
  ⟨[15,14,8,8],0x1,0x0,356⟩,
  ⟨[15,14,9,7],0x1,0x0,357⟩,
  ⟨[15,14,9,8],0x1,0x0,358⟩,
  ⟨[15,14,9,9],0x1,0x0,359⟩,
  ⟨[15,14,10,7],0x1,0x0,360⟩,
  ⟨[15,14,10,8],0x1,0x0,361⟩,
  ⟨[15,14,11,6],0x1,0x0,364⟩,
  ⟨[15,14,11,7],0x1,0x0,365⟩]
def gateData81 : Array RowGate := #[
  ⟨[15,14,12,6],0x1,0x0,370⟩,
  ⟨[15,14,13,5],0x1,0x0,377⟩,
  ⟨[15,15,8,8],0x1,0x0,396⟩,
  ⟨[15,15,9,7],0x1,0x0,397⟩,
  ⟨[15,15,9,8],0x1,0x0,398⟩,
  ⟨[15,15,10,7],0x1,0x0,400⟩,
  ⟨[15,15,11,6],0x1,0x0,404⟩,
  ⟨[16,8,8,8],0x1,0x0,278⟩,
  ⟨[16,9,8,8],0x1,0x0,279⟩,
  ⟨[16,9,9,7],0x1,0x0,280⟩,
  ⟨[16,9,9,8],0x1,0x0,281⟩,
  ⟨[16,9,9,9],0x1,0x0,282⟩,
  ⟨[16,10,8,8],0x1,0x0,283⟩,
  ⟨[16,10,9,7],0x1,0x0,284⟩,
  ⟨[16,10,9,8],0x1,0x0,285⟩,
  ⟨[16,10,9,9],0x1,0x0,286⟩]
def gateData82 : Array RowGate := #[
  ⟨[16,10,10,7],0x1,0x0,287⟩,
  ⟨[16,10,10,8],0x1,0x0,288⟩,
  ⟨[16,10,10,9],0x1,0x0,289⟩,
  ⟨[16,10,10,10],0x1,0x0,290⟩,
  ⟨[16,11,8,8],0x1,0x0,291⟩,
  ⟨[16,11,9,7],0x1,0x0,292⟩,
  ⟨[16,11,9,8],0x1,0x0,293⟩,
  ⟨[16,11,9,9],0x1,0x0,294⟩,
  ⟨[16,11,10,7],0x1,0x0,295⟩,
  ⟨[16,11,10,8],0x1,0x0,296⟩,
  ⟨[16,11,10,9],0x1,0x0,297⟩,
  ⟨[16,11,11,6],0x1,0x0,299⟩,
  ⟨[16,11,11,7],0x1,0x0,300⟩,
  ⟨[16,11,11,8],0x1,0x0,301⟩,
  ⟨[16,12,8,8],0x1,0x0,305⟩,
  ⟨[16,12,9,7],0x1,0x0,306⟩]
def gateData83 : Array RowGate := #[
  ⟨[16,12,9,8],0x1,0x0,307⟩,
  ⟨[16,12,9,9],0x1,0x0,308⟩,
  ⟨[16,12,10,7],0x1,0x0,309⟩,
  ⟨[16,12,10,8],0x1,0x0,310⟩,
  ⟨[16,12,11,6],0x1,0x0,313⟩,
  ⟨[16,12,11,7],0x1,0x0,314⟩,
  ⟨[16,12,12,6],0x1,0x0,319⟩,
  ⟨[16,13,8,8],0x1,0x0,326⟩,
  ⟨[16,13,9,7],0x1,0x0,327⟩,
  ⟨[16,13,9,8],0x1,0x0,328⟩,
  ⟨[16,13,10,7],0x1,0x0,330⟩,
  ⟨[16,13,11,6],0x1,0x0,334⟩,
  ⟨[16,14,8,8],0x1,0x0,356⟩,
  ⟨[16,14,9,7],0x1,0x0,357⟩,
  ⟨[16,16,15,15],0x1,0x0,497⟩,
  ⟨[16,16,16,14],0x1,0x0,508⟩]
def gateData84 : Array RowGate := #[
  ⟨[17,8,8,8],0x1,0x0,278⟩,
  ⟨[17,9,8,8],0x1,0x0,279⟩,
  ⟨[17,9,9,7],0x1,0x0,280⟩,
  ⟨[17,9,9,8],0x1,0x0,281⟩,
  ⟨[17,9,9,9],0x1,0x0,282⟩,
  ⟨[17,10,8,8],0x1,0x0,283⟩,
  ⟨[17,10,9,7],0x1,0x0,284⟩,
  ⟨[17,10,9,8],0x1,0x0,285⟩,
  ⟨[17,10,9,9],0x1,0x0,286⟩,
  ⟨[17,10,10,7],0x1,0x0,287⟩,
  ⟨[17,10,10,8],0x1,0x0,288⟩,
  ⟨[17,11,8,8],0x1,0x0,291⟩,
  ⟨[17,11,9,7],0x1,0x0,292⟩,
  ⟨[17,11,9,8],0x1,0x0,293⟩,
  ⟨[17,11,10,7],0x1,0x0,295⟩,
  ⟨[17,11,11,6],0x1,0x0,299⟩]
def gateData85 : Array RowGate := #[
  ⟨[17,12,8,8],0x1,0x0,305⟩,
  ⟨[17,12,9,7],0x1,0x0,306⟩,
  ⟨[17,15,15,15],0x1,0x0,446⟩,
  ⟨[17,16,15,14],0x1,0x0,496⟩,
  ⟨[17,16,16,13],0x1,0x0,507⟩,
  ⟨[17,17,14,14],0x1,0x0,548⟩,
  ⟨[17,17,15,13],0x1,0x0,557⟩,
  ⟨[17,17,16,12],0x1,0x0,566⟩,
  ⟨[17,17,17,11],0x1,0x0,574⟩,
  ⟨[18,8,8,8],0x1,0x0,278⟩,
  ⟨[18,9,8,8],0x1,0x0,279⟩,
  ⟨[18,9,9,7],0x1,0x0,280⟩,
  ⟨[18,9,9,8],0x1,0x0,281⟩,
  ⟨[18,10,8,8],0x1,0x0,283⟩,
  ⟨[18,10,9,7],0x1,0x0,284⟩,
  ⟨[18,15,15,14],0x1,0x0,445⟩]
def gateData86 : Array RowGate := #[
  ⟨[18,16,14,14],0x1,0x0,486⟩,
  ⟨[18,16,15,13],0x1,0x0,495⟩,
  ⟨[18,16,16,12],0x1,0x0,506⟩,
  ⟨[18,17,14,13],0x1,0x0,547⟩,
  ⟨[18,17,15,12],0x1,0x0,556⟩,
  ⟨[18,17,16,11],0x1,0x0,565⟩,
  ⟨[18,17,17,10],0x1,0x0,573⟩,
  ⟨[18,18,13,13],0x1,0x0,604⟩,
  ⟨[18,18,14,12],0x1,0x0,612⟩,
  ⟨[18,18,15,11],0x1,0x0,619⟩,
  ⟨[18,18,16,10],0x1,0x0,626⟩,
  ⟨[18,18,17,9],0x1,0x0,632⟩,
  ⟨[18,18,18,8],0x1,0x0,637⟩,
  ⟨[19,8,8,8],0x1,0x0,278⟩,
  ⟨[19,15,14,14],0x1,0x0,435⟩,
  ⟨[19,15,15,13],0x1,0x0,444⟩]
def gateData87 : Array RowGate := #[
  ⟨[19,16,14,13],0x1,0x0,485⟩,
  ⟨[19,16,15,12],0x1,0x0,494⟩,
  ⟨[19,16,16,11],0x1,0x0,505⟩,
  ⟨[19,17,13,13],0x1,0x0,538⟩,
  ⟨[19,17,14,12],0x1,0x0,546⟩,
  ⟨[19,17,15,11],0x1,0x0,555⟩,
  ⟨[19,17,16,10],0x1,0x0,564⟩,
  ⟨[19,17,17,9],0x1,0x0,572⟩,
  ⟨[19,18,13,12],0x1,0x0,603⟩,
  ⟨[19,18,14,11],0x1,0x0,611⟩,
  ⟨[19,18,15,10],0x1,0x0,618⟩,
  ⟨[19,18,16,9],0x1,0x0,625⟩,
  ⟨[19,18,17,8],0x1,0x0,631⟩,
  ⟨[19,18,18,7],0x1,0x0,636⟩,
  ⟨[19,19,12,12],0x1,0x0,658⟩,
  ⟨[19,19,13,11],0x1,0x0,665⟩]
def gateData88 : Array RowGate := #[
  ⟨[19,19,14,10],0x1,0x0,671⟩,
  ⟨[19,19,15,9],0x1,0x0,676⟩,
  ⟨[19,19,16,8],0x1,0x0,681⟩,
  ⟨[19,19,17,7],0x1,0x0,685⟩,
  ⟨[19,19,18,6],0x1,0x0,688⟩,
  ⟨[19,19,19,5],0x1,0x0,690⟩,
  ⟨[20,14,14,14],0x1,0x0,395⟩,
  ⟨[20,15,14,13],0x1,0x0,434⟩,
  ⟨[20,15,15,12],0x1,0x0,443⟩,
  ⟨[20,16,13,13],0x1,0x0,476⟩,
  ⟨[20,16,14,12],0x1,0x0,484⟩,
  ⟨[20,16,15,11],0x1,0x0,493⟩,
  ⟨[20,16,16,10],0x1,0x0,504⟩,
  ⟨[20,17,13,12],0x1,0x0,537⟩,
  ⟨[20,17,14,11],0x1,0x0,545⟩,
  ⟨[20,17,15,10],0x1,0x0,554⟩]
def gateData89 : Array RowGate := #[
  ⟨[20,17,16,9],0x1,0x0,563⟩,
  ⟨[20,17,17,8],0x1,0x0,571⟩,
  ⟨[20,18,12,12],0x1,0x0,595⟩,
  ⟨[20,18,13,11],0x1,0x0,602⟩,
  ⟨[20,18,14,10],0x1,0x0,610⟩,
  ⟨[20,18,15,9],0x1,0x0,617⟩,
  ⟨[20,18,16,8],0x1,0x0,624⟩,
  ⟨[20,18,17,7],0x1,0x0,630⟩,
  ⟨[20,18,18,6],0x1,0x0,635⟩,
  ⟨[20,19,12,11],0x1,0x0,657⟩,
  ⟨[20,19,13,10],0x1,0x0,664⟩,
  ⟨[20,19,14,9],0x1,0x0,670⟩,
  ⟨[20,19,15,8],0x1,0x0,675⟩,
  ⟨[20,19,16,7],0x1,0x0,680⟩,
  ⟨[20,19,17,6],0x1,0x0,684⟩,
  ⟨[20,19,18,5],0x1,0x0,687⟩]
def gateData90 : Array RowGate := #[
  ⟨[20,19,19,4],0x1,0x0,689⟩,
  ⟨[20,20,11,11],0x1,0x0,704⟩,
  ⟨[20,20,12,10],0x1,0x0,709⟩,
  ⟨[20,20,13,9],0x1,0x0,714⟩,
  ⟨[20,20,14,8],0x1,0x0,718⟩,
  ⟨[20,20,15,7],0x1,0x0,721⟩,
  ⟨[20,20,16,6],0x1,0x0,724⟩,
  ⟨[20,20,17,5],0x1,0x0,726⟩,
  ⟨[20,20,18,4],0x1,0x0,727⟩,
  ⟨[21,14,14,13],0x1,0x0,394⟩,
  ⟨[21,15,13,13],0x1,0x0,425⟩,
  ⟨[21,15,14,12],0x1,0x0,433⟩,
  ⟨[21,15,15,11],0x1,0x0,442⟩,
  ⟨[21,16,13,12],0x1,0x0,475⟩,
  ⟨[21,16,14,11],0x1,0x0,483⟩,
  ⟨[21,16,15,10],0x1,0x0,492⟩]
def gateData91 : Array RowGate := #[
  ⟨[21,16,16,9],0x1,0x0,503⟩,
  ⟨[21,17,12,12],0x1,0x0,529⟩,
  ⟨[21,17,13,11],0x1,0x0,536⟩,
  ⟨[21,17,14,10],0x1,0x0,544⟩,
  ⟨[21,17,15,9],0x1,0x0,553⟩,
  ⟨[21,17,16,8],0x1,0x0,562⟩,
  ⟨[21,17,17,7],0x1,0x0,570⟩,
  ⟨[21,18,12,11],0x1,0x0,594⟩,
  ⟨[21,18,13,10],0x1,0x0,601⟩,
  ⟨[21,18,14,9],0x1,0x0,609⟩,
  ⟨[21,18,15,8],0x1,0x0,616⟩,
  ⟨[21,18,16,7],0x1,0x0,623⟩,
  ⟨[21,18,17,6],0x1,0x0,629⟩,
  ⟨[21,18,18,5],0x1,0x0,634⟩,
  ⟨[21,19,11,11],0x1,0x0,651⟩,
  ⟨[21,19,12,10],0x1,0x0,656⟩]
def gateData92 : Array RowGate := #[
  ⟨[21,19,13,9],0x1,0x0,663⟩,
  ⟨[21,19,14,8],0x1,0x0,669⟩,
  ⟨[21,19,15,7],0x1,0x0,674⟩,
  ⟨[21,19,16,6],0x1,0x0,679⟩,
  ⟨[21,19,17,5],0x1,0x0,683⟩,
  ⟨[21,19,18,4],0x1,0x0,686⟩,
  ⟨[21,20,11,10],0x1,0x0,703⟩,
  ⟨[21,20,12,9],0x1,0x0,708⟩,
  ⟨[21,20,13,8],0x1,0x0,713⟩,
  ⟨[21,20,14,7],0x1,0x0,717⟩,
  ⟨[21,20,15,6],0x1,0x0,720⟩,
  ⟨[21,20,16,5],0x1,0x0,723⟩,
  ⟨[21,20,17,4],0x1,0x0,725⟩,
  ⟨[21,21,10,10],0x1,0x0,735⟩,
  ⟨[21,21,11,9],0x1,0x0,739⟩,
  ⟨[21,21,12,8],0x1,0x0,742⟩]
def gateData93 : Array RowGate := #[
  ⟨[21,21,13,7],0x1,0x0,745⟩,
  ⟨[21,21,14,6],0x1,0x0,747⟩,
  ⟨[21,21,15,5],0x1,0x0,748⟩,
  ⟨[21,21,16,4],0x1,0x0,749⟩,
  ⟨[22,14,13,13],0x1,0x0,385⟩,
  ⟨[22,14,14,12],0x1,0x0,393⟩,
  ⟨[22,15,13,12],0x1,0x0,424⟩,
  ⟨[22,15,14,11],0x1,0x0,432⟩,
  ⟨[22,15,15,10],0x1,0x0,441⟩,
  ⟨[22,16,12,12],0x1,0x0,467⟩,
  ⟨[22,16,13,11],0x1,0x0,474⟩,
  ⟨[22,16,14,10],0x1,0x0,482⟩,
  ⟨[22,16,15,9],0x1,0x0,491⟩,
  ⟨[22,16,16,8],0x1,0x0,502⟩,
  ⟨[22,17,12,11],0x1,0x0,528⟩,
  ⟨[22,17,13,10],0x1,0x0,535⟩]
def gateData94 : Array RowGate := #[
  ⟨[22,17,14,9],0x1,0x0,543⟩,
  ⟨[22,17,15,8],0x1,0x0,552⟩,
  ⟨[22,17,16,7],0x1,0x0,561⟩,
  ⟨[22,17,17,6],0x1,0x0,569⟩,
  ⟨[22,18,11,11],0x1,0x0,588⟩,
  ⟨[22,18,12,10],0x1,0x0,593⟩,
  ⟨[22,18,13,9],0x1,0x0,600⟩,
  ⟨[22,18,14,8],0x1,0x0,608⟩,
  ⟨[22,18,15,7],0x1,0x0,615⟩,
  ⟨[22,18,16,6],0x1,0x0,622⟩,
  ⟨[22,18,17,5],0x1,0x0,628⟩,
  ⟨[22,18,18,4],0x1,0x0,633⟩,
  ⟨[22,19,11,10],0x1,0x0,650⟩,
  ⟨[22,19,12,9],0x1,0x0,655⟩,
  ⟨[22,19,13,8],0x1,0x0,662⟩,
  ⟨[22,19,14,7],0x1,0x0,668⟩]
def gateData95 : Array RowGate := #[
  ⟨[22,19,15,6],0x1,0x0,673⟩,
  ⟨[22,19,16,5],0x1,0x0,678⟩,
  ⟨[22,19,17,4],0x1,0x0,682⟩,
  ⟨[22,20,10,10],0x1,0x0,698⟩,
  ⟨[22,20,11,9],0x1,0x0,702⟩,
  ⟨[22,20,12,8],0x1,0x0,707⟩,
  ⟨[22,20,13,7],0x1,0x0,712⟩,
  ⟨[22,20,14,6],0x1,0x0,716⟩,
  ⟨[22,20,15,5],0x1,0x0,719⟩,
  ⟨[22,20,16,4],0x1,0x0,722⟩,
  ⟨[22,21,10,9],0x1,0x0,734⟩,
  ⟨[22,21,11,8],0x1,0x0,738⟩,
  ⟨[22,21,12,7],0x1,0x0,741⟩,
  ⟨[22,21,13,6],0x1,0x0,744⟩,
  ⟨[22,21,14,5],0x1,0x0,746⟩,
  ⟨[22,22,9,9],0x1,0x0,754⟩]
def gateData96 : Array RowGate := #[
  ⟨[22,22,10,8],0x1,0x0,756⟩,
  ⟨[22,22,11,7],0x1,0x0,758⟩,
  ⟨[22,22,12,6],0x1,0x0,759⟩,
  ⟨[22,22,13,5],0x1,0x0,760⟩,
  ⟨[23,13,13,13],0x1,0x0,355⟩,
  ⟨[23,14,13,12],0x1,0x0,384⟩,
  ⟨[23,14,14,11],0x1,0x0,392⟩,
  ⟨[23,15,12,12],0x1,0x0,416⟩,
  ⟨[23,15,13,11],0x1,0x0,423⟩,
  ⟨[23,15,14,10],0x1,0x0,431⟩,
  ⟨[23,15,15,9],0x1,0x0,440⟩,
  ⟨[23,16,12,11],0x1,0x0,466⟩,
  ⟨[23,16,13,10],0x1,0x0,473⟩,
  ⟨[23,16,14,9],0x1,0x0,481⟩,
  ⟨[23,16,15,8],0x1,0x0,490⟩,
  ⟨[23,16,16,7],0x1,0x0,501⟩]
def gateData97 : Array RowGate := #[
  ⟨[23,17,11,11],0x1,0x0,522⟩,
  ⟨[23,17,12,10],0x1,0x0,527⟩,
  ⟨[23,17,13,9],0x1,0x0,534⟩,
  ⟨[23,17,14,8],0x1,0x0,542⟩,
  ⟨[23,17,15,7],0x1,0x0,551⟩,
  ⟨[23,17,16,6],0x1,0x0,560⟩,
  ⟨[23,17,17,5],0x1,0x0,568⟩,
  ⟨[23,18,11,10],0x1,0x0,587⟩,
  ⟨[23,18,12,9],0x1,0x0,592⟩,
  ⟨[23,18,13,8],0x1,0x0,599⟩,
  ⟨[23,18,14,7],0x1,0x0,607⟩,
  ⟨[23,18,15,6],0x1,0x0,614⟩,
  ⟨[23,18,16,5],0x1,0x0,621⟩,
  ⟨[23,18,17,4],0x1,0x0,627⟩,
  ⟨[23,19,10,10],0x1,0x0,645⟩,
  ⟨[23,19,11,9],0x1,0x0,649⟩]
def gateData98 : Array RowGate := #[
  ⟨[23,19,12,8],0x1,0x0,654⟩,
  ⟨[23,19,13,7],0x1,0x0,661⟩,
  ⟨[23,19,14,6],0x1,0x0,667⟩,
  ⟨[23,19,15,5],0x1,0x0,672⟩,
  ⟨[23,19,16,4],0x1,0x0,677⟩,
  ⟨[23,20,10,9],0x1,0x0,697⟩,
  ⟨[23,20,11,8],0x1,0x0,701⟩,
  ⟨[23,20,12,7],0x1,0x0,706⟩,
  ⟨[23,20,13,6],0x1,0x0,711⟩,
  ⟨[23,20,14,5],0x1,0x0,715⟩,
  ⟨[23,21,9,9],0x1,0x0,731⟩,
  ⟨[23,21,10,8],0x1,0x0,733⟩,
  ⟨[23,21,11,7],0x1,0x0,737⟩,
  ⟨[23,21,12,6],0x1,0x0,740⟩,
  ⟨[23,21,13,5],0x1,0x0,743⟩,
  ⟨[23,22,9,8],0x1,0x0,753⟩]
def gateData99 : Array RowGate := #[
  ⟨[23,22,10,7],0x1,0x0,755⟩,
  ⟨[23,22,11,6],0x1,0x0,757⟩,
  ⟨[23,23,8,8],0x1,0x0,764⟩,
  ⟨[23,23,9,7],0x1,0x0,765⟩,
  ⟨[24,13,13,12],0x1,0x0,354⟩,
  ⟨[24,14,12,12],0x1,0x0,376⟩,
  ⟨[24,14,13,11],0x1,0x0,383⟩,
  ⟨[24,14,14,10],0x1,0x0,391⟩,
  ⟨[24,15,12,11],0x1,0x0,415⟩,
  ⟨[24,15,13,10],0x1,0x0,422⟩,
  ⟨[24,15,14,9],0x1,0x0,430⟩,
  ⟨[24,15,15,8],0x1,0x0,439⟩,
  ⟨[24,16,11,11],0x1,0x0,460⟩,
  ⟨[24,16,12,10],0x1,0x0,465⟩,
  ⟨[24,16,13,9],0x1,0x0,472⟩,
  ⟨[24,16,14,8],0x1,0x0,480⟩]
def gateData100 : Array RowGate := #[
  ⟨[24,16,15,7],0x1,0x0,489⟩,
  ⟨[24,16,16,6],0x1,0x0,500⟩,
  ⟨[24,17,11,10],0x1,0x0,521⟩,
  ⟨[24,17,12,9],0x1,0x0,526⟩,
  ⟨[24,17,13,8],0x1,0x0,533⟩,
  ⟨[24,17,14,7],0x1,0x0,541⟩,
  ⟨[24,17,15,6],0x1,0x0,550⟩,
  ⟨[24,17,16,5],0x1,0x0,559⟩,
  ⟨[24,17,17,4],0x1,0x0,567⟩,
  ⟨[24,18,10,10],0x1,0x0,582⟩,
  ⟨[24,18,11,9],0x1,0x0,586⟩,
  ⟨[24,18,12,8],0x1,0x0,591⟩,
  ⟨[24,18,13,7],0x1,0x0,598⟩,
  ⟨[24,18,14,6],0x1,0x0,606⟩,
  ⟨[24,18,15,5],0x1,0x0,613⟩,
  ⟨[24,18,16,4],0x1,0x0,620⟩]
def gateData101 : Array RowGate := #[
  ⟨[24,19,10,9],0x1,0x0,644⟩,
  ⟨[24,19,11,8],0x1,0x0,648⟩,
  ⟨[24,19,12,7],0x1,0x0,653⟩,
  ⟨[24,19,13,6],0x1,0x0,660⟩,
  ⟨[24,19,14,5],0x1,0x0,666⟩,
  ⟨[24,20,9,9],0x1,0x0,694⟩,
  ⟨[24,20,10,8],0x1,0x0,696⟩,
  ⟨[24,20,11,7],0x1,0x0,700⟩,
  ⟨[24,20,12,6],0x1,0x0,705⟩,
  ⟨[24,20,13,5],0x1,0x0,710⟩,
  ⟨[24,21,9,8],0x1,0x0,730⟩,
  ⟨[24,21,10,7],0x1,0x0,732⟩,
  ⟨[24,21,11,6],0x1,0x0,736⟩,
  ⟨[24,22,8,8],0x1,0x0,751⟩,
  ⟨[24,22,9,7],0x1,0x0,752⟩,
  ⟨[25,13,12,12],0x1,0x0,346⟩]
def gateData102 : Array RowGate := #[
  ⟨[25,13,13,11],0x1,0x0,353⟩,
  ⟨[25,14,12,11],0x1,0x0,375⟩,
  ⟨[25,14,13,10],0x1,0x0,382⟩,
  ⟨[25,14,14,9],0x1,0x0,390⟩,
  ⟨[25,15,11,11],0x1,0x0,409⟩,
  ⟨[25,15,12,10],0x1,0x0,414⟩,
  ⟨[25,15,13,9],0x1,0x0,421⟩,
  ⟨[25,15,14,8],0x1,0x0,429⟩,
  ⟨[25,15,15,7],0x1,0x0,438⟩,
  ⟨[25,16,11,10],0x1,0x0,459⟩,
  ⟨[25,16,12,9],0x1,0x0,464⟩,
  ⟨[25,16,13,8],0x1,0x0,471⟩,
  ⟨[25,16,14,7],0x1,0x0,479⟩,
  ⟨[25,16,15,6],0x1,0x0,488⟩,
  ⟨[25,16,16,5],0x1,0x0,499⟩,
  ⟨[25,17,10,10],0x1,0x0,516⟩]
def gateData103 : Array RowGate := #[
  ⟨[25,17,11,9],0x1,0x0,520⟩,
  ⟨[25,17,12,8],0x1,0x0,525⟩,
  ⟨[25,17,13,7],0x1,0x0,532⟩,
  ⟨[25,17,14,6],0x1,0x0,540⟩,
  ⟨[25,17,15,5],0x1,0x0,549⟩,
  ⟨[25,17,16,4],0x1,0x0,558⟩,
  ⟨[25,18,10,9],0x1,0x0,581⟩,
  ⟨[25,18,11,8],0x1,0x0,585⟩,
  ⟨[25,18,12,7],0x1,0x0,590⟩,
  ⟨[25,18,13,6],0x1,0x0,597⟩,
  ⟨[25,18,14,5],0x1,0x0,605⟩,
  ⟨[25,19,9,9],0x1,0x0,641⟩,
  ⟨[25,19,10,8],0x1,0x0,643⟩,
  ⟨[25,19,11,7],0x1,0x0,647⟩,
  ⟨[25,19,12,6],0x1,0x0,652⟩,
  ⟨[25,19,13,5],0x1,0x0,659⟩]
def gateData104 : Array RowGate := #[
  ⟨[25,20,9,8],0x1,0x0,693⟩,
  ⟨[25,20,10,7],0x1,0x0,695⟩,
  ⟨[25,20,11,6],0x1,0x0,699⟩,
  ⟨[25,21,8,8],0x1,0x0,728⟩,
  ⟨[25,21,9,7],0x1,0x0,729⟩,
  ⟨[26,12,12,12],0x1,0x0,325⟩,
  ⟨[26,13,12,11],0x1,0x0,345⟩,
  ⟨[26,13,13,10],0x1,0x0,352⟩,
  ⟨[26,14,11,11],0x1,0x0,369⟩,
  ⟨[26,14,12,10],0x1,0x0,374⟩,
  ⟨[26,14,13,9],0x1,0x0,381⟩,
  ⟨[26,14,14,8],0x1,0x0,389⟩,
  ⟨[26,15,11,10],0x1,0x0,408⟩,
  ⟨[26,15,12,9],0x1,0x0,413⟩,
  ⟨[26,15,13,8],0x1,0x0,420⟩,
  ⟨[26,15,14,7],0x1,0x0,428⟩]
def gateData105 : Array RowGate := #[
  ⟨[26,15,15,6],0x1,0x0,437⟩,
  ⟨[26,16,10,10],0x1,0x0,454⟩,
  ⟨[26,16,11,9],0x1,0x0,458⟩,
  ⟨[26,16,12,8],0x1,0x0,463⟩,
  ⟨[26,16,13,7],0x1,0x0,470⟩,
  ⟨[26,16,14,6],0x1,0x0,478⟩,
  ⟨[26,16,15,5],0x1,0x0,487⟩,
  ⟨[26,16,16,4],0x1,0x0,498⟩,
  ⟨[26,17,10,9],0x1,0x0,515⟩,
  ⟨[26,17,11,8],0x1,0x0,519⟩,
  ⟨[26,17,12,7],0x1,0x0,524⟩,
  ⟨[26,17,13,6],0x1,0x0,531⟩,
  ⟨[26,17,14,5],0x1,0x0,539⟩,
  ⟨[26,18,9,9],0x1,0x0,578⟩,
  ⟨[26,18,10,8],0x1,0x0,580⟩,
  ⟨[26,18,11,7],0x1,0x0,584⟩]
def gateData106 : Array RowGate := #[
  ⟨[26,18,12,6],0x1,0x0,589⟩,
  ⟨[26,18,13,5],0x1,0x0,596⟩,
  ⟨[26,19,9,8],0x1,0x0,640⟩,
  ⟨[26,19,10,7],0x1,0x0,642⟩,
  ⟨[26,19,11,6],0x1,0x0,646⟩,
  ⟨[26,20,8,8],0x1,0x0,691⟩,
  ⟨[26,20,9,7],0x1,0x0,692⟩,
  ⟨[27,12,12,11],0x1,0x0,324⟩,
  ⟨[27,13,11,11],0x1,0x0,339⟩,
  ⟨[27,13,12,10],0x1,0x0,344⟩,
  ⟨[27,13,13,9],0x1,0x0,351⟩,
  ⟨[27,14,11,10],0x1,0x0,368⟩,
  ⟨[27,14,12,9],0x1,0x0,373⟩,
  ⟨[27,14,13,8],0x1,0x0,380⟩,
  ⟨[27,14,14,7],0x1,0x0,388⟩,
  ⟨[27,15,10,10],0x1,0x0,403⟩]
def gateData107 : Array RowGate := #[
  ⟨[27,15,11,9],0x1,0x0,407⟩,
  ⟨[27,15,12,8],0x1,0x0,412⟩,
  ⟨[27,15,13,7],0x1,0x0,419⟩,
  ⟨[27,15,14,6],0x1,0x0,427⟩,
  ⟨[27,15,15,5],0x1,0x0,436⟩,
  ⟨[27,16,10,9],0x1,0x0,453⟩,
  ⟨[27,16,11,8],0x1,0x0,457⟩,
  ⟨[27,16,12,7],0x1,0x0,462⟩,
  ⟨[27,16,13,6],0x1,0x0,469⟩,
  ⟨[27,16,14,5],0x1,0x0,477⟩,
  ⟨[27,17,9,9],0x1,0x0,512⟩,
  ⟨[27,17,10,8],0x1,0x0,514⟩,
  ⟨[27,17,11,7],0x1,0x0,518⟩,
  ⟨[27,17,12,6],0x1,0x0,523⟩,
  ⟨[27,17,13,5],0x1,0x0,530⟩,
  ⟨[27,18,9,8],0x1,0x0,577⟩]
def gateData108 : Array RowGate := #[
  ⟨[27,18,10,7],0x1,0x0,579⟩,
  ⟨[27,18,11,6],0x1,0x0,583⟩,
  ⟨[27,19,8,8],0x1,0x0,638⟩,
  ⟨[27,19,9,7],0x1,0x0,639⟩,
  ⟨[28,12,11,11],0x1,0x0,318⟩,
  ⟨[28,12,12,10],0x1,0x0,323⟩,
  ⟨[28,13,11,10],0x1,0x0,338⟩,
  ⟨[28,13,12,9],0x1,0x0,343⟩,
  ⟨[28,13,13,8],0x1,0x0,350⟩,
  ⟨[28,14,10,10],0x1,0x0,363⟩,
  ⟨[28,14,11,9],0x1,0x0,367⟩,
  ⟨[28,14,12,8],0x1,0x0,372⟩,
  ⟨[28,14,13,7],0x1,0x0,379⟩,
  ⟨[28,14,14,6],0x1,0x0,387⟩,
  ⟨[28,15,10,9],0x1,0x0,402⟩,
  ⟨[28,15,11,8],0x1,0x0,406⟩]
def gateData109 : Array RowGate := #[
  ⟨[28,15,12,7],0x1,0x0,411⟩,
  ⟨[28,15,13,6],0x1,0x0,418⟩,
  ⟨[28,15,14,5],0x1,0x0,426⟩,
  ⟨[28,16,9,9],0x1,0x0,450⟩,
  ⟨[28,16,10,8],0x1,0x0,452⟩,
  ⟨[28,16,11,7],0x1,0x0,456⟩,
  ⟨[28,16,12,6],0x1,0x0,461⟩,
  ⟨[28,16,13,5],0x1,0x0,468⟩,
  ⟨[28,17,9,8],0x1,0x0,511⟩,
  ⟨[28,17,10,7],0x1,0x0,513⟩,
  ⟨[28,17,11,6],0x1,0x0,517⟩,
  ⟨[28,18,8,8],0x1,0x0,575⟩,
  ⟨[28,18,9,7],0x1,0x0,576⟩,
  ⟨[29,11,11,11],0x1,0x0,304⟩,
  ⟨[29,12,11,10],0x1,0x0,317⟩,
  ⟨[29,12,12,9],0x1,0x0,322⟩]
def gateData110 : Array RowGate := #[
  ⟨[29,13,10,10],0x1,0x0,333⟩,
  ⟨[29,13,11,9],0x1,0x0,337⟩,
  ⟨[29,13,12,8],0x1,0x0,342⟩,
  ⟨[29,13,13,7],0x1,0x0,349⟩,
  ⟨[29,14,10,9],0x1,0x0,362⟩,
  ⟨[29,14,11,8],0x1,0x0,366⟩,
  ⟨[29,14,12,7],0x1,0x0,371⟩,
  ⟨[29,14,13,6],0x1,0x0,378⟩,
  ⟨[29,14,14,5],0x1,0x0,386⟩,
  ⟨[29,15,9,9],0x1,0x0,399⟩,
  ⟨[29,15,10,8],0x1,0x0,401⟩,
  ⟨[29,15,11,7],0x1,0x0,405⟩,
  ⟨[29,15,12,6],0x1,0x0,410⟩,
  ⟨[29,15,13,5],0x1,0x0,417⟩,
  ⟨[29,16,9,8],0x1,0x0,449⟩,
  ⟨[29,16,10,7],0x1,0x0,451⟩]
def gateData111 : Array RowGate := #[
  ⟨[29,16,11,6],0x1,0x0,455⟩,
  ⟨[29,17,8,8],0x1,0x0,509⟩,
  ⟨[29,17,9,7],0x1,0x0,510⟩,
  ⟨[30,11,11,10],0x1,0x0,303⟩,
  ⟨[30,12,10,10],0x1,0x0,312⟩,
  ⟨[30,12,11,9],0x1,0x0,316⟩,
  ⟨[30,12,12,8],0x1,0x0,321⟩,
  ⟨[30,13,10,9],0x1,0x0,332⟩,
  ⟨[30,13,11,8],0x1,0x0,336⟩,
  ⟨[30,13,12,7],0x1,0x0,341⟩,
  ⟨[30,13,13,6],0x1,0x0,348⟩,
  ⟨[30,14,9,9],0x1,0x0,359⟩,
  ⟨[30,14,10,8],0x1,0x0,361⟩,
  ⟨[30,14,11,7],0x1,0x0,365⟩,
  ⟨[30,14,12,6],0x1,0x0,370⟩,
  ⟨[30,14,13,5],0x1,0x0,377⟩]
def gateData112 : Array RowGate := #[
  ⟨[30,15,9,8],0x1,0x0,398⟩,
  ⟨[30,15,10,7],0x1,0x0,400⟩,
  ⟨[30,15,11,6],0x1,0x0,404⟩,
  ⟨[30,16,8,8],0x1,0x0,447⟩,
  ⟨[30,16,9,7],0x1,0x0,448⟩,
  ⟨[31,11,10,10],0x1,0x0,298⟩,
  ⟨[31,11,11,9],0x1,0x0,302⟩,
  ⟨[31,12,10,9],0x1,0x0,311⟩,
  ⟨[31,12,11,8],0x1,0x0,315⟩,
  ⟨[31,12,12,7],0x1,0x0,320⟩,
  ⟨[31,13,9,9],0x1,0x0,329⟩,
  ⟨[31,13,10,8],0x1,0x0,331⟩,
  ⟨[31,13,11,7],0x1,0x0,335⟩,
  ⟨[31,13,12,6],0x1,0x0,340⟩,
  ⟨[31,13,13,5],0x1,0x0,347⟩,
  ⟨[31,14,9,8],0x1,0x0,358⟩]
def gateData113 : Array RowGate := #[
  ⟨[31,14,10,7],0x1,0x0,360⟩,
  ⟨[31,14,11,6],0x1,0x0,364⟩,
  ⟨[31,15,8,8],0x1,0x0,396⟩,
  ⟨[31,15,9,7],0x1,0x0,397⟩,
  ⟨[32,10,10,10],0x1,0x0,290⟩,
  ⟨[32,11,10,9],0x1,0x0,297⟩,
  ⟨[32,11,11,8],0x1,0x0,301⟩,
  ⟨[32,12,9,9],0x1,0x0,308⟩,
  ⟨[32,12,10,8],0x1,0x0,310⟩,
  ⟨[32,12,11,7],0x1,0x0,314⟩,
  ⟨[32,12,12,6],0x1,0x0,319⟩,
  ⟨[32,13,9,8],0x1,0x0,328⟩,
  ⟨[32,13,10,7],0x1,0x0,330⟩,
  ⟨[32,13,11,6],0x1,0x0,334⟩,
  ⟨[32,14,8,8],0x1,0x0,356⟩,
  ⟨[32,14,9,7],0x1,0x0,357⟩]
def gateData114 : Array RowGate := #[
  ⟨[33,10,10,9],0x1,0x0,289⟩,
  ⟨[33,11,9,9],0x1,0x0,294⟩,
  ⟨[33,11,10,8],0x1,0x0,296⟩,
  ⟨[33,11,11,7],0x1,0x0,300⟩,
  ⟨[33,12,9,8],0x1,0x0,307⟩,
  ⟨[33,12,10,7],0x1,0x0,309⟩,
  ⟨[33,12,11,6],0x1,0x0,313⟩,
  ⟨[33,13,8,8],0x1,0x0,326⟩,
  ⟨[33,13,9,7],0x1,0x0,327⟩,
  ⟨[34,10,9,9],0x1,0x0,286⟩,
  ⟨[34,10,10,8],0x1,0x0,288⟩,
  ⟨[34,11,9,8],0x1,0x0,293⟩,
  ⟨[34,11,10,7],0x1,0x0,295⟩,
  ⟨[34,11,11,6],0x1,0x0,299⟩,
  ⟨[34,12,8,8],0x1,0x0,305⟩,
  ⟨[34,12,9,7],0x1,0x0,306⟩]
def gateData115 : Array RowGate := #[
  ⟨[35,9,9,9],0x1,0x0,282⟩,
  ⟨[35,10,9,8],0x1,0x0,285⟩,
  ⟨[35,10,10,7],0x1,0x0,287⟩,
  ⟨[35,11,8,8],0x1,0x0,291⟩,
  ⟨[35,11,9,7],0x1,0x0,292⟩,
  ⟨[36,9,9,8],0x1,0x0,281⟩,
  ⟨[36,10,8,8],0x1,0x0,283⟩,
  ⟨[36,10,9,7],0x1,0x0,284⟩,
  ⟨[37,9,8,8],0x1,0x0,279⟩,
  ⟨[37,9,9,7],0x1,0x0,280⟩,
  ⟨[38,8,8,8],0x1,0x0,278⟩,
  ⟨[8,8,8,8,8],0x2,0x0,978⟩,
  ⟨[9,8,8,8,8],0x2,0x0,978⟩,
  ⟨[9,9,8,8,8],0x2,0x0,979⟩,
  ⟨[9,9,9,8,8],0x2,0x0,980⟩,
  ⟨[9,9,9,9,7],0x2,0x100,981⟩]
def gateData116 : Array RowGate := #[
  ⟨[9,9,9,9,8],0x2,0x100,982⟩,
  ⟨[9,9,9,9,9],0x1,0x0,983⟩,
  ⟨[10,8,8,8,8],0x2,0x100,978⟩,
  ⟨[10,9,8,8,8],0x1,0x0,979⟩,
  ⟨[10,9,9,8,8],0x1,0x0,980⟩,
  ⟨[10,9,9,9,7],0x1,0x0,981⟩,
  ⟨[10,9,9,9,8],0x1,0x0,982⟩,
  ⟨[10,9,9,9,9],0x1,0x0,983⟩,
  ⟨[10,10,8,8,8],0x1,0x0,984⟩,
  ⟨[10,10,9,8,8],0x1,0x0,985⟩,
  ⟨[10,10,9,9,7],0x1,0x0,986⟩,
  ⟨[10,10,9,9,8],0x1,0x0,987⟩,
  ⟨[10,10,9,9,9],0x1,0x0,988⟩,
  ⟨[10,10,10,8,8],0x1,0x0,989⟩,
  ⟨[10,10,10,9,7],0x1,0x0,990⟩,
  ⟨[10,10,10,9,8],0x1,0x0,991⟩]
def gateData117 : Array RowGate := #[
  ⟨[10,10,10,9,9],0x1,0x0,992⟩,
  ⟨[10,10,10,10,7],0x1,0x0,993⟩,
  ⟨[10,10,10,10,8],0x1,0x0,994⟩,
  ⟨[10,10,10,10,9],0x1,0x0,995⟩,
  ⟨[10,10,10,10,10],0x1,0x0,996⟩,
  ⟨[11,8,8,8,8],0x1,0x0,978⟩,
  ⟨[11,9,8,8,8],0x1,0x0,979⟩,
  ⟨[11,9,9,8,8],0x1,0x0,980⟩,
  ⟨[11,9,9,9,7],0x1,0x0,981⟩,
  ⟨[11,9,9,9,8],0x1,0x0,982⟩,
  ⟨[11,9,9,9,9],0x1,0x0,983⟩,
  ⟨[11,10,8,8,8],0x1,0x0,984⟩,
  ⟨[11,10,9,8,8],0x1,0x0,985⟩,
  ⟨[11,10,9,9,7],0x1,0x0,986⟩,
  ⟨[11,10,9,9,8],0x1,0x0,987⟩,
  ⟨[11,10,9,9,9],0x1,0x0,988⟩]
def gateData118 : Array RowGate := #[
  ⟨[11,10,10,8,8],0x1,0x0,989⟩,
  ⟨[11,10,10,9,7],0x1,0x0,990⟩,
  ⟨[11,10,10,9,8],0x1,0x0,991⟩,
  ⟨[11,10,10,9,9],0x1,0x0,992⟩,
  ⟨[11,10,10,10,7],0x1,0x0,993⟩,
  ⟨[11,10,10,10,8],0x1,0x0,994⟩,
  ⟨[11,10,10,10,9],0x1,0x0,995⟩,
  ⟨[11,10,10,10,10],0x1,0x0,996⟩,
  ⟨[11,11,8,8,8],0x1,0x0,997⟩,
  ⟨[11,11,9,8,8],0x1,0x0,998⟩,
  ⟨[11,11,9,9,7],0x1,0x0,999⟩,
  ⟨[11,11,9,9,8],0x1,0x0,1000⟩,
  ⟨[11,11,9,9,9],0x1,0x0,1001⟩,
  ⟨[11,11,10,8,8],0x1,0x0,1002⟩,
  ⟨[11,11,10,9,7],0x1,0x0,1003⟩,
  ⟨[11,11,10,9,8],0x1,0x0,1004⟩]
def gateData119 : Array RowGate := #[
  ⟨[11,11,10,9,9],0x1,0x0,1005⟩,
  ⟨[11,11,10,10,7],0x1,0x0,1006⟩,
  ⟨[11,11,10,10,8],0x1,0x0,1007⟩,
  ⟨[11,11,10,10,9],0x1,0x0,1008⟩,
  ⟨[11,11,11,8,8],0x1,0x0,1010⟩,
  ⟨[11,11,11,9,7],0x1,0x0,1011⟩,
  ⟨[11,11,11,9,8],0x1,0x0,1012⟩,
  ⟨[11,11,11,9,9],0x1,0x0,1013⟩,
  ⟨[11,11,11,10,7],0x1,0x0,1014⟩,
  ⟨[11,11,11,10,8],0x1,0x0,1015⟩,
  ⟨[11,11,11,11,6],0x1,0x0,1018⟩,
  ⟨[11,11,11,11,7],0x1,0x0,1019⟩,
  ⟨[12,8,8,8,8],0x1,0x0,978⟩,
  ⟨[12,9,8,8,8],0x1,0x0,979⟩,
  ⟨[12,9,9,8,8],0x1,0x0,980⟩,
  ⟨[12,9,9,9,7],0x1,0x0,981⟩]
def gateData120 : Array RowGate := #[
  ⟨[12,9,9,9,8],0x1,0x0,982⟩,
  ⟨[12,9,9,9,9],0x1,0x0,983⟩,
  ⟨[12,10,8,8,8],0x1,0x0,984⟩,
  ⟨[12,10,9,8,8],0x1,0x0,985⟩,
  ⟨[12,10,9,9,7],0x1,0x0,986⟩,
  ⟨[12,10,9,9,8],0x1,0x0,987⟩,
  ⟨[12,10,9,9,9],0x1,0x0,988⟩,
  ⟨[12,10,10,8,8],0x1,0x0,989⟩,
  ⟨[12,10,10,9,7],0x1,0x0,990⟩,
  ⟨[12,10,10,9,8],0x1,0x0,991⟩,
  ⟨[12,10,10,9,9],0x1,0x0,992⟩,
  ⟨[12,10,10,10,7],0x1,0x0,993⟩,
  ⟨[12,10,10,10,8],0x1,0x0,994⟩,
  ⟨[12,11,8,8,8],0x1,0x0,997⟩,
  ⟨[12,11,9,8,8],0x1,0x0,998⟩,
  ⟨[12,11,9,9,7],0x1,0x0,999⟩]
def gateData121 : Array RowGate := #[
  ⟨[12,11,9,9,8],0x1,0x0,1000⟩,
  ⟨[12,11,9,9,9],0x1,0x0,1001⟩,
  ⟨[12,11,10,8,8],0x1,0x0,1002⟩,
  ⟨[12,11,10,9,7],0x1,0x0,1003⟩,
  ⟨[12,11,10,9,8],0x1,0x0,1004⟩,
  ⟨[12,11,10,10,7],0x1,0x0,1006⟩,
  ⟨[12,11,11,8,8],0x1,0x0,1010⟩,
  ⟨[12,11,11,9,7],0x1,0x0,1011⟩,
  ⟨[12,12,8,8,8],0x1,0x0,1024⟩,
  ⟨[12,12,9,8,8],0x1,0x0,1025⟩,
  ⟨[12,12,9,9,7],0x1,0x0,1026⟩,
  ⟨[12,12,9,9,8],0x1,0x0,1027⟩,
  ⟨[12,12,10,8,8],0x1,0x0,1029⟩,
  ⟨[12,12,10,9,7],0x1,0x0,1030⟩,
  ⟨[13,8,8,8,8],0x1,0x0,978⟩,
  ⟨[13,9,8,8,8],0x1,0x0,979⟩]
def gateData122 : Array RowGate := #[
  ⟨[13,9,9,8,8],0x1,0x0,980⟩,
  ⟨[13,9,9,9,7],0x1,0x0,981⟩,
  ⟨[13,9,9,9,8],0x1,0x0,982⟩,
  ⟨[13,9,9,9,9],0x1,0x0,983⟩,
  ⟨[13,10,8,8,8],0x1,0x0,984⟩,
  ⟨[13,10,9,8,8],0x1,0x0,985⟩,
  ⟨[13,10,9,9,7],0x1,0x0,986⟩,
  ⟨[13,10,9,9,8],0x1,0x0,987⟩,
  ⟨[13,10,10,8,8],0x1,0x0,989⟩,
  ⟨[13,10,10,9,7],0x1,0x0,990⟩,
  ⟨[13,11,8,8,8],0x1,0x0,997⟩,
  ⟨[13,11,9,8,8],0x1,0x0,998⟩,
  ⟨[13,11,9,9,7],0x1,0x0,999⟩,
  ⟨[13,12,8,8,8],0x1,0x0,1024⟩,
  ⟨[13,13,12,12,12],0x1,0x0,1119⟩,
  ⟨[13,13,13,12,11],0x1,0x0,1139⟩]
def gateData123 : Array RowGate := #[
  ⟨[13,13,13,13,10],0x1,0x0,1145⟩,
  ⟨[14,8,8,8,8],0x1,0x0,978⟩,
  ⟨[14,9,8,8,8],0x1,0x0,979⟩,
  ⟨[14,9,9,8,8],0x1,0x0,980⟩,
  ⟨[14,9,9,9,7],0x1,0x0,981⟩,
  ⟨[14,10,8,8,8],0x1,0x0,984⟩,
  ⟨[14,12,12,12,12],0x1,0x0,1071⟩,
  ⟨[14,13,12,12,11],0x1,0x0,1118⟩,
  ⟨[14,13,13,11,11],0x1,0x0,1133⟩,
  ⟨[14,13,13,12,10],0x1,0x0,1138⟩,
  ⟨[14,13,13,13,9],0x1,0x0,1144⟩,
  ⟨[14,14,12,11,11],0x1,0x0,1186⟩,
  ⟨[14,14,12,12,10],0x1,0x0,1191⟩,
  ⟨[14,14,13,11,10],0x1,0x0,1204⟩,
  ⟨[14,14,13,12,9],0x1,0x0,1208⟩,
  ⟨[14,14,13,13,8],0x1,0x0,1212⟩]
def gateData124 : Array RowGate := #[
  ⟨[14,14,14,10,10],0x1,0x0,1220⟩,
  ⟨[14,14,14,11,9],0x1,0x0,1224⟩,
  ⟨[14,14,14,12,8],0x1,0x0,1227⟩,
  ⟨[14,14,14,13,7],0x1,0x0,1230⟩,
  ⟨[14,14,14,14,6],0x1,0x0,1232⟩,
  ⟨[15,8,8,8,8],0x1,0x0,978⟩,
  ⟨[15,12,12,12,11],0x1,0x0,1070⟩,
  ⟨[15,13,12,11,11],0x1,0x0,1112⟩,
  ⟨[15,13,12,12,10],0x1,0x0,1117⟩,
  ⟨[15,13,13,11,10],0x1,0x0,1132⟩,
  ⟨[15,13,13,12,9],0x1,0x0,1137⟩,
  ⟨[15,13,13,13,8],0x1,0x0,1143⟩,
  ⟨[15,14,11,11,11],0x1,0x0,1172⟩,
  ⟨[15,14,12,11,10],0x1,0x0,1185⟩,
  ⟨[15,14,12,12,9],0x1,0x0,1190⟩,
  ⟨[15,14,13,10,10],0x1,0x0,1199⟩]
def gateData125 : Array RowGate := #[
  ⟨[15,14,13,11,9],0x1,0x0,1203⟩,
  ⟨[15,14,13,12,8],0x1,0x0,1207⟩,
  ⟨[15,14,13,13,7],0x1,0x0,1211⟩,
  ⟨[15,14,14,10,9],0x1,0x0,1219⟩,
  ⟨[15,14,14,11,8],0x1,0x0,1223⟩,
  ⟨[15,14,14,12,7],0x1,0x0,1226⟩,
  ⟨[15,14,14,13,6],0x1,0x0,1229⟩,
  ⟨[15,14,14,14,5],0x1,0x0,1231⟩,
  ⟨[15,15,11,11,10],0x1,0x0,1258⟩,
  ⟨[15,15,12,10,10],0x1,0x0,1266⟩,
  ⟨[15,15,12,11,9],0x1,0x0,1270⟩,
  ⟨[15,15,12,12,8],0x1,0x0,1273⟩,
  ⟨[15,15,13,10,9],0x1,0x0,1280⟩,
  ⟨[15,15,13,11,8],0x1,0x0,1283⟩,
  ⟨[15,15,13,12,7],0x1,0x0,1285⟩,
  ⟨[15,15,13,13,6],0x1,0x0,1287⟩]
def gateData126 : Array RowGate := #[
  ⟨[15,15,14,9,9],0x1,0x0,1291⟩,
  ⟨[15,15,14,10,8],0x1,0x0,1293⟩,
  ⟨[15,15,14,11,7],0x1,0x0,1295⟩,
  ⟨[15,15,14,12,6],0x1,0x0,1296⟩,
  ⟨[15,15,14,13,5],0x1,0x0,1297⟩,
  ⟨[15,15,15,9,8],0x1,0x0,1300⟩,
  ⟨[15,15,15,10,7],0x1,0x0,1301⟩,
  ⟨[15,15,15,11,6],0x1,0x0,1302⟩,
  ⟨[16,12,12,11,11],0x1,0x0,1064⟩,
  ⟨[16,12,12,12,10],0x1,0x0,1069⟩,
  ⟨[16,13,11,11,11],0x1,0x0,1098⟩,
  ⟨[16,13,12,11,10],0x1,0x0,1111⟩,
  ⟨[16,13,12,12,9],0x1,0x0,1116⟩,
  ⟨[16,13,13,10,10],0x1,0x0,1127⟩,
  ⟨[16,13,13,11,9],0x1,0x0,1131⟩,
  ⟨[16,13,13,12,8],0x1,0x0,1136⟩]
def gateData127 : Array RowGate := #[
  ⟨[16,13,13,13,7],0x1,0x0,1142⟩,
  ⟨[16,14,11,11,10],0x1,0x0,1171⟩,
  ⟨[16,14,12,10,10],0x1,0x0,1180⟩,
  ⟨[16,14,12,11,9],0x1,0x0,1184⟩,
  ⟨[16,14,12,12,8],0x1,0x0,1189⟩,
  ⟨[16,14,13,10,9],0x1,0x0,1198⟩,
  ⟨[16,14,13,11,8],0x1,0x0,1202⟩,
  ⟨[16,14,13,12,7],0x1,0x0,1206⟩,
  ⟨[16,14,13,13,6],0x1,0x0,1210⟩,
  ⟨[16,14,14,9,9],0x1,0x0,1216⟩,
  ⟨[16,14,14,10,8],0x1,0x0,1218⟩,
  ⟨[16,14,14,11,7],0x1,0x0,1222⟩,
  ⟨[16,14,14,12,6],0x1,0x0,1225⟩,
  ⟨[16,14,14,13,5],0x1,0x0,1228⟩,
  ⟨[16,15,11,10,10],0x1,0x0,1253⟩,
  ⟨[16,15,11,11,9],0x1,0x0,1257⟩]
def gateData128 : Array RowGate := #[
  ⟨[16,15,12,10,9],0x1,0x0,1265⟩,
  ⟨[16,15,12,11,8],0x1,0x0,1269⟩,
  ⟨[16,15,12,12,7],0x1,0x0,1272⟩,
  ⟨[16,15,13,9,9],0x1,0x0,1277⟩,
  ⟨[16,15,13,10,8],0x1,0x0,1279⟩,
  ⟨[16,15,13,11,7],0x1,0x0,1282⟩,
  ⟨[16,15,13,12,6],0x1,0x0,1284⟩,
  ⟨[16,15,13,13,5],0x1,0x0,1286⟩,
  ⟨[16,15,14,9,8],0x1,0x0,1290⟩,
  ⟨[16,15,14,10,7],0x1,0x0,1292⟩,
  ⟨[16,15,14,11,6],0x1,0x0,1294⟩,
  ⟨[16,15,15,8,8],0x1,0x0,1298⟩,
  ⟨[16,15,15,9,7],0x1,0x0,1299⟩,
  ⟨[16,16,10,10,10],0x1,0x0,1315⟩,
  ⟨[16,16,11,10,9],0x1,0x0,1322⟩,
  ⟨[16,16,11,11,8],0x1,0x0,1325⟩]
def gateData129 : Array RowGate := #[
  ⟨[16,16,12,9,9],0x1,0x0,1329⟩,
  ⟨[16,16,12,10,8],0x1,0x0,1331⟩,
  ⟨[16,16,12,11,7],0x1,0x0,1333⟩,
  ⟨[16,16,12,12,6],0x1,0x0,1334⟩,
  ⟨[16,16,13,9,8],0x1,0x0,1337⟩,
  ⟨[16,16,13,10,7],0x1,0x0,1338⟩,
  ⟨[16,16,13,11,6],0x1,0x0,1339⟩,
  ⟨[16,16,14,8,8],0x1,0x0,1340⟩,
  ⟨[16,16,14,9,7],0x1,0x0,1341⟩,
  ⟨[17,12,11,11,11],0x1,0x0,1050⟩,
  ⟨[17,12,12,11,10],0x1,0x0,1063⟩,
  ⟨[17,12,12,12,9],0x1,0x0,1068⟩,
  ⟨[17,13,11,11,10],0x1,0x0,1097⟩,
  ⟨[17,13,12,10,10],0x1,0x0,1106⟩,
  ⟨[17,13,12,11,9],0x1,0x0,1110⟩,
  ⟨[17,13,12,12,8],0x1,0x0,1115⟩]
def gateData130 : Array RowGate := #[
  ⟨[17,13,13,10,9],0x1,0x0,1126⟩,
  ⟨[17,13,13,11,8],0x1,0x0,1130⟩,
  ⟨[17,13,13,12,7],0x1,0x0,1135⟩,
  ⟨[17,13,13,13,6],0x1,0x0,1141⟩,
  ⟨[17,14,11,10,10],0x1,0x0,1166⟩,
  ⟨[17,14,11,11,9],0x1,0x0,1170⟩,
  ⟨[17,14,12,10,9],0x1,0x0,1179⟩,
  ⟨[17,14,12,11,8],0x1,0x0,1183⟩,
  ⟨[17,14,12,12,7],0x1,0x0,1188⟩,
  ⟨[17,14,13,9,9],0x1,0x0,1195⟩,
  ⟨[17,14,13,10,8],0x1,0x0,1197⟩,
  ⟨[17,14,13,11,7],0x1,0x0,1201⟩,
  ⟨[17,14,13,12,6],0x1,0x0,1205⟩,
  ⟨[17,14,13,13,5],0x1,0x0,1209⟩,
  ⟨[17,14,14,9,8],0x1,0x0,1215⟩,
  ⟨[17,14,14,10,7],0x1,0x0,1217⟩]
def gateData131 : Array RowGate := #[
  ⟨[17,14,14,11,6],0x1,0x0,1221⟩,
  ⟨[17,15,10,10,10],0x1,0x0,1245⟩,
  ⟨[17,15,11,10,9],0x1,0x0,1252⟩,
  ⟨[17,15,11,11,8],0x1,0x0,1256⟩,
  ⟨[17,15,12,9,9],0x1,0x0,1262⟩,
  ⟨[17,15,12,10,8],0x1,0x0,1264⟩,
  ⟨[17,15,12,11,7],0x1,0x0,1268⟩,
  ⟨[17,15,12,12,6],0x1,0x0,1271⟩,
  ⟨[17,15,13,9,8],0x1,0x0,1276⟩,
  ⟨[17,15,13,10,7],0x1,0x0,1278⟩,
  ⟨[17,15,13,11,6],0x1,0x0,1281⟩,
  ⟨[17,15,14,8,8],0x1,0x0,1288⟩,
  ⟨[17,15,14,9,7],0x1,0x0,1289⟩,
  ⟨[17,16,10,10,9],0x1,0x0,1314⟩,
  ⟨[17,16,11,9,9],0x1,0x0,1319⟩,
  ⟨[17,16,11,10,8],0x1,0x0,1321⟩]
def gateData132 : Array RowGate := #[
  ⟨[17,16,11,11,7],0x1,0x0,1324⟩,
  ⟨[17,16,12,9,8],0x1,0x0,1328⟩,
  ⟨[17,16,12,10,7],0x1,0x0,1330⟩,
  ⟨[17,16,12,11,6],0x1,0x0,1332⟩,
  ⟨[17,16,13,8,8],0x1,0x0,1335⟩,
  ⟨[17,16,13,9,7],0x1,0x0,1336⟩,
  ⟨[17,17,10,9,9],0x1,0x0,1352⟩,
  ⟨[17,17,10,10,8],0x1,0x0,1354⟩,
  ⟨[17,17,11,9,8],0x1,0x0,1357⟩,
  ⟨[17,17,11,10,7],0x1,0x0,1358⟩,
  ⟨[17,17,11,11,6],0x1,0x0,1359⟩,
  ⟨[17,17,12,8,8],0x1,0x0,1360⟩,
  ⟨[17,17,12,9,7],0x1,0x0,1361⟩,
  ⟨[18,11,11,11,11],0x1,0x0,1023⟩,
  ⟨[18,12,11,11,10],0x1,0x0,1049⟩,
  ⟨[18,12,12,10,10],0x1,0x0,1058⟩]
def gateData133 : Array RowGate := #[
  ⟨[18,12,12,11,9],0x1,0x0,1062⟩,
  ⟨[18,12,12,12,8],0x1,0x0,1067⟩,
  ⟨[18,13,11,10,10],0x1,0x0,1092⟩,
  ⟨[18,13,11,11,9],0x1,0x0,1096⟩,
  ⟨[18,13,12,10,9],0x1,0x0,1105⟩,
  ⟨[18,13,12,11,8],0x1,0x0,1109⟩,
  ⟨[18,13,12,12,7],0x1,0x0,1114⟩,
  ⟨[18,13,13,9,9],0x1,0x0,1123⟩,
  ⟨[18,13,13,10,8],0x1,0x0,1125⟩,
  ⟨[18,13,13,11,7],0x1,0x0,1129⟩,
  ⟨[18,13,13,12,6],0x1,0x0,1134⟩,
  ⟨[18,13,13,13,5],0x1,0x0,1140⟩,
  ⟨[18,14,10,10,10],0x1,0x0,1158⟩,
  ⟨[18,14,11,10,9],0x1,0x0,1165⟩,
  ⟨[18,14,11,11,8],0x1,0x0,1169⟩,
  ⟨[18,14,12,9,9],0x1,0x0,1176⟩]
def gateData134 : Array RowGate := #[
  ⟨[18,14,12,10,8],0x1,0x0,1178⟩,
  ⟨[18,14,12,11,7],0x1,0x0,1182⟩,
  ⟨[18,14,12,12,6],0x1,0x0,1187⟩,
  ⟨[18,14,13,9,8],0x1,0x0,1194⟩,
  ⟨[18,14,13,10,7],0x1,0x0,1196⟩,
  ⟨[18,14,13,11,6],0x1,0x0,1200⟩,
  ⟨[18,14,14,8,8],0x1,0x0,1213⟩,
  ⟨[18,14,14,9,7],0x1,0x0,1214⟩,
  ⟨[18,15,10,10,9],0x1,0x0,1244⟩,
  ⟨[18,15,11,9,9],0x1,0x0,1249⟩,
  ⟨[18,15,11,10,8],0x1,0x0,1251⟩,
  ⟨[18,15,11,11,7],0x1,0x0,1255⟩,
  ⟨[18,15,12,9,8],0x1,0x0,1261⟩,
  ⟨[18,15,12,10,7],0x1,0x0,1263⟩,
  ⟨[18,15,12,11,6],0x1,0x0,1267⟩,
  ⟨[18,15,13,8,8],0x1,0x0,1274⟩]
def gateData135 : Array RowGate := #[
  ⟨[18,15,13,9,7],0x1,0x0,1275⟩,
  ⟨[18,16,10,9,9],0x1,0x0,1311⟩,
  ⟨[18,16,10,10,8],0x1,0x0,1313⟩,
  ⟨[18,16,11,9,8],0x1,0x0,1318⟩,
  ⟨[18,16,11,10,7],0x1,0x0,1320⟩,
  ⟨[18,16,11,11,6],0x1,0x0,1323⟩,
  ⟨[18,16,12,8,8],0x1,0x0,1326⟩,
  ⟨[18,16,12,9,7],0x1,0x0,1327⟩,
  ⟨[18,17,9,9,9],0x1,0x0,1348⟩,
  ⟨[18,17,10,9,8],0x1,0x0,1351⟩,
  ⟨[18,17,10,10,7],0x1,0x0,1353⟩,
  ⟨[18,17,11,8,8],0x1,0x0,1355⟩,
  ⟨[18,17,11,9,7],0x1,0x0,1356⟩,
  ⟨[18,18,9,9,8],0x1,0x0,1372⟩,
  ⟨[18,18,10,8,8],0x1,0x0,1373⟩,
  ⟨[18,18,10,9,7],0x1,0x0,1374⟩]
def gateData136 : Array RowGate := #[
  ⟨[19,11,11,11,10],0x1,0x0,1022⟩,
  ⟨[19,12,11,10,10],0x1,0x0,1044⟩,
  ⟨[19,12,11,11,9],0x1,0x0,1048⟩,
  ⟨[19,12,12,10,9],0x1,0x0,1057⟩,
  ⟨[19,12,12,11,8],0x1,0x0,1061⟩,
  ⟨[19,12,12,12,7],0x1,0x0,1066⟩,
  ⟨[19,13,10,10,10],0x1,0x0,1084⟩,
  ⟨[19,13,11,10,9],0x1,0x0,1091⟩,
  ⟨[19,13,11,11,8],0x1,0x0,1095⟩,
  ⟨[19,13,12,9,9],0x1,0x0,1102⟩,
  ⟨[19,13,12,10,8],0x1,0x0,1104⟩,
  ⟨[19,13,12,11,7],0x1,0x0,1108⟩,
  ⟨[19,13,12,12,6],0x1,0x0,1113⟩,
  ⟨[19,13,13,9,8],0x1,0x0,1122⟩,
  ⟨[19,13,13,10,7],0x1,0x0,1124⟩,
  ⟨[19,13,13,11,6],0x1,0x0,1128⟩]
def gateData137 : Array RowGate := #[
  ⟨[19,14,10,10,9],0x1,0x0,1157⟩,
  ⟨[19,14,11,9,9],0x1,0x0,1162⟩,
  ⟨[19,14,11,10,8],0x1,0x0,1164⟩,
  ⟨[19,14,11,11,7],0x1,0x0,1168⟩,
  ⟨[19,14,12,9,8],0x1,0x0,1175⟩,
  ⟨[19,14,12,10,7],0x1,0x0,1177⟩,
  ⟨[19,14,12,11,6],0x1,0x0,1181⟩,
  ⟨[19,14,13,8,8],0x1,0x0,1192⟩,
  ⟨[19,14,13,9,7],0x1,0x0,1193⟩,
  ⟨[19,15,10,9,9],0x1,0x0,1241⟩,
  ⟨[19,15,10,10,8],0x1,0x0,1243⟩,
  ⟨[19,15,11,9,8],0x1,0x0,1248⟩,
  ⟨[19,15,11,10,7],0x1,0x0,1250⟩,
  ⟨[19,15,11,11,6],0x1,0x0,1254⟩,
  ⟨[19,15,12,8,8],0x1,0x0,1259⟩,
  ⟨[19,15,12,9,7],0x1,0x0,1260⟩]
def gateData138 : Array RowGate := #[
  ⟨[19,16,9,9,9],0x1,0x0,1307⟩,
  ⟨[19,16,10,9,8],0x1,0x0,1310⟩,
  ⟨[19,16,10,10,7],0x1,0x0,1312⟩,
  ⟨[19,16,11,8,8],0x1,0x0,1316⟩,
  ⟨[19,16,11,9,7],0x1,0x0,1317⟩,
  ⟨[19,17,9,9,8],0x1,0x0,1347⟩,
  ⟨[19,17,10,8,8],0x1,0x0,1349⟩,
  ⟨[19,17,10,9,7],0x1,0x0,1350⟩,
  ⟨[19,18,9,8,8],0x1,0x0,1370⟩,
  ⟨[19,18,9,9,7],0x1,0x0,1371⟩,
  ⟨[19,19,8,8,8],0x1,0x0,1389⟩,
  ⟨[20,11,11,10,10],0x1,0x0,1017⟩,
  ⟨[20,11,11,11,9],0x1,0x0,1021⟩,
  ⟨[20,12,10,10,10],0x1,0x0,1036⟩,
  ⟨[20,12,11,10,9],0x1,0x0,1043⟩,
  ⟨[20,12,11,11,8],0x1,0x0,1047⟩]
def gateData139 : Array RowGate := #[
  ⟨[20,12,12,9,9],0x1,0x0,1054⟩,
  ⟨[20,12,12,10,8],0x1,0x0,1056⟩,
  ⟨[20,12,12,11,7],0x1,0x0,1060⟩,
  ⟨[20,12,12,12,6],0x1,0x0,1065⟩,
  ⟨[20,13,10,10,9],0x1,0x0,1083⟩,
  ⟨[20,13,11,9,9],0x1,0x0,1088⟩,
  ⟨[20,13,11,10,8],0x1,0x0,1090⟩,
  ⟨[20,13,11,11,7],0x1,0x0,1094⟩,
  ⟨[20,13,12,9,8],0x1,0x0,1101⟩,
  ⟨[20,13,12,10,7],0x1,0x0,1103⟩,
  ⟨[20,13,12,11,6],0x1,0x0,1107⟩,
  ⟨[20,13,13,8,8],0x1,0x0,1120⟩,
  ⟨[20,13,13,9,7],0x1,0x0,1121⟩,
  ⟨[20,14,10,9,9],0x1,0x0,1154⟩,
  ⟨[20,14,10,10,8],0x1,0x0,1156⟩,
  ⟨[20,14,11,9,8],0x1,0x0,1161⟩]
def gateData140 : Array RowGate := #[
  ⟨[20,14,11,10,7],0x1,0x0,1163⟩,
  ⟨[20,14,11,11,6],0x1,0x0,1167⟩,
  ⟨[20,14,12,8,8],0x1,0x0,1173⟩,
  ⟨[20,14,12,9,7],0x1,0x0,1174⟩,
  ⟨[20,15,9,9,9],0x1,0x0,1237⟩,
  ⟨[20,15,10,9,8],0x1,0x0,1240⟩,
  ⟨[20,15,10,10,7],0x1,0x0,1242⟩,
  ⟨[20,15,11,8,8],0x1,0x0,1246⟩,
  ⟨[20,15,11,9,7],0x1,0x0,1247⟩,
  ⟨[20,16,9,9,8],0x1,0x0,1306⟩,
  ⟨[20,16,10,8,8],0x1,0x0,1308⟩,
  ⟨[20,16,10,9,7],0x1,0x0,1309⟩,
  ⟨[20,17,9,8,8],0x1,0x0,1345⟩,
  ⟨[20,17,9,9,7],0x1,0x0,1346⟩,
  ⟨[20,18,8,8,8],0x1,0x0,1369⟩,
  ⟨[21,11,10,10,10],0x1,0x0,1009⟩]
def gateData141 : Array RowGate := #[
  ⟨[21,11,11,10,9],0x1,0x0,1016⟩,
  ⟨[21,11,11,11,8],0x1,0x0,1020⟩,
  ⟨[21,12,10,10,9],0x1,0x0,1035⟩,
  ⟨[21,12,11,9,9],0x1,0x0,1040⟩,
  ⟨[21,12,11,10,8],0x1,0x0,1042⟩,
  ⟨[21,12,11,11,7],0x1,0x0,1046⟩,
  ⟨[21,12,12,9,8],0x1,0x0,1053⟩,
  ⟨[21,12,12,10,7],0x1,0x0,1055⟩,
  ⟨[21,12,12,11,6],0x1,0x0,1059⟩,
  ⟨[21,13,10,9,9],0x1,0x0,1080⟩,
  ⟨[21,13,10,10,8],0x1,0x0,1082⟩,
  ⟨[21,13,11,9,8],0x1,0x0,1087⟩,
  ⟨[21,13,11,10,7],0x1,0x0,1089⟩,
  ⟨[21,13,11,11,6],0x1,0x0,1093⟩,
  ⟨[21,13,12,8,8],0x1,0x0,1099⟩,
  ⟨[21,13,12,9,7],0x1,0x0,1100⟩]
def gateData142 : Array RowGate := #[
  ⟨[21,14,9,9,9],0x1,0x0,1150⟩,
  ⟨[21,14,10,9,8],0x1,0x0,1153⟩,
  ⟨[21,14,10,10,7],0x1,0x0,1155⟩,
  ⟨[21,14,11,8,8],0x1,0x0,1159⟩,
  ⟨[21,14,11,9,7],0x1,0x0,1160⟩,
  ⟨[21,15,9,9,8],0x1,0x0,1236⟩,
  ⟨[21,15,10,8,8],0x1,0x0,1238⟩,
  ⟨[21,15,10,9,7],0x1,0x0,1239⟩,
  ⟨[21,16,9,8,8],0x1,0x0,1304⟩,
  ⟨[21,16,9,9,7],0x1,0x0,1305⟩,
  ⟨[21,17,8,8,8],0x1,0x0,1344⟩,
  ⟨[22,10,10,10,10],0x1,0x0,996⟩,
  ⟨[22,11,10,10,9],0x1,0x0,1008⟩,
  ⟨[22,11,11,9,9],0x1,0x0,1013⟩,
  ⟨[22,11,11,10,8],0x1,0x0,1015⟩,
  ⟨[22,11,11,11,7],0x1,0x0,1019⟩]
def gateData143 : Array RowGate := #[
  ⟨[22,12,10,9,9],0x1,0x0,1032⟩,
  ⟨[22,12,10,10,8],0x1,0x0,1034⟩,
  ⟨[22,12,11,9,8],0x1,0x0,1039⟩,
  ⟨[22,12,11,10,7],0x1,0x0,1041⟩,
  ⟨[22,12,11,11,6],0x1,0x0,1045⟩,
  ⟨[22,12,12,8,8],0x1,0x0,1051⟩,
  ⟨[22,12,12,9,7],0x1,0x0,1052⟩,
  ⟨[22,13,9,9,9],0x1,0x0,1076⟩,
  ⟨[22,13,10,9,8],0x1,0x0,1079⟩,
  ⟨[22,13,10,10,7],0x1,0x0,1081⟩,
  ⟨[22,13,11,8,8],0x1,0x0,1085⟩,
  ⟨[22,13,11,9,7],0x1,0x0,1086⟩,
  ⟨[22,14,9,9,8],0x1,0x0,1149⟩,
  ⟨[22,14,10,8,8],0x1,0x0,1151⟩,
  ⟨[22,14,10,9,7],0x1,0x0,1152⟩,
  ⟨[22,15,9,8,8],0x1,0x0,1234⟩]
def gateData144 : Array RowGate := #[
  ⟨[22,15,9,9,7],0x1,0x0,1235⟩,
  ⟨[22,16,8,8,8],0x1,0x0,1303⟩,
  ⟨[23,10,10,10,9],0x1,0x0,995⟩,
  ⟨[23,11,10,9,9],0x1,0x0,1005⟩,
  ⟨[23,11,10,10,8],0x1,0x0,1007⟩,
  ⟨[23,11,11,9,8],0x1,0x0,1012⟩,
  ⟨[23,11,11,10,7],0x1,0x0,1014⟩,
  ⟨[23,11,11,11,6],0x1,0x0,1018⟩,
  ⟨[23,12,9,9,9],0x1,0x0,1028⟩,
  ⟨[23,12,10,9,8],0x1,0x0,1031⟩,
  ⟨[23,12,10,10,7],0x1,0x0,1033⟩,
  ⟨[23,12,11,8,8],0x1,0x0,1037⟩,
  ⟨[23,12,11,9,7],0x1,0x0,1038⟩,
  ⟨[23,13,9,9,8],0x1,0x0,1075⟩,
  ⟨[23,13,10,8,8],0x1,0x0,1077⟩,
  ⟨[23,13,10,9,7],0x1,0x0,1078⟩]
def gateData145 : Array RowGate := #[
  ⟨[23,14,9,8,8],0x1,0x0,1147⟩,
  ⟨[23,14,9,9,7],0x1,0x0,1148⟩,
  ⟨[23,15,8,8,8],0x1,0x0,1233⟩,
  ⟨[24,10,10,9,9],0x1,0x0,992⟩,
  ⟨[24,10,10,10,8],0x1,0x0,994⟩,
  ⟨[24,11,9,9,9],0x1,0x0,1001⟩,
  ⟨[24,11,10,9,8],0x1,0x0,1004⟩,
  ⟨[24,11,10,10,7],0x1,0x0,1006⟩,
  ⟨[24,11,11,8,8],0x1,0x0,1010⟩,
  ⟨[24,11,11,9,7],0x1,0x0,1011⟩,
  ⟨[24,12,9,9,8],0x1,0x0,1027⟩,
  ⟨[24,12,10,8,8],0x1,0x0,1029⟩,
  ⟨[24,12,10,9,7],0x1,0x0,1030⟩,
  ⟨[24,13,9,8,8],0x1,0x0,1073⟩,
  ⟨[24,13,9,9,7],0x1,0x0,1074⟩,
  ⟨[24,14,8,8,8],0x1,0x0,1146⟩]
def gateData146 : Array RowGate := #[
  ⟨[25,10,9,9,9],0x1,0x0,988⟩,
  ⟨[25,10,10,9,8],0x1,0x0,991⟩,
  ⟨[25,10,10,10,7],0x1,0x0,993⟩,
  ⟨[25,11,9,9,8],0x1,0x0,1000⟩,
  ⟨[25,11,10,8,8],0x1,0x0,1002⟩,
  ⟨[25,11,10,9,7],0x1,0x0,1003⟩,
  ⟨[25,12,9,8,8],0x1,0x0,1025⟩,
  ⟨[25,12,9,9,7],0x1,0x0,1026⟩,
  ⟨[25,13,8,8,8],0x1,0x0,1072⟩,
  ⟨[26,9,9,9,9],0x1,0x0,983⟩,
  ⟨[26,10,9,9,8],0x1,0x0,987⟩,
  ⟨[26,10,10,8,8],0x1,0x0,989⟩,
  ⟨[26,10,10,9,7],0x1,0x0,990⟩,
  ⟨[26,11,9,8,8],0x1,0x0,998⟩,
  ⟨[26,11,9,9,7],0x1,0x0,999⟩,
  ⟨[26,12,8,8,8],0x1,0x0,1024⟩]
def gateData147 : Array RowGate := #[
  ⟨[27,9,9,9,8],0x1,0x0,982⟩,
  ⟨[27,10,9,8,8],0x1,0x0,985⟩,
  ⟨[27,10,9,9,7],0x1,0x0,986⟩,
  ⟨[27,11,8,8,8],0x1,0x0,997⟩,
  ⟨[28,9,9,8,8],0x1,0x0,980⟩,
  ⟨[28,9,9,9,7],0x1,0x0,981⟩,
  ⟨[28,10,8,8,8],0x1,0x0,984⟩,
  ⟨[29,9,8,8,8],0x1,0x0,979⟩,
  ⟨[30,8,8,8,8],0x1,0x0,978⟩,
  ⟨[8,8,8,8,8,8],0x1,0x0,1851⟩,
  ⟨[9,8,8,8,8,8],0x1,0x0,1851⟩,
  ⟨[9,9,8,8,8,8],0x1,0x0,1852⟩,
  ⟨[9,9,9,8,8,8],0x1,0x0,1853⟩,
  ⟨[9,9,9,9,8,8],0x1,0x0,1854⟩,
  ⟨[9,9,9,9,9,7],0x1,0x0,1855⟩,
  ⟨[9,9,9,9,9,8],0x1,0x0,1856⟩]
def gateData148 : Array RowGate := #[
  ⟨[10,8,8,8,8,8],0x1,0x0,1851⟩,
  ⟨[10,9,8,8,8,8],0x1,0x0,1852⟩,
  ⟨[10,9,9,8,8,8],0x1,0x0,1853⟩,
  ⟨[10,10,8,8,8,8],0x1,0x0,1858⟩,
  ⟨[11,8,8,8,8,8],0x1,0x0,1851⟩,
  ⟨[11,11,10,10,10,10],0x1,0x0,1895⟩,
  ⟨[11,11,11,10,10,9],0x1,0x0,1907⟩,
  ⟨[11,11,11,11,9,9],0x1,0x0,1911⟩,
  ⟨[11,11,11,11,10,8],0x1,0x0,1913⟩,
  ⟨[11,11,11,11,11,7],0x1,0x0,1915⟩,
  ⟨[12,10,10,10,10,10],0x1,0x0,1876⟩,
  ⟨[12,11,10,10,10,9],0x1,0x0,1894⟩,
  ⟨[12,11,11,10,9,9],0x1,0x0,1904⟩,
  ⟨[12,11,11,10,10,8],0x1,0x0,1906⟩,
  ⟨[12,11,11,11,9,8],0x1,0x0,1910⟩,
  ⟨[12,11,11,11,10,7],0x1,0x0,1912⟩]
def gateData149 : Array RowGate := #[
  ⟨[12,11,11,11,11,6],0x1,0x0,1914⟩,
  ⟨[12,12,10,10,9,9],0x1,0x0,1930⟩,
  ⟨[12,12,10,10,10,8],0x1,0x0,1932⟩,
  ⟨[12,12,11,9,9,9],0x1,0x0,1937⟩,
  ⟨[12,12,11,10,9,8],0x1,0x0,1940⟩,
  ⟨[12,12,11,10,10,7],0x1,0x0,1941⟩,
  ⟨[12,12,11,11,8,8],0x1,0x0,1942⟩,
  ⟨[12,12,11,11,9,7],0x1,0x0,1943⟩,
  ⟨[12,12,12,9,9,8],0x1,0x0,1947⟩,
  ⟨[12,12,12,10,8,8],0x1,0x0,1948⟩,
  ⟨[12,12,12,10,9,7],0x1,0x0,1949⟩,
  ⟨[13,10,10,10,10,9],0x1,0x0,1875⟩,
  ⟨[13,11,10,10,9,9],0x1,0x0,1891⟩,
  ⟨[13,11,10,10,10,8],0x1,0x0,1893⟩,
  ⟨[13,11,11,9,9,9],0x1,0x0,1900⟩,
  ⟨[13,11,11,10,9,8],0x1,0x0,1903⟩]
def gateData150 : Array RowGate := #[
  ⟨[13,11,11,10,10,7],0x1,0x0,1905⟩,
  ⟨[13,11,11,11,8,8],0x1,0x0,1908⟩,
  ⟨[13,11,11,11,9,7],0x1,0x0,1909⟩,
  ⟨[13,12,10,9,9,9],0x1,0x0,1926⟩,
  ⟨[13,12,10,10,9,8],0x1,0x0,1929⟩,
  ⟨[13,12,10,10,10,7],0x1,0x0,1931⟩,
  ⟨[13,12,11,9,9,8],0x1,0x0,1936⟩,
  ⟨[13,12,11,10,8,8],0x1,0x0,1938⟩,
  ⟨[13,12,11,10,9,7],0x1,0x0,1939⟩,
  ⟨[13,12,12,9,8,8],0x1,0x0,1945⟩,
  ⟨[13,12,12,9,9,7],0x1,0x0,1946⟩,
  ⟨[13,13,9,9,9,9],0x1,0x0,1955⟩,
  ⟨[13,13,10,9,9,8],0x1,0x0,1959⟩,
  ⟨[13,13,10,10,8,8],0x1,0x0,1960⟩,
  ⟨[13,13,10,10,9,7],0x1,0x0,1961⟩,
  ⟨[13,13,11,9,8,8],0x1,0x0,1963⟩]
def gateData151 : Array RowGate := #[
  ⟨[13,13,11,9,9,7],0x1,0x0,1964⟩,
  ⟨[13,13,12,8,8,8],0x1,0x0,1965⟩,
  ⟨[14,10,10,10,9,9],0x1,0x0,1872⟩,
  ⟨[14,10,10,10,10,8],0x1,0x0,1874⟩,
  ⟨[14,11,10,9,9,9],0x1,0x0,1887⟩,
  ⟨[14,11,10,10,9,8],0x1,0x0,1890⟩,
  ⟨[14,11,10,10,10,7],0x1,0x0,1892⟩,
  ⟨[14,11,11,9,9,8],0x1,0x0,1899⟩,
  ⟨[14,11,11,10,8,8],0x1,0x0,1901⟩,
  ⟨[14,11,11,10,9,7],0x1,0x0,1902⟩,
  ⟨[14,12,9,9,9,9],0x1,0x0,1921⟩,
  ⟨[14,12,10,9,9,8],0x1,0x0,1925⟩,
  ⟨[14,12,10,10,8,8],0x1,0x0,1927⟩,
  ⟨[14,12,10,10,9,7],0x1,0x0,1928⟩,
  ⟨[14,12,11,9,8,8],0x1,0x0,1934⟩,
  ⟨[14,12,11,9,9,7],0x1,0x0,1935⟩]
def gateData152 : Array RowGate := #[
  ⟨[14,12,12,8,8,8],0x1,0x0,1944⟩,
  ⟨[14,13,9,9,9,8],0x1,0x0,1954⟩,
  ⟨[14,13,10,9,8,8],0x1,0x0,1957⟩,
  ⟨[14,13,10,9,9,7],0x1,0x0,1958⟩,
  ⟨[14,13,11,8,8,8],0x1,0x0,1962⟩,
  ⟨[14,14,9,9,8,8],0x1,0x0,1971⟩,
  ⟨[14,14,9,9,9,7],0x1,0x0,1972⟩,
  ⟨[14,14,10,8,8,8],0x1,0x0,1973⟩,
  ⟨[15,10,10,9,9,9],0x1,0x0,1868⟩,
  ⟨[15,10,10,10,9,8],0x1,0x0,1871⟩,
  ⟨[15,10,10,10,10,7],0x1,0x0,1873⟩,
  ⟨[15,11,9,9,9,9],0x1,0x0,1882⟩,
  ⟨[15,11,10,9,9,8],0x1,0x0,1886⟩,
  ⟨[15,11,10,10,8,8],0x1,0x0,1888⟩,
  ⟨[15,11,10,10,9,7],0x1,0x0,1889⟩,
  ⟨[15,11,11,9,8,8],0x1,0x0,1897⟩]
def gateData153 : Array RowGate := #[
  ⟨[15,11,11,9,9,7],0x1,0x0,1898⟩,
  ⟨[15,12,9,9,9,8],0x1,0x0,1920⟩,
  ⟨[15,12,10,9,8,8],0x1,0x0,1923⟩,
  ⟨[15,12,10,9,9,7],0x1,0x0,1924⟩,
  ⟨[15,12,11,8,8,8],0x1,0x0,1933⟩,
  ⟨[15,13,9,9,8,8],0x1,0x0,1952⟩,
  ⟨[15,13,9,9,9,7],0x1,0x0,1953⟩,
  ⟨[15,13,10,8,8,8],0x1,0x0,1956⟩,
  ⟨[15,14,9,8,8,8],0x1,0x0,1970⟩,
  ⟨[15,15,8,8,8,8],0x1,0x0,1989⟩,
  ⟨[16,10,9,9,9,9],0x1,0x0,1863⟩,
  ⟨[16,10,10,9,9,8],0x1,0x0,1867⟩,
  ⟨[16,10,10,10,8,8],0x1,0x0,1869⟩,
  ⟨[16,10,10,10,9,7],0x1,0x0,1870⟩,
  ⟨[16,11,9,9,9,8],0x1,0x0,1881⟩,
  ⟨[16,11,10,9,8,8],0x1,0x0,1884⟩]
def gateData154 : Array RowGate := #[
  ⟨[16,11,10,9,9,7],0x1,0x0,1885⟩,
  ⟨[16,11,11,8,8,8],0x1,0x0,1896⟩,
  ⟨[16,12,9,9,8,8],0x1,0x0,1918⟩,
  ⟨[16,12,9,9,9,7],0x1,0x0,1919⟩,
  ⟨[16,12,10,8,8,8],0x1,0x0,1922⟩,
  ⟨[16,13,9,8,8,8],0x1,0x0,1951⟩,
  ⟨[16,14,8,8,8,8],0x1,0x0,1969⟩,
  ⟨[17,9,9,9,9,9],0x1,0x0,1857⟩,
  ⟨[17,10,9,9,9,8],0x1,0x0,1862⟩,
  ⟨[17,10,10,9,8,8],0x1,0x0,1865⟩,
  ⟨[17,10,10,9,9,7],0x1,0x0,1866⟩,
  ⟨[17,11,9,9,8,8],0x1,0x0,1879⟩,
  ⟨[17,11,9,9,9,7],0x1,0x0,1880⟩,
  ⟨[17,11,10,8,8,8],0x1,0x0,1883⟩,
  ⟨[17,12,9,8,8,8],0x1,0x0,1917⟩,
  ⟨[17,13,8,8,8,8],0x1,0x0,1950⟩]
def gateData155 : Array RowGate := #[
  ⟨[18,9,9,9,9,8],0x1,0x0,1856⟩,
  ⟨[18,10,9,9,8,8],0x1,0x0,1860⟩,
  ⟨[18,10,9,9,9,7],0x1,0x0,1861⟩,
  ⟨[18,10,10,8,8,8],0x1,0x0,1864⟩,
  ⟨[18,11,9,8,8,8],0x1,0x0,1878⟩,
  ⟨[18,12,8,8,8,8],0x1,0x0,1916⟩,
  ⟨[19,9,9,9,8,8],0x1,0x0,1854⟩,
  ⟨[19,9,9,9,9,7],0x1,0x0,1855⟩,
  ⟨[19,10,9,8,8,8],0x1,0x0,1859⟩,
  ⟨[19,11,8,8,8,8],0x1,0x0,1877⟩,
  ⟨[20,9,9,8,8,8],0x1,0x0,1853⟩,
  ⟨[20,10,8,8,8,8],0x1,0x0,1858⟩,
  ⟨[21,9,8,8,8,8],0x1,0x0,1852⟩,
  ⟨[22,8,8,8,8,8],0x1,0x0,1851⟩,
  ⟨[9,9,9,9,9,9,8],0x1,0x0,2367⟩,
  ⟨[10,9,9,9,9,8,8],0x1,0x0,2365⟩]
def gateData156 : Array RowGate := #[
  ⟨[10,9,9,9,9,9,7],0x1,0x0,2366⟩,
  ⟨[10,10,9,9,8,8,8],0x1,0x0,2370⟩,
  ⟨[10,10,10,8,8,8,8],0x1,0x0,2371⟩,
  ⟨[11,9,9,9,8,8,8],0x1,0x0,2364⟩,
  ⟨[11,10,9,8,8,8,8],0x1,0x0,2369⟩,
  ⟨[11,11,8,8,8,8,8],0x1,0x0,2372⟩,
  ⟨[12,9,9,8,8,8,8],0x1,0x0,2363⟩,
  ⟨[12,10,8,8,8,8,8],0x1,0x0,2368⟩,
  ⟨[13,9,8,8,8,8,8],0x1,0x0,2362⟩,
  ⟨[14,8,8,8,8,8,8],0x1,0x0,2361⟩]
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
  | _ => default
def gateCount : ℕ := 2506
def rootIDs : List ℕ := [277,932,922,912,901,890,878,866,853,840,276,1687,1653,1615,1572,1529,1491,962,1608,1565,1522,1484,955,1515,1477,1448,948,1440,940,931,921,911,900,889,877,865,852,839,826,275,2139,2093,2055,1806,2045,2020,1791,1773,1751,1726,1697,1663,1625,1582,1539,972,2007,1768,1746,1721,1692,1658,1620,1577,1534,967,1716,1686,1652,1614,1571,1528,1490,961,1646,1607,1564,1521,1483,954,1558,1514,1476,1447,947,1469,1439,939,1413,930,920,910,899,888,876,864,851,838,825,274,2384,2311,2292,2269,2241,2205,2165,2122,1837,2264,2234,2198,2158,2115,1830,2191,2149,2106,2070,1821,2096,2058,1809,2023,1794,1776,1754,1729,1700,1666,1628,1585,975,2227,2188,2146,2103,2067,1818,2138,2092,2054,1805,2044,2019,1790,1772,1750,1725,1696,1662,1624,1581,1538,971,2083,2040,2015,1786,2006,1767,1745,1720,1691,1657,1619,1576,1533,966,1988,1741,1715,1685,1651,1613,1570,1527,1489,960,1680,1645,1606,1563,1520,1482,953,1601,1557,1513,1475,1446,946,1507,1468,1438,938,1432,1412,929,919,909,898,887,875,863,850,837,824,813,273,2496,2487,2482,2476,2467,2454,2438,2357,2474,2464,2451,2435,2354,2448,2431,2416,2350,2410,2343,2334,2321,2304,2281,2253,2217,1849,2461,2446,2429,2414,2348,2425,2408,2341,2394,2332,2319,2302,2279,2251,2215,2175,1847,2402,2391,2329,2316,2299,2276,2248,2212,2172,1844,2294,2271,2243,2207,2167,2124,1839,2236,2200,2160,2117,1832,2151,2108,2072,1823,2060,1811,1796,1778,1756,1731,1702,1668,1630,1587,977,2442,2422,2405,2338,2400,2389,2327,2314,2297,2274,2246,2210,2170,1842,2383,2310,2291,2268,2240,2204,2164,2121,1836,2263,2233,2197,2157,2114,1829,2190,2148,2105,2069,1820,2095,2057,1808,2022,1793,1775,1753,1728,1699,1665,1627,1584,974,2377,2287,2261,2231,2195,2155,2112,1827,2226,2187,2145,2102,2066,1817,2137,2091,2053,1804,2043,2018,1789,1771,1749,1724,1695,1661,1623,1580,1537,970,2181,2134,2088,2050,1801,2082,2039,2014,1785,2005,1766,1744,1719,1690,1656,1618,1575,1532,965,2032,2002,1763,1987,1740,1714,1684,1650,1612,1569,1526,1488,959,1710,1679,1644,1605,1562,1519,1481,952,1640,1600,1556,1512,1474,1445,945,1551,1506,1467,1437,937,1462,1431,1411,928,1405,918,908,897,886,874,862,849,836,823,812,272,2505,2504,2503,2501,2493,2502,2500,2492,2498,2491,2489,2485,2479,2470,2457,2360,2499,2497,2490,2488,2484,2478,2469,2456,2359,2483,2477,2468,2455,2439,2358,2465,2452,2436,2355,2432,2417,2351,2344,2335,2322,2305,2282,2254,2218,1850,2495,2486,2481,2475,2466,2453,2437,2356,2473,2463,2450,2434,2353,2447,2430,2415,2349,2409,2342,2333,2320,2303,2280,2252,2216,1848,2460,2445,2428,2413,2347,2424,2407,2340,2393,2331,2318,2301,2278,2250,2214,2174,1846,2401,2390,2328,2315,2298,2275,2247,2211,2171,1843,2293,2270,2242,2206,2166,2123,1838,2235,2199,2159,2116,1831,2150,2107,2071,1822,2059,1810,1795,1777,1755,1730,1701,1667,1629,1586,976,2494,2480,2472,2462,2449,2433,2352,2459,2444,2427,2412,2346,2423,2406,2339,2392,2330,2317,2300,2277,2249,2213,2173,1845,2441,2421,2404,2337,2399,2388,2326,2313,2296,2273,2245,2209,2169,1841,2382,2309,2290,2267,2239,2203,2163,2120,1835,2262,2232,2196,2156,2113,1828,2189,2147,2104,2068,1819,2094,2056,1807,2021,1792,1774,1752,1727,1698,1664,1626,1583,973,2419,2397,2386,2324,2381,2308,2289,2266,2238,2202,2162,2119,1834,2376,2286,2260,2230,2194,2154,2111,1826,2225,2186,2144,2101,2065,1816,2136,2090,2052,1803,2042,2017,1788,1770,1748,1723,1694,1660,1622,1579,1536,969,2257,2223,2184,2142,2099,2063,1814,2180,2133,2087,2049,1800,2081,2038,2013,1784,2004,1765,1743,1718,1689,1655,1617,1574,1531,964,2129,2079,2036,2011,1782,2031,2001,1762,1986,1739,1713,1683,1649,1611,1568,1525,1487,958,1995,1983,1736,1709,1678,1643,1604,1561,1518,1480,951,1675,1639,1599,1555,1511,1473,1444,944,1595,1550,1505,1466,1436,936,1501,1461,1430,1410,927,1425,1404,917,1388,907,896,885,873,861,848,835,822,811,801,271,2471,2458,2443,2426,2411,2345,2440,2420,2403,2336,2398,2387,2325,2312,2295,2272,2244,2208,2168,1840,2418,2396,2385,2323,2380,2307,2288,2265,2237,2201,2161,2118,1833,2375,2285,2259,2229,2193,2153,2110,1825,2224,2185,2143,2100,2064,1815,2135,2089,2051,1802,2041,2016,1787,1769,1747,1722,1693,1659,1621,1578,1535,968,2395,2379,2306,2374,2284,2258,2228,2192,2152,2109,1824,2256,2222,2183,2141,2098,2062,1813,2179,2132,2086,2048,1799,2080,2037,2012,1783,2003,1764,1742,1717,1688,1654,1616,1573,1530,963,2220,2178,2131,2085,2047,1798,2128,2078,2035,2010,1781,2030,2000,1761,1985,1738,1712,1682,1648,1610,1567,1524,1486,957,2075,2028,1998,1759,1994,1982,1735,1708,1677,1642,1603,1560,1517,1479,950,1978,1706,1674,1638,1598,1554,1510,1472,1443,943,1635,1594,1549,1504,1465,1435,935,1546,1500,1460,1429,1409,926,1456,1424,1403,916,1399,1387,906,895,884,872,860,847,834,821,810,800,270,2378,2373,2283,2255,2221,2182,2140,2097,2061,1812,2219,2177,2130,2084,2046,1797,2127,2077,2034,2009,1780,2029,1999,1760,1984,1737,1711,1681,1647,1609,1566,1523,1485,956,2176,2126,2076,2033,2008,1779,2074,2027,1997,1758,1993,1981,1734,1707,1676,1641,1602,1559,1516,1478,949,2025,1992,1980,1733,1977,1705,1673,1637,1597,1553,1509,1471,1442,942,1968,1671,1634,1593,1548,1503,1464,1434,934,1591,1545,1499,1459,1428,1408,925,1496,1455,1423,1402,915,1420,1398,1386,905,1382,894,883,871,859,846,833,820,809,799,791,269,2125,2073,2026,1996,1757,2024,1991,1979,1732,1976,1704,1672,1636,1596,1552,1508,1470,1441,941,1990,1975,1703,1967,1670,1633,1592,1547,1502,1463,1433,933,1632,1590,1544,1498,1458,1427,1407,924,1542,1495,1454,1422,1401,914,1452,1419,1397,1385,904,1394,1381,893,1368,882,870,858,845,832,819,808,798,790,268,1974,1966,1669,1631,1589,1543,1497,1457,1426,1406,923,1588,1541,1494,1453,1421,1400,913,1493,1451,1418,1396,1384,903,1416,1393,1380,892,1378,1367,881,869,857,844,831,818,807,797,789,782,267,1540,1492,1450,1417,1395,1383,902,1449,1415,1392,1379,891,1391,1377,1366,880,1364,868,856,843,830,817,806,796,788,781,266,1414,1390,1376,1365,879,1375,1363,867,1343,855,842,829,816,805,795,787,780,775,265,1362,1342,854,841,828,815,804,794,786,779,774,264,827,814,803,793,785,778,773,769,263,802,792,784,777,772,768,262,783,776,771,767,763,261,770,766,762,260,761,750,259,258,257,256,255,254,253,252,251,250,249,248,31]

end ToroidalSide62Irreducible
end

section
namespace ToroidalSide62Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide62Irreducible
end

section
namespace ToroidalSide62Irreducible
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
end ToroidalSide62Irreducible
end

section
namespace ToroidalSide62Irreducible
set_option maxRecDepth 16000 in
theorem gateBlocks (b:ℕ) (h:b < 157) : gateBlock b=true := by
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
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 2506:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide62Irreducible
end

section
namespace ToroidalSide62Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 62 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 31 2 0 62

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 62 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 62 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=62) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 62 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 31 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide62Irreducible
end

section
namespace ToroidalSide62Irreducible
open ToroidalSide62Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=62 ∧ 0 < width (gateData id).cap 0)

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
    ∃w,w.Perm s ∧ Wins w [62,0,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=62 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide62Irreducible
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
namespace ToroidalSide62Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 62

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

end ToroidalSide62Strong
end

section
namespace ToroidalSide62Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 62 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [62,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[62,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [62,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide62Strong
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
namespace ToroidalSide62Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide62Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→62 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 62 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [62,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=62)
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
  change c.sum=62 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 62 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=62)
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

end ToroidalSide62Irreducible
end

section
namespace ToroidalSide62Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide62Strong
theorem shape62 (A : K→Finset K) (mass : (∑i,(A i).card)=62)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide62Irreducible
end
end ToroidalR8Vertical62

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H2 :=
  ToroidalR8Vertical62.ToroidalSide62Irreducible.shape62
