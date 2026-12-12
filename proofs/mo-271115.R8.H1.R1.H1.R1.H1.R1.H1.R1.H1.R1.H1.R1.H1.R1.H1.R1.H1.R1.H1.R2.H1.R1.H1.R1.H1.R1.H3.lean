import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 70 by 70 board to meet the bounds for rows of size two to four.
Only the final column may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical70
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
namespace ToroidalSide70Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (70*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 70+15 ∧ 3*(3*t+4*q) ≤ 70+8 ∧ 3*p+2*(3*t+4*q) ≤ 70+1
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

end ToroidalSide70Strong
end

section
namespace ToroidalSide70Irreducible
open ToroidalSide70Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t < 9 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=70-r-2*p-3*t
  [70-(y+p+t),y,p,t,0]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=70-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 70 ∧ (t=0 ∨ bound < 70*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound < 70*(b*first+c*j)))
/-- All permitted last moves are bounded by the greatest affordable number of
single hits. Hits on triple rows now create rows of size four. -/
def finalMove (a p t : ℕ) (prices : ℕ×ℕ×ℕ) : Bool :=
  let y:=70-a-2*p-3*t
  let (b,c,d):=prices
  let limit:=a*(b*y+c*p+d*t)/70
  decide (0 < b) &&
    (List.range (min t a+1)).all (fun k =>
      (List.range (min p (a-k)+1)).all (fun g =>
        let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
        decide (limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k)))

def stepOK (rest : List ℕ) (a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  if rest=[] then finalMove a p t prices else smallMove (a+rest.sum) a p t prices nextCap

private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 4 a [x,y,p,t,0] [e,f,g,k,0] [0,b,c,d,0] =
      ((70*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(70*(e:ℤ)-a*x)+(b:ℤ)*(70*f-a*y)+(c:ℤ)*(70*g-a*p)+(d:ℤ)*(70*k-a*t)+0*(70*0-a*0)=_
  push_cast
  ring

private theorem final_bound (a p t e f g k b c d : ℕ)
    (check : finalMove a p t (b,c,d)=true)
    (mass : e+(f+(g+(k+0)))=a) (hy : f ≤ 70-a-2*p-3*t) (hp : g ≤ p) (ht : k ≤ t)
    (sc : 70*(b*f+c*g+d*k) ≤ a*(b*(70-a-2*p-3*t)+c*p+d*t)) :
    permitted (p-g+f) (t-k+g) k := by
  let y:=70-a-2*p-3*t
  let limit:=a*(b*y+c*p+d*t)/70
  let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
  obtain ⟨bpos,all⟩:=Bool.and_eq_true_iff.mp check
  have hb : 0 < b := of_decide_eq_true bpos
  have ik : k∈List.range (min t a+1) := List.mem_range.mpr (by omega)
  have ig : g∈List.range (min p (a-k)+1) := List.mem_range.mpr (by omega)
  have rule : limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k ik) g ig)
  have cost : b*f+c*g+d*k ≤ limit := by
    change 70*(b*f+c*g+d*k) ≤ a*(b*y+c*p+d*t) at sc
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
  let y:=70-(a+rest.sum)-2*p-3*t
  let x:=70-(y+p+t)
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
  have sc : 70*(b*f+c*g+d*k) ≤ bound := by
    have z : ((70*(b*f+c*g+d*k):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  have input : a+rest.sum+2*p+3*t ≤ 70 ∧ (t=0 ∨ bound < 70*d) := of_decide_eq_true ok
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound < 70*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
  | [] => (List.range 9).all (fun t=>(List.range (width row.cap t)).all (fun p=> terminal (shape 0 p t)))
  | a::tail =>
    let child:=get row.tailId
    decide (row.tailId < i ∧ child.order=tail) &&
      (List.range 9).all (fun t=>(List.range (width row.cap t)).all (fun p=>
        stepOK tail a p t (prices ((row.coeff >>> (8*(p+21*t)))%256)) child.cap))

theorem gates_win (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ) (count : ℕ)
    (checks : ∀i < count,gateOK get prices i=true) (i : ℕ) (inside : i < count)
    (p t : ℕ) (fits : p < width (get i).cap t) : Wins (get i).order (shape (get i).order.sum p t) := by
  induction i using Nat.strong_induction_on generalizing p t with
  | h i ih =>
    have check:=checks i inside
    have ht : t < 9 := by by_contra! h;simp [width,show ¬t < 9 by omega] at fits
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
      apply move_wins a tail p t ((prices (((get i).coeff >>> (8*(p+21*t)))%256)).1)
        ((prices (((get i).coeff >>> (8*(p+21*t)))%256)).2.1)
        ((prices (((get i).coeff >>> (8*(p+21*t)))%256)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide70Irreducible
end

section
namespace ToroidalSide70Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,1,1),(1,2,0),(1,3,0),(1,2,1),(1,1,8),(1,1,9),(1,1,7),(1,1,10),(1,1,11),(1,1,12),(1,1,2),(1,1,6),(1,1,13),(1,4,0),(1,2,7),(1,2,8),(1,1,14),(1,3,8),(2,3,0),(1,1,15),(2,5,0),(1,2,9),(1,2,10),(1,1,5),(3,4,0),(1,3,7),(1,2,11),(2,3,18),(1,2,6),(2,3,20),(1,2,2),(1,3,6),(1,5,0),(420,490,0),(1,3,9),(1,1,18),(2,3,19),(2,3,22),(2,3,16),(1,2,5),(140,490,0),(490,560,0),(1,2,12),(1,1,16),(2,3,17),(3,4,24),(140,630,0),(210,490,0),(1,4,6),(2,5,14),(1,1,17),(3,4,33),(280,350,0),(2,3,14),(3,4,21),(2,3,12),(1,2,3),(1,4,7),(210,560,0),(560,630,0),(1,1,19),(1,2,13),(2,3,21),(25088,34496,269697),(350,420,0),(16245,22743,143755),(2,3,24),(3,4,36),(3,4,27),(2,3,13),(18000,25200,123001),(21600,25200,147001),(18605,22326,110350),(10816,13520,74881),(18605,22326,110899),(2,3,15),(10816,13520,75349),(9245,14792,81271),(53,79,1),(63,91,1),(33,53,15),(49,93,42),(630,910,1),(210,280,1),(712,1157,497),(318,477,46),(752,1275,376),(516,1030,340),(438,1095,323),(103,190,1),(32,42,1),(226,323,16),(352,484,47),(290,468,43),(144,357,66),(630,840,1),(630,770,1),(64,101,150),(696,957,295),(861,1353,362),(1070,1971,731),(1635,3639,1120),(380,1140,286),(335,335,610),(81,95,1),(315,385,1),(259,279,1),(120,193,32),(75,99,7),(393,608,259),(314,443,144),(945,2100,665),(525,1575,315),(40,68,1),(136,187,149),(40,50,44),(94,103,11),(126,170,74),(199,320,106),(102,236,85),(96,190,63),(102,260,80),(36,41,24),(22,28,27),(24,38,25),(46,61,23),(156,255,83),(30,45,20),(93,239,67),(25,62,41),(867,1157,385),(746,826,373),(1027,1489,453),(1695,3009,953),(1643,4092,996),(1035,2424,738),(262,309,128),(280,280,140),(58,82,41),(129,201,83),(153,455,84),(285,692,164),(105,210,70),(41,123,62),(15,56,27),(858,1128,540),(1260,1470,840),(1392,2193,961),(940,1316,619),(387,1161,557),(431,1032,926),(54,54,26),(159,180,99),(59,59,38),(137,186,66),(189,322,112),(8,27,12),(29,79,42),(42,168,56),(666,720,354),(255,365,154),(107,241,118),(104,347,212),(137,313,164),(173,652,284),(226,815,293),(578,616,285),(157,198,105),(92,321,107),(113,441,121),(89,265,89),(184,220,92),(55,89,47),(47,174,58),(43,231,77),(46,124,40),(26,182,57),(23,33,16),(19,123,79),(54,153,99),(59,133,59),(52,165,47),(12,87,24),(12,69,25),(31,159,53),(28,130,41),(16,96,27),(83,345,115),(77,333,111)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x0,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0x11,0x101010101010101010101010101010101,0⟩,
  ⟨[4],0x314724b34f453,0xbdbc01000000000000000000000000000000000404040101000000000000000000000000000001010101010101000000000000000000000000010101010101010101000000000000000000000101010101010101010101000000000000000001010101010101010101010101000000000000010101010101010101010101010101000000000101010101010101010101010101010101000001010101010101010101010101010101010101,0⟩,
  ⟨[5],0x41c92cd3d14d5,0xbbbab90b000000000000000000000000000004040404040101000000000000000000000000040404040404010101000000000000000000000101010101010101010101000000000000000001010101010101010101010101000000000000010101010101010101010101010101000000000101010101010101010101010101010101000001010101010101010101010101010101010101010101010101010101010101010101010101010101,0⟩,
  ⟨[6],0x31892cd3d14d5,0xb8b70b000000000000000000000000000000b6b5b4b30b01000000000000000000000000b20404040404010101000000000000000000000101010404040401010101000000000000000001010101010101010101010101000000000000010101010101010101010101010101000000000101010101010101010101010101010101000001010101010101010101010101010101010101010101010101010101010101010101010101010101,0⟩,
  ⟨[7],0x214828c390494,0xb10b00000000000000000000000000000000b0afae0b0100000000000000000000000000ad040404040101010000000000000000000000ac040404040401010101000000000000000000010101010101040101010101000000000000000101010101010101010101010101000000000001010101010101010101010101010101000000010101010101010101010101010101010101000101010101010101010101010101010101010101,0⟩,
  ⟨[8],0x114728c390494,0x3900000000000000000000000000000000abaaa90b010000000000000000000000000000040404040b01010000000000000000000000a804040404040101010100000000000000000001a704040404040101010101000000000000000101010101010101010101010101000000000001010101010101010101010101010101000000010101010101010101010101010101010101000101010101010101010101010101010101010101,0⟩,
  ⟨[9],0x110624b34f453,0x390000000000000000000000000000000000a6a50b0b000000000000000000000000000000a4a3a20b0b0b000000000000000000000000a1040404040b01010100000000000000000000a004040404040101010101000000000000000001010101040404010101010101000000000000010101010101010101010101010101000000000101010101010101010101010101010101000001010101010101010101010101010101010101,0⟩,
  ⟨[10],0xc520a34f452,0x9f1f0b000000000000000000000000000000009e9d0b0b0b000000000000000000000000009c0404040b01010100000000000000000000009b04040404010101010100000000000000009a990404040404010101010101000000000000980101010101010001010101010101000000000001010101010101010101010101010101000000010101010101010101010101010101010101,0⟩,
  ⟨[11],0x841ca30e412,0x970b0000000000000000000000000000000000961f0b0b00000000000000000000000000000404040b010101000000000000000000000095940404040b01010101000000000000000000939204040404010101010101000000000000000101010000040401010101010101000000000001010101010101010101010101010101000000010101010101010101010101010101010101,0⟩,
  ⟨[12],0x841c92ce411,0x910b0000000000000000000000000000000000901f0b0b00000000000000000000000000008f8e8d0b0101010000000000000000000000008c0404040b01010101000000000000000000008b040404040b0101010101000000000000008a00890404040401010101010101000000000000010101010100040101010101010101000000000101010101010101010101010101010101,0⟩,
  ⟨[13],0x4318828d3d1,0xb0000000000000000000000000000000000001f0b0b000000000000000000000000000000888704010101000000000000000000000000008604040b010101010000000000000000000000850404040b0101010101000000000000000084830404040401010101010101000000000000010101000404040101010101010101000000000101010101010101010101010101010101,0⟩,
  ⟨[14],0x4314728c3d0,0xb000000000000000000000000000000000000820b0b00000000000000000000000000000000811f010101000000000000000000000000000004040b010101010000000000000000000000807f04040b01010101010000000000000000007e7d04040401010101010101000000000000007c7b040404040101010101010101000000000001010101040404010101010101010101,0⟩,
  ⟨[15],0x214724b390,0xb0b000000000000000000000000000000007a1f0101010000000000000000000000000000797804010101010000000000000000000000007704040b0101010101000000000000000000007604040401010101010101000000000000007574730404040101010101010101000000000001017204040404010101010101010101,0⟩,
  ⟨[16],0x210620b350,0xb0b0000000000000000000000000000000000710101010000000000000000000000000000007004010101010000000000000000000000000004040b0101010101000000000000000000006f6e04040101010101010100000000000000006d6c04040401010101010101010000000000016b6a69040404010101010101010101,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x210620a30e,0x680b0000000000000000000000000000000000670101010000000000000000000000000000006604010101010000000000000000000000000065040b0101010101000000000000000000000064040401010101010101000000000000000000636204040101010101010101000000000000006160040404010101010101010101,0⟩,
  ⟨[18],0x10c51c930d,0xb000000000000000000000000000000000000010101000000000000000000000000000000005f010101010000000000000000000000000000040401010101010000000000000000000000005e04010101010101010000000000000000005d5c0404010101010101010100000000000000005b5a0404010101010101010101,0⟩,
  ⟨[19],0xc51c92cd,0x10101000000000000000000000000000000005901010101000000000000000000000000000058040101010101000000000000000000000000570401010101010101000000000000000000005655040101010101010101000000000000000054530404010101010101010101,0⟩,
  ⟨[20],0x8418828c,0x101000000000000000000000000000000000001010101000000000000000000000000000000040101010101000000000000000000000000005201010101010101000000000000000000000051040101010101010101000000000000000000504f04010101010101010101,0⟩,
  ⟨[21],0x9,0x10101010101010101,0⟩,
  ⟨[22],0x9,0x10101010101010101,0⟩,
  ⟨[23],0x8,0x101010101010101,0⟩,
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
  ⟨[33],0x1,0x1,0⟩,
  ⟨[34],0x1,0x1,0⟩,
  ⟨[35],0x1,0x1,0⟩,
  ⟨[70],0x1,0x1,0⟩,
  ⟨[9,8],0x4318a350,0x110000000000000000000000000000000000001b09090000000000000000000000000000004e060606080800000000000000000000004d4c161605050505050600000000000000004b0c0c07070707070707050505000000000000000000000000000000000000000000,7⟩,
  ⟨[9,9],0x214930f,0x909000000000000000000000000000000001c060606080000000000000000000000004a1007050505050505000000000000000000490c0c070707070707070505000000000000000000000000000000000000000000,8⟩,
  ⟨[9,12],0x10728d,0x2e05060600000000000000000000000000001007070705050500000000000000000000000f0c0c0c070707070707000000000000000000000000000000000000000000,11⟩,
  ⟨[9,13],0xc628c,0x505060000000000000000000000000000001007070705050000000000000000000000380f0c0c0c0707070707000000000000000000000000000000000000000000,12⟩,
  ⟨[9,14],0xc624c,0x1005050000000000000000000000000000003607070707050000000000000000000000000f0c0c0c0c07070707000000000000000000350000000000000000000000,13⟩,
  ⟨[9,15],0x8520b,0x505000000000000000000000000000000000f07070707000000000000000000000000000f0c0c0c0c070707000000000000000000000000000000000000000000,14⟩,
  ⟨[9,16],0x4520b,0x5000000000000000000000000000000000f0707070700000000000000000000000000380c0c0c0c0c0707000000000000000000000200000000000000000000,15⟩,
  ⟨[10,7],0x210830f,0x111100000000000000000000000000000000000909090a000000000000000000000000001c17060606080808000000000000000000480707050505050505060606000000000000000000000000000000000000000000,6⟩,
  ⟨[10,8],0x210830f,0x111100000000000000000000000000000000001b090909000000000000000000000000001c17060606060808000000000000000000370707070505050505050606000000000000000000000000000000000000000000,7⟩,
  ⟨[10,9],0xc72ce,0x9090900000000000000000000000000002d060606060608000000000000000000003707070705050505050506000000000000000000000000000000000000000000,8⟩,
  ⟨[10,10],0xc72cd,0x80909000000000000000000000000000016050606060606000000000000000000004710070707050505050505000000000000000000000000000000000000000000,9⟩,
  ⟨[10,12],0x8628c,0x808000000000000000000000000000000160505060606000000000000000000000036100707070705050505000000000000000000000000000000000000000000,11⟩]
def gateData3 : Array RowGate := #[
  ⟨[10,15],0x420b,0x5050505000000000000000000000000004610070707070705000000000000000000001300000000000000000000,14⟩,
  ⟨[11,7],0xc72cf,0xd0d0d00000000000000000000000000001e080808090909000000000000000000002e2d050506060606060608000000000000000000000000000000000000000000,6⟩,
  ⟨[11,8],0xc72cf,0xa0d0d00000000000000000000000000001e080808080909000000000000000000002e16160505060606060606000000000000000000000000000000000000000000,7⟩,
  ⟨[11,9],0x8628e,0xa0d000000000000000000000000000000060808080809000000000000000000000027160505050606060606000000000000000000000000000000000000000000,8⟩,
  ⟨[11,10],0x8628d,0x2b0a000000000000000000000000000000170608080808000000000000000000000027161605050506060606000000000000000000000000000000000000000000,9⟩,
  ⟨[11,11],0x4520c,0xa000000000000000000000000000000001706080808000000000000000000000000001605050505060606000000000000000000000000000000000000000000,10⟩,
  ⟨[11,14],0x420b,0x16060606000000000000000000000000001007070505050505000000000000000000003500000000000000000000,13⟩,
  ⟨[11,15],0x31ca,0x60606000000000000000000000000000010070705050505000000000000000000000000000000000000000000,14⟩,
  ⟨[12,6],0xc728e,0x14142c00000000000000000000000000003409090a0a0a0d0000000000000000000000251b0606080808080809000000000000000000000000000000000000000000,5⟩,
  ⟨[12,7],0x8628e,0x14140000000000000000000000000000003409090a0a0a000000000000000000000045170606060808080808000000000000000000000000000000000000000000,6⟩,
  ⟨[12,8],0x8628e,0x1414000000000000000000000000000000260909090a0a00000000000000000000001c171706060608080808000000000000002200000000000000000000000000,7⟩,
  ⟨[12,9],0x4524d,0x1400000000000000000000000000000000260909090a0000000000000000000000001c1706060606080808000000000000000022000000000000000000000000,8⟩,
  ⟨[12,10],0x4520c,0x11000000000000000000000000000000001b09090909000000000000000000000000001706060606060808000000000000000000190000000000000000000000,9⟩,
  ⟨[12,11],0x420c,0x8090909000000000000000000000000002d05060606060608000000000000000000191300000000000000000000,10⟩,
  ⟨[12,12],0x420b,0x8080909000000000000000000000000001605050606060606000000000000000000001900000000000000000000,11⟩,
  ⟨[12,13],0x320b,0x80809000000000000000000000000002716050506060606000000000000000000001302000000000000000000,12⟩]
def gateData4 : Array RowGate := #[
  ⟨[12,14],0x31ca,0x170808000000000000000000000000000016050505060606000000000000000000000013000000000000000000,13⟩,
  ⟨[12,16],0x218a,0x1708000000000000000000000000000000270505050506000000000000000000000013000000000000000000,15⟩,
  ⟨[12,18],0x1148,0x6000000000000000000000000000000000705050505000000000000000000000000000000000000000000,17⟩,
  ⟨[12,19],0x1148,0x6000000000000000000000000000000000707050505000000000000000000000000000000000000000000,18⟩,
  ⟨[13,6],0x8528f,0x2424000000000000000000000000000000000d0d0d111100000000000000000000001e1b0808080909090909000000000000001900000000000000000000000000,5⟩,
  ⟨[13,7],0x4524d,0x24000000000000000000000000000000000a0d0d0d110000000000000000000000001e1b08080809090909000000000000000019000000000000000000000000,6⟩,
  ⟨[13,8],0x4524d,0x3300000000000000000000000000000000440a0d0d0d0000000000000000000000001e1b08080808090909000000000000000000000000000000000000000000,7⟩,
  ⟨[13,9],0x420c,0xa0a0d0d000000000000000000000000002506080808080909000000000000000000000000000000000000000000,8⟩,
  ⟨[13,10],0x420b,0x430a0a0d000000000000000000000000002506060808080809000000000000000000000000000000000000000000,9⟩,
  ⟨[13,11],0x320c,0xa0a0a000000000000000000000000004217060608080808000000000000000000411300000000000000000000,10⟩,
  ⟨[13,12],0x31cb,0x90a0a000000000000000000000000000017060606080808000000000000000000002200000000000000000000,11⟩,
  ⟨[13,13],0x21cb,0x90a00000000000000000000000000001c170606060808000000000000000000001913000000000000000000,12⟩,
  ⟨[13,15],0x118a,0x9000000000000000000000000000000160506060606000000000000000000000013020000000000000000,14⟩,
  ⟨[13,17],0x149,0x505050606000000000000000000000000000000000000000000,16⟩,
  ⟨[13,18],0x108,0x5050506000000000000000000000000000000000000000000,17⟩,
  ⟨[14,5],0x324e,0x14142c000000000000000000000000400909090a0a0a0a0d000000000000000000000000000000000000000000,4⟩]
def gateData5 : Array RowGate := #[
  ⟨[14,6],0x424e,0x11141414000000000000000000000000262b0909090a0a0a0a000000000000002a00000000000000000000000000,5⟩,
  ⟨[14,7],0x320d,0x1114140000000000000000000000000026090909090a0a0a00000000000000002a000000000000000000000000,6⟩,
  ⟨[14,8],0x320d,0x111114000000000000000000000000003f08090909090a0a000000000000000022000000000000000000000000,7⟩,
  ⟨[14,9],0x21cc,0x111100000000000000000000000000000808090909090a000000000000000000190000000000000000000000,8⟩,
  ⟨[14,10],0x218b,0x1111000000000000000000000000000000080809090909000000000000000000001900000000000000000000,9⟩,
  ⟨[14,11],0x218b,0xd110000000000000000000000000000001b0808090909000000000000000000001913000000000000000000,10⟩,
  ⟨[14,12],0x218a,0x3e0d0000000000000000000000000000001b0808080909000000000000000000000013000000000000000000,11⟩,
  ⟨[14,13],0x118a,0xd000000000000000000000000000000250808080809000000000000000000000013020000000000000000,12⟩,
  ⟨[14,14],0x149,0x608080808000000000000000000000000000000000000000000,13⟩,
  ⟨[14,15],0x149,0x606080808000000000000000000000000130000000000000000,14⟩,
  ⟨[14,16],0x149,0x1c06060808000000000000000000000000130000000000000000,15⟩,
  ⟨[14,17],0x108,0x6060608000000000000000000000000000000000000000000,16⟩,
  ⟨[15,5],0x9,0x0,4⟩,
  ⟨[15,6],0x21cc,0x2c330000000000000000000000000000090a0a0a0d0d0d000000000000000000130000000000000000000000,5⟩,
  ⟨[15,7],0x1cc,0x9090a0a0a0d0d000000000000000000001300000000000000000000,6⟩,
  ⟨[15,8],0x18c,0x9090a0a0a0d000000000000000000000002000000000000000000,7⟩]
def gateData6 : Array RowGate := #[
  ⟨[15,9],0x18b,0x909090a0a0a000000000000000000000000000000000000000000,8⟩,
  ⟨[15,10],0x118b,0x140000000000000000000000000000002b0909090a0a000000000000000000002200000000000000000000,9⟩,
  ⟨[15,11],0x7,0x0,10⟩,
  ⟨[15,12],0x7,0x0,11⟩,
  ⟨[15,13],0x7,0x0,12⟩,
  ⟨[15,14],0x7,0x0,13⟩,
  ⟨[15,15],0x109,0x8080809000000000000000000000000130200000000000000,14⟩,
  ⟨[15,16],0x108,0x17080808000000000000000000000000000000000000000000,15⟩,
  ⟨[15,19],0xc6,0x60608000000000000000000000000000000000000000000,18⟩,
  ⟨[15,20],0x86,0x606000000000000000000000000000000000000000000,19⟩,
  ⟨[16,5],0x11cd,0x3d00000000000000000000000000000a0d0d0d11111100000000000000003c000002000000000000000000,4⟩,
  ⟨[16,6],0x11cd,0x2400000000000000000000000000000a0a0d0d0d111100000000000000002a130000000000000000000000,5⟩,
  ⟨[16,7],0x8,0x0,6⟩,
  ⟨[16,8],0x8,0x0,7⟩,
  ⟨[16,9],0x8,0x0,8⟩,
  ⟨[16,10],0x7,0x0,9⟩]
def gateData7 : Array RowGate := #[
  ⟨[16,11],0x7,0x0,10⟩,
  ⟨[16,12],0x7,0x0,11⟩,
  ⟨[16,13],0x7,0x0,12⟩,
  ⟨[16,14],0x6,0x0,13⟩,
  ⟨[16,15],0x6,0x0,14⟩,
  ⟨[16,16],0x106,0x1e080909000000000000000000000000000000000000000000,15⟩,
  ⟨[16,18],0xc6,0x170808000000000000000000000000000000000000000000,17⟩,
  ⟨[16,19],0xc6,0x60808000000000000000000000000000000000000000000,18⟩,
  ⟨[17,5],0x9,0x0,4⟩,
  ⟨[17,6],0x8,0x0,5⟩,
  ⟨[17,7],0x8,0x0,6⟩,
  ⟨[17,8],0x8,0x0,7⟩,
  ⟨[17,9],0x7,0x0,8⟩,
  ⟨[17,10],0x7,0x0,9⟩,
  ⟨[17,11],0x7,0x0,10⟩,
  ⟨[17,12],0x7,0x0,11⟩]
def gateData8 : Array RowGate := #[
  ⟨[17,13],0x6,0x0,12⟩,
  ⟨[17,14],0x6,0x0,13⟩,
  ⟨[17,15],0x6,0x0,14⟩,
  ⟨[17,16],0x5,0x0,15⟩,
  ⟨[17,17],0xc6,0x80909000000000000000000000000000000000000000000,16⟩,
  ⟨[17,18],0x86,0x809000000000000000000000000000000000000000000,17⟩,
  ⟨[18,4],0x9,0x0,3⟩,
  ⟨[18,5],0x8,0x0,4⟩,
  ⟨[18,6],0x8,0x0,5⟩,
  ⟨[18,7],0x8,0x0,6⟩,
  ⟨[18,8],0x7,0x0,7⟩,
  ⟨[18,9],0x7,0x0,8⟩,
  ⟨[18,10],0x7,0x0,9⟩,
  ⟨[18,11],0x7,0x0,10⟩,
  ⟨[18,12],0x109,0xa0d0d0d000000000000000000000000190000000000000000,11⟩,
  ⟨[18,13],0x6,0x0,12⟩]
def gateData9 : Array RowGate := #[
  ⟨[18,14],0x6,0x0,13⟩,
  ⟨[18,15],0x5,0x0,14⟩,
  ⟨[18,16],0x5,0x0,15⟩,
  ⟨[18,17],0x1,0x0,16⟩,
  ⟨[18,18],0x1,0x0,17⟩,
  ⟨[19,4],0x8,0x0,3⟩,
  ⟨[19,5],0x8,0x0,4⟩,
  ⟨[19,6],0x8,0x0,5⟩,
  ⟨[19,7],0x7,0x0,6⟩,
  ⟨[19,8],0x7,0x0,7⟩,
  ⟨[19,9],0x7,0x0,8⟩,
  ⟨[19,10],0x7,0x0,9⟩,
  ⟨[19,11],0x6,0x0,10⟩,
  ⟨[19,12],0x6,0x0,11⟩,
  ⟨[19,13],0x6,0x0,12⟩,
  ⟨[19,14],0x1,0x0,13⟩]
def gateData10 : Array RowGate := #[
  ⟨[19,15],0x1,0x0,14⟩,
  ⟨[19,16],0x1,0x0,15⟩,
  ⟨[19,17],0x1,0x0,16⟩,
  ⟨[19,18],0x1,0x0,17⟩,
  ⟨[19,19],0x1,0x0,18⟩,
  ⟨[20,4],0x8,0x0,3⟩,
  ⟨[20,5],0x8,0x0,4⟩,
  ⟨[20,6],0x7,0x0,5⟩,
  ⟨[20,7],0x7,0x0,6⟩,
  ⟨[20,8],0x7,0x0,7⟩,
  ⟨[20,9],0x7,0x0,8⟩,
  ⟨[20,10],0x6,0x0,9⟩,
  ⟨[20,11],0xc9,0x111414000000000000000000000000191300000000000000,10⟩,
  ⟨[20,12],0x1,0x0,11⟩,
  ⟨[20,13],0x1,0x0,12⟩,
  ⟨[20,14],0x1,0x0,13⟩]
def gateData11 : Array RowGate := #[
  ⟨[20,15],0x1,0x0,14⟩,
  ⟨[20,16],0x1,0x0,15⟩,
  ⟨[20,17],0x1,0x0,16⟩,
  ⟨[20,18],0x1,0x0,17⟩,
  ⟨[20,19],0x1,0x0,18⟩,
  ⟨[20,20],0x1,0x0,19⟩,
  ⟨[21,4],0x8,0x0,3⟩,
  ⟨[21,5],0x7,0x0,4⟩,
  ⟨[21,6],0x7,0x0,5⟩,
  ⟨[21,7],0x7,0x0,6⟩,
  ⟨[21,8],0x1,0x0,7⟩,
  ⟨[21,9],0x1,0x0,8⟩,
  ⟨[21,10],0x1,0x0,9⟩,
  ⟨[21,11],0x1,0x0,10⟩,
  ⟨[21,12],0x1,0x0,11⟩,
  ⟨[21,13],0x1,0x0,12⟩]
def gateData12 : Array RowGate := #[
  ⟨[21,14],0x1,0x0,13⟩,
  ⟨[21,15],0x1,0x0,14⟩,
  ⟨[21,16],0x1,0x0,15⟩,
  ⟨[21,17],0x1,0x0,16⟩,
  ⟨[21,18],0x1,0x0,17⟩,
  ⟨[21,19],0x1,0x0,18⟩,
  ⟨[21,20],0x1,0x0,19⟩,
  ⟨[21,21],0x1,0x0,20⟩,
  ⟨[22,4],0x7,0x0,3⟩,
  ⟨[22,5],0x1,0x0,4⟩,
  ⟨[22,6],0x1,0x0,5⟩,
  ⟨[22,7],0x1,0x0,6⟩,
  ⟨[22,8],0x1,0x0,7⟩,
  ⟨[22,9],0x1,0x0,8⟩,
  ⟨[22,10],0x1,0x0,9⟩,
  ⟨[22,11],0x1,0x0,10⟩]
def gateData13 : Array RowGate := #[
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
  ⟨[22,22],0x1,0x0,21⟩,
  ⟨[23,4],0x1,0x0,3⟩,
  ⟨[23,5],0x1,0x0,4⟩,
  ⟨[23,6],0x1,0x0,5⟩,
  ⟨[23,7],0x1,0x0,6⟩,
  ⟨[23,8],0x1,0x0,7⟩]
def gateData14 : Array RowGate := #[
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
  ⟨[23,19],0x1,0x0,18⟩,
  ⟨[23,20],0x1,0x0,19⟩,
  ⟨[23,21],0x1,0x0,20⟩,
  ⟨[23,22],0x1,0x0,21⟩,
  ⟨[23,23],0x1,0x0,22⟩,
  ⟨[24,3],0x1,0x0,2⟩]
def gateData15 : Array RowGate := #[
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
  ⟨[24,14],0x1,0x0,13⟩,
  ⟨[24,15],0x1,0x0,14⟩,
  ⟨[24,16],0x1,0x0,15⟩,
  ⟨[24,17],0x1,0x0,16⟩,
  ⟨[24,18],0x1,0x0,17⟩,
  ⟨[24,19],0x1,0x0,18⟩]
def gateData16 : Array RowGate := #[
  ⟨[24,20],0x1,0x0,19⟩,
  ⟨[24,21],0x1,0x0,20⟩,
  ⟨[24,22],0x1,0x0,21⟩,
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[25,6],0x1,0x0,5⟩,
  ⟨[25,7],0x1,0x0,6⟩,
  ⟨[25,8],0x1,0x0,7⟩,
  ⟨[25,9],0x1,0x0,8⟩,
  ⟨[25,10],0x1,0x0,9⟩,
  ⟨[25,11],0x1,0x0,10⟩,
  ⟨[25,12],0x1,0x0,11⟩,
  ⟨[25,13],0x1,0x0,12⟩,
  ⟨[25,14],0x1,0x0,13⟩,
  ⟨[25,15],0x1,0x0,14⟩]
def gateData17 : Array RowGate := #[
  ⟨[25,16],0x1,0x0,15⟩,
  ⟨[25,17],0x1,0x0,16⟩,
  ⟨[25,18],0x1,0x0,17⟩,
  ⟨[25,19],0x1,0x0,18⟩,
  ⟨[25,20],0x1,0x0,19⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩,
  ⟨[26,5],0x1,0x0,4⟩,
  ⟨[26,6],0x1,0x0,5⟩,
  ⟨[26,7],0x1,0x0,6⟩,
  ⟨[26,8],0x1,0x0,7⟩,
  ⟨[26,9],0x1,0x0,8⟩,
  ⟨[26,10],0x1,0x0,9⟩,
  ⟨[26,11],0x1,0x0,10⟩,
  ⟨[26,12],0x1,0x0,11⟩,
  ⟨[26,13],0x1,0x0,12⟩]
def gateData18 : Array RowGate := #[
  ⟨[26,14],0x1,0x0,13⟩,
  ⟨[26,15],0x1,0x0,14⟩,
  ⟨[26,16],0x1,0x0,15⟩,
  ⟨[26,17],0x1,0x0,16⟩,
  ⟨[26,18],0x1,0x0,17⟩,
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
  ⟨[27,13],0x1,0x0,12⟩]
def gateData19 : Array RowGate := #[
  ⟨[27,14],0x1,0x0,13⟩,
  ⟨[27,15],0x1,0x0,14⟩,
  ⟨[27,16],0x1,0x0,15⟩,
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
  ⟨[29,3],0x1,0x0,2⟩]
def gateData20 : Array RowGate := #[
  ⟨[29,4],0x1,0x0,3⟩,
  ⟨[29,5],0x1,0x0,4⟩,
  ⟨[29,6],0x1,0x0,5⟩,
  ⟨[29,7],0x1,0x0,6⟩,
  ⟨[29,8],0x1,0x0,7⟩,
  ⟨[29,9],0x1,0x0,8⟩,
  ⟨[29,10],0x1,0x0,9⟩,
  ⟨[29,11],0x1,0x0,10⟩,
  ⟨[29,12],0x1,0x0,11⟩,
  ⟨[30,3],0x1,0x0,2⟩,
  ⟨[30,4],0x1,0x0,3⟩,
  ⟨[30,5],0x1,0x0,4⟩,
  ⟨[30,6],0x1,0x0,5⟩,
  ⟨[30,7],0x1,0x0,6⟩,
  ⟨[30,8],0x1,0x0,7⟩,
  ⟨[30,9],0x1,0x0,8⟩]
def gateData21 : Array RowGate := #[
  ⟨[30,10],0x1,0x0,9⟩,
  ⟨[31,3],0x1,0x0,2⟩,
  ⟨[31,4],0x1,0x0,3⟩,
  ⟨[31,5],0x1,0x0,4⟩,
  ⟨[31,6],0x1,0x0,5⟩,
  ⟨[31,7],0x1,0x0,6⟩,
  ⟨[31,8],0x1,0x0,7⟩,
  ⟨[32,3],0x1,0x0,2⟩,
  ⟨[32,4],0x1,0x0,3⟩,
  ⟨[32,5],0x1,0x0,4⟩,
  ⟨[32,6],0x1,0x0,5⟩,
  ⟨[33,3],0x1,0x0,2⟩,
  ⟨[33,4],0x1,0x0,3⟩,
  ⟨[35,35],0x1,0x0,34⟩,
  ⟨[36,34],0x1,0x0,33⟩,
  ⟨[37,33],0x1,0x0,32⟩]
def gateData22 : Array RowGate := #[
  ⟨[38,32],0x1,0x0,31⟩,
  ⟨[39,31],0x1,0x0,30⟩,
  ⟨[40,30],0x1,0x0,29⟩,
  ⟨[41,29],0x1,0x0,28⟩,
  ⟨[42,28],0x1,0x0,27⟩,
  ⟨[43,27],0x1,0x0,26⟩,
  ⟨[44,26],0x1,0x0,25⟩,
  ⟨[45,25],0x1,0x0,24⟩,
  ⟨[46,24],0x1,0x0,23⟩,
  ⟨[47,23],0x1,0x0,22⟩,
  ⟨[48,22],0x1,0x0,21⟩,
  ⟨[49,21],0x1,0x0,20⟩,
  ⟨[50,20],0x1,0x0,19⟩,
  ⟨[51,19],0x1,0x0,18⟩,
  ⟨[52,18],0x1,0x0,17⟩,
  ⟨[53,17],0x1,0x0,16⟩]
def gateData23 : Array RowGate := #[
  ⟨[54,16],0x1,0x0,15⟩,
  ⟨[55,15],0x1,0x0,14⟩,
  ⟨[56,14],0x1,0x0,13⟩,
  ⟨[57,13],0x1,0x0,12⟩,
  ⟨[58,12],0x1,0x0,11⟩,
  ⟨[59,11],0x1,0x0,10⟩,
  ⟨[60,10],0x1,0x0,9⟩,
  ⟨[61,9],0x1,0x0,8⟩,
  ⟨[62,8],0x1,0x0,7⟩,
  ⟨[63,7],0x1,0x0,6⟩,
  ⟨[64,6],0x1,0x0,5⟩,
  ⟨[65,5],0x1,0x0,4⟩,
  ⟨[66,4],0x1,0x0,3⟩,
  ⟨[67,3],0x1,0x0,2⟩,
  ⟨[68,2],0x1,0x0,1⟩,
  ⟨[9,9,8],0x31cb,0xf070700000000000000000000000000001a0f0f0c0c0c07000000000000000000000202020200000000000000,36⟩]
def gateData24 : Array RowGate := #[
  ⟨[9,9,9],0x3189,0x1a0f070000000000000000000000000000001d1d1d0c0c0c000000000000000000000000020202000000000000,37⟩,
  ⟨[9,9,15],0xc7,0x1d180c000000000000000000000000000002020200000000,41⟩,
  ⟨[9,9,16],0xc7,0x281818000000000000000000000000000002020202000000,42⟩,
  ⟨[9,13,11],0xc7,0x31200c000000000000000000000000000003030202000000,73⟩,
  ⟨[10,9,8],0x3189,0x1210050000000000000000000000000000000f0f0f070707000000000000000000000000020202000000000000,36⟩,
  ⟨[10,9,9],0x2189,0x1205000000000000000000000000000000320f0f070707000000000000000000000000150202020000000000,37⟩,
  ⟨[10,9,14],0x107,0x1d1d0c0c000000000000000000000000000002020200000000,40⟩,
  ⟨[10,10,7],0x1149,0x500000000000000000000000000000000120f0f0707000000000000000000000000150302020000000000,43⟩,
  ⟨[10,10,8],0x1149,0x500000000000000000000000000000000120f0f0707000000000000000000000000150302020000000000,44⟩,
  ⟨[10,10,9],0x108,0x1a0f0707000000000000000000000000000202020200000000,45⟩,
  ⟨[10,10,10],0x1148,0x7000000000000000000000000000000001a1a0f0707000000000000000000000000000202020200000000,46⟩,
  ⟨[11,9,8],0x2149,0x2306000000000000000000000000000000001010070505000000000000000000000000020202000000000000,36⟩,
  ⟨[11,9,9],0x1149,0x6000000000000000000000000000000001210070705000000000000000000000000300202020000000000,37⟩,
  ⟨[11,9,12],0x108,0x320f0707000000000000000000000000000202020200000000,38⟩,
  ⟨[11,9,13],0x107,0x1a0f0707000000000000000000000000000002020200000000,39⟩,
  ⟨[11,9,14],0xc7,0xf0c07000000000000000000000000000002020200000000,40⟩]
def gateData25 : Array RowGate := #[
  ⟨[11,10,7],0x108,0x12100505000000000000000000000000000302020000000000,43⟩,
  ⟨[11,10,8],0x148,0x1212100705000000000000000000000000000302020000000000,44⟩,
  ⟨[11,10,9],0x108,0x120f0707000000000000000000000000001503020200000000,45⟩,
  ⟨[11,10,10],0x107,0x120f0707000000000000000000000000000015020200000000,46⟩,
  ⟨[11,10,12],0x107,0x1a1a0707000000000000000000000000000002020202000000,47⟩,
  ⟨[11,11,7],0x108,0x12120705000000000000000000000000000303020200000000,49⟩,
  ⟨[11,11,8],0x108,0x120f0707000000000000000000000000000303020200000000,50⟩,
  ⟨[11,11,9],0xc7,0x120707000000000000000000000000000003030202000000,51⟩,
  ⟨[11,11,10],0xc7,0x1a0707000000000000000000000000000002020202000000,52⟩,
  ⟨[11,11,11],0x5,0x202000000,53⟩,
  ⟨[11,11,15],0x85,0x200c000000000000000000000000000000000302000000,55⟩,
  ⟨[11,12,14],0x85,0x200c000000000000000000000000000000000302000000,64⟩,
  ⟨[11,12,18],0x44,0x18000000000000000000000000000000000015020000,66⟩,
  ⟨[11,12,19],0x44,0x18000000000000000000000000000000000003020000,67⟩,
  ⟨[11,13,13],0x85,0x310c000000000000000000000000000000000303020000,75⟩,
  ⟨[11,13,17],0x44,0x18000000000000000000000000000000000003030000,77⟩]
def gateData26 : Array RowGate := #[
  ⟨[11,13,18],0x4,0x3030000,78⟩,
  ⟨[11,14,16],0x44,0x18000000000000000000000000000000000003030000,90⟩,
  ⟨[11,14,17],0x4,0x3030000,91⟩,
  ⟨[11,15,15],0x4,0xe030000,102⟩,
  ⟨[11,15,16],0x4,0x3030000,103⟩,
  ⟨[11,20,11],0x4,0x21030200,172⟩,
  ⟨[12,9,8],0x1149,0x8000000000000000000000000000000001010050505000000000000000000000000150202020000000000,36⟩,
  ⟨[12,9,9],0x1108,0x6000000000000000000000000000000000010100505000000000000000000000000000202020200000000,37⟩,
  ⟨[12,9,12],0xc7,0x100705000000000000000000000000000002020200000000,38⟩,
  ⟨[12,10,7],0x108,0x23100505000000000000000000000000003b03020200000000,43⟩,
  ⟨[12,10,8],0x108,0x23100505000000000000000000000000001502020200000000,44⟩,
  ⟨[12,10,9],0xc7,0x120505000000000000000000000000000003020202000000,45⟩,
  ⟨[12,10,10],0x107,0x12120505000000000000000000000000000030020202000000,46⟩,
  ⟨[12,11,7],0x6,0x20202000000,49⟩,
  ⟨[12,11,8],0xc8,0x120505000000000000000000000000000303020202000000,50⟩,
  ⟨[12,11,9],0xc7,0x121005000000000000000000000000000003030202000000,51⟩]
def gateData27 : Array RowGate := #[
  ⟨[12,11,10],0xc7,0x120705000000000000000000000000000015030202000000,52⟩,
  ⟨[12,11,11],0x5,0x302000000,53⟩,
  ⟨[12,12,6],0x6,0x20202000000,56⟩,
  ⟨[12,12,7],0xc7,0x121005000000000000000000000000000003030202000000,57⟩,
  ⟨[12,12,8],0xc7,0x121005000000000000000000000000000003030202000000,58⟩,
  ⟨[12,12,9],0x5,0x302000000,59⟩,
  ⟨[12,12,10],0x5,0x302000000,60⟩,
  ⟨[12,12,11],0x5,0x303000000,61⟩,
  ⟨[12,12,12],0x85,0x1a07000000000000000000000000000000000202000000,62⟩,
  ⟨[12,12,13],0x85,0x3a07000000000000000000000000000000000302020000,63⟩,
  ⟨[12,12,14],0x45,0x7000000000000000000000000000000001502020000,64⟩,
  ⟨[12,12,16],0x45,0xc000000000000000000000000000000000303020000,65⟩,
  ⟨[12,13,13],0x45,0x7000000000000000000000000000000000e03020000,75⟩,
  ⟨[12,13,15],0x45,0xc000000000000000000000000000000000303030000,76⟩,
  ⟨[12,13,17],0x4,0x3030000,77⟩,
  ⟨[12,14,15],0x4,0x3030000,89⟩]
def gateData28 : Array RowGate := #[
  ⟨[12,14,16],0x4,0x3030000,90⟩,
  ⟨[12,15,15],0x4,0xe030000,102⟩,
  ⟨[12,18,12],0x4,0xe030000,142⟩,
  ⟨[13,9,8],0x108,0x16050606000000000000000000000000000202020000000000,36⟩,
  ⟨[13,9,9],0x108,0x23160506000000000000000000000000001502020200000000,37⟩,
  ⟨[13,9,12],0xc7,0x100505000000000000000000000000000002020200000000,38⟩,
  ⟨[13,10,7],0x6,0x20200000000,43⟩,
  ⟨[13,10,8],0x6,0x20200000000,44⟩,
  ⟨[13,10,9],0x6,0x30202000000,45⟩,
  ⟨[13,10,10],0x5,0x202000000,46⟩,
  ⟨[13,11,7],0x6,0x30202000000,49⟩,
  ⟨[13,11,8],0x6,0x30202000000,50⟩,
  ⟨[13,11,9],0x5,0x202000000,51⟩,
  ⟨[13,11,10],0x5,0x202000000,52⟩,
  ⟨[13,11,11],0x5,0x302000000,53⟩,
  ⟨[13,12,6],0x6,0x30202000000,56⟩]
def gateData29 : Array RowGate := #[
  ⟨[13,12,7],0x6,0x30302000000,57⟩,
  ⟨[13,12,8],0x5,0x202000000,58⟩,
  ⟨[13,12,9],0x5,0x302000000,59⟩,
  ⟨[13,12,10],0x5,0x302000000,60⟩,
  ⟨[13,12,11],0x5,0x303000000,61⟩,
  ⟨[13,12,12],0x4,0x3000000,62⟩,
  ⟨[13,13,6],0x6,0x30302000000,68⟩,
  ⟨[13,13,7],0x5,0x302000000,69⟩,
  ⟨[13,13,8],0x5,0x302000000,70⟩,
  ⟨[13,13,9],0x5,0x303020000,71⟩,
  ⟨[13,13,10],0x5,0x1503000000,72⟩,
  ⟨[13,13,11],0x4,0x3020000,73⟩,
  ⟨[13,13,12],0x4,0x2020000,74⟩,
  ⟨[13,13,13],0x45,0x7000000000000000000000000000000002903020000,75⟩,
  ⟨[13,13,17],0x4,0x3030000,77⟩,
  ⟨[13,14,15],0x4,0x3030000,89⟩]
def gateData30 : Array RowGate := #[
  ⟨[13,14,16],0x4,0x3030000,90⟩,
  ⟨[14,9,8],0x6,0x20200000000,36⟩,
  ⟨[14,9,9],0x6,0x20200000000,37⟩,
  ⟨[14,10,7],0x6,0x20202000000,43⟩,
  ⟨[14,10,8],0x6,0x20202000000,44⟩,
  ⟨[14,10,9],0x5,0x202000000,45⟩,
  ⟨[14,10,10],0x5,0x202000000,46⟩,
  ⟨[14,10,15],0x45,0x5000000000000000000000000000000001503000000,48⟩,
  ⟨[14,11,7],0x6,0x30202000000,49⟩,
  ⟨[14,11,8],0x5,0x202000000,50⟩,
  ⟨[14,11,9],0x5,0x302000000,51⟩,
  ⟨[14,11,10],0x5,0x302000000,52⟩,
  ⟨[14,11,11],0x5,0x302000000,53⟩,
  ⟨[14,11,14],0x45,0x5000000000000000000000000000000001503000000,54⟩,
  ⟨[14,11,15],0x44,0x7000000000000000000000000000000000003020000,55⟩,
  ⟨[14,12,6],0x6,0x30202000000,56⟩]
def gateData31 : Array RowGate := #[
  ⟨[14,12,7],0x5,0x302000000,57⟩,
  ⟨[14,12,8],0x5,0x302000000,58⟩,
  ⟨[14,12,9],0x5,0x303000000,59⟩,
  ⟨[14,12,10],0x5,0x302000000,60⟩,
  ⟨[14,12,11],0x4,0x3020000,61⟩,
  ⟨[14,12,12],0x4,0x3020000,62⟩,
  ⟨[14,13,6],0x5,0x302020000,68⟩,
  ⟨[14,13,7],0x5,0x303000000,69⟩,
  ⟨[14,13,8],0x5,0x303000000,70⟩,
  ⟨[14,13,9],0x5,0x303020000,71⟩,
  ⟨[14,13,10],0x4,0x3020000,72⟩,
  ⟨[14,13,11],0x4,0x3020000,73⟩,
  ⟨[14,13,12],0x4,0x3020000,74⟩,
  ⟨[14,13,13],0x4,0x3030000,75⟩,
  ⟨[14,14,5],0x5,0x210e030000,79⟩,
  ⟨[14,14,6],0x5,0xe03020000,80⟩]
def gateData32 : Array RowGate := #[
  ⟨[14,14,7],0x5,0xe03030000,81⟩,
  ⟨[14,14,8],0x5,0xe03020000,82⟩,
  ⟨[14,14,9],0x4,0xe030000,83⟩,
  ⟨[14,14,10],0x4,0xe030000,84⟩,
  ⟨[14,14,11],0x4,0x3030000,85⟩,
  ⟨[14,14,12],0x4,0x3030000,86⟩,
  ⟨[14,14,13],0x4,0x29030000,87⟩,
  ⟨[14,14,14],0x3,0xe0000,88⟩,
  ⟨[15,9,8],0x6,0x20200000000,36⟩,
  ⟨[15,9,9],0x5,0x200000000,37⟩,
  ⟨[15,10,7],0x6,0x30202000000,43⟩,
  ⟨[15,10,8],0x5,0x202000000,44⟩,
  ⟨[15,10,9],0x5,0x202000000,45⟩,
  ⟨[15,10,10],0x5,0x202000000,46⟩,
  ⟨[15,11,7],0x5,0x202000000,49⟩,
  ⟨[15,11,8],0x5,0x202000000,50⟩]
def gateData33 : Array RowGate := #[
  ⟨[15,11,9],0x5,0x302000000,51⟩,
  ⟨[15,11,10],0x5,0x302000000,52⟩,
  ⟨[15,11,11],0x4,0x3000000,53⟩,
  ⟨[15,12,6],0x5,0x202000000,56⟩,
  ⟨[15,12,7],0x5,0x302000000,57⟩,
  ⟨[15,12,8],0x5,0x302000000,58⟩,
  ⟨[15,12,9],0x5,0x303000000,59⟩,
  ⟨[15,12,10],0x4,0x3000000,60⟩,
  ⟨[15,12,11],0x4,0x3020000,61⟩,
  ⟨[15,12,12],0x4,0x3020000,62⟩,
  ⟨[15,13,6],0x5,0x302020000,68⟩,
  ⟨[15,13,7],0x5,0x303020000,69⟩,
  ⟨[15,13,8],0x5,0x303000000,70⟩,
  ⟨[15,13,9],0x4,0x3020000,71⟩,
  ⟨[15,13,10],0x4,0x3020000,72⟩,
  ⟨[15,13,11],0x4,0x3020000,73⟩]
def gateData34 : Array RowGate := #[
  ⟨[15,13,12],0x4,0x3020000,74⟩,
  ⟨[15,13,13],0x1,0x0,75⟩,
  ⟨[15,13,15],0x4,0x29030000,76⟩,
  ⟨[15,14,5],0x5,0x2f0e030000,79⟩,
  ⟨[15,14,6],0x5,0xe03020000,80⟩,
  ⟨[15,14,7],0x1,0x0,81⟩,
  ⟨[15,14,8],0x4,0x3030000,82⟩,
  ⟨[15,14,9],0x4,0xe030000,83⟩,
  ⟨[15,14,10],0x4,0xe030000,84⟩,
  ⟨[15,14,11],0x4,0xe030000,85⟩,
  ⟨[15,14,12],0x1,0x0,86⟩,
  ⟨[15,14,13],0x1,0x0,87⟩,
  ⟨[15,14,14],0x1,0x0,88⟩,
  ⟨[15,15,5],0x1,0x0,92⟩,
  ⟨[15,15,6],0x1,0x0,93⟩,
  ⟨[15,15,7],0x4,0x2f0e0000,94⟩]
def gateData35 : Array RowGate := #[
  ⟨[15,15,8],0x4,0x210e0000,95⟩,
  ⟨[15,15,9],0x4,0xe0e0000,96⟩,
  ⟨[15,15,10],0x4,0xe030000,97⟩,
  ⟨[15,15,11],0x1,0x0,98⟩,
  ⟨[15,15,12],0x1,0x0,99⟩,
  ⟨[15,15,13],0x1,0x0,100⟩,
  ⟨[15,15,14],0x1,0x0,101⟩,
  ⟨[15,15,15],0x1,0x0,102⟩,
  ⟨[15,15,19],0x2,0x200,104⟩,
  ⟨[15,15,20],0x2,0x300,105⟩,
  ⟨[15,16,18],0x2,0x200,118⟩,
  ⟨[15,16,19],0x2,0x200,119⟩,
  ⟨[15,17,17],0x2,0x200,132⟩,
  ⟨[15,17,18],0x2,0x300,133⟩,
  ⟨[16,9,8],0x5,0x200000000,36⟩,
  ⟨[16,9,9],0x5,0x200000000,37⟩]
def gateData36 : Array RowGate := #[
  ⟨[16,10,7],0x5,0x202000000,43⟩,
  ⟨[16,10,8],0x5,0x202000000,44⟩,
  ⟨[16,10,9],0x5,0x302000000,45⟩,
  ⟨[16,10,10],0x5,0x202000000,46⟩,
  ⟨[16,11,7],0x5,0x302000000,49⟩,
  ⟨[16,11,8],0x5,0x302000000,50⟩,
  ⟨[16,11,9],0x5,0x302000000,51⟩,
  ⟨[16,11,10],0x4,0x2000000,52⟩,
  ⟨[16,11,11],0x4,0x3000000,53⟩,
  ⟨[16,12,6],0x5,0x302000000,56⟩,
  ⟨[16,12,7],0x5,0x303000000,57⟩,
  ⟨[16,12,8],0x5,0x302000000,58⟩,
  ⟨[16,12,9],0x4,0x3020000,59⟩,
  ⟨[16,12,10],0x4,0x3000000,60⟩,
  ⟨[16,12,11],0x1,0x0,61⟩,
  ⟨[16,12,12],0x1,0x0,62⟩]
def gateData37 : Array RowGate := #[
  ⟨[16,13,6],0x5,0x303020000,68⟩,
  ⟨[16,13,7],0x5,0x303020000,69⟩,
  ⟨[16,13,8],0x4,0x3020000,70⟩,
  ⟨[16,13,9],0x4,0x3020000,71⟩,
  ⟨[16,13,10],0x1,0x0,72⟩,
  ⟨[16,13,11],0x1,0x0,73⟩,
  ⟨[16,13,12],0x1,0x0,74⟩,
  ⟨[16,13,13],0x1,0x0,75⟩,
  ⟨[16,14,5],0x1,0x0,79⟩,
  ⟨[16,14,6],0x5,0xe03020000,80⟩,
  ⟨[16,14,7],0x4,0xe030000,81⟩,
  ⟨[16,14,8],0x4,0xe030000,82⟩,
  ⟨[16,14,9],0x1,0x0,83⟩,
  ⟨[16,14,10],0x1,0x0,84⟩,
  ⟨[16,14,11],0x1,0x0,85⟩,
  ⟨[16,14,12],0x1,0x0,86⟩]
def gateData38 : Array RowGate := #[
  ⟨[16,14,13],0x1,0x0,87⟩,
  ⟨[16,14,14],0x1,0x0,88⟩,
  ⟨[16,15,5],0x1,0x0,92⟩,
  ⟨[16,15,6],0x4,0xe0e0000,93⟩,
  ⟨[16,15,7],0x1,0x0,94⟩,
  ⟨[16,15,8],0x1,0x0,95⟩,
  ⟨[16,15,9],0x1,0x0,96⟩,
  ⟨[16,15,10],0x1,0x0,97⟩,
  ⟨[16,15,11],0x1,0x0,98⟩,
  ⟨[16,15,12],0x1,0x0,99⟩,
  ⟨[16,15,13],0x1,0x0,100⟩,
  ⟨[16,15,14],0x1,0x0,101⟩,
  ⟨[16,15,15],0x1,0x0,102⟩,
  ⟨[16,16,5],0x4,0x210e0000,106⟩,
  ⟨[16,16,6],0x4,0x210e0000,107⟩,
  ⟨[16,16,7],0x1,0x0,108⟩]
def gateData39 : Array RowGate := #[
  ⟨[16,16,8],0x1,0x0,109⟩,
  ⟨[16,16,9],0x1,0x0,110⟩,
  ⟨[16,16,10],0x1,0x0,111⟩,
  ⟨[16,16,11],0x1,0x0,112⟩,
  ⟨[16,16,12],0x1,0x0,113⟩,
  ⟨[16,16,13],0x1,0x0,114⟩,
  ⟨[16,16,14],0x1,0x0,115⟩,
  ⟨[16,16,15],0x1,0x0,116⟩,
  ⟨[16,16,16],0x2,0x0,117⟩,
  ⟨[16,16,18],0x2,0x200,118⟩,
  ⟨[16,16,19],0x2,0x200,119⟩,
  ⟨[16,17,17],0x2,0x200,132⟩,
  ⟨[16,17,18],0x2,0x300,133⟩,
  ⟨[17,9,8],0x5,0x200000000,36⟩,
  ⟨[17,9,9],0x5,0x200000000,37⟩,
  ⟨[17,10,7],0x5,0x202000000,43⟩]
def gateData40 : Array RowGate := #[
  ⟨[17,10,8],0x5,0x202000000,44⟩,
  ⟨[17,10,9],0x5,0x302000000,45⟩,
  ⟨[17,10,10],0x1,0x0,46⟩,
  ⟨[17,11,7],0x5,0x302000000,49⟩,
  ⟨[17,11,8],0x5,0x302000000,50⟩,
  ⟨[17,11,9],0x1,0x0,51⟩,
  ⟨[17,11,10],0x1,0x0,52⟩,
  ⟨[17,11,11],0x1,0x0,53⟩,
  ⟨[17,12,6],0x5,0x302000000,56⟩,
  ⟨[17,12,7],0x5,0x303000000,57⟩,
  ⟨[17,12,8],0x1,0x0,58⟩,
  ⟨[17,12,9],0x1,0x0,59⟩,
  ⟨[17,12,10],0x1,0x0,60⟩,
  ⟨[17,12,11],0x1,0x0,61⟩,
  ⟨[17,12,12],0x1,0x0,62⟩,
  ⟨[17,13,6],0x5,0xe03020000,68⟩]
def gateData41 : Array RowGate := #[
  ⟨[17,13,7],0x1,0x0,69⟩,
  ⟨[17,13,8],0x1,0x0,70⟩,
  ⟨[17,13,9],0x1,0x0,71⟩,
  ⟨[17,13,10],0x1,0x0,72⟩,
  ⟨[17,13,11],0x1,0x0,73⟩,
  ⟨[17,13,12],0x1,0x0,74⟩,
  ⟨[17,13,13],0x1,0x0,75⟩,
  ⟨[17,14,5],0x1,0x0,79⟩,
  ⟨[17,14,6],0x1,0x0,80⟩,
  ⟨[17,14,7],0x1,0x0,81⟩,
  ⟨[17,14,8],0x1,0x0,82⟩,
  ⟨[17,14,9],0x1,0x0,83⟩,
  ⟨[17,14,10],0x1,0x0,84⟩,
  ⟨[17,14,11],0x1,0x0,85⟩,
  ⟨[17,14,12],0x1,0x0,86⟩,
  ⟨[17,14,13],0x1,0x0,87⟩]
def gateData42 : Array RowGate := #[
  ⟨[17,14,14],0x1,0x0,88⟩,
  ⟨[17,15,5],0x1,0x0,92⟩,
  ⟨[17,15,6],0x1,0x0,93⟩,
  ⟨[17,15,7],0x1,0x0,94⟩,
  ⟨[17,15,8],0x1,0x0,95⟩,
  ⟨[17,15,9],0x1,0x0,96⟩,
  ⟨[17,15,10],0x1,0x0,97⟩,
  ⟨[17,15,11],0x1,0x0,98⟩,
  ⟨[17,15,12],0x1,0x0,99⟩,
  ⟨[17,15,13],0x1,0x0,100⟩,
  ⟨[17,15,14],0x1,0x0,101⟩,
  ⟨[17,15,15],0x1,0x0,102⟩,
  ⟨[17,16,5],0x1,0x0,106⟩,
  ⟨[17,16,6],0x1,0x0,107⟩,
  ⟨[17,16,7],0x1,0x0,108⟩,
  ⟨[17,16,8],0x1,0x0,109⟩]
def gateData43 : Array RowGate := #[
  ⟨[17,16,9],0x1,0x0,110⟩,
  ⟨[17,16,10],0x1,0x0,111⟩,
  ⟨[17,16,11],0x1,0x0,112⟩,
  ⟨[17,16,12],0x1,0x0,113⟩,
  ⟨[17,16,13],0x1,0x0,114⟩,
  ⟨[17,16,14],0x1,0x0,115⟩,
  ⟨[17,16,15],0x1,0x0,116⟩,
  ⟨[17,16,16],0x1,0x0,117⟩,
  ⟨[17,17,5],0x1,0x0,120⟩,
  ⟨[17,17,6],0x1,0x0,121⟩,
  ⟨[17,17,7],0x1,0x0,122⟩,
  ⟨[17,17,8],0x1,0x0,123⟩,
  ⟨[17,17,9],0x1,0x0,124⟩,
  ⟨[17,17,10],0x1,0x0,125⟩,
  ⟨[17,17,11],0x1,0x0,126⟩,
  ⟨[17,17,12],0x1,0x0,127⟩]
def gateData44 : Array RowGate := #[
  ⟨[17,17,13],0x1,0x0,128⟩,
  ⟨[17,17,14],0x1,0x0,129⟩,
  ⟨[17,17,15],0x1,0x0,130⟩,
  ⟨[17,17,16],0x1,0x0,131⟩,
  ⟨[17,17,17],0x2,0x200,132⟩,
  ⟨[18,9,8],0x1,0x0,36⟩,
  ⟨[18,9,9],0x1,0x0,37⟩,
  ⟨[18,10,7],0x1,0x0,43⟩,
  ⟨[18,10,8],0x1,0x0,44⟩,
  ⟨[18,10,9],0x1,0x0,45⟩,
  ⟨[18,10,10],0x1,0x0,46⟩,
  ⟨[18,11,7],0x1,0x0,49⟩,
  ⟨[18,11,8],0x1,0x0,50⟩,
  ⟨[18,11,9],0x1,0x0,51⟩,
  ⟨[18,11,10],0x1,0x0,52⟩,
  ⟨[18,11,11],0x1,0x0,53⟩]
def gateData45 : Array RowGate := #[
  ⟨[18,12,6],0x1,0x0,56⟩,
  ⟨[18,12,7],0x1,0x0,57⟩,
  ⟨[18,12,8],0x1,0x0,58⟩,
  ⟨[18,12,9],0x1,0x0,59⟩,
  ⟨[18,12,10],0x1,0x0,60⟩,
  ⟨[18,12,11],0x1,0x0,61⟩,
  ⟨[18,12,12],0x1,0x0,62⟩,
  ⟨[18,13,6],0x1,0x0,68⟩,
  ⟨[18,13,7],0x1,0x0,69⟩,
  ⟨[18,13,8],0x1,0x0,70⟩,
  ⟨[18,13,9],0x1,0x0,71⟩,
  ⟨[18,13,10],0x1,0x0,72⟩,
  ⟨[18,13,11],0x1,0x0,73⟩,
  ⟨[18,13,12],0x1,0x0,74⟩,
  ⟨[18,13,13],0x1,0x0,75⟩,
  ⟨[18,14,5],0x1,0x0,79⟩]
def gateData46 : Array RowGate := #[
  ⟨[18,14,6],0x1,0x0,80⟩,
  ⟨[18,14,7],0x1,0x0,81⟩,
  ⟨[18,14,8],0x1,0x0,82⟩,
  ⟨[18,14,9],0x1,0x0,83⟩,
  ⟨[18,14,10],0x1,0x0,84⟩,
  ⟨[18,14,11],0x1,0x0,85⟩,
  ⟨[18,14,12],0x1,0x0,86⟩,
  ⟨[18,14,13],0x1,0x0,87⟩,
  ⟨[18,14,14],0x1,0x0,88⟩,
  ⟨[18,15,5],0x1,0x0,92⟩,
  ⟨[18,15,6],0x1,0x0,93⟩,
  ⟨[18,15,7],0x1,0x0,94⟩,
  ⟨[18,15,8],0x1,0x0,95⟩,
  ⟨[18,15,9],0x1,0x0,96⟩,
  ⟨[18,15,10],0x1,0x0,97⟩,
  ⟨[18,15,11],0x1,0x0,98⟩]
def gateData47 : Array RowGate := #[
  ⟨[18,15,12],0x1,0x0,99⟩,
  ⟨[18,15,13],0x1,0x0,100⟩,
  ⟨[18,15,14],0x1,0x0,101⟩,
  ⟨[18,15,15],0x1,0x0,102⟩,
  ⟨[18,16,5],0x1,0x0,106⟩,
  ⟨[18,16,6],0x1,0x0,107⟩,
  ⟨[18,16,7],0x1,0x0,108⟩,
  ⟨[18,16,8],0x1,0x0,109⟩,
  ⟨[18,16,9],0x1,0x0,110⟩,
  ⟨[18,16,10],0x1,0x0,111⟩,
  ⟨[18,16,11],0x1,0x0,112⟩,
  ⟨[18,16,12],0x1,0x0,113⟩,
  ⟨[18,16,13],0x1,0x0,114⟩,
  ⟨[18,16,14],0x1,0x0,115⟩,
  ⟨[18,16,15],0x1,0x0,116⟩,
  ⟨[18,16,16],0x1,0x0,117⟩]
def gateData48 : Array RowGate := #[
  ⟨[18,17,5],0x1,0x0,120⟩,
  ⟨[18,17,6],0x1,0x0,121⟩,
  ⟨[18,17,7],0x1,0x0,122⟩,
  ⟨[18,17,8],0x1,0x0,123⟩,
  ⟨[18,17,9],0x1,0x0,124⟩,
  ⟨[18,17,10],0x1,0x0,125⟩,
  ⟨[18,17,11],0x1,0x0,126⟩,
  ⟨[18,17,12],0x1,0x0,127⟩,
  ⟨[18,17,13],0x1,0x0,128⟩,
  ⟨[18,17,14],0x1,0x0,129⟩,
  ⟨[18,17,15],0x1,0x0,130⟩,
  ⟨[18,17,16],0x1,0x0,131⟩,
  ⟨[18,17,17],0x1,0x0,132⟩,
  ⟨[18,18,4],0x1,0x0,134⟩,
  ⟨[18,18,5],0x1,0x0,135⟩,
  ⟨[18,18,6],0x1,0x0,136⟩]
def gateData49 : Array RowGate := #[
  ⟨[18,18,7],0x1,0x0,137⟩,
  ⟨[18,18,8],0x1,0x0,138⟩,
  ⟨[18,18,9],0x1,0x0,139⟩,
  ⟨[18,18,10],0x1,0x0,140⟩,
  ⟨[18,18,11],0x1,0x0,141⟩,
  ⟨[18,18,12],0x1,0x0,142⟩,
  ⟨[18,18,13],0x1,0x0,143⟩,
  ⟨[18,18,14],0x1,0x0,144⟩,
  ⟨[18,18,15],0x1,0x0,145⟩,
  ⟨[18,18,16],0x1,0x0,146⟩,
  ⟨[19,9,8],0x1,0x0,36⟩,
  ⟨[19,9,9],0x1,0x0,37⟩,
  ⟨[19,10,7],0x1,0x0,43⟩,
  ⟨[19,10,8],0x1,0x0,44⟩,
  ⟨[19,10,9],0x1,0x0,45⟩,
  ⟨[19,10,10],0x1,0x0,46⟩]
def gateData50 : Array RowGate := #[
  ⟨[19,11,7],0x1,0x0,49⟩,
  ⟨[19,11,8],0x1,0x0,50⟩,
  ⟨[19,11,9],0x1,0x0,51⟩,
  ⟨[19,11,10],0x1,0x0,52⟩,
  ⟨[19,11,11],0x1,0x0,53⟩,
  ⟨[19,12,6],0x1,0x0,56⟩,
  ⟨[19,12,7],0x1,0x0,57⟩,
  ⟨[19,12,8],0x1,0x0,58⟩,
  ⟨[19,12,9],0x1,0x0,59⟩,
  ⟨[19,12,10],0x1,0x0,60⟩,
  ⟨[19,12,11],0x1,0x0,61⟩,
  ⟨[19,12,12],0x1,0x0,62⟩,
  ⟨[19,13,6],0x1,0x0,68⟩,
  ⟨[19,13,7],0x1,0x0,69⟩,
  ⟨[19,13,8],0x1,0x0,70⟩,
  ⟨[19,13,9],0x1,0x0,71⟩]
def gateData51 : Array RowGate := #[
  ⟨[19,13,10],0x1,0x0,72⟩,
  ⟨[19,13,11],0x1,0x0,73⟩,
  ⟨[19,13,12],0x1,0x0,74⟩,
  ⟨[19,13,13],0x1,0x0,75⟩,
  ⟨[19,14,5],0x1,0x0,79⟩,
  ⟨[19,14,6],0x1,0x0,80⟩,
  ⟨[19,14,7],0x1,0x0,81⟩,
  ⟨[19,14,8],0x1,0x0,82⟩,
  ⟨[19,14,9],0x1,0x0,83⟩,
  ⟨[19,14,10],0x1,0x0,84⟩,
  ⟨[19,14,11],0x1,0x0,85⟩,
  ⟨[19,14,12],0x1,0x0,86⟩,
  ⟨[19,14,13],0x1,0x0,87⟩,
  ⟨[19,14,14],0x1,0x0,88⟩,
  ⟨[19,15,5],0x1,0x0,92⟩,
  ⟨[19,15,6],0x1,0x0,93⟩]
def gateData52 : Array RowGate := #[
  ⟨[19,15,7],0x1,0x0,94⟩,
  ⟨[19,15,8],0x1,0x0,95⟩,
  ⟨[19,15,9],0x1,0x0,96⟩,
  ⟨[19,15,10],0x1,0x0,97⟩,
  ⟨[19,15,11],0x1,0x0,98⟩,
  ⟨[19,15,12],0x1,0x0,99⟩,
  ⟨[19,15,13],0x1,0x0,100⟩,
  ⟨[19,15,14],0x1,0x0,101⟩,
  ⟨[19,15,15],0x1,0x0,102⟩,
  ⟨[19,16,5],0x1,0x0,106⟩,
  ⟨[19,16,6],0x1,0x0,107⟩,
  ⟨[19,16,7],0x1,0x0,108⟩,
  ⟨[19,16,8],0x1,0x0,109⟩,
  ⟨[19,16,9],0x1,0x0,110⟩,
  ⟨[19,16,10],0x1,0x0,111⟩,
  ⟨[19,16,11],0x1,0x0,112⟩]
def gateData53 : Array RowGate := #[
  ⟨[19,16,12],0x1,0x0,113⟩,
  ⟨[19,16,13],0x1,0x0,114⟩,
  ⟨[19,16,14],0x1,0x0,115⟩,
  ⟨[19,16,15],0x1,0x0,116⟩,
  ⟨[19,16,16],0x1,0x0,117⟩,
  ⟨[19,17,5],0x1,0x0,120⟩,
  ⟨[19,17,6],0x1,0x0,121⟩,
  ⟨[19,17,7],0x1,0x0,122⟩,
  ⟨[19,17,8],0x1,0x0,123⟩,
  ⟨[19,17,9],0x1,0x0,124⟩,
  ⟨[19,17,10],0x1,0x0,125⟩,
  ⟨[19,17,11],0x1,0x0,126⟩,
  ⟨[19,17,12],0x1,0x0,127⟩,
  ⟨[19,17,13],0x1,0x0,128⟩,
  ⟨[19,17,14],0x1,0x0,129⟩,
  ⟨[19,17,15],0x1,0x0,130⟩]
def gateData54 : Array RowGate := #[
  ⟨[19,18,4],0x1,0x0,134⟩,
  ⟨[19,18,5],0x1,0x0,135⟩,
  ⟨[19,18,6],0x1,0x0,136⟩,
  ⟨[19,18,7],0x1,0x0,137⟩,
  ⟨[19,18,8],0x1,0x0,138⟩,
  ⟨[19,18,9],0x1,0x0,139⟩,
  ⟨[19,18,10],0x1,0x0,140⟩,
  ⟨[19,18,11],0x1,0x0,141⟩,
  ⟨[19,18,12],0x1,0x0,142⟩,
  ⟨[19,18,13],0x1,0x0,143⟩,
  ⟨[19,18,14],0x1,0x0,144⟩,
  ⟨[19,19,4],0x1,0x0,149⟩,
  ⟨[19,19,5],0x1,0x0,150⟩,
  ⟨[19,19,6],0x1,0x0,151⟩,
  ⟨[19,19,7],0x1,0x0,152⟩,
  ⟨[19,19,8],0x1,0x0,153⟩]
def gateData55 : Array RowGate := #[
  ⟨[19,19,9],0x1,0x0,154⟩,
  ⟨[19,19,10],0x1,0x0,155⟩,
  ⟨[19,19,11],0x1,0x0,156⟩,
  ⟨[19,19,12],0x1,0x0,157⟩,
  ⟨[19,19,13],0x1,0x0,158⟩,
  ⟨[20,9,8],0x1,0x0,36⟩,
  ⟨[20,9,9],0x1,0x0,37⟩,
  ⟨[20,10,7],0x1,0x0,43⟩,
  ⟨[20,10,8],0x1,0x0,44⟩,
  ⟨[20,10,9],0x1,0x0,45⟩,
  ⟨[20,10,10],0x1,0x0,46⟩,
  ⟨[20,11,7],0x1,0x0,49⟩,
  ⟨[20,11,8],0x1,0x0,50⟩,
  ⟨[20,11,9],0x1,0x0,51⟩,
  ⟨[20,11,10],0x1,0x0,52⟩,
  ⟨[20,11,11],0x1,0x0,53⟩]
def gateData56 : Array RowGate := #[
  ⟨[20,12,6],0x1,0x0,56⟩,
  ⟨[20,12,7],0x1,0x0,57⟩,
  ⟨[20,12,8],0x1,0x0,58⟩,
  ⟨[20,12,9],0x1,0x0,59⟩,
  ⟨[20,12,10],0x1,0x0,60⟩,
  ⟨[20,12,11],0x1,0x0,61⟩,
  ⟨[20,12,12],0x1,0x0,62⟩,
  ⟨[20,13,6],0x1,0x0,68⟩,
  ⟨[20,13,7],0x1,0x0,69⟩,
  ⟨[20,13,8],0x1,0x0,70⟩,
  ⟨[20,13,9],0x1,0x0,71⟩,
  ⟨[20,13,10],0x1,0x0,72⟩,
  ⟨[20,13,11],0x1,0x0,73⟩,
  ⟨[20,13,12],0x1,0x0,74⟩,
  ⟨[20,13,13],0x1,0x0,75⟩,
  ⟨[20,14,5],0x1,0x0,79⟩]
def gateData57 : Array RowGate := #[
  ⟨[20,14,6],0x1,0x0,80⟩,
  ⟨[20,14,7],0x1,0x0,81⟩,
  ⟨[20,14,8],0x1,0x0,82⟩,
  ⟨[20,14,9],0x1,0x0,83⟩,
  ⟨[20,14,10],0x1,0x0,84⟩,
  ⟨[20,14,11],0x1,0x0,85⟩,
  ⟨[20,14,12],0x1,0x0,86⟩,
  ⟨[20,14,13],0x1,0x0,87⟩,
  ⟨[20,14,14],0x1,0x0,88⟩,
  ⟨[20,15,5],0x1,0x0,92⟩,
  ⟨[20,15,6],0x1,0x0,93⟩,
  ⟨[20,15,7],0x1,0x0,94⟩,
  ⟨[20,15,8],0x1,0x0,95⟩,
  ⟨[20,15,9],0x1,0x0,96⟩,
  ⟨[20,15,10],0x1,0x0,97⟩,
  ⟨[20,15,11],0x1,0x0,98⟩]
def gateData58 : Array RowGate := #[
  ⟨[20,15,12],0x1,0x0,99⟩,
  ⟨[20,15,13],0x1,0x0,100⟩,
  ⟨[20,15,14],0x1,0x0,101⟩,
  ⟨[20,15,15],0x1,0x0,102⟩,
  ⟨[20,16,5],0x1,0x0,106⟩,
  ⟨[20,16,6],0x1,0x0,107⟩,
  ⟨[20,16,7],0x1,0x0,108⟩,
  ⟨[20,16,8],0x1,0x0,109⟩,
  ⟨[20,16,9],0x1,0x0,110⟩,
  ⟨[20,16,10],0x1,0x0,111⟩,
  ⟨[20,16,11],0x1,0x0,112⟩,
  ⟨[20,16,12],0x1,0x0,113⟩,
  ⟨[20,16,13],0x1,0x0,114⟩,
  ⟨[20,16,14],0x1,0x0,115⟩,
  ⟨[20,17,5],0x1,0x0,120⟩,
  ⟨[20,17,6],0x1,0x0,121⟩]
def gateData59 : Array RowGate := #[
  ⟨[20,17,7],0x1,0x0,122⟩,
  ⟨[20,17,8],0x1,0x0,123⟩,
  ⟨[20,17,9],0x1,0x0,124⟩,
  ⟨[20,17,10],0x1,0x0,125⟩,
  ⟨[20,17,11],0x1,0x0,126⟩,
  ⟨[20,17,12],0x1,0x0,127⟩,
  ⟨[20,17,13],0x1,0x0,128⟩,
  ⟨[20,18,4],0x1,0x0,134⟩,
  ⟨[20,18,5],0x1,0x0,135⟩,
  ⟨[20,18,6],0x1,0x0,136⟩,
  ⟨[20,18,7],0x1,0x0,137⟩,
  ⟨[20,18,8],0x1,0x0,138⟩,
  ⟨[20,18,9],0x1,0x0,139⟩,
  ⟨[20,18,10],0x1,0x0,140⟩,
  ⟨[20,18,11],0x1,0x0,141⟩,
  ⟨[20,18,12],0x1,0x0,142⟩]
def gateData60 : Array RowGate := #[
  ⟨[20,19,4],0x1,0x0,149⟩,
  ⟨[20,19,5],0x1,0x0,150⟩,
  ⟨[20,19,6],0x1,0x0,151⟩,
  ⟨[20,19,7],0x1,0x0,152⟩,
  ⟨[20,19,8],0x1,0x0,153⟩,
  ⟨[20,19,9],0x1,0x0,154⟩,
  ⟨[20,19,10],0x1,0x0,155⟩,
  ⟨[20,19,11],0x1,0x0,156⟩,
  ⟨[20,20,4],0x1,0x0,165⟩,
  ⟨[20,20,5],0x1,0x0,166⟩,
  ⟨[20,20,6],0x1,0x0,167⟩,
  ⟨[20,20,7],0x1,0x0,168⟩,
  ⟨[20,20,8],0x1,0x0,169⟩,
  ⟨[20,20,9],0x1,0x0,170⟩,
  ⟨[20,20,10],0x1,0x0,171⟩,
  ⟨[21,9,8],0x1,0x0,36⟩]
def gateData61 : Array RowGate := #[
  ⟨[21,9,9],0x1,0x0,37⟩,
  ⟨[21,10,7],0x1,0x0,43⟩,
  ⟨[21,10,8],0x1,0x0,44⟩,
  ⟨[21,10,9],0x1,0x0,45⟩,
  ⟨[21,10,10],0x1,0x0,46⟩,
  ⟨[21,11,7],0x1,0x0,49⟩,
  ⟨[21,11,8],0x1,0x0,50⟩,
  ⟨[21,11,9],0x1,0x0,51⟩,
  ⟨[21,11,10],0x1,0x0,52⟩,
  ⟨[21,11,11],0x1,0x0,53⟩,
  ⟨[21,12,6],0x1,0x0,56⟩,
  ⟨[21,12,7],0x1,0x0,57⟩,
  ⟨[21,12,8],0x1,0x0,58⟩,
  ⟨[21,12,9],0x1,0x0,59⟩,
  ⟨[21,12,10],0x1,0x0,60⟩,
  ⟨[21,12,11],0x1,0x0,61⟩]
def gateData62 : Array RowGate := #[
  ⟨[21,12,12],0x1,0x0,62⟩,
  ⟨[21,13,6],0x1,0x0,68⟩,
  ⟨[21,13,7],0x1,0x0,69⟩,
  ⟨[21,13,8],0x1,0x0,70⟩,
  ⟨[21,13,9],0x1,0x0,71⟩,
  ⟨[21,13,10],0x1,0x0,72⟩,
  ⟨[21,13,11],0x1,0x0,73⟩,
  ⟨[21,13,12],0x1,0x0,74⟩,
  ⟨[21,13,13],0x1,0x0,75⟩,
  ⟨[21,14,5],0x1,0x0,79⟩,
  ⟨[21,14,6],0x1,0x0,80⟩,
  ⟨[21,14,7],0x1,0x0,81⟩,
  ⟨[21,14,8],0x1,0x0,82⟩,
  ⟨[21,14,9],0x1,0x0,83⟩,
  ⟨[21,14,10],0x1,0x0,84⟩,
  ⟨[21,14,11],0x1,0x0,85⟩]
def gateData63 : Array RowGate := #[
  ⟨[21,14,12],0x1,0x0,86⟩,
  ⟨[21,14,13],0x1,0x0,87⟩,
  ⟨[21,14,14],0x1,0x0,88⟩,
  ⟨[21,15,5],0x1,0x0,92⟩,
  ⟨[21,15,6],0x1,0x0,93⟩,
  ⟨[21,15,7],0x1,0x0,94⟩,
  ⟨[21,15,8],0x1,0x0,95⟩,
  ⟨[21,15,9],0x1,0x0,96⟩,
  ⟨[21,15,10],0x1,0x0,97⟩,
  ⟨[21,15,11],0x1,0x0,98⟩,
  ⟨[21,15,12],0x1,0x0,99⟩,
  ⟨[21,15,13],0x1,0x0,100⟩,
  ⟨[21,16,5],0x1,0x0,106⟩,
  ⟨[21,16,6],0x1,0x0,107⟩,
  ⟨[21,16,7],0x1,0x0,108⟩,
  ⟨[21,16,8],0x1,0x0,109⟩]
def gateData64 : Array RowGate := #[
  ⟨[21,16,9],0x1,0x0,110⟩,
  ⟨[21,16,10],0x1,0x0,111⟩,
  ⟨[21,16,11],0x1,0x0,112⟩,
  ⟨[21,16,12],0x1,0x0,113⟩,
  ⟨[21,17,5],0x1,0x0,120⟩,
  ⟨[21,17,6],0x1,0x0,121⟩,
  ⟨[21,17,7],0x1,0x0,122⟩,
  ⟨[21,17,8],0x1,0x0,123⟩,
  ⟨[21,17,9],0x1,0x0,124⟩,
  ⟨[21,17,10],0x1,0x0,125⟩,
  ⟨[21,17,11],0x1,0x0,126⟩,
  ⟨[21,18,4],0x1,0x0,134⟩,
  ⟨[21,18,5],0x1,0x0,135⟩,
  ⟨[21,18,6],0x1,0x0,136⟩,
  ⟨[21,18,7],0x1,0x0,137⟩,
  ⟨[21,18,8],0x1,0x0,138⟩]
def gateData65 : Array RowGate := #[
  ⟨[21,18,9],0x1,0x0,139⟩,
  ⟨[21,18,10],0x1,0x0,140⟩,
  ⟨[21,19,4],0x1,0x0,149⟩,
  ⟨[21,19,5],0x1,0x0,150⟩,
  ⟨[21,19,6],0x1,0x0,151⟩,
  ⟨[21,19,7],0x1,0x0,152⟩,
  ⟨[21,19,8],0x1,0x0,153⟩,
  ⟨[21,19,9],0x1,0x0,154⟩,
  ⟨[21,20,4],0x1,0x0,165⟩,
  ⟨[21,20,5],0x1,0x0,166⟩,
  ⟨[21,20,6],0x1,0x0,167⟩,
  ⟨[21,20,7],0x1,0x0,168⟩,
  ⟨[21,20,8],0x1,0x0,169⟩,
  ⟨[21,21,4],0x1,0x0,182⟩,
  ⟨[21,21,5],0x1,0x0,183⟩,
  ⟨[21,21,6],0x1,0x0,184⟩]
def gateData66 : Array RowGate := #[
  ⟨[21,21,7],0x1,0x0,185⟩,
  ⟨[22,9,8],0x1,0x0,36⟩,
  ⟨[22,9,9],0x1,0x0,37⟩,
  ⟨[22,10,7],0x1,0x0,43⟩,
  ⟨[22,10,8],0x1,0x0,44⟩,
  ⟨[22,10,9],0x1,0x0,45⟩,
  ⟨[22,10,10],0x1,0x0,46⟩,
  ⟨[22,11,7],0x1,0x0,49⟩,
  ⟨[22,11,8],0x1,0x0,50⟩,
  ⟨[22,11,9],0x1,0x0,51⟩,
  ⟨[22,11,10],0x1,0x0,52⟩,
  ⟨[22,11,11],0x1,0x0,53⟩,
  ⟨[22,12,6],0x1,0x0,56⟩,
  ⟨[22,12,7],0x1,0x0,57⟩,
  ⟨[22,12,8],0x1,0x0,58⟩,
  ⟨[22,12,9],0x1,0x0,59⟩]
def gateData67 : Array RowGate := #[
  ⟨[22,12,10],0x1,0x0,60⟩,
  ⟨[22,12,11],0x1,0x0,61⟩,
  ⟨[22,12,12],0x1,0x0,62⟩,
  ⟨[22,13,6],0x1,0x0,68⟩,
  ⟨[22,13,7],0x1,0x0,69⟩,
  ⟨[22,13,8],0x1,0x0,70⟩,
  ⟨[22,13,9],0x1,0x0,71⟩,
  ⟨[22,13,10],0x1,0x0,72⟩,
  ⟨[22,13,11],0x1,0x0,73⟩,
  ⟨[22,13,12],0x1,0x0,74⟩,
  ⟨[22,13,13],0x1,0x0,75⟩,
  ⟨[22,14,5],0x1,0x0,79⟩,
  ⟨[22,14,6],0x1,0x0,80⟩,
  ⟨[22,14,7],0x1,0x0,81⟩,
  ⟨[22,14,8],0x1,0x0,82⟩,
  ⟨[22,14,9],0x1,0x0,83⟩]
def gateData68 : Array RowGate := #[
  ⟨[22,14,10],0x1,0x0,84⟩,
  ⟨[22,14,11],0x1,0x0,85⟩,
  ⟨[22,14,12],0x1,0x0,86⟩,
  ⟨[22,15,5],0x1,0x0,92⟩,
  ⟨[22,15,6],0x1,0x0,93⟩,
  ⟨[22,15,7],0x1,0x0,94⟩,
  ⟨[22,15,8],0x1,0x0,95⟩,
  ⟨[22,15,9],0x1,0x0,96⟩,
  ⟨[22,15,10],0x1,0x0,97⟩,
  ⟨[22,15,11],0x1,0x0,98⟩,
  ⟨[22,16,5],0x1,0x0,106⟩,
  ⟨[22,16,6],0x1,0x0,107⟩,
  ⟨[22,16,7],0x1,0x0,108⟩,
  ⟨[22,16,8],0x1,0x0,109⟩,
  ⟨[22,16,9],0x1,0x0,110⟩,
  ⟨[22,16,10],0x1,0x0,111⟩]
def gateData69 : Array RowGate := #[
  ⟨[22,17,5],0x1,0x0,120⟩,
  ⟨[22,17,6],0x1,0x0,121⟩,
  ⟨[22,17,7],0x1,0x0,122⟩,
  ⟨[22,17,8],0x1,0x0,123⟩,
  ⟨[22,17,9],0x1,0x0,124⟩,
  ⟨[22,18,4],0x1,0x0,134⟩,
  ⟨[22,18,5],0x1,0x0,135⟩,
  ⟨[22,18,6],0x1,0x0,136⟩,
  ⟨[22,18,7],0x1,0x0,137⟩,
  ⟨[22,18,8],0x1,0x0,138⟩,
  ⟨[22,19,4],0x1,0x0,149⟩,
  ⟨[22,19,5],0x1,0x0,150⟩,
  ⟨[22,19,6],0x1,0x0,151⟩,
  ⟨[22,19,7],0x1,0x0,152⟩,
  ⟨[22,20,4],0x1,0x0,165⟩,
  ⟨[22,20,5],0x1,0x0,166⟩]
def gateData70 : Array RowGate := #[
  ⟨[22,20,6],0x1,0x0,167⟩,
  ⟨[22,21,4],0x1,0x0,182⟩,
  ⟨[22,21,5],0x1,0x0,183⟩,
  ⟨[22,22,4],0x1,0x0,200⟩,
  ⟨[23,9,8],0x1,0x0,36⟩,
  ⟨[23,9,9],0x1,0x0,37⟩,
  ⟨[23,10,7],0x1,0x0,43⟩,
  ⟨[23,10,8],0x1,0x0,44⟩,
  ⟨[23,10,9],0x1,0x0,45⟩,
  ⟨[23,10,10],0x1,0x0,46⟩,
  ⟨[23,11,7],0x1,0x0,49⟩,
  ⟨[23,11,8],0x1,0x0,50⟩,
  ⟨[23,11,9],0x1,0x0,51⟩,
  ⟨[23,11,10],0x1,0x0,52⟩,
  ⟨[23,11,11],0x1,0x0,53⟩,
  ⟨[23,12,6],0x1,0x0,56⟩]
def gateData71 : Array RowGate := #[
  ⟨[23,12,7],0x1,0x0,57⟩,
  ⟨[23,12,8],0x1,0x0,58⟩,
  ⟨[23,12,9],0x1,0x0,59⟩,
  ⟨[23,12,10],0x1,0x0,60⟩,
  ⟨[23,12,11],0x1,0x0,61⟩,
  ⟨[23,12,12],0x1,0x0,62⟩,
  ⟨[23,13,6],0x1,0x0,68⟩,
  ⟨[23,13,7],0x1,0x0,69⟩,
  ⟨[23,13,8],0x1,0x0,70⟩,
  ⟨[23,13,9],0x1,0x0,71⟩,
  ⟨[23,13,10],0x1,0x0,72⟩,
  ⟨[23,13,11],0x1,0x0,73⟩,
  ⟨[23,14,5],0x1,0x0,79⟩,
  ⟨[23,14,6],0x1,0x0,80⟩,
  ⟨[23,14,7],0x1,0x0,81⟩,
  ⟨[23,14,8],0x1,0x0,82⟩]
def gateData72 : Array RowGate := #[
  ⟨[23,14,9],0x1,0x0,83⟩,
  ⟨[23,14,10],0x1,0x0,84⟩,
  ⟨[23,15,5],0x1,0x0,92⟩,
  ⟨[23,15,6],0x1,0x0,93⟩,
  ⟨[23,15,7],0x1,0x0,94⟩,
  ⟨[23,15,8],0x1,0x0,95⟩,
  ⟨[23,15,9],0x1,0x0,96⟩,
  ⟨[23,16,5],0x1,0x0,106⟩,
  ⟨[23,16,6],0x1,0x0,107⟩,
  ⟨[23,16,7],0x1,0x0,108⟩,
  ⟨[23,16,8],0x1,0x0,109⟩,
  ⟨[23,17,5],0x1,0x0,120⟩,
  ⟨[23,17,6],0x1,0x0,121⟩,
  ⟨[23,17,7],0x1,0x0,122⟩,
  ⟨[23,18,4],0x1,0x0,134⟩,
  ⟨[23,18,5],0x1,0x0,135⟩]
def gateData73 : Array RowGate := #[
  ⟨[23,18,6],0x1,0x0,136⟩,
  ⟨[23,19,4],0x1,0x0,149⟩,
  ⟨[23,19,5],0x1,0x0,150⟩,
  ⟨[23,20,4],0x1,0x0,165⟩,
  ⟨[24,9,8],0x1,0x0,36⟩,
  ⟨[24,9,9],0x1,0x0,37⟩,
  ⟨[24,10,7],0x1,0x0,43⟩,
  ⟨[24,10,8],0x1,0x0,44⟩,
  ⟨[24,10,9],0x1,0x0,45⟩,
  ⟨[24,10,10],0x1,0x0,46⟩,
  ⟨[24,11,7],0x1,0x0,49⟩,
  ⟨[24,11,8],0x1,0x0,50⟩,
  ⟨[24,11,9],0x1,0x0,51⟩,
  ⟨[24,11,10],0x1,0x0,52⟩,
  ⟨[24,11,11],0x1,0x0,53⟩,
  ⟨[24,12,6],0x1,0x0,56⟩]
def gateData74 : Array RowGate := #[
  ⟨[24,12,7],0x1,0x0,57⟩,
  ⟨[24,12,8],0x1,0x0,58⟩,
  ⟨[24,12,9],0x1,0x0,59⟩,
  ⟨[24,12,10],0x1,0x0,60⟩,
  ⟨[24,13,6],0x1,0x0,68⟩,
  ⟨[24,13,7],0x1,0x0,69⟩,
  ⟨[24,13,8],0x1,0x0,70⟩,
  ⟨[24,13,9],0x1,0x0,71⟩,
  ⟨[24,14,5],0x1,0x0,79⟩,
  ⟨[24,14,6],0x1,0x0,80⟩,
  ⟨[24,14,7],0x1,0x0,81⟩,
  ⟨[24,14,8],0x1,0x0,82⟩,
  ⟨[24,15,5],0x1,0x0,92⟩,
  ⟨[24,15,6],0x1,0x0,93⟩,
  ⟨[24,15,7],0x1,0x0,94⟩,
  ⟨[24,16,5],0x1,0x0,106⟩]
def gateData75 : Array RowGate := #[
  ⟨[24,16,6],0x1,0x0,107⟩,
  ⟨[24,17,5],0x1,0x0,120⟩,
  ⟨[24,18,4],0x1,0x0,134⟩,
  ⟨[24,23,23],0x1,0x0,238⟩,
  ⟨[24,24,22],0x1,0x0,258⟩,
  ⟨[25,9,8],0x1,0x0,36⟩,
  ⟨[25,9,9],0x1,0x0,37⟩,
  ⟨[25,10,7],0x1,0x0,43⟩,
  ⟨[25,10,8],0x1,0x0,44⟩,
  ⟨[25,10,9],0x1,0x0,45⟩,
  ⟨[25,10,10],0x1,0x0,46⟩,
  ⟨[25,11,7],0x1,0x0,49⟩,
  ⟨[25,11,8],0x1,0x0,50⟩,
  ⟨[25,11,9],0x1,0x0,51⟩,
  ⟨[25,12,6],0x1,0x0,56⟩,
  ⟨[25,12,7],0x1,0x0,57⟩]
def gateData76 : Array RowGate := #[
  ⟨[25,12,8],0x1,0x0,58⟩,
  ⟨[25,13,6],0x1,0x0,68⟩,
  ⟨[25,13,7],0x1,0x0,69⟩,
  ⟨[25,14,5],0x1,0x0,79⟩,
  ⟨[25,14,6],0x1,0x0,80⟩,
  ⟨[25,15,5],0x1,0x0,92⟩,
  ⟨[25,23,22],0x1,0x0,237⟩,
  ⟨[25,24,21],0x1,0x0,257⟩,
  ⟨[25,25,20],0x1,0x0,276⟩,
  ⟨[26,9,8],0x1,0x0,36⟩,
  ⟨[26,9,9],0x1,0x0,37⟩,
  ⟨[26,10,7],0x1,0x0,43⟩,
  ⟨[26,10,8],0x1,0x0,44⟩,
  ⟨[26,11,7],0x1,0x0,49⟩,
  ⟨[26,12,6],0x1,0x0,56⟩,
  ⟨[26,22,22],0x1,0x0,218⟩]
def gateData77 : Array RowGate := #[
  ⟨[26,23,21],0x1,0x0,236⟩,
  ⟨[26,24,20],0x1,0x0,256⟩,
  ⟨[26,25,19],0x1,0x0,275⟩,
  ⟨[26,26,18],0x1,0x0,292⟩,
  ⟨[27,22,21],0x1,0x0,217⟩,
  ⟨[27,23,20],0x1,0x0,235⟩,
  ⟨[27,24,19],0x1,0x0,255⟩,
  ⟨[27,25,18],0x1,0x0,274⟩,
  ⟨[27,26,17],0x1,0x0,291⟩,
  ⟨[27,27,16],0x1,0x0,306⟩,
  ⟨[28,21,21],0x1,0x0,199⟩,
  ⟨[28,22,20],0x1,0x0,216⟩,
  ⟨[28,23,19],0x1,0x0,234⟩,
  ⟨[28,24,18],0x1,0x0,254⟩,
  ⟨[28,25,17],0x1,0x0,273⟩,
  ⟨[28,26,16],0x1,0x0,290⟩]
def gateData78 : Array RowGate := #[
  ⟨[28,27,15],0x1,0x0,305⟩,
  ⟨[28,28,14],0x1,0x0,318⟩,
  ⟨[29,21,20],0x1,0x0,198⟩,
  ⟨[29,22,19],0x1,0x0,215⟩,
  ⟨[29,23,18],0x1,0x0,233⟩,
  ⟨[29,24,17],0x1,0x0,253⟩,
  ⟨[29,25,16],0x1,0x0,272⟩,
  ⟨[29,26,15],0x1,0x0,289⟩,
  ⟨[29,27,14],0x1,0x0,304⟩,
  ⟨[29,28,13],0x1,0x0,317⟩,
  ⟨[29,29,12],0x1,0x0,328⟩,
  ⟨[30,20,20],0x1,0x0,181⟩,
  ⟨[30,21,19],0x1,0x0,197⟩,
  ⟨[30,22,18],0x1,0x0,214⟩,
  ⟨[30,23,17],0x1,0x0,232⟩,
  ⟨[30,24,16],0x1,0x0,252⟩]
def gateData79 : Array RowGate := #[
  ⟨[30,25,15],0x1,0x0,271⟩,
  ⟨[30,26,14],0x1,0x0,288⟩,
  ⟨[30,27,13],0x1,0x0,303⟩,
  ⟨[30,28,12],0x1,0x0,316⟩,
  ⟨[30,29,11],0x1,0x0,327⟩,
  ⟨[30,30,10],0x1,0x0,336⟩,
  ⟨[31,20,19],0x1,0x0,180⟩,
  ⟨[31,21,18],0x1,0x0,196⟩,
  ⟨[31,22,17],0x1,0x0,213⟩,
  ⟨[31,23,16],0x1,0x0,231⟩,
  ⟨[31,24,15],0x1,0x0,251⟩,
  ⟨[31,25,14],0x1,0x0,270⟩,
  ⟨[31,26,13],0x1,0x0,287⟩,
  ⟨[31,27,12],0x1,0x0,302⟩,
  ⟨[31,28,11],0x1,0x0,315⟩,
  ⟨[31,29,10],0x1,0x0,326⟩]
def gateData80 : Array RowGate := #[
  ⟨[31,30,9],0x1,0x0,335⟩,
  ⟨[31,31,8],0x1,0x0,342⟩,
  ⟨[32,19,19],0x1,0x0,164⟩,
  ⟨[32,20,18],0x1,0x0,179⟩,
  ⟨[32,21,17],0x1,0x0,195⟩,
  ⟨[32,22,16],0x1,0x0,212⟩,
  ⟨[32,23,15],0x1,0x0,230⟩,
  ⟨[32,24,14],0x1,0x0,250⟩,
  ⟨[32,25,13],0x1,0x0,269⟩,
  ⟨[32,26,12],0x1,0x0,286⟩,
  ⟨[32,27,11],0x1,0x0,301⟩,
  ⟨[32,28,10],0x1,0x0,314⟩,
  ⟨[32,29,9],0x1,0x0,325⟩,
  ⟨[32,30,8],0x1,0x0,334⟩,
  ⟨[32,31,7],0x1,0x0,341⟩,
  ⟨[32,32,6],0x1,0x0,346⟩]
def gateData81 : Array RowGate := #[
  ⟨[33,19,18],0x1,0x0,163⟩,
  ⟨[33,20,17],0x1,0x0,178⟩,
  ⟨[33,21,16],0x1,0x0,194⟩,
  ⟨[33,22,15],0x1,0x0,211⟩,
  ⟨[33,23,14],0x1,0x0,229⟩,
  ⟨[33,24,13],0x1,0x0,249⟩,
  ⟨[33,25,12],0x1,0x0,268⟩,
  ⟨[33,26,11],0x1,0x0,285⟩,
  ⟨[33,27,10],0x1,0x0,300⟩,
  ⟨[33,28,9],0x1,0x0,313⟩,
  ⟨[33,29,8],0x1,0x0,324⟩,
  ⟨[33,30,7],0x1,0x0,333⟩,
  ⟨[33,31,6],0x1,0x0,340⟩,
  ⟨[33,32,5],0x1,0x0,345⟩,
  ⟨[33,33,4],0x1,0x0,348⟩,
  ⟨[34,18,18],0x1,0x0,148⟩]
def gateData82 : Array RowGate := #[
  ⟨[34,19,17],0x1,0x0,162⟩,
  ⟨[34,20,16],0x1,0x0,177⟩,
  ⟨[34,21,15],0x1,0x0,193⟩,
  ⟨[34,22,14],0x1,0x0,210⟩,
  ⟨[34,23,13],0x1,0x0,228⟩,
  ⟨[34,24,12],0x1,0x0,248⟩,
  ⟨[34,25,11],0x1,0x0,267⟩,
  ⟨[34,26,10],0x1,0x0,284⟩,
  ⟨[34,27,9],0x1,0x0,299⟩,
  ⟨[34,28,8],0x1,0x0,312⟩,
  ⟨[34,29,7],0x1,0x0,323⟩,
  ⟨[34,30,6],0x1,0x0,332⟩,
  ⟨[34,31,5],0x1,0x0,339⟩,
  ⟨[34,32,4],0x1,0x0,344⟩,
  ⟨[34,33,3],0x1,0x0,347⟩,
  ⟨[35,18,17],0x1,0x0,147⟩]
def gateData83 : Array RowGate := #[
  ⟨[35,19,16],0x1,0x0,161⟩,
  ⟨[35,20,15],0x1,0x0,176⟩,
  ⟨[35,21,14],0x1,0x0,192⟩,
  ⟨[35,22,13],0x1,0x0,209⟩,
  ⟨[35,23,12],0x1,0x0,227⟩,
  ⟨[35,24,11],0x1,0x0,247⟩,
  ⟨[35,25,10],0x1,0x0,266⟩,
  ⟨[35,26,9],0x1,0x0,283⟩,
  ⟨[35,27,8],0x1,0x0,298⟩,
  ⟨[35,28,7],0x1,0x0,311⟩,
  ⟨[35,29,6],0x1,0x0,322⟩,
  ⟨[35,30,5],0x1,0x0,331⟩,
  ⟨[35,31,4],0x1,0x0,338⟩,
  ⟨[35,32,3],0x1,0x0,343⟩,
  ⟨[36,17,17],0x1,0x0,132⟩,
  ⟨[36,18,16],0x1,0x0,146⟩]
def gateData84 : Array RowGate := #[
  ⟨[36,19,15],0x1,0x0,160⟩,
  ⟨[36,20,14],0x1,0x0,175⟩,
  ⟨[36,21,13],0x1,0x0,191⟩,
  ⟨[36,22,12],0x1,0x0,208⟩,
  ⟨[36,23,11],0x1,0x0,226⟩,
  ⟨[36,24,10],0x1,0x0,246⟩,
  ⟨[36,25,9],0x1,0x0,265⟩,
  ⟨[36,26,8],0x1,0x0,282⟩,
  ⟨[36,27,7],0x1,0x0,297⟩,
  ⟨[36,28,6],0x1,0x0,310⟩,
  ⟨[36,29,5],0x1,0x0,321⟩,
  ⟨[36,30,4],0x1,0x0,330⟩,
  ⟨[36,31,3],0x1,0x0,337⟩,
  ⟨[37,17,16],0x1,0x0,131⟩,
  ⟨[37,18,15],0x1,0x0,145⟩,
  ⟨[37,19,14],0x1,0x0,159⟩]
def gateData85 : Array RowGate := #[
  ⟨[37,20,13],0x1,0x0,174⟩,
  ⟨[37,21,12],0x1,0x0,190⟩,
  ⟨[37,22,11],0x1,0x0,207⟩,
  ⟨[37,23,10],0x1,0x0,225⟩,
  ⟨[37,24,9],0x1,0x0,245⟩,
  ⟨[37,25,8],0x1,0x0,264⟩,
  ⟨[37,26,7],0x1,0x0,281⟩,
  ⟨[37,27,6],0x1,0x0,296⟩,
  ⟨[37,28,5],0x1,0x0,309⟩,
  ⟨[37,29,4],0x1,0x0,320⟩,
  ⟨[37,30,3],0x1,0x0,329⟩,
  ⟨[38,16,16],0x1,0x0,117⟩,
  ⟨[38,17,15],0x1,0x0,130⟩,
  ⟨[38,18,14],0x1,0x0,144⟩,
  ⟨[38,19,13],0x1,0x0,158⟩,
  ⟨[38,20,12],0x1,0x0,173⟩]
def gateData86 : Array RowGate := #[
  ⟨[38,21,11],0x1,0x0,189⟩,
  ⟨[38,22,10],0x1,0x0,206⟩,
  ⟨[38,23,9],0x1,0x0,224⟩,
  ⟨[38,24,8],0x1,0x0,244⟩,
  ⟨[38,25,7],0x1,0x0,263⟩,
  ⟨[38,26,6],0x1,0x0,280⟩,
  ⟨[38,27,5],0x1,0x0,295⟩,
  ⟨[38,28,4],0x1,0x0,308⟩,
  ⟨[38,29,3],0x1,0x0,319⟩,
  ⟨[39,16,15],0x1,0x0,116⟩,
  ⟨[39,17,14],0x1,0x0,129⟩,
  ⟨[39,18,13],0x1,0x0,143⟩,
  ⟨[39,19,12],0x1,0x0,157⟩,
  ⟨[39,20,11],0x1,0x0,172⟩,
  ⟨[39,21,10],0x1,0x0,188⟩,
  ⟨[39,22,9],0x1,0x0,205⟩]
def gateData87 : Array RowGate := #[
  ⟨[39,23,8],0x1,0x0,223⟩,
  ⟨[39,24,7],0x1,0x0,243⟩,
  ⟨[39,25,6],0x1,0x0,262⟩,
  ⟨[39,26,5],0x1,0x0,279⟩,
  ⟨[39,27,4],0x1,0x0,294⟩,
  ⟨[39,28,3],0x1,0x0,307⟩,
  ⟨[40,15,15],0x1,0x0,102⟩,
  ⟨[40,16,14],0x1,0x0,115⟩,
  ⟨[40,17,13],0x1,0x0,128⟩,
  ⟨[40,18,12],0x1,0x0,142⟩,
  ⟨[40,19,11],0x1,0x0,156⟩,
  ⟨[40,20,10],0x1,0x0,171⟩,
  ⟨[40,21,9],0x1,0x0,187⟩,
  ⟨[40,22,8],0x1,0x0,204⟩,
  ⟨[40,23,7],0x1,0x0,222⟩,
  ⟨[40,24,6],0x1,0x0,242⟩]
def gateData88 : Array RowGate := #[
  ⟨[40,25,5],0x1,0x0,261⟩,
  ⟨[40,26,4],0x1,0x0,278⟩,
  ⟨[40,27,3],0x1,0x0,293⟩,
  ⟨[41,15,14],0x1,0x0,101⟩,
  ⟨[41,16,13],0x1,0x0,114⟩,
  ⟨[41,17,12],0x1,0x0,127⟩,
  ⟨[41,18,11],0x1,0x0,141⟩,
  ⟨[41,19,10],0x1,0x0,155⟩,
  ⟨[41,20,9],0x1,0x0,170⟩,
  ⟨[41,21,8],0x1,0x0,186⟩,
  ⟨[41,22,7],0x1,0x0,203⟩,
  ⟨[41,23,6],0x1,0x0,221⟩,
  ⟨[41,24,5],0x1,0x0,241⟩,
  ⟨[41,25,4],0x1,0x0,260⟩,
  ⟨[41,26,3],0x1,0x0,277⟩,
  ⟨[42,14,14],0x1,0x0,88⟩]
def gateData89 : Array RowGate := #[
  ⟨[42,15,13],0x1,0x0,100⟩,
  ⟨[42,16,12],0x1,0x0,113⟩,
  ⟨[42,17,11],0x1,0x0,126⟩,
  ⟨[42,18,10],0x1,0x0,140⟩,
  ⟨[42,19,9],0x1,0x0,154⟩,
  ⟨[42,20,8],0x1,0x0,169⟩,
  ⟨[42,21,7],0x1,0x0,185⟩,
  ⟨[42,22,6],0x1,0x0,202⟩,
  ⟨[42,23,5],0x1,0x0,220⟩,
  ⟨[42,24,4],0x1,0x0,240⟩,
  ⟨[42,25,3],0x1,0x0,259⟩,
  ⟨[43,14,13],0x1,0x0,87⟩,
  ⟨[43,15,12],0x1,0x0,99⟩,
  ⟨[43,16,11],0x1,0x0,112⟩,
  ⟨[43,17,10],0x1,0x0,125⟩,
  ⟨[43,18,9],0x1,0x0,139⟩]
def gateData90 : Array RowGate := #[
  ⟨[43,19,8],0x1,0x0,153⟩,
  ⟨[43,20,7],0x1,0x0,168⟩,
  ⟨[43,21,6],0x1,0x0,184⟩,
  ⟨[43,22,5],0x1,0x0,201⟩,
  ⟨[43,23,4],0x1,0x0,219⟩,
  ⟨[43,24,3],0x1,0x0,239⟩,
  ⟨[44,13,13],0x1,0x0,75⟩,
  ⟨[44,14,12],0x1,0x0,86⟩,
  ⟨[44,15,11],0x1,0x0,98⟩,
  ⟨[44,16,10],0x1,0x0,111⟩,
  ⟨[44,17,9],0x1,0x0,124⟩,
  ⟨[44,18,8],0x1,0x0,138⟩,
  ⟨[44,19,7],0x1,0x0,152⟩,
  ⟨[44,20,6],0x1,0x0,167⟩,
  ⟨[44,21,5],0x1,0x0,183⟩,
  ⟨[44,22,4],0x1,0x0,200⟩]
def gateData91 : Array RowGate := #[
  ⟨[45,13,12],0x1,0x0,74⟩,
  ⟨[45,14,11],0x1,0x0,85⟩,
  ⟨[45,15,10],0x1,0x0,97⟩,
  ⟨[45,16,9],0x1,0x0,110⟩,
  ⟨[45,17,8],0x1,0x0,123⟩,
  ⟨[45,18,7],0x1,0x0,137⟩,
  ⟨[45,19,6],0x1,0x0,151⟩,
  ⟨[45,20,5],0x1,0x0,166⟩,
  ⟨[45,21,4],0x1,0x0,182⟩,
  ⟨[46,12,12],0x1,0x0,62⟩,
  ⟨[46,13,11],0x1,0x0,73⟩,
  ⟨[46,14,10],0x1,0x0,84⟩,
  ⟨[46,15,9],0x1,0x0,96⟩,
  ⟨[46,16,8],0x1,0x0,109⟩,
  ⟨[46,17,7],0x1,0x0,122⟩,
  ⟨[46,18,6],0x1,0x0,136⟩]
def gateData92 : Array RowGate := #[
  ⟨[46,19,5],0x1,0x0,150⟩,
  ⟨[46,20,4],0x1,0x0,165⟩,
  ⟨[47,12,11],0x1,0x0,61⟩,
  ⟨[47,13,10],0x1,0x0,72⟩,
  ⟨[47,14,9],0x1,0x0,83⟩,
  ⟨[47,15,8],0x1,0x0,95⟩,
  ⟨[47,16,7],0x1,0x0,108⟩,
  ⟨[47,17,6],0x1,0x0,121⟩,
  ⟨[47,18,5],0x1,0x0,135⟩,
  ⟨[47,19,4],0x1,0x0,149⟩,
  ⟨[48,11,11],0x1,0x0,53⟩,
  ⟨[48,12,10],0x1,0x0,60⟩,
  ⟨[48,13,9],0x1,0x0,71⟩,
  ⟨[48,14,8],0x1,0x0,82⟩,
  ⟨[48,15,7],0x1,0x0,94⟩,
  ⟨[48,16,6],0x1,0x0,107⟩]
def gateData93 : Array RowGate := #[
  ⟨[48,17,5],0x1,0x0,120⟩,
  ⟨[48,18,4],0x1,0x0,134⟩,
  ⟨[49,11,10],0x1,0x0,52⟩,
  ⟨[49,12,9],0x1,0x0,59⟩,
  ⟨[49,13,8],0x1,0x0,70⟩,
  ⟨[49,14,7],0x1,0x0,81⟩,
  ⟨[49,15,6],0x1,0x0,93⟩,
  ⟨[49,16,5],0x1,0x0,106⟩,
  ⟨[50,10,10],0x1,0x0,46⟩,
  ⟨[50,11,9],0x1,0x0,51⟩,
  ⟨[50,12,8],0x1,0x0,58⟩,
  ⟨[50,13,7],0x1,0x0,69⟩,
  ⟨[50,14,6],0x1,0x0,80⟩,
  ⟨[50,15,5],0x1,0x0,92⟩,
  ⟨[51,10,9],0x1,0x0,45⟩,
  ⟨[51,11,8],0x1,0x0,50⟩]
def gateData94 : Array RowGate := #[
  ⟨[51,12,7],0x1,0x0,57⟩,
  ⟨[51,13,6],0x1,0x0,68⟩,
  ⟨[51,14,5],0x1,0x0,79⟩,
  ⟨[52,9,9],0x1,0x0,37⟩,
  ⟨[52,10,8],0x1,0x0,44⟩,
  ⟨[52,11,7],0x1,0x0,49⟩,
  ⟨[52,12,6],0x1,0x0,56⟩,
  ⟨[53,9,8],0x1,0x0,36⟩,
  ⟨[53,10,7],0x1,0x0,43⟩,
  ⟨[9,9,9,8],0x86,0x2818000000000000000000000000000000030202000000,383⟩,
  ⟨[9,9,9,9],0x85,0x2818000000000000000000000000000000000202000000,384⟩,
  ⟨[9,9,9,15],0x4,0x3020000,385⟩,
  ⟨[9,9,9,16],0x4,0x3020000,386⟩,
  ⟨[9,9,13,11],0x4,0x3020000,387⟩,
  ⟨[9,11,9,14],0x4,0x3020000,399⟩,
  ⟨[9,12,9,12],0x4,0x3020000,424⟩]
def gateData95 : Array RowGate := #[
  ⟨[9,13,9,12],0x4,0x3020000,453⟩,
  ⟨[10,9,9,8],0x86,0x200c000000000000000000000000000000030202000000,383⟩,
  ⟨[10,9,9,9],0x45,0xc000000000000000000000000000000000202000000,384⟩,
  ⟨[10,10,9,8],0x45,0xc000000000000000000000000000000000202000000,388⟩,
  ⟨[10,10,9,9],0x45,0x18000000000000000000000000000000001502020000,389⟩,
  ⟨[10,10,9,14],0x4,0x2020000,390⟩,
  ⟨[10,10,10,7],0x4,0x3020000,391⟩,
  ⟨[10,10,10,8],0x4,0x3020000,392⟩,
  ⟨[10,10,10,9],0x4,0x3030000,393⟩,
  ⟨[10,10,10,10],0x44,0x18000000000000000000000000000000000003020000,394⟩,
  ⟨[10,11,9,13],0x4,0x2020000,398⟩,
  ⟨[10,11,10,12],0x4,0x2020000,404⟩,
  ⟨[10,11,12,18],0x2,0x200,412⟩,
  ⟨[10,11,13,17],0x2,0x200,415⟩,
  ⟨[10,11,14,16],0x2,0x200,417⟩,
  ⟨[10,11,15,15],0x2,0x300,419⟩]
def gateData96 : Array RowGate := #[
  ⟨[10,12,14,15],0x2,0x300,447⟩,
  ⟨[10,13,13,17],0x2,0x300,478⟩,
  ⟨[10,13,14,16],0x2,0x300,480⟩,
  ⟨[10,15,13,15],0x2,0x300,546⟩,
  ⟨[11,9,9,8],0x85,0x200c000000000000000000000000000000000302000000,383⟩,
  ⟨[11,9,9,9],0x4,0x2000000,384⟩,
  ⟨[11,10,9,8],0x4,0x2000000,388⟩,
  ⟨[11,10,9,9],0x4,0x2020000,389⟩,
  ⟨[11,10,10,7],0x4,0x3030000,391⟩,
  ⟨[11,10,10,8],0x4,0x3020000,392⟩,
  ⟨[11,10,10,9],0x3,0x30000,393⟩,
  ⟨[11,10,10,10],0x44,0x18000000000000000000000000000000000015020000,394⟩,
  ⟨[11,11,9,8],0x4,0x2020000,395⟩,
  ⟨[11,11,9,9],0x4,0x3020000,396⟩,
  ⟨[11,11,10,7],0x1,0x0,400⟩,
  ⟨[11,11,10,8],0x4,0x15030000,401⟩]
def gateData97 : Array RowGate := #[
  ⟨[11,11,10,9],0x3,0x30000,402⟩,
  ⟨[11,11,10,10],0x3,0x30000,403⟩,
  ⟨[11,11,11,7],0x3,0x30000,405⟩,
  ⟨[11,11,11,8],0x3,0x30000,406⟩,
  ⟨[11,11,11,9],0x3,0x30200,407⟩,
  ⟨[11,11,11,10],0x3,0x30200,408⟩,
  ⟨[11,11,11,11],0x1,0x0,409⟩,
  ⟨[11,11,11,15],0x2,0x200,410⟩,
  ⟨[11,11,12,14],0x2,0x200,411⟩,
  ⟨[11,11,12,18],0x2,0x200,412⟩,
  ⟨[11,11,12,19],0x2,0x200,413⟩,
  ⟨[11,11,13,13],0x2,0x200,414⟩,
  ⟨[11,11,13,17],0x2,0x200,415⟩,
  ⟨[11,11,13,18],0x2,0x300,416⟩,
  ⟨[11,11,14,16],0x2,0x200,417⟩,
  ⟨[11,11,14,17],0x2,0x300,418⟩]
def gateData98 : Array RowGate := #[
  ⟨[11,11,15,15],0x2,0x300,419⟩,
  ⟨[11,11,15,16],0x2,0x300,420⟩,
  ⟨[11,11,20,11],0x2,0x300,421⟩,
  ⟨[11,12,12,13],0x2,0x200,441⟩,
  ⟨[11,12,13,17],0x2,0x300,446⟩,
  ⟨[11,12,14,15],0x2,0x300,447⟩,
  ⟨[11,12,14,16],0x2,0x300,448⟩,
  ⟨[11,12,15,15],0x2,0x300,449⟩,
  ⟨[11,12,18,12],0x2,0x300,450⟩,
  ⟨[11,13,13,13],0x2,0x300,477⟩,
  ⟨[11,13,14,15],0x2,0x300,479⟩,
  ⟨[11,14,11,15],0x2,0x200,494⟩,
  ⟨[12,9,9,8],0x4,0x2020000,383⟩,
  ⟨[12,9,9,9],0x4,0x2000000,384⟩,
  ⟨[12,10,9,8],0x4,0x2000000,388⟩,
  ⟨[12,10,9,9],0x4,0x3020000,389⟩]
def gateData99 : Array RowGate := #[
  ⟨[12,10,10,7],0x4,0x3030000,391⟩,
  ⟨[12,10,10,8],0x4,0x3030000,392⟩,
  ⟨[12,10,10,9],0x3,0x30000,393⟩,
  ⟨[12,10,10,10],0x3,0x20000,394⟩,
  ⟨[12,11,9,8],0x4,0x3020000,395⟩,
  ⟨[12,11,9,9],0x4,0x3020000,396⟩,
  ⟨[12,11,9,12],0x4,0x3030000,397⟩,
  ⟨[12,11,10,7],0x1,0x0,400⟩,
  ⟨[12,11,10,8],0x3,0x30000,401⟩,
  ⟨[12,11,10,9],0x3,0x30000,402⟩,
  ⟨[12,11,10,10],0x3,0x30000,403⟩,
  ⟨[12,11,11,7],0x3,0x30000,405⟩,
  ⟨[12,11,11,8],0x3,0x30000,406⟩,
  ⟨[12,11,11,9],0x3,0x30200,407⟩,
  ⟨[12,11,11,10],0x3,0x30200,408⟩,
  ⟨[12,11,11,11],0x1,0x0,409⟩]
def gateData100 : Array RowGate := #[
  ⟨[12,12,9,8],0x4,0x3020000,422⟩,
  ⟨[12,12,9,9],0x3,0x20000,423⟩,
  ⟨[12,12,10,7],0x3,0x30000,425⟩,
  ⟨[12,12,10,8],0x3,0x30000,426⟩,
  ⟨[12,12,10,9],0x3,0x30200,427⟩,
  ⟨[12,12,10,10],0x3,0x30000,428⟩,
  ⟨[12,12,11,7],0x1,0x0,429⟩,
  ⟨[12,12,11,8],0x3,0x30200,430⟩,
  ⟨[12,12,11,9],0x3,0x30200,431⟩,
  ⟨[12,12,11,10],0x3,0x30200,432⟩,
  ⟨[12,12,11,11],0x1,0x0,433⟩,
  ⟨[12,12,12,6],0x1,0x0,434⟩,
  ⟨[12,12,12,7],0x3,0x30200,435⟩,
  ⟨[12,12,12,8],0x3,0x30200,436⟩,
  ⟨[12,12,12,9],0x1,0x0,437⟩,
  ⟨[12,12,12,10],0x1,0x0,438⟩]
def gateData101 : Array RowGate := #[
  ⟨[12,12,12,11],0x1,0x0,439⟩,
  ⟨[12,12,12,12],0x2,0x200,440⟩,
  ⟨[12,12,12,13],0x2,0x200,441⟩,
  ⟨[12,12,12,16],0x2,0x300,443⟩,
  ⟨[12,12,13,15],0x2,0x300,445⟩,
  ⟨[12,13,13,13],0x2,0x300,477⟩,
  ⟨[13,9,9,8],0x4,0x2020000,383⟩,
  ⟨[13,9,9,9],0x4,0x2020000,384⟩,
  ⟨[13,10,9,8],0x4,0x2020000,388⟩,
  ⟨[13,10,9,9],0x4,0x3020000,389⟩,
  ⟨[13,10,10,7],0x1,0x0,391⟩,
  ⟨[13,10,10,8],0x4,0x3030000,392⟩,
  ⟨[13,10,10,9],0x3,0x30200,393⟩,
  ⟨[13,10,10,10],0x3,0x30000,394⟩,
  ⟨[13,11,9,8],0x4,0x3020000,395⟩,
  ⟨[13,11,9,9],0x3,0x30000,396⟩]
def gateData102 : Array RowGate := #[
  ⟨[13,11,10,7],0x3,0x30200,400⟩,
  ⟨[13,11,10,8],0x3,0x30000,401⟩,
  ⟨[13,11,10,9],0x3,0x30000,402⟩,
  ⟨[13,11,10,10],0x1,0x0,403⟩,
  ⟨[13,11,11,7],0x3,0x30200,405⟩,
  ⟨[13,11,11,8],0x3,0x30000,406⟩,
  ⟨[13,11,11,9],0x1,0x0,407⟩,
  ⟨[13,11,11,10],0x1,0x0,408⟩,
  ⟨[13,11,11,11],0x1,0x0,409⟩,
  ⟨[13,12,9,8],0x3,0x30000,422⟩,
  ⟨[13,12,9,9],0x3,0x30000,423⟩,
  ⟨[13,12,10,7],0x3,0x30200,425⟩,
  ⟨[13,12,10,8],0x3,0x30000,426⟩,
  ⟨[13,12,10,9],0x1,0x0,427⟩,
  ⟨[13,12,10,10],0x1,0x0,428⟩,
  ⟨[13,12,11,7],0x1,0x0,429⟩]
def gateData103 : Array RowGate := #[
  ⟨[13,12,11,8],0x3,0xe0200,430⟩,
  ⟨[13,12,11,9],0x1,0x0,431⟩,
  ⟨[13,12,11,10],0x1,0x0,432⟩,
  ⟨[13,12,11,11],0x1,0x0,433⟩,
  ⟨[13,12,12,6],0x1,0x0,434⟩,
  ⟨[13,12,12,7],0x1,0x0,435⟩,
  ⟨[13,12,12,8],0x1,0x0,436⟩,
  ⟨[13,12,12,9],0x1,0x0,437⟩,
  ⟨[13,12,12,10],0x1,0x0,438⟩,
  ⟨[13,12,12,11],0x1,0x0,439⟩,
  ⟨[13,12,12,12],0x1,0x0,440⟩,
  ⟨[13,13,9,8],0x3,0x30000,451⟩,
  ⟨[13,13,9,9],0x3,0x30000,452⟩,
  ⟨[13,13,10,7],0x1,0x0,454⟩,
  ⟨[13,13,10,8],0x1,0x0,455⟩,
  ⟨[13,13,10,9],0x1,0x0,456⟩]
def gateData104 : Array RowGate := #[
  ⟨[13,13,10,10],0x1,0x0,457⟩,
  ⟨[13,13,11,7],0x1,0x0,458⟩,
  ⟨[13,13,11,8],0x1,0x0,459⟩,
  ⟨[13,13,11,9],0x1,0x0,460⟩,
  ⟨[13,13,11,10],0x1,0x0,461⟩,
  ⟨[13,13,11,11],0x1,0x0,462⟩,
  ⟨[13,13,12,6],0x1,0x0,463⟩,
  ⟨[13,13,12,7],0x1,0x0,464⟩,
  ⟨[13,13,12,8],0x1,0x0,465⟩,
  ⟨[13,13,12,9],0x1,0x0,466⟩,
  ⟨[13,13,12,10],0x1,0x0,467⟩,
  ⟨[13,13,12,11],0x1,0x0,468⟩,
  ⟨[13,13,12,12],0x1,0x0,469⟩,
  ⟨[13,13,13,6],0x1,0x0,470⟩,
  ⟨[13,13,13,7],0x1,0x0,471⟩,
  ⟨[13,13,13,8],0x1,0x0,472⟩]
def gateData105 : Array RowGate := #[
  ⟨[13,13,13,9],0x1,0x0,473⟩,
  ⟨[13,13,13,10],0x1,0x0,474⟩,
  ⟨[13,13,13,11],0x1,0x0,475⟩,
  ⟨[13,13,13,12],0x1,0x0,476⟩,
  ⟨[13,13,13,13],0x2,0x300,477⟩,
  ⟨[14,9,9,8],0x4,0x3020000,383⟩,
  ⟨[14,9,9,9],0x4,0x2020000,384⟩,
  ⟨[14,10,9,8],0x4,0x2020000,388⟩,
  ⟨[14,10,9,9],0x3,0x20000,389⟩,
  ⟨[14,10,10,7],0x1,0x0,391⟩,
  ⟨[14,10,10,8],0x3,0x30000,392⟩,
  ⟨[14,10,10,9],0x1,0x0,393⟩,
  ⟨[14,10,10,10],0x1,0x0,394⟩,
  ⟨[14,11,9,8],0x3,0x20000,395⟩,
  ⟨[14,11,9,9],0x1,0x0,396⟩,
  ⟨[14,11,10,7],0x1,0x0,400⟩]
def gateData106 : Array RowGate := #[
  ⟨[14,11,10,8],0x1,0x0,401⟩,
  ⟨[14,11,10,9],0x1,0x0,402⟩,
  ⟨[14,11,10,10],0x1,0x0,403⟩,
  ⟨[14,11,11,7],0x1,0x0,405⟩,
  ⟨[14,11,11,8],0x1,0x0,406⟩,
  ⟨[14,11,11,9],0x1,0x0,407⟩,
  ⟨[14,11,11,10],0x1,0x0,408⟩,
  ⟨[14,11,11,11],0x1,0x0,409⟩,
  ⟨[14,12,9,8],0x1,0x0,422⟩,
  ⟨[14,12,9,9],0x1,0x0,423⟩,
  ⟨[14,12,10,7],0x1,0x0,425⟩,
  ⟨[14,12,10,8],0x1,0x0,426⟩,
  ⟨[14,12,10,9],0x1,0x0,427⟩,
  ⟨[14,12,10,10],0x1,0x0,428⟩,
  ⟨[14,12,11,7],0x1,0x0,429⟩,
  ⟨[14,12,11,8],0x1,0x0,430⟩]
def gateData107 : Array RowGate := #[
  ⟨[14,12,11,9],0x1,0x0,431⟩,
  ⟨[14,12,11,10],0x1,0x0,432⟩,
  ⟨[14,12,11,11],0x1,0x0,433⟩,
  ⟨[14,12,12,6],0x1,0x0,434⟩,
  ⟨[14,12,12,7],0x1,0x0,435⟩,
  ⟨[14,12,12,8],0x1,0x0,436⟩,
  ⟨[14,12,12,9],0x1,0x0,437⟩,
  ⟨[14,12,12,10],0x1,0x0,438⟩,
  ⟨[14,12,12,11],0x1,0x0,439⟩,
  ⟨[14,12,12,12],0x1,0x0,440⟩,
  ⟨[14,12,12,14],0x2,0x300,442⟩,
  ⟨[14,12,13,13],0x2,0x300,444⟩,
  ⟨[14,13,9,8],0x1,0x0,451⟩,
  ⟨[14,13,9,9],0x1,0x0,452⟩,
  ⟨[14,13,10,7],0x1,0x0,454⟩,
  ⟨[14,13,10,8],0x1,0x0,455⟩]
def gateData108 : Array RowGate := #[
  ⟨[14,13,10,9],0x1,0x0,456⟩,
  ⟨[14,13,10,10],0x1,0x0,457⟩,
  ⟨[14,13,11,7],0x1,0x0,458⟩,
  ⟨[14,13,11,8],0x1,0x0,459⟩,
  ⟨[14,13,11,9],0x1,0x0,460⟩,
  ⟨[14,13,11,10],0x1,0x0,461⟩,
  ⟨[14,13,11,11],0x1,0x0,462⟩,
  ⟨[14,13,12,6],0x1,0x0,463⟩,
  ⟨[14,13,12,7],0x1,0x0,464⟩,
  ⟨[14,13,12,8],0x1,0x0,465⟩,
  ⟨[14,13,12,9],0x1,0x0,466⟩,
  ⟨[14,13,12,10],0x1,0x0,467⟩,
  ⟨[14,13,12,11],0x1,0x0,468⟩,
  ⟨[14,13,12,12],0x1,0x0,469⟩,
  ⟨[14,13,13,6],0x1,0x0,470⟩,
  ⟨[14,13,13,7],0x1,0x0,471⟩]
def gateData109 : Array RowGate := #[
  ⟨[14,13,13,8],0x1,0x0,472⟩,
  ⟨[14,13,13,9],0x1,0x0,473⟩,
  ⟨[14,13,13,10],0x1,0x0,474⟩,
  ⟨[14,13,13,11],0x1,0x0,475⟩,
  ⟨[14,13,13,12],0x1,0x0,476⟩,
  ⟨[14,13,13,13],0x2,0x300,477⟩,
  ⟨[14,14,9,8],0x1,0x0,481⟩,
  ⟨[14,14,9,9],0x1,0x0,482⟩,
  ⟨[14,14,10,7],0x1,0x0,483⟩,
  ⟨[14,14,10,8],0x1,0x0,484⟩,
  ⟨[14,14,10,9],0x1,0x0,485⟩,
  ⟨[14,14,10,10],0x1,0x0,486⟩,
  ⟨[14,14,10,15],0x2,0x300,487⟩,
  ⟨[14,14,11,7],0x1,0x0,488⟩,
  ⟨[14,14,11,8],0x1,0x0,489⟩,
  ⟨[14,14,11,9],0x1,0x0,490⟩]
def gateData110 : Array RowGate := #[
  ⟨[14,14,11,10],0x1,0x0,491⟩,
  ⟨[14,14,11,11],0x1,0x0,492⟩,
  ⟨[14,14,11,14],0x2,0x300,493⟩,
  ⟨[14,14,12,6],0x1,0x0,495⟩,
  ⟨[14,14,12,7],0x1,0x0,496⟩,
  ⟨[14,14,12,8],0x1,0x0,497⟩,
  ⟨[14,14,12,9],0x1,0x0,498⟩,
  ⟨[14,14,12,10],0x1,0x0,499⟩,
  ⟨[14,14,12,11],0x1,0x0,500⟩,
  ⟨[14,14,12,12],0x1,0x0,501⟩,
  ⟨[14,14,13,6],0x1,0x0,502⟩,
  ⟨[14,14,13,7],0x1,0x0,503⟩,
  ⟨[14,14,13,8],0x1,0x0,504⟩,
  ⟨[14,14,13,9],0x1,0x0,505⟩,
  ⟨[14,14,13,10],0x1,0x0,506⟩,
  ⟨[14,14,13,11],0x1,0x0,507⟩]
def gateData111 : Array RowGate := #[
  ⟨[14,14,13,12],0x1,0x0,508⟩,
  ⟨[14,14,13,13],0x1,0x0,509⟩,
  ⟨[14,14,14,5],0x1,0x0,510⟩,
  ⟨[14,14,14,6],0x1,0x0,511⟩,
  ⟨[14,14,14,7],0x1,0x0,512⟩,
  ⟨[14,14,14,8],0x1,0x0,513⟩,
  ⟨[14,14,14,9],0x1,0x0,514⟩,
  ⟨[14,14,14,10],0x1,0x0,515⟩,
  ⟨[14,14,14,11],0x1,0x0,516⟩,
  ⟨[14,14,14,12],0x1,0x0,517⟩,
  ⟨[14,14,14,13],0x1,0x0,518⟩,
  ⟨[14,14,14,14],0x1,0x0,519⟩,
  ⟨[14,15,15,19],0x1,0x0,568⟩,
  ⟨[14,15,16,18],0x1,0x0,570⟩,
  ⟨[14,15,17,17],0x1,0x0,572⟩,
  ⟨[14,16,16,19],0x1,0x0,634⟩]
def gateData112 : Array RowGate := #[
  ⟨[14,16,17,18],0x1,0x0,636⟩,
  ⟨[14,17,17,17],0x1,0x0,708⟩,
  ⟨[15,9,9,8],0x1,0x0,383⟩,
  ⟨[15,9,9,9],0x1,0x0,384⟩,
  ⟨[15,10,9,8],0x1,0x0,388⟩,
  ⟨[15,10,9,9],0x1,0x0,389⟩,
  ⟨[15,10,10,7],0x1,0x0,391⟩,
  ⟨[15,10,10,8],0x1,0x0,392⟩,
  ⟨[15,10,10,9],0x1,0x0,393⟩,
  ⟨[15,10,10,10],0x1,0x0,394⟩,
  ⟨[15,11,9,8],0x1,0x0,395⟩,
  ⟨[15,11,9,9],0x1,0x0,396⟩,
  ⟨[15,11,10,7],0x1,0x0,400⟩,
  ⟨[15,11,10,8],0x1,0x0,401⟩,
  ⟨[15,11,10,9],0x1,0x0,402⟩,
  ⟨[15,11,10,10],0x1,0x0,403⟩]
def gateData113 : Array RowGate := #[
  ⟨[15,11,11,7],0x1,0x0,405⟩,
  ⟨[15,11,11,8],0x1,0x0,406⟩,
  ⟨[15,11,11,9],0x1,0x0,407⟩,
  ⟨[15,11,11,10],0x1,0x0,408⟩,
  ⟨[15,11,11,11],0x1,0x0,409⟩,
  ⟨[15,12,9,8],0x1,0x0,422⟩,
  ⟨[15,12,9,9],0x1,0x0,423⟩,
  ⟨[15,12,10,7],0x1,0x0,425⟩,
  ⟨[15,12,10,8],0x1,0x0,426⟩,
  ⟨[15,12,10,9],0x1,0x0,427⟩,
  ⟨[15,12,10,10],0x1,0x0,428⟩,
  ⟨[15,12,11,7],0x1,0x0,429⟩,
  ⟨[15,12,11,8],0x1,0x0,430⟩,
  ⟨[15,12,11,9],0x1,0x0,431⟩,
  ⟨[15,12,11,10],0x1,0x0,432⟩,
  ⟨[15,12,11,11],0x1,0x0,433⟩]
def gateData114 : Array RowGate := #[
  ⟨[15,12,12,6],0x1,0x0,434⟩,
  ⟨[15,12,12,7],0x1,0x0,435⟩,
  ⟨[15,12,12,8],0x1,0x0,436⟩,
  ⟨[15,12,12,9],0x1,0x0,437⟩,
  ⟨[15,12,12,10],0x1,0x0,438⟩,
  ⟨[15,12,12,11],0x1,0x0,439⟩,
  ⟨[15,12,12,12],0x1,0x0,440⟩,
  ⟨[15,12,12,14],0x2,0x300,442⟩,
  ⟨[15,13,9,8],0x1,0x0,451⟩,
  ⟨[15,13,9,9],0x1,0x0,452⟩,
  ⟨[15,13,10,7],0x1,0x0,454⟩,
  ⟨[15,13,10,8],0x1,0x0,455⟩,
  ⟨[15,13,10,9],0x1,0x0,456⟩,
  ⟨[15,13,10,10],0x1,0x0,457⟩,
  ⟨[15,13,11,7],0x1,0x0,458⟩,
  ⟨[15,13,11,8],0x1,0x0,459⟩]
def gateData115 : Array RowGate := #[
  ⟨[15,13,11,9],0x1,0x0,460⟩,
  ⟨[15,13,11,10],0x1,0x0,461⟩,
  ⟨[15,13,11,11],0x1,0x0,462⟩,
  ⟨[15,13,12,6],0x1,0x0,463⟩,
  ⟨[15,13,12,7],0x1,0x0,464⟩,
  ⟨[15,13,12,8],0x1,0x0,465⟩,
  ⟨[15,13,12,9],0x1,0x0,466⟩,
  ⟨[15,13,12,10],0x1,0x0,467⟩,
  ⟨[15,13,12,11],0x1,0x0,468⟩,
  ⟨[15,13,12,12],0x1,0x0,469⟩,
  ⟨[15,13,13,6],0x1,0x0,470⟩,
  ⟨[15,13,13,7],0x1,0x0,471⟩,
  ⟨[15,13,13,8],0x1,0x0,472⟩,
  ⟨[15,13,13,9],0x1,0x0,473⟩,
  ⟨[15,13,13,10],0x1,0x0,474⟩,
  ⟨[15,13,13,11],0x1,0x0,475⟩]
def gateData116 : Array RowGate := #[
  ⟨[15,13,13,12],0x1,0x0,476⟩,
  ⟨[15,13,13,13],0x1,0x0,477⟩,
  ⟨[15,14,9,8],0x1,0x0,481⟩,
  ⟨[15,14,9,9],0x1,0x0,482⟩,
  ⟨[15,14,10,7],0x1,0x0,483⟩,
  ⟨[15,14,10,8],0x1,0x0,484⟩,
  ⟨[15,14,10,9],0x1,0x0,485⟩,
  ⟨[15,14,10,10],0x1,0x0,486⟩,
  ⟨[15,14,11,7],0x1,0x0,488⟩,
  ⟨[15,14,11,8],0x1,0x0,489⟩,
  ⟨[15,14,11,9],0x1,0x0,490⟩,
  ⟨[15,14,11,10],0x1,0x0,491⟩,
  ⟨[15,14,11,11],0x1,0x0,492⟩,
  ⟨[15,14,12,6],0x1,0x0,495⟩,
  ⟨[15,14,12,7],0x1,0x0,496⟩,
  ⟨[15,14,12,8],0x1,0x0,497⟩]
def gateData117 : Array RowGate := #[
  ⟨[15,14,12,9],0x1,0x0,498⟩,
  ⟨[15,14,12,10],0x1,0x0,499⟩,
  ⟨[15,14,12,11],0x1,0x0,500⟩,
  ⟨[15,14,12,12],0x1,0x0,501⟩,
  ⟨[15,14,13,6],0x1,0x0,502⟩,
  ⟨[15,14,13,7],0x1,0x0,503⟩,
  ⟨[15,14,13,8],0x1,0x0,504⟩,
  ⟨[15,14,13,9],0x1,0x0,505⟩,
  ⟨[15,14,13,10],0x1,0x0,506⟩,
  ⟨[15,14,13,11],0x1,0x0,507⟩,
  ⟨[15,14,13,12],0x1,0x0,508⟩,
  ⟨[15,14,13,13],0x1,0x0,509⟩,
  ⟨[15,14,14,5],0x1,0x0,510⟩,
  ⟨[15,14,14,6],0x1,0x0,511⟩,
  ⟨[15,14,14,7],0x1,0x0,512⟩,
  ⟨[15,14,14,8],0x1,0x0,513⟩]
def gateData118 : Array RowGate := #[
  ⟨[15,14,14,9],0x1,0x0,514⟩,
  ⟨[15,14,14,10],0x1,0x0,515⟩,
  ⟨[15,14,14,11],0x1,0x0,516⟩,
  ⟨[15,14,14,12],0x1,0x0,517⟩,
  ⟨[15,15,9,8],0x1,0x0,520⟩,
  ⟨[15,15,9,9],0x1,0x0,521⟩,
  ⟨[15,15,10,7],0x1,0x0,522⟩,
  ⟨[15,15,10,8],0x1,0x0,523⟩,
  ⟨[15,15,10,9],0x1,0x0,524⟩,
  ⟨[15,15,10,10],0x1,0x0,525⟩,
  ⟨[15,15,11,7],0x1,0x0,526⟩,
  ⟨[15,15,11,8],0x1,0x0,527⟩,
  ⟨[15,15,11,9],0x1,0x0,528⟩,
  ⟨[15,15,11,10],0x1,0x0,529⟩,
  ⟨[15,15,11,11],0x1,0x0,530⟩,
  ⟨[15,15,12,6],0x1,0x0,531⟩]
def gateData119 : Array RowGate := #[
  ⟨[15,15,12,7],0x1,0x0,532⟩,
  ⟨[15,15,12,8],0x1,0x0,533⟩,
  ⟨[15,15,12,9],0x1,0x0,534⟩,
  ⟨[15,15,12,10],0x1,0x0,535⟩,
  ⟨[15,15,12,11],0x1,0x0,536⟩,
  ⟨[15,15,12,12],0x1,0x0,537⟩,
  ⟨[15,15,13,6],0x1,0x0,538⟩,
  ⟨[15,15,13,7],0x1,0x0,539⟩,
  ⟨[15,15,13,8],0x1,0x0,540⟩,
  ⟨[15,15,13,9],0x1,0x0,541⟩,
  ⟨[15,15,13,10],0x1,0x0,542⟩,
  ⟨[15,15,13,11],0x1,0x0,543⟩,
  ⟨[15,15,13,12],0x1,0x0,544⟩,
  ⟨[15,15,14,5],0x1,0x0,547⟩,
  ⟨[15,15,14,6],0x1,0x0,548⟩,
  ⟨[15,15,14,8],0x1,0x0,550⟩]
def gateData120 : Array RowGate := #[
  ⟨[15,15,14,9],0x1,0x0,551⟩,
  ⟨[15,15,14,10],0x1,0x0,552⟩,
  ⟨[15,15,14,11],0x1,0x0,553⟩,
  ⟨[15,15,15,7],0x1,0x0,559⟩,
  ⟨[15,15,15,8],0x1,0x0,560⟩,
  ⟨[15,15,15,9],0x1,0x0,561⟩,
  ⟨[15,15,15,10],0x1,0x0,562⟩,
  ⟨[15,15,15,19],0x1,0x0,568⟩,
  ⟨[15,15,15,20],0x1,0x0,569⟩,
  ⟨[15,15,16,18],0x1,0x0,570⟩,
  ⟨[15,15,16,19],0x1,0x0,571⟩,
  ⟨[15,15,17,17],0x1,0x0,572⟩,
  ⟨[15,15,17,18],0x1,0x0,573⟩,
  ⟨[15,16,16,16],0x1,0x0,632⟩,
  ⟨[15,16,16,18],0x1,0x0,633⟩,
  ⟨[15,16,17,17],0x1,0x0,635⟩]
def gateData121 : Array RowGate := #[
  ⟨[16,9,9,8],0x1,0x0,383⟩,
  ⟨[16,9,9,9],0x1,0x0,384⟩,
  ⟨[16,10,9,8],0x1,0x0,388⟩,
  ⟨[16,10,9,9],0x1,0x0,389⟩,
  ⟨[16,10,10,7],0x1,0x0,391⟩,
  ⟨[16,10,10,8],0x1,0x0,392⟩,
  ⟨[16,10,10,9],0x1,0x0,393⟩,
  ⟨[16,10,10,10],0x1,0x0,394⟩,
  ⟨[16,11,9,8],0x1,0x0,395⟩,
  ⟨[16,11,9,9],0x1,0x0,396⟩,
  ⟨[16,11,10,7],0x1,0x0,400⟩,
  ⟨[16,11,10,8],0x1,0x0,401⟩,
  ⟨[16,11,10,9],0x1,0x0,402⟩,
  ⟨[16,11,10,10],0x1,0x0,403⟩,
  ⟨[16,11,11,7],0x1,0x0,405⟩,
  ⟨[16,11,11,8],0x1,0x0,406⟩]
def gateData122 : Array RowGate := #[
  ⟨[16,11,11,9],0x1,0x0,407⟩,
  ⟨[16,11,11,10],0x1,0x0,408⟩,
  ⟨[16,11,11,11],0x1,0x0,409⟩,
  ⟨[16,12,9,8],0x1,0x0,422⟩,
  ⟨[16,12,9,9],0x1,0x0,423⟩,
  ⟨[16,12,10,7],0x1,0x0,425⟩,
  ⟨[16,12,10,8],0x1,0x0,426⟩,
  ⟨[16,12,10,9],0x1,0x0,427⟩,
  ⟨[16,12,10,10],0x1,0x0,428⟩,
  ⟨[16,12,11,7],0x1,0x0,429⟩,
  ⟨[16,12,11,8],0x1,0x0,430⟩,
  ⟨[16,12,11,9],0x1,0x0,431⟩,
  ⟨[16,12,11,10],0x1,0x0,432⟩,
  ⟨[16,12,11,11],0x1,0x0,433⟩,
  ⟨[16,12,12,6],0x1,0x0,434⟩,
  ⟨[16,12,12,7],0x1,0x0,435⟩]
def gateData123 : Array RowGate := #[
  ⟨[16,12,12,8],0x1,0x0,436⟩,
  ⟨[16,12,12,9],0x1,0x0,437⟩,
  ⟨[16,12,12,10],0x1,0x0,438⟩,
  ⟨[16,12,12,11],0x1,0x0,439⟩,
  ⟨[16,12,12,12],0x1,0x0,440⟩,
  ⟨[16,13,9,8],0x1,0x0,451⟩,
  ⟨[16,13,9,9],0x1,0x0,452⟩,
  ⟨[16,13,10,7],0x1,0x0,454⟩,
  ⟨[16,13,10,8],0x1,0x0,455⟩,
  ⟨[16,13,10,9],0x1,0x0,456⟩,
  ⟨[16,13,10,10],0x1,0x0,457⟩,
  ⟨[16,13,11,7],0x1,0x0,458⟩,
  ⟨[16,13,11,8],0x1,0x0,459⟩,
  ⟨[16,13,11,9],0x1,0x0,460⟩,
  ⟨[16,13,11,10],0x1,0x0,461⟩,
  ⟨[16,13,11,11],0x1,0x0,462⟩]
def gateData124 : Array RowGate := #[
  ⟨[16,13,12,6],0x1,0x0,463⟩,
  ⟨[16,13,12,7],0x1,0x0,464⟩,
  ⟨[16,13,12,8],0x1,0x0,465⟩,
  ⟨[16,13,12,9],0x1,0x0,466⟩,
  ⟨[16,13,12,10],0x1,0x0,467⟩,
  ⟨[16,13,12,11],0x1,0x0,468⟩,
  ⟨[16,13,12,12],0x1,0x0,469⟩,
  ⟨[16,13,13,6],0x1,0x0,470⟩,
  ⟨[16,13,13,7],0x1,0x0,471⟩,
  ⟨[16,13,13,8],0x1,0x0,472⟩,
  ⟨[16,13,13,9],0x1,0x0,473⟩,
  ⟨[16,13,13,10],0x1,0x0,474⟩,
  ⟨[16,13,13,11],0x1,0x0,475⟩,
  ⟨[16,13,13,12],0x1,0x0,476⟩,
  ⟨[16,14,9,8],0x1,0x0,481⟩,
  ⟨[16,14,9,9],0x1,0x0,482⟩]
def gateData125 : Array RowGate := #[
  ⟨[16,14,10,7],0x1,0x0,483⟩,
  ⟨[16,14,10,8],0x1,0x0,484⟩,
  ⟨[16,14,10,9],0x1,0x0,485⟩,
  ⟨[16,14,10,10],0x1,0x0,486⟩,
  ⟨[16,14,11,7],0x1,0x0,488⟩,
  ⟨[16,14,11,8],0x1,0x0,489⟩,
  ⟨[16,14,11,9],0x1,0x0,490⟩,
  ⟨[16,14,11,10],0x1,0x0,491⟩,
  ⟨[16,14,11,11],0x1,0x0,492⟩,
  ⟨[16,14,12,6],0x1,0x0,495⟩,
  ⟨[16,14,12,7],0x1,0x0,496⟩,
  ⟨[16,14,12,8],0x1,0x0,497⟩,
  ⟨[16,14,12,9],0x1,0x0,498⟩,
  ⟨[16,14,12,10],0x1,0x0,499⟩,
  ⟨[16,14,12,11],0x1,0x0,500⟩,
  ⟨[16,14,12,12],0x1,0x0,501⟩]
def gateData126 : Array RowGate := #[
  ⟨[16,14,13,6],0x1,0x0,502⟩,
  ⟨[16,14,13,7],0x1,0x0,503⟩,
  ⟨[16,14,13,8],0x1,0x0,504⟩,
  ⟨[16,14,13,9],0x1,0x0,505⟩,
  ⟨[16,14,13,10],0x1,0x0,506⟩,
  ⟨[16,14,13,11],0x1,0x0,507⟩,
  ⟨[16,14,14,5],0x1,0x0,510⟩,
  ⟨[16,14,14,6],0x1,0x0,511⟩,
  ⟨[16,14,14,7],0x1,0x0,512⟩,
  ⟨[16,14,14,8],0x1,0x0,513⟩,
  ⟨[16,14,14,9],0x1,0x0,514⟩,
  ⟨[16,14,14,10],0x1,0x0,515⟩,
  ⟨[16,15,9,8],0x1,0x0,520⟩,
  ⟨[16,15,9,9],0x1,0x0,521⟩,
  ⟨[16,15,10,7],0x1,0x0,522⟩,
  ⟨[16,15,10,8],0x1,0x0,523⟩]
def gateData127 : Array RowGate := #[
  ⟨[16,15,10,9],0x1,0x0,524⟩,
  ⟨[16,15,10,10],0x1,0x0,525⟩,
  ⟨[16,15,11,7],0x1,0x0,526⟩,
  ⟨[16,15,11,8],0x1,0x0,527⟩,
  ⟨[16,15,11,9],0x1,0x0,528⟩,
  ⟨[16,15,11,10],0x1,0x0,529⟩,
  ⟨[16,15,11,11],0x1,0x0,530⟩,
  ⟨[16,15,12,6],0x1,0x0,531⟩,
  ⟨[16,15,12,7],0x1,0x0,532⟩,
  ⟨[16,15,12,8],0x1,0x0,533⟩,
  ⟨[16,15,12,9],0x1,0x0,534⟩,
  ⟨[16,15,12,10],0x1,0x0,535⟩,
  ⟨[16,15,12,11],0x1,0x0,536⟩,
  ⟨[16,15,13,6],0x1,0x0,538⟩,
  ⟨[16,15,13,7],0x1,0x0,539⟩,
  ⟨[16,15,13,8],0x1,0x0,540⟩]
def gateData128 : Array RowGate := #[
  ⟨[16,15,13,9],0x1,0x0,541⟩,
  ⟨[16,15,13,10],0x1,0x0,542⟩,
  ⟨[16,15,14,5],0x1,0x0,547⟩,
  ⟨[16,15,14,6],0x1,0x0,548⟩,
  ⟨[16,15,14,8],0x1,0x0,550⟩,
  ⟨[16,15,14,9],0x1,0x0,551⟩,
  ⟨[16,15,15,7],0x1,0x0,559⟩,
  ⟨[16,15,15,8],0x1,0x0,560⟩,
  ⟨[16,16,9,8],0x1,0x0,574⟩,
  ⟨[16,16,9,9],0x1,0x0,575⟩,
  ⟨[16,16,10,7],0x1,0x0,576⟩,
  ⟨[16,16,10,8],0x1,0x0,577⟩,
  ⟨[16,16,10,9],0x1,0x0,578⟩,
  ⟨[16,16,10,10],0x1,0x0,579⟩,
  ⟨[16,16,11,7],0x1,0x0,580⟩,
  ⟨[16,16,11,8],0x1,0x0,581⟩]
def gateData129 : Array RowGate := #[
  ⟨[16,16,11,9],0x1,0x0,582⟩,
  ⟨[16,16,11,10],0x1,0x0,583⟩,
  ⟨[16,16,11,11],0x1,0x0,584⟩,
  ⟨[16,16,12,6],0x1,0x0,585⟩,
  ⟨[16,16,12,7],0x1,0x0,586⟩,
  ⟨[16,16,12,8],0x1,0x0,587⟩,
  ⟨[16,16,12,9],0x1,0x0,588⟩,
  ⟨[16,16,12,10],0x1,0x0,589⟩,
  ⟨[16,16,13,6],0x1,0x0,592⟩,
  ⟨[16,16,13,7],0x1,0x0,593⟩,
  ⟨[16,16,13,8],0x1,0x0,594⟩,
  ⟨[16,16,13,9],0x1,0x0,595⟩,
  ⟨[16,16,14,6],0x1,0x0,601⟩,
  ⟨[16,16,14,7],0x1,0x0,602⟩,
  ⟨[16,16,14,8],0x1,0x0,603⟩,
  ⟨[16,16,15,6],0x1,0x0,611⟩]
def gateData130 : Array RowGate := #[
  ⟨[16,16,16,5],0x1,0x0,621⟩,
  ⟨[16,16,16,6],0x1,0x0,622⟩,
  ⟨[17,9,9,8],0x1,0x0,383⟩,
  ⟨[17,9,9,9],0x1,0x0,384⟩,
  ⟨[17,10,9,8],0x1,0x0,388⟩,
  ⟨[17,10,9,9],0x1,0x0,389⟩,
  ⟨[17,10,10,7],0x1,0x0,391⟩,
  ⟨[17,10,10,8],0x1,0x0,392⟩,
  ⟨[17,10,10,9],0x1,0x0,393⟩,
  ⟨[17,10,10,10],0x1,0x0,394⟩,
  ⟨[17,11,9,8],0x1,0x0,395⟩,
  ⟨[17,11,9,9],0x1,0x0,396⟩,
  ⟨[17,11,10,7],0x1,0x0,400⟩,
  ⟨[17,11,10,8],0x1,0x0,401⟩,
  ⟨[17,11,10,9],0x1,0x0,402⟩,
  ⟨[17,11,10,10],0x1,0x0,403⟩]
def gateData131 : Array RowGate := #[
  ⟨[17,11,11,7],0x1,0x0,405⟩,
  ⟨[17,11,11,8],0x1,0x0,406⟩,
  ⟨[17,11,11,9],0x1,0x0,407⟩,
  ⟨[17,11,11,10],0x1,0x0,408⟩,
  ⟨[17,11,11,11],0x1,0x0,409⟩,
  ⟨[17,12,9,8],0x1,0x0,422⟩,
  ⟨[17,12,9,9],0x1,0x0,423⟩,
  ⟨[17,12,10,7],0x1,0x0,425⟩,
  ⟨[17,12,10,8],0x1,0x0,426⟩,
  ⟨[17,12,10,9],0x1,0x0,427⟩,
  ⟨[17,12,10,10],0x1,0x0,428⟩,
  ⟨[17,12,11,7],0x1,0x0,429⟩,
  ⟨[17,12,11,8],0x1,0x0,430⟩,
  ⟨[17,12,11,9],0x1,0x0,431⟩,
  ⟨[17,12,11,10],0x1,0x0,432⟩,
  ⟨[17,12,11,11],0x1,0x0,433⟩]
def gateData132 : Array RowGate := #[
  ⟨[17,12,12,6],0x1,0x0,434⟩,
  ⟨[17,12,12,7],0x1,0x0,435⟩,
  ⟨[17,12,12,8],0x1,0x0,436⟩,
  ⟨[17,12,12,9],0x1,0x0,437⟩,
  ⟨[17,12,12,10],0x1,0x0,438⟩,
  ⟨[17,12,12,11],0x1,0x0,439⟩,
  ⟨[17,12,12,12],0x1,0x0,440⟩,
  ⟨[17,13,9,8],0x1,0x0,451⟩,
  ⟨[17,13,9,9],0x1,0x0,452⟩,
  ⟨[17,13,10,7],0x1,0x0,454⟩,
  ⟨[17,13,10,8],0x1,0x0,455⟩,
  ⟨[17,13,10,9],0x1,0x0,456⟩,
  ⟨[17,13,10,10],0x1,0x0,457⟩,
  ⟨[17,13,11,7],0x1,0x0,458⟩,
  ⟨[17,13,11,8],0x1,0x0,459⟩,
  ⟨[17,13,11,9],0x1,0x0,460⟩]
def gateData133 : Array RowGate := #[
  ⟨[17,13,11,10],0x1,0x0,461⟩,
  ⟨[17,13,11,11],0x1,0x0,462⟩,
  ⟨[17,13,12,6],0x1,0x0,463⟩,
  ⟨[17,13,12,7],0x1,0x0,464⟩,
  ⟨[17,13,12,8],0x1,0x0,465⟩,
  ⟨[17,13,12,9],0x1,0x0,466⟩,
  ⟨[17,13,12,10],0x1,0x0,467⟩,
  ⟨[17,13,12,11],0x1,0x0,468⟩,
  ⟨[17,13,13,6],0x1,0x0,470⟩,
  ⟨[17,13,13,7],0x1,0x0,471⟩,
  ⟨[17,13,13,8],0x1,0x0,472⟩,
  ⟨[17,13,13,9],0x1,0x0,473⟩,
  ⟨[17,13,13,10],0x1,0x0,474⟩,
  ⟨[17,14,9,8],0x1,0x0,481⟩,
  ⟨[17,14,9,9],0x1,0x0,482⟩,
  ⟨[17,14,10,7],0x1,0x0,483⟩]
def gateData134 : Array RowGate := #[
  ⟨[17,14,10,8],0x1,0x0,484⟩,
  ⟨[17,14,10,9],0x1,0x0,485⟩,
  ⟨[17,14,10,10],0x1,0x0,486⟩,
  ⟨[17,14,11,7],0x1,0x0,488⟩,
  ⟨[17,14,11,8],0x1,0x0,489⟩,
  ⟨[17,14,11,9],0x1,0x0,490⟩,
  ⟨[17,14,11,10],0x1,0x0,491⟩,
  ⟨[17,14,11,11],0x1,0x0,492⟩,
  ⟨[17,14,12,6],0x1,0x0,495⟩,
  ⟨[17,14,12,7],0x1,0x0,496⟩,
  ⟨[17,14,12,8],0x1,0x0,497⟩,
  ⟨[17,14,12,9],0x1,0x0,498⟩,
  ⟨[17,14,12,10],0x1,0x0,499⟩,
  ⟨[17,14,13,6],0x1,0x0,502⟩,
  ⟨[17,14,13,7],0x1,0x0,503⟩,
  ⟨[17,14,13,8],0x1,0x0,504⟩]
def gateData135 : Array RowGate := #[
  ⟨[17,14,13,9],0x1,0x0,505⟩,
  ⟨[17,14,14,5],0x1,0x0,510⟩,
  ⟨[17,14,14,6],0x1,0x0,511⟩,
  ⟨[17,14,14,7],0x1,0x0,512⟩,
  ⟨[17,14,14,8],0x1,0x0,513⟩,
  ⟨[17,15,9,8],0x1,0x0,520⟩,
  ⟨[17,15,9,9],0x1,0x0,521⟩,
  ⟨[17,15,10,7],0x1,0x0,522⟩,
  ⟨[17,15,10,8],0x1,0x0,523⟩,
  ⟨[17,15,10,9],0x1,0x0,524⟩,
  ⟨[17,15,10,10],0x1,0x0,525⟩,
  ⟨[17,15,11,7],0x1,0x0,526⟩,
  ⟨[17,15,11,8],0x1,0x0,527⟩,
  ⟨[17,15,11,9],0x1,0x0,528⟩,
  ⟨[17,15,11,10],0x1,0x0,529⟩,
  ⟨[17,15,12,6],0x1,0x0,531⟩]
def gateData136 : Array RowGate := #[
  ⟨[17,15,12,7],0x1,0x0,532⟩,
  ⟨[17,15,12,8],0x1,0x0,533⟩,
  ⟨[17,15,12,9],0x1,0x0,534⟩,
  ⟨[17,15,13,6],0x1,0x0,538⟩,
  ⟨[17,15,13,7],0x1,0x0,539⟩,
  ⟨[17,15,13,8],0x1,0x0,540⟩,
  ⟨[17,15,14,5],0x1,0x0,547⟩,
  ⟨[17,15,14,6],0x1,0x0,548⟩,
  ⟨[17,16,9,8],0x1,0x0,574⟩,
  ⟨[17,16,9,9],0x1,0x0,575⟩,
  ⟨[17,16,10,7],0x1,0x0,576⟩,
  ⟨[17,16,10,8],0x1,0x0,577⟩,
  ⟨[17,16,10,9],0x1,0x0,578⟩,
  ⟨[17,16,10,10],0x1,0x0,579⟩,
  ⟨[17,16,11,7],0x1,0x0,580⟩,
  ⟨[17,16,11,8],0x1,0x0,581⟩]
def gateData137 : Array RowGate := #[
  ⟨[17,16,11,9],0x1,0x0,582⟩,
  ⟨[17,16,12,6],0x1,0x0,585⟩,
  ⟨[17,16,12,7],0x1,0x0,586⟩,
  ⟨[17,16,12,8],0x1,0x0,587⟩,
  ⟨[17,16,13,6],0x1,0x0,592⟩,
  ⟨[17,16,13,7],0x1,0x0,593⟩,
  ⟨[17,16,14,6],0x1,0x0,601⟩,
  ⟨[17,17,9,8],0x1,0x0,637⟩,
  ⟨[17,17,9,9],0x1,0x0,638⟩,
  ⟨[17,17,10,7],0x1,0x0,639⟩,
  ⟨[17,17,10,8],0x1,0x0,640⟩,
  ⟨[17,17,10,9],0x1,0x0,641⟩,
  ⟨[17,17,11,7],0x1,0x0,643⟩,
  ⟨[17,17,11,8],0x1,0x0,644⟩,
  ⟨[17,17,12,6],0x1,0x0,648⟩,
  ⟨[17,17,12,7],0x1,0x0,649⟩]
def gateData138 : Array RowGate := #[
  ⟨[17,17,13,6],0x1,0x0,655⟩,
  ⟨[18,9,9,8],0x1,0x0,383⟩,
  ⟨[18,9,9,9],0x1,0x0,384⟩,
  ⟨[18,10,9,8],0x1,0x0,388⟩,
  ⟨[18,10,9,9],0x1,0x0,389⟩,
  ⟨[18,10,10,7],0x1,0x0,391⟩,
  ⟨[18,10,10,8],0x1,0x0,392⟩,
  ⟨[18,10,10,9],0x1,0x0,393⟩,
  ⟨[18,10,10,10],0x1,0x0,394⟩,
  ⟨[18,11,9,8],0x1,0x0,395⟩,
  ⟨[18,11,9,9],0x1,0x0,396⟩,
  ⟨[18,11,10,7],0x1,0x0,400⟩,
  ⟨[18,11,10,8],0x1,0x0,401⟩,
  ⟨[18,11,10,9],0x1,0x0,402⟩,
  ⟨[18,11,10,10],0x1,0x0,403⟩,
  ⟨[18,11,11,7],0x1,0x0,405⟩]
def gateData139 : Array RowGate := #[
  ⟨[18,11,11,8],0x1,0x0,406⟩,
  ⟨[18,11,11,9],0x1,0x0,407⟩,
  ⟨[18,11,11,10],0x1,0x0,408⟩,
  ⟨[18,11,11,11],0x1,0x0,409⟩,
  ⟨[18,12,9,8],0x1,0x0,422⟩,
  ⟨[18,12,9,9],0x1,0x0,423⟩,
  ⟨[18,12,10,7],0x1,0x0,425⟩,
  ⟨[18,12,10,8],0x1,0x0,426⟩,
  ⟨[18,12,10,9],0x1,0x0,427⟩,
  ⟨[18,12,10,10],0x1,0x0,428⟩,
  ⟨[18,12,11,7],0x1,0x0,429⟩,
  ⟨[18,12,11,8],0x1,0x0,430⟩,
  ⟨[18,12,11,9],0x1,0x0,431⟩,
  ⟨[18,12,11,10],0x1,0x0,432⟩,
  ⟨[18,12,11,11],0x1,0x0,433⟩,
  ⟨[18,12,12,6],0x1,0x0,434⟩]
def gateData140 : Array RowGate := #[
  ⟨[18,12,12,7],0x1,0x0,435⟩,
  ⟨[18,12,12,8],0x1,0x0,436⟩,
  ⟨[18,12,12,9],0x1,0x0,437⟩,
  ⟨[18,12,12,10],0x1,0x0,438⟩,
  ⟨[18,13,9,8],0x1,0x0,451⟩,
  ⟨[18,13,9,9],0x1,0x0,452⟩,
  ⟨[18,13,10,7],0x1,0x0,454⟩,
  ⟨[18,13,10,8],0x1,0x0,455⟩,
  ⟨[18,13,10,9],0x1,0x0,456⟩,
  ⟨[18,13,10,10],0x1,0x0,457⟩,
  ⟨[18,13,11,7],0x1,0x0,458⟩,
  ⟨[18,13,11,8],0x1,0x0,459⟩,
  ⟨[18,13,11,9],0x1,0x0,460⟩,
  ⟨[18,13,11,10],0x1,0x0,461⟩,
  ⟨[18,13,12,6],0x1,0x0,463⟩,
  ⟨[18,13,12,7],0x1,0x0,464⟩]
def gateData141 : Array RowGate := #[
  ⟨[18,13,12,8],0x1,0x0,465⟩,
  ⟨[18,13,12,9],0x1,0x0,466⟩,
  ⟨[18,13,13,6],0x1,0x0,470⟩,
  ⟨[18,13,13,7],0x1,0x0,471⟩,
  ⟨[18,13,13,8],0x1,0x0,472⟩,
  ⟨[18,14,9,8],0x1,0x0,481⟩,
  ⟨[18,14,9,9],0x1,0x0,482⟩,
  ⟨[18,14,10,7],0x1,0x0,483⟩,
  ⟨[18,14,10,8],0x1,0x0,484⟩,
  ⟨[18,14,10,9],0x1,0x0,485⟩,
  ⟨[18,14,10,10],0x1,0x0,486⟩,
  ⟨[18,14,11,7],0x1,0x0,488⟩,
  ⟨[18,14,11,8],0x1,0x0,489⟩,
  ⟨[18,14,11,9],0x1,0x0,490⟩,
  ⟨[18,14,12,6],0x1,0x0,495⟩,
  ⟨[18,14,12,7],0x1,0x0,496⟩]
def gateData142 : Array RowGate := #[
  ⟨[18,14,12,8],0x1,0x0,497⟩,
  ⟨[18,14,13,6],0x1,0x0,502⟩,
  ⟨[18,14,13,7],0x1,0x0,503⟩,
  ⟨[18,14,14,5],0x1,0x0,510⟩,
  ⟨[18,14,14,6],0x1,0x0,511⟩,
  ⟨[18,15,9,8],0x1,0x0,520⟩,
  ⟨[18,15,9,9],0x1,0x0,521⟩,
  ⟨[18,15,10,7],0x1,0x0,522⟩,
  ⟨[18,15,10,8],0x1,0x0,523⟩,
  ⟨[18,15,10,9],0x1,0x0,524⟩,
  ⟨[18,15,11,7],0x1,0x0,526⟩,
  ⟨[18,15,11,8],0x1,0x0,527⟩,
  ⟨[18,15,12,6],0x1,0x0,531⟩,
  ⟨[18,15,12,7],0x1,0x0,532⟩,
  ⟨[18,15,13,6],0x1,0x0,538⟩,
  ⟨[18,15,14,5],0x1,0x0,547⟩]
def gateData143 : Array RowGate := #[
  ⟨[18,16,9,8],0x1,0x0,574⟩,
  ⟨[18,16,9,9],0x1,0x0,575⟩,
  ⟨[18,16,10,7],0x1,0x0,576⟩,
  ⟨[18,16,10,8],0x1,0x0,577⟩,
  ⟨[18,16,11,7],0x1,0x0,580⟩,
  ⟨[18,16,12,6],0x1,0x0,585⟩,
  ⟨[18,17,9,8],0x1,0x0,637⟩,
  ⟨[18,17,10,7],0x1,0x0,639⟩,
  ⟨[18,18,17,17],0x1,0x0,780⟩,
  ⟨[18,18,18,16],0x1,0x0,793⟩,
  ⟨[19,9,9,8],0x1,0x0,383⟩,
  ⟨[19,9,9,9],0x1,0x0,384⟩,
  ⟨[19,10,9,8],0x1,0x0,388⟩,
  ⟨[19,10,9,9],0x1,0x0,389⟩,
  ⟨[19,10,10,7],0x1,0x0,391⟩,
  ⟨[19,10,10,8],0x1,0x0,392⟩]
def gateData144 : Array RowGate := #[
  ⟨[19,10,10,9],0x1,0x0,393⟩,
  ⟨[19,10,10,10],0x1,0x0,394⟩,
  ⟨[19,11,9,8],0x1,0x0,395⟩,
  ⟨[19,11,9,9],0x1,0x0,396⟩,
  ⟨[19,11,10,7],0x1,0x0,400⟩,
  ⟨[19,11,10,8],0x1,0x0,401⟩,
  ⟨[19,11,10,9],0x1,0x0,402⟩,
  ⟨[19,11,10,10],0x1,0x0,403⟩,
  ⟨[19,11,11,7],0x1,0x0,405⟩,
  ⟨[19,11,11,8],0x1,0x0,406⟩,
  ⟨[19,11,11,9],0x1,0x0,407⟩,
  ⟨[19,11,11,10],0x1,0x0,408⟩,
  ⟨[19,12,9,8],0x1,0x0,422⟩,
  ⟨[19,12,9,9],0x1,0x0,423⟩,
  ⟨[19,12,10,7],0x1,0x0,425⟩,
  ⟨[19,12,10,8],0x1,0x0,426⟩]
def gateData145 : Array RowGate := #[
  ⟨[19,12,10,9],0x1,0x0,427⟩,
  ⟨[19,12,10,10],0x1,0x0,428⟩,
  ⟨[19,12,11,7],0x1,0x0,429⟩,
  ⟨[19,12,11,8],0x1,0x0,430⟩,
  ⟨[19,12,11,9],0x1,0x0,431⟩,
  ⟨[19,12,12,6],0x1,0x0,434⟩,
  ⟨[19,12,12,7],0x1,0x0,435⟩,
  ⟨[19,12,12,8],0x1,0x0,436⟩,
  ⟨[19,13,9,8],0x1,0x0,451⟩,
  ⟨[19,13,9,9],0x1,0x0,452⟩,
  ⟨[19,13,10,7],0x1,0x0,454⟩,
  ⟨[19,13,10,8],0x1,0x0,455⟩,
  ⟨[19,13,10,9],0x1,0x0,456⟩,
  ⟨[19,13,11,7],0x1,0x0,458⟩,
  ⟨[19,13,11,8],0x1,0x0,459⟩,
  ⟨[19,13,12,6],0x1,0x0,463⟩]
def gateData146 : Array RowGate := #[
  ⟨[19,13,12,7],0x1,0x0,464⟩,
  ⟨[19,13,13,6],0x1,0x0,470⟩,
  ⟨[19,14,9,8],0x1,0x0,481⟩,
  ⟨[19,14,9,9],0x1,0x0,482⟩,
  ⟨[19,14,10,7],0x1,0x0,483⟩,
  ⟨[19,14,10,8],0x1,0x0,484⟩,
  ⟨[19,14,11,7],0x1,0x0,488⟩,
  ⟨[19,14,12,6],0x1,0x0,495⟩,
  ⟨[19,15,9,8],0x1,0x0,520⟩,
  ⟨[19,15,10,7],0x1,0x0,522⟩,
  ⟨[19,17,17,17],0x1,0x0,708⟩,
  ⟨[19,18,17,16],0x1,0x0,779⟩,
  ⟨[19,18,18,15],0x1,0x0,792⟩,
  ⟨[19,19,16,16],0x1,0x0,852⟩,
  ⟨[19,19,17,15],0x1,0x0,863⟩,
  ⟨[19,19,18,14],0x1,0x0,874⟩]
def gateData147 : Array RowGate := #[
  ⟨[19,19,19,13],0x1,0x0,884⟩,
  ⟨[20,9,9,8],0x1,0x0,383⟩,
  ⟨[20,9,9,9],0x1,0x0,384⟩,
  ⟨[20,10,9,8],0x1,0x0,388⟩,
  ⟨[20,10,9,9],0x1,0x0,389⟩,
  ⟨[20,10,10,7],0x1,0x0,391⟩,
  ⟨[20,10,10,8],0x1,0x0,392⟩,
  ⟨[20,10,10,9],0x1,0x0,393⟩,
  ⟨[20,10,10,10],0x1,0x0,394⟩,
  ⟨[20,11,9,8],0x1,0x0,395⟩,
  ⟨[20,11,9,9],0x1,0x0,396⟩,
  ⟨[20,11,10,7],0x1,0x0,400⟩,
  ⟨[20,11,10,8],0x1,0x0,401⟩,
  ⟨[20,11,10,9],0x1,0x0,402⟩,
  ⟨[20,11,11,7],0x1,0x0,405⟩,
  ⟨[20,11,11,8],0x1,0x0,406⟩]
def gateData148 : Array RowGate := #[
  ⟨[20,12,9,8],0x1,0x0,422⟩,
  ⟨[20,12,9,9],0x1,0x0,423⟩,
  ⟨[20,12,10,7],0x1,0x0,425⟩,
  ⟨[20,12,10,8],0x1,0x0,426⟩,
  ⟨[20,12,11,7],0x1,0x0,429⟩,
  ⟨[20,12,12,6],0x1,0x0,434⟩,
  ⟨[20,13,9,8],0x1,0x0,451⟩,
  ⟨[20,13,10,7],0x1,0x0,454⟩,
  ⟨[20,17,17,16],0x1,0x0,707⟩,
  ⟨[20,18,16,16],0x1,0x0,767⟩,
  ⟨[20,18,17,15],0x1,0x0,778⟩,
  ⟨[20,18,18,14],0x1,0x0,791⟩,
  ⟨[20,19,16,15],0x1,0x0,851⟩,
  ⟨[20,19,17,14],0x1,0x0,862⟩,
  ⟨[20,19,18,13],0x1,0x0,873⟩,
  ⟨[20,19,19,12],0x1,0x0,883⟩]
def gateData149 : Array RowGate := #[
  ⟨[20,20,15,15],0x1,0x0,931⟩,
  ⟨[20,20,16,14],0x1,0x0,941⟩,
  ⟨[20,20,17,13],0x1,0x0,950⟩,
  ⟨[20,20,18,12],0x1,0x0,959⟩,
  ⟨[20,20,19,11],0x1,0x0,967⟩,
  ⟨[20,20,20,10],0x1,0x0,974⟩,
  ⟨[21,9,9,8],0x1,0x0,383⟩,
  ⟨[21,9,9,9],0x1,0x0,384⟩,
  ⟨[21,10,9,8],0x1,0x0,388⟩,
  ⟨[21,10,9,9],0x1,0x0,389⟩,
  ⟨[21,10,10,7],0x1,0x0,391⟩,
  ⟨[21,10,10,8],0x1,0x0,392⟩,
  ⟨[21,11,9,8],0x1,0x0,395⟩,
  ⟨[21,11,10,7],0x1,0x0,400⟩,
  ⟨[21,17,16,16],0x1,0x0,695⟩,
  ⟨[21,17,17,15],0x1,0x0,706⟩]
def gateData150 : Array RowGate := #[
  ⟨[21,18,16,15],0x1,0x0,766⟩,
  ⟨[21,18,17,14],0x1,0x0,777⟩,
  ⟨[21,18,18,13],0x1,0x0,790⟩,
  ⟨[21,19,15,15],0x1,0x0,840⟩,
  ⟨[21,19,16,14],0x1,0x0,850⟩,
  ⟨[21,19,17,13],0x1,0x0,861⟩,
  ⟨[21,19,18,12],0x1,0x0,872⟩,
  ⟨[21,19,19,11],0x1,0x0,882⟩,
  ⟨[21,20,15,14],0x1,0x0,930⟩,
  ⟨[21,20,16,13],0x1,0x0,940⟩,
  ⟨[21,20,17,12],0x1,0x0,949⟩,
  ⟨[21,20,18,11],0x1,0x0,958⟩,
  ⟨[21,20,19,10],0x1,0x0,966⟩,
  ⟨[21,20,20,9],0x1,0x0,973⟩,
  ⟨[21,21,14,14],0x1,0x0,1010⟩,
  ⟨[21,21,15,13],0x1,0x0,1019⟩]
def gateData151 : Array RowGate := #[
  ⟨[21,21,16,12],0x1,0x0,1027⟩,
  ⟨[21,21,17,11],0x1,0x0,1034⟩,
  ⟨[21,21,18,10],0x1,0x0,1041⟩,
  ⟨[21,21,19,9],0x1,0x0,1047⟩,
  ⟨[21,21,20,8],0x1,0x0,1052⟩,
  ⟨[21,21,21,7],0x1,0x0,1056⟩,
  ⟨[22,9,9,8],0x1,0x0,383⟩,
  ⟨[22,16,16,16],0x1,0x0,632⟩,
  ⟨[22,17,16,15],0x1,0x0,694⟩,
  ⟨[22,17,17,14],0x1,0x0,705⟩,
  ⟨[22,18,15,15],0x1,0x0,755⟩,
  ⟨[22,18,16,14],0x1,0x0,765⟩,
  ⟨[22,18,17,13],0x1,0x0,776⟩,
  ⟨[22,18,18,12],0x1,0x0,789⟩,
  ⟨[22,19,15,14],0x1,0x0,839⟩,
  ⟨[22,19,16,13],0x1,0x0,849⟩]
def gateData152 : Array RowGate := #[
  ⟨[22,19,17,12],0x1,0x0,860⟩,
  ⟨[22,19,18,11],0x1,0x0,871⟩,
  ⟨[22,19,19,10],0x1,0x0,881⟩,
  ⟨[22,20,14,14],0x1,0x0,920⟩,
  ⟨[22,20,15,13],0x1,0x0,929⟩,
  ⟨[22,20,16,12],0x1,0x0,939⟩,
  ⟨[22,20,17,11],0x1,0x0,948⟩,
  ⟨[22,20,18,10],0x1,0x0,957⟩,
  ⟨[22,20,19,9],0x1,0x0,965⟩,
  ⟨[22,20,20,8],0x1,0x0,972⟩,
  ⟨[22,21,14,13],0x1,0x0,1009⟩,
  ⟨[22,21,15,12],0x1,0x0,1018⟩,
  ⟨[22,21,16,11],0x1,0x0,1026⟩,
  ⟨[22,21,17,10],0x1,0x0,1033⟩,
  ⟨[22,21,18,9],0x1,0x0,1040⟩,
  ⟨[22,21,19,8],0x1,0x0,1046⟩]
def gateData153 : Array RowGate := #[
  ⟨[22,21,20,7],0x1,0x0,1051⟩,
  ⟨[22,21,21,6],0x1,0x0,1055⟩,
  ⟨[22,22,13,13],0x1,0x0,1082⟩,
  ⟨[22,22,14,12],0x1,0x0,1090⟩,
  ⟨[22,22,15,11],0x1,0x0,1097⟩,
  ⟨[22,22,16,10],0x1,0x0,1103⟩,
  ⟨[22,22,17,9],0x1,0x0,1108⟩,
  ⟨[22,22,18,8],0x1,0x0,1113⟩,
  ⟨[22,22,19,7],0x1,0x0,1117⟩,
  ⟨[22,22,20,6],0x1,0x0,1120⟩,
  ⟨[22,22,21,5],0x1,0x0,1122⟩,
  ⟨[22,22,22,4],0x1,0x0,1123⟩,
  ⟨[23,16,16,15],0x1,0x0,631⟩,
  ⟨[23,17,15,15],0x1,0x0,683⟩,
  ⟨[23,17,16,14],0x1,0x0,693⟩,
  ⟨[23,17,17,13],0x1,0x0,704⟩]
def gateData154 : Array RowGate := #[
  ⟨[23,18,15,14],0x1,0x0,754⟩,
  ⟨[23,18,16,13],0x1,0x0,764⟩,
  ⟨[23,18,17,12],0x1,0x0,775⟩,
  ⟨[23,18,18,11],0x1,0x0,788⟩,
  ⟨[23,19,14,14],0x1,0x0,829⟩,
  ⟨[23,19,15,13],0x1,0x0,838⟩,
  ⟨[23,19,16,12],0x1,0x0,848⟩,
  ⟨[23,19,17,11],0x1,0x0,859⟩,
  ⟨[23,19,18,10],0x1,0x0,870⟩,
  ⟨[23,19,19,9],0x1,0x0,880⟩,
  ⟨[23,20,14,13],0x1,0x0,919⟩,
  ⟨[23,20,15,12],0x1,0x0,928⟩,
  ⟨[23,20,16,11],0x1,0x0,938⟩,
  ⟨[23,20,17,10],0x1,0x0,947⟩,
  ⟨[23,20,18,9],0x1,0x0,956⟩,
  ⟨[23,20,19,8],0x1,0x0,964⟩]
def gateData155 : Array RowGate := #[
  ⟨[23,20,20,7],0x1,0x0,971⟩,
  ⟨[23,21,13,13],0x1,0x0,1000⟩,
  ⟨[23,21,14,12],0x1,0x0,1008⟩,
  ⟨[23,21,15,11],0x1,0x0,1017⟩,
  ⟨[23,21,16,10],0x1,0x0,1025⟩,
  ⟨[23,21,17,9],0x1,0x0,1032⟩,
  ⟨[23,21,18,8],0x1,0x0,1039⟩,
  ⟨[23,21,19,7],0x1,0x0,1045⟩,
  ⟨[23,21,20,6],0x1,0x0,1050⟩,
  ⟨[23,21,21,5],0x1,0x0,1054⟩,
  ⟨[23,22,13,12],0x1,0x0,1081⟩,
  ⟨[23,22,14,11],0x1,0x0,1089⟩,
  ⟨[23,22,15,10],0x1,0x0,1096⟩,
  ⟨[23,22,16,9],0x1,0x0,1102⟩,
  ⟨[23,22,17,8],0x1,0x0,1107⟩,
  ⟨[23,22,18,7],0x1,0x0,1112⟩]
def gateData156 : Array RowGate := #[
  ⟨[23,22,19,6],0x1,0x0,1116⟩,
  ⟨[23,22,20,5],0x1,0x0,1119⟩,
  ⟨[23,22,21,4],0x1,0x0,1121⟩,
  ⟨[23,23,12,12],0x1,0x0,1141⟩,
  ⟨[23,23,13,11],0x1,0x0,1147⟩,
  ⟨[23,23,14,10],0x1,0x0,1153⟩,
  ⟨[23,23,15,9],0x1,0x0,1158⟩,
  ⟨[23,23,16,8],0x1,0x0,1162⟩,
  ⟨[23,23,17,7],0x1,0x0,1165⟩,
  ⟨[23,23,18,6],0x1,0x0,1168⟩,
  ⟨[23,23,19,5],0x1,0x0,1170⟩,
  ⟨[23,23,20,4],0x1,0x0,1171⟩,
  ⟨[24,16,15,15],0x1,0x0,620⟩,
  ⟨[24,16,16,14],0x1,0x0,630⟩,
  ⟨[24,17,15,14],0x1,0x0,682⟩,
  ⟨[24,17,16,13],0x1,0x0,692⟩]
def gateData157 : Array RowGate := #[
  ⟨[24,17,17,12],0x1,0x0,703⟩,
  ⟨[24,18,14,14],0x1,0x0,744⟩,
  ⟨[24,18,15,13],0x1,0x0,753⟩,
  ⟨[24,18,16,12],0x1,0x0,763⟩,
  ⟨[24,18,17,11],0x1,0x0,774⟩,
  ⟨[24,18,18,10],0x1,0x0,787⟩,
  ⟨[24,19,14,13],0x1,0x0,828⟩,
  ⟨[24,19,15,12],0x1,0x0,837⟩,
  ⟨[24,19,16,11],0x1,0x0,847⟩,
  ⟨[24,19,17,10],0x1,0x0,858⟩,
  ⟨[24,19,18,9],0x1,0x0,869⟩,
  ⟨[24,19,19,8],0x1,0x0,879⟩,
  ⟨[24,20,13,13],0x1,0x0,910⟩,
  ⟨[24,20,14,12],0x1,0x0,918⟩,
  ⟨[24,20,15,11],0x1,0x0,927⟩,
  ⟨[24,20,16,10],0x1,0x0,937⟩]
def gateData158 : Array RowGate := #[
  ⟨[24,20,17,9],0x1,0x0,946⟩,
  ⟨[24,20,18,8],0x1,0x0,955⟩,
  ⟨[24,20,19,7],0x1,0x0,963⟩,
  ⟨[24,20,20,6],0x1,0x0,970⟩,
  ⟨[24,21,13,12],0x1,0x0,999⟩,
  ⟨[24,21,14,11],0x1,0x0,1007⟩,
  ⟨[24,21,15,10],0x1,0x0,1016⟩,
  ⟨[24,21,16,9],0x1,0x0,1024⟩,
  ⟨[24,21,17,8],0x1,0x0,1031⟩,
  ⟨[24,21,18,7],0x1,0x0,1038⟩,
  ⟨[24,21,19,6],0x1,0x0,1044⟩,
  ⟨[24,21,20,5],0x1,0x0,1049⟩,
  ⟨[24,21,21,4],0x1,0x0,1053⟩,
  ⟨[24,22,12,12],0x1,0x0,1074⟩,
  ⟨[24,22,13,11],0x1,0x0,1080⟩,
  ⟨[24,22,14,10],0x1,0x0,1088⟩]
def gateData159 : Array RowGate := #[
  ⟨[24,22,15,9],0x1,0x0,1095⟩,
  ⟨[24,22,16,8],0x1,0x0,1101⟩,
  ⟨[24,22,17,7],0x1,0x0,1106⟩,
  ⟨[24,22,18,6],0x1,0x0,1111⟩,
  ⟨[24,22,19,5],0x1,0x0,1115⟩,
  ⟨[24,22,20,4],0x1,0x0,1118⟩,
  ⟨[24,23,12,11],0x1,0x0,1140⟩,
  ⟨[24,23,13,10],0x1,0x0,1146⟩,
  ⟨[24,23,14,9],0x1,0x0,1152⟩,
  ⟨[24,23,15,8],0x1,0x0,1157⟩,
  ⟨[24,23,16,7],0x1,0x0,1161⟩,
  ⟨[24,23,17,6],0x1,0x0,1164⟩,
  ⟨[24,23,18,5],0x1,0x0,1167⟩,
  ⟨[24,23,19,4],0x1,0x0,1169⟩,
  ⟨[24,24,11,11],0x1,0x0,1182⟩,
  ⟨[24,24,12,10],0x1,0x0,1187⟩]
def gateData160 : Array RowGate := #[
  ⟨[24,24,13,9],0x1,0x0,1191⟩,
  ⟨[24,24,14,8],0x1,0x0,1195⟩,
  ⟨[24,24,15,7],0x1,0x0,1198⟩,
  ⟨[24,24,16,6],0x1,0x0,1200⟩,
  ⟨[24,24,17,5],0x1,0x0,1201⟩,
  ⟨[24,24,18,4],0x1,0x0,1202⟩,
  ⟨[25,15,15,15],0x1,0x0,567⟩,
  ⟨[25,16,15,14],0x1,0x0,619⟩,
  ⟨[25,16,16,13],0x1,0x0,629⟩,
  ⟨[25,17,14,14],0x1,0x0,672⟩,
  ⟨[25,17,15,13],0x1,0x0,681⟩,
  ⟨[25,17,16,12],0x1,0x0,691⟩,
  ⟨[25,17,17,11],0x1,0x0,702⟩,
  ⟨[25,18,14,13],0x1,0x0,743⟩,
  ⟨[25,18,15,12],0x1,0x0,752⟩,
  ⟨[25,18,16,11],0x1,0x0,762⟩]
def gateData161 : Array RowGate := #[
  ⟨[25,18,17,10],0x1,0x0,773⟩,
  ⟨[25,18,18,9],0x1,0x0,786⟩,
  ⟨[25,19,13,13],0x1,0x0,819⟩,
  ⟨[25,19,14,12],0x1,0x0,827⟩,
  ⟨[25,19,15,11],0x1,0x0,836⟩,
  ⟨[25,19,16,10],0x1,0x0,846⟩,
  ⟨[25,19,17,9],0x1,0x0,857⟩,
  ⟨[25,19,18,8],0x1,0x0,868⟩,
  ⟨[25,19,19,7],0x1,0x0,878⟩,
  ⟨[25,20,13,12],0x1,0x0,909⟩,
  ⟨[25,20,14,11],0x1,0x0,917⟩,
  ⟨[25,20,15,10],0x1,0x0,926⟩,
  ⟨[25,20,16,9],0x1,0x0,936⟩,
  ⟨[25,20,17,8],0x1,0x0,945⟩,
  ⟨[25,20,18,7],0x1,0x0,954⟩,
  ⟨[25,20,19,6],0x1,0x0,962⟩]
def gateData162 : Array RowGate := #[
  ⟨[25,20,20,5],0x1,0x0,969⟩,
  ⟨[25,21,12,12],0x1,0x0,992⟩,
  ⟨[25,21,13,11],0x1,0x0,998⟩,
  ⟨[25,21,14,10],0x1,0x0,1006⟩,
  ⟨[25,21,15,9],0x1,0x0,1015⟩,
  ⟨[25,21,16,8],0x1,0x0,1023⟩,
  ⟨[25,21,17,7],0x1,0x0,1030⟩,
  ⟨[25,21,18,6],0x1,0x0,1037⟩,
  ⟨[25,21,19,5],0x1,0x0,1043⟩,
  ⟨[25,21,20,4],0x1,0x0,1048⟩,
  ⟨[25,22,12,11],0x1,0x0,1073⟩,
  ⟨[25,22,13,10],0x1,0x0,1079⟩,
  ⟨[25,22,14,9],0x1,0x0,1087⟩,
  ⟨[25,22,15,8],0x1,0x0,1094⟩,
  ⟨[25,22,16,7],0x1,0x0,1100⟩,
  ⟨[25,22,17,6],0x1,0x0,1105⟩]
def gateData163 : Array RowGate := #[
  ⟨[25,22,18,5],0x1,0x0,1110⟩,
  ⟨[25,22,19,4],0x1,0x0,1114⟩,
  ⟨[25,23,11,11],0x1,0x0,1134⟩,
  ⟨[25,23,12,10],0x1,0x0,1139⟩,
  ⟨[25,23,13,9],0x1,0x0,1145⟩,
  ⟨[25,23,14,8],0x1,0x0,1151⟩,
  ⟨[25,23,15,7],0x1,0x0,1156⟩,
  ⟨[25,23,16,6],0x1,0x0,1160⟩,
  ⟨[25,23,17,5],0x1,0x0,1163⟩,
  ⟨[25,23,18,4],0x1,0x0,1166⟩,
  ⟨[25,24,11,10],0x1,0x0,1181⟩,
  ⟨[25,24,12,9],0x1,0x0,1186⟩,
  ⟨[25,24,13,8],0x1,0x0,1190⟩,
  ⟨[25,24,14,7],0x1,0x0,1194⟩,
  ⟨[25,24,15,6],0x1,0x0,1197⟩,
  ⟨[25,24,16,5],0x1,0x0,1199⟩]
def gateData164 : Array RowGate := #[
  ⟨[25,25,10,10],0x1,0x0,1210⟩,
  ⟨[25,25,11,9],0x1,0x0,1213⟩,
  ⟨[25,25,12,8],0x1,0x0,1216⟩,
  ⟨[25,25,13,7],0x1,0x0,1218⟩,
  ⟨[25,25,14,6],0x1,0x0,1220⟩,
  ⟨[25,25,15,5],0x1,0x0,1221⟩,
  ⟨[26,15,15,14],0x1,0x0,566⟩,
  ⟨[26,16,14,14],0x1,0x0,609⟩,
  ⟨[26,16,15,13],0x1,0x0,618⟩,
  ⟨[26,16,16,12],0x1,0x0,628⟩,
  ⟨[26,17,14,13],0x1,0x0,671⟩,
  ⟨[26,17,15,12],0x1,0x0,680⟩,
  ⟨[26,17,16,11],0x1,0x0,690⟩,
  ⟨[26,17,17,10],0x1,0x0,701⟩,
  ⟨[26,18,13,13],0x1,0x0,734⟩,
  ⟨[26,18,14,12],0x1,0x0,742⟩]
def gateData165 : Array RowGate := #[
  ⟨[26,18,15,11],0x1,0x0,751⟩,
  ⟨[26,18,16,10],0x1,0x0,761⟩,
  ⟨[26,18,17,9],0x1,0x0,772⟩,
  ⟨[26,18,18,8],0x1,0x0,785⟩,
  ⟨[26,19,13,12],0x1,0x0,818⟩,
  ⟨[26,19,14,11],0x1,0x0,826⟩,
  ⟨[26,19,15,10],0x1,0x0,835⟩,
  ⟨[26,19,16,9],0x1,0x0,845⟩,
  ⟨[26,19,17,8],0x1,0x0,856⟩,
  ⟨[26,19,18,7],0x1,0x0,867⟩,
  ⟨[26,19,19,6],0x1,0x0,877⟩,
  ⟨[26,20,12,12],0x1,0x0,902⟩,
  ⟨[26,20,13,11],0x1,0x0,908⟩,
  ⟨[26,20,14,10],0x1,0x0,916⟩,
  ⟨[26,20,15,9],0x1,0x0,925⟩,
  ⟨[26,20,16,8],0x1,0x0,935⟩]
def gateData166 : Array RowGate := #[
  ⟨[26,20,17,7],0x1,0x0,944⟩,
  ⟨[26,20,18,6],0x1,0x0,953⟩,
  ⟨[26,20,19,5],0x1,0x0,961⟩,
  ⟨[26,20,20,4],0x1,0x0,968⟩,
  ⟨[26,21,12,11],0x1,0x0,991⟩,
  ⟨[26,21,13,10],0x1,0x0,997⟩,
  ⟨[26,21,14,9],0x1,0x0,1005⟩,
  ⟨[26,21,15,8],0x1,0x0,1014⟩,
  ⟨[26,21,16,7],0x1,0x0,1022⟩,
  ⟨[26,21,17,6],0x1,0x0,1029⟩,
  ⟨[26,21,18,5],0x1,0x0,1036⟩,
  ⟨[26,21,19,4],0x1,0x0,1042⟩,
  ⟨[26,22,11,11],0x1,0x0,1067⟩,
  ⟨[26,22,12,10],0x1,0x0,1072⟩,
  ⟨[26,22,13,9],0x1,0x0,1078⟩,
  ⟨[26,22,14,8],0x1,0x0,1086⟩]
def gateData167 : Array RowGate := #[
  ⟨[26,22,15,7],0x1,0x0,1093⟩,
  ⟨[26,22,16,6],0x1,0x0,1099⟩,
  ⟨[26,22,17,5],0x1,0x0,1104⟩,
  ⟨[26,22,18,4],0x1,0x0,1109⟩,
  ⟨[26,23,11,10],0x1,0x0,1133⟩,
  ⟨[26,23,12,9],0x1,0x0,1138⟩,
  ⟨[26,23,13,8],0x1,0x0,1144⟩,
  ⟨[26,23,14,7],0x1,0x0,1150⟩,
  ⟨[26,23,15,6],0x1,0x0,1155⟩,
  ⟨[26,23,16,5],0x1,0x0,1159⟩,
  ⟨[26,24,10,10],0x1,0x0,1177⟩,
  ⟨[26,24,11,9],0x1,0x0,1180⟩,
  ⟨[26,24,12,8],0x1,0x0,1185⟩,
  ⟨[26,24,13,7],0x1,0x0,1189⟩,
  ⟨[26,24,14,6],0x1,0x0,1193⟩,
  ⟨[26,24,15,5],0x1,0x0,1196⟩]
def gateData168 : Array RowGate := #[
  ⟨[26,25,10,9],0x1,0x0,1209⟩,
  ⟨[26,25,11,8],0x1,0x0,1212⟩,
  ⟨[26,25,12,7],0x1,0x0,1215⟩,
  ⟨[26,25,13,6],0x1,0x0,1217⟩,
  ⟨[26,25,14,5],0x1,0x0,1219⟩,
  ⟨[26,26,9,9],0x1,0x0,1226⟩,
  ⟨[26,26,10,8],0x1,0x0,1228⟩,
  ⟨[26,26,11,7],0x1,0x0,1229⟩,
  ⟨[26,26,12,6],0x1,0x0,1230⟩,
  ⟨[27,15,14,14],0x1,0x0,556⟩,
  ⟨[27,15,15,13],0x1,0x0,565⟩,
  ⟨[27,16,14,13],0x1,0x0,608⟩,
  ⟨[27,16,15,12],0x1,0x0,617⟩,
  ⟨[27,16,16,11],0x1,0x0,627⟩,
  ⟨[27,17,13,13],0x1,0x0,662⟩,
  ⟨[27,17,14,12],0x1,0x0,670⟩]
def gateData169 : Array RowGate := #[
  ⟨[27,17,15,11],0x1,0x0,679⟩,
  ⟨[27,17,16,10],0x1,0x0,689⟩,
  ⟨[27,17,17,9],0x1,0x0,700⟩,
  ⟨[27,18,13,12],0x1,0x0,733⟩,
  ⟨[27,18,14,11],0x1,0x0,741⟩,
  ⟨[27,18,15,10],0x1,0x0,750⟩,
  ⟨[27,18,16,9],0x1,0x0,760⟩,
  ⟨[27,18,17,8],0x1,0x0,771⟩,
  ⟨[27,18,18,7],0x1,0x0,784⟩,
  ⟨[27,19,12,12],0x1,0x0,811⟩,
  ⟨[27,19,13,11],0x1,0x0,817⟩,
  ⟨[27,19,14,10],0x1,0x0,825⟩,
  ⟨[27,19,15,9],0x1,0x0,834⟩,
  ⟨[27,19,16,8],0x1,0x0,844⟩,
  ⟨[27,19,17,7],0x1,0x0,855⟩,
  ⟨[27,19,18,6],0x1,0x0,866⟩]
def gateData170 : Array RowGate := #[
  ⟨[27,19,19,5],0x1,0x0,876⟩,
  ⟨[27,20,12,11],0x1,0x0,901⟩,
  ⟨[27,20,13,10],0x1,0x0,907⟩,
  ⟨[27,20,14,9],0x1,0x0,915⟩,
  ⟨[27,20,15,8],0x1,0x0,924⟩,
  ⟨[27,20,16,7],0x1,0x0,934⟩,
  ⟨[27,20,17,6],0x1,0x0,943⟩,
  ⟨[27,20,18,5],0x1,0x0,952⟩,
  ⟨[27,20,19,4],0x1,0x0,960⟩,
  ⟨[27,21,11,11],0x1,0x0,985⟩,
  ⟨[27,21,12,10],0x1,0x0,990⟩,
  ⟨[27,21,13,9],0x1,0x0,996⟩,
  ⟨[27,21,14,8],0x1,0x0,1004⟩,
  ⟨[27,21,15,7],0x1,0x0,1013⟩,
  ⟨[27,21,16,6],0x1,0x0,1021⟩,
  ⟨[27,21,17,5],0x1,0x0,1028⟩]
def gateData171 : Array RowGate := #[
  ⟨[27,21,18,4],0x1,0x0,1035⟩,
  ⟨[27,22,11,10],0x1,0x0,1066⟩,
  ⟨[27,22,12,9],0x1,0x0,1071⟩,
  ⟨[27,22,13,8],0x1,0x0,1077⟩,
  ⟨[27,22,14,7],0x1,0x0,1085⟩,
  ⟨[27,22,15,6],0x1,0x0,1092⟩,
  ⟨[27,22,16,5],0x1,0x0,1098⟩,
  ⟨[27,23,10,10],0x1,0x0,1129⟩,
  ⟨[27,23,11,9],0x1,0x0,1132⟩,
  ⟨[27,23,12,8],0x1,0x0,1137⟩,
  ⟨[27,23,13,7],0x1,0x0,1143⟩,
  ⟨[27,23,14,6],0x1,0x0,1149⟩,
  ⟨[27,23,15,5],0x1,0x0,1154⟩,
  ⟨[27,24,10,9],0x1,0x0,1176⟩,
  ⟨[27,24,11,8],0x1,0x0,1179⟩,
  ⟨[27,24,12,7],0x1,0x0,1184⟩]
def gateData172 : Array RowGate := #[
  ⟨[27,24,13,6],0x1,0x0,1188⟩,
  ⟨[27,24,14,5],0x1,0x0,1192⟩,
  ⟨[27,25,9,9],0x1,0x0,1206⟩,
  ⟨[27,25,10,8],0x1,0x0,1208⟩,
  ⟨[27,25,11,7],0x1,0x0,1211⟩,
  ⟨[27,25,12,6],0x1,0x0,1214⟩,
  ⟨[27,26,9,8],0x1,0x0,1225⟩,
  ⟨[27,26,10,7],0x1,0x0,1227⟩,
  ⟨[28,14,14,14],0x1,0x0,519⟩,
  ⟨[28,15,14,13],0x1,0x0,555⟩,
  ⟨[28,15,15,12],0x1,0x0,564⟩,
  ⟨[28,16,13,13],0x1,0x0,599⟩,
  ⟨[28,16,14,12],0x1,0x0,607⟩,
  ⟨[28,16,15,11],0x1,0x0,616⟩,
  ⟨[28,16,16,10],0x1,0x0,626⟩,
  ⟨[28,17,13,12],0x1,0x0,661⟩]
def gateData173 : Array RowGate := #[
  ⟨[28,17,14,11],0x1,0x0,669⟩,
  ⟨[28,17,15,10],0x1,0x0,678⟩,
  ⟨[28,17,16,9],0x1,0x0,688⟩,
  ⟨[28,17,17,8],0x1,0x0,699⟩,
  ⟨[28,18,12,12],0x1,0x0,726⟩,
  ⟨[28,18,13,11],0x1,0x0,732⟩,
  ⟨[28,18,14,10],0x1,0x0,740⟩,
  ⟨[28,18,15,9],0x1,0x0,749⟩,
  ⟨[28,18,16,8],0x1,0x0,759⟩,
  ⟨[28,18,17,7],0x1,0x0,770⟩,
  ⟨[28,18,18,6],0x1,0x0,783⟩,
  ⟨[28,19,12,11],0x1,0x0,810⟩,
  ⟨[28,19,13,10],0x1,0x0,816⟩,
  ⟨[28,19,14,9],0x1,0x0,824⟩,
  ⟨[28,19,15,8],0x1,0x0,833⟩,
  ⟨[28,19,16,7],0x1,0x0,843⟩]
def gateData174 : Array RowGate := #[
  ⟨[28,19,17,6],0x1,0x0,854⟩,
  ⟨[28,19,18,5],0x1,0x0,865⟩,
  ⟨[28,19,19,4],0x1,0x0,875⟩,
  ⟨[28,20,11,11],0x1,0x0,895⟩,
  ⟨[28,20,12,10],0x1,0x0,900⟩,
  ⟨[28,20,13,9],0x1,0x0,906⟩,
  ⟨[28,20,14,8],0x1,0x0,914⟩,
  ⟨[28,20,15,7],0x1,0x0,923⟩,
  ⟨[28,20,16,6],0x1,0x0,933⟩,
  ⟨[28,20,17,5],0x1,0x0,942⟩,
  ⟨[28,20,18,4],0x1,0x0,951⟩,
  ⟨[28,21,11,10],0x1,0x0,984⟩,
  ⟨[28,21,12,9],0x1,0x0,989⟩,
  ⟨[28,21,13,8],0x1,0x0,995⟩,
  ⟨[28,21,14,7],0x1,0x0,1003⟩,
  ⟨[28,21,15,6],0x1,0x0,1012⟩]
def gateData175 : Array RowGate := #[
  ⟨[28,21,16,5],0x1,0x0,1020⟩,
  ⟨[28,22,10,10],0x1,0x0,1062⟩,
  ⟨[28,22,11,9],0x1,0x0,1065⟩,
  ⟨[28,22,12,8],0x1,0x0,1070⟩,
  ⟨[28,22,13,7],0x1,0x0,1076⟩,
  ⟨[28,22,14,6],0x1,0x0,1084⟩,
  ⟨[28,22,15,5],0x1,0x0,1091⟩,
  ⟨[28,23,10,9],0x1,0x0,1128⟩,
  ⟨[28,23,11,8],0x1,0x0,1131⟩,
  ⟨[28,23,12,7],0x1,0x0,1136⟩,
  ⟨[28,23,13,6],0x1,0x0,1142⟩,
  ⟨[28,23,14,5],0x1,0x0,1148⟩,
  ⟨[28,24,9,9],0x1,0x0,1173⟩,
  ⟨[28,24,10,8],0x1,0x0,1175⟩,
  ⟨[28,24,11,7],0x1,0x0,1178⟩,
  ⟨[28,24,12,6],0x1,0x0,1183⟩]
def gateData176 : Array RowGate := #[
  ⟨[28,25,9,8],0x1,0x0,1205⟩,
  ⟨[28,25,10,7],0x1,0x0,1207⟩,
  ⟨[29,14,14,13],0x1,0x0,518⟩,
  ⟨[29,15,13,13],0x1,0x0,545⟩,
  ⟨[29,15,14,12],0x1,0x0,554⟩,
  ⟨[29,15,15,11],0x1,0x0,563⟩,
  ⟨[29,16,13,12],0x1,0x0,598⟩,
  ⟨[29,16,14,11],0x1,0x0,606⟩,
  ⟨[29,16,15,10],0x1,0x0,615⟩,
  ⟨[29,16,16,9],0x1,0x0,625⟩,
  ⟨[29,17,12,12],0x1,0x0,654⟩,
  ⟨[29,17,13,11],0x1,0x0,660⟩,
  ⟨[29,17,14,10],0x1,0x0,668⟩,
  ⟨[29,17,15,9],0x1,0x0,677⟩,
  ⟨[29,17,16,8],0x1,0x0,687⟩,
  ⟨[29,17,17,7],0x1,0x0,698⟩]
def gateData177 : Array RowGate := #[
  ⟨[29,18,12,11],0x1,0x0,725⟩,
  ⟨[29,18,13,10],0x1,0x0,731⟩,
  ⟨[29,18,14,9],0x1,0x0,739⟩,
  ⟨[29,18,15,8],0x1,0x0,748⟩,
  ⟨[29,18,16,7],0x1,0x0,758⟩,
  ⟨[29,18,17,6],0x1,0x0,769⟩,
  ⟨[29,18,18,5],0x1,0x0,782⟩,
  ⟨[29,19,11,11],0x1,0x0,804⟩,
  ⟨[29,19,12,10],0x1,0x0,809⟩,
  ⟨[29,19,13,9],0x1,0x0,815⟩,
  ⟨[29,19,14,8],0x1,0x0,823⟩,
  ⟨[29,19,15,7],0x1,0x0,832⟩,
  ⟨[29,19,16,6],0x1,0x0,842⟩,
  ⟨[29,19,17,5],0x1,0x0,853⟩,
  ⟨[29,19,18,4],0x1,0x0,864⟩,
  ⟨[29,20,11,10],0x1,0x0,894⟩]
def gateData178 : Array RowGate := #[
  ⟨[29,20,12,9],0x1,0x0,899⟩,
  ⟨[29,20,13,8],0x1,0x0,905⟩,
  ⟨[29,20,14,7],0x1,0x0,913⟩,
  ⟨[29,20,15,6],0x1,0x0,922⟩,
  ⟨[29,20,16,5],0x1,0x0,932⟩,
  ⟨[29,21,10,10],0x1,0x0,980⟩,
  ⟨[29,21,11,9],0x1,0x0,983⟩,
  ⟨[29,21,12,8],0x1,0x0,988⟩,
  ⟨[29,21,13,7],0x1,0x0,994⟩,
  ⟨[29,21,14,6],0x1,0x0,1002⟩,
  ⟨[29,21,15,5],0x1,0x0,1011⟩,
  ⟨[29,22,10,9],0x1,0x0,1061⟩,
  ⟨[29,22,11,8],0x1,0x0,1064⟩,
  ⟨[29,22,12,7],0x1,0x0,1069⟩,
  ⟨[29,22,13,6],0x1,0x0,1075⟩,
  ⟨[29,22,14,5],0x1,0x0,1083⟩]
def gateData179 : Array RowGate := #[
  ⟨[29,23,9,9],0x1,0x0,1125⟩,
  ⟨[29,23,10,8],0x1,0x0,1127⟩,
  ⟨[29,23,11,7],0x1,0x0,1130⟩,
  ⟨[29,23,12,6],0x1,0x0,1135⟩,
  ⟨[29,24,9,8],0x1,0x0,1172⟩,
  ⟨[29,24,10,7],0x1,0x0,1174⟩,
  ⟨[30,14,13,13],0x1,0x0,509⟩,
  ⟨[30,14,14,12],0x1,0x0,517⟩,
  ⟨[30,15,13,12],0x1,0x0,544⟩,
  ⟨[30,15,14,11],0x1,0x0,553⟩,
  ⟨[30,15,15,10],0x1,0x0,562⟩,
  ⟨[30,16,12,12],0x1,0x0,591⟩,
  ⟨[30,16,13,11],0x1,0x0,597⟩,
  ⟨[30,16,14,10],0x1,0x0,605⟩,
  ⟨[30,16,15,9],0x1,0x0,614⟩,
  ⟨[30,16,16,8],0x1,0x0,624⟩]
def gateData180 : Array RowGate := #[
  ⟨[30,17,12,11],0x1,0x0,653⟩,
  ⟨[30,17,13,10],0x1,0x0,659⟩,
  ⟨[30,17,14,9],0x1,0x0,667⟩,
  ⟨[30,17,15,8],0x1,0x0,676⟩,
  ⟨[30,17,16,7],0x1,0x0,686⟩,
  ⟨[30,17,17,6],0x1,0x0,697⟩,
  ⟨[30,18,11,11],0x1,0x0,719⟩,
  ⟨[30,18,12,10],0x1,0x0,724⟩,
  ⟨[30,18,13,9],0x1,0x0,730⟩,
  ⟨[30,18,14,8],0x1,0x0,738⟩,
  ⟨[30,18,15,7],0x1,0x0,747⟩,
  ⟨[30,18,16,6],0x1,0x0,757⟩,
  ⟨[30,18,17,5],0x1,0x0,768⟩,
  ⟨[30,18,18,4],0x1,0x0,781⟩,
  ⟨[30,19,11,10],0x1,0x0,803⟩,
  ⟨[30,19,12,9],0x1,0x0,808⟩]
def gateData181 : Array RowGate := #[
  ⟨[30,19,13,8],0x1,0x0,814⟩,
  ⟨[30,19,14,7],0x1,0x0,822⟩,
  ⟨[30,19,15,6],0x1,0x0,831⟩,
  ⟨[30,19,16,5],0x1,0x0,841⟩,
  ⟨[30,20,10,10],0x1,0x0,890⟩,
  ⟨[30,20,11,9],0x1,0x0,893⟩,
  ⟨[30,20,12,8],0x1,0x0,898⟩,
  ⟨[30,20,13,7],0x1,0x0,904⟩,
  ⟨[30,20,14,6],0x1,0x0,912⟩,
  ⟨[30,20,15,5],0x1,0x0,921⟩,
  ⟨[30,21,10,9],0x1,0x0,979⟩,
  ⟨[30,21,11,8],0x1,0x0,982⟩,
  ⟨[30,21,12,7],0x1,0x0,987⟩,
  ⟨[30,21,13,6],0x1,0x0,993⟩,
  ⟨[30,21,14,5],0x1,0x0,1001⟩,
  ⟨[30,22,9,9],0x1,0x0,1058⟩]
def gateData182 : Array RowGate := #[
  ⟨[30,22,10,8],0x1,0x0,1060⟩,
  ⟨[30,22,11,7],0x1,0x0,1063⟩,
  ⟨[30,22,12,6],0x1,0x0,1068⟩,
  ⟨[30,23,9,8],0x1,0x0,1124⟩,
  ⟨[30,23,10,7],0x1,0x0,1126⟩,
  ⟨[31,13,13,13],0x1,0x0,477⟩,
  ⟨[31,14,13,12],0x1,0x0,508⟩,
  ⟨[31,14,14,11],0x1,0x0,516⟩,
  ⟨[31,15,12,12],0x1,0x0,537⟩,
  ⟨[31,15,13,11],0x1,0x0,543⟩,
  ⟨[31,15,14,10],0x1,0x0,552⟩,
  ⟨[31,15,15,9],0x1,0x0,561⟩,
  ⟨[31,16,12,11],0x1,0x0,590⟩,
  ⟨[31,16,13,10],0x1,0x0,596⟩,
  ⟨[31,16,14,9],0x1,0x0,604⟩,
  ⟨[31,16,15,8],0x1,0x0,613⟩]
def gateData183 : Array RowGate := #[
  ⟨[31,16,16,7],0x1,0x0,623⟩,
  ⟨[31,17,11,11],0x1,0x0,647⟩,
  ⟨[31,17,12,10],0x1,0x0,652⟩,
  ⟨[31,17,13,9],0x1,0x0,658⟩,
  ⟨[31,17,14,8],0x1,0x0,666⟩,
  ⟨[31,17,15,7],0x1,0x0,675⟩,
  ⟨[31,17,16,6],0x1,0x0,685⟩,
  ⟨[31,17,17,5],0x1,0x0,696⟩,
  ⟨[31,18,11,10],0x1,0x0,718⟩,
  ⟨[31,18,12,9],0x1,0x0,723⟩,
  ⟨[31,18,13,8],0x1,0x0,729⟩,
  ⟨[31,18,14,7],0x1,0x0,737⟩,
  ⟨[31,18,15,6],0x1,0x0,746⟩,
  ⟨[31,18,16,5],0x1,0x0,756⟩,
  ⟨[31,19,10,10],0x1,0x0,799⟩,
  ⟨[31,19,11,9],0x1,0x0,802⟩]
def gateData184 : Array RowGate := #[
  ⟨[31,19,12,8],0x1,0x0,807⟩,
  ⟨[31,19,13,7],0x1,0x0,813⟩,
  ⟨[31,19,14,6],0x1,0x0,821⟩,
  ⟨[31,19,15,5],0x1,0x0,830⟩,
  ⟨[31,20,10,9],0x1,0x0,889⟩,
  ⟨[31,20,11,8],0x1,0x0,892⟩,
  ⟨[31,20,12,7],0x1,0x0,897⟩,
  ⟨[31,20,13,6],0x1,0x0,903⟩,
  ⟨[31,20,14,5],0x1,0x0,911⟩,
  ⟨[31,21,9,9],0x1,0x0,976⟩,
  ⟨[31,21,10,8],0x1,0x0,978⟩,
  ⟨[31,21,11,7],0x1,0x0,981⟩,
  ⟨[31,21,12,6],0x1,0x0,986⟩,
  ⟨[31,22,9,8],0x1,0x0,1057⟩,
  ⟨[31,22,10,7],0x1,0x0,1059⟩,
  ⟨[32,13,13,12],0x1,0x0,476⟩]
def gateData185 : Array RowGate := #[
  ⟨[32,14,12,12],0x1,0x0,501⟩,
  ⟨[32,14,13,11],0x1,0x0,507⟩,
  ⟨[32,14,14,10],0x1,0x0,515⟩,
  ⟨[32,15,12,11],0x1,0x0,536⟩,
  ⟨[32,15,13,10],0x1,0x0,542⟩,
  ⟨[32,15,14,9],0x1,0x0,551⟩,
  ⟨[32,15,15,8],0x1,0x0,560⟩,
  ⟨[32,16,11,11],0x1,0x0,584⟩,
  ⟨[32,16,12,10],0x1,0x0,589⟩,
  ⟨[32,16,13,9],0x1,0x0,595⟩,
  ⟨[32,16,14,8],0x1,0x0,603⟩,
  ⟨[32,16,15,7],0x1,0x0,612⟩,
  ⟨[32,16,16,6],0x1,0x0,622⟩,
  ⟨[32,17,11,10],0x1,0x0,646⟩,
  ⟨[32,17,12,9],0x1,0x0,651⟩,
  ⟨[32,17,13,8],0x1,0x0,657⟩]
def gateData186 : Array RowGate := #[
  ⟨[32,17,14,7],0x1,0x0,665⟩,
  ⟨[32,17,15,6],0x1,0x0,674⟩,
  ⟨[32,17,16,5],0x1,0x0,684⟩,
  ⟨[32,18,10,10],0x1,0x0,714⟩,
  ⟨[32,18,11,9],0x1,0x0,717⟩,
  ⟨[32,18,12,8],0x1,0x0,722⟩,
  ⟨[32,18,13,7],0x1,0x0,728⟩,
  ⟨[32,18,14,6],0x1,0x0,736⟩,
  ⟨[32,18,15,5],0x1,0x0,745⟩,
  ⟨[32,19,10,9],0x1,0x0,798⟩,
  ⟨[32,19,11,8],0x1,0x0,801⟩,
  ⟨[32,19,12,7],0x1,0x0,806⟩,
  ⟨[32,19,13,6],0x1,0x0,812⟩,
  ⟨[32,19,14,5],0x1,0x0,820⟩,
  ⟨[32,20,9,9],0x1,0x0,886⟩,
  ⟨[32,20,10,8],0x1,0x0,888⟩]
def gateData187 : Array RowGate := #[
  ⟨[32,20,11,7],0x1,0x0,891⟩,
  ⟨[32,20,12,6],0x1,0x0,896⟩,
  ⟨[32,21,9,8],0x1,0x0,975⟩,
  ⟨[32,21,10,7],0x1,0x0,977⟩,
  ⟨[33,13,12,12],0x1,0x0,469⟩,
  ⟨[33,13,13,11],0x1,0x0,475⟩,
  ⟨[33,14,12,11],0x1,0x0,500⟩,
  ⟨[33,14,13,10],0x1,0x0,506⟩,
  ⟨[33,14,14,9],0x1,0x0,514⟩,
  ⟨[33,15,11,11],0x1,0x0,530⟩,
  ⟨[33,15,12,10],0x1,0x0,535⟩,
  ⟨[33,15,13,9],0x1,0x0,541⟩,
  ⟨[33,15,14,8],0x1,0x0,550⟩,
  ⟨[33,15,15,7],0x1,0x0,559⟩,
  ⟨[33,16,11,10],0x1,0x0,583⟩,
  ⟨[33,16,12,9],0x1,0x0,588⟩]
def gateData188 : Array RowGate := #[
  ⟨[33,16,13,8],0x1,0x0,594⟩,
  ⟨[33,16,14,7],0x1,0x0,602⟩,
  ⟨[33,16,15,6],0x1,0x0,611⟩,
  ⟨[33,16,16,5],0x1,0x0,621⟩,
  ⟨[33,17,10,10],0x1,0x0,642⟩,
  ⟨[33,17,11,9],0x1,0x0,645⟩,
  ⟨[33,17,12,8],0x1,0x0,650⟩,
  ⟨[33,17,13,7],0x1,0x0,656⟩,
  ⟨[33,17,14,6],0x1,0x0,664⟩,
  ⟨[33,17,15,5],0x1,0x0,673⟩,
  ⟨[33,18,10,9],0x1,0x0,713⟩,
  ⟨[33,18,11,8],0x1,0x0,716⟩,
  ⟨[33,18,12,7],0x1,0x0,721⟩,
  ⟨[33,18,13,6],0x1,0x0,727⟩,
  ⟨[33,18,14,5],0x1,0x0,735⟩,
  ⟨[33,19,9,9],0x1,0x0,795⟩]
def gateData189 : Array RowGate := #[
  ⟨[33,19,10,8],0x1,0x0,797⟩,
  ⟨[33,19,11,7],0x1,0x0,800⟩,
  ⟨[33,19,12,6],0x1,0x0,805⟩,
  ⟨[33,20,9,8],0x1,0x0,885⟩,
  ⟨[33,20,10,7],0x1,0x0,887⟩,
  ⟨[34,12,12,12],0x1,0x0,440⟩,
  ⟨[34,13,12,11],0x1,0x0,468⟩,
  ⟨[34,13,13,10],0x1,0x0,474⟩,
  ⟨[34,14,11,11],0x1,0x0,492⟩,
  ⟨[34,14,12,10],0x1,0x0,499⟩,
  ⟨[34,14,13,9],0x1,0x0,505⟩,
  ⟨[34,14,14,8],0x1,0x0,513⟩,
  ⟨[34,15,11,10],0x1,0x0,529⟩,
  ⟨[34,15,12,9],0x1,0x0,534⟩,
  ⟨[34,15,13,8],0x1,0x0,540⟩,
  ⟨[34,15,14,7],0x1,0x0,549⟩]
def gateData190 : Array RowGate := #[
  ⟨[34,15,15,6],0x1,0x0,558⟩,
  ⟨[34,16,10,10],0x1,0x0,579⟩,
  ⟨[34,16,11,9],0x1,0x0,582⟩,
  ⟨[34,16,12,8],0x1,0x0,587⟩,
  ⟨[34,16,13,7],0x1,0x0,593⟩,
  ⟨[34,16,14,6],0x1,0x0,601⟩,
  ⟨[34,16,15,5],0x1,0x0,610⟩,
  ⟨[34,17,10,9],0x1,0x0,641⟩,
  ⟨[34,17,11,8],0x1,0x0,644⟩,
  ⟨[34,17,12,7],0x1,0x0,649⟩,
  ⟨[34,17,13,6],0x1,0x0,655⟩,
  ⟨[34,17,14,5],0x1,0x0,663⟩,
  ⟨[34,18,9,9],0x1,0x0,710⟩,
  ⟨[34,18,10,8],0x1,0x0,712⟩,
  ⟨[34,18,11,7],0x1,0x0,715⟩,
  ⟨[34,18,12,6],0x1,0x0,720⟩]
def gateData191 : Array RowGate := #[
  ⟨[34,19,9,8],0x1,0x0,794⟩,
  ⟨[34,19,10,7],0x1,0x0,796⟩,
  ⟨[35,12,12,11],0x1,0x0,439⟩,
  ⟨[35,13,11,11],0x1,0x0,462⟩,
  ⟨[35,13,12,10],0x1,0x0,467⟩,
  ⟨[35,13,13,9],0x1,0x0,473⟩,
  ⟨[35,14,11,10],0x1,0x0,491⟩,
  ⟨[35,14,12,9],0x1,0x0,498⟩,
  ⟨[35,14,13,8],0x1,0x0,504⟩,
  ⟨[35,14,14,7],0x1,0x0,512⟩,
  ⟨[35,15,10,10],0x1,0x0,525⟩,
  ⟨[35,15,11,9],0x1,0x0,528⟩,
  ⟨[35,15,12,8],0x1,0x0,533⟩,
  ⟨[35,15,13,7],0x1,0x0,539⟩,
  ⟨[35,15,14,6],0x1,0x0,548⟩,
  ⟨[35,15,15,5],0x1,0x0,557⟩]
def gateData192 : Array RowGate := #[
  ⟨[35,16,10,9],0x1,0x0,578⟩,
  ⟨[35,16,11,8],0x1,0x0,581⟩,
  ⟨[35,16,12,7],0x1,0x0,586⟩,
  ⟨[35,16,13,6],0x1,0x0,592⟩,
  ⟨[35,16,14,5],0x1,0x0,600⟩,
  ⟨[35,17,9,9],0x1,0x0,638⟩,
  ⟨[35,17,10,8],0x1,0x0,640⟩,
  ⟨[35,17,11,7],0x1,0x0,643⟩,
  ⟨[35,17,12,6],0x1,0x0,648⟩,
  ⟨[35,18,9,8],0x1,0x0,709⟩,
  ⟨[35,18,10,7],0x1,0x0,711⟩,
  ⟨[36,12,11,11],0x1,0x0,433⟩,
  ⟨[36,12,12,10],0x1,0x0,438⟩,
  ⟨[36,13,11,10],0x1,0x0,461⟩,
  ⟨[36,13,12,9],0x1,0x0,466⟩,
  ⟨[36,13,13,8],0x1,0x0,472⟩]
def gateData193 : Array RowGate := #[
  ⟨[36,14,10,10],0x1,0x0,486⟩,
  ⟨[36,14,11,9],0x1,0x0,490⟩,
  ⟨[36,14,12,8],0x1,0x0,497⟩,
  ⟨[36,14,13,7],0x1,0x0,503⟩,
  ⟨[36,14,14,6],0x1,0x0,511⟩,
  ⟨[36,15,10,9],0x1,0x0,524⟩,
  ⟨[36,15,11,8],0x1,0x0,527⟩,
  ⟨[36,15,12,7],0x1,0x0,532⟩,
  ⟨[36,15,13,6],0x1,0x0,538⟩,
  ⟨[36,15,14,5],0x1,0x0,547⟩,
  ⟨[36,16,9,9],0x1,0x0,575⟩,
  ⟨[36,16,10,8],0x1,0x0,577⟩,
  ⟨[36,16,11,7],0x1,0x0,580⟩,
  ⟨[36,16,12,6],0x1,0x0,585⟩,
  ⟨[36,17,9,8],0x1,0x0,637⟩,
  ⟨[36,17,10,7],0x1,0x0,639⟩]
def gateData194 : Array RowGate := #[
  ⟨[37,11,11,11],0x1,0x0,409⟩,
  ⟨[37,12,11,10],0x1,0x0,432⟩,
  ⟨[37,12,12,9],0x1,0x0,437⟩,
  ⟨[37,13,10,10],0x1,0x0,457⟩,
  ⟨[37,13,11,9],0x1,0x0,460⟩,
  ⟨[37,13,12,8],0x1,0x0,465⟩,
  ⟨[37,13,13,7],0x1,0x0,471⟩,
  ⟨[37,14,10,9],0x1,0x0,485⟩,
  ⟨[37,14,11,8],0x1,0x0,489⟩,
  ⟨[37,14,12,7],0x1,0x0,496⟩,
  ⟨[37,14,13,6],0x1,0x0,502⟩,
  ⟨[37,14,14,5],0x1,0x0,510⟩,
  ⟨[37,15,9,9],0x1,0x0,521⟩,
  ⟨[37,15,10,8],0x1,0x0,523⟩,
  ⟨[37,15,11,7],0x1,0x0,526⟩,
  ⟨[37,15,12,6],0x1,0x0,531⟩]
def gateData195 : Array RowGate := #[
  ⟨[37,16,9,8],0x1,0x0,574⟩,
  ⟨[37,16,10,7],0x1,0x0,576⟩,
  ⟨[38,11,11,10],0x1,0x0,408⟩,
  ⟨[38,12,10,10],0x1,0x0,428⟩,
  ⟨[38,12,11,9],0x1,0x0,431⟩,
  ⟨[38,12,12,8],0x1,0x0,436⟩,
  ⟨[38,13,10,9],0x1,0x0,456⟩,
  ⟨[38,13,11,8],0x1,0x0,459⟩,
  ⟨[38,13,12,7],0x1,0x0,464⟩,
  ⟨[38,13,13,6],0x1,0x0,470⟩,
  ⟨[38,14,9,9],0x1,0x0,482⟩,
  ⟨[38,14,10,8],0x1,0x0,484⟩,
  ⟨[38,14,11,7],0x1,0x0,488⟩,
  ⟨[38,14,12,6],0x1,0x0,495⟩,
  ⟨[38,15,9,8],0x1,0x0,520⟩,
  ⟨[38,15,10,7],0x1,0x0,522⟩]
def gateData196 : Array RowGate := #[
  ⟨[39,11,10,10],0x1,0x0,403⟩,
  ⟨[39,11,11,9],0x1,0x0,407⟩,
  ⟨[39,12,10,9],0x1,0x0,427⟩,
  ⟨[39,12,11,8],0x1,0x0,430⟩,
  ⟨[39,12,12,7],0x1,0x0,435⟩,
  ⟨[39,13,9,9],0x1,0x0,452⟩,
  ⟨[39,13,10,8],0x1,0x0,455⟩,
  ⟨[39,13,11,7],0x1,0x0,458⟩,
  ⟨[39,13,12,6],0x1,0x0,463⟩,
  ⟨[39,14,9,8],0x1,0x0,481⟩,
  ⟨[39,14,10,7],0x1,0x0,483⟩,
  ⟨[40,10,10,10],0x1,0x0,394⟩,
  ⟨[40,11,10,9],0x1,0x0,402⟩,
  ⟨[40,11,11,8],0x1,0x0,406⟩,
  ⟨[40,12,9,9],0x1,0x0,423⟩,
  ⟨[40,12,10,8],0x1,0x0,426⟩]
def gateData197 : Array RowGate := #[
  ⟨[40,12,11,7],0x1,0x0,429⟩,
  ⟨[40,12,12,6],0x1,0x0,434⟩,
  ⟨[40,13,9,8],0x1,0x0,451⟩,
  ⟨[40,13,10,7],0x1,0x0,454⟩,
  ⟨[41,10,10,9],0x1,0x0,393⟩,
  ⟨[41,11,9,9],0x1,0x0,396⟩,
  ⟨[41,11,10,8],0x1,0x0,401⟩,
  ⟨[41,11,11,7],0x1,0x0,405⟩,
  ⟨[41,12,9,8],0x1,0x0,422⟩,
  ⟨[41,12,10,7],0x1,0x0,425⟩,
  ⟨[42,10,9,9],0x1,0x0,389⟩,
  ⟨[42,10,10,8],0x1,0x0,392⟩,
  ⟨[42,11,9,8],0x1,0x0,395⟩,
  ⟨[42,11,10,7],0x1,0x0,400⟩,
  ⟨[43,9,9,9],0x1,0x0,384⟩,
  ⟨[43,10,9,8],0x1,0x0,388⟩]
def gateData198 : Array RowGate := #[
  ⟨[43,10,10,7],0x1,0x0,391⟩,
  ⟨[44,9,9,8],0x1,0x0,383⟩,
  ⟨[5,14,16,16,19],0x1,0x0,1791⟩,
  ⟨[5,14,16,17,18],0x1,0x0,1792⟩,
  ⟨[5,14,17,17,17],0x1,0x0,1793⟩,
  ⟨[5,15,15,15,20],0x1,0x0,1928⟩,
  ⟨[5,15,15,16,19],0x1,0x0,1930⟩,
  ⟨[5,15,15,17,18],0x1,0x0,1932⟩,
  ⟨[5,15,16,16,18],0x1,0x0,1934⟩,
  ⟨[5,15,16,17,17],0x1,0x0,1935⟩,
  ⟨[6,15,15,15,19],0x1,0x0,1927⟩,
  ⟨[6,15,15,16,18],0x1,0x0,1929⟩,
  ⟨[6,15,15,17,17],0x1,0x0,1931⟩,
  ⟨[7,14,15,15,19],0x1,0x0,1788⟩,
  ⟨[7,14,15,16,18],0x1,0x0,1789⟩,
  ⟨[7,14,15,17,17],0x1,0x0,1790⟩]
def gateData199 : Array RowGate := #[
  ⟨[7,15,16,16,16],0x1,0x0,1933⟩,
  ⟨[9,9,9,9,8],0x3,0x30200,1513⟩,
  ⟨[9,9,9,9,9],0x1,0x0,1514⟩,
  ⟨[9,9,9,9,16],0x2,0x300,1516⟩,
  ⟨[9,9,11,9,14],0x2,0x300,1518⟩,
  ⟨[9,9,13,9,12],0x2,0x300,1520⟩,
  ⟨[9,10,10,9,14],0x2,0x300,1525⟩,
  ⟨[9,10,11,9,13],0x2,0x300,1530⟩,
  ⟨[9,12,11,9,12],0x2,0x300,1590⟩,
  ⟨[10,9,9,9,8],0x3,0x30200,1513⟩,
  ⟨[10,9,9,9,9],0x1,0x0,1514⟩,
  ⟨[10,9,9,9,15],0x2,0x300,1515⟩,
  ⟨[10,9,12,9,12],0x2,0x300,1519⟩,
  ⟨[10,10,9,9,8],0x3,0x30200,1521⟩,
  ⟨[10,10,9,9,9],0x2,0x300,1522⟩,
  ⟨[10,10,10,9,8],0x2,0x300,1523⟩]
def gateData200 : Array RowGate := #[
  ⟨[10,10,10,9,9],0x2,0x300,1524⟩,
  ⟨[10,10,10,10,7],0x1,0x0,1526⟩,
  ⟨[10,10,10,10,8],0x1,0x0,1527⟩,
  ⟨[10,10,10,10,9],0x1,0x0,1528⟩,
  ⟨[10,10,10,10,10],0x2,0x200,1529⟩,
  ⟨[10,10,11,10,12],0x2,0x300,1531⟩,
  ⟨[10,10,11,12,18],0x1,0x0,1532⟩,
  ⟨[10,10,11,13,17],0x1,0x0,1533⟩,
  ⟨[10,10,11,14,16],0x1,0x0,1534⟩,
  ⟨[10,10,11,15,15],0x1,0x0,1535⟩,
  ⟨[10,10,12,14,15],0x1,0x0,1536⟩,
  ⟨[10,10,13,13,17],0x1,0x0,1537⟩,
  ⟨[10,10,13,14,16],0x1,0x0,1538⟩,
  ⟨[10,10,15,13,15],0x1,0x0,1539⟩,
  ⟨[10,11,10,10,10],0x2,0x200,1547⟩,
  ⟨[10,11,11,12,19],0x1,0x0,1562⟩]
def gateData201 : Array RowGate := #[
  ⟨[10,11,11,13,18],0x1,0x0,1565⟩,
  ⟨[10,11,11,14,17],0x1,0x0,1567⟩,
  ⟨[10,11,11,15,16],0x1,0x0,1569⟩,
  ⟨[10,11,11,20,11],0x1,0x0,1570⟩,
  ⟨[10,11,12,13,17],0x1,0x0,1572⟩,
  ⟨[10,11,12,14,15],0x1,0x0,1573⟩,
  ⟨[10,11,12,14,16],0x1,0x0,1574⟩,
  ⟨[10,11,12,15,15],0x1,0x0,1575⟩,
  ⟨[10,11,12,18,12],0x1,0x0,1576⟩,
  ⟨[10,11,13,13,13],0x1,0x0,1577⟩,
  ⟨[10,11,13,14,15],0x1,0x0,1578⟩,
  ⟨[10,11,14,11,15],0x1,0x0,1579⟩,
  ⟨[10,12,13,13,13],0x1,0x0,1621⟩,
  ⟨[10,13,13,13,13],0x1,0x0,1684⟩,
  ⟨[10,14,13,13,13],0x1,0x0,1749⟩,
  ⟨[10,14,14,10,15],0x1,0x0,1756⟩]
def gateData202 : Array RowGate := #[
  ⟨[10,14,14,11,14],0x1,0x0,1762⟩,
  ⟨[10,15,12,12,14],0x1,0x0,1831⟩,
  ⟨[11,9,9,9,8],0x1,0x0,1513⟩,
  ⟨[11,9,9,9,9],0x2,0x200,1514⟩,
  ⟨[11,9,9,13,11],0x2,0x300,1517⟩,
  ⟨[11,10,9,9,8],0x2,0x200,1521⟩,
  ⟨[11,10,9,9,9],0x2,0x300,1522⟩,
  ⟨[11,10,10,9,8],0x2,0x300,1523⟩,
  ⟨[11,10,10,9,9],0x1,0x0,1524⟩,
  ⟨[11,10,10,10,7],0x1,0x0,1526⟩,
  ⟨[11,10,10,10,8],0x1,0x0,1527⟩,
  ⟨[11,10,10,10,9],0x1,0x0,1528⟩,
  ⟨[11,10,10,10,10],0x1,0x0,1529⟩,
  ⟨[11,11,9,9,8],0x2,0x200,1540⟩,
  ⟨[11,11,9,9,9],0x1,0x0,1541⟩,
  ⟨[11,11,10,9,8],0x1,0x0,1542⟩]
def gateData203 : Array RowGate := #[
  ⟨[11,11,10,9,9],0x1,0x0,1543⟩,
  ⟨[11,11,10,10,7],0x1,0x0,1544⟩,
  ⟨[11,11,10,10,8],0x1,0x0,1545⟩,
  ⟨[11,11,10,10,9],0x1,0x0,1546⟩,
  ⟨[11,11,10,10,10],0x2,0x200,1547⟩,
  ⟨[11,11,11,9,8],0x1,0x0,1548⟩,
  ⟨[11,11,11,9,9],0x1,0x0,1549⟩,
  ⟨[11,11,11,10,8],0x1,0x0,1551⟩,
  ⟨[11,11,11,10,9],0x1,0x0,1552⟩,
  ⟨[11,11,11,10,10],0x1,0x0,1553⟩,
  ⟨[11,11,11,11,7],0x1,0x0,1554⟩,
  ⟨[11,11,11,11,8],0x1,0x0,1555⟩,
  ⟨[11,11,11,11,9],0x1,0x0,1556⟩,
  ⟨[11,11,11,11,10],0x1,0x0,1557⟩,
  ⟨[11,11,11,11,15],0x1,0x0,1559⟩,
  ⟨[11,11,11,12,14],0x1,0x0,1560⟩]
def gateData204 : Array RowGate := #[
  ⟨[11,11,11,12,18],0x1,0x0,1561⟩,
  ⟨[11,11,11,13,13],0x1,0x0,1563⟩,
  ⟨[11,11,11,13,17],0x1,0x0,1564⟩,
  ⟨[11,11,11,14,16],0x1,0x0,1566⟩,
  ⟨[11,11,11,15,15],0x1,0x0,1568⟩,
  ⟨[11,11,12,12,13],0x1,0x0,1571⟩,
  ⟨[11,11,12,14,15],0x1,0x0,1573⟩,
  ⟨[11,11,13,13,13],0x1,0x0,1577⟩,
  ⟨[11,11,14,11,15],0x1,0x0,1579⟩,
  ⟨[11,12,12,12,12],0x1,0x0,1617⟩,
  ⟨[11,12,12,12,16],0x1,0x0,1619⟩,
  ⟨[11,12,12,13,15],0x1,0x0,1620⟩,
  ⟨[11,13,13,13,13],0x1,0x0,1684⟩,
  ⟨[11,14,12,12,14],0x1,0x0,1722⟩,
  ⟨[11,14,12,13,13],0x1,0x0,1723⟩,
  ⟨[12,9,9,9,8],0x1,0x0,1513⟩]
def gateData205 : Array RowGate := #[
  ⟨[12,9,9,9,9],0x1,0x0,1514⟩,
  ⟨[12,10,9,9,8],0x1,0x0,1521⟩,
  ⟨[12,10,9,9,9],0x1,0x0,1522⟩,
  ⟨[12,10,10,9,8],0x1,0x0,1523⟩,
  ⟨[12,10,10,9,9],0x1,0x0,1524⟩,
  ⟨[12,10,10,10,7],0x1,0x0,1526⟩,
  ⟨[12,10,10,10,8],0x1,0x0,1527⟩,
  ⟨[12,10,10,10,9],0x1,0x0,1528⟩,
  ⟨[12,10,10,10,10],0x1,0x0,1529⟩,
  ⟨[12,11,9,9,8],0x1,0x0,1540⟩,
  ⟨[12,11,9,9,9],0x1,0x0,1541⟩,
  ⟨[12,11,10,9,8],0x1,0x0,1542⟩,
  ⟨[12,11,10,9,9],0x1,0x0,1543⟩,
  ⟨[12,11,10,10,7],0x1,0x0,1544⟩,
  ⟨[12,11,10,10,8],0x1,0x0,1545⟩,
  ⟨[12,11,10,10,10],0x1,0x0,1547⟩]
def gateData206 : Array RowGate := #[
  ⟨[12,11,11,9,8],0x1,0x0,1548⟩,
  ⟨[12,11,11,9,9],0x1,0x0,1549⟩,
  ⟨[12,11,11,10,8],0x1,0x0,1551⟩,
  ⟨[12,11,11,10,9],0x1,0x0,1552⟩,
  ⟨[12,11,11,10,10],0x1,0x0,1553⟩,
  ⟨[12,11,11,11,8],0x1,0x0,1555⟩,
  ⟨[12,11,11,11,9],0x1,0x0,1556⟩,
  ⟨[12,11,11,11,10],0x1,0x0,1557⟩,
  ⟨[12,12,9,9,8],0x1,0x0,1580⟩,
  ⟨[12,12,9,9,9],0x1,0x0,1581⟩,
  ⟨[12,12,10,9,8],0x1,0x0,1582⟩,
  ⟨[12,12,10,9,9],0x1,0x0,1583⟩,
  ⟨[12,12,10,10,7],0x1,0x0,1584⟩,
  ⟨[12,12,10,10,8],0x1,0x0,1585⟩,
  ⟨[12,12,10,10,9],0x1,0x0,1586⟩,
  ⟨[12,12,10,10,10],0x1,0x0,1587⟩]
def gateData207 : Array RowGate := #[
  ⟨[12,12,11,9,8],0x1,0x0,1588⟩,
  ⟨[12,12,11,9,9],0x1,0x0,1589⟩,
  ⟨[12,12,11,10,8],0x1,0x0,1592⟩,
  ⟨[12,12,11,10,9],0x1,0x0,1593⟩,
  ⟨[12,12,11,10,10],0x1,0x0,1594⟩,
  ⟨[12,12,11,11,7],0x1,0x0,1595⟩,
  ⟨[12,12,11,11,8],0x1,0x0,1596⟩,
  ⟨[12,12,11,11,9],0x1,0x0,1597⟩,
  ⟨[12,12,11,11,10],0x1,0x0,1598⟩,
  ⟨[12,12,12,9,8],0x1,0x0,1600⟩,
  ⟨[12,12,12,9,9],0x1,0x0,1601⟩,
  ⟨[12,12,12,10,7],0x1,0x0,1602⟩,
  ⟨[12,12,12,10,8],0x1,0x0,1603⟩,
  ⟨[12,12,12,10,9],0x1,0x0,1604⟩,
  ⟨[12,12,12,10,10],0x1,0x0,1605⟩,
  ⟨[12,12,12,11,8],0x1,0x0,1607⟩]
def gateData208 : Array RowGate := #[
  ⟨[12,12,12,11,9],0x1,0x0,1608⟩,
  ⟨[12,12,12,11,10],0x1,0x0,1609⟩,
  ⟨[12,12,12,12,7],0x1,0x0,1612⟩,
  ⟨[12,12,12,12,8],0x1,0x0,1613⟩,
  ⟨[12,12,12,12,12],0x1,0x0,1617⟩,
  ⟨[12,12,12,12,13],0x1,0x0,1618⟩,
  ⟨[12,12,12,12,16],0x1,0x0,1619⟩,
  ⟨[12,12,12,13,15],0x1,0x0,1620⟩,
  ⟨[12,12,13,13,13],0x1,0x0,1621⟩,
  ⟨[12,13,13,13,13],0x1,0x0,1684⟩,
  ⟨[12,14,12,12,14],0x1,0x0,1722⟩,
  ⟨[12,14,12,13,13],0x1,0x0,1723⟩,
  ⟨[13,9,9,9,8],0x1,0x0,1513⟩,
  ⟨[13,9,9,9,9],0x1,0x0,1514⟩,
  ⟨[13,10,9,9,8],0x1,0x0,1521⟩,
  ⟨[13,10,9,9,9],0x1,0x0,1522⟩]
def gateData209 : Array RowGate := #[
  ⟨[13,10,10,9,8],0x1,0x0,1523⟩,
  ⟨[13,10,10,9,9],0x1,0x0,1524⟩,
  ⟨[13,10,10,10,7],0x1,0x0,1526⟩,
  ⟨[13,10,10,10,8],0x1,0x0,1527⟩,
  ⟨[13,10,10,10,9],0x1,0x0,1528⟩,
  ⟨[13,10,10,10,10],0x1,0x0,1529⟩,
  ⟨[13,11,9,9,8],0x1,0x0,1540⟩,
  ⟨[13,11,9,9,9],0x1,0x0,1541⟩,
  ⟨[13,11,10,9,8],0x1,0x0,1542⟩,
  ⟨[13,11,10,9,9],0x1,0x0,1543⟩,
  ⟨[13,11,10,10,7],0x1,0x0,1544⟩,
  ⟨[13,11,10,10,8],0x1,0x0,1545⟩,
  ⟨[13,11,10,10,10],0x1,0x0,1547⟩,
  ⟨[13,11,11,9,8],0x1,0x0,1548⟩,
  ⟨[13,11,11,9,9],0x1,0x0,1549⟩,
  ⟨[13,11,11,10,8],0x1,0x0,1551⟩]
def gateData210 : Array RowGate := #[
  ⟨[13,11,11,10,9],0x1,0x0,1552⟩,
  ⟨[13,11,11,10,10],0x1,0x0,1553⟩,
  ⟨[13,11,11,11,8],0x1,0x0,1555⟩,
  ⟨[13,11,11,11,9],0x1,0x0,1556⟩,
  ⟨[13,11,11,11,10],0x1,0x0,1557⟩,
  ⟨[13,12,9,9,8],0x1,0x0,1580⟩,
  ⟨[13,12,9,9,9],0x1,0x0,1581⟩,
  ⟨[13,12,10,9,8],0x1,0x0,1582⟩,
  ⟨[13,12,10,9,9],0x1,0x0,1583⟩,
  ⟨[13,12,10,10,7],0x1,0x0,1584⟩,
  ⟨[13,12,10,10,8],0x1,0x0,1585⟩,
  ⟨[13,12,10,10,9],0x1,0x0,1586⟩,
  ⟨[13,12,10,10,10],0x1,0x0,1587⟩,
  ⟨[13,12,11,9,8],0x1,0x0,1588⟩,
  ⟨[13,12,11,9,9],0x1,0x0,1589⟩,
  ⟨[13,12,11,10,8],0x1,0x0,1592⟩]
def gateData211 : Array RowGate := #[
  ⟨[13,12,11,10,9],0x1,0x0,1593⟩,
  ⟨[13,12,11,10,10],0x1,0x0,1594⟩,
  ⟨[13,12,11,11,7],0x1,0x0,1595⟩,
  ⟨[13,12,11,11,8],0x1,0x0,1596⟩,
  ⟨[13,12,11,11,9],0x1,0x0,1597⟩,
  ⟨[13,12,11,11,10],0x1,0x0,1598⟩,
  ⟨[13,12,12,9,8],0x1,0x0,1600⟩,
  ⟨[13,12,12,9,9],0x1,0x0,1601⟩,
  ⟨[13,12,12,10,7],0x1,0x0,1602⟩,
  ⟨[13,12,12,10,8],0x1,0x0,1603⟩,
  ⟨[13,12,12,10,9],0x1,0x0,1604⟩,
  ⟨[13,12,12,10,10],0x1,0x0,1605⟩,
  ⟨[13,12,12,11,8],0x1,0x0,1607⟩,
  ⟨[13,12,12,11,9],0x1,0x0,1608⟩,
  ⟨[13,12,12,12,7],0x1,0x0,1612⟩,
  ⟨[13,12,12,12,8],0x1,0x0,1613⟩]
def gateData212 : Array RowGate := #[
  ⟨[13,13,9,9,8],0x1,0x0,1622⟩,
  ⟨[13,13,9,9,9],0x1,0x0,1623⟩,
  ⟨[13,13,10,9,8],0x1,0x0,1624⟩,
  ⟨[13,13,10,9,9],0x1,0x0,1625⟩,
  ⟨[13,13,10,10,8],0x1,0x0,1627⟩,
  ⟨[13,13,10,10,9],0x1,0x0,1628⟩,
  ⟨[13,13,10,10,10],0x1,0x0,1629⟩,
  ⟨[13,13,11,9,8],0x1,0x0,1630⟩,
  ⟨[13,13,11,9,9],0x1,0x0,1631⟩,
  ⟨[13,13,11,10,7],0x1,0x0,1632⟩,
  ⟨[13,13,11,10,8],0x1,0x0,1633⟩,
  ⟨[13,13,11,10,9],0x1,0x0,1634⟩,
  ⟨[13,13,11,11,7],0x1,0x0,1636⟩,
  ⟨[13,13,11,11,8],0x1,0x0,1637⟩,
  ⟨[13,13,12,9,8],0x1,0x0,1641⟩,
  ⟨[13,13,12,9,9],0x1,0x0,1642⟩]
def gateData213 : Array RowGate := #[
  ⟨[13,13,12,10,7],0x1,0x0,1643⟩,
  ⟨[13,13,12,10,8],0x1,0x0,1644⟩,
  ⟨[13,13,12,11,8],0x1,0x0,1648⟩,
  ⟨[13,13,13,9,8],0x1,0x0,1659⟩,
  ⟨[13,13,13,9,9],0x1,0x0,1660⟩,
  ⟨[14,9,9,9,8],0x1,0x0,1513⟩,
  ⟨[14,9,9,9,9],0x1,0x0,1514⟩,
  ⟨[14,10,9,9,8],0x1,0x0,1521⟩,
  ⟨[14,10,9,9,9],0x1,0x0,1522⟩,
  ⟨[14,10,10,9,8],0x1,0x0,1523⟩,
  ⟨[14,10,10,9,9],0x1,0x0,1524⟩,
  ⟨[14,10,10,10,7],0x1,0x0,1526⟩,
  ⟨[14,10,10,10,8],0x1,0x0,1527⟩,
  ⟨[14,10,10,10,9],0x1,0x0,1528⟩,
  ⟨[14,10,10,10,10],0x1,0x0,1529⟩,
  ⟨[14,11,9,9,8],0x1,0x0,1540⟩]
def gateData214 : Array RowGate := #[
  ⟨[14,11,9,9,9],0x1,0x0,1541⟩,
  ⟨[14,11,10,9,8],0x1,0x0,1542⟩,
  ⟨[14,11,10,9,9],0x1,0x0,1543⟩,
  ⟨[14,11,10,10,7],0x1,0x0,1544⟩,
  ⟨[14,11,10,10,8],0x1,0x0,1545⟩,
  ⟨[14,11,10,10,10],0x1,0x0,1547⟩,
  ⟨[14,11,11,9,8],0x1,0x0,1548⟩,
  ⟨[14,11,11,9,9],0x1,0x0,1549⟩,
  ⟨[14,11,11,10,8],0x1,0x0,1551⟩,
  ⟨[14,11,11,10,10],0x1,0x0,1553⟩,
  ⟨[14,11,11,11,9],0x1,0x0,1556⟩,
  ⟨[14,12,9,9,8],0x1,0x0,1580⟩,
  ⟨[14,12,9,9,9],0x1,0x0,1581⟩,
  ⟨[14,12,10,9,8],0x1,0x0,1582⟩,
  ⟨[14,12,10,9,9],0x1,0x0,1583⟩,
  ⟨[14,12,10,10,7],0x1,0x0,1584⟩]
def gateData215 : Array RowGate := #[
  ⟨[14,12,10,10,8],0x1,0x0,1585⟩,
  ⟨[14,12,10,10,10],0x1,0x0,1587⟩,
  ⟨[14,12,11,9,8],0x1,0x0,1588⟩,
  ⟨[14,12,11,9,9],0x1,0x0,1589⟩,
  ⟨[14,12,11,10,9],0x1,0x0,1593⟩,
  ⟨[14,12,11,11,8],0x1,0x0,1596⟩,
  ⟨[14,12,12,9,8],0x1,0x0,1600⟩,
  ⟨[14,12,12,9,9],0x1,0x0,1601⟩,
  ⟨[14,12,12,10,8],0x1,0x0,1603⟩,
  ⟨[14,13,9,9,8],0x1,0x0,1622⟩,
  ⟨[14,13,9,9,9],0x1,0x0,1623⟩,
  ⟨[14,13,10,9,8],0x1,0x0,1624⟩,
  ⟨[14,13,10,9,9],0x1,0x0,1625⟩,
  ⟨[14,13,10,10,8],0x1,0x0,1627⟩,
  ⟨[14,13,10,10,9],0x1,0x0,1628⟩,
  ⟨[14,13,11,9,8],0x1,0x0,1630⟩]
def gateData216 : Array RowGate := #[
  ⟨[14,13,11,9,9],0x1,0x0,1631⟩,
  ⟨[14,13,11,10,8],0x1,0x0,1633⟩,
  ⟨[14,13,11,11,7],0x1,0x0,1636⟩,
  ⟨[14,13,12,9,8],0x1,0x0,1641⟩,
  ⟨[14,13,12,10,7],0x1,0x0,1643⟩,
  ⟨[14,14,9,9,8],0x1,0x0,1685⟩,
  ⟨[14,14,9,9,9],0x1,0x0,1686⟩,
  ⟨[14,14,10,9,8],0x1,0x0,1687⟩,
  ⟨[14,14,10,9,9],0x1,0x0,1688⟩,
  ⟨[14,14,10,10,8],0x1,0x0,1690⟩,
  ⟨[14,14,11,9,8],0x1,0x0,1693⟩,
  ⟨[14,14,14,14,14],0x1,0x0,1787⟩,
  ⟨[15,9,9,9,8],0x1,0x0,1513⟩,
  ⟨[15,9,9,9,9],0x1,0x0,1514⟩,
  ⟨[15,10,9,9,8],0x1,0x0,1521⟩,
  ⟨[15,10,9,9,9],0x1,0x0,1522⟩]
def gateData217 : Array RowGate := #[
  ⟨[15,10,10,9,8],0x1,0x0,1523⟩,
  ⟨[15,10,10,9,9],0x1,0x0,1524⟩,
  ⟨[15,10,10,10,7],0x1,0x0,1526⟩,
  ⟨[15,10,10,10,8],0x1,0x0,1527⟩,
  ⟨[15,10,10,10,9],0x1,0x0,1528⟩,
  ⟨[15,10,10,10,10],0x1,0x0,1529⟩,
  ⟨[15,11,9,9,8],0x1,0x0,1540⟩,
  ⟨[15,11,9,9,9],0x1,0x0,1541⟩,
  ⟨[15,11,10,9,8],0x1,0x0,1542⟩,
  ⟨[15,11,10,9,9],0x1,0x0,1543⟩,
  ⟨[15,11,10,10,7],0x1,0x0,1544⟩,
  ⟨[15,11,10,10,8],0x1,0x0,1545⟩,
  ⟨[15,11,11,9,8],0x1,0x0,1548⟩,
  ⟨[15,11,11,9,9],0x1,0x0,1549⟩,
  ⟨[15,11,11,10,8],0x1,0x0,1551⟩,
  ⟨[15,12,9,9,8],0x1,0x0,1580⟩]
def gateData218 : Array RowGate := #[
  ⟨[15,12,9,9,9],0x1,0x0,1581⟩,
  ⟨[15,12,10,9,8],0x1,0x0,1582⟩,
  ⟨[15,12,10,9,9],0x1,0x0,1583⟩,
  ⟨[15,12,10,10,7],0x1,0x0,1584⟩,
  ⟨[15,12,10,10,8],0x1,0x0,1585⟩,
  ⟨[15,12,11,9,8],0x1,0x0,1588⟩,
  ⟨[15,13,9,9,8],0x1,0x0,1622⟩,
  ⟨[15,13,9,9,9],0x1,0x0,1623⟩,
  ⟨[15,13,10,9,8],0x1,0x0,1624⟩,
  ⟨[15,14,9,9,8],0x1,0x0,1685⟩,
  ⟨[15,14,14,14,13],0x1,0x0,1786⟩,
  ⟨[15,15,14,13,13],0x1,0x0,1883⟩,
  ⟨[15,15,14,14,12],0x1,0x0,1891⟩,
  ⟨[15,15,15,13,12],0x1,0x0,1916⟩,
  ⟨[15,15,15,14,11],0x1,0x0,1922⟩,
  ⟨[15,15,15,15,10],0x1,0x0,1926⟩]
def gateData219 : Array RowGate := #[
  ⟨[16,9,9,9,8],0x1,0x0,1513⟩,
  ⟨[16,9,9,9,9],0x1,0x0,1514⟩,
  ⟨[16,10,9,9,8],0x1,0x0,1521⟩,
  ⟨[16,10,9,9,9],0x1,0x0,1522⟩,
  ⟨[16,10,10,9,8],0x1,0x0,1523⟩,
  ⟨[16,10,10,9,9],0x1,0x0,1524⟩,
  ⟨[16,10,10,10,7],0x1,0x0,1526⟩,
  ⟨[16,10,10,10,8],0x1,0x0,1527⟩,
  ⟨[16,11,9,9,8],0x1,0x0,1540⟩,
  ⟨[16,11,9,9,9],0x1,0x0,1541⟩,
  ⟨[16,11,10,9,8],0x1,0x0,1542⟩,
  ⟨[16,11,10,10,7],0x1,0x0,1544⟩,
  ⟨[16,12,9,9,8],0x1,0x0,1580⟩,
  ⟨[16,14,14,13,13],0x1,0x0,1777⟩,
  ⟨[16,14,14,14,12],0x1,0x0,1785⟩,
  ⟨[16,15,13,13,13],0x1,0x0,1857⟩]
def gateData220 : Array RowGate := #[
  ⟨[16,15,14,13,12],0x1,0x0,1882⟩,
  ⟨[16,15,14,14,11],0x1,0x0,1890⟩,
  ⟨[16,15,15,12,12],0x1,0x0,1909⟩,
  ⟨[16,15,15,13,11],0x1,0x0,1915⟩,
  ⟨[16,15,15,14,10],0x1,0x0,1921⟩,
  ⟨[16,15,15,15,9],0x1,0x0,1925⟩,
  ⟨[16,16,13,13,12],0x1,0x0,1997⟩,
  ⟨[16,16,14,12,12],0x1,0x0,2015⟩,
  ⟨[16,16,14,13,11],0x1,0x0,2021⟩,
  ⟨[16,16,14,14,10],0x1,0x0,2027⟩,
  ⟨[16,16,15,12,11],0x1,0x0,2044⟩,
  ⟨[16,16,15,13,10],0x1,0x0,2049⟩,
  ⟨[16,16,15,14,9],0x1,0x0,2053⟩,
  ⟨[16,16,15,15,8],0x1,0x0,2055⟩,
  ⟨[16,16,16,11,11],0x1,0x0,2066⟩,
  ⟨[16,16,16,12,10],0x1,0x0,2071⟩]
def gateData221 : Array RowGate := #[
  ⟨[16,16,16,13,9],0x1,0x0,2075⟩,
  ⟨[16,16,16,14,8],0x1,0x0,2078⟩,
  ⟨[16,16,16,16,6],0x1,0x0,2081⟩,
  ⟨[17,9,9,9,8],0x1,0x0,1513⟩,
  ⟨[17,9,9,9,9],0x1,0x0,1514⟩,
  ⟨[17,10,9,9,8],0x1,0x0,1521⟩,
  ⟨[17,14,13,13,13],0x1,0x0,1749⟩,
  ⟨[17,14,14,13,12],0x1,0x0,1776⟩,
  ⟨[17,14,14,14,11],0x1,0x0,1784⟩,
  ⟨[17,15,13,13,12],0x1,0x0,1856⟩,
  ⟨[17,15,14,12,12],0x1,0x0,1875⟩,
  ⟨[17,15,14,13,11],0x1,0x0,1881⟩,
  ⟨[17,15,14,14,10],0x1,0x0,1889⟩,
  ⟨[17,15,15,12,11],0x1,0x0,1908⟩,
  ⟨[17,15,15,13,10],0x1,0x0,1914⟩,
  ⟨[17,15,15,14,9],0x1,0x0,1920⟩]
def gateData222 : Array RowGate := #[
  ⟨[17,15,15,15,8],0x1,0x0,1924⟩,
  ⟨[17,16,13,12,12],0x1,0x0,1990⟩,
  ⟨[17,16,13,13,11],0x1,0x0,1996⟩,
  ⟨[17,16,14,12,11],0x1,0x0,2014⟩,
  ⟨[17,16,14,13,10],0x1,0x0,2020⟩,
  ⟨[17,16,14,14,9],0x1,0x0,2026⟩,
  ⟨[17,16,15,11,11],0x1,0x0,2038⟩,
  ⟨[17,16,15,12,10],0x1,0x0,2043⟩,
  ⟨[17,16,15,13,9],0x1,0x0,2048⟩,
  ⟨[17,16,15,14,8],0x1,0x0,2052⟩,
  ⟨[17,16,15,15,7],0x1,0x0,2054⟩,
  ⟨[17,16,16,11,10],0x1,0x0,2065⟩,
  ⟨[17,16,16,12,9],0x1,0x0,2070⟩,
  ⟨[17,16,16,13,8],0x1,0x0,2074⟩,
  ⟨[17,16,16,14,7],0x1,0x0,2077⟩,
  ⟨[17,16,16,15,6],0x1,0x0,2079⟩]
def gateData223 : Array RowGate := #[
  ⟨[17,16,16,16,5],0x1,0x0,2080⟩,
  ⟨[17,17,12,12,12],0x1,0x0,2118⟩,
  ⟨[17,17,13,12,11],0x1,0x0,2135⟩,
  ⟨[17,17,13,13,10],0x1,0x0,2140⟩,
  ⟨[17,17,14,11,11],0x1,0x0,2151⟩,
  ⟨[17,17,14,12,10],0x1,0x0,2156⟩,
  ⟨[17,17,14,13,9],0x1,0x0,2160⟩,
  ⟨[17,17,14,14,8],0x1,0x0,2164⟩,
  ⟨[17,17,15,11,10],0x1,0x0,2174⟩,
  ⟨[17,17,15,12,9],0x1,0x0,2178⟩,
  ⟨[17,17,15,13,8],0x1,0x0,2181⟩,
  ⟨[17,17,16,10,10],0x1,0x0,2189⟩,
  ⟨[17,17,16,11,9],0x1,0x0,2192⟩,
  ⟨[17,17,16,12,8],0x1,0x0,2195⟩,
  ⟨[17,17,16,13,7],0x1,0x0,2197⟩,
  ⟨[17,17,16,14,6],0x1,0x0,2198⟩]
def gateData224 : Array RowGate := #[
  ⟨[17,17,17,10,9],0x1,0x0,2203⟩,
  ⟨[17,17,17,11,8],0x1,0x0,2205⟩,
  ⟨[17,17,17,12,7],0x1,0x0,2207⟩,
  ⟨[17,17,17,13,6],0x1,0x0,2208⟩,
  ⟨[18,13,13,13,13],0x1,0x0,1684⟩,
  ⟨[18,14,13,13,12],0x1,0x0,1748⟩,
  ⟨[18,14,14,12,12],0x1,0x0,1769⟩,
  ⟨[18,14,14,13,11],0x1,0x0,1775⟩,
  ⟨[18,14,14,14,10],0x1,0x0,1783⟩,
  ⟨[18,15,13,12,12],0x1,0x0,1849⟩,
  ⟨[18,15,13,13,11],0x1,0x0,1855⟩,
  ⟨[18,15,14,12,11],0x1,0x0,1874⟩,
  ⟨[18,15,14,13,10],0x1,0x0,1880⟩,
  ⟨[18,15,14,14,9],0x1,0x0,1888⟩,
  ⟨[18,15,15,11,11],0x1,0x0,1902⟩,
  ⟨[18,15,15,12,10],0x1,0x0,1907⟩]
def gateData225 : Array RowGate := #[
  ⟨[18,15,15,13,9],0x1,0x0,1913⟩,
  ⟨[18,15,15,14,8],0x1,0x0,1919⟩,
  ⟨[18,15,15,15,7],0x1,0x0,1923⟩,
  ⟨[18,16,12,12,12],0x1,0x0,1972⟩,
  ⟨[18,16,13,12,11],0x1,0x0,1989⟩,
  ⟨[18,16,13,13,10],0x1,0x0,1995⟩,
  ⟨[18,16,14,11,11],0x1,0x0,2008⟩,
  ⟨[18,16,14,12,10],0x1,0x0,2013⟩,
  ⟨[18,16,14,13,9],0x1,0x0,2019⟩,
  ⟨[18,16,14,14,8],0x1,0x0,2025⟩,
  ⟨[18,16,15,11,10],0x1,0x0,2037⟩,
  ⟨[18,16,15,12,9],0x1,0x0,2042⟩,
  ⟨[18,16,15,13,8],0x1,0x0,2047⟩,
  ⟨[18,16,16,10,10],0x1,0x0,2061⟩,
  ⟨[18,16,16,11,9],0x1,0x0,2064⟩,
  ⟨[18,16,16,12,8],0x1,0x0,2069⟩]
def gateData226 : Array RowGate := #[
  ⟨[18,16,16,13,7],0x1,0x0,2073⟩,
  ⟨[18,16,16,14,6],0x1,0x0,2076⟩,
  ⟨[18,17,12,12,11],0x1,0x0,2117⟩,
  ⟨[18,17,13,11,11],0x1,0x0,2129⟩,
  ⟨[18,17,13,12,10],0x1,0x0,2134⟩,
  ⟨[18,17,13,13,9],0x1,0x0,2139⟩,
  ⟨[18,17,14,11,10],0x1,0x0,2150⟩,
  ⟨[18,17,14,12,9],0x1,0x0,2155⟩,
  ⟨[18,17,14,13,8],0x1,0x0,2159⟩,
  ⟨[18,17,14,14,7],0x1,0x0,2163⟩,
  ⟨[18,17,15,10,10],0x1,0x0,2170⟩,
  ⟨[18,17,15,11,9],0x1,0x0,2173⟩,
  ⟨[18,17,15,12,8],0x1,0x0,2177⟩,
  ⟨[18,17,15,13,7],0x1,0x0,2180⟩,
  ⟨[18,17,15,14,6],0x1,0x0,2183⟩,
  ⟨[18,17,16,10,9],0x1,0x0,2188⟩]
def gateData227 : Array RowGate := #[
  ⟨[18,17,16,11,8],0x1,0x0,2191⟩,
  ⟨[18,17,16,12,7],0x1,0x0,2194⟩,
  ⟨[18,17,16,13,6],0x1,0x0,2196⟩,
  ⟨[18,17,17,9,9],0x1,0x0,2200⟩,
  ⟨[18,17,17,10,8],0x1,0x0,2202⟩,
  ⟨[18,17,17,11,7],0x1,0x0,2204⟩,
  ⟨[18,17,17,12,6],0x1,0x0,2206⟩,
  ⟨[18,18,12,11,11],0x1,0x0,2238⟩,
  ⟨[18,18,12,12,10],0x1,0x0,2243⟩,
  ⟨[18,18,13,11,10],0x1,0x0,2253⟩,
  ⟨[18,18,13,12,9],0x1,0x0,2257⟩,
  ⟨[18,18,13,13,8],0x1,0x0,2260⟩,
  ⟨[18,18,14,10,10],0x1,0x0,2266⟩,
  ⟨[18,18,14,11,9],0x1,0x0,2269⟩,
  ⟨[18,18,14,12,8],0x1,0x0,2272⟩,
  ⟨[18,18,14,13,7],0x1,0x0,2274⟩]
def gateData228 : Array RowGate := #[
  ⟨[18,18,14,14,6],0x1,0x0,2276⟩,
  ⟨[18,18,15,10,9],0x1,0x0,2281⟩,
  ⟨[18,18,15,11,8],0x1,0x0,2283⟩,
  ⟨[18,18,15,12,7],0x1,0x0,2285⟩,
  ⟨[18,18,15,13,6],0x1,0x0,2286⟩,
  ⟨[18,18,15,14,5],0x1,0x0,2287⟩,
  ⟨[18,18,16,9,9],0x1,0x0,2289⟩,
  ⟨[18,18,16,10,8],0x1,0x0,2291⟩,
  ⟨[18,18,16,11,7],0x1,0x0,2292⟩,
  ⟨[18,18,16,12,6],0x1,0x0,2293⟩,
  ⟨[18,18,17,9,8],0x1,0x0,2294⟩,
  ⟨[18,18,17,10,7],0x1,0x0,2295⟩,
  ⟨[19,13,13,13,12],0x1,0x0,1683⟩,
  ⟨[19,14,13,12,12],0x1,0x0,1741⟩,
  ⟨[19,14,13,13,11],0x1,0x0,1747⟩,
  ⟨[19,14,14,12,11],0x1,0x0,1768⟩]
def gateData229 : Array RowGate := #[
  ⟨[19,14,14,13,10],0x1,0x0,1774⟩,
  ⟨[19,14,14,14,9],0x1,0x0,1782⟩,
  ⟨[19,15,12,12,12],0x1,0x0,1830⟩,
  ⟨[19,15,13,12,11],0x1,0x0,1848⟩,
  ⟨[19,15,13,13,10],0x1,0x0,1854⟩,
  ⟨[19,15,14,11,11],0x1,0x0,1868⟩,
  ⟨[19,15,14,12,10],0x1,0x0,1873⟩,
  ⟨[19,15,14,13,9],0x1,0x0,1879⟩,
  ⟨[19,15,14,14,8],0x1,0x0,1887⟩,
  ⟨[19,15,15,11,10],0x1,0x0,1901⟩,
  ⟨[19,15,15,12,9],0x1,0x0,1906⟩,
  ⟨[19,15,15,13,8],0x1,0x0,1912⟩,
  ⟨[19,16,12,12,11],0x1,0x0,1971⟩,
  ⟨[19,16,13,11,11],0x1,0x0,1983⟩,
  ⟨[19,16,13,12,10],0x1,0x0,1988⟩,
  ⟨[19,16,13,13,9],0x1,0x0,1994⟩]
def gateData230 : Array RowGate := #[
  ⟨[19,16,14,11,10],0x1,0x0,2007⟩,
  ⟨[19,16,14,12,9],0x1,0x0,2012⟩,
  ⟨[19,16,14,13,8],0x1,0x0,2018⟩,
  ⟨[19,16,14,14,7],0x1,0x0,2024⟩,
  ⟨[19,16,15,10,10],0x1,0x0,2033⟩,
  ⟨[19,16,15,11,9],0x1,0x0,2036⟩,
  ⟨[19,16,15,12,8],0x1,0x0,2041⟩,
  ⟨[19,16,15,13,7],0x1,0x0,2046⟩,
  ⟨[19,16,15,14,6],0x1,0x0,2051⟩,
  ⟨[19,16,16,10,9],0x1,0x0,2060⟩,
  ⟨[19,16,16,11,8],0x1,0x0,2063⟩,
  ⟨[19,16,16,12,7],0x1,0x0,2068⟩,
  ⟨[19,16,16,13,6],0x1,0x0,2072⟩,
  ⟨[19,17,12,11,11],0x1,0x0,2111⟩,
  ⟨[19,17,12,12,10],0x1,0x0,2116⟩,
  ⟨[19,17,13,11,10],0x1,0x0,2128⟩]
def gateData231 : Array RowGate := #[
  ⟨[19,17,13,12,9],0x1,0x0,2133⟩,
  ⟨[19,17,13,13,8],0x1,0x0,2138⟩,
  ⟨[19,17,14,10,10],0x1,0x0,2146⟩,
  ⟨[19,17,14,11,9],0x1,0x0,2149⟩,
  ⟨[19,17,14,12,8],0x1,0x0,2154⟩,
  ⟨[19,17,14,13,7],0x1,0x0,2158⟩,
  ⟨[19,17,14,14,6],0x1,0x0,2162⟩,
  ⟨[19,17,15,10,9],0x1,0x0,2169⟩,
  ⟨[19,17,15,11,8],0x1,0x0,2172⟩,
  ⟨[19,17,15,12,7],0x1,0x0,2176⟩,
  ⟨[19,17,15,13,6],0x1,0x0,2179⟩,
  ⟨[19,17,15,14,5],0x1,0x0,2182⟩,
  ⟨[19,17,16,9,9],0x1,0x0,2185⟩,
  ⟨[19,17,16,10,8],0x1,0x0,2187⟩,
  ⟨[19,17,16,11,7],0x1,0x0,2190⟩,
  ⟨[19,17,16,12,6],0x1,0x0,2193⟩]
def gateData232 : Array RowGate := #[
  ⟨[19,17,17,9,8],0x1,0x0,2199⟩,
  ⟨[19,17,17,10,7],0x1,0x0,2201⟩,
  ⟨[19,18,11,11,11],0x1,0x0,2227⟩,
  ⟨[19,18,12,11,10],0x1,0x0,2237⟩,
  ⟨[19,18,12,12,9],0x1,0x0,2242⟩,
  ⟨[19,18,13,10,10],0x1,0x0,2249⟩,
  ⟨[19,18,13,11,9],0x1,0x0,2252⟩,
  ⟨[19,18,13,12,8],0x1,0x0,2256⟩,
  ⟨[19,18,13,13,7],0x1,0x0,2259⟩,
  ⟨[19,18,14,10,9],0x1,0x0,2265⟩,
  ⟨[19,18,14,11,8],0x1,0x0,2268⟩,
  ⟨[19,18,14,12,7],0x1,0x0,2271⟩,
  ⟨[19,18,14,13,6],0x1,0x0,2273⟩,
  ⟨[19,18,14,14,5],0x1,0x0,2275⟩,
  ⟨[19,18,15,9,9],0x1,0x0,2278⟩,
  ⟨[19,18,15,10,8],0x1,0x0,2280⟩]
def gateData233 : Array RowGate := #[
  ⟨[19,18,15,11,7],0x1,0x0,2282⟩,
  ⟨[19,18,15,12,6],0x1,0x0,2284⟩,
  ⟨[19,18,16,9,8],0x1,0x0,2288⟩,
  ⟨[19,18,16,10,7],0x1,0x0,2290⟩,
  ⟨[19,19,11,11,10],0x1,0x0,2315⟩,
  ⟨[19,19,12,10,10],0x1,0x0,2321⟩,
  ⟨[19,19,12,11,9],0x1,0x0,2324⟩,
  ⟨[19,19,12,12,8],0x1,0x0,2327⟩,
  ⟨[19,19,13,10,9],0x1,0x0,2332⟩,
  ⟨[19,19,13,11,8],0x1,0x0,2334⟩,
  ⟨[19,19,13,12,7],0x1,0x0,2336⟩,
  ⟨[19,19,13,13,6],0x1,0x0,2337⟩,
  ⟨[19,19,14,9,9],0x1,0x0,2339⟩,
  ⟨[19,19,14,10,8],0x1,0x0,2341⟩,
  ⟨[19,19,14,11,7],0x1,0x0,2342⟩,
  ⟨[19,19,14,12,6],0x1,0x0,2343⟩]
def gateData234 : Array RowGate := #[
  ⟨[19,19,15,9,8],0x1,0x0,2344⟩,
  ⟨[19,19,15,10,7],0x1,0x0,2345⟩,
  ⟨[20,13,13,12,12],0x1,0x0,1676⟩,
  ⟨[20,13,13,13,11],0x1,0x0,1682⟩,
  ⟨[20,14,12,12,12],0x1,0x0,1721⟩,
  ⟨[20,14,13,12,11],0x1,0x0,1740⟩,
  ⟨[20,14,13,13,10],0x1,0x0,1746⟩,
  ⟨[20,14,14,11,11],0x1,0x0,1761⟩,
  ⟨[20,14,14,12,10],0x1,0x0,1767⟩,
  ⟨[20,14,14,13,9],0x1,0x0,1773⟩,
  ⟨[20,14,14,14,8],0x1,0x0,1781⟩,
  ⟨[20,15,12,12,11],0x1,0x0,1829⟩,
  ⟨[20,15,13,11,11],0x1,0x0,1842⟩,
  ⟨[20,15,13,12,10],0x1,0x0,1847⟩,
  ⟨[20,15,13,13,9],0x1,0x0,1853⟩,
  ⟨[20,15,14,11,10],0x1,0x0,1867⟩]
def gateData235 : Array RowGate := #[
  ⟨[20,15,14,12,9],0x1,0x0,1872⟩,
  ⟨[20,15,14,13,8],0x1,0x0,1878⟩,
  ⟨[20,15,14,14,7],0x1,0x0,1886⟩,
  ⟨[20,15,15,10,10],0x1,0x0,1897⟩,
  ⟨[20,15,15,11,9],0x1,0x0,1900⟩,
  ⟨[20,15,15,12,8],0x1,0x0,1905⟩,
  ⟨[20,15,15,13,7],0x1,0x0,1911⟩,
  ⟨[20,15,15,14,6],0x1,0x0,1918⟩,
  ⟨[20,16,12,11,11],0x1,0x0,1965⟩,
  ⟨[20,16,12,12,10],0x1,0x0,1970⟩,
  ⟨[20,16,13,11,10],0x1,0x0,1982⟩,
  ⟨[20,16,13,12,9],0x1,0x0,1987⟩,
  ⟨[20,16,13,13,8],0x1,0x0,1993⟩,
  ⟨[20,16,14,10,10],0x1,0x0,2003⟩,
  ⟨[20,16,14,11,9],0x1,0x0,2006⟩,
  ⟨[20,16,14,12,8],0x1,0x0,2011⟩]
def gateData236 : Array RowGate := #[
  ⟨[20,16,14,13,7],0x1,0x0,2017⟩,
  ⟨[20,16,14,14,6],0x1,0x0,2023⟩,
  ⟨[20,16,15,10,9],0x1,0x0,2032⟩,
  ⟨[20,16,15,11,8],0x1,0x0,2035⟩,
  ⟨[20,16,15,12,7],0x1,0x0,2040⟩,
  ⟨[20,16,15,13,6],0x1,0x0,2045⟩,
  ⟨[20,16,15,14,5],0x1,0x0,2050⟩,
  ⟨[20,16,16,9,9],0x1,0x0,2057⟩,
  ⟨[20,16,16,10,8],0x1,0x0,2059⟩,
  ⟨[20,16,16,11,7],0x1,0x0,2062⟩,
  ⟨[20,16,16,12,6],0x1,0x0,2067⟩,
  ⟨[20,17,11,11,11],0x1,0x0,2100⟩,
  ⟨[20,17,12,11,10],0x1,0x0,2110⟩,
  ⟨[20,17,12,12,9],0x1,0x0,2115⟩,
  ⟨[20,17,13,10,10],0x1,0x0,2124⟩,
  ⟨[20,17,13,11,9],0x1,0x0,2127⟩]
def gateData237 : Array RowGate := #[
  ⟨[20,17,13,12,8],0x1,0x0,2132⟩,
  ⟨[20,17,13,13,7],0x1,0x0,2137⟩,
  ⟨[20,17,14,10,9],0x1,0x0,2145⟩,
  ⟨[20,17,14,11,8],0x1,0x0,2148⟩,
  ⟨[20,17,14,12,7],0x1,0x0,2153⟩,
  ⟨[20,17,14,13,6],0x1,0x0,2157⟩,
  ⟨[20,17,14,14,5],0x1,0x0,2161⟩,
  ⟨[20,17,15,9,9],0x1,0x0,2166⟩,
  ⟨[20,17,15,10,8],0x1,0x0,2168⟩,
  ⟨[20,17,15,11,7],0x1,0x0,2171⟩,
  ⟨[20,17,15,12,6],0x1,0x0,2175⟩,
  ⟨[20,17,16,9,8],0x1,0x0,2184⟩,
  ⟨[20,17,16,10,7],0x1,0x0,2186⟩,
  ⟨[20,18,11,11,10],0x1,0x0,2226⟩,
  ⟨[20,18,12,10,10],0x1,0x0,2233⟩,
  ⟨[20,18,12,11,9],0x1,0x0,2236⟩]
def gateData238 : Array RowGate := #[
  ⟨[20,18,12,12,8],0x1,0x0,2241⟩,
  ⟨[20,18,13,10,9],0x1,0x0,2248⟩,
  ⟨[20,18,13,11,8],0x1,0x0,2251⟩,
  ⟨[20,18,13,12,7],0x1,0x0,2255⟩,
  ⟨[20,18,13,13,6],0x1,0x0,2258⟩,
  ⟨[20,18,14,9,9],0x1,0x0,2262⟩,
  ⟨[20,18,14,10,8],0x1,0x0,2264⟩,
  ⟨[20,18,14,11,7],0x1,0x0,2267⟩,
  ⟨[20,18,14,12,6],0x1,0x0,2270⟩,
  ⟨[20,18,15,9,8],0x1,0x0,2277⟩,
  ⟨[20,18,15,10,7],0x1,0x0,2279⟩,
  ⟨[20,19,11,10,10],0x1,0x0,2311⟩,
  ⟨[20,19,11,11,9],0x1,0x0,2314⟩,
  ⟨[20,19,12,10,9],0x1,0x0,2320⟩,
  ⟨[20,19,12,11,8],0x1,0x0,2323⟩,
  ⟨[20,19,12,12,7],0x1,0x0,2326⟩]
def gateData239 : Array RowGate := #[
  ⟨[20,19,13,9,9],0x1,0x0,2329⟩,
  ⟨[20,19,13,10,8],0x1,0x0,2331⟩,
  ⟨[20,19,13,11,7],0x1,0x0,2333⟩,
  ⟨[20,19,13,12,6],0x1,0x0,2335⟩,
  ⟨[20,19,14,9,8],0x1,0x0,2338⟩,
  ⟨[20,19,14,10,7],0x1,0x0,2340⟩,
  ⟨[20,20,10,10,10],0x1,0x0,2360⟩,
  ⟨[20,20,11,10,9],0x1,0x0,2365⟩,
  ⟨[20,20,11,11,8],0x1,0x0,2367⟩,
  ⟨[20,20,12,9,9],0x1,0x0,2369⟩,
  ⟨[20,20,12,10,8],0x1,0x0,2371⟩,
  ⟨[20,20,12,11,7],0x1,0x0,2372⟩,
  ⟨[20,20,12,12,6],0x1,0x0,2373⟩,
  ⟨[20,20,13,9,8],0x1,0x0,2374⟩,
  ⟨[20,20,13,10,7],0x1,0x0,2375⟩,
  ⟨[21,13,12,12,12],0x1,0x0,1658⟩]
def gateData240 : Array RowGate := #[
  ⟨[21,13,13,12,11],0x1,0x0,1675⟩,
  ⟨[21,13,13,13,10],0x1,0x0,1681⟩,
  ⟨[21,14,12,12,11],0x1,0x0,1720⟩,
  ⟨[21,14,13,11,11],0x1,0x0,1734⟩,
  ⟨[21,14,13,12,10],0x1,0x0,1739⟩,
  ⟨[21,14,13,13,9],0x1,0x0,1745⟩,
  ⟨[21,14,14,11,10],0x1,0x0,1760⟩,
  ⟨[21,14,14,12,9],0x1,0x0,1766⟩,
  ⟨[21,14,14,13,8],0x1,0x0,1772⟩,
  ⟨[21,14,14,14,7],0x1,0x0,1780⟩,
  ⟨[21,15,12,11,11],0x1,0x0,1823⟩,
  ⟨[21,15,12,12,10],0x1,0x0,1828⟩,
  ⟨[21,15,13,11,10],0x1,0x0,1841⟩,
  ⟨[21,15,13,12,9],0x1,0x0,1846⟩,
  ⟨[21,15,13,13,8],0x1,0x0,1852⟩,
  ⟨[21,15,14,10,10],0x1,0x0,1863⟩]
def gateData241 : Array RowGate := #[
  ⟨[21,15,14,11,9],0x1,0x0,1866⟩,
  ⟨[21,15,14,12,8],0x1,0x0,1871⟩,
  ⟨[21,15,14,13,7],0x1,0x0,1877⟩,
  ⟨[21,15,14,14,6],0x1,0x0,1885⟩,
  ⟨[21,15,15,10,9],0x1,0x0,1896⟩,
  ⟨[21,15,15,11,8],0x1,0x0,1899⟩,
  ⟨[21,15,15,12,7],0x1,0x0,1904⟩,
  ⟨[21,15,15,13,6],0x1,0x0,1910⟩,
  ⟨[21,15,15,14,5],0x1,0x0,1917⟩,
  ⟨[21,16,11,11,11],0x1,0x0,1954⟩,
  ⟨[21,16,12,11,10],0x1,0x0,1964⟩,
  ⟨[21,16,12,12,9],0x1,0x0,1969⟩,
  ⟨[21,16,13,10,10],0x1,0x0,1978⟩,
  ⟨[21,16,13,11,9],0x1,0x0,1981⟩,
  ⟨[21,16,13,12,8],0x1,0x0,1986⟩,
  ⟨[21,16,13,13,7],0x1,0x0,1992⟩]
def gateData242 : Array RowGate := #[
  ⟨[21,16,14,10,9],0x1,0x0,2002⟩,
  ⟨[21,16,14,11,8],0x1,0x0,2005⟩,
  ⟨[21,16,14,12,7],0x1,0x0,2010⟩,
  ⟨[21,16,14,13,6],0x1,0x0,2016⟩,
  ⟨[21,16,14,14,5],0x1,0x0,2022⟩,
  ⟨[21,16,15,9,9],0x1,0x0,2029⟩,
  ⟨[21,16,15,10,8],0x1,0x0,2031⟩,
  ⟨[21,16,15,11,7],0x1,0x0,2034⟩,
  ⟨[21,16,15,12,6],0x1,0x0,2039⟩,
  ⟨[21,16,16,9,8],0x1,0x0,2056⟩,
  ⟨[21,16,16,10,7],0x1,0x0,2058⟩,
  ⟨[21,17,11,11,10],0x1,0x0,2099⟩,
  ⟨[21,17,12,10,10],0x1,0x0,2106⟩,
  ⟨[21,17,12,11,9],0x1,0x0,2109⟩,
  ⟨[21,17,12,12,8],0x1,0x0,2114⟩,
  ⟨[21,17,13,10,9],0x1,0x0,2123⟩]
def gateData243 : Array RowGate := #[
  ⟨[21,17,13,11,8],0x1,0x0,2126⟩,
  ⟨[21,17,13,12,7],0x1,0x0,2131⟩,
  ⟨[21,17,13,13,6],0x1,0x0,2136⟩,
  ⟨[21,17,14,9,9],0x1,0x0,2142⟩,
  ⟨[21,17,14,10,8],0x1,0x0,2144⟩,
  ⟨[21,17,14,11,7],0x1,0x0,2147⟩,
  ⟨[21,17,14,12,6],0x1,0x0,2152⟩,
  ⟨[21,17,15,9,8],0x1,0x0,2165⟩,
  ⟨[21,17,15,10,7],0x1,0x0,2167⟩,
  ⟨[21,18,11,10,10],0x1,0x0,2222⟩,
  ⟨[21,18,11,11,9],0x1,0x0,2225⟩,
  ⟨[21,18,12,10,9],0x1,0x0,2232⟩,
  ⟨[21,18,12,11,8],0x1,0x0,2235⟩,
  ⟨[21,18,12,12,7],0x1,0x0,2240⟩,
  ⟨[21,18,13,9,9],0x1,0x0,2245⟩,
  ⟨[21,18,13,10,8],0x1,0x0,2247⟩]
def gateData244 : Array RowGate := #[
  ⟨[21,18,13,11,7],0x1,0x0,2250⟩,
  ⟨[21,18,13,12,6],0x1,0x0,2254⟩,
  ⟨[21,18,14,9,8],0x1,0x0,2261⟩,
  ⟨[21,18,14,10,7],0x1,0x0,2263⟩,
  ⟨[21,19,10,10,10],0x1,0x0,2305⟩,
  ⟨[21,19,11,10,9],0x1,0x0,2310⟩,
  ⟨[21,19,11,11,8],0x1,0x0,2313⟩,
  ⟨[21,19,12,9,9],0x1,0x0,2317⟩,
  ⟨[21,19,12,10,8],0x1,0x0,2319⟩,
  ⟨[21,19,12,11,7],0x1,0x0,2322⟩,
  ⟨[21,19,12,12,6],0x1,0x0,2325⟩,
  ⟨[21,19,13,9,8],0x1,0x0,2328⟩,
  ⟨[21,19,13,10,7],0x1,0x0,2330⟩,
  ⟨[21,20,10,10,9],0x1,0x0,2359⟩,
  ⟨[21,20,11,9,9],0x1,0x0,2362⟩,
  ⟨[21,20,11,10,8],0x1,0x0,2364⟩]
def gateData245 : Array RowGate := #[
  ⟨[21,20,11,11,7],0x1,0x0,2366⟩,
  ⟨[21,20,12,9,8],0x1,0x0,2368⟩,
  ⟨[21,20,12,10,7],0x1,0x0,2370⟩,
  ⟨[21,21,10,9,9],0x1,0x0,2393⟩,
  ⟨[21,21,10,10,8],0x1,0x0,2395⟩,
  ⟨[21,21,11,9,8],0x1,0x0,2396⟩,
  ⟨[21,21,11,10,7],0x1,0x0,2397⟩,
  ⟨[22,12,12,12,12],0x1,0x0,1617⟩,
  ⟨[22,13,12,12,11],0x1,0x0,1657⟩,
  ⟨[22,13,13,11,11],0x1,0x0,1669⟩,
  ⟨[22,13,13,12,10],0x1,0x0,1674⟩,
  ⟨[22,13,13,13,9],0x1,0x0,1680⟩,
  ⟨[22,14,12,11,11],0x1,0x0,1714⟩,
  ⟨[22,14,12,12,10],0x1,0x0,1719⟩,
  ⟨[22,14,13,11,10],0x1,0x0,1733⟩,
  ⟨[22,14,13,12,9],0x1,0x0,1738⟩]
def gateData246 : Array RowGate := #[
  ⟨[22,14,13,13,8],0x1,0x0,1744⟩,
  ⟨[22,14,14,10,10],0x1,0x0,1755⟩,
  ⟨[22,14,14,11,9],0x1,0x0,1759⟩,
  ⟨[22,14,14,12,8],0x1,0x0,1765⟩,
  ⟨[22,14,14,13,7],0x1,0x0,1771⟩,
  ⟨[22,14,14,14,6],0x1,0x0,1779⟩,
  ⟨[22,15,11,11,11],0x1,0x0,1812⟩,
  ⟨[22,15,12,11,10],0x1,0x0,1822⟩,
  ⟨[22,15,12,12,9],0x1,0x0,1827⟩,
  ⟨[22,15,13,10,10],0x1,0x0,1837⟩,
  ⟨[22,15,13,11,9],0x1,0x0,1840⟩,
  ⟨[22,15,13,12,8],0x1,0x0,1845⟩,
  ⟨[22,15,13,13,7],0x1,0x0,1851⟩,
  ⟨[22,15,14,10,9],0x1,0x0,1862⟩,
  ⟨[22,15,14,11,8],0x1,0x0,1865⟩,
  ⟨[22,15,14,12,7],0x1,0x0,1870⟩]
def gateData247 : Array RowGate := #[
  ⟨[22,15,14,13,6],0x1,0x0,1876⟩,
  ⟨[22,15,14,14,5],0x1,0x0,1884⟩,
  ⟨[22,15,15,9,9],0x1,0x0,1893⟩,
  ⟨[22,15,15,10,8],0x1,0x0,1895⟩,
  ⟨[22,15,15,11,7],0x1,0x0,1898⟩,
  ⟨[22,15,15,12,6],0x1,0x0,1903⟩,
  ⟨[22,16,11,11,10],0x1,0x0,1953⟩,
  ⟨[22,16,12,10,10],0x1,0x0,1960⟩,
  ⟨[22,16,12,11,9],0x1,0x0,1963⟩,
  ⟨[22,16,12,12,8],0x1,0x0,1968⟩,
  ⟨[22,16,13,10,9],0x1,0x0,1977⟩,
  ⟨[22,16,13,11,8],0x1,0x0,1980⟩,
  ⟨[22,16,13,12,7],0x1,0x0,1985⟩,
  ⟨[22,16,13,13,6],0x1,0x0,1991⟩,
  ⟨[22,16,14,9,9],0x1,0x0,1999⟩,
  ⟨[22,16,14,10,8],0x1,0x0,2001⟩]
def gateData248 : Array RowGate := #[
  ⟨[22,16,14,11,7],0x1,0x0,2004⟩,
  ⟨[22,16,14,12,6],0x1,0x0,2009⟩,
  ⟨[22,16,15,9,8],0x1,0x0,2028⟩,
  ⟨[22,16,15,10,7],0x1,0x0,2030⟩,
  ⟨[22,17,11,10,10],0x1,0x0,2095⟩,
  ⟨[22,17,11,11,9],0x1,0x0,2098⟩,
  ⟨[22,17,12,10,9],0x1,0x0,2105⟩,
  ⟨[22,17,12,11,8],0x1,0x0,2108⟩,
  ⟨[22,17,12,12,7],0x1,0x0,2113⟩,
  ⟨[22,17,13,9,9],0x1,0x0,2120⟩,
  ⟨[22,17,13,10,8],0x1,0x0,2122⟩,
  ⟨[22,17,13,11,7],0x1,0x0,2125⟩,
  ⟨[22,17,13,12,6],0x1,0x0,2130⟩,
  ⟨[22,17,14,9,8],0x1,0x0,2141⟩,
  ⟨[22,17,14,10,7],0x1,0x0,2143⟩,
  ⟨[22,18,10,10,10],0x1,0x0,2216⟩]
def gateData249 : Array RowGate := #[
  ⟨[22,18,11,10,9],0x1,0x0,2221⟩,
  ⟨[22,18,11,11,8],0x1,0x0,2224⟩,
  ⟨[22,18,12,9,9],0x1,0x0,2229⟩,
  ⟨[22,18,12,10,8],0x1,0x0,2231⟩,
  ⟨[22,18,12,11,7],0x1,0x0,2234⟩,
  ⟨[22,18,12,12,6],0x1,0x0,2239⟩,
  ⟨[22,18,13,9,8],0x1,0x0,2244⟩,
  ⟨[22,18,13,10,7],0x1,0x0,2246⟩,
  ⟨[22,19,10,10,9],0x1,0x0,2304⟩,
  ⟨[22,19,11,9,9],0x1,0x0,2307⟩,
  ⟨[22,19,11,10,8],0x1,0x0,2309⟩,
  ⟨[22,19,11,11,7],0x1,0x0,2312⟩,
  ⟨[22,19,12,9,8],0x1,0x0,2316⟩,
  ⟨[22,19,12,10,7],0x1,0x0,2318⟩,
  ⟨[22,20,10,9,9],0x1,0x0,2356⟩,
  ⟨[22,20,10,10,8],0x1,0x0,2358⟩]
def gateData250 : Array RowGate := #[
  ⟨[22,20,11,9,8],0x1,0x0,2361⟩,
  ⟨[22,20,11,10,7],0x1,0x0,2363⟩,
  ⟨[22,21,9,9,9],0x1,0x0,2391⟩,
  ⟨[22,21,10,9,8],0x1,0x0,2392⟩,
  ⟨[22,21,10,10,7],0x1,0x0,2394⟩,
  ⟨[22,22,9,9,8],0x1,0x0,2422⟩,
  ⟨[23,12,12,12,11],0x1,0x0,1616⟩,
  ⟨[23,13,12,11,11],0x1,0x0,1651⟩,
  ⟨[23,13,12,12,10],0x1,0x0,1656⟩,
  ⟨[23,13,13,11,10],0x1,0x0,1668⟩,
  ⟨[23,13,13,12,9],0x1,0x0,1673⟩,
  ⟨[23,13,13,13,8],0x1,0x0,1679⟩,
  ⟨[23,14,11,11,11],0x1,0x0,1703⟩,
  ⟨[23,14,12,11,10],0x1,0x0,1713⟩,
  ⟨[23,14,12,12,9],0x1,0x0,1718⟩,
  ⟨[23,14,13,10,10],0x1,0x0,1729⟩]
def gateData251 : Array RowGate := #[
  ⟨[23,14,13,11,9],0x1,0x0,1732⟩,
  ⟨[23,14,13,12,8],0x1,0x0,1737⟩,
  ⟨[23,14,13,13,7],0x1,0x0,1743⟩,
  ⟨[23,14,14,10,9],0x1,0x0,1754⟩,
  ⟨[23,14,14,11,8],0x1,0x0,1758⟩,
  ⟨[23,14,14,12,7],0x1,0x0,1764⟩,
  ⟨[23,14,14,13,6],0x1,0x0,1770⟩,
  ⟨[23,14,14,14,5],0x1,0x0,1778⟩,
  ⟨[23,15,11,11,10],0x1,0x0,1811⟩,
  ⟨[23,15,12,10,10],0x1,0x0,1818⟩,
  ⟨[23,15,12,11,9],0x1,0x0,1821⟩,
  ⟨[23,15,12,12,8],0x1,0x0,1826⟩,
  ⟨[23,15,13,10,9],0x1,0x0,1836⟩,
  ⟨[23,15,13,11,8],0x1,0x0,1839⟩,
  ⟨[23,15,13,12,7],0x1,0x0,1844⟩,
  ⟨[23,15,13,13,6],0x1,0x0,1850⟩]
def gateData252 : Array RowGate := #[
  ⟨[23,15,14,9,9],0x1,0x0,1859⟩,
  ⟨[23,15,14,10,8],0x1,0x0,1861⟩,
  ⟨[23,15,14,11,7],0x1,0x0,1864⟩,
  ⟨[23,15,14,12,6],0x1,0x0,1869⟩,
  ⟨[23,15,15,9,8],0x1,0x0,1892⟩,
  ⟨[23,15,15,10,7],0x1,0x0,1894⟩,
  ⟨[23,16,11,10,10],0x1,0x0,1949⟩,
  ⟨[23,16,11,11,9],0x1,0x0,1952⟩,
  ⟨[23,16,12,10,9],0x1,0x0,1959⟩,
  ⟨[23,16,12,11,8],0x1,0x0,1962⟩,
  ⟨[23,16,12,12,7],0x1,0x0,1967⟩,
  ⟨[23,16,13,9,9],0x1,0x0,1974⟩,
  ⟨[23,16,13,10,8],0x1,0x0,1976⟩,
  ⟨[23,16,13,11,7],0x1,0x0,1979⟩,
  ⟨[23,16,13,12,6],0x1,0x0,1984⟩,
  ⟨[23,16,14,9,8],0x1,0x0,1998⟩]
def gateData253 : Array RowGate := #[
  ⟨[23,16,14,10,7],0x1,0x0,2000⟩,
  ⟨[23,17,10,10,10],0x1,0x0,2089⟩,
  ⟨[23,17,11,10,9],0x1,0x0,2094⟩,
  ⟨[23,17,11,11,8],0x1,0x0,2097⟩,
  ⟨[23,17,12,9,9],0x1,0x0,2102⟩,
  ⟨[23,17,12,10,8],0x1,0x0,2104⟩,
  ⟨[23,17,12,11,7],0x1,0x0,2107⟩,
  ⟨[23,17,12,12,6],0x1,0x0,2112⟩,
  ⟨[23,17,13,9,8],0x1,0x0,2119⟩,
  ⟨[23,17,13,10,7],0x1,0x0,2121⟩,
  ⟨[23,18,10,10,9],0x1,0x0,2215⟩,
  ⟨[23,18,11,9,9],0x1,0x0,2218⟩,
  ⟨[23,18,11,10,8],0x1,0x0,2220⟩,
  ⟨[23,18,11,11,7],0x1,0x0,2223⟩,
  ⟨[23,18,12,9,8],0x1,0x0,2228⟩,
  ⟨[23,18,12,10,7],0x1,0x0,2230⟩]
def gateData254 : Array RowGate := #[
  ⟨[23,19,10,9,9],0x1,0x0,2301⟩,
  ⟨[23,19,10,10,8],0x1,0x0,2303⟩,
  ⟨[23,19,11,9,8],0x1,0x0,2306⟩,
  ⟨[23,19,11,10,7],0x1,0x0,2308⟩,
  ⟨[23,20,9,9,9],0x1,0x0,2354⟩,
  ⟨[23,20,10,9,8],0x1,0x0,2355⟩,
  ⟨[23,20,10,10,7],0x1,0x0,2357⟩,
  ⟨[23,21,9,9,8],0x1,0x0,2390⟩,
  ⟨[24,12,12,11,11],0x1,0x0,1610⟩,
  ⟨[24,12,12,12,10],0x1,0x0,1615⟩,
  ⟨[24,13,11,11,11],0x1,0x0,1640⟩,
  ⟨[24,13,12,11,10],0x1,0x0,1650⟩,
  ⟨[24,13,12,12,9],0x1,0x0,1655⟩,
  ⟨[24,13,13,10,10],0x1,0x0,1664⟩,
  ⟨[24,13,13,11,9],0x1,0x0,1667⟩,
  ⟨[24,13,13,12,8],0x1,0x0,1672⟩]
def gateData255 : Array RowGate := #[
  ⟨[24,13,13,13,7],0x1,0x0,1678⟩,
  ⟨[24,14,11,11,10],0x1,0x0,1702⟩,
  ⟨[24,14,12,10,10],0x1,0x0,1709⟩,
  ⟨[24,14,12,11,9],0x1,0x0,1712⟩,
  ⟨[24,14,12,12,8],0x1,0x0,1717⟩,
  ⟨[24,14,13,10,9],0x1,0x0,1728⟩,
  ⟨[24,14,13,11,8],0x1,0x0,1731⟩,
  ⟨[24,14,13,12,7],0x1,0x0,1736⟩,
  ⟨[24,14,13,13,6],0x1,0x0,1742⟩,
  ⟨[24,14,14,9,9],0x1,0x0,1751⟩,
  ⟨[24,14,14,10,8],0x1,0x0,1753⟩,
  ⟨[24,14,14,11,7],0x1,0x0,1757⟩,
  ⟨[24,14,14,12,6],0x1,0x0,1763⟩,
  ⟨[24,15,11,10,10],0x1,0x0,1807⟩,
  ⟨[24,15,11,11,9],0x1,0x0,1810⟩,
  ⟨[24,15,12,10,9],0x1,0x0,1817⟩]
def gateData256 : Array RowGate := #[
  ⟨[24,15,12,11,8],0x1,0x0,1820⟩,
  ⟨[24,15,12,12,7],0x1,0x0,1825⟩,
  ⟨[24,15,13,9,9],0x1,0x0,1833⟩,
  ⟨[24,15,13,10,8],0x1,0x0,1835⟩,
  ⟨[24,15,13,11,7],0x1,0x0,1838⟩,
  ⟨[24,15,13,12,6],0x1,0x0,1843⟩,
  ⟨[24,15,14,9,8],0x1,0x0,1858⟩,
  ⟨[24,15,14,10,7],0x1,0x0,1860⟩,
  ⟨[24,16,10,10,10],0x1,0x0,1943⟩,
  ⟨[24,16,11,10,9],0x1,0x0,1948⟩,
  ⟨[24,16,11,11,8],0x1,0x0,1951⟩,
  ⟨[24,16,12,9,9],0x1,0x0,1956⟩,
  ⟨[24,16,12,10,8],0x1,0x0,1958⟩,
  ⟨[24,16,12,11,7],0x1,0x0,1961⟩,
  ⟨[24,16,12,12,6],0x1,0x0,1966⟩,
  ⟨[24,16,13,9,8],0x1,0x0,1973⟩]
def gateData257 : Array RowGate := #[
  ⟨[24,16,13,10,7],0x1,0x0,1975⟩,
  ⟨[24,17,10,10,9],0x1,0x0,2088⟩,
  ⟨[24,17,11,9,9],0x1,0x0,2091⟩,
  ⟨[24,17,11,10,8],0x1,0x0,2093⟩,
  ⟨[24,17,11,11,7],0x1,0x0,2096⟩,
  ⟨[24,17,12,9,8],0x1,0x0,2101⟩,
  ⟨[24,17,12,10,7],0x1,0x0,2103⟩,
  ⟨[24,18,10,9,9],0x1,0x0,2212⟩,
  ⟨[24,18,10,10,8],0x1,0x0,2214⟩,
  ⟨[24,18,11,9,8],0x1,0x0,2217⟩,
  ⟨[24,18,11,10,7],0x1,0x0,2219⟩,
  ⟨[24,19,9,9,9],0x1,0x0,2299⟩,
  ⟨[24,19,10,9,8],0x1,0x0,2300⟩,
  ⟨[24,19,10,10,7],0x1,0x0,2302⟩,
  ⟨[24,20,9,9,8],0x1,0x0,2353⟩,
  ⟨[25,12,11,11,11],0x1,0x0,1599⟩]
def gateData258 : Array RowGate := #[
  ⟨[25,12,12,11,10],0x1,0x0,1609⟩,
  ⟨[25,12,12,12,9],0x1,0x0,1614⟩,
  ⟨[25,13,11,11,10],0x1,0x0,1639⟩,
  ⟨[25,13,12,10,10],0x1,0x0,1646⟩,
  ⟨[25,13,12,11,9],0x1,0x0,1649⟩,
  ⟨[25,13,12,12,8],0x1,0x0,1654⟩,
  ⟨[25,13,13,10,9],0x1,0x0,1663⟩,
  ⟨[25,13,13,11,8],0x1,0x0,1666⟩,
  ⟨[25,13,13,12,7],0x1,0x0,1671⟩,
  ⟨[25,13,13,13,6],0x1,0x0,1677⟩,
  ⟨[25,14,11,10,10],0x1,0x0,1698⟩,
  ⟨[25,14,11,11,9],0x1,0x0,1701⟩,
  ⟨[25,14,12,10,9],0x1,0x0,1708⟩,
  ⟨[25,14,12,11,8],0x1,0x0,1711⟩,
  ⟨[25,14,12,12,7],0x1,0x0,1716⟩,
  ⟨[25,14,13,9,9],0x1,0x0,1725⟩]
def gateData259 : Array RowGate := #[
  ⟨[25,14,13,10,8],0x1,0x0,1727⟩,
  ⟨[25,14,13,11,7],0x1,0x0,1730⟩,
  ⟨[25,14,13,12,6],0x1,0x0,1735⟩,
  ⟨[25,14,14,9,8],0x1,0x0,1750⟩,
  ⟨[25,14,14,10,7],0x1,0x0,1752⟩,
  ⟨[25,15,10,10,10],0x1,0x0,1801⟩,
  ⟨[25,15,11,10,9],0x1,0x0,1806⟩,
  ⟨[25,15,11,11,8],0x1,0x0,1809⟩,
  ⟨[25,15,12,9,9],0x1,0x0,1814⟩,
  ⟨[25,15,12,10,8],0x1,0x0,1816⟩,
  ⟨[25,15,12,11,7],0x1,0x0,1819⟩,
  ⟨[25,15,12,12,6],0x1,0x0,1824⟩,
  ⟨[25,15,13,9,8],0x1,0x0,1832⟩,
  ⟨[25,15,13,10,7],0x1,0x0,1834⟩,
  ⟨[25,16,10,10,9],0x1,0x0,1942⟩,
  ⟨[25,16,11,9,9],0x1,0x0,1945⟩]
def gateData260 : Array RowGate := #[
  ⟨[25,16,11,10,8],0x1,0x0,1947⟩,
  ⟨[25,16,11,11,7],0x1,0x0,1950⟩,
  ⟨[25,16,12,9,8],0x1,0x0,1955⟩,
  ⟨[25,16,12,10,7],0x1,0x0,1957⟩,
  ⟨[25,17,10,9,9],0x1,0x0,2085⟩,
  ⟨[25,17,10,10,8],0x1,0x0,2087⟩,
  ⟨[25,17,11,9,8],0x1,0x0,2090⟩,
  ⟨[25,17,11,10,7],0x1,0x0,2092⟩,
  ⟨[25,18,9,9,9],0x1,0x0,2210⟩,
  ⟨[25,18,10,9,8],0x1,0x0,2211⟩,
  ⟨[25,18,10,10,7],0x1,0x0,2213⟩,
  ⟨[25,19,9,9,8],0x1,0x0,2298⟩,
  ⟨[26,11,11,11,11],0x1,0x0,1558⟩,
  ⟨[26,12,11,11,10],0x1,0x0,1598⟩,
  ⟨[26,12,12,10,10],0x1,0x0,1605⟩,
  ⟨[26,12,12,11,9],0x1,0x0,1608⟩]
def gateData261 : Array RowGate := #[
  ⟨[26,12,12,12,8],0x1,0x0,1613⟩,
  ⟨[26,13,11,10,10],0x1,0x0,1635⟩,
  ⟨[26,13,11,11,9],0x1,0x0,1638⟩,
  ⟨[26,13,12,10,9],0x1,0x0,1645⟩,
  ⟨[26,13,12,11,8],0x1,0x0,1648⟩,
  ⟨[26,13,12,12,7],0x1,0x0,1653⟩,
  ⟨[26,13,13,9,9],0x1,0x0,1660⟩,
  ⟨[26,13,13,10,8],0x1,0x0,1662⟩,
  ⟨[26,13,13,11,7],0x1,0x0,1665⟩,
  ⟨[26,13,13,12,6],0x1,0x0,1670⟩,
  ⟨[26,14,10,10,10],0x1,0x0,1692⟩,
  ⟨[26,14,11,10,9],0x1,0x0,1697⟩,
  ⟨[26,14,11,11,8],0x1,0x0,1700⟩,
  ⟨[26,14,12,9,9],0x1,0x0,1705⟩,
  ⟨[26,14,12,10,8],0x1,0x0,1707⟩,
  ⟨[26,14,12,11,7],0x1,0x0,1710⟩]
def gateData262 : Array RowGate := #[
  ⟨[26,14,12,12,6],0x1,0x0,1715⟩,
  ⟨[26,14,13,9,8],0x1,0x0,1724⟩,
  ⟨[26,14,13,10,7],0x1,0x0,1726⟩,
  ⟨[26,15,10,10,9],0x1,0x0,1800⟩,
  ⟨[26,15,11,9,9],0x1,0x0,1803⟩,
  ⟨[26,15,11,10,8],0x1,0x0,1805⟩,
  ⟨[26,15,11,11,7],0x1,0x0,1808⟩,
  ⟨[26,15,12,9,8],0x1,0x0,1813⟩,
  ⟨[26,15,12,10,7],0x1,0x0,1815⟩,
  ⟨[26,16,10,9,9],0x1,0x0,1939⟩,
  ⟨[26,16,10,10,8],0x1,0x0,1941⟩,
  ⟨[26,16,11,9,8],0x1,0x0,1944⟩,
  ⟨[26,16,11,10,7],0x1,0x0,1946⟩,
  ⟨[26,17,9,9,9],0x1,0x0,2083⟩,
  ⟨[26,17,10,9,8],0x1,0x0,2084⟩,
  ⟨[26,17,10,10,7],0x1,0x0,2086⟩]
def gateData263 : Array RowGate := #[
  ⟨[26,18,9,9,8],0x1,0x0,2209⟩,
  ⟨[27,11,11,11,10],0x1,0x0,1557⟩,
  ⟨[27,12,11,10,10],0x1,0x0,1594⟩,
  ⟨[27,12,11,11,9],0x1,0x0,1597⟩,
  ⟨[27,12,12,10,9],0x1,0x0,1604⟩,
  ⟨[27,12,12,11,8],0x1,0x0,1607⟩,
  ⟨[27,12,12,12,7],0x1,0x0,1612⟩,
  ⟨[27,13,10,10,10],0x1,0x0,1629⟩,
  ⟨[27,13,11,10,9],0x1,0x0,1634⟩,
  ⟨[27,13,11,11,8],0x1,0x0,1637⟩,
  ⟨[27,13,12,9,9],0x1,0x0,1642⟩,
  ⟨[27,13,12,10,8],0x1,0x0,1644⟩,
  ⟨[27,13,12,11,7],0x1,0x0,1647⟩,
  ⟨[27,13,12,12,6],0x1,0x0,1652⟩,
  ⟨[27,13,13,9,8],0x1,0x0,1659⟩,
  ⟨[27,13,13,10,7],0x1,0x0,1661⟩]
def gateData264 : Array RowGate := #[
  ⟨[27,14,10,10,9],0x1,0x0,1691⟩,
  ⟨[27,14,11,9,9],0x1,0x0,1694⟩,
  ⟨[27,14,11,10,8],0x1,0x0,1696⟩,
  ⟨[27,14,11,11,7],0x1,0x0,1699⟩,
  ⟨[27,14,12,9,8],0x1,0x0,1704⟩,
  ⟨[27,14,12,10,7],0x1,0x0,1706⟩,
  ⟨[27,15,10,9,9],0x1,0x0,1797⟩,
  ⟨[27,15,10,10,8],0x1,0x0,1799⟩,
  ⟨[27,15,11,9,8],0x1,0x0,1802⟩,
  ⟨[27,15,11,10,7],0x1,0x0,1804⟩,
  ⟨[27,16,9,9,9],0x1,0x0,1937⟩,
  ⟨[27,16,10,9,8],0x1,0x0,1938⟩,
  ⟨[27,16,10,10,7],0x1,0x0,1940⟩,
  ⟨[27,17,9,9,8],0x1,0x0,2082⟩,
  ⟨[28,11,11,10,10],0x1,0x0,1553⟩,
  ⟨[28,11,11,11,9],0x1,0x0,1556⟩]
def gateData265 : Array RowGate := #[
  ⟨[28,12,10,10,10],0x1,0x0,1587⟩,
  ⟨[28,12,11,10,9],0x1,0x0,1593⟩,
  ⟨[28,12,11,11,8],0x1,0x0,1596⟩,
  ⟨[28,12,12,9,9],0x1,0x0,1601⟩,
  ⟨[28,12,12,10,8],0x1,0x0,1603⟩,
  ⟨[28,12,12,11,7],0x1,0x0,1606⟩,
  ⟨[28,12,12,12,6],0x1,0x0,1611⟩,
  ⟨[28,13,10,10,9],0x1,0x0,1628⟩,
  ⟨[28,13,11,9,9],0x1,0x0,1631⟩,
  ⟨[28,13,11,10,8],0x1,0x0,1633⟩,
  ⟨[28,13,11,11,7],0x1,0x0,1636⟩,
  ⟨[28,13,12,9,8],0x1,0x0,1641⟩,
  ⟨[28,13,12,10,7],0x1,0x0,1643⟩,
  ⟨[28,14,10,9,9],0x1,0x0,1688⟩,
  ⟨[28,14,10,10,8],0x1,0x0,1690⟩,
  ⟨[28,14,11,9,8],0x1,0x0,1693⟩]
def gateData266 : Array RowGate := #[
  ⟨[28,14,11,10,7],0x1,0x0,1695⟩,
  ⟨[28,15,9,9,9],0x1,0x0,1795⟩,
  ⟨[28,15,10,9,8],0x1,0x0,1796⟩,
  ⟨[28,15,10,10,7],0x1,0x0,1798⟩,
  ⟨[28,16,9,9,8],0x1,0x0,1936⟩,
  ⟨[29,11,10,10,10],0x1,0x0,1547⟩,
  ⟨[29,11,11,10,9],0x1,0x0,1552⟩,
  ⟨[29,11,11,11,8],0x1,0x0,1555⟩,
  ⟨[29,12,10,10,9],0x1,0x0,1586⟩,
  ⟨[29,12,11,9,9],0x1,0x0,1589⟩,
  ⟨[29,12,11,10,8],0x1,0x0,1592⟩,
  ⟨[29,12,11,11,7],0x1,0x0,1595⟩,
  ⟨[29,12,12,9,8],0x1,0x0,1600⟩,
  ⟨[29,12,12,10,7],0x1,0x0,1602⟩,
  ⟨[29,13,10,9,9],0x1,0x0,1625⟩,
  ⟨[29,13,10,10,8],0x1,0x0,1627⟩]
def gateData267 : Array RowGate := #[
  ⟨[29,13,11,9,8],0x1,0x0,1630⟩,
  ⟨[29,13,11,10,7],0x1,0x0,1632⟩,
  ⟨[29,14,9,9,9],0x1,0x0,1686⟩,
  ⟨[29,14,10,9,8],0x1,0x0,1687⟩,
  ⟨[29,14,10,10,7],0x1,0x0,1689⟩,
  ⟨[29,15,9,9,8],0x1,0x0,1794⟩,
  ⟨[30,10,10,10,10],0x1,0x0,1529⟩,
  ⟨[30,11,10,10,9],0x1,0x0,1546⟩,
  ⟨[30,11,11,9,9],0x1,0x0,1549⟩,
  ⟨[30,11,11,10,8],0x1,0x0,1551⟩,
  ⟨[30,11,11,11,7],0x1,0x0,1554⟩,
  ⟨[30,12,10,9,9],0x1,0x0,1583⟩,
  ⟨[30,12,10,10,8],0x1,0x0,1585⟩,
  ⟨[30,12,11,9,8],0x1,0x0,1588⟩,
  ⟨[30,12,11,10,7],0x1,0x0,1591⟩,
  ⟨[30,13,9,9,9],0x1,0x0,1623⟩]
def gateData268 : Array RowGate := #[
  ⟨[30,13,10,9,8],0x1,0x0,1624⟩,
  ⟨[30,13,10,10,7],0x1,0x0,1626⟩,
  ⟨[30,14,9,9,8],0x1,0x0,1685⟩,
  ⟨[31,10,10,10,9],0x1,0x0,1528⟩,
  ⟨[31,11,10,9,9],0x1,0x0,1543⟩,
  ⟨[31,11,10,10,8],0x1,0x0,1545⟩,
  ⟨[31,11,11,9,8],0x1,0x0,1548⟩,
  ⟨[31,11,11,10,7],0x1,0x0,1550⟩,
  ⟨[31,12,9,9,9],0x1,0x0,1581⟩,
  ⟨[31,12,10,9,8],0x1,0x0,1582⟩,
  ⟨[31,12,10,10,7],0x1,0x0,1584⟩,
  ⟨[31,13,9,9,8],0x1,0x0,1622⟩,
  ⟨[32,10,10,9,9],0x1,0x0,1524⟩,
  ⟨[32,10,10,10,8],0x1,0x0,1527⟩,
  ⟨[32,11,9,9,9],0x1,0x0,1541⟩,
  ⟨[32,11,10,9,8],0x1,0x0,1542⟩]
def gateData269 : Array RowGate := #[
  ⟨[32,11,10,10,7],0x1,0x0,1544⟩,
  ⟨[32,12,9,9,8],0x1,0x0,1580⟩,
  ⟨[33,10,9,9,9],0x1,0x0,1522⟩,
  ⟨[33,10,10,9,8],0x1,0x0,1523⟩,
  ⟨[33,10,10,10,7],0x1,0x0,1526⟩,
  ⟨[33,11,9,9,8],0x1,0x0,1540⟩,
  ⟨[34,9,9,9,9],0x1,0x0,1514⟩,
  ⟨[34,10,9,9,8],0x1,0x0,1521⟩,
  ⟨[35,9,9,9,8],0x1,0x0,1513⟩,
  ⟨[6,12,12,12,12,16],0x1,0x0,3334⟩,
  ⟨[6,12,12,12,13,15],0x1,0x0,3335⟩,
  ⟨[6,12,13,13,13,13],0x1,0x0,3337⟩,
  ⟨[6,12,14,12,12,14],0x1,0x0,3338⟩,
  ⟨[6,12,14,12,13,13],0x1,0x0,3339⟩,
  ⟨[7,10,10,13,13,17],0x1,0x0,3211⟩,
  ⟨[7,10,10,13,14,16],0x1,0x0,3212⟩]
def gateData270 : Array RowGate := #[
  ⟨[7,10,10,15,13,15],0x1,0x0,3213⟩,
  ⟨[7,10,11,11,12,19],0x1,0x0,3215⟩,
  ⟨[7,10,11,11,13,18],0x1,0x0,3216⟩,
  ⟨[7,10,11,11,14,17],0x1,0x0,3217⟩,
  ⟨[7,10,11,11,15,16],0x1,0x0,3218⟩,
  ⟨[7,10,11,11,20,11],0x1,0x0,3219⟩,
  ⟨[7,10,11,12,13,17],0x1,0x0,3220⟩,
  ⟨[7,10,11,12,14,16],0x1,0x0,3222⟩,
  ⟨[7,10,11,12,15,15],0x1,0x0,3223⟩,
  ⟨[7,10,11,12,18,12],0x1,0x0,3224⟩,
  ⟨[7,10,11,13,14,15],0x1,0x0,3226⟩,
  ⟨[7,10,14,13,13,13],0x1,0x0,3230⟩,
  ⟨[7,10,14,14,10,15],0x1,0x0,3231⟩,
  ⟨[7,10,14,14,11,14],0x1,0x0,3232⟩,
  ⟨[7,10,15,12,12,14],0x1,0x0,3233⟩,
  ⟨[7,11,11,11,12,18],0x1,0x0,3264⟩]
def gateData271 : Array RowGate := #[
  ⟨[7,11,11,11,13,17],0x1,0x0,3266⟩,
  ⟨[7,11,11,11,14,16],0x1,0x0,3267⟩,
  ⟨[7,11,11,11,15,15],0x1,0x0,3268⟩,
  ⟨[7,11,11,12,14,15],0x1,0x0,3270⟩,
  ⟨[7,11,12,12,12,16],0x1,0x0,3274⟩,
  ⟨[7,11,12,12,13,15],0x1,0x0,3275⟩,
  ⟨[7,11,13,13,13,13],0x1,0x0,3276⟩,
  ⟨[7,11,14,12,12,14],0x1,0x0,3277⟩,
  ⟨[7,11,14,12,13,13],0x1,0x0,3278⟩,
  ⟨[7,12,12,13,13,13],0x1,0x0,3336⟩,
  ⟨[8,10,11,12,14,15],0x1,0x0,3221⟩,
  ⟨[8,10,13,13,13,13],0x1,0x0,3229⟩,
  ⟨[8,11,11,14,11,15],0x1,0x0,3272⟩,
  ⟨[9,9,9,9,9,8],0x1,0x0,3185⟩,
  ⟨[9,9,9,9,9,16],0x1,0x0,3187⟩,
  ⟨[9,9,9,11,9,14],0x1,0x0,3188⟩]
def gateData272 : Array RowGate := #[
  ⟨[9,9,9,13,9,12],0x1,0x0,3189⟩,
  ⟨[9,9,10,10,9,14],0x1,0x0,3190⟩,
  ⟨[9,9,10,11,9,13],0x1,0x0,3191⟩,
  ⟨[9,9,12,11,9,12],0x1,0x0,3192⟩,
  ⟨[9,10,9,9,9,15],0x1,0x0,3195⟩,
  ⟨[9,10,9,12,9,12],0x1,0x0,3196⟩,
  ⟨[9,10,10,11,12,18],0x1,0x0,3206⟩,
  ⟨[9,10,10,11,13,17],0x1,0x0,3207⟩,
  ⟨[9,10,10,11,14,16],0x1,0x0,3208⟩,
  ⟨[9,10,10,11,15,15],0x1,0x0,3209⟩,
  ⟨[9,10,10,12,14,15],0x1,0x0,3210⟩,
  ⟨[9,10,11,14,11,15],0x1,0x0,3227⟩,
  ⟨[9,10,12,13,13,13],0x1,0x0,3228⟩,
  ⟨[9,11,9,9,13,11],0x1,0x0,3236⟩,
  ⟨[9,11,11,13,13,13],0x1,0x0,3271⟩,
  ⟨[9,12,12,12,12,13],0x1,0x0,3333⟩]
def gateData273 : Array RowGate := #[
  ⟨[10,9,9,9,9,8],0x1,0x0,3185⟩,
  ⟨[10,10,9,9,9,8],0x1,0x0,3193⟩,
  ⟨[10,10,10,9,9,8],0x1,0x0,3197⟩,
  ⟨[10,10,10,9,9,9],0x1,0x0,3198⟩,
  ⟨[10,10,10,10,9,8],0x1,0x0,3199⟩,
  ⟨[10,10,10,10,9,9],0x1,0x0,3200⟩,
  ⟨[10,10,10,10,10,10],0x1,0x0,3204⟩,
  ⟨[10,10,10,11,10,12],0x1,0x0,3205⟩,
  ⟨[10,10,11,10,10,10],0x1,0x0,3214⟩,
  ⟨[10,10,11,13,13,13],0x1,0x0,3225⟩,
  ⟨[10,11,11,10,10,10],0x1,0x0,3252⟩,
  ⟨[10,12,12,12,12,12],0x1,0x0,3332⟩,
  ⟨[11,9,9,9,9,8],0x1,0x0,3185⟩,
  ⟨[11,10,9,9,9,8],0x1,0x0,3193⟩,
  ⟨[11,10,10,9,9,8],0x1,0x0,3197⟩,
  ⟨[11,10,10,9,9,9],0x1,0x0,3198⟩]
def gateData274 : Array RowGate := #[
  ⟨[11,10,10,10,9,8],0x1,0x0,3199⟩,
  ⟨[11,10,10,10,9,9],0x1,0x0,3200⟩,
  ⟨[11,11,9,9,9,9],0x1,0x0,3235⟩,
  ⟨[11,11,10,9,9,8],0x1,0x0,3237⟩,
  ⟨[11,11,10,9,9,9],0x1,0x0,3238⟩,
  ⟨[11,11,10,10,9,8],0x1,0x0,3239⟩,
  ⟨[11,11,11,9,9,8],0x1,0x0,3245⟩,
  ⟨[11,11,11,10,10,10],0x1,0x0,3252⟩,
  ⟨[11,11,11,11,11,15],0x1,0x0,3262⟩,
  ⟨[11,11,11,11,12,14],0x1,0x0,3263⟩,
  ⟨[11,11,11,11,13,13],0x1,0x0,3265⟩,
  ⟨[11,11,11,12,12,13],0x1,0x0,3269⟩,
  ⟨[11,11,12,12,12,12],0x1,0x0,3273⟩,
  ⟨[12,9,9,9,9,8],0x1,0x0,3185⟩,
  ⟨[12,10,9,9,9,8],0x1,0x0,3193⟩,
  ⟨[12,10,10,9,9,8],0x1,0x0,3197⟩]
def gateData275 : Array RowGate := #[
  ⟨[12,10,10,10,10,10],0x1,0x0,3204⟩,
  ⟨[13,9,9,9,9,8],0x1,0x0,3185⟩,
  ⟨[13,10,10,10,10,10],0x1,0x0,3204⟩,
  ⟨[13,12,12,12,11,10],0x1,0x0,3329⟩,
  ⟨[13,13,12,11,11,10],0x1,0x0,3381⟩,
  ⟨[13,13,12,12,10,10],0x1,0x0,3387⟩,
  ⟨[13,13,12,12,11,9],0x1,0x0,3389⟩,
  ⟨[13,13,12,12,12,8],0x1,0x0,3391⟩,
  ⟨[13,13,13,12,11,8],0x1,0x0,3410⟩,
  ⟨[13,13,13,13,9,9],0x1,0x0,3412⟩,
  ⟨[14,12,12,11,11,10],0x1,0x0,3320⟩,
  ⟨[14,12,12,12,10,10],0x1,0x0,3326⟩,
  ⟨[14,12,12,12,11,9],0x1,0x0,3328⟩,
  ⟨[14,12,12,12,12,8],0x1,0x0,3331⟩,
  ⟨[14,13,11,11,11,10],0x1,0x0,3364⟩,
  ⟨[14,13,12,11,10,10],0x1,0x0,3377⟩]
def gateData276 : Array RowGate := #[
  ⟨[14,13,12,11,11,9],0x1,0x0,3380⟩,
  ⟨[14,13,12,12,10,9],0x1,0x0,3386⟩,
  ⟨[14,13,12,12,11,8],0x1,0x0,3388⟩,
  ⟨[14,13,12,12,12,7],0x1,0x0,3390⟩,
  ⟨[14,13,13,10,10,10],0x1,0x0,3398⟩,
  ⟨[14,13,13,11,10,9],0x1,0x0,3403⟩,
  ⟨[14,13,13,11,11,8],0x1,0x0,3405⟩,
  ⟨[14,13,13,12,9,9],0x1,0x0,3407⟩,
  ⟨[14,13,13,12,10,8],0x1,0x0,3409⟩,
  ⟨[14,13,13,13,9,8],0x1,0x0,3411⟩,
  ⟨[14,14,11,11,10,10],0x1,0x0,3433⟩,
  ⟨[14,14,11,11,11,9],0x1,0x0,3434⟩,
  ⟨[14,14,12,10,10,10],0x1,0x0,3441⟩,
  ⟨[14,14,12,11,10,9],0x1,0x0,3444⟩,
  ⟨[14,14,12,11,11,8],0x1,0x0,3445⟩,
  ⟨[14,14,12,12,9,9],0x1,0x0,3447⟩]
def gateData277 : Array RowGate := #[
  ⟨[14,14,12,12,10,8],0x1,0x0,3448⟩,
  ⟨[14,14,13,10,10,9],0x1,0x0,3454⟩,
  ⟨[14,14,13,11,9,9],0x1,0x0,3456⟩,
  ⟨[14,14,13,11,10,8],0x1,0x0,3457⟩,
  ⟨[14,14,13,11,11,7],0x1,0x0,3458⟩,
  ⟨[14,14,13,12,9,8],0x1,0x0,3459⟩,
  ⟨[14,14,13,12,10,7],0x1,0x0,3460⟩,
  ⟨[14,14,14,10,9,9],0x1,0x0,3464⟩,
  ⟨[14,14,14,10,10,8],0x1,0x0,3465⟩,
  ⟨[14,14,14,11,9,8],0x1,0x0,3466⟩,
  ⟨[15,12,11,11,11,10],0x1,0x0,3303⟩,
  ⟨[15,12,12,11,10,10],0x1,0x0,3316⟩,
  ⟨[15,12,12,11,11,9],0x1,0x0,3319⟩,
  ⟨[15,12,12,12,10,9],0x1,0x0,3325⟩,
  ⟨[15,12,12,12,11,8],0x1,0x0,3327⟩,
  ⟨[15,12,12,12,12,7],0x1,0x0,3330⟩]
def gateData278 : Array RowGate := #[
  ⟨[15,13,11,11,10,10],0x1,0x0,3361⟩,
  ⟨[15,13,11,11,11,9],0x1,0x0,3363⟩,
  ⟨[15,13,12,10,10,10],0x1,0x0,3372⟩,
  ⟨[15,13,12,11,10,9],0x1,0x0,3376⟩,
  ⟨[15,13,12,11,11,8],0x1,0x0,3379⟩,
  ⟨[15,13,12,12,9,9],0x1,0x0,3383⟩,
  ⟨[15,13,12,12,10,8],0x1,0x0,3385⟩,
  ⟨[15,13,13,10,10,9],0x1,0x0,3397⟩,
  ⟨[15,13,13,11,9,9],0x1,0x0,3400⟩,
  ⟨[15,13,13,11,10,8],0x1,0x0,3402⟩,
  ⟨[15,13,13,11,11,7],0x1,0x0,3404⟩,
  ⟨[15,13,13,12,9,8],0x1,0x0,3406⟩,
  ⟨[15,13,13,12,10,7],0x1,0x0,3408⟩,
  ⟨[15,14,11,10,10,10],0x1,0x0,3429⟩,
  ⟨[15,14,12,11,9,9],0x1,0x0,3443⟩,
  ⟨[15,14,12,12,9,8],0x1,0x0,3446⟩]
def gateData279 : Array RowGate := #[
  ⟨[15,14,13,10,9,9],0x1,0x0,3452⟩,
  ⟨[15,14,13,10,10,8],0x1,0x0,3453⟩,
  ⟨[15,14,13,11,9,8],0x1,0x0,3455⟩,
  ⟨[15,14,14,9,9,9],0x1,0x0,3462⟩,
  ⟨[15,14,14,10,9,8],0x1,0x0,3463⟩,
  ⟨[15,15,10,10,10,10],0x1,0x0,3477⟩,
  ⟨[15,15,11,11,9,9],0x1,0x0,3485⟩,
  ⟨[15,15,11,11,10,8],0x1,0x0,3486⟩,
  ⟨[15,15,12,10,9,9],0x1,0x0,3490⟩,
  ⟨[15,15,12,10,10,8],0x1,0x0,3492⟩,
  ⟨[15,15,12,11,9,8],0x1,0x0,3493⟩,
  ⟨[15,15,13,9,9,9],0x1,0x0,3495⟩,
  ⟨[15,15,13,10,9,8],0x1,0x0,3496⟩,
  ⟨[15,15,14,9,9,8],0x1,0x0,3497⟩,
  ⟨[16,11,11,11,11,10],0x1,0x0,3261⟩,
  ⟨[16,12,11,11,10,10],0x1,0x0,3300⟩]
def gateData280 : Array RowGate := #[
  ⟨[16,12,11,11,11,9],0x1,0x0,3302⟩,
  ⟨[16,12,12,10,10,10],0x1,0x0,3311⟩,
  ⟨[16,12,12,11,10,9],0x1,0x0,3315⟩,
  ⟨[16,12,12,11,11,8],0x1,0x0,3318⟩,
  ⟨[16,12,12,12,9,9],0x1,0x0,3322⟩,
  ⟨[16,12,12,12,10,8],0x1,0x0,3324⟩,
  ⟨[16,13,11,10,10,10],0x1,0x0,3356⟩,
  ⟨[16,13,11,11,10,9],0x1,0x0,3360⟩,
  ⟨[16,13,11,11,11,8],0x1,0x0,3362⟩,
  ⟨[16,13,12,10,10,9],0x1,0x0,3371⟩,
  ⟨[16,13,12,11,9,9],0x1,0x0,3374⟩,
  ⟨[16,13,12,11,10,8],0x1,0x0,3375⟩,
  ⟨[16,13,12,11,11,7],0x1,0x0,3378⟩,
  ⟨[16,13,12,12,9,8],0x1,0x0,3382⟩,
  ⟨[16,13,12,12,10,7],0x1,0x0,3384⟩,
  ⟨[16,13,13,10,9,9],0x1,0x0,3395⟩]
def gateData281 : Array RowGate := #[
  ⟨[16,13,13,10,10,8],0x1,0x0,3396⟩,
  ⟨[16,13,13,11,9,8],0x1,0x0,3399⟩,
  ⟨[16,13,13,11,10,7],0x1,0x0,3401⟩,
  ⟨[16,14,10,10,10,10],0x1,0x0,3422⟩,
  ⟨[16,14,11,11,9,9],0x1,0x0,3431⟩,
  ⟨[16,14,11,11,10,8],0x1,0x0,3432⟩,
  ⟨[16,14,12,10,9,9],0x1,0x0,3438⟩,
  ⟨[16,14,12,10,10,8],0x1,0x0,3440⟩,
  ⟨[16,14,12,11,9,8],0x1,0x0,3442⟩,
  ⟨[16,14,13,9,9,9],0x1,0x0,3450⟩,
  ⟨[16,14,13,10,9,8],0x1,0x0,3451⟩,
  ⟨[16,14,14,9,9,8],0x1,0x0,3461⟩,
  ⟨[16,15,10,10,10,9],0x1,0x0,3476⟩,
  ⟨[16,15,11,10,9,9],0x1,0x0,3481⟩,
  ⟨[16,15,11,10,10,8],0x1,0x0,3483⟩,
  ⟨[16,15,11,11,9,8],0x1,0x0,3484⟩]
def gateData282 : Array RowGate := #[
  ⟨[16,15,12,9,9,9],0x1,0x0,3488⟩,
  ⟨[16,15,12,10,9,8],0x1,0x0,3489⟩,
  ⟨[16,15,12,10,10,7],0x1,0x0,3491⟩,
  ⟨[16,15,13,9,9,8],0x1,0x0,3494⟩,
  ⟨[16,16,10,10,9,9],0x1,0x0,3509⟩,
  ⟨[16,16,10,10,10,8],0x1,0x0,3511⟩,
  ⟨[16,16,11,9,9,9],0x1,0x0,3513⟩,
  ⟨[16,16,11,10,9,8],0x1,0x0,3514⟩,
  ⟨[16,16,11,10,10,7],0x1,0x0,3515⟩,
  ⟨[16,16,12,9,9,8],0x1,0x0,3516⟩,
  ⟨[17,11,11,11,10,10],0x1,0x0,3257⟩,
  ⟨[17,11,11,11,11,9],0x1,0x0,3260⟩,
  ⟨[17,12,11,10,10,10],0x1,0x0,3295⟩,
  ⟨[17,12,11,11,10,9],0x1,0x0,3299⟩,
  ⟨[17,12,11,11,11,8],0x1,0x0,3301⟩,
  ⟨[17,12,12,10,10,9],0x1,0x0,3310⟩]
def gateData283 : Array RowGate := #[
  ⟨[17,12,12,11,9,9],0x1,0x0,3313⟩,
  ⟨[17,12,12,11,10,8],0x1,0x0,3314⟩,
  ⟨[17,12,12,11,11,7],0x1,0x0,3317⟩,
  ⟨[17,12,12,12,9,8],0x1,0x0,3321⟩,
  ⟨[17,12,12,12,10,7],0x1,0x0,3323⟩,
  ⟨[17,13,10,10,10,10],0x1,0x0,3349⟩,
  ⟨[17,13,11,11,9,9],0x1,0x0,3358⟩,
  ⟨[17,13,11,11,10,8],0x1,0x0,3359⟩,
  ⟨[17,13,12,10,9,9],0x1,0x0,3368⟩,
  ⟨[17,13,12,10,10,8],0x1,0x0,3370⟩,
  ⟨[17,13,12,11,9,8],0x1,0x0,3373⟩,
  ⟨[17,13,13,9,9,9],0x1,0x0,3393⟩,
  ⟨[17,13,13,10,9,8],0x1,0x0,3394⟩,
  ⟨[17,14,10,10,10,9],0x1,0x0,3421⟩,
  ⟨[17,14,11,10,9,9],0x1,0x0,3426⟩,
  ⟨[17,14,11,10,10,8],0x1,0x0,3428⟩]
def gateData284 : Array RowGate := #[
  ⟨[17,14,11,11,9,8],0x1,0x0,3430⟩,
  ⟨[17,14,12,9,9,9],0x1,0x0,3436⟩,
  ⟨[17,14,12,10,9,8],0x1,0x0,3437⟩,
  ⟨[17,14,12,10,10,7],0x1,0x0,3439⟩,
  ⟨[17,14,13,9,9,8],0x1,0x0,3449⟩,
  ⟨[17,15,10,10,9,9],0x1,0x0,3473⟩,
  ⟨[17,15,10,10,10,8],0x1,0x0,3475⟩,
  ⟨[17,15,11,9,9,9],0x1,0x0,3479⟩,
  ⟨[17,15,11,10,9,8],0x1,0x0,3480⟩,
  ⟨[17,15,11,10,10,7],0x1,0x0,3482⟩,
  ⟨[17,15,12,9,9,8],0x1,0x0,3487⟩,
  ⟨[17,16,10,9,9,9],0x1,0x0,3507⟩,
  ⟨[17,16,10,10,9,8],0x1,0x0,3508⟩,
  ⟨[17,16,10,10,10,7],0x1,0x0,3510⟩,
  ⟨[17,16,11,9,9,8],0x1,0x0,3512⟩,
  ⟨[17,17,9,9,9,9],0x1,0x0,3540⟩]
def gateData285 : Array RowGate := #[
  ⟨[17,17,10,9,9,8],0x1,0x0,3541⟩,
  ⟨[18,11,11,10,10,10],0x1,0x0,3252⟩,
  ⟨[18,11,11,11,10,9],0x1,0x0,3256⟩,
  ⟨[18,11,11,11,11,8],0x1,0x0,3259⟩,
  ⟨[18,12,10,10,10,10],0x1,0x0,3288⟩,
  ⟨[18,12,11,11,9,9],0x1,0x0,3297⟩,
  ⟨[18,12,11,11,10,8],0x1,0x0,3298⟩,
  ⟨[18,12,12,10,9,9],0x1,0x0,3307⟩,
  ⟨[18,12,12,10,10,8],0x1,0x0,3309⟩,
  ⟨[18,12,12,11,9,8],0x1,0x0,3312⟩,
  ⟨[18,13,10,10,10,9],0x1,0x0,3348⟩,
  ⟨[18,13,11,10,9,9],0x1,0x0,3353⟩,
  ⟨[18,13,11,10,10,8],0x1,0x0,3355⟩,
  ⟨[18,13,11,11,9,8],0x1,0x0,3357⟩,
  ⟨[18,13,12,9,9,9],0x1,0x0,3366⟩,
  ⟨[18,13,12,10,9,8],0x1,0x0,3367⟩]
def gateData286 : Array RowGate := #[
  ⟨[18,13,12,10,10,7],0x1,0x0,3369⟩,
  ⟨[18,13,13,9,9,8],0x1,0x0,3392⟩,
  ⟨[18,14,10,10,9,9],0x1,0x0,3418⟩,
  ⟨[18,14,10,10,10,8],0x1,0x0,3420⟩,
  ⟨[18,14,11,9,9,9],0x1,0x0,3424⟩,
  ⟨[18,14,11,10,9,8],0x1,0x0,3425⟩,
  ⟨[18,14,11,10,10,7],0x1,0x0,3427⟩,
  ⟨[18,14,12,9,9,8],0x1,0x0,3435⟩,
  ⟨[18,15,10,9,9,9],0x1,0x0,3471⟩,
  ⟨[18,15,10,10,9,8],0x1,0x0,3472⟩,
  ⟨[18,15,10,10,10,7],0x1,0x0,3474⟩,
  ⟨[18,15,11,9,9,8],0x1,0x0,3478⟩,
  ⟨[18,16,9,9,9,9],0x1,0x0,3505⟩,
  ⟨[18,16,10,9,9,8],0x1,0x0,3506⟩,
  ⟨[18,17,9,9,9,8],0x1,0x0,3539⟩,
  ⟨[19,11,10,10,10,10],0x1,0x0,3244⟩]
def gateData287 : Array RowGate := #[
  ⟨[19,11,11,10,10,9],0x1,0x0,3251⟩,
  ⟨[19,11,11,11,9,9],0x1,0x0,3254⟩,
  ⟨[19,11,11,11,10,8],0x1,0x0,3255⟩,
  ⟨[19,11,11,11,11,7],0x1,0x0,3258⟩,
  ⟨[19,12,10,10,10,9],0x1,0x0,3287⟩,
  ⟨[19,12,11,10,9,9],0x1,0x0,3292⟩,
  ⟨[19,12,11,10,10,8],0x1,0x0,3294⟩,
  ⟨[19,12,11,11,9,8],0x1,0x0,3296⟩,
  ⟨[19,12,12,9,9,9],0x1,0x0,3305⟩,
  ⟨[19,12,12,10,9,8],0x1,0x0,3306⟩,
  ⟨[19,12,12,10,10,7],0x1,0x0,3308⟩,
  ⟨[19,13,10,10,9,9],0x1,0x0,3345⟩,
  ⟨[19,13,10,10,10,8],0x1,0x0,3347⟩,
  ⟨[19,13,11,9,9,9],0x1,0x0,3351⟩,
  ⟨[19,13,11,10,9,8],0x1,0x0,3352⟩,
  ⟨[19,13,11,10,10,7],0x1,0x0,3354⟩]
def gateData288 : Array RowGate := #[
  ⟨[19,13,12,9,9,8],0x1,0x0,3365⟩,
  ⟨[19,14,10,9,9,9],0x1,0x0,3416⟩,
  ⟨[19,14,10,10,9,8],0x1,0x0,3417⟩,
  ⟨[19,14,10,10,10,7],0x1,0x0,3419⟩,
  ⟨[19,14,11,9,9,8],0x1,0x0,3423⟩,
  ⟨[19,15,9,9,9,9],0x1,0x0,3469⟩,
  ⟨[19,15,10,9,9,8],0x1,0x0,3470⟩,
  ⟨[19,16,9,9,9,8],0x1,0x0,3504⟩,
  ⟨[20,10,10,10,10,10],0x1,0x0,3204⟩,
  ⟨[20,11,10,10,10,9],0x1,0x0,3243⟩,
  ⟨[20,11,11,10,9,9],0x1,0x0,3248⟩,
  ⟨[20,11,11,10,10,8],0x1,0x0,3250⟩,
  ⟨[20,11,11,11,9,8],0x1,0x0,3253⟩,
  ⟨[20,12,10,10,9,9],0x1,0x0,3284⟩,
  ⟨[20,12,10,10,10,8],0x1,0x0,3286⟩,
  ⟨[20,12,11,9,9,9],0x1,0x0,3290⟩]
def gateData289 : Array RowGate := #[
  ⟨[20,12,11,10,9,8],0x1,0x0,3291⟩,
  ⟨[20,12,11,10,10,7],0x1,0x0,3293⟩,
  ⟨[20,12,12,9,9,8],0x1,0x0,3304⟩,
  ⟨[20,13,10,9,9,9],0x1,0x0,3343⟩,
  ⟨[20,13,10,10,9,8],0x1,0x0,3344⟩,
  ⟨[20,13,10,10,10,7],0x1,0x0,3346⟩,
  ⟨[20,13,11,9,9,8],0x1,0x0,3350⟩,
  ⟨[20,14,9,9,9,9],0x1,0x0,3414⟩,
  ⟨[20,14,10,9,9,8],0x1,0x0,3415⟩,
  ⟨[20,15,9,9,9,8],0x1,0x0,3468⟩,
  ⟨[21,10,10,10,10,9],0x1,0x0,3203⟩,
  ⟨[21,11,10,10,9,9],0x1,0x0,3240⟩,
  ⟨[21,11,10,10,10,8],0x1,0x0,3242⟩,
  ⟨[21,11,11,9,9,9],0x1,0x0,3246⟩,
  ⟨[21,11,11,10,9,8],0x1,0x0,3247⟩,
  ⟨[21,11,11,10,10,7],0x1,0x0,3249⟩]
def gateData290 : Array RowGate := #[
  ⟨[21,12,10,9,9,9],0x1,0x0,3282⟩,
  ⟨[21,12,10,10,9,8],0x1,0x0,3283⟩,
  ⟨[21,12,10,10,10,7],0x1,0x0,3285⟩,
  ⟨[21,12,11,9,9,8],0x1,0x0,3289⟩,
  ⟨[21,13,9,9,9,9],0x1,0x0,3341⟩,
  ⟨[21,13,10,9,9,8],0x1,0x0,3342⟩,
  ⟨[21,14,9,9,9,8],0x1,0x0,3413⟩,
  ⟨[22,10,10,10,9,9],0x1,0x0,3200⟩,
  ⟨[22,10,10,10,10,8],0x1,0x0,3202⟩,
  ⟨[22,11,10,9,9,9],0x1,0x0,3238⟩,
  ⟨[22,11,10,10,9,8],0x1,0x0,3239⟩,
  ⟨[22,11,10,10,10,7],0x1,0x0,3241⟩,
  ⟨[22,11,11,9,9,8],0x1,0x0,3245⟩,
  ⟨[22,12,9,9,9,9],0x1,0x0,3280⟩,
  ⟨[22,12,10,9,9,8],0x1,0x0,3281⟩,
  ⟨[22,13,9,9,9,8],0x1,0x0,3340⟩]
def gateData291 : Array RowGate := #[
  ⟨[23,10,10,9,9,9],0x1,0x0,3198⟩,
  ⟨[23,10,10,10,9,8],0x1,0x0,3199⟩,
  ⟨[23,10,10,10,10,7],0x1,0x0,3201⟩,
  ⟨[23,11,9,9,9,9],0x1,0x0,3235⟩,
  ⟨[23,11,10,9,9,8],0x1,0x0,3237⟩,
  ⟨[23,12,9,9,9,8],0x1,0x0,3279⟩,
  ⟨[24,10,9,9,9,9],0x1,0x0,3194⟩,
  ⟨[24,10,10,9,9,8],0x1,0x0,3197⟩,
  ⟨[24,11,9,9,9,8],0x1,0x0,3234⟩,
  ⟨[25,9,9,9,9,9],0x1,0x0,3186⟩,
  ⟨[25,10,9,9,9,8],0x1,0x0,3193⟩,
  ⟨[26,9,9,9,9,8],0x1,0x0,3185⟩,
  ⟨[7,10,10,10,11,10,12],0x1,0x0,4375⟩,
  ⟨[7,11,11,11,10,10,10],0x1,0x0,4391⟩,
  ⟨[7,13,10,10,10,10,10],0x1,0x0,4402⟩,
  ⟨[8,9,9,12,11,9,12],0x1,0x0,4355⟩]
def gateData292 : Array RowGate := #[
  ⟨[8,9,11,9,9,13,11],0x1,0x0,4365⟩,
  ⟨[8,10,11,11,10,10,10],0x1,0x0,4378⟩,
  ⟨[8,12,10,10,10,10,10],0x1,0x0,4400⟩,
  ⟨[9,9,9,9,9,9,16],0x1,0x0,4350⟩,
  ⟨[9,9,9,9,11,9,14],0x1,0x0,4351⟩,
  ⟨[9,9,9,9,13,9,12],0x1,0x0,4352⟩,
  ⟨[9,9,9,10,10,9,14],0x1,0x0,4353⟩,
  ⟨[9,9,9,10,11,9,13],0x1,0x0,4354⟩,
  ⟨[9,9,10,9,9,9,15],0x1,0x0,4356⟩,
  ⟨[9,9,10,9,12,9,12],0x1,0x0,4357⟩,
  ⟨[9,10,10,11,10,10,10],0x1,0x0,4376⟩,
  ⟨[10,10,10,10,10,10,10],0x1,0x0,4374⟩,
  ⟨[11,11,10,10,10,9,9],0x1,0x0,4385⟩,
  ⟨[11,11,11,10,9,9,9],0x1,0x0,4388⟩,
  ⟨[11,11,11,10,10,9,8],0x1,0x0,4389⟩,
  ⟨[11,11,11,11,9,9,8],0x1,0x0,4390⟩]
def gateData293 : Array RowGate := #[
  ⟨[12,10,10,10,10,9,9],0x1,0x0,4373⟩,
  ⟨[12,11,10,10,9,9,9],0x1,0x0,4383⟩,
  ⟨[12,11,10,10,10,9,8],0x1,0x0,4384⟩,
  ⟨[12,11,11,9,9,9,9],0x1,0x0,4386⟩,
  ⟨[12,11,11,10,9,9,8],0x1,0x0,4387⟩,
  ⟨[12,12,10,10,9,9,8],0x1,0x0,4399⟩,
  ⟨[13,10,10,10,9,9,9],0x1,0x0,4371⟩,
  ⟨[13,10,10,10,10,9,8],0x1,0x0,4372⟩,
  ⟨[13,11,10,10,9,9,8],0x1,0x0,4382⟩,
  ⟨[13,12,10,9,9,9,8],0x1,0x0,4398⟩,
  ⟨[13,13,9,9,9,9,8],0x1,0x0,4401⟩,
  ⟨[14,10,10,10,9,9,8],0x1,0x0,4370⟩,
  ⟨[14,11,10,9,9,9,8],0x1,0x0,4381⟩,
  ⟨[14,12,9,9,9,9,8],0x1,0x0,4397⟩,
  ⟨[15,10,10,9,9,9,8],0x1,0x0,4369⟩,
  ⟨[15,11,9,9,9,9,8],0x1,0x0,4380⟩]
def gateData294 : Array RowGate := #[
  ⟨[16,10,9,9,9,9,8],0x1,0x0,4368⟩,
  ⟨[17,9,9,9,9,9,8],0x1,0x0,4349⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168,gateData169,gateData170,gateData171,gateData172,gateData173,gateData174,gateData175,gateData176,gateData177,gateData178,gateData179,gateData180,gateData181,gateData182,gateData183,gateData184,gateData185,gateData186,gateData187,gateData188,gateData189,gateData190,gateData191,gateData192,gateData193,gateData194,gateData195,gateData196,gateData197,gateData198,gateData199,gateData200,gateData201,gateData202,gateData203,gateData204,gateData205,gateData206,gateData207,gateData208,gateData209,gateData210,gateData211,gateData212,gateData213,gateData214,gateData215,gateData216,gateData217,gateData218,gateData219,gateData220,gateData221,gateData222,gateData223,gateData224,gateData225,gateData226,gateData227,gateData228,gateData229,gateData230,gateData231,gateData232,gateData233,gateData234,gateData235,gateData236,gateData237,gateData238,gateData239,gateData240,gateData241,gateData242,gateData243,gateData244,gateData245,gateData246,gateData247,gateData248,gateData249,gateData250,gateData251,gateData252,gateData253,gateData254,gateData255,gateData256,gateData257,gateData258,gateData259,gateData260,gateData261,gateData262,gateData263,gateData264,gateData265,gateData266,gateData267,gateData268,gateData269,gateData270,gateData271,gateData272,gateData273,gateData274,gateData275,gateData276,gateData277,gateData278,gateData279,gateData280,gateData281,gateData282,gateData283,gateData284,gateData285,gateData286,gateData287,gateData288,gateData289,gateData290,gateData291,gateData292,gateData293,gateData294]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 4706
def origins : ℕ → List ℕ
  | 2 => [382]
  | 3 => [1445,1434,1422,1410,1397,1384,1370,1356,1341,1326,381]
  | 4 => [2893,2846,2794,2736,2675,2617,2565,1489,2786,2728,2667,2609,2557,1481,2659,2601,2549,2507,1473,2540,2498,1464,2459,1455,1444,1433,1421,1409,1396,1383,1369,1355,1340,1325,1310,380]
  | 5 => [4023,3953,3876,3798,3725,3115,3864,3782,3707,3653,3097,3170,3171,3076,3172,3051,3022,2989,2952,2910,2863,2811,2753,2692,1506,3173,3174,3175,3071,3176,3177,3046,3017,2984,2947,2905,2858,2806,2748,2687,2629,1501,3568,3011,2978,2941,2899,2852,2800,2742,2681,2623,1495,2935,2892,2845,2793,2735,2674,2616,2564,1488,2838,2785,2727,2666,2608,2556,1480,2720,2658,2600,2548,2506,1472,2592,2539,2497,1463,2489,2458,1454,1443,1432,1420,1408,1395,1382,1368,1354,1339,1324,1309,379]
  | 6 => [4313,4314,4316,4246,4317,4221,4192,4155,4110,4055,3989,3914,3836,3153,4315,4185,4146,4101,4046,3980,3905,3827,3144,4092,4035,3969,3894,3816,3743,3133,3957,3880,3802,3729,3119,3786,3711,3657,3101,3638,3080,3055,3026,2993,2956,2914,2867,2815,2757,2696,1510,4137,4088,4031,3965,3890,3812,3739,3129,4022,3952,3875,3797,3724,3114,3863,3781,3706,3652,3096,3692,3634,3075,3587,3050,3021,2988,2951,2909,2862,2810,2752,2691,1505,3941,3859,3777,3702,3648,3092,3767,3688,3630,3070,3617,3583,3045,3016,2983,2946,2904,2857,2805,2747,2686,2628,1500,3178,3179,3180,3040,3567,3010,2977,2940,2898,2851,2799,2741,2680,2622,1494,3538,2972,2934,2891,2844,2792,2734,2673,2615,2563,1487,2885,2837,2784,2726,2665,2607,2555,1479,2778,2719,2657,2599,2547,2505,1471,2650,2591,2538,2496,1462,2531,2488,2457,1453,2449,1442,1431,1419,1407,1394,1381,1367,1353,1338,1323,1308,1295,378]
  | 7 => [4670,4668,4658,4669,4651,4642,4629,4611,4586,4557,4308,4639,4625,4607,4582,4553,4520,4304,4602,4576,4547,4514,4298,4318,4319,4320,4289,4332,4276,4259,4236,4207,4170,4125,4070,4004,3168,4325,4321,4322,4323,4324,4295,4329,4326,4327,4328,4286,4498,4330,4273,4333,4256,4233,4204,4167,4122,4067,4001,3926,3165,4532,4494,4334,4269,4460,4438,4252,4229,4200,4163,4118,4063,3997,3922,3161,4331,4223,4194,4157,4112,4057,3991,3916,3838,3155,4148,4103,4048,3982,3907,3829,3146,4037,3971,3896,3818,3745,3135,3882,3804,3731,3121,3713,3659,3103,3082,3057,3028,2995,2958,2916,2869,2817,2759,1512,4595,4335,4336,4337,4338,4282,4530,4492,4339,4267,4458,4436,4250,4227,4198,4161,4116,4061,3995,3920,3159,4340,4341,4343,4245,4344,4220,4191,4154,4109,4054,3988,3913,3835,3152,4342,4184,4145,4100,4045,3979,3904,3826,3143,4091,4034,3968,3893,3815,3742,3132,3956,3879,3801,3728,3118,3785,3710,3656,3100,3637,3079,3054,3025,2992,2955,2913,2866,2814,2756,2695,1509,4447,4419,4214,4345,4181,4142,4097,4042,3976,3901,3823,3140,4136,4087,4030,3964,3889,3811,3738,3128,4021,3951,3874,3796,3723,3113,3862,3780,3705,3651,3095,3691,3633,3074,3586,3049,3020,2987,2950,2908,2861,2809,2751,2690,1504,4080,4018,3948,3871,3793,3720,3110,3940,3858,3776,3701,3647,3091,3766,3687,3629,3069,3616,3582,3044,3015,2982,2945,2903,2856,2804,2746,2685,2627,1499,3849,3762,3683,3625,3065,3181,3182,3183,3039,3566,3009,2976,2939,2897,2850,2798,2740,2679,2621,1493,3602,3562,3005,3184,2971,2933,2890,2843,2791,2733,2672,2614,2562,1486,2928,2884,2836,2783,2725,2664,2606,2554,1478,2831,2777,2718,2656,2598,2546,2504,1470,2712,2649,2590,2537,2495,1461,2584,2530,2487,2456,1452,2480,2448,1441,2421,1430,1418,1406,1393,1380,1366,1352,1337,1322,1307,1294,377]
  | 8 => [4705,4704,4703,4701,4698,4667,4702,4700,4697,4666,4672,4671,4664,4661,4655,4646,4633,4615,4590,4312,4699,4696,4693,4663,4692,4660,4654,4645,4632,4614,4589,4560,4311,4687,4652,4643,4630,4612,4587,4558,4309,4626,4608,4583,4554,4521,4305,4577,4548,4515,4299,4507,4477,4290,4277,4260,4237,4208,4171,4126,4071,4005,3169,4695,4690,4657,4686,4650,4641,4628,4610,4585,4556,4307,4638,4624,4606,4581,4552,4519,4303,4601,4575,4546,4513,4297,4540,4506,4476,4288,4468,4275,4258,4235,4206,4169,4124,4069,4003,3167,4620,4599,4573,4544,4511,4294,4569,4538,4504,4474,4285,4497,4466,4272,4441,4255,4232,4203,4166,4121,4066,4000,3925,3164,4531,4493,4463,4268,4459,4437,4251,4228,4199,4162,4117,4062,3996,3921,3160,4425,4222,4193,4156,4111,4056,3990,3915,3837,3154,4147,4102,4047,3981,3906,3828,3145,4036,3970,3895,3817,3744,3134,3881,3803,3730,3120,3712,3658,3102,3081,3056,3027,2994,2957,2915,2868,2816,2758,1511,4674,4673,4648,4636,4622,4604,4579,4550,4517,4301,4619,4598,4572,4543,4510,4293,4568,4537,4503,4473,4284,4496,4465,4271,4440,4254,4231,4202,4165,4120,4065,3999,3924,3163,4594,4566,4535,4501,4471,4281,4529,4491,4346,4266,4457,4435,4249,4226,4197,4160,4115,4060,3994,3919,3158,4485,4454,4432,4244,4424,4219,4190,4153,4108,4053,3987,3912,3834,3151,4347,4183,4144,4099,4044,3978,3903,3825,3142,4090,4033,3967,3892,3814,3741,3131,3955,3878,3800,3727,3117,3784,3709,3655,3099,3636,3078,3053,3024,2991,2954,2912,2865,2813,2755,2694,1508,4563,4526,4488,4348,4263,4483,4452,4430,4242,4422,4217,4188,4151,4106,4051,3985,3910,3832,3149,4446,4418,4213,4408,4180,4141,4096,4041,3975,3900,3822,3139,4135,4086,4029,3963,3888,3810,3737,3127,4020,3950,3873,3795,3722,3112,3861,3779,3704,3650,3094,3690,3632,3073,3585,3048,3019,2986,2949,2907,2860,2808,2750,2689,1503,4413,4407,4176,4133,4084,4027,3961,3886,3808,3735,3125,4079,4017,3947,3870,3792,3719,3109,3939,3857,3775,3700,3646,3090,3765,3686,3628,3068,3615,3581,3043,3014,2981,2944,2902,2855,2803,2745,2684,2626,1498,4011,3936,3854,3772,3697,3643,3087,3848,3761,3682,3624,3064,3675,3612,3578,3038,3565,3008,2975,2938,2896,2849,2797,2739,2678,2620,1492,3754,3672,3609,3575,3035,3601,3561,3004,3537,2970,2932,2889,2842,2790,2732,2671,2613,2561,1485,3552,3533,2966,2927,2883,2835,2782,2724,2663,2605,2553,1477,2879,2830,2776,2717,2655,2597,2545,2503,1469,2771,2711,2648,2589,2536,2494,1460,2643,2583,2529,2486,2455,1451,2523,2479,2447,1440,2441,2420,1429,1417,1405,1392,1379,1365,1351,1336,1321,1306,1293,1281,376]
  | 9 => [4675,4680,4676,4677,4665,4678,4679,4681,4662,4691,4659,4653,4644,4631,4613,4588,4559,4310,4694,4689,4656,4685,4649,4640,4627,4609,4584,4555,4306,4637,4623,4605,4580,4551,4518,4302,4600,4574,4545,4512,4296,4539,4505,4475,4287,4467,4274,4257,4234,4205,4168,4123,4068,4002,3166,4688,4684,4647,4635,4621,4603,4578,4549,4516,4300,4618,4597,4571,4542,4509,4292,4567,4536,4502,4472,4283,4495,4464,4270,4439,4253,4230,4201,4164,4119,4064,3998,3923,3162,4593,4565,4534,4500,4470,4280,4528,4490,4462,4265,4456,4434,4248,4225,4196,4159,4114,4059,3993,3918,3157,4484,4453,4431,4243,4423,4218,4189,4152,4107,4052,3986,3911,3833,3150,4409,4182,4143,4098,4043,3977,3902,3824,3141,4089,4032,3966,3891,3813,3740,3130,3954,3877,3799,3726,3116,3783,3708,3654,3098,3635,3077,3052,3023,2990,2953,2911,2864,2812,2754,2693,1507,4682,4634,4617,4596,4570,4541,4508,4291,4592,4358,4359,4360,4361,4279,4527,4489,4362,4264,4455,4433,4247,4224,4195,4158,4113,4058,3992,3917,3156,4562,4525,4487,4363,4262,4482,4451,4429,4241,4421,4216,4187,4150,4105,4050,3984,3909,3831,3148,4445,4417,4212,4364,4179,4140,4095,4040,3974,3899,3821,3138,4134,4085,4028,3962,3887,3809,3736,3126,4019,3949,3872,3794,3721,3111,3860,3778,3703,3649,3093,3689,3631,3072,3584,3047,3018,2985,2948,2906,2859,2807,2749,2688,1502,4523,4480,4449,4427,4239,4444,4416,4211,4366,4178,4139,4094,4039,3973,3898,3820,3137,4412,4406,4175,4132,4083,4026,3960,3885,3807,3734,3124,4078,4016,3946,3869,3791,3718,3108,3938,3856,3774,3699,3645,3089,3764,3685,3627,3067,3614,3580,3042,3013,2980,2943,2901,2854,2802,2744,2683,2625,1497,4367,4129,4076,4014,3944,3867,3789,3716,3106,4010,3935,3853,3771,3696,3642,3086,3847,3760,3681,3623,3063,3674,3611,3577,3037,3564,3007,2974,2937,2895,2848,2796,2738,2677,2619,1491,3931,3845,3758,3679,3621,3061,3753,3671,3608,3574,3034,3600,3560,3003,3536,2969,2931,2888,2841,2789,2731,2670,2612,2560,1484,3665,3597,3557,3000,3551,3532,2965,2926,2882,2834,2781,2723,2662,2604,2552,1476,3525,2923,2878,2829,2775,2716,2654,2596,2544,2502,1468,2825,2770,2710,2647,2588,2535,2493,1459,2706,2642,2582,2528,2485,2454,1450,2577,2522,2478,2446,1439,2473,2440,2419,1428,2413,1416,1404,1391,1378,1364,1350,1335,1320,1305,1292,1280,375]
  | 10 => [4683,4616,4591,4564,4533,4499,4469,4278,4561,4524,4486,4461,4261,4481,4450,4428,4240,4420,4215,4186,4149,4104,4049,3983,3908,3830,3147,4522,4479,4448,4426,4238,4443,4415,4210,4377,4177,4138,4093,4038,3972,3897,3819,3136,4411,4405,4174,4131,4082,4025,3959,3884,3806,3733,3123,4077,4015,3945,3868,3790,3717,3107,3937,3855,3773,3698,3644,3088,3763,3684,3626,3066,3613,3579,3041,3012,2979,2942,2900,2853,2801,2743,2682,2624,1496,4478,4442,4414,4209,4410,4404,4173,4130,4081,4024,3958,3883,3805,3732,3122,4403,4128,4075,4013,3943,3866,3788,3715,3105,4009,3934,3852,3770,3695,3641,3085,3846,3759,3680,3622,3062,3673,3610,3576,3036,3563,3006,2973,2936,2894,2847,2795,2737,2676,2618,1490,4379,4073,4008,3933,3851,3769,3694,3640,3084,3930,3844,3757,3678,3620,3060,3752,3670,3607,3573,3033,3599,3559,3002,3535,2968,2930,2887,2840,2788,2730,2669,2611,2559,1483,3841,3750,3668,3605,3571,3031,3664,3596,3556,2999,3550,3531,2964,2925,2881,2833,2780,2722,2661,2603,2551,1475,3592,3548,3529,2962,3524,2922,2877,2828,2774,2715,2653,2595,2543,2501,1467,3503,2874,2824,2769,2709,2646,2587,2534,2492,1458,2766,2705,2641,2581,2527,2484,2453,1449,2637,2576,2521,2477,2445,1438,2517,2472,2439,2418,1427,2434,2412,1415,2389,1403,1390,1377,1363,1349,1334,1319,1304,1291,1279,1269,374]
  | 11 => [4392,4393,4394,4172,4395,4127,4074,4012,3942,3865,3787,3714,3104,4396,4072,4007,3932,3850,3768,3693,3639,3083,3929,3843,3756,3677,3619,3059,3751,3669,3606,3572,3032,3598,3558,3001,3534,2967,2929,2886,2839,2787,2729,2668,2610,2558,1482,4006,3928,3842,3755,3676,3618,3058,3840,3749,3667,3604,3570,3030,3663,3595,3555,2998,3549,3530,2963,2924,2880,2832,2779,2721,2660,2602,2550,1474,3747,3662,3594,3554,2997,3591,3547,3528,2961,3523,2921,2876,2827,2773,2714,2652,2594,2542,2500,1466,3544,3521,2919,3502,2873,2823,2768,2708,2645,2586,2533,2491,1457,2821,2765,2704,2640,2580,2526,2483,2452,1448,2701,2636,2575,2520,2476,2444,1437,2572,2516,2471,2438,2417,1426,2467,2433,2411,1414,2407,2388,1402,1389,1376,1362,1348,1333,1318,1303,1290,1278,1268,373]
  | 12 => [3927,3839,3748,3666,3603,3569,3029,3746,3661,3593,3553,2996,3590,3546,3527,2960,3522,2920,2875,2826,2772,2713,2651,2593,2541,2499,1465,3660,3589,3545,3526,2959,3543,3520,2918,3501,2872,2822,2767,2707,2644,2585,2532,2490,1456,3518,3500,2871,2820,2764,2703,2639,2579,2525,2482,2451,1447,2762,2700,2635,2574,2519,2475,2443,1436,2633,2571,2515,2470,2437,2416,1425,2512,2466,2432,2410,1413,2429,2406,2387,1401,2383,1388,1375,1361,1347,1332,1317,1302,1289,1277,1267,1258,372]
  | 13 => [3588,3542,3519,2917,3517,3499,2870,2819,2763,2702,2638,2578,2524,2481,2450,1446,3498,2818,2761,2699,2634,2573,2518,2474,2442,1435,2698,2632,2570,2514,2469,2436,2415,1424,2568,2511,2465,2431,2409,1412,2463,2428,2405,2386,1400,2402,2382,1387,2352,1374,1360,1346,1331,1316,1301,1288,1276,1266,1257,371]
  | 14 => [3467,2760,2697,2631,2569,2513,2468,2435,2414,1423,2630,2567,2510,2464,2430,2408,1411,2509,2462,2427,2404,2385,1399,2425,2401,2381,1386,2379,2351,1373,1359,1345,1330,1315,1300,1287,1275,1265,1256,1249,370]
  | 15 => [2566,2508,2461,2426,2403,2384,1398,2460,2424,2400,2380,1385,2399,2378,2350,1372,2348,1358,1344,1329,1314,1299,1286,1274,1264,1255,1248,369]
  | 16 => [2423,2398,2377,2349,1371,2376,2347,1357,2297,1343,1328,1313,1298,1285,1273,1263,1254,1247,1241,368]
  | 17 => [2346,2296,1342,1327,1312,1297,1284,1272,1262,1253,1246,1240,367]
  | 18 => [1311,1296,1283,1271,1261,1252,1245,1239,1235,366]
  | 19 => [1282,1270,1260,1251,1244,1238,1234,365]
  | 20 => [1259,1250,1243,1237,1233,1224,364]
  | 21 => [1242,1236,1232,1223,363]
  | 22 => [1231,1222,1204,362]
  | 23 => [1203,361]
  | 24 => [360]
  | 25 => [359]
  | 26 => [358]
  | 27 => [357]
  | 28 => [356]
  | 29 => [355]
  | 30 => [354]
  | 31 => [353]
  | 32 => [352]
  | 33 => [351]
  | 34 => [350]
  | 35 => [349]
  | 36 => []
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
  | 70 => [35]
  | _ => []


end ToroidalSide70Irreducible
end

section
namespace ToroidalSide70Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide70Irreducible
end

section
namespace ToroidalSide70Irreducible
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
end ToroidalSide70Irreducible
end

section
namespace ToroidalSide70Irreducible
private theorem gateBlocks_0_9 (b : ℕ) (low : 0 ≤ b) (high : b < 9) : gateBlock b=true := by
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

private theorem gateBlocks_9_18 (b : ℕ) (low : 9 ≤ b) (high : b < 18) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock9
  · exact gateBlock10
  · exact gateBlock11
  · exact gateBlock12
  · exact gateBlock13
  · exact gateBlock14
  · exact gateBlock15
  · exact gateBlock16
  · exact gateBlock17

private theorem gateBlocks_0_18 (b : ℕ) (low : 0 ≤ b) (high : b < 18) : gateBlock b=true := by
  by_cases bound : b < 9
  · exact gateBlocks_0_9 b low bound
  · exact gateBlocks_9_18 b (by omega) high

private theorem gateBlocks_18_27 (b : ℕ) (low : 18 ≤ b) (high : b < 27) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock18
  · exact gateBlock19
  · exact gateBlock20
  · exact gateBlock21
  · exact gateBlock22
  · exact gateBlock23
  · exact gateBlock24
  · exact gateBlock25
  · exact gateBlock26

private theorem gateBlocks_27_36 (b : ℕ) (low : 27 ≤ b) (high : b < 36) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock27
  · exact gateBlock28
  · exact gateBlock29
  · exact gateBlock30
  · exact gateBlock31
  · exact gateBlock32
  · exact gateBlock33
  · exact gateBlock34
  · exact gateBlock35

private theorem gateBlocks_18_36 (b : ℕ) (low : 18 ≤ b) (high : b < 36) : gateBlock b=true := by
  by_cases bound : b < 27
  · exact gateBlocks_18_27 b low bound
  · exact gateBlocks_27_36 b (by omega) high

private theorem gateBlocks_0_36 (b : ℕ) (low : 0 ≤ b) (high : b < 36) : gateBlock b=true := by
  by_cases bound : b < 18
  · exact gateBlocks_0_18 b low bound
  · exact gateBlocks_18_36 b (by omega) high

private theorem gateBlocks_36_45 (b : ℕ) (low : 36 ≤ b) (high : b < 45) : gateBlock b=true := by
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

private theorem gateBlocks_45_54 (b : ℕ) (low : 45 ≤ b) (high : b < 54) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock45
  · exact gateBlock46
  · exact gateBlock47
  · exact gateBlock48
  · exact gateBlock49
  · exact gateBlock50
  · exact gateBlock51
  · exact gateBlock52
  · exact gateBlock53

private theorem gateBlocks_36_54 (b : ℕ) (low : 36 ≤ b) (high : b < 54) : gateBlock b=true := by
  by_cases bound : b < 45
  · exact gateBlocks_36_45 b low bound
  · exact gateBlocks_45_54 b (by omega) high

private theorem gateBlocks_54_63 (b : ℕ) (low : 54 ≤ b) (high : b < 63) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock54
  · exact gateBlock55
  · exact gateBlock56
  · exact gateBlock57
  · exact gateBlock58
  · exact gateBlock59
  · exact gateBlock60
  · exact gateBlock61
  · exact gateBlock62

private theorem gateBlocks_63_73 (b : ℕ) (low : 63 ≤ b) (high : b < 73) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_54_73 (b : ℕ) (low : 54 ≤ b) (high : b < 73) : gateBlock b=true := by
  by_cases bound : b < 63
  · exact gateBlocks_54_63 b low bound
  · exact gateBlocks_63_73 b (by omega) high

private theorem gateBlocks_36_73 (b : ℕ) (low : 36 ≤ b) (high : b < 73) : gateBlock b=true := by
  by_cases bound : b < 54
  · exact gateBlocks_36_54 b low bound
  · exact gateBlocks_54_73 b (by omega) high

private theorem gateBlocks_0_73 (b : ℕ) (low : 0 ≤ b) (high : b < 73) : gateBlock b=true := by
  by_cases bound : b < 36
  · exact gateBlocks_0_36 b low bound
  · exact gateBlocks_36_73 b (by omega) high

private theorem gateBlocks_73_82 (b : ℕ) (low : 73 ≤ b) (high : b < 82) : gateBlock b=true := by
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

private theorem gateBlocks_82_91 (b : ℕ) (low : 82 ≤ b) (high : b < 91) : gateBlock b=true := by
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

private theorem gateBlocks_73_91 (b : ℕ) (low : 73 ≤ b) (high : b < 91) : gateBlock b=true := by
  by_cases bound : b < 82
  · exact gateBlocks_73_82 b low bound
  · exact gateBlocks_82_91 b (by omega) high

private theorem gateBlocks_91_100 (b : ℕ) (low : 91 ≤ b) (high : b < 100) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock91
  · exact gateBlock92
  · exact gateBlock93
  · exact gateBlock94
  · exact gateBlock95
  · exact gateBlock96
  · exact gateBlock97
  · exact gateBlock98
  · exact gateBlock99

private theorem gateBlocks_100_110 (b : ℕ) (low : 100 ≤ b) (high : b < 110) : gateBlock b=true := by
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

private theorem gateBlocks_91_110 (b : ℕ) (low : 91 ≤ b) (high : b < 110) : gateBlock b=true := by
  by_cases bound : b < 100
  · exact gateBlocks_91_100 b low bound
  · exact gateBlocks_100_110 b (by omega) high

private theorem gateBlocks_73_110 (b : ℕ) (low : 73 ≤ b) (high : b < 110) : gateBlock b=true := by
  by_cases bound : b < 91
  · exact gateBlocks_73_91 b low bound
  · exact gateBlocks_91_110 b (by omega) high

private theorem gateBlocks_110_119 (b : ℕ) (low : 110 ≤ b) (high : b < 119) : gateBlock b=true := by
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

private theorem gateBlocks_119_128 (b : ℕ) (low : 119 ≤ b) (high : b < 128) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock119
  · exact gateBlock120
  · exact gateBlock121
  · exact gateBlock122
  · exact gateBlock123
  · exact gateBlock124
  · exact gateBlock125
  · exact gateBlock126
  · exact gateBlock127

private theorem gateBlocks_110_128 (b : ℕ) (low : 110 ≤ b) (high : b < 128) : gateBlock b=true := by
  by_cases bound : b < 119
  · exact gateBlocks_110_119 b low bound
  · exact gateBlocks_119_128 b (by omega) high

private theorem gateBlocks_128_137 (b : ℕ) (low : 128 ≤ b) (high : b < 137) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock128
  · exact gateBlock129
  · exact gateBlock130
  · exact gateBlock131
  · exact gateBlock132
  · exact gateBlock133
  · exact gateBlock134
  · exact gateBlock135
  · exact gateBlock136

private theorem gateBlocks_137_147 (b : ℕ) (low : 137 ≤ b) (high : b < 147) : gateBlock b=true := by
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

private theorem gateBlocks_128_147 (b : ℕ) (low : 128 ≤ b) (high : b < 147) : gateBlock b=true := by
  by_cases bound : b < 137
  · exact gateBlocks_128_137 b low bound
  · exact gateBlocks_137_147 b (by omega) high

private theorem gateBlocks_110_147 (b : ℕ) (low : 110 ≤ b) (high : b < 147) : gateBlock b=true := by
  by_cases bound : b < 128
  · exact gateBlocks_110_128 b low bound
  · exact gateBlocks_128_147 b (by omega) high

private theorem gateBlocks_73_147 (b : ℕ) (low : 73 ≤ b) (high : b < 147) : gateBlock b=true := by
  by_cases bound : b < 110
  · exact gateBlocks_73_110 b low bound
  · exact gateBlocks_110_147 b (by omega) high

private theorem gateBlocks_0_147 (b : ℕ) (low : 0 ≤ b) (high : b < 147) : gateBlock b=true := by
  by_cases bound : b < 73
  · exact gateBlocks_0_73 b low bound
  · exact gateBlocks_73_147 b (by omega) high

private theorem gateBlocks_147_156 (b : ℕ) (low : 147 ≤ b) (high : b < 156) : gateBlock b=true := by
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

private theorem gateBlocks_156_165 (b : ℕ) (low : 156 ≤ b) (high : b < 165) : gateBlock b=true := by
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

private theorem gateBlocks_147_165 (b : ℕ) (low : 147 ≤ b) (high : b < 165) : gateBlock b=true := by
  by_cases bound : b < 156
  · exact gateBlocks_147_156 b low bound
  · exact gateBlocks_156_165 b (by omega) high

private theorem gateBlocks_165_174 (b : ℕ) (low : 165 ≤ b) (high : b < 174) : gateBlock b=true := by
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

private theorem gateBlocks_174_184 (b : ℕ) (low : 174 ≤ b) (high : b < 184) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_165_184 (b : ℕ) (low : 165 ≤ b) (high : b < 184) : gateBlock b=true := by
  by_cases bound : b < 174
  · exact gateBlocks_165_174 b low bound
  · exact gateBlocks_174_184 b (by omega) high

private theorem gateBlocks_147_184 (b : ℕ) (low : 147 ≤ b) (high : b < 184) : gateBlock b=true := by
  by_cases bound : b < 165
  · exact gateBlocks_147_165 b low bound
  · exact gateBlocks_165_184 b (by omega) high

private theorem gateBlocks_184_193 (b : ℕ) (low : 184 ≤ b) (high : b < 193) : gateBlock b=true := by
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

private theorem gateBlocks_193_202 (b : ℕ) (low : 193 ≤ b) (high : b < 202) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock193
  · exact gateBlock194
  · exact gateBlock195
  · exact gateBlock196
  · exact gateBlock197
  · exact gateBlock198
  · exact gateBlock199
  · exact gateBlock200
  · exact gateBlock201

private theorem gateBlocks_184_202 (b : ℕ) (low : 184 ≤ b) (high : b < 202) : gateBlock b=true := by
  by_cases bound : b < 193
  · exact gateBlocks_184_193 b low bound
  · exact gateBlocks_193_202 b (by omega) high

private theorem gateBlocks_202_211 (b : ℕ) (low : 202 ≤ b) (high : b < 211) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock202
  · exact gateBlock203
  · exact gateBlock204
  · exact gateBlock205
  · exact gateBlock206
  · exact gateBlock207
  · exact gateBlock208
  · exact gateBlock209
  · exact gateBlock210

private theorem gateBlocks_211_221 (b : ℕ) (low : 211 ≤ b) (high : b < 221) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_202_221 (b : ℕ) (low : 202 ≤ b) (high : b < 221) : gateBlock b=true := by
  by_cases bound : b < 211
  · exact gateBlocks_202_211 b low bound
  · exact gateBlocks_211_221 b (by omega) high

private theorem gateBlocks_184_221 (b : ℕ) (low : 184 ≤ b) (high : b < 221) : gateBlock b=true := by
  by_cases bound : b < 202
  · exact gateBlocks_184_202 b low bound
  · exact gateBlocks_202_221 b (by omega) high

private theorem gateBlocks_147_221 (b : ℕ) (low : 147 ≤ b) (high : b < 221) : gateBlock b=true := by
  by_cases bound : b < 184
  · exact gateBlocks_147_184 b low bound
  · exact gateBlocks_184_221 b (by omega) high

private theorem gateBlocks_221_230 (b : ℕ) (low : 221 ≤ b) (high : b < 230) : gateBlock b=true := by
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

private theorem gateBlocks_230_239 (b : ℕ) (low : 230 ≤ b) (high : b < 239) : gateBlock b=true := by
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

private theorem gateBlocks_221_239 (b : ℕ) (low : 221 ≤ b) (high : b < 239) : gateBlock b=true := by
  by_cases bound : b < 230
  · exact gateBlocks_221_230 b low bound
  · exact gateBlocks_230_239 b (by omega) high

private theorem gateBlocks_239_248 (b : ℕ) (low : 239 ≤ b) (high : b < 248) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock239
  · exact gateBlock240
  · exact gateBlock241
  · exact gateBlock242
  · exact gateBlock243
  · exact gateBlock244
  · exact gateBlock245
  · exact gateBlock246
  · exact gateBlock247

private theorem gateBlocks_248_258 (b : ℕ) (low : 248 ≤ b) (high : b < 258) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_239_258 (b : ℕ) (low : 239 ≤ b) (high : b < 258) : gateBlock b=true := by
  by_cases bound : b < 248
  · exact gateBlocks_239_248 b low bound
  · exact gateBlocks_248_258 b (by omega) high

private theorem gateBlocks_221_258 (b : ℕ) (low : 221 ≤ b) (high : b < 258) : gateBlock b=true := by
  by_cases bound : b < 239
  · exact gateBlocks_221_239 b low bound
  · exact gateBlocks_239_258 b (by omega) high

private theorem gateBlocks_258_267 (b : ℕ) (low : 258 ≤ b) (high : b < 267) : gateBlock b=true := by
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

private theorem gateBlocks_267_276 (b : ℕ) (low : 267 ≤ b) (high : b < 276) : gateBlock b=true := by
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

private theorem gateBlocks_258_276 (b : ℕ) (low : 258 ≤ b) (high : b < 276) : gateBlock b=true := by
  by_cases bound : b < 267
  · exact gateBlocks_258_267 b low bound
  · exact gateBlocks_267_276 b (by omega) high

private theorem gateBlocks_276_285 (b : ℕ) (low : 276 ≤ b) (high : b < 285) : gateBlock b=true := by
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

private theorem gateBlocks_285_295 (b : ℕ) (low : 285 ≤ b) (high : b < 295) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_276_295 (b : ℕ) (low : 276 ≤ b) (high : b < 295) : gateBlock b=true := by
  by_cases bound : b < 285
  · exact gateBlocks_276_285 b low bound
  · exact gateBlocks_285_295 b (by omega) high

private theorem gateBlocks_258_295 (b : ℕ) (low : 258 ≤ b) (high : b < 295) : gateBlock b=true := by
  by_cases bound : b < 276
  · exact gateBlocks_258_276 b low bound
  · exact gateBlocks_276_295 b (by omega) high

private theorem gateBlocks_221_295 (b : ℕ) (low : 221 ≤ b) (high : b < 295) : gateBlock b=true := by
  by_cases bound : b < 258
  · exact gateBlocks_221_258 b low bound
  · exact gateBlocks_258_295 b (by omega) high

private theorem gateBlocks_147_295 (b : ℕ) (low : 147 ≤ b) (high : b < 295) : gateBlock b=true := by
  by_cases bound : b < 221
  · exact gateBlocks_147_221 b low bound
  · exact gateBlocks_221_295 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 295) : gateBlock b=true := by
  by_cases bound : b < 147
  · exact gateBlocks_0_147 b low bound
  · exact gateBlocks_147_295 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 4706:=hi
  have group:=gateBlocks (i/16) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide70Irreducible
end

section
namespace ToroidalSide70Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 70 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 35 2 0 70

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 70 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 70 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=70) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 70 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 35 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide70Irreducible
end

section
namespace ToroidalSide70Irreducible
open ToroidalSide70Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=70 ∧ 0 < width (gateData id).cap 0)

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
  (enum 34 b b (70-b)).map (b::·)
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

private theorem byFirst_19_27 (b : ℕ) (low : 19 ≤ b) (high : b < 27) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first19
  · exact first20
  · exact first21
  · exact first22
  · exact first23
  · exact first24
  · exact first25
  · exact first26

private theorem byFirst_27_36 (b : ℕ) (low : 27 ≤ b) (high : b < 36) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first27
  · exact first28
  · exact first29
  · exact first30
  · exact first31
  · exact first32
  · exact first33
  · exact first34
  · exact first35

private theorem byFirst_19_36 (b : ℕ) (low : 19 ≤ b) (high : b < 36) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 27
  · exact byFirst_19_27 b low bound
  · exact byFirst_27_36 b (by omega) high

private theorem byFirst_2_36 (b : ℕ) (low : 2 ≤ b) (high : b < 36) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 19
  · exact byFirst_2_19 b low bound
  · exact byFirst_19_36 b (by omega) high

private theorem byFirst_36_44 (b : ℕ) (low : 36 ≤ b) (high : b < 44) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first36
  · exact first37
  · exact first38
  · exact first39
  · exact first40
  · exact first41
  · exact first42
  · exact first43

private theorem byFirst_44_53 (b : ℕ) (low : 44 ≤ b) (high : b < 53) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first44
  · exact first45
  · exact first46
  · exact first47
  · exact first48
  · exact first49
  · exact first50
  · exact first51
  · exact first52

private theorem byFirst_36_53 (b : ℕ) (low : 36 ≤ b) (high : b < 53) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 44
  · exact byFirst_36_44 b low bound
  · exact byFirst_44_53 b (by omega) high

private theorem byFirst_53_62 (b : ℕ) (low : 53 ≤ b) (high : b < 62) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first53
  · exact first54
  · exact first55
  · exact first56
  · exact first57
  · exact first58
  · exact first59
  · exact first60
  · exact first61

private theorem byFirst_62_71 (b : ℕ) (low : 62 ≤ b) (high : b < 71) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first62
  · exact first63
  · exact first64
  · exact first65
  · exact first66
  · exact first67
  · exact first68
  · exact first69
  · exact first70

private theorem byFirst_53_71 (b : ℕ) (low : 53 ≤ b) (high : b < 71) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 62
  · exact byFirst_53_62 b low bound
  · exact byFirst_62_71 b (by omega) high

private theorem byFirst_36_71 (b : ℕ) (low : 36 ≤ b) (high : b < 71) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 53
  · exact byFirst_36_53 b low bound
  · exact byFirst_53_71 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 71) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 36
  · exact byFirst_2_36 b low bound
  · exact byFirst_36_71 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [70,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=70 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide70Irreducible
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
namespace ToroidalSide70Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 70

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

end ToroidalSide70Strong
end

section
namespace ToroidalSide70Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 70 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [70,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[70,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [70,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide70Strong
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
namespace ToroidalSide70Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide70Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→70 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 70 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [70,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=70)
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
  change c.sum=70 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 70 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=70)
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

end ToroidalSide70Irreducible
end

section
namespace ToroidalSide70Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide70Strong
theorem shape70 (A : K→Finset K) (mass : (∑i,(A i).card)=70)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide70Irreducible
end
end ToroidalR8Vertical70

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H3 :=
  ToroidalR8Vertical70.ToroidalSide70Irreducible.shape70
