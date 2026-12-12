import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 66 by 66 board to meet the bounds for rows of size two to four.
Only the final column may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical66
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
namespace ToroidalSide66Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (66*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 66+15 ∧ 3*(3*t+4*q) ≤ 66+8 ∧ 3*p+2*(3*t+4*q) ≤ 66+1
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

end ToroidalSide66Strong
end

section
namespace ToroidalSide66Irreducible
open ToroidalSide66Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t < 9 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=66-r-2*p-3*t
  [66-(y+p+t),y,p,t,0]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=66-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 66 ∧ (t=0 ∨ bound < 66*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound < 66*(b*first+c*j)))
/-- All permitted last moves are bounded by the greatest affordable number of
single hits. Hits on triple rows now create rows of size four. -/
def finalMove (a p t : ℕ) (prices : ℕ×ℕ×ℕ) : Bool :=
  let y:=66-a-2*p-3*t
  let (b,c,d):=prices
  let limit:=a*(b*y+c*p+d*t)/66
  decide (0 < b) &&
    (List.range (min t a+1)).all (fun k =>
      (List.range (min p (a-k)+1)).all (fun g =>
        let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
        decide (limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k)))

def stepOK (rest : List ℕ) (a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  if rest=[] then finalMove a p t prices else smallMove (a+rest.sum) a p t prices nextCap

private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 4 a [x,y,p,t,0] [e,f,g,k,0] [0,b,c,d,0] =
      ((66*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(66*(e:ℤ)-a*x)+(b:ℤ)*(66*f-a*y)+(c:ℤ)*(66*g-a*p)+(d:ℤ)*(66*k-a*t)+0*(66*0-a*0)=_
  push_cast
  ring

private theorem final_bound (a p t e f g k b c d : ℕ)
    (check : finalMove a p t (b,c,d)=true)
    (mass : e+(f+(g+(k+0)))=a) (hy : f ≤ 66-a-2*p-3*t) (hp : g ≤ p) (ht : k ≤ t)
    (sc : 66*(b*f+c*g+d*k) ≤ a*(b*(66-a-2*p-3*t)+c*p+d*t)) :
    permitted (p-g+f) (t-k+g) k := by
  let y:=66-a-2*p-3*t
  let limit:=a*(b*y+c*p+d*t)/66
  let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
  obtain ⟨bpos,all⟩:=Bool.and_eq_true_iff.mp check
  have hb : 0 < b := of_decide_eq_true bpos
  have ik : k∈List.range (min t a+1) := List.mem_range.mpr (by omega)
  have ig : g∈List.range (min p (a-k)+1) := List.mem_range.mpr (by omega)
  have rule : limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k ik) g ig)
  have cost : b*f+c*g+d*k ≤ limit := by
    change 66*(b*f+c*g+d*k) ≤ a*(b*y+c*p+d*t) at sc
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
  let y:=66-(a+rest.sum)-2*p-3*t
  let x:=66-(y+p+t)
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
  have sc : 66*(b*f+c*g+d*k) ≤ bound := by
    have z : ((66*(b*f+c*g+d*k):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  have input : a+rest.sum+2*p+3*t ≤ 66 ∧ (t=0 ∨ bound < 66*d) := of_decide_eq_true ok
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound < 66*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
        stepOK tail a p t (prices ((row.coeff >>> (7*(p+20*t)))%128)) child.cap))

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
      apply move_wins a tail p t ((prices (((get i).coeff >>> (7*(p+20*t)))%128)).1)
        ((prices (((get i).coeff >>> (7*(p+20*t)))%128)).2.1)
        ((prices (((get i).coeff >>> (7*(p+20*t)))%128)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide66Irreducible
end

section
namespace ToroidalSide66Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,3,0),(1,1,9),(1,1,10),(1,1,8),(1,1,11),(1,1,7),(1,1,2),(1,1,12),(1,1,13),(1,1,6),(1,2,8),(1,2,9),(1,4,0),(1,3,8),(1,2,10),(1,2,7),(1,3,7),(1,1,14),(1,2,11),(1,2,6),(2,5,0),(2,3,0),(3,4,0),(1,1,15),(1,1,16),(2,3,17),(2,3,20),(1,1,5),(1,5,0),(2,3,16),(2,3,18),(1,2,2),(1,3,6),(2,3,19),(2,3,22),(3,4,24),(3,4,21),(2,3,15),(1,3,5),(1,4,9),(1,3,9),(1,2,12),(2,3,24),(1,1,19),(396,462,0),(3,4,27),(7056,8820,77113),(2,3,14),(18816,21952,126561),(12996,16245,76951),(1,4,12),(442,582,1),(53,87,1),(125,188,114),(121,171,138),(63,111,66),(594,792,1),(828,1314,564),(990,1386,1188),(300,500,319),(231,267,1),(224,325,277),(495,561,528),(237,361,57),(162,221,155),(453,1042,515),(377,866,347),(524,1671,428),(742,1018,700),(1230,1944,958),(871,2935,677),(713,1901,656),(129,167,197),(111,125,86),(64,90,45),(99,343,67),(88,234,90),(35,130,56),(93,133,47),(66,78,72),(72,255,33),(107,272,132),(67,166,50),(62,210,93),(339,411,441),(107,167,105),(203,650,349),(321,1000,428),(404,498,316),(78,220,117),(101,299,164),(86,240,107),(41,232,82),(78,267,93),(105,253,186),(246,681,445),(55,135,58),(30,147,60),(44,221,83),(900,1139,820),(114,593,386),(264,1080,540),(75,342,114),(38,148,76),(44,184,92),(41,146,71),(44,165,55),(1,2,3),(228,864,372),(133,604,302),(276,776,388),(107,317,107),(26,1,186),(3,91,91)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x0,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0x10,0x204081020408102040810204081,0⟩,
  ⟨[4],0x10620a30e412,0x60c18100000000000000000000000000810204081000000000000000000000020408102040810000000000000000000810204081020408100000000000000020408102040810204081000000000000810204081020408102040810000000020408102040810204081020408100000810204081020408102040810204081,0⟩,
  ⟨[5],0x218828c390494,0x3af400000000000000000000000039f2e3c3781000000000000000000000060c183060c081000000000000000000081020408102040810000000000000002040810204081020408100000000000081020408102040810204081000000002040810204081020408102040810000081020408102040810204081020408102040810204081020408102040810204081,0⟩,
  ⟨[6],0x114728c390494,0xc000000000000000000000000006edbb358a000000000000000000000000c183060c081000000000000000000081020c18314040810000000000000002040810204081020408100000000000081020408102040810204081000000002040810204081020408102040810000081020408102040810204081020408102040810204081020408102040810204081,0⟩,
  ⟨[7],0x10724b34f453,0xd5a740a000000000000000000000000c183060c081000000000000000000067060c18306040810000000000000000040810204081020408100000000000001020408102040810204081000000000040810204081020408102040810000001020408102040810204081020408100040810204081020408102040810204081,0⟩,
  ⟨[8],0xc620b34f453,0x19b28a0000000000000000000000003263c584501000000000000000000000060c1830604081000000000000000004083060c183020408100000000000001020408102040810204081000000000040810204081020408102040810000001020408102040810204081020408100040810204081020408102040810204081,0⟩,
  ⟨[9],0x851ca30e412,0x300a000000000000000000000000005fbd7450a000000000000000000000000c1830628081000000000000000002e03060c1830204081000000000000000204081060c5010204081000000000000810204081020408102040810000000020408102040810204081020408100000810204081020408102040810204081,0⟩,
  ⟨[10],0x441c930e412,0xa0000000000000000000000000000b76850a000000000000000000000000c1830628081000000000000000000059060c1830204081000000000000000360183060c1810204081000000000000810204081020408102040810000000020408102040810204081020408100000810204081020408102040810204081,0⟩,
  ⟨[11],0x31882cd3d1,0x15c50a0000000000000000000000002b55a828081000000000000000000000060c183140408100000000000000014e903060c1810204081000000000000010204183062808102040810000000000408102040810204081020408100000010204081020408102040810204081,0⟩,
  ⟨[12],0x314728d3d1,0x14450a00000000000000000000000000509e28081000000000000000000000000c1831404081000000000000000002703060c1810204081000000000000019b30183060c08102040810000000000408102040831404081020408100000010204081020408102040810204081,0⟩,
  ⟨[13],0x214724b390,0x118a000000000000000000000000004b9428081000000000000000000000000c1831404081000000000000000000049060c1810204081000000000000000120183060c081020408100000000000081020c1831404081020408100000000204081020408102040810204081,0⟩,
  ⟨[14],0x210620b38e,0x118a00000000000000000000000000008e2808100000000000000000000000023451404081000000000000000000000060c1810204081000000000000000112183060c0810204081000000000000c2820c1830604081020408100000000000081020418102040810204081,0⟩,
  ⟨[15],0x418828c,0x140408100000000000000000000000001810204081000000000000000000000060c08102040810000000000000000001830604081020408100000000000000060c18102040810204081,0⟩,
  ⟨[16],0x418828c,0x140408100000000000000000000000001810204081000000000000000000000060c08102040810000000000000000001830604081020408100000000000000800c18102040810204081,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x841892cc,0x81000000000000000000000000000014040810000000000000000000000001181020408100000000000000000003f060c08102040810000000000000000f9e830604081020408100000000000000780c18102040810204081,0⟩,
  ⟨[18],0x31482cb,0x408100000000000000000000000000010204081000000000000000000000760c08102040810000000000000000e9c83060408102040810000000000000000e018102040810204081,0⟩,
  ⟨[19],0x4314724b,0x10000000000000000000000000000000408100000000000000000000000000010204081000000000000000000000000c0810204081000000000000000000003060408102040810000000000000000dc18102040810204081,0⟩,
  ⟨[20],0x9,0x102040810204081,0⟩,
  ⟨[21],0x8,0x2040810204081,0⟩,
  ⟨[22],0x8,0x2040810204081,0⟩,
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
  ⟨[33],0x1,0x1,0⟩,
  ⟨[66],0x1,0x1,0⟩,
  ⟨[9,8],0x21482ce,0x1b0b00000000000000000000000000220a14306000000000000000000000523c3870e1c3850000000000000000346891224489122438700000000000000000000000000000000000,7⟩,
  ⟨[9,9],0x11072ce,0x80000000000000000000000000000441428600000000000000000000000384870e1c3870000000000000000d468d1224489122448700000000000000000000000000000000000,8⟩,
  ⟨[10,7],0xc72ce,0x2040b00000000000000000000000882850a143060000000000000000d0489121c3870e1c28500000000000000000000000000000000000,6⟩,
  ⟨[10,8],0xc72ce,0x5840800000000000000000000000749050a142860000000000000000a148912243870e1c38500000000000d00000000000000000000000,7⟩,
  ⟨[10,9],0x8628d,0x40800000000000000000000000007850a1428500000000000000000140e12244870e1c3870000000000001a000000000000000000000,8⟩,
  ⟨[10,10],0x8628c,0xb0800000000000000000000000007870a1428500000000000000000198e1c244890e1c38700000000000000000000000000000000000,9⟩,
  ⟨[11,6],0xc62ce,0x30a950000000000000000000000000306102040800000000000000009ce920e142850a1430600000000000d00000000000000000000000,5⟩,
  ⟨[11,7],0x8628e,0x6150000000000000000000000000f060c2040800000000000000000139d241c2850a1428600000000000000000000000000000000000,6⟩,
  ⟨[11,8],0x8628d,0x60c0000000000000000000000000f060c1840800000000000000000108f1e1c3850a1428500000000000000000000000000000000000,7⟩,
  ⟨[11,9],0x4520c,0xc000000000000000000000000001e0c183080000000000000000000001e1c3870a1428500000000000000000000000000000000000,8⟩,
  ⟨[11,10],0x4524b,0xc00000000000000000000000000120c183060000000000000000000211e3c3870e1428500000000000000000000000000000000000,9⟩,
  ⟨[11,11],0x420b,0xa18306000000000000000000000423c3870e1c28500000000000000000000000000000000000,10⟩,
  ⟨[11,13],0x31ca,0x1428600000000000000000000000384870e1c38700000000000000000000000000000000000,12⟩,
  ⟨[12,6],0x8628e,0xe1c0000000000000000000000001908162c58c0000000000000000018a52c142860c1830800000000001800000000000000000000000,5⟩]
def gateData3 : Array RowGate := #[
  ⟨[12,7],0x4520c,0x1c0000000000000000000000000008102c58b00000000000000000000024142850c1830600000000000000000000000000000000000,6⟩,
  ⟨[12,8],0x4520c,0x1b0000000000000000000000000026102058b00000000000000000000024142850a1830600000000000000000000000000000000000,7⟩,
  ⟨[12,9],0x41cb,0x4c2040b00000000000000000000000482850a1430600000000000000000000000000000000000,8⟩,
  ⟨[12,10],0x41cb,0x2c2040800000000000000000000000482850a1428600000000000000006400000000000000000,9⟩,
  ⟨[12,11],0x318a,0x5840800000000000000000000000003850a1428500000000000000000010000000000000000,10⟩,
  ⟨[12,12],0x31ca,0x58408000000000000000000000003c3870a1428500000000000000000010000000000000000,11⟩,
  ⟨[12,14],0x2189,0x90600000000000000000000000007870e1c28500000000000000000000000000000000000,13⟩,
  ⟨[13,6],0x4420c,0x2f00000000000000000000000000001830a950000000000000000000002c18306102040800000000000000000000000000000000000,5⟩,
  ⟨[13,7],0x320d,0x306150000000000000000000003c183060c2040800000000000000000000000000000000000,6⟩,
  ⟨[13,8],0x31cb,0x3060c00000000000000000000000143060c1840800000000000000000000000000000000000,7⟩,
  ⟨[13,9],0x31cb,0x2c60c00000000000000000000000942860c1830800000000000000000000000000000000000,8⟩,
  ⟨[13,10],0x318a,0xb858c00000000000000000000000002850c1830600000000000000000000000000000000000,9⟩,
  ⟨[13,11],0x218a,0x58b00000000000000000000000009050a18306000000000000000000c8000000000000000,10⟩,
  ⟨[13,12],0x2148,0x168b00000000000000000000000000050a1430600000000000000000000000000000000000,11⟩,
  ⟨[13,13],0x189,0xe850a1428600000000000000000000200000000000000,12⟩,
  ⟨[14,5],0x21cc,0xd9c0000000000000000000000020408162c58b00000000000000000000000000000000000,4⟩]
def gateData4 : Array RowGate := #[
  ⟨[14,6],0x21cc,0xd9b0000000000000000000000018408102c58b00000000000000000000000000000000000,5⟩,
  ⟨[14,7],0x18c,0x308102058b00000000000000340000000000000000000,6⟩,
  ⟨[14,8],0x118b,0x1b0000000000000000000000000306102040b00000000000000006400000000000000000,7⟩,
  ⟨[14,9],0x118b,0x1500000000000000000000000003060c20408000000000000000068c8000000000000000,8⟩,
  ⟨[14,10],0x2148,0x61500000000000000000000000000060c1840800000000000000000000000000000000000,9⟩,
  ⟨[14,11],0x7,0x0,10⟩,
  ⟨[14,12],0x7,0x0,11⟩,
  ⟨[14,13],0x6,0x0,12⟩,
  ⟨[14,14],0x6,0x0,13⟩,
  ⟨[14,19],0x86,0x38500000000000000000000000000000000000,18⟩,
  ⟨[15,5],0x1cd,0x2058b163060c00000000000000006400000000000000000,4⟩,
  ⟨[15,6],0x18c,0x40b162c60c00000000000000000010000000000000000,5⟩,
  ⟨[15,7],0x8,0x0,6⟩,
  ⟨[15,8],0x8,0x0,7⟩,
  ⟨[15,9],0x7,0x0,8⟩,
  ⟨[15,10],0x7,0x0,9⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,11],0x7,0x0,10⟩,
  ⟨[15,12],0x6,0x0,11⟩,
  ⟨[15,13],0x6,0x0,12⟩,
  ⟨[15,14],0x6,0x0,13⟩,
  ⟨[15,15],0x5,0x0,14⟩,
  ⟨[15,18],0xc5,0x3c28500000000000000000000000000000000000,17⟩,
  ⟨[16,5],0x8,0x0,4⟩,
  ⟨[16,6],0x8,0x0,5⟩,
  ⟨[16,7],0x8,0x0,6⟩,
  ⟨[16,8],0x7,0x0,7⟩,
  ⟨[16,9],0x7,0x0,8⟩,
  ⟨[16,10],0x7,0x0,9⟩,
  ⟨[16,11],0x6,0x0,10⟩,
  ⟨[16,12],0x6,0x0,11⟩,
  ⟨[16,13],0x6,0x0,12⟩,
  ⟨[16,14],0x5,0x0,13⟩]
def gateData6 : Array RowGate := #[
  ⟨[16,15],0x5,0x0,14⟩,
  ⟨[16,16],0x5,0x0,15⟩,
  ⟨[16,17],0x86,0x30600000000000000000000000000000000000,16⟩,
  ⟨[17,4],0x8,0x0,3⟩,
  ⟨[17,5],0x8,0x0,4⟩,
  ⟨[17,6],0x8,0x0,5⟩,
  ⟨[17,7],0x7,0x0,6⟩,
  ⟨[17,8],0x7,0x0,7⟩,
  ⟨[17,9],0x7,0x0,8⟩,
  ⟨[17,10],0x6,0x0,9⟩,
  ⟨[17,11],0x6,0x0,10⟩,
  ⟨[17,12],0x6,0x0,11⟩,
  ⟨[17,13],0x5,0x0,12⟩,
  ⟨[17,14],0x5,0x0,13⟩,
  ⟨[17,15],0x5,0x0,14⟩,
  ⟨[17,16],0x1,0x0,15⟩]
def gateData7 : Array RowGate := #[
  ⟨[17,17],0x1,0x0,16⟩,
  ⟨[18,4],0x8,0x0,3⟩,
  ⟨[18,5],0x8,0x0,4⟩,
  ⟨[18,6],0x7,0x0,5⟩,
  ⟨[18,7],0x7,0x0,6⟩,
  ⟨[18,8],0x7,0x0,7⟩,
  ⟨[18,9],0x6,0x0,8⟩,
  ⟨[18,10],0x6,0x0,9⟩,
  ⟨[18,11],0x6,0x0,10⟩,
  ⟨[18,12],0x5,0x0,11⟩,
  ⟨[18,13],0x1,0x0,12⟩,
  ⟨[18,14],0x1,0x0,13⟩,
  ⟨[18,15],0x1,0x0,14⟩,
  ⟨[18,16],0x1,0x0,15⟩,
  ⟨[18,17],0x1,0x0,16⟩,
  ⟨[18,18],0x1,0x0,17⟩]
def gateData8 : Array RowGate := #[
  ⟨[19,4],0x8,0x0,3⟩,
  ⟨[19,5],0x7,0x0,4⟩,
  ⟨[19,6],0x7,0x0,5⟩,
  ⟨[19,7],0x7,0x0,6⟩,
  ⟨[19,8],0x6,0x0,7⟩,
  ⟨[19,9],0x6,0x0,8⟩,
  ⟨[19,10],0x1,0x0,9⟩,
  ⟨[19,11],0x1,0x0,10⟩,
  ⟨[19,12],0x1,0x0,11⟩,
  ⟨[19,13],0x1,0x0,12⟩,
  ⟨[19,14],0x1,0x0,13⟩,
  ⟨[19,15],0x1,0x0,14⟩,
  ⟨[19,16],0x1,0x0,15⟩,
  ⟨[19,17],0x1,0x0,16⟩,
  ⟨[19,18],0x1,0x0,17⟩,
  ⟨[19,19],0x1,0x0,18⟩]
def gateData9 : Array RowGate := #[
  ⟨[20,4],0x7,0x0,3⟩,
  ⟨[20,5],0x7,0x0,4⟩,
  ⟨[20,6],0x7,0x0,5⟩,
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
  ⟨[21,17],0x1,0x0,16⟩,
  ⟨[21,18],0x1,0x0,17⟩]
def gateData11 : Array RowGate := #[
  ⟨[21,19],0x1,0x0,18⟩,
  ⟨[21,20],0x1,0x0,19⟩,
  ⟨[21,21],0x1,0x0,20⟩,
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
  ⟨[22,15],0x1,0x0,14⟩]
def gateData12 : Array RowGate := #[
  ⟨[22,16],0x1,0x0,15⟩,
  ⟨[22,17],0x1,0x0,16⟩,
  ⟨[22,18],0x1,0x0,17⟩,
  ⟨[22,19],0x1,0x0,18⟩,
  ⟨[22,20],0x1,0x0,19⟩,
  ⟨[22,21],0x1,0x0,20⟩,
  ⟨[22,22],0x1,0x0,21⟩,
  ⟨[23,3],0x1,0x0,2⟩,
  ⟨[23,4],0x1,0x0,3⟩,
  ⟨[23,5],0x1,0x0,4⟩,
  ⟨[23,6],0x1,0x0,5⟩,
  ⟨[23,7],0x1,0x0,6⟩,
  ⟨[23,8],0x1,0x0,7⟩,
  ⟨[23,9],0x1,0x0,8⟩,
  ⟨[23,10],0x1,0x0,9⟩,
  ⟨[23,11],0x1,0x0,10⟩]
def gateData13 : Array RowGate := #[
  ⟨[23,12],0x1,0x0,11⟩,
  ⟨[23,13],0x1,0x0,12⟩,
  ⟨[23,14],0x1,0x0,13⟩,
  ⟨[23,15],0x1,0x0,14⟩,
  ⟨[23,16],0x1,0x0,15⟩,
  ⟨[23,17],0x1,0x0,16⟩,
  ⟨[23,18],0x1,0x0,17⟩,
  ⟨[23,19],0x1,0x0,18⟩,
  ⟨[23,20],0x1,0x0,19⟩,
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩,
  ⟨[24,5],0x1,0x0,4⟩,
  ⟨[24,6],0x1,0x0,5⟩,
  ⟨[24,7],0x1,0x0,6⟩,
  ⟨[24,8],0x1,0x0,7⟩,
  ⟨[24,9],0x1,0x0,8⟩]
def gateData14 : Array RowGate := #[
  ⟨[24,10],0x1,0x0,9⟩,
  ⟨[24,11],0x1,0x0,10⟩,
  ⟨[24,12],0x1,0x0,11⟩,
  ⟨[24,13],0x1,0x0,12⟩,
  ⟨[24,14],0x1,0x0,13⟩,
  ⟨[24,15],0x1,0x0,14⟩,
  ⟨[24,16],0x1,0x0,15⟩,
  ⟨[24,17],0x1,0x0,16⟩,
  ⟨[24,18],0x1,0x0,17⟩,
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[25,6],0x1,0x0,5⟩,
  ⟨[25,7],0x1,0x0,6⟩,
  ⟨[25,8],0x1,0x0,7⟩,
  ⟨[25,9],0x1,0x0,8⟩]
def gateData15 : Array RowGate := #[
  ⟨[25,10],0x1,0x0,9⟩,
  ⟨[25,11],0x1,0x0,10⟩,
  ⟨[25,12],0x1,0x0,11⟩,
  ⟨[25,13],0x1,0x0,12⟩,
  ⟨[25,14],0x1,0x0,13⟩,
  ⟨[25,15],0x1,0x0,14⟩,
  ⟨[25,16],0x1,0x0,15⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩,
  ⟨[26,5],0x1,0x0,4⟩,
  ⟨[26,6],0x1,0x0,5⟩,
  ⟨[26,7],0x1,0x0,6⟩,
  ⟨[26,8],0x1,0x0,7⟩,
  ⟨[26,9],0x1,0x0,8⟩,
  ⟨[26,10],0x1,0x0,9⟩,
  ⟨[26,11],0x1,0x0,10⟩]
def gateData16 : Array RowGate := #[
  ⟨[26,12],0x1,0x0,11⟩,
  ⟨[26,13],0x1,0x0,12⟩,
  ⟨[26,14],0x1,0x0,13⟩,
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
  ⟨[28,3],0x1,0x0,2⟩,
  ⟨[28,4],0x1,0x0,3⟩,
  ⟨[28,5],0x1,0x0,4⟩]
def gateData17 : Array RowGate := #[
  ⟨[28,6],0x1,0x0,5⟩,
  ⟨[28,7],0x1,0x0,6⟩,
  ⟨[28,8],0x1,0x0,7⟩,
  ⟨[28,9],0x1,0x0,8⟩,
  ⟨[28,10],0x1,0x0,9⟩,
  ⟨[29,3],0x1,0x0,2⟩,
  ⟨[29,4],0x1,0x0,3⟩,
  ⟨[29,5],0x1,0x0,4⟩,
  ⟨[29,6],0x1,0x0,5⟩,
  ⟨[29,7],0x1,0x0,6⟩,
  ⟨[29,8],0x1,0x0,7⟩,
  ⟨[30,3],0x1,0x0,2⟩,
  ⟨[30,4],0x1,0x0,3⟩,
  ⟨[30,5],0x1,0x0,4⟩,
  ⟨[30,6],0x1,0x0,5⟩,
  ⟨[31,3],0x1,0x0,2⟩]
def gateData18 : Array RowGate := #[
  ⟨[31,4],0x1,0x0,3⟩,
  ⟨[33,33],0x1,0x0,32⟩,
  ⟨[34,32],0x1,0x0,31⟩,
  ⟨[35,31],0x1,0x0,30⟩,
  ⟨[36,30],0x1,0x0,29⟩,
  ⟨[37,29],0x1,0x0,28⟩,
  ⟨[38,28],0x1,0x0,27⟩,
  ⟨[39,27],0x1,0x0,26⟩,
  ⟨[40,26],0x1,0x0,25⟩,
  ⟨[41,25],0x1,0x0,24⟩,
  ⟨[42,24],0x1,0x0,23⟩,
  ⟨[43,23],0x1,0x0,22⟩,
  ⟨[44,22],0x1,0x0,21⟩,
  ⟨[45,21],0x1,0x0,20⟩,
  ⟨[46,20],0x1,0x0,19⟩,
  ⟨[47,19],0x1,0x0,18⟩]
def gateData19 : Array RowGate := #[
  ⟨[48,18],0x1,0x0,17⟩,
  ⟨[49,17],0x1,0x0,16⟩,
  ⟨[50,16],0x1,0x0,15⟩,
  ⟨[51,15],0x1,0x0,14⟩,
  ⟨[52,14],0x1,0x0,13⟩,
  ⟨[53,13],0x1,0x0,12⟩,
  ⟨[54,12],0x1,0x0,11⟩,
  ⟨[55,11],0x1,0x0,10⟩,
  ⟨[56,10],0x1,0x0,9⟩,
  ⟨[57,9],0x1,0x0,8⟩,
  ⟨[58,8],0x1,0x0,7⟩,
  ⟨[59,7],0x1,0x0,6⟩,
  ⟨[60,6],0x1,0x0,5⟩,
  ⟨[61,5],0x1,0x0,4⟩,
  ⟨[62,4],0x1,0x0,3⟩,
  ⟨[63,3],0x1,0x0,2⟩]
def gateData20 : Array RowGate := #[
  ⟨[64,2],0x1,0x0,1⟩,
  ⟨[9,9,8],0x2189,0x9890000000000000000000000000b972e3468d00000000000000000000204080000000000,34⟩,
  ⟨[9,9,9],0x1149,0x900000000000000000000000000172e3468d00000000000000000001804081000000000,35⟩,
  ⟨[10,9,8],0x1108,0x70000000000000000000000000000262448900000000000000000000004081000000000,34⟩,
  ⟨[10,9,9],0x1107,0x90000000000000000000000000000263448900000000000000000000000081020000000,35⟩,
  ⟨[10,10,7],0x108,0x284c48900000000000000000000004081020000000,36⟩,
  ⟨[10,10,8],0x1107,0x90000000000000000000000000000284c48900000000000000000000000081020000000,37⟩,
  ⟨[10,10,9],0x107,0x285068900000000000000000000000081020400000,38⟩,
  ⟨[10,10,10],0x107,0x285c68d00000000000000000000000081020400000,39⟩,
  ⟨[11,9,8],0x108,0x1c2448700000000000000000000004081000000000,34⟩,
  ⟨[11,9,9],0x107,0x264c48900000000000000000000000081020000000,35⟩,
  ⟨[11,10,7],0x108,0x224448700000000000000000000030101020000000,36⟩,
  ⟨[11,10,8],0x107,0x224c48900000000000000000000000101020000000,37⟩,
  ⟨[11,10,9],0xc7,0x4448900000000000000000000000602020400000,38⟩,
  ⟨[11,10,10],0xc7,0x5048900000000000000000000000081020400000,39⟩,
  ⟨[11,11,6],0xc7,0x4448700000000000000000000000101020000000,40⟩]
def gateData21 : Array RowGate := #[
  ⟨[11,11,7],0xc7,0x4448900000000000000000000000102020400000,41⟩,
  ⟨[11,11,8],0xc7,0x4448900000000000000000000000602020400000,42⟩,
  ⟨[11,11,9],0x5,0x20400000,43⟩,
  ⟨[11,11,10],0xc6,0x5098900000000000000000000000001020400000,44⟩,
  ⟨[11,11,11],0x85,0xa0900000000000000000000000000020400000,45⟩,
  ⟨[11,11,13],0x85,0x120d00000000000000000000000000040400000,46⟩,
  ⟨[11,12,12],0x85,0x120d00000000000000000000000000040400000,53⟩,
  ⟨[12,9,8],0x107,0x1c3838700000000000000000000000081020000000,34⟩,
  ⟨[12,9,9],0xc7,0x3838700000000000000000000000081020000000,35⟩,
  ⟨[12,10,7],0xc7,0xb038700000000000000000000000101020400000,36⟩,
  ⟨[12,10,8],0xc7,0x4438700000000000000000000000101020400000,37⟩,
  ⟨[12,10,9],0x5,0x20400000,38⟩,
  ⟨[12,10,10],0x5,0x20400000,39⟩,
  ⟨[12,11,6],0xc7,0xac70700000000000000000000000101020400000,40⟩,
  ⟨[12,11,7],0xc7,0x4470700000000000000000000000102020400000,41⟩,
  ⟨[12,11,8],0x5,0x20400000,42⟩]
def gateData22 : Array RowGate := #[
  ⟨[12,11,9],0x5,0x40400000,43⟩,
  ⟨[12,11,10],0x5,0x40400000,44⟩,
  ⟨[12,11,11],0x4,0x400000,45⟩,
  ⟨[12,12,6],0xc7,0x4470700000000000000000000000102020400000,47⟩,
  ⟨[12,12,7],0x5,0x40400000,48⟩,
  ⟨[12,12,8],0x5,0x40400000,49⟩,
  ⟨[12,12,9],0x5,0x40800000,50⟩,
  ⟨[12,12,10],0x4,0x400000,51⟩,
  ⟨[12,12,11],0x4,0x408000,52⟩,
  ⟨[12,12,12],0x4,0x408000,53⟩,
  ⟨[12,12,14],0x44,0xd00000000000000000000000000000808000,54⟩,
  ⟨[12,13,13],0x44,0xd00000000000000000000000000000810000,62⟩,
  ⟨[13,9,8],0x5,0x20000000,34⟩,
  ⟨[13,9,9],0x5,0x20000000,35⟩,
  ⟨[13,10,7],0x5,0x20400000,36⟩,
  ⟨[13,10,8],0x5,0x20400000,37⟩]
def gateData23 : Array RowGate := #[
  ⟨[13,10,9],0x5,0x20400000,38⟩,
  ⟨[13,10,10],0x5,0x20400000,39⟩,
  ⟨[13,11,6],0x5,0x20400000,40⟩,
  ⟨[13,11,7],0x5,0x20400000,41⟩,
  ⟨[13,11,8],0x5,0x20400000,42⟩,
  ⟨[13,11,9],0x5,0x40400000,43⟩,
  ⟨[13,11,10],0x4,0x400000,44⟩,
  ⟨[13,11,11],0x4,0x800000,45⟩,
  ⟨[13,12,6],0x5,0x20400000,47⟩,
  ⟨[13,12,7],0x5,0x40400000,48⟩,
  ⟨[13,12,8],0x5,0x40400000,49⟩,
  ⟨[13,12,9],0x4,0x800000,50⟩,
  ⟨[13,12,10],0x4,0x800000,51⟩,
  ⟨[13,12,11],0x4,0x408000,52⟩,
  ⟨[13,12,12],0x4,0x408000,53⟩,
  ⟨[13,13,6],0x5,0x40408000,55⟩]
def gateData24 : Array RowGate := #[
  ⟨[13,13,7],0x5,0x100808000,56⟩,
  ⟨[13,13,8],0x4,0x808000,57⟩,
  ⟨[13,13,9],0x4,0x808000,58⟩,
  ⟨[13,13,10],0x4,0x408000,59⟩,
  ⟨[13,13,11],0x4,0x808000,60⟩,
  ⟨[13,13,12],0x3,0x8000,61⟩,
  ⟨[13,13,13],0x3,0x10000,62⟩,
  ⟨[14,9,8],0x5,0x20000000,34⟩,
  ⟨[14,9,9],0x5,0x20000000,35⟩,
  ⟨[14,10,7],0x5,0x20400000,36⟩,
  ⟨[14,10,8],0x5,0x20400000,37⟩,
  ⟨[14,10,9],0x5,0x40400000,38⟩,
  ⟨[14,10,10],0x4,0x400000,39⟩,
  ⟨[14,11,6],0x5,0x20400000,40⟩,
  ⟨[14,11,7],0x5,0x40400000,41⟩,
  ⟨[14,11,8],0x5,0x40400000,42⟩]
def gateData25 : Array RowGate := #[
  ⟨[14,11,9],0x4,0x400000,43⟩,
  ⟨[14,11,10],0x4,0x400000,44⟩,
  ⟨[14,11,11],0x4,0x800000,45⟩,
  ⟨[14,12,6],0x5,0x40400000,47⟩,
  ⟨[14,12,7],0x5,0x40800000,48⟩,
  ⟨[14,12,8],0x4,0x400000,49⟩,
  ⟨[14,12,9],0x4,0x808000,50⟩,
  ⟨[14,12,10],0x4,0x800000,51⟩,
  ⟨[14,12,11],0x4,0x808000,52⟩,
  ⟨[14,12,12],0x3,0x8000,53⟩,
  ⟨[14,13,6],0x5,0x40808000,55⟩,
  ⟨[14,13,7],0x4,0x808000,56⟩,
  ⟨[14,13,8],0x4,0x808000,57⟩,
  ⟨[14,13,9],0x4,0x808000,58⟩,
  ⟨[14,13,10],0x4,0x808000,59⟩,
  ⟨[14,13,11],0x3,0x8000,60⟩]
def gateData26 : Array RowGate := #[
  ⟨[14,13,12],0x1,0x0,61⟩,
  ⟨[14,13,13],0x1,0x0,62⟩,
  ⟨[14,14,5],0x1,0x0,63⟩,
  ⟨[14,14,6],0x4,0x2010000,64⟩,
  ⟨[14,14,7],0x4,0x2040000,65⟩,
  ⟨[14,14,8],0x4,0x2010000,66⟩,
  ⟨[14,14,9],0x4,0x2010000,67⟩,
  ⟨[14,14,10],0x3,0x8000,68⟩,
  ⟨[14,14,11],0x1,0x0,69⟩,
  ⟨[14,14,12],0x1,0x0,70⟩,
  ⟨[14,14,13],0x1,0x0,71⟩,
  ⟨[14,14,14],0x1,0x0,72⟩,
  ⟨[14,14,19],0x2,0x200,73⟩,
  ⟨[14,15,18],0x2,0x0,85⟩,
  ⟨[14,16,17],0x2,0x200,98⟩,
  ⟨[15,9,8],0x5,0x20000000,34⟩]
def gateData27 : Array RowGate := #[
  ⟨[15,9,9],0x5,0x20000000,35⟩,
  ⟨[15,10,7],0x5,0x20400000,36⟩,
  ⟨[15,10,8],0x5,0x20400000,37⟩,
  ⟨[15,10,9],0x4,0x400000,38⟩,
  ⟨[15,10,10],0x4,0x400000,39⟩,
  ⟨[15,11,6],0x5,0x20400000,40⟩,
  ⟨[15,11,7],0x5,0x40400000,41⟩,
  ⟨[15,11,8],0x4,0x400000,42⟩,
  ⟨[15,11,9],0x4,0x800000,43⟩,
  ⟨[15,11,10],0x4,0x400000,44⟩,
  ⟨[15,11,11],0x1,0x0,45⟩,
  ⟨[15,12,6],0x5,0x40400000,47⟩,
  ⟨[15,12,7],0x4,0x800000,48⟩,
  ⟨[15,12,8],0x4,0x800000,49⟩,
  ⟨[15,12,9],0x4,0x808000,50⟩,
  ⟨[15,12,10],0x1,0x0,51⟩]
def gateData28 : Array RowGate := #[
  ⟨[15,12,11],0x1,0x0,52⟩,
  ⟨[15,12,12],0x1,0x0,53⟩,
  ⟨[15,13,6],0x4,0x808000,55⟩,
  ⟨[15,13,7],0x4,0x810000,56⟩,
  ⟨[15,13,8],0x4,0x808000,57⟩,
  ⟨[15,13,9],0x1,0x0,58⟩,
  ⟨[15,13,10],0x1,0x0,59⟩,
  ⟨[15,13,11],0x1,0x0,60⟩,
  ⟨[15,13,12],0x1,0x0,61⟩,
  ⟨[15,13,13],0x1,0x0,62⟩,
  ⟨[15,14,5],0x4,0x2010000,63⟩,
  ⟨[15,14,6],0x4,0x2010000,64⟩,
  ⟨[15,14,7],0x4,0x4040000,65⟩,
  ⟨[15,14,8],0x1,0x0,66⟩,
  ⟨[15,14,9],0x1,0x0,67⟩,
  ⟨[15,14,10],0x1,0x0,68⟩]
def gateData29 : Array RowGate := #[
  ⟨[15,14,11],0x1,0x0,69⟩,
  ⟨[15,14,12],0x1,0x0,70⟩,
  ⟨[15,14,13],0x1,0x0,71⟩,
  ⟨[15,14,14],0x1,0x0,72⟩,
  ⟨[15,15,5],0x4,0x4040000,74⟩,
  ⟨[15,15,6],0x4,0x4040000,75⟩,
  ⟨[15,15,7],0x1,0x0,76⟩,
  ⟨[15,15,8],0x1,0x0,77⟩,
  ⟨[15,15,9],0x1,0x0,78⟩,
  ⟨[15,15,10],0x1,0x0,79⟩,
  ⟨[15,15,11],0x1,0x0,80⟩,
  ⟨[15,15,12],0x1,0x0,81⟩,
  ⟨[15,15,13],0x1,0x0,82⟩,
  ⟨[15,15,14],0x1,0x0,83⟩,
  ⟨[15,15,15],0x1,0x0,84⟩,
  ⟨[16,9,8],0x5,0x20000000,34⟩]
def gateData30 : Array RowGate := #[
  ⟨[16,9,9],0x4,0x400000,35⟩,
  ⟨[16,10,7],0x5,0x40400000,36⟩,
  ⟨[16,10,8],0x4,0x400000,37⟩,
  ⟨[16,10,9],0x1,0x0,38⟩,
  ⟨[16,10,10],0x1,0x0,39⟩,
  ⟨[16,11,6],0x5,0x40400000,40⟩,
  ⟨[16,11,7],0x4,0x400000,41⟩,
  ⟨[16,11,8],0x1,0x0,42⟩,
  ⟨[16,11,9],0x1,0x0,43⟩,
  ⟨[16,11,10],0x1,0x0,44⟩,
  ⟨[16,11,11],0x1,0x0,45⟩,
  ⟨[16,12,6],0x4,0x400000,47⟩,
  ⟨[16,12,7],0x1,0x0,48⟩,
  ⟨[16,12,8],0x1,0x0,49⟩,
  ⟨[16,12,9],0x1,0x0,50⟩,
  ⟨[16,12,10],0x1,0x0,51⟩]
def gateData31 : Array RowGate := #[
  ⟨[16,12,11],0x1,0x0,52⟩,
  ⟨[16,12,12],0x1,0x0,53⟩,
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
def gateData32 : Array RowGate := #[
  ⟨[16,14,11],0x1,0x0,69⟩,
  ⟨[16,14,12],0x1,0x0,70⟩,
  ⟨[16,14,13],0x1,0x0,71⟩,
  ⟨[16,14,14],0x1,0x0,72⟩,
  ⟨[16,15,5],0x1,0x0,74⟩,
  ⟨[16,15,6],0x1,0x0,75⟩,
  ⟨[16,15,7],0x1,0x0,76⟩,
  ⟨[16,15,8],0x1,0x0,77⟩,
  ⟨[16,15,9],0x1,0x0,78⟩,
  ⟨[16,15,10],0x1,0x0,79⟩,
  ⟨[16,15,11],0x1,0x0,80⟩,
  ⟨[16,15,12],0x1,0x0,81⟩,
  ⟨[16,15,13],0x1,0x0,82⟩,
  ⟨[16,15,14],0x1,0x0,83⟩,
  ⟨[16,15,15],0x1,0x0,84⟩,
  ⟨[16,16,5],0x1,0x0,86⟩]
def gateData33 : Array RowGate := #[
  ⟨[16,16,6],0x1,0x0,87⟩,
  ⟨[16,16,7],0x1,0x0,88⟩,
  ⟨[16,16,8],0x1,0x0,89⟩,
  ⟨[16,16,9],0x1,0x0,90⟩,
  ⟨[16,16,10],0x1,0x0,91⟩,
  ⟨[16,16,11],0x1,0x0,92⟩,
  ⟨[16,16,12],0x1,0x0,93⟩,
  ⟨[16,16,13],0x1,0x0,94⟩,
  ⟨[16,16,14],0x1,0x0,95⟩,
  ⟨[16,16,15],0x1,0x0,96⟩,
  ⟨[16,16,16],0x1,0x0,97⟩,
  ⟨[17,9,8],0x1,0x0,34⟩,
  ⟨[17,9,9],0x1,0x0,35⟩,
  ⟨[17,10,7],0x1,0x0,36⟩,
  ⟨[17,10,8],0x1,0x0,37⟩,
  ⟨[17,10,9],0x1,0x0,38⟩]
def gateData34 : Array RowGate := #[
  ⟨[17,10,10],0x1,0x0,39⟩,
  ⟨[17,11,6],0x1,0x0,40⟩,
  ⟨[17,11,7],0x1,0x0,41⟩,
  ⟨[17,11,8],0x1,0x0,42⟩,
  ⟨[17,11,9],0x1,0x0,43⟩,
  ⟨[17,11,10],0x1,0x0,44⟩,
  ⟨[17,11,11],0x1,0x0,45⟩,
  ⟨[17,12,6],0x1,0x0,47⟩,
  ⟨[17,12,7],0x1,0x0,48⟩,
  ⟨[17,12,8],0x1,0x0,49⟩,
  ⟨[17,12,9],0x1,0x0,50⟩,
  ⟨[17,12,10],0x1,0x0,51⟩,
  ⟨[17,12,11],0x1,0x0,52⟩,
  ⟨[17,12,12],0x1,0x0,53⟩,
  ⟨[17,13,6],0x1,0x0,55⟩,
  ⟨[17,13,7],0x1,0x0,56⟩]
def gateData35 : Array RowGate := #[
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
  ⟨[17,14,13],0x1,0x0,71⟩,
  ⟨[17,14,14],0x1,0x0,72⟩]
def gateData36 : Array RowGate := #[
  ⟨[17,15,5],0x1,0x0,74⟩,
  ⟨[17,15,6],0x1,0x0,75⟩,
  ⟨[17,15,7],0x1,0x0,76⟩,
  ⟨[17,15,8],0x1,0x0,77⟩,
  ⟨[17,15,9],0x1,0x0,78⟩,
  ⟨[17,15,10],0x1,0x0,79⟩,
  ⟨[17,15,11],0x1,0x0,80⟩,
  ⟨[17,15,12],0x1,0x0,81⟩,
  ⟨[17,15,13],0x1,0x0,82⟩,
  ⟨[17,15,14],0x1,0x0,83⟩,
  ⟨[17,15,15],0x1,0x0,84⟩,
  ⟨[17,16,5],0x1,0x0,86⟩,
  ⟨[17,16,6],0x1,0x0,87⟩,
  ⟨[17,16,7],0x1,0x0,88⟩,
  ⟨[17,16,8],0x1,0x0,89⟩,
  ⟨[17,16,9],0x1,0x0,90⟩]
def gateData37 : Array RowGate := #[
  ⟨[17,16,10],0x1,0x0,91⟩,
  ⟨[17,16,11],0x1,0x0,92⟩,
  ⟨[17,16,12],0x1,0x0,93⟩,
  ⟨[17,16,13],0x1,0x0,94⟩,
  ⟨[17,16,14],0x1,0x0,95⟩,
  ⟨[17,16,15],0x1,0x0,96⟩,
  ⟨[17,16,16],0x1,0x0,97⟩,
  ⟨[17,17,4],0x1,0x0,99⟩,
  ⟨[17,17,5],0x1,0x0,100⟩,
  ⟨[17,17,6],0x1,0x0,101⟩,
  ⟨[17,17,7],0x1,0x0,102⟩,
  ⟨[17,17,8],0x1,0x0,103⟩,
  ⟨[17,17,9],0x1,0x0,104⟩,
  ⟨[17,17,10],0x1,0x0,105⟩,
  ⟨[17,17,11],0x1,0x0,106⟩,
  ⟨[17,17,12],0x1,0x0,107⟩]
def gateData38 : Array RowGate := #[
  ⟨[17,17,13],0x1,0x0,108⟩,
  ⟨[17,17,14],0x1,0x0,109⟩,
  ⟨[17,17,15],0x1,0x0,110⟩,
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
  ⟨[18,12,6],0x1,0x0,47⟩]
def gateData39 : Array RowGate := #[
  ⟨[18,12,7],0x1,0x0,48⟩,
  ⟨[18,12,8],0x1,0x0,49⟩,
  ⟨[18,12,9],0x1,0x0,50⟩,
  ⟨[18,12,10],0x1,0x0,51⟩,
  ⟨[18,12,11],0x1,0x0,52⟩,
  ⟨[18,12,12],0x1,0x0,53⟩,
  ⟨[18,13,6],0x1,0x0,55⟩,
  ⟨[18,13,7],0x1,0x0,56⟩,
  ⟨[18,13,8],0x1,0x0,57⟩,
  ⟨[18,13,9],0x1,0x0,58⟩,
  ⟨[18,13,10],0x1,0x0,59⟩,
  ⟨[18,13,11],0x1,0x0,60⟩,
  ⟨[18,13,12],0x1,0x0,61⟩,
  ⟨[18,13,13],0x1,0x0,62⟩,
  ⟨[18,14,5],0x1,0x0,63⟩,
  ⟨[18,14,6],0x1,0x0,64⟩]
def gateData40 : Array RowGate := #[
  ⟨[18,14,7],0x1,0x0,65⟩,
  ⟨[18,14,8],0x1,0x0,66⟩,
  ⟨[18,14,9],0x1,0x0,67⟩,
  ⟨[18,14,10],0x1,0x0,68⟩,
  ⟨[18,14,11],0x1,0x0,69⟩,
  ⟨[18,14,12],0x1,0x0,70⟩,
  ⟨[18,14,13],0x1,0x0,71⟩,
  ⟨[18,14,14],0x1,0x0,72⟩,
  ⟨[18,15,5],0x1,0x0,74⟩,
  ⟨[18,15,6],0x1,0x0,75⟩,
  ⟨[18,15,7],0x1,0x0,76⟩,
  ⟨[18,15,8],0x1,0x0,77⟩,
  ⟨[18,15,9],0x1,0x0,78⟩,
  ⟨[18,15,10],0x1,0x0,79⟩,
  ⟨[18,15,11],0x1,0x0,80⟩,
  ⟨[18,15,12],0x1,0x0,81⟩]
def gateData41 : Array RowGate := #[
  ⟨[18,15,13],0x1,0x0,82⟩,
  ⟨[18,15,14],0x1,0x0,83⟩,
  ⟨[18,15,15],0x1,0x0,84⟩,
  ⟨[18,16,5],0x1,0x0,86⟩,
  ⟨[18,16,6],0x1,0x0,87⟩,
  ⟨[18,16,7],0x1,0x0,88⟩,
  ⟨[18,16,8],0x1,0x0,89⟩,
  ⟨[18,16,9],0x1,0x0,90⟩,
  ⟨[18,16,10],0x1,0x0,91⟩,
  ⟨[18,16,11],0x1,0x0,92⟩,
  ⟨[18,16,12],0x1,0x0,93⟩,
  ⟨[18,16,13],0x1,0x0,94⟩,
  ⟨[18,16,14],0x1,0x0,95⟩,
  ⟨[18,17,4],0x1,0x0,99⟩,
  ⟨[18,17,5],0x1,0x0,100⟩,
  ⟨[18,17,6],0x1,0x0,101⟩]
def gateData42 : Array RowGate := #[
  ⟨[18,17,7],0x1,0x0,102⟩,
  ⟨[18,17,8],0x1,0x0,103⟩,
  ⟨[18,17,9],0x1,0x0,104⟩,
  ⟨[18,17,10],0x1,0x0,105⟩,
  ⟨[18,17,11],0x1,0x0,106⟩,
  ⟨[18,17,12],0x1,0x0,107⟩,
  ⟨[18,17,13],0x1,0x0,108⟩,
  ⟨[18,18,4],0x1,0x0,113⟩,
  ⟨[18,18,5],0x1,0x0,114⟩,
  ⟨[18,18,6],0x1,0x0,115⟩,
  ⟨[18,18,7],0x1,0x0,116⟩,
  ⟨[18,18,8],0x1,0x0,117⟩,
  ⟨[18,18,9],0x1,0x0,118⟩,
  ⟨[18,18,10],0x1,0x0,119⟩,
  ⟨[18,18,11],0x1,0x0,120⟩,
  ⟨[18,18,12],0x1,0x0,121⟩]
def gateData43 : Array RowGate := #[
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
  ⟨[19,12,6],0x1,0x0,47⟩,
  ⟨[19,12,7],0x1,0x0,48⟩,
  ⟨[19,12,8],0x1,0x0,49⟩,
  ⟨[19,12,9],0x1,0x0,50⟩]
def gateData44 : Array RowGate := #[
  ⟨[19,12,10],0x1,0x0,51⟩,
  ⟨[19,12,11],0x1,0x0,52⟩,
  ⟨[19,12,12],0x1,0x0,53⟩,
  ⟨[19,13,6],0x1,0x0,55⟩,
  ⟨[19,13,7],0x1,0x0,56⟩,
  ⟨[19,13,8],0x1,0x0,57⟩,
  ⟨[19,13,9],0x1,0x0,58⟩,
  ⟨[19,13,10],0x1,0x0,59⟩,
  ⟨[19,13,11],0x1,0x0,60⟩,
  ⟨[19,13,12],0x1,0x0,61⟩,
  ⟨[19,13,13],0x1,0x0,62⟩,
  ⟨[19,14,5],0x1,0x0,63⟩,
  ⟨[19,14,6],0x1,0x0,64⟩,
  ⟨[19,14,7],0x1,0x0,65⟩,
  ⟨[19,14,8],0x1,0x0,66⟩,
  ⟨[19,14,9],0x1,0x0,67⟩]
def gateData45 : Array RowGate := #[
  ⟨[19,14,10],0x1,0x0,68⟩,
  ⟨[19,14,11],0x1,0x0,69⟩,
  ⟨[19,14,12],0x1,0x0,70⟩,
  ⟨[19,14,13],0x1,0x0,71⟩,
  ⟨[19,14,14],0x1,0x0,72⟩,
  ⟨[19,15,5],0x1,0x0,74⟩,
  ⟨[19,15,6],0x1,0x0,75⟩,
  ⟨[19,15,7],0x1,0x0,76⟩,
  ⟨[19,15,8],0x1,0x0,77⟩,
  ⟨[19,15,9],0x1,0x0,78⟩,
  ⟨[19,15,10],0x1,0x0,79⟩,
  ⟨[19,15,11],0x1,0x0,80⟩,
  ⟨[19,15,12],0x1,0x0,81⟩,
  ⟨[19,15,13],0x1,0x0,82⟩,
  ⟨[19,16,5],0x1,0x0,86⟩,
  ⟨[19,16,6],0x1,0x0,87⟩]
def gateData46 : Array RowGate := #[
  ⟨[19,16,7],0x1,0x0,88⟩,
  ⟨[19,16,8],0x1,0x0,89⟩,
  ⟨[19,16,9],0x1,0x0,90⟩,
  ⟨[19,16,10],0x1,0x0,91⟩,
  ⟨[19,16,11],0x1,0x0,92⟩,
  ⟨[19,16,12],0x1,0x0,93⟩,
  ⟨[19,17,4],0x1,0x0,99⟩,
  ⟨[19,17,5],0x1,0x0,100⟩,
  ⟨[19,17,6],0x1,0x0,101⟩,
  ⟨[19,17,7],0x1,0x0,102⟩,
  ⟨[19,17,8],0x1,0x0,103⟩,
  ⟨[19,17,9],0x1,0x0,104⟩,
  ⟨[19,17,10],0x1,0x0,105⟩,
  ⟨[19,17,11],0x1,0x0,106⟩,
  ⟨[19,18,4],0x1,0x0,113⟩,
  ⟨[19,18,5],0x1,0x0,114⟩]
def gateData47 : Array RowGate := #[
  ⟨[19,18,6],0x1,0x0,115⟩,
  ⟨[19,18,7],0x1,0x0,116⟩,
  ⟨[19,18,8],0x1,0x0,117⟩,
  ⟨[19,18,9],0x1,0x0,118⟩,
  ⟨[19,18,10],0x1,0x0,119⟩,
  ⟨[19,19,4],0x1,0x0,128⟩,
  ⟨[19,19,5],0x1,0x0,129⟩,
  ⟨[19,19,6],0x1,0x0,130⟩,
  ⟨[19,19,7],0x1,0x0,131⟩,
  ⟨[19,19,8],0x1,0x0,132⟩,
  ⟨[19,19,9],0x1,0x0,133⟩,
  ⟨[20,9,8],0x1,0x0,34⟩,
  ⟨[20,9,9],0x1,0x0,35⟩,
  ⟨[20,10,7],0x1,0x0,36⟩,
  ⟨[20,10,8],0x1,0x0,37⟩,
  ⟨[20,10,9],0x1,0x0,38⟩]
def gateData48 : Array RowGate := #[
  ⟨[20,10,10],0x1,0x0,39⟩,
  ⟨[20,11,6],0x1,0x0,40⟩,
  ⟨[20,11,7],0x1,0x0,41⟩,
  ⟨[20,11,8],0x1,0x0,42⟩,
  ⟨[20,11,9],0x1,0x0,43⟩,
  ⟨[20,11,10],0x1,0x0,44⟩,
  ⟨[20,11,11],0x1,0x0,45⟩,
  ⟨[20,12,6],0x1,0x0,47⟩,
  ⟨[20,12,7],0x1,0x0,48⟩,
  ⟨[20,12,8],0x1,0x0,49⟩,
  ⟨[20,12,9],0x1,0x0,50⟩,
  ⟨[20,12,10],0x1,0x0,51⟩,
  ⟨[20,12,11],0x1,0x0,52⟩,
  ⟨[20,12,12],0x1,0x0,53⟩,
  ⟨[20,13,6],0x1,0x0,55⟩,
  ⟨[20,13,7],0x1,0x0,56⟩]
def gateData49 : Array RowGate := #[
  ⟨[20,13,8],0x1,0x0,57⟩,
  ⟨[20,13,9],0x1,0x0,58⟩,
  ⟨[20,13,10],0x1,0x0,59⟩,
  ⟨[20,13,11],0x1,0x0,60⟩,
  ⟨[20,13,12],0x1,0x0,61⟩,
  ⟨[20,13,13],0x1,0x0,62⟩,
  ⟨[20,14,5],0x1,0x0,63⟩,
  ⟨[20,14,6],0x1,0x0,64⟩,
  ⟨[20,14,7],0x1,0x0,65⟩,
  ⟨[20,14,8],0x1,0x0,66⟩,
  ⟨[20,14,9],0x1,0x0,67⟩,
  ⟨[20,14,10],0x1,0x0,68⟩,
  ⟨[20,14,11],0x1,0x0,69⟩,
  ⟨[20,14,12],0x1,0x0,70⟩,
  ⟨[20,15,5],0x1,0x0,74⟩,
  ⟨[20,15,6],0x1,0x0,75⟩]
def gateData50 : Array RowGate := #[
  ⟨[20,15,7],0x1,0x0,76⟩,
  ⟨[20,15,8],0x1,0x0,77⟩,
  ⟨[20,15,9],0x1,0x0,78⟩,
  ⟨[20,15,10],0x1,0x0,79⟩,
  ⟨[20,15,11],0x1,0x0,80⟩,
  ⟨[20,16,5],0x1,0x0,86⟩,
  ⟨[20,16,6],0x1,0x0,87⟩,
  ⟨[20,16,7],0x1,0x0,88⟩,
  ⟨[20,16,8],0x1,0x0,89⟩,
  ⟨[20,16,9],0x1,0x0,90⟩,
  ⟨[20,16,10],0x1,0x0,91⟩,
  ⟨[20,17,4],0x1,0x0,99⟩,
  ⟨[20,17,5],0x1,0x0,100⟩,
  ⟨[20,17,6],0x1,0x0,101⟩,
  ⟨[20,17,7],0x1,0x0,102⟩,
  ⟨[20,17,8],0x1,0x0,103⟩]
def gateData51 : Array RowGate := #[
  ⟨[20,17,9],0x1,0x0,104⟩,
  ⟨[20,18,4],0x1,0x0,113⟩,
  ⟨[20,18,5],0x1,0x0,114⟩,
  ⟨[20,18,6],0x1,0x0,115⟩,
  ⟨[20,18,7],0x1,0x0,116⟩,
  ⟨[20,18,8],0x1,0x0,117⟩,
  ⟨[20,19,4],0x1,0x0,128⟩,
  ⟨[20,19,5],0x1,0x0,129⟩,
  ⟨[20,19,6],0x1,0x0,130⟩,
  ⟨[20,19,7],0x1,0x0,131⟩,
  ⟨[20,20,4],0x1,0x0,144⟩,
  ⟨[20,20,5],0x1,0x0,145⟩,
  ⟨[20,20,6],0x1,0x0,146⟩,
  ⟨[21,9,8],0x1,0x0,34⟩,
  ⟨[21,9,9],0x1,0x0,35⟩,
  ⟨[21,10,7],0x1,0x0,36⟩]
def gateData52 : Array RowGate := #[
  ⟨[21,10,8],0x1,0x0,37⟩,
  ⟨[21,10,9],0x1,0x0,38⟩,
  ⟨[21,10,10],0x1,0x0,39⟩,
  ⟨[21,11,6],0x1,0x0,40⟩,
  ⟨[21,11,7],0x1,0x0,41⟩,
  ⟨[21,11,8],0x1,0x0,42⟩,
  ⟨[21,11,9],0x1,0x0,43⟩,
  ⟨[21,11,10],0x1,0x0,44⟩,
  ⟨[21,11,11],0x1,0x0,45⟩,
  ⟨[21,12,6],0x1,0x0,47⟩,
  ⟨[21,12,7],0x1,0x0,48⟩,
  ⟨[21,12,8],0x1,0x0,49⟩,
  ⟨[21,12,9],0x1,0x0,50⟩,
  ⟨[21,12,10],0x1,0x0,51⟩,
  ⟨[21,12,11],0x1,0x0,52⟩,
  ⟨[21,12,12],0x1,0x0,53⟩]
def gateData53 : Array RowGate := #[
  ⟨[21,13,6],0x1,0x0,55⟩,
  ⟨[21,13,7],0x1,0x0,56⟩,
  ⟨[21,13,8],0x1,0x0,57⟩,
  ⟨[21,13,9],0x1,0x0,58⟩,
  ⟨[21,13,10],0x1,0x0,59⟩,
  ⟨[21,13,11],0x1,0x0,60⟩,
  ⟨[21,14,5],0x1,0x0,63⟩,
  ⟨[21,14,6],0x1,0x0,64⟩,
  ⟨[21,14,7],0x1,0x0,65⟩,
  ⟨[21,14,8],0x1,0x0,66⟩,
  ⟨[21,14,9],0x1,0x0,67⟩,
  ⟨[21,14,10],0x1,0x0,68⟩,
  ⟨[21,15,5],0x1,0x0,74⟩,
  ⟨[21,15,6],0x1,0x0,75⟩,
  ⟨[21,15,7],0x1,0x0,76⟩,
  ⟨[21,15,8],0x1,0x0,77⟩]
def gateData54 : Array RowGate := #[
  ⟨[21,15,9],0x1,0x0,78⟩,
  ⟨[21,16,5],0x1,0x0,86⟩,
  ⟨[21,16,6],0x1,0x0,87⟩,
  ⟨[21,16,7],0x1,0x0,88⟩,
  ⟨[21,16,8],0x1,0x0,89⟩,
  ⟨[21,17,4],0x1,0x0,99⟩,
  ⟨[21,17,5],0x1,0x0,100⟩,
  ⟨[21,17,6],0x1,0x0,101⟩,
  ⟨[21,17,7],0x1,0x0,102⟩,
  ⟨[21,18,4],0x1,0x0,113⟩,
  ⟨[21,18,5],0x1,0x0,114⟩,
  ⟨[21,18,6],0x1,0x0,115⟩,
  ⟨[21,19,4],0x1,0x0,128⟩,
  ⟨[21,19,5],0x1,0x0,129⟩,
  ⟨[21,20,4],0x1,0x0,144⟩,
  ⟨[22,9,8],0x1,0x0,34⟩]
def gateData55 : Array RowGate := #[
  ⟨[22,9,9],0x1,0x0,35⟩,
  ⟨[22,10,7],0x1,0x0,36⟩,
  ⟨[22,10,8],0x1,0x0,37⟩,
  ⟨[22,10,9],0x1,0x0,38⟩,
  ⟨[22,10,10],0x1,0x0,39⟩,
  ⟨[22,11,6],0x1,0x0,40⟩,
  ⟨[22,11,7],0x1,0x0,41⟩,
  ⟨[22,11,8],0x1,0x0,42⟩,
  ⟨[22,11,9],0x1,0x0,43⟩,
  ⟨[22,11,10],0x1,0x0,44⟩,
  ⟨[22,11,11],0x1,0x0,45⟩,
  ⟨[22,12,6],0x1,0x0,47⟩,
  ⟨[22,12,7],0x1,0x0,48⟩,
  ⟨[22,12,8],0x1,0x0,49⟩,
  ⟨[22,12,9],0x1,0x0,50⟩,
  ⟨[22,12,10],0x1,0x0,51⟩]
def gateData56 : Array RowGate := #[
  ⟨[22,13,6],0x1,0x0,55⟩,
  ⟨[22,13,7],0x1,0x0,56⟩,
  ⟨[22,13,8],0x1,0x0,57⟩,
  ⟨[22,13,9],0x1,0x0,58⟩,
  ⟨[22,14,5],0x1,0x0,63⟩,
  ⟨[22,14,6],0x1,0x0,64⟩,
  ⟨[22,14,7],0x1,0x0,65⟩,
  ⟨[22,14,8],0x1,0x0,66⟩,
  ⟨[22,15,5],0x1,0x0,74⟩,
  ⟨[22,15,6],0x1,0x0,75⟩,
  ⟨[22,15,7],0x1,0x0,76⟩,
  ⟨[22,16,5],0x1,0x0,86⟩,
  ⟨[22,16,6],0x1,0x0,87⟩,
  ⟨[22,17,4],0x1,0x0,99⟩,
  ⟨[22,17,5],0x1,0x0,100⟩,
  ⟨[22,18,4],0x1,0x0,113⟩]
def gateData57 : Array RowGate := #[
  ⟨[22,22,22],0x1,0x0,198⟩,
  ⟨[23,9,8],0x1,0x0,34⟩,
  ⟨[23,9,9],0x1,0x0,35⟩,
  ⟨[23,10,7],0x1,0x0,36⟩,
  ⟨[23,10,8],0x1,0x0,37⟩,
  ⟨[23,10,9],0x1,0x0,38⟩,
  ⟨[23,10,10],0x1,0x0,39⟩,
  ⟨[23,11,6],0x1,0x0,40⟩,
  ⟨[23,11,7],0x1,0x0,41⟩,
  ⟨[23,11,8],0x1,0x0,42⟩,
  ⟨[23,11,9],0x1,0x0,43⟩,
  ⟨[23,12,6],0x1,0x0,47⟩,
  ⟨[23,12,7],0x1,0x0,48⟩,
  ⟨[23,12,8],0x1,0x0,49⟩,
  ⟨[23,13,6],0x1,0x0,55⟩,
  ⟨[23,13,7],0x1,0x0,56⟩]
def gateData58 : Array RowGate := #[
  ⟨[23,14,5],0x1,0x0,63⟩,
  ⟨[23,14,6],0x1,0x0,64⟩,
  ⟨[23,15,5],0x1,0x0,74⟩,
  ⟨[23,22,21],0x1,0x0,197⟩,
  ⟨[23,23,20],0x1,0x0,216⟩,
  ⟨[24,9,8],0x1,0x0,34⟩,
  ⟨[24,9,9],0x1,0x0,35⟩,
  ⟨[24,10,7],0x1,0x0,36⟩,
  ⟨[24,10,8],0x1,0x0,37⟩,
  ⟨[24,11,6],0x1,0x0,40⟩,
  ⟨[24,11,7],0x1,0x0,41⟩,
  ⟨[24,12,6],0x1,0x0,47⟩,
  ⟨[24,21,21],0x1,0x0,178⟩,
  ⟨[24,22,20],0x1,0x0,196⟩,
  ⟨[24,23,19],0x1,0x0,215⟩,
  ⟨[24,24,18],0x1,0x0,232⟩]
def gateData59 : Array RowGate := #[
  ⟨[25,21,20],0x1,0x0,177⟩,
  ⟨[25,22,19],0x1,0x0,195⟩,
  ⟨[25,23,18],0x1,0x0,214⟩,
  ⟨[25,24,17],0x1,0x0,231⟩,
  ⟨[25,25,16],0x1,0x0,246⟩,
  ⟨[26,20,20],0x1,0x0,160⟩,
  ⟨[26,21,19],0x1,0x0,176⟩,
  ⟨[26,22,18],0x1,0x0,194⟩,
  ⟨[26,23,17],0x1,0x0,213⟩,
  ⟨[26,24,16],0x1,0x0,230⟩,
  ⟨[26,25,15],0x1,0x0,245⟩,
  ⟨[26,26,14],0x1,0x0,258⟩,
  ⟨[27,20,19],0x1,0x0,159⟩,
  ⟨[27,21,18],0x1,0x0,175⟩,
  ⟨[27,22,17],0x1,0x0,193⟩,
  ⟨[27,23,16],0x1,0x0,212⟩]
def gateData60 : Array RowGate := #[
  ⟨[27,24,15],0x1,0x0,229⟩,
  ⟨[27,25,14],0x1,0x0,244⟩,
  ⟨[27,26,13],0x1,0x0,257⟩,
  ⟨[27,27,12],0x1,0x0,268⟩,
  ⟨[28,19,19],0x1,0x0,143⟩,
  ⟨[28,20,18],0x1,0x0,158⟩,
  ⟨[28,21,17],0x1,0x0,174⟩,
  ⟨[28,22,16],0x1,0x0,192⟩,
  ⟨[28,23,15],0x1,0x0,211⟩,
  ⟨[28,24,14],0x1,0x0,228⟩,
  ⟨[28,25,13],0x1,0x0,243⟩,
  ⟨[28,26,12],0x1,0x0,256⟩,
  ⟨[28,27,11],0x1,0x0,267⟩,
  ⟨[28,28,10],0x1,0x0,276⟩,
  ⟨[29,19,18],0x1,0x0,142⟩,
  ⟨[29,20,17],0x1,0x0,157⟩]
def gateData61 : Array RowGate := #[
  ⟨[29,21,16],0x1,0x0,173⟩,
  ⟨[29,22,15],0x1,0x0,191⟩,
  ⟨[29,23,14],0x1,0x0,210⟩,
  ⟨[29,24,13],0x1,0x0,227⟩,
  ⟨[29,25,12],0x1,0x0,242⟩,
  ⟨[29,26,11],0x1,0x0,255⟩,
  ⟨[29,27,10],0x1,0x0,266⟩,
  ⟨[29,28,9],0x1,0x0,275⟩,
  ⟨[29,29,8],0x1,0x0,282⟩,
  ⟨[30,18,18],0x1,0x0,127⟩,
  ⟨[30,19,17],0x1,0x0,141⟩,
  ⟨[30,20,16],0x1,0x0,156⟩,
  ⟨[30,21,15],0x1,0x0,172⟩,
  ⟨[30,22,14],0x1,0x0,190⟩,
  ⟨[30,23,13],0x1,0x0,209⟩,
  ⟨[30,24,12],0x1,0x0,226⟩]
def gateData62 : Array RowGate := #[
  ⟨[30,25,11],0x1,0x0,241⟩,
  ⟨[30,26,10],0x1,0x0,254⟩,
  ⟨[30,27,9],0x1,0x0,265⟩,
  ⟨[30,28,8],0x1,0x0,274⟩,
  ⟨[30,29,7],0x1,0x0,281⟩,
  ⟨[30,30,6],0x1,0x0,286⟩,
  ⟨[31,18,17],0x1,0x0,126⟩,
  ⟨[31,19,16],0x1,0x0,140⟩,
  ⟨[31,20,15],0x1,0x0,155⟩,
  ⟨[31,21,14],0x1,0x0,171⟩,
  ⟨[31,22,13],0x1,0x0,189⟩,
  ⟨[31,23,12],0x1,0x0,208⟩,
  ⟨[31,24,11],0x1,0x0,225⟩,
  ⟨[31,25,10],0x1,0x0,240⟩,
  ⟨[31,26,9],0x1,0x0,253⟩,
  ⟨[31,27,8],0x1,0x0,264⟩]
def gateData63 : Array RowGate := #[
  ⟨[31,28,7],0x1,0x0,273⟩,
  ⟨[31,29,6],0x1,0x0,280⟩,
  ⟨[31,30,5],0x1,0x0,285⟩,
  ⟨[31,31,4],0x1,0x0,288⟩,
  ⟨[32,17,17],0x1,0x0,112⟩,
  ⟨[32,18,16],0x1,0x0,125⟩,
  ⟨[32,19,15],0x1,0x0,139⟩,
  ⟨[32,20,14],0x1,0x0,154⟩,
  ⟨[32,21,13],0x1,0x0,170⟩,
  ⟨[32,22,12],0x1,0x0,188⟩,
  ⟨[32,23,11],0x1,0x0,207⟩,
  ⟨[32,24,10],0x1,0x0,224⟩,
  ⟨[32,25,9],0x1,0x0,239⟩,
  ⟨[32,26,8],0x1,0x0,252⟩,
  ⟨[32,27,7],0x1,0x0,263⟩,
  ⟨[32,28,6],0x1,0x0,272⟩]
def gateData64 : Array RowGate := #[
  ⟨[32,29,5],0x1,0x0,279⟩,
  ⟨[32,30,4],0x1,0x0,284⟩,
  ⟨[32,31,3],0x1,0x0,287⟩,
  ⟨[33,17,16],0x1,0x0,111⟩,
  ⟨[33,18,15],0x1,0x0,124⟩,
  ⟨[33,19,14],0x1,0x0,138⟩,
  ⟨[33,20,13],0x1,0x0,153⟩,
  ⟨[33,21,12],0x1,0x0,169⟩,
  ⟨[33,22,11],0x1,0x0,187⟩,
  ⟨[33,23,10],0x1,0x0,206⟩,
  ⟨[33,24,9],0x1,0x0,223⟩,
  ⟨[33,25,8],0x1,0x0,238⟩,
  ⟨[33,26,7],0x1,0x0,251⟩,
  ⟨[33,27,6],0x1,0x0,262⟩,
  ⟨[33,28,5],0x1,0x0,271⟩,
  ⟨[33,29,4],0x1,0x0,278⟩]
def gateData65 : Array RowGate := #[
  ⟨[33,30,3],0x1,0x0,283⟩,
  ⟨[34,16,16],0x1,0x0,97⟩,
  ⟨[34,17,15],0x1,0x0,110⟩,
  ⟨[34,18,14],0x1,0x0,123⟩,
  ⟨[34,19,13],0x1,0x0,137⟩,
  ⟨[34,20,12],0x1,0x0,152⟩,
  ⟨[34,21,11],0x1,0x0,168⟩,
  ⟨[34,22,10],0x1,0x0,186⟩,
  ⟨[34,23,9],0x1,0x0,205⟩,
  ⟨[34,24,8],0x1,0x0,222⟩,
  ⟨[34,25,7],0x1,0x0,237⟩,
  ⟨[34,26,6],0x1,0x0,250⟩,
  ⟨[34,27,5],0x1,0x0,261⟩,
  ⟨[34,28,4],0x1,0x0,270⟩,
  ⟨[34,29,3],0x1,0x0,277⟩,
  ⟨[35,16,15],0x1,0x0,96⟩]
def gateData66 : Array RowGate := #[
  ⟨[35,17,14],0x1,0x0,109⟩,
  ⟨[35,18,13],0x1,0x0,122⟩,
  ⟨[35,19,12],0x1,0x0,136⟩,
  ⟨[35,20,11],0x1,0x0,151⟩,
  ⟨[35,21,10],0x1,0x0,167⟩,
  ⟨[35,22,9],0x1,0x0,185⟩,
  ⟨[35,23,8],0x1,0x0,204⟩,
  ⟨[35,24,7],0x1,0x0,221⟩,
  ⟨[35,25,6],0x1,0x0,236⟩,
  ⟨[35,26,5],0x1,0x0,249⟩,
  ⟨[35,27,4],0x1,0x0,260⟩,
  ⟨[35,28,3],0x1,0x0,269⟩,
  ⟨[36,15,15],0x1,0x0,84⟩,
  ⟨[36,16,14],0x1,0x0,95⟩,
  ⟨[36,17,13],0x1,0x0,108⟩,
  ⟨[36,18,12],0x1,0x0,121⟩]
def gateData67 : Array RowGate := #[
  ⟨[36,19,11],0x1,0x0,135⟩,
  ⟨[36,20,10],0x1,0x0,150⟩,
  ⟨[36,21,9],0x1,0x0,166⟩,
  ⟨[36,22,8],0x1,0x0,184⟩,
  ⟨[36,23,7],0x1,0x0,203⟩,
  ⟨[36,24,6],0x1,0x0,220⟩,
  ⟨[36,25,5],0x1,0x0,235⟩,
  ⟨[36,26,4],0x1,0x0,248⟩,
  ⟨[36,27,3],0x1,0x0,259⟩,
  ⟨[37,15,14],0x1,0x0,83⟩,
  ⟨[37,16,13],0x1,0x0,94⟩,
  ⟨[37,17,12],0x1,0x0,107⟩,
  ⟨[37,18,11],0x1,0x0,120⟩,
  ⟨[37,19,10],0x1,0x0,134⟩,
  ⟨[37,20,9],0x1,0x0,149⟩,
  ⟨[37,21,8],0x1,0x0,165⟩]
def gateData68 : Array RowGate := #[
  ⟨[37,22,7],0x1,0x0,183⟩,
  ⟨[37,23,6],0x1,0x0,202⟩,
  ⟨[37,24,5],0x1,0x0,219⟩,
  ⟨[37,25,4],0x1,0x0,234⟩,
  ⟨[37,26,3],0x1,0x0,247⟩,
  ⟨[38,14,14],0x1,0x0,72⟩,
  ⟨[38,15,13],0x1,0x0,82⟩,
  ⟨[38,16,12],0x1,0x0,93⟩,
  ⟨[38,17,11],0x1,0x0,106⟩,
  ⟨[38,18,10],0x1,0x0,119⟩,
  ⟨[38,19,9],0x1,0x0,133⟩,
  ⟨[38,20,8],0x1,0x0,148⟩,
  ⟨[38,21,7],0x1,0x0,164⟩,
  ⟨[38,22,6],0x1,0x0,182⟩,
  ⟨[38,23,5],0x1,0x0,201⟩,
  ⟨[38,24,4],0x1,0x0,218⟩]
def gateData69 : Array RowGate := #[
  ⟨[38,25,3],0x1,0x0,233⟩,
  ⟨[39,14,13],0x1,0x0,71⟩,
  ⟨[39,15,12],0x1,0x0,81⟩,
  ⟨[39,16,11],0x1,0x0,92⟩,
  ⟨[39,17,10],0x1,0x0,105⟩,
  ⟨[39,18,9],0x1,0x0,118⟩,
  ⟨[39,19,8],0x1,0x0,132⟩,
  ⟨[39,20,7],0x1,0x0,147⟩,
  ⟨[39,21,6],0x1,0x0,163⟩,
  ⟨[39,22,5],0x1,0x0,181⟩,
  ⟨[39,23,4],0x1,0x0,200⟩,
  ⟨[39,24,3],0x1,0x0,217⟩,
  ⟨[40,13,13],0x1,0x0,62⟩,
  ⟨[40,14,12],0x1,0x0,70⟩,
  ⟨[40,15,11],0x1,0x0,80⟩,
  ⟨[40,16,10],0x1,0x0,91⟩]
def gateData70 : Array RowGate := #[
  ⟨[40,17,9],0x1,0x0,104⟩,
  ⟨[40,18,8],0x1,0x0,117⟩,
  ⟨[40,19,7],0x1,0x0,131⟩,
  ⟨[40,20,6],0x1,0x0,146⟩,
  ⟨[40,21,5],0x1,0x0,162⟩,
  ⟨[40,22,4],0x1,0x0,180⟩,
  ⟨[40,23,3],0x1,0x0,199⟩,
  ⟨[41,13,12],0x1,0x0,61⟩,
  ⟨[41,14,11],0x1,0x0,69⟩,
  ⟨[41,15,10],0x1,0x0,79⟩,
  ⟨[41,16,9],0x1,0x0,90⟩,
  ⟨[41,17,8],0x1,0x0,103⟩,
  ⟨[41,18,7],0x1,0x0,116⟩,
  ⟨[41,19,6],0x1,0x0,130⟩,
  ⟨[41,20,5],0x1,0x0,145⟩,
  ⟨[41,21,4],0x1,0x0,161⟩]
def gateData71 : Array RowGate := #[
  ⟨[41,22,3],0x1,0x0,179⟩,
  ⟨[42,12,12],0x1,0x0,53⟩,
  ⟨[42,13,11],0x1,0x0,60⟩,
  ⟨[42,14,10],0x1,0x0,68⟩,
  ⟨[42,15,9],0x1,0x0,78⟩,
  ⟨[42,16,8],0x1,0x0,89⟩,
  ⟨[42,17,7],0x1,0x0,102⟩,
  ⟨[42,18,6],0x1,0x0,115⟩,
  ⟨[42,19,5],0x1,0x0,129⟩,
  ⟨[42,20,4],0x1,0x0,144⟩,
  ⟨[43,12,11],0x1,0x0,52⟩,
  ⟨[43,13,10],0x1,0x0,59⟩,
  ⟨[43,14,9],0x1,0x0,67⟩,
  ⟨[43,15,8],0x1,0x0,77⟩,
  ⟨[43,16,7],0x1,0x0,88⟩,
  ⟨[43,17,6],0x1,0x0,101⟩]
def gateData72 : Array RowGate := #[
  ⟨[43,18,5],0x1,0x0,114⟩,
  ⟨[43,19,4],0x1,0x0,128⟩,
  ⟨[44,11,11],0x1,0x0,45⟩,
  ⟨[44,12,10],0x1,0x0,51⟩,
  ⟨[44,13,9],0x1,0x0,58⟩,
  ⟨[44,14,8],0x1,0x0,66⟩,
  ⟨[44,15,7],0x1,0x0,76⟩,
  ⟨[44,16,6],0x1,0x0,87⟩,
  ⟨[44,17,5],0x1,0x0,100⟩,
  ⟨[44,18,4],0x1,0x0,113⟩,
  ⟨[45,11,10],0x1,0x0,44⟩,
  ⟨[45,12,9],0x1,0x0,50⟩,
  ⟨[45,13,8],0x1,0x0,57⟩,
  ⟨[45,14,7],0x1,0x0,65⟩,
  ⟨[45,15,6],0x1,0x0,75⟩,
  ⟨[45,16,5],0x1,0x0,86⟩]
def gateData73 : Array RowGate := #[
  ⟨[45,17,4],0x1,0x0,99⟩,
  ⟨[46,10,10],0x1,0x0,39⟩,
  ⟨[46,11,9],0x1,0x0,43⟩,
  ⟨[46,12,8],0x1,0x0,49⟩,
  ⟨[46,13,7],0x1,0x0,56⟩,
  ⟨[46,14,6],0x1,0x0,64⟩,
  ⟨[46,15,5],0x1,0x0,74⟩,
  ⟨[47,10,9],0x1,0x0,38⟩,
  ⟨[47,11,8],0x1,0x0,42⟩,
  ⟨[47,12,7],0x1,0x0,48⟩,
  ⟨[47,13,6],0x1,0x0,55⟩,
  ⟨[47,14,5],0x1,0x0,63⟩,
  ⟨[48,9,9],0x1,0x0,35⟩,
  ⟨[48,10,8],0x1,0x0,37⟩,
  ⟨[48,11,7],0x1,0x0,41⟩,
  ⟨[48,12,6],0x1,0x0,47⟩]
def gateData74 : Array RowGate := #[
  ⟨[49,9,8],0x1,0x0,34⟩,
  ⟨[49,10,7],0x1,0x0,36⟩,
  ⟨[49,11,6],0x1,0x0,40⟩,
  ⟨[9,9,9,8],0x85,0x151f00000000000000000000000000040400000,321⟩,
  ⟨[9,9,9,9],0x45,0x1f00000000000000000000000000040808000,322⟩,
  ⟨[10,9,9,8],0x45,0x1f00000000000000000000000000180408000,321⟩,
  ⟨[10,9,9,9],0x4,0x808000,322⟩,
  ⟨[10,10,9,8],0x4,0x808000,323⟩,
  ⟨[10,10,9,9],0x3,0x8000,324⟩,
  ⟨[10,10,10,7],0x4,0x810000,325⟩,
  ⟨[10,10,10,8],0x3,0x8000,326⟩,
  ⟨[10,10,10,9],0x3,0x10000,327⟩,
  ⟨[10,10,10,10],0x3,0x8000,328⟩,
  ⟨[11,9,9,8],0x4,0x408000,321⟩,
  ⟨[11,9,9,9],0x3,0x8000,322⟩,
  ⟨[11,10,9,8],0x3,0x8000,323⟩]
def gateData75 : Array RowGate := #[
  ⟨[11,10,9,9],0x3,0x8000,324⟩,
  ⟨[11,10,10,7],0x3,0x10000,325⟩,
  ⟨[11,10,10,8],0x3,0x8000,326⟩,
  ⟨[11,10,10,9],0x3,0x10000,327⟩,
  ⟨[11,10,10,10],0x3,0x10000,328⟩,
  ⟨[11,11,9,8],0x3,0x10000,329⟩,
  ⟨[11,11,9,9],0x3,0x10000,330⟩,
  ⟨[11,11,10,7],0x3,0x10000,331⟩,
  ⟨[11,11,10,8],0x3,0x10000,332⟩,
  ⟨[11,11,10,9],0x3,0x10100,333⟩,
  ⟨[11,11,10,10],0x3,0x10000,334⟩,
  ⟨[11,11,11,6],0x3,0x10100,335⟩,
  ⟨[11,11,11,7],0x3,0x10100,336⟩,
  ⟨[11,11,11,8],0x3,0x10100,337⟩,
  ⟨[11,11,11,9],0x1,0x0,338⟩,
  ⟨[11,11,11,10],0x3,0x8000,339⟩]
def gateData76 : Array RowGate := #[
  ⟨[11,11,11,11],0x2,0x100,340⟩,
  ⟨[11,11,11,13],0x2,0x100,341⟩,
  ⟨[11,11,12,12],0x2,0x100,342⟩,
  ⟨[11,12,12,14],0x2,0x100,362⟩,
  ⟨[11,12,13,13],0x2,0x100,363⟩,
  ⟨[12,9,9,8],0x3,0x8000,321⟩,
  ⟨[12,9,9,9],0x3,0x8000,322⟩,
  ⟨[12,10,9,8],0x3,0x8000,323⟩,
  ⟨[12,10,9,9],0x3,0x8000,324⟩,
  ⟨[12,10,10,7],0x3,0x10000,325⟩,
  ⟨[12,10,10,8],0x3,0x8000,326⟩,
  ⟨[12,10,10,9],0x3,0x10000,327⟩,
  ⟨[12,10,10,10],0x3,0x10000,328⟩,
  ⟨[12,11,9,8],0x3,0x10000,329⟩,
  ⟨[12,11,9,9],0x3,0x10000,330⟩,
  ⟨[12,11,10,7],0x3,0x10000,331⟩]
def gateData77 : Array RowGate := #[
  ⟨[12,11,10,8],0x3,0x10000,332⟩,
  ⟨[12,11,10,9],0x3,0x10100,333⟩,
  ⟨[12,11,10,10],0x1,0x0,334⟩,
  ⟨[12,11,11,6],0x1,0x0,335⟩,
  ⟨[12,11,11,7],0x3,0x10100,336⟩,
  ⟨[12,11,11,8],0x3,0x10100,337⟩,
  ⟨[12,11,11,9],0x1,0x0,338⟩,
  ⟨[12,11,11,10],0x1,0x0,339⟩,
  ⟨[12,11,11,11],0x1,0x0,340⟩,
  ⟨[12,12,9,8],0x3,0x10000,343⟩,
  ⟨[12,12,9,9],0x3,0x10100,344⟩,
  ⟨[12,12,10,7],0x3,0x10100,345⟩,
  ⟨[12,12,10,8],0x3,0x10100,346⟩,
  ⟨[12,12,10,9],0x1,0x0,347⟩,
  ⟨[12,12,10,10],0x1,0x0,348⟩,
  ⟨[12,12,11,6],0x3,0x10100,349⟩]
def gateData78 : Array RowGate := #[
  ⟨[12,12,11,7],0x3,0x10100,350⟩,
  ⟨[12,12,11,8],0x1,0x0,351⟩,
  ⟨[12,12,11,9],0x1,0x0,352⟩,
  ⟨[12,12,11,10],0x1,0x0,353⟩,
  ⟨[12,12,11,11],0x1,0x0,354⟩,
  ⟨[12,12,12,6],0x3,0x10100,355⟩,
  ⟨[12,12,12,7],0x1,0x0,356⟩,
  ⟨[12,12,12,8],0x1,0x0,357⟩,
  ⟨[12,12,12,9],0x1,0x0,358⟩,
  ⟨[12,12,12,10],0x1,0x0,359⟩,
  ⟨[12,12,12,11],0x1,0x0,360⟩,
  ⟨[12,12,12,12],0x1,0x0,361⟩,
  ⟨[13,9,9,8],0x3,0x8000,321⟩,
  ⟨[13,9,9,9],0x3,0x10000,322⟩,
  ⟨[13,10,9,8],0x3,0x10000,323⟩,
  ⟨[13,10,9,9],0x1,0x0,324⟩]
def gateData79 : Array RowGate := #[
  ⟨[13,10,10,7],0x3,0x10000,325⟩,
  ⟨[13,10,10,8],0x1,0x0,326⟩,
  ⟨[13,10,10,9],0x1,0x0,327⟩,
  ⟨[13,10,10,10],0x1,0x0,328⟩,
  ⟨[13,11,9,8],0x1,0x0,329⟩,
  ⟨[13,11,9,9],0x1,0x0,330⟩,
  ⟨[13,11,10,7],0x1,0x0,331⟩,
  ⟨[13,11,10,8],0x1,0x0,332⟩,
  ⟨[13,11,10,9],0x1,0x0,333⟩,
  ⟨[13,11,10,10],0x1,0x0,334⟩,
  ⟨[13,11,11,6],0x1,0x0,335⟩,
  ⟨[13,11,11,7],0x1,0x0,336⟩,
  ⟨[13,11,11,8],0x1,0x0,337⟩,
  ⟨[13,11,11,9],0x1,0x0,338⟩,
  ⟨[13,11,11,10],0x1,0x0,339⟩,
  ⟨[13,11,11,11],0x1,0x0,340⟩]
def gateData80 : Array RowGate := #[
  ⟨[13,12,9,8],0x1,0x0,343⟩,
  ⟨[13,12,9,9],0x1,0x0,344⟩,
  ⟨[13,12,10,7],0x1,0x0,345⟩,
  ⟨[13,12,10,8],0x1,0x0,346⟩,
  ⟨[13,12,10,9],0x1,0x0,347⟩,
  ⟨[13,12,10,10],0x1,0x0,348⟩,
  ⟨[13,12,11,6],0x1,0x0,349⟩,
  ⟨[13,12,11,7],0x1,0x0,350⟩,
  ⟨[13,12,11,8],0x1,0x0,351⟩,
  ⟨[13,12,11,9],0x1,0x0,352⟩,
  ⟨[13,12,11,10],0x1,0x0,353⟩,
  ⟨[13,12,11,11],0x1,0x0,354⟩,
  ⟨[13,12,12,6],0x1,0x0,355⟩,
  ⟨[13,12,12,7],0x1,0x0,356⟩,
  ⟨[13,12,12,8],0x1,0x0,357⟩,
  ⟨[13,12,12,9],0x1,0x0,358⟩]
def gateData81 : Array RowGate := #[
  ⟨[13,12,12,10],0x1,0x0,359⟩,
  ⟨[13,12,12,11],0x1,0x0,360⟩,
  ⟨[13,12,12,12],0x1,0x0,361⟩,
  ⟨[13,13,9,8],0x1,0x0,364⟩,
  ⟨[13,13,9,9],0x1,0x0,365⟩,
  ⟨[13,13,10,7],0x1,0x0,366⟩,
  ⟨[13,13,10,8],0x1,0x0,367⟩,
  ⟨[13,13,10,9],0x1,0x0,368⟩,
  ⟨[13,13,10,10],0x1,0x0,369⟩,
  ⟨[13,13,11,6],0x1,0x0,370⟩,
  ⟨[13,13,11,7],0x1,0x0,371⟩,
  ⟨[13,13,11,8],0x1,0x0,372⟩,
  ⟨[13,13,11,9],0x1,0x0,373⟩,
  ⟨[13,13,11,10],0x1,0x0,374⟩,
  ⟨[13,13,11,11],0x1,0x0,375⟩,
  ⟨[13,13,12,6],0x1,0x0,376⟩]
def gateData82 : Array RowGate := #[
  ⟨[13,13,12,7],0x1,0x0,377⟩,
  ⟨[13,13,12,8],0x1,0x0,378⟩,
  ⟨[13,13,12,9],0x1,0x0,379⟩,
  ⟨[13,13,12,10],0x1,0x0,380⟩,
  ⟨[13,13,12,11],0x1,0x0,381⟩,
  ⟨[13,13,12,12],0x1,0x0,382⟩,
  ⟨[13,13,13,6],0x1,0x0,383⟩,
  ⟨[13,13,13,7],0x1,0x0,384⟩,
  ⟨[13,13,13,8],0x1,0x0,385⟩,
  ⟨[13,13,13,9],0x1,0x0,386⟩,
  ⟨[13,13,13,10],0x1,0x0,387⟩,
  ⟨[13,13,13,11],0x1,0x0,388⟩,
  ⟨[13,13,13,12],0x1,0x0,389⟩,
  ⟨[13,13,13,13],0x1,0x0,390⟩,
  ⟨[14,9,9,8],0x1,0x0,321⟩,
  ⟨[14,9,9,9],0x1,0x0,322⟩]
def gateData83 : Array RowGate := #[
  ⟨[14,10,9,8],0x1,0x0,323⟩,
  ⟨[14,10,9,9],0x1,0x0,324⟩,
  ⟨[14,10,10,7],0x1,0x0,325⟩,
  ⟨[14,10,10,8],0x1,0x0,326⟩,
  ⟨[14,10,10,9],0x1,0x0,327⟩,
  ⟨[14,10,10,10],0x1,0x0,328⟩,
  ⟨[14,11,9,8],0x1,0x0,329⟩,
  ⟨[14,11,9,9],0x1,0x0,330⟩,
  ⟨[14,11,10,7],0x1,0x0,331⟩,
  ⟨[14,11,10,8],0x1,0x0,332⟩,
  ⟨[14,11,10,9],0x1,0x0,333⟩,
  ⟨[14,11,10,10],0x1,0x0,334⟩,
  ⟨[14,11,11,6],0x1,0x0,335⟩,
  ⟨[14,11,11,7],0x1,0x0,336⟩,
  ⟨[14,11,11,8],0x1,0x0,337⟩,
  ⟨[14,11,11,9],0x1,0x0,338⟩]
def gateData84 : Array RowGate := #[
  ⟨[14,11,11,10],0x1,0x0,339⟩,
  ⟨[14,11,11,11],0x1,0x0,340⟩,
  ⟨[14,12,9,8],0x1,0x0,343⟩,
  ⟨[14,12,9,9],0x1,0x0,344⟩,
  ⟨[14,12,10,7],0x1,0x0,345⟩,
  ⟨[14,12,10,8],0x1,0x0,346⟩,
  ⟨[14,12,10,9],0x1,0x0,347⟩,
  ⟨[14,12,10,10],0x1,0x0,348⟩,
  ⟨[14,12,11,6],0x1,0x0,349⟩,
  ⟨[14,12,11,7],0x1,0x0,350⟩,
  ⟨[14,12,11,8],0x1,0x0,351⟩,
  ⟨[14,12,11,9],0x1,0x0,352⟩,
  ⟨[14,12,11,10],0x1,0x0,353⟩,
  ⟨[14,12,11,11],0x1,0x0,354⟩,
  ⟨[14,12,12,6],0x1,0x0,355⟩,
  ⟨[14,12,12,7],0x1,0x0,356⟩]
def gateData85 : Array RowGate := #[
  ⟨[14,12,12,8],0x1,0x0,357⟩,
  ⟨[14,12,12,9],0x1,0x0,358⟩,
  ⟨[14,12,12,10],0x1,0x0,359⟩,
  ⟨[14,12,12,11],0x1,0x0,360⟩,
  ⟨[14,12,12,12],0x1,0x0,361⟩,
  ⟨[14,13,9,8],0x1,0x0,364⟩,
  ⟨[14,13,9,9],0x1,0x0,365⟩,
  ⟨[14,13,10,7],0x1,0x0,366⟩,
  ⟨[14,13,10,8],0x1,0x0,367⟩,
  ⟨[14,13,10,9],0x1,0x0,368⟩,
  ⟨[14,13,10,10],0x1,0x0,369⟩,
  ⟨[14,13,11,6],0x1,0x0,370⟩,
  ⟨[14,13,11,7],0x1,0x0,371⟩,
  ⟨[14,13,11,8],0x1,0x0,372⟩,
  ⟨[14,13,11,9],0x1,0x0,373⟩,
  ⟨[14,13,11,10],0x1,0x0,374⟩]
def gateData86 : Array RowGate := #[
  ⟨[14,13,11,11],0x1,0x0,375⟩,
  ⟨[14,13,12,6],0x1,0x0,376⟩,
  ⟨[14,13,12,7],0x1,0x0,377⟩,
  ⟨[14,13,12,8],0x1,0x0,378⟩,
  ⟨[14,13,12,9],0x1,0x0,379⟩,
  ⟨[14,13,12,10],0x1,0x0,380⟩,
  ⟨[14,13,12,11],0x1,0x0,381⟩,
  ⟨[14,13,12,12],0x1,0x0,382⟩,
  ⟨[14,13,13,6],0x1,0x0,383⟩,
  ⟨[14,13,13,7],0x1,0x0,384⟩,
  ⟨[14,13,13,8],0x1,0x0,385⟩,
  ⟨[14,13,13,9],0x1,0x0,386⟩,
  ⟨[14,13,13,10],0x1,0x0,387⟩,
  ⟨[14,13,13,11],0x1,0x0,388⟩,
  ⟨[14,13,13,12],0x1,0x0,389⟩,
  ⟨[14,14,9,8],0x1,0x0,391⟩]
def gateData87 : Array RowGate := #[
  ⟨[14,14,9,9],0x1,0x0,392⟩,
  ⟨[14,14,10,7],0x1,0x0,393⟩,
  ⟨[14,14,10,8],0x1,0x0,394⟩,
  ⟨[14,14,10,9],0x1,0x0,395⟩,
  ⟨[14,14,10,10],0x1,0x0,396⟩,
  ⟨[14,14,11,6],0x1,0x0,397⟩,
  ⟨[14,14,11,7],0x1,0x0,398⟩,
  ⟨[14,14,11,8],0x1,0x0,399⟩,
  ⟨[14,14,11,9],0x1,0x0,400⟩,
  ⟨[14,14,11,10],0x1,0x0,401⟩,
  ⟨[14,14,11,11],0x1,0x0,402⟩,
  ⟨[14,14,12,6],0x1,0x0,403⟩,
  ⟨[14,14,12,7],0x1,0x0,404⟩,
  ⟨[14,14,12,8],0x1,0x0,405⟩,
  ⟨[14,14,12,9],0x1,0x0,406⟩,
  ⟨[14,14,12,10],0x1,0x0,407⟩]
def gateData88 : Array RowGate := #[
  ⟨[14,14,12,11],0x1,0x0,408⟩,
  ⟨[14,14,12,12],0x1,0x0,409⟩,
  ⟨[14,14,13,6],0x1,0x0,410⟩,
  ⟨[14,14,13,7],0x1,0x0,411⟩,
  ⟨[14,14,13,8],0x1,0x0,412⟩,
  ⟨[14,14,13,9],0x1,0x0,413⟩,
  ⟨[14,14,13,10],0x1,0x0,414⟩,
  ⟨[14,14,13,11],0x1,0x0,415⟩,
  ⟨[14,14,14,6],0x1,0x0,419⟩,
  ⟨[14,14,14,7],0x1,0x0,420⟩,
  ⟨[14,14,14,8],0x1,0x0,421⟩,
  ⟨[14,14,14,9],0x1,0x0,422⟩,
  ⟨[14,14,14,10],0x1,0x0,423⟩,
  ⟨[14,14,14,19],0x1,0x0,428⟩,
  ⟨[14,14,15,18],0x1,0x0,429⟩,
  ⟨[14,14,16,17],0x1,0x0,430⟩]
def gateData89 : Array RowGate := #[
  ⟨[15,9,9,8],0x1,0x0,321⟩,
  ⟨[15,9,9,9],0x1,0x0,322⟩,
  ⟨[15,10,9,8],0x1,0x0,323⟩,
  ⟨[15,10,9,9],0x1,0x0,324⟩,
  ⟨[15,10,10,7],0x1,0x0,325⟩,
  ⟨[15,10,10,8],0x1,0x0,326⟩,
  ⟨[15,10,10,9],0x1,0x0,327⟩,
  ⟨[15,10,10,10],0x1,0x0,328⟩,
  ⟨[15,11,9,8],0x1,0x0,329⟩,
  ⟨[15,11,9,9],0x1,0x0,330⟩,
  ⟨[15,11,10,7],0x1,0x0,331⟩,
  ⟨[15,11,10,8],0x1,0x0,332⟩,
  ⟨[15,11,10,9],0x1,0x0,333⟩,
  ⟨[15,11,10,10],0x1,0x0,334⟩,
  ⟨[15,11,11,6],0x1,0x0,335⟩,
  ⟨[15,11,11,7],0x1,0x0,336⟩]
def gateData90 : Array RowGate := #[
  ⟨[15,11,11,8],0x1,0x0,337⟩,
  ⟨[15,11,11,9],0x1,0x0,338⟩,
  ⟨[15,11,11,10],0x1,0x0,339⟩,
  ⟨[15,11,11,11],0x1,0x0,340⟩,
  ⟨[15,12,9,8],0x1,0x0,343⟩,
  ⟨[15,12,9,9],0x1,0x0,344⟩,
  ⟨[15,12,10,7],0x1,0x0,345⟩,
  ⟨[15,12,10,8],0x1,0x0,346⟩,
  ⟨[15,12,10,9],0x1,0x0,347⟩,
  ⟨[15,12,10,10],0x1,0x0,348⟩,
  ⟨[15,12,11,6],0x1,0x0,349⟩,
  ⟨[15,12,11,7],0x1,0x0,350⟩,
  ⟨[15,12,11,8],0x1,0x0,351⟩,
  ⟨[15,12,11,9],0x1,0x0,352⟩,
  ⟨[15,12,11,10],0x1,0x0,353⟩,
  ⟨[15,12,11,11],0x1,0x0,354⟩]
def gateData91 : Array RowGate := #[
  ⟨[15,12,12,6],0x1,0x0,355⟩,
  ⟨[15,12,12,7],0x1,0x0,356⟩,
  ⟨[15,12,12,8],0x1,0x0,357⟩,
  ⟨[15,12,12,9],0x1,0x0,358⟩,
  ⟨[15,12,12,10],0x1,0x0,359⟩,
  ⟨[15,12,12,11],0x1,0x0,360⟩,
  ⟨[15,12,12,12],0x1,0x0,361⟩,
  ⟨[15,13,9,8],0x1,0x0,364⟩,
  ⟨[15,13,9,9],0x1,0x0,365⟩,
  ⟨[15,13,10,7],0x1,0x0,366⟩,
  ⟨[15,13,10,8],0x1,0x0,367⟩,
  ⟨[15,13,10,9],0x1,0x0,368⟩,
  ⟨[15,13,10,10],0x1,0x0,369⟩,
  ⟨[15,13,11,6],0x1,0x0,370⟩,
  ⟨[15,13,11,7],0x1,0x0,371⟩,
  ⟨[15,13,11,8],0x1,0x0,372⟩]
def gateData92 : Array RowGate := #[
  ⟨[15,13,11,9],0x1,0x0,373⟩,
  ⟨[15,13,11,10],0x1,0x0,374⟩,
  ⟨[15,13,11,11],0x1,0x0,375⟩,
  ⟨[15,13,12,6],0x1,0x0,376⟩,
  ⟨[15,13,12,7],0x1,0x0,377⟩,
  ⟨[15,13,12,8],0x1,0x0,378⟩,
  ⟨[15,13,12,9],0x1,0x0,379⟩,
  ⟨[15,13,12,10],0x1,0x0,380⟩,
  ⟨[15,13,12,11],0x1,0x0,381⟩,
  ⟨[15,13,13,6],0x1,0x0,383⟩,
  ⟨[15,13,13,7],0x1,0x0,384⟩,
  ⟨[15,13,13,8],0x1,0x0,385⟩,
  ⟨[15,13,13,9],0x1,0x0,386⟩,
  ⟨[15,13,13,10],0x1,0x0,387⟩,
  ⟨[15,14,9,8],0x1,0x0,391⟩,
  ⟨[15,14,9,9],0x1,0x0,392⟩]
def gateData93 : Array RowGate := #[
  ⟨[15,14,10,7],0x1,0x0,393⟩,
  ⟨[15,14,10,8],0x1,0x0,394⟩,
  ⟨[15,14,10,9],0x1,0x0,395⟩,
  ⟨[15,14,10,10],0x1,0x0,396⟩,
  ⟨[15,14,11,6],0x1,0x0,397⟩,
  ⟨[15,14,11,7],0x1,0x0,398⟩,
  ⟨[15,14,11,8],0x1,0x0,399⟩,
  ⟨[15,14,11,9],0x1,0x0,400⟩,
  ⟨[15,14,11,10],0x1,0x0,401⟩,
  ⟨[15,14,11,11],0x1,0x0,402⟩,
  ⟨[15,14,12,6],0x1,0x0,403⟩,
  ⟨[15,14,12,7],0x1,0x0,404⟩,
  ⟨[15,14,12,8],0x1,0x0,405⟩,
  ⟨[15,14,12,9],0x1,0x0,406⟩,
  ⟨[15,14,12,10],0x1,0x0,407⟩,
  ⟨[15,14,13,6],0x1,0x0,410⟩]
def gateData94 : Array RowGate := #[
  ⟨[15,14,13,7],0x1,0x0,411⟩,
  ⟨[15,14,13,8],0x1,0x0,412⟩,
  ⟨[15,14,13,9],0x1,0x0,413⟩,
  ⟨[15,14,14,6],0x1,0x0,419⟩,
  ⟨[15,14,14,7],0x1,0x0,420⟩,
  ⟨[15,14,14,8],0x1,0x0,421⟩,
  ⟨[15,15,9,8],0x1,0x0,431⟩,
  ⟨[15,15,9,9],0x1,0x0,432⟩,
  ⟨[15,15,10,7],0x1,0x0,433⟩,
  ⟨[15,15,10,8],0x1,0x0,434⟩,
  ⟨[15,15,10,9],0x1,0x0,435⟩,
  ⟨[15,15,10,10],0x1,0x0,436⟩,
  ⟨[15,15,11,6],0x1,0x0,437⟩,
  ⟨[15,15,11,7],0x1,0x0,438⟩,
  ⟨[15,15,11,8],0x1,0x0,439⟩,
  ⟨[15,15,11,9],0x1,0x0,440⟩]
def gateData95 : Array RowGate := #[
  ⟨[15,15,11,10],0x1,0x0,441⟩,
  ⟨[15,15,12,6],0x1,0x0,443⟩,
  ⟨[15,15,12,7],0x1,0x0,444⟩,
  ⟨[15,15,12,8],0x1,0x0,445⟩,
  ⟨[15,15,12,9],0x1,0x0,446⟩,
  ⟨[15,15,13,6],0x1,0x0,450⟩,
  ⟨[15,15,13,7],0x1,0x0,451⟩,
  ⟨[15,15,13,8],0x1,0x0,452⟩,
  ⟨[15,15,14,5],0x1,0x0,458⟩,
  ⟨[15,15,14,6],0x1,0x0,459⟩,
  ⟨[15,15,14,7],0x1,0x0,460⟩,
  ⟨[15,15,15,5],0x1,0x0,468⟩,
  ⟨[15,15,15,6],0x1,0x0,469⟩,
  ⟨[16,9,9,8],0x1,0x0,321⟩,
  ⟨[16,9,9,9],0x1,0x0,322⟩,
  ⟨[16,10,9,8],0x1,0x0,323⟩]
def gateData96 : Array RowGate := #[
  ⟨[16,10,9,9],0x1,0x0,324⟩,
  ⟨[16,10,10,7],0x1,0x0,325⟩,
  ⟨[16,10,10,8],0x1,0x0,326⟩,
  ⟨[16,10,10,9],0x1,0x0,327⟩,
  ⟨[16,10,10,10],0x1,0x0,328⟩,
  ⟨[16,11,9,8],0x1,0x0,329⟩,
  ⟨[16,11,9,9],0x1,0x0,330⟩,
  ⟨[16,11,10,7],0x1,0x0,331⟩,
  ⟨[16,11,10,8],0x1,0x0,332⟩,
  ⟨[16,11,10,9],0x1,0x0,333⟩,
  ⟨[16,11,10,10],0x1,0x0,334⟩,
  ⟨[16,11,11,6],0x1,0x0,335⟩,
  ⟨[16,11,11,7],0x1,0x0,336⟩,
  ⟨[16,11,11,8],0x1,0x0,337⟩,
  ⟨[16,11,11,9],0x1,0x0,338⟩,
  ⟨[16,11,11,10],0x1,0x0,339⟩]
def gateData97 : Array RowGate := #[
  ⟨[16,11,11,11],0x1,0x0,340⟩,
  ⟨[16,12,9,8],0x1,0x0,343⟩,
  ⟨[16,12,9,9],0x1,0x0,344⟩,
  ⟨[16,12,10,7],0x1,0x0,345⟩,
  ⟨[16,12,10,8],0x1,0x0,346⟩,
  ⟨[16,12,10,9],0x1,0x0,347⟩,
  ⟨[16,12,10,10],0x1,0x0,348⟩,
  ⟨[16,12,11,6],0x1,0x0,349⟩,
  ⟨[16,12,11,7],0x1,0x0,350⟩,
  ⟨[16,12,11,8],0x1,0x0,351⟩,
  ⟨[16,12,11,9],0x1,0x0,352⟩,
  ⟨[16,12,11,10],0x1,0x0,353⟩,
  ⟨[16,12,11,11],0x1,0x0,354⟩,
  ⟨[16,12,12,6],0x1,0x0,355⟩,
  ⟨[16,12,12,7],0x1,0x0,356⟩,
  ⟨[16,12,12,8],0x1,0x0,357⟩]
def gateData98 : Array RowGate := #[
  ⟨[16,12,12,9],0x1,0x0,358⟩,
  ⟨[16,12,12,10],0x1,0x0,359⟩,
  ⟨[16,13,9,8],0x1,0x0,364⟩,
  ⟨[16,13,9,9],0x1,0x0,365⟩,
  ⟨[16,13,10,7],0x1,0x0,366⟩,
  ⟨[16,13,10,8],0x1,0x0,367⟩,
  ⟨[16,13,10,9],0x1,0x0,368⟩,
  ⟨[16,13,10,10],0x1,0x0,369⟩,
  ⟨[16,13,11,6],0x1,0x0,370⟩,
  ⟨[16,13,11,7],0x1,0x0,371⟩,
  ⟨[16,13,11,8],0x1,0x0,372⟩,
  ⟨[16,13,11,9],0x1,0x0,373⟩,
  ⟨[16,13,11,10],0x1,0x0,374⟩,
  ⟨[16,13,12,6],0x1,0x0,376⟩,
  ⟨[16,13,12,7],0x1,0x0,377⟩,
  ⟨[16,13,12,8],0x1,0x0,378⟩]
def gateData99 : Array RowGate := #[
  ⟨[16,13,12,9],0x1,0x0,379⟩,
  ⟨[16,13,13,6],0x1,0x0,383⟩,
  ⟨[16,13,13,7],0x1,0x0,384⟩,
  ⟨[16,13,13,8],0x1,0x0,385⟩,
  ⟨[16,14,9,8],0x1,0x0,391⟩,
  ⟨[16,14,9,9],0x1,0x0,392⟩,
  ⟨[16,14,10,7],0x1,0x0,393⟩,
  ⟨[16,14,10,8],0x1,0x0,394⟩,
  ⟨[16,14,10,9],0x1,0x0,395⟩,
  ⟨[16,14,10,10],0x1,0x0,396⟩,
  ⟨[16,14,11,6],0x1,0x0,397⟩,
  ⟨[16,14,11,7],0x1,0x0,398⟩,
  ⟨[16,14,11,8],0x1,0x0,399⟩,
  ⟨[16,14,11,9],0x1,0x0,400⟩,
  ⟨[16,14,12,6],0x1,0x0,403⟩,
  ⟨[16,14,12,7],0x1,0x0,404⟩]
def gateData100 : Array RowGate := #[
  ⟨[16,14,12,8],0x1,0x0,405⟩,
  ⟨[16,14,13,6],0x1,0x0,410⟩,
  ⟨[16,14,13,7],0x1,0x0,411⟩,
  ⟨[16,14,14,6],0x1,0x0,419⟩,
  ⟨[16,15,9,8],0x1,0x0,431⟩,
  ⟨[16,15,9,9],0x1,0x0,432⟩,
  ⟨[16,15,10,7],0x1,0x0,433⟩,
  ⟨[16,15,10,8],0x1,0x0,434⟩,
  ⟨[16,15,10,9],0x1,0x0,435⟩,
  ⟨[16,15,11,6],0x1,0x0,437⟩,
  ⟨[16,15,11,7],0x1,0x0,438⟩,
  ⟨[16,15,11,8],0x1,0x0,439⟩,
  ⟨[16,15,12,6],0x1,0x0,443⟩,
  ⟨[16,15,12,7],0x1,0x0,444⟩,
  ⟨[16,15,13,6],0x1,0x0,450⟩,
  ⟨[16,15,14,5],0x1,0x0,458⟩]
def gateData101 : Array RowGate := #[
  ⟨[16,16,9,8],0x1,0x0,479⟩,
  ⟨[16,16,9,9],0x1,0x0,480⟩,
  ⟨[16,16,10,7],0x1,0x0,481⟩,
  ⟨[16,16,10,8],0x1,0x0,482⟩,
  ⟨[16,16,11,6],0x1,0x0,485⟩,
  ⟨[16,16,11,7],0x1,0x0,486⟩,
  ⟨[16,16,12,6],0x1,0x0,491⟩,
  ⟨[17,9,9,8],0x1,0x0,321⟩,
  ⟨[17,9,9,9],0x1,0x0,322⟩,
  ⟨[17,10,9,8],0x1,0x0,323⟩,
  ⟨[17,10,9,9],0x1,0x0,324⟩,
  ⟨[17,10,10,7],0x1,0x0,325⟩,
  ⟨[17,10,10,8],0x1,0x0,326⟩,
  ⟨[17,10,10,9],0x1,0x0,327⟩,
  ⟨[17,10,10,10],0x1,0x0,328⟩,
  ⟨[17,11,9,8],0x1,0x0,329⟩]
def gateData102 : Array RowGate := #[
  ⟨[17,11,9,9],0x1,0x0,330⟩,
  ⟨[17,11,10,7],0x1,0x0,331⟩,
  ⟨[17,11,10,8],0x1,0x0,332⟩,
  ⟨[17,11,10,9],0x1,0x0,333⟩,
  ⟨[17,11,10,10],0x1,0x0,334⟩,
  ⟨[17,11,11,6],0x1,0x0,335⟩,
  ⟨[17,11,11,7],0x1,0x0,336⟩,
  ⟨[17,11,11,8],0x1,0x0,337⟩,
  ⟨[17,11,11,9],0x1,0x0,338⟩,
  ⟨[17,11,11,10],0x1,0x0,339⟩,
  ⟨[17,12,9,8],0x1,0x0,343⟩,
  ⟨[17,12,9,9],0x1,0x0,344⟩,
  ⟨[17,12,10,7],0x1,0x0,345⟩,
  ⟨[17,12,10,8],0x1,0x0,346⟩,
  ⟨[17,12,10,9],0x1,0x0,347⟩,
  ⟨[17,12,10,10],0x1,0x0,348⟩]
def gateData103 : Array RowGate := #[
  ⟨[17,12,11,6],0x1,0x0,349⟩,
  ⟨[17,12,11,7],0x1,0x0,350⟩,
  ⟨[17,12,11,8],0x1,0x0,351⟩,
  ⟨[17,12,11,9],0x1,0x0,352⟩,
  ⟨[17,12,12,6],0x1,0x0,355⟩,
  ⟨[17,12,12,7],0x1,0x0,356⟩,
  ⟨[17,12,12,8],0x1,0x0,357⟩,
  ⟨[17,13,9,8],0x1,0x0,364⟩,
  ⟨[17,13,9,9],0x1,0x0,365⟩,
  ⟨[17,13,10,7],0x1,0x0,366⟩,
  ⟨[17,13,10,8],0x1,0x0,367⟩,
  ⟨[17,13,10,9],0x1,0x0,368⟩,
  ⟨[17,13,11,6],0x1,0x0,370⟩,
  ⟨[17,13,11,7],0x1,0x0,371⟩,
  ⟨[17,13,11,8],0x1,0x0,372⟩,
  ⟨[17,13,12,6],0x1,0x0,376⟩]
def gateData104 : Array RowGate := #[
  ⟨[17,13,12,7],0x1,0x0,377⟩,
  ⟨[17,13,13,6],0x1,0x0,383⟩,
  ⟨[17,14,9,8],0x1,0x0,391⟩,
  ⟨[17,14,9,9],0x1,0x0,392⟩,
  ⟨[17,14,10,7],0x1,0x0,393⟩,
  ⟨[17,14,10,8],0x1,0x0,394⟩,
  ⟨[17,14,11,6],0x1,0x0,397⟩,
  ⟨[17,14,11,7],0x1,0x0,398⟩,
  ⟨[17,14,12,6],0x1,0x0,403⟩,
  ⟨[17,15,9,8],0x1,0x0,431⟩,
  ⟨[17,15,10,7],0x1,0x0,433⟩,
  ⟨[17,15,11,6],0x1,0x0,437⟩,
  ⟨[17,17,16,16],0x1,0x0,598⟩,
  ⟨[17,17,17,15],0x1,0x0,610⟩,
  ⟨[18,9,9,8],0x1,0x0,321⟩,
  ⟨[18,9,9,9],0x1,0x0,322⟩]
def gateData105 : Array RowGate := #[
  ⟨[18,10,9,8],0x1,0x0,323⟩,
  ⟨[18,10,9,9],0x1,0x0,324⟩,
  ⟨[18,10,10,7],0x1,0x0,325⟩,
  ⟨[18,10,10,8],0x1,0x0,326⟩,
  ⟨[18,10,10,9],0x1,0x0,327⟩,
  ⟨[18,10,10,10],0x1,0x0,328⟩,
  ⟨[18,11,9,8],0x1,0x0,329⟩,
  ⟨[18,11,9,9],0x1,0x0,330⟩,
  ⟨[18,11,10,7],0x1,0x0,331⟩,
  ⟨[18,11,10,8],0x1,0x0,332⟩,
  ⟨[18,11,10,9],0x1,0x0,333⟩,
  ⟨[18,11,11,6],0x1,0x0,335⟩,
  ⟨[18,11,11,7],0x1,0x0,336⟩,
  ⟨[18,11,11,8],0x1,0x0,337⟩,
  ⟨[18,12,9,8],0x1,0x0,343⟩,
  ⟨[18,12,9,9],0x1,0x0,344⟩]
def gateData106 : Array RowGate := #[
  ⟨[18,12,10,7],0x1,0x0,345⟩,
  ⟨[18,12,10,8],0x1,0x0,346⟩,
  ⟨[18,12,11,6],0x1,0x0,349⟩,
  ⟨[18,12,11,7],0x1,0x0,350⟩,
  ⟨[18,12,12,6],0x1,0x0,355⟩,
  ⟨[18,13,9,8],0x1,0x0,364⟩,
  ⟨[18,13,10,7],0x1,0x0,366⟩,
  ⟨[18,13,11,6],0x1,0x0,370⟩,
  ⟨[18,16,16,16],0x1,0x0,538⟩,
  ⟨[18,17,16,15],0x1,0x0,597⟩,
  ⟨[18,17,17,14],0x1,0x0,609⟩,
  ⟨[18,18,15,15],0x1,0x0,658⟩,
  ⟨[18,18,16,14],0x1,0x0,668⟩,
  ⟨[18,18,17,13],0x1,0x0,678⟩,
  ⟨[18,18,18,12],0x1,0x0,687⟩,
  ⟨[19,9,9,8],0x1,0x0,321⟩]
def gateData107 : Array RowGate := #[
  ⟨[19,9,9,9],0x1,0x0,322⟩,
  ⟨[19,10,9,8],0x1,0x0,323⟩,
  ⟨[19,10,9,9],0x1,0x0,324⟩,
  ⟨[19,10,10,7],0x1,0x0,325⟩,
  ⟨[19,10,10,8],0x1,0x0,326⟩,
  ⟨[19,11,9,8],0x1,0x0,329⟩,
  ⟨[19,11,10,7],0x1,0x0,331⟩,
  ⟨[19,11,11,6],0x1,0x0,335⟩,
  ⟨[19,16,16,15],0x1,0x0,537⟩,
  ⟨[19,17,15,15],0x1,0x0,586⟩,
  ⟨[19,17,16,14],0x1,0x0,596⟩,
  ⟨[19,17,17,13],0x1,0x0,608⟩,
  ⟨[19,18,15,14],0x1,0x0,657⟩,
  ⟨[19,18,16,13],0x1,0x0,667⟩,
  ⟨[19,18,17,12],0x1,0x0,677⟩,
  ⟨[19,18,18,11],0x1,0x0,686⟩]
def gateData108 : Array RowGate := #[
  ⟨[19,19,14,14],0x1,0x0,724⟩,
  ⟨[19,19,15,13],0x1,0x0,733⟩,
  ⟨[19,19,16,12],0x1,0x0,741⟩,
  ⟨[19,19,17,11],0x1,0x0,749⟩,
  ⟨[19,19,18,10],0x1,0x0,756⟩,
  ⟨[19,19,19,9],0x1,0x0,762⟩,
  ⟨[20,9,9,8],0x1,0x0,321⟩,
  ⟨[20,16,15,15],0x1,0x0,526⟩,
  ⟨[20,16,16,14],0x1,0x0,536⟩,
  ⟨[20,17,15,14],0x1,0x0,585⟩,
  ⟨[20,17,16,13],0x1,0x0,595⟩,
  ⟨[20,17,17,12],0x1,0x0,607⟩,
  ⟨[20,18,14,14],0x1,0x0,647⟩,
  ⟨[20,18,15,13],0x1,0x0,656⟩,
  ⟨[20,18,16,12],0x1,0x0,666⟩,
  ⟨[20,18,17,11],0x1,0x0,676⟩]
def gateData109 : Array RowGate := #[
  ⟨[20,18,18,10],0x1,0x0,685⟩,
  ⟨[20,19,14,13],0x1,0x0,723⟩,
  ⟨[20,19,15,12],0x1,0x0,732⟩,
  ⟨[20,19,16,11],0x1,0x0,740⟩,
  ⟨[20,19,17,10],0x1,0x0,748⟩,
  ⟨[20,19,18,9],0x1,0x0,755⟩,
  ⟨[20,19,19,8],0x1,0x0,761⟩,
  ⟨[20,20,13,13],0x1,0x0,789⟩,
  ⟨[20,20,14,12],0x1,0x0,797⟩,
  ⟨[20,20,15,11],0x1,0x0,804⟩,
  ⟨[20,20,16,10],0x1,0x0,810⟩,
  ⟨[20,20,17,9],0x1,0x0,816⟩,
  ⟨[20,20,18,8],0x1,0x0,821⟩,
  ⟨[20,20,19,7],0x1,0x0,825⟩,
  ⟨[20,20,20,6],0x1,0x0,828⟩,
  ⟨[21,15,15,15],0x1,0x0,478⟩]
def gateData110 : Array RowGate := #[
  ⟨[21,16,15,14],0x1,0x0,525⟩,
  ⟨[21,16,16,13],0x1,0x0,535⟩,
  ⟨[21,17,14,14],0x1,0x0,575⟩,
  ⟨[21,17,15,13],0x1,0x0,584⟩,
  ⟨[21,17,16,12],0x1,0x0,594⟩,
  ⟨[21,17,17,11],0x1,0x0,606⟩,
  ⟨[21,18,14,13],0x1,0x0,646⟩,
  ⟨[21,18,15,12],0x1,0x0,655⟩,
  ⟨[21,18,16,11],0x1,0x0,665⟩,
  ⟨[21,18,17,10],0x1,0x0,675⟩,
  ⟨[21,18,18,9],0x1,0x0,684⟩,
  ⟨[21,19,13,13],0x1,0x0,714⟩,
  ⟨[21,19,14,12],0x1,0x0,722⟩,
  ⟨[21,19,15,11],0x1,0x0,731⟩,
  ⟨[21,19,16,10],0x1,0x0,739⟩,
  ⟨[21,19,17,9],0x1,0x0,747⟩]
def gateData111 : Array RowGate := #[
  ⟨[21,19,18,8],0x1,0x0,754⟩,
  ⟨[21,19,19,7],0x1,0x0,760⟩,
  ⟨[21,20,13,12],0x1,0x0,788⟩,
  ⟨[21,20,14,11],0x1,0x0,796⟩,
  ⟨[21,20,15,10],0x1,0x0,803⟩,
  ⟨[21,20,16,9],0x1,0x0,809⟩,
  ⟨[21,20,17,8],0x1,0x0,815⟩,
  ⟨[21,20,18,7],0x1,0x0,820⟩,
  ⟨[21,20,19,6],0x1,0x0,824⟩,
  ⟨[21,20,20,5],0x1,0x0,827⟩,
  ⟨[21,21,12,12],0x1,0x0,847⟩,
  ⟨[21,21,13,11],0x1,0x0,853⟩,
  ⟨[21,21,14,10],0x1,0x0,859⟩,
  ⟨[21,21,15,9],0x1,0x0,864⟩,
  ⟨[21,21,16,8],0x1,0x0,868⟩,
  ⟨[21,21,17,7],0x1,0x0,872⟩]
def gateData112 : Array RowGate := #[
  ⟨[21,21,18,6],0x1,0x0,875⟩,
  ⟨[21,21,19,5],0x1,0x0,877⟩,
  ⟨[21,21,20,4],0x1,0x0,878⟩,
  ⟨[22,15,15,14],0x1,0x0,477⟩,
  ⟨[22,16,14,14],0x1,0x0,515⟩,
  ⟨[22,16,15,13],0x1,0x0,524⟩,
  ⟨[22,16,16,12],0x1,0x0,534⟩,
  ⟨[22,17,14,13],0x1,0x0,574⟩,
  ⟨[22,17,15,12],0x1,0x0,583⟩,
  ⟨[22,17,16,11],0x1,0x0,593⟩,
  ⟨[22,17,17,10],0x1,0x0,605⟩,
  ⟨[22,18,13,13],0x1,0x0,637⟩,
  ⟨[22,18,14,12],0x1,0x0,645⟩,
  ⟨[22,18,15,11],0x1,0x0,654⟩,
  ⟨[22,18,16,10],0x1,0x0,664⟩,
  ⟨[22,18,17,9],0x1,0x0,674⟩]
def gateData113 : Array RowGate := #[
  ⟨[22,18,18,8],0x1,0x0,683⟩,
  ⟨[22,19,13,12],0x1,0x0,713⟩,
  ⟨[22,19,14,11],0x1,0x0,721⟩,
  ⟨[22,19,15,10],0x1,0x0,730⟩,
  ⟨[22,19,16,9],0x1,0x0,738⟩,
  ⟨[22,19,17,8],0x1,0x0,746⟩,
  ⟨[22,19,18,7],0x1,0x0,753⟩,
  ⟨[22,19,19,6],0x1,0x0,759⟩,
  ⟨[22,20,12,12],0x1,0x0,781⟩,
  ⟨[22,20,13,11],0x1,0x0,787⟩,
  ⟨[22,20,14,10],0x1,0x0,795⟩,
  ⟨[22,20,15,9],0x1,0x0,802⟩,
  ⟨[22,20,16,8],0x1,0x0,808⟩,
  ⟨[22,20,17,7],0x1,0x0,814⟩,
  ⟨[22,20,18,6],0x1,0x0,819⟩,
  ⟨[22,20,19,5],0x1,0x0,823⟩]
def gateData114 : Array RowGate := #[
  ⟨[22,20,20,4],0x1,0x0,826⟩,
  ⟨[22,21,12,11],0x1,0x0,846⟩,
  ⟨[22,21,13,10],0x1,0x0,852⟩,
  ⟨[22,21,14,9],0x1,0x0,858⟩,
  ⟨[22,21,15,8],0x1,0x0,863⟩,
  ⟨[22,21,16,7],0x1,0x0,867⟩,
  ⟨[22,21,17,6],0x1,0x0,871⟩,
  ⟨[22,21,18,5],0x1,0x0,874⟩,
  ⟨[22,21,19,4],0x1,0x0,876⟩,
  ⟨[22,22,11,11],0x1,0x0,890⟩,
  ⟨[22,22,12,10],0x1,0x0,895⟩,
  ⟨[22,22,13,9],0x1,0x0,899⟩,
  ⟨[22,22,14,8],0x1,0x0,903⟩,
  ⟨[22,22,15,7],0x1,0x0,906⟩,
  ⟨[22,22,16,6],0x1,0x0,908⟩,
  ⟨[22,22,17,5],0x1,0x0,910⟩]
def gateData115 : Array RowGate := #[
  ⟨[22,22,18,4],0x1,0x0,911⟩,
  ⟨[23,15,14,14],0x1,0x0,467⟩,
  ⟨[23,15,15,13],0x1,0x0,476⟩,
  ⟨[23,16,14,13],0x1,0x0,514⟩,
  ⟨[23,16,15,12],0x1,0x0,523⟩,
  ⟨[23,16,16,11],0x1,0x0,533⟩,
  ⟨[23,17,13,13],0x1,0x0,565⟩,
  ⟨[23,17,14,12],0x1,0x0,573⟩,
  ⟨[23,17,15,11],0x1,0x0,582⟩,
  ⟨[23,17,16,10],0x1,0x0,592⟩,
  ⟨[23,17,17,9],0x1,0x0,604⟩,
  ⟨[23,18,13,12],0x1,0x0,636⟩,
  ⟨[23,18,14,11],0x1,0x0,644⟩,
  ⟨[23,18,15,10],0x1,0x0,653⟩,
  ⟨[23,18,16,9],0x1,0x0,663⟩,
  ⟨[23,18,17,8],0x1,0x0,673⟩]
def gateData116 : Array RowGate := #[
  ⟨[23,18,18,7],0x1,0x0,682⟩,
  ⟨[23,19,12,12],0x1,0x0,706⟩,
  ⟨[23,19,13,11],0x1,0x0,712⟩,
  ⟨[23,19,14,10],0x1,0x0,720⟩,
  ⟨[23,19,15,9],0x1,0x0,729⟩,
  ⟨[23,19,16,8],0x1,0x0,737⟩,
  ⟨[23,19,17,7],0x1,0x0,745⟩,
  ⟨[23,19,18,6],0x1,0x0,752⟩,
  ⟨[23,19,19,5],0x1,0x0,758⟩,
  ⟨[23,20,12,11],0x1,0x0,780⟩,
  ⟨[23,20,13,10],0x1,0x0,786⟩,
  ⟨[23,20,14,9],0x1,0x0,794⟩,
  ⟨[23,20,15,8],0x1,0x0,801⟩,
  ⟨[23,20,16,7],0x1,0x0,807⟩,
  ⟨[23,20,17,6],0x1,0x0,813⟩,
  ⟨[23,20,18,5],0x1,0x0,818⟩]
def gateData117 : Array RowGate := #[
  ⟨[23,20,19,4],0x1,0x0,822⟩,
  ⟨[23,21,11,11],0x1,0x0,840⟩,
  ⟨[23,21,12,10],0x1,0x0,845⟩,
  ⟨[23,21,13,9],0x1,0x0,851⟩,
  ⟨[23,21,14,8],0x1,0x0,857⟩,
  ⟨[23,21,15,7],0x1,0x0,862⟩,
  ⟨[23,21,16,6],0x1,0x0,866⟩,
  ⟨[23,21,17,5],0x1,0x0,870⟩,
  ⟨[23,21,18,4],0x1,0x0,873⟩,
  ⟨[23,22,11,10],0x1,0x0,889⟩,
  ⟨[23,22,12,9],0x1,0x0,894⟩,
  ⟨[23,22,13,8],0x1,0x0,898⟩,
  ⟨[23,22,14,7],0x1,0x0,902⟩,
  ⟨[23,22,15,6],0x1,0x0,905⟩,
  ⟨[23,22,16,5],0x1,0x0,907⟩,
  ⟨[23,22,17,4],0x1,0x0,909⟩]
def gateData118 : Array RowGate := #[
  ⟨[23,23,10,10],0x1,0x0,918⟩,
  ⟨[23,23,11,9],0x1,0x0,922⟩,
  ⟨[23,23,12,8],0x1,0x0,925⟩,
  ⟨[23,23,13,7],0x1,0x0,927⟩,
  ⟨[23,23,14,6],0x1,0x0,929⟩,
  ⟨[23,23,15,5],0x1,0x0,930⟩,
  ⟨[24,14,14,14],0x1,0x0,427⟩,
  ⟨[24,15,14,13],0x1,0x0,466⟩,
  ⟨[24,15,15,12],0x1,0x0,475⟩,
  ⟨[24,16,13,13],0x1,0x0,505⟩,
  ⟨[24,16,14,12],0x1,0x0,513⟩,
  ⟨[24,16,15,11],0x1,0x0,522⟩,
  ⟨[24,16,16,10],0x1,0x0,532⟩,
  ⟨[24,17,13,12],0x1,0x0,564⟩,
  ⟨[24,17,14,11],0x1,0x0,572⟩,
  ⟨[24,17,15,10],0x1,0x0,581⟩]
def gateData119 : Array RowGate := #[
  ⟨[24,17,16,9],0x1,0x0,591⟩,
  ⟨[24,17,17,8],0x1,0x0,603⟩,
  ⟨[24,18,12,12],0x1,0x0,629⟩,
  ⟨[24,18,13,11],0x1,0x0,635⟩,
  ⟨[24,18,14,10],0x1,0x0,643⟩,
  ⟨[24,18,15,9],0x1,0x0,652⟩,
  ⟨[24,18,16,8],0x1,0x0,662⟩,
  ⟨[24,18,17,7],0x1,0x0,672⟩,
  ⟨[24,18,18,6],0x1,0x0,681⟩,
  ⟨[24,19,12,11],0x1,0x0,705⟩,
  ⟨[24,19,13,10],0x1,0x0,711⟩,
  ⟨[24,19,14,9],0x1,0x0,719⟩,
  ⟨[24,19,15,8],0x1,0x0,728⟩,
  ⟨[24,19,16,7],0x1,0x0,736⟩,
  ⟨[24,19,17,6],0x1,0x0,744⟩,
  ⟨[24,19,18,5],0x1,0x0,751⟩]
def gateData120 : Array RowGate := #[
  ⟨[24,19,19,4],0x1,0x0,757⟩,
  ⟨[24,20,11,11],0x1,0x0,774⟩,
  ⟨[24,20,12,10],0x1,0x0,779⟩,
  ⟨[24,20,13,9],0x1,0x0,785⟩,
  ⟨[24,20,14,8],0x1,0x0,793⟩,
  ⟨[24,20,15,7],0x1,0x0,800⟩,
  ⟨[24,20,16,6],0x1,0x0,806⟩,
  ⟨[24,20,17,5],0x1,0x0,812⟩,
  ⟨[24,20,18,4],0x1,0x0,817⟩,
  ⟨[24,21,11,10],0x1,0x0,839⟩,
  ⟨[24,21,12,9],0x1,0x0,844⟩,
  ⟨[24,21,13,8],0x1,0x0,850⟩,
  ⟨[24,21,14,7],0x1,0x0,856⟩,
  ⟨[24,21,15,6],0x1,0x0,861⟩,
  ⟨[24,21,16,5],0x1,0x0,865⟩,
  ⟨[24,21,17,4],0x1,0x0,869⟩]
def gateData121 : Array RowGate := #[
  ⟨[24,22,10,10],0x1,0x0,884⟩,
  ⟨[24,22,11,9],0x1,0x0,888⟩,
  ⟨[24,22,12,8],0x1,0x0,893⟩,
  ⟨[24,22,13,7],0x1,0x0,897⟩,
  ⟨[24,22,14,6],0x1,0x0,901⟩,
  ⟨[24,22,15,5],0x1,0x0,904⟩,
  ⟨[24,23,10,9],0x1,0x0,917⟩,
  ⟨[24,23,11,8],0x1,0x0,921⟩,
  ⟨[24,23,12,7],0x1,0x0,924⟩,
  ⟨[24,23,13,6],0x1,0x0,926⟩,
  ⟨[24,23,14,5],0x1,0x0,928⟩,
  ⟨[24,24,9,9],0x1,0x0,934⟩,
  ⟨[24,24,10,8],0x1,0x0,936⟩,
  ⟨[24,24,11,7],0x1,0x0,938⟩,
  ⟨[24,24,12,6],0x1,0x0,939⟩,
  ⟨[25,14,14,13],0x1,0x0,426⟩]
def gateData122 : Array RowGate := #[
  ⟨[25,15,13,13],0x1,0x0,457⟩,
  ⟨[25,15,14,12],0x1,0x0,465⟩,
  ⟨[25,15,15,11],0x1,0x0,474⟩,
  ⟨[25,16,13,12],0x1,0x0,504⟩,
  ⟨[25,16,14,11],0x1,0x0,512⟩,
  ⟨[25,16,15,10],0x1,0x0,521⟩,
  ⟨[25,16,16,9],0x1,0x0,531⟩,
  ⟨[25,17,12,12],0x1,0x0,557⟩,
  ⟨[25,17,13,11],0x1,0x0,563⟩,
  ⟨[25,17,14,10],0x1,0x0,571⟩,
  ⟨[25,17,15,9],0x1,0x0,580⟩,
  ⟨[25,17,16,8],0x1,0x0,590⟩,
  ⟨[25,17,17,7],0x1,0x0,602⟩,
  ⟨[25,18,12,11],0x1,0x0,628⟩,
  ⟨[25,18,13,10],0x1,0x0,634⟩,
  ⟨[25,18,14,9],0x1,0x0,642⟩]
def gateData123 : Array RowGate := #[
  ⟨[25,18,15,8],0x1,0x0,651⟩,
  ⟨[25,18,16,7],0x1,0x0,661⟩,
  ⟨[25,18,17,6],0x1,0x0,671⟩,
  ⟨[25,18,18,5],0x1,0x0,680⟩,
  ⟨[25,19,11,11],0x1,0x0,699⟩,
  ⟨[25,19,12,10],0x1,0x0,704⟩,
  ⟨[25,19,13,9],0x1,0x0,710⟩,
  ⟨[25,19,14,8],0x1,0x0,718⟩,
  ⟨[25,19,15,7],0x1,0x0,727⟩,
  ⟨[25,19,16,6],0x1,0x0,735⟩,
  ⟨[25,19,17,5],0x1,0x0,743⟩,
  ⟨[25,19,18,4],0x1,0x0,750⟩,
  ⟨[25,20,11,10],0x1,0x0,773⟩,
  ⟨[25,20,12,9],0x1,0x0,778⟩,
  ⟨[25,20,13,8],0x1,0x0,784⟩,
  ⟨[25,20,14,7],0x1,0x0,792⟩]
def gateData124 : Array RowGate := #[
  ⟨[25,20,15,6],0x1,0x0,799⟩,
  ⟨[25,20,16,5],0x1,0x0,805⟩,
  ⟨[25,20,17,4],0x1,0x0,811⟩,
  ⟨[25,21,10,10],0x1,0x0,834⟩,
  ⟨[25,21,11,9],0x1,0x0,838⟩,
  ⟨[25,21,12,8],0x1,0x0,843⟩,
  ⟨[25,21,13,7],0x1,0x0,849⟩,
  ⟨[25,21,14,6],0x1,0x0,855⟩,
  ⟨[25,21,15,5],0x1,0x0,860⟩,
  ⟨[25,22,10,9],0x1,0x0,883⟩,
  ⟨[25,22,11,8],0x1,0x0,887⟩,
  ⟨[25,22,12,7],0x1,0x0,892⟩,
  ⟨[25,22,13,6],0x1,0x0,896⟩,
  ⟨[25,22,14,5],0x1,0x0,900⟩,
  ⟨[25,23,9,9],0x1,0x0,914⟩,
  ⟨[25,23,10,8],0x1,0x0,916⟩]
def gateData125 : Array RowGate := #[
  ⟨[25,23,11,7],0x1,0x0,920⟩,
  ⟨[25,23,12,6],0x1,0x0,923⟩,
  ⟨[25,24,9,8],0x1,0x0,933⟩,
  ⟨[25,24,10,7],0x1,0x0,935⟩,
  ⟨[25,24,11,6],0x1,0x0,937⟩,
  ⟨[26,14,13,13],0x1,0x0,417⟩,
  ⟨[26,14,14,12],0x1,0x0,425⟩,
  ⟨[26,15,13,12],0x1,0x0,456⟩,
  ⟨[26,15,14,11],0x1,0x0,464⟩,
  ⟨[26,15,15,10],0x1,0x0,473⟩,
  ⟨[26,16,12,12],0x1,0x0,497⟩,
  ⟨[26,16,13,11],0x1,0x0,503⟩,
  ⟨[26,16,14,10],0x1,0x0,511⟩,
  ⟨[26,16,15,9],0x1,0x0,520⟩,
  ⟨[26,16,16,8],0x1,0x0,530⟩,
  ⟨[26,17,12,11],0x1,0x0,556⟩]
def gateData126 : Array RowGate := #[
  ⟨[26,17,13,10],0x1,0x0,562⟩,
  ⟨[26,17,14,9],0x1,0x0,570⟩,
  ⟨[26,17,15,8],0x1,0x0,579⟩,
  ⟨[26,17,16,7],0x1,0x0,589⟩,
  ⟨[26,17,17,6],0x1,0x0,601⟩,
  ⟨[26,18,11,11],0x1,0x0,622⟩,
  ⟨[26,18,12,10],0x1,0x0,627⟩,
  ⟨[26,18,13,9],0x1,0x0,633⟩,
  ⟨[26,18,14,8],0x1,0x0,641⟩,
  ⟨[26,18,15,7],0x1,0x0,650⟩,
  ⟨[26,18,16,6],0x1,0x0,660⟩,
  ⟨[26,18,17,5],0x1,0x0,670⟩,
  ⟨[26,18,18,4],0x1,0x0,679⟩,
  ⟨[26,19,11,10],0x1,0x0,698⟩,
  ⟨[26,19,12,9],0x1,0x0,703⟩,
  ⟨[26,19,13,8],0x1,0x0,709⟩]
def gateData127 : Array RowGate := #[
  ⟨[26,19,14,7],0x1,0x0,717⟩,
  ⟨[26,19,15,6],0x1,0x0,726⟩,
  ⟨[26,19,16,5],0x1,0x0,734⟩,
  ⟨[26,19,17,4],0x1,0x0,742⟩,
  ⟨[26,20,10,10],0x1,0x0,768⟩,
  ⟨[26,20,11,9],0x1,0x0,772⟩,
  ⟨[26,20,12,8],0x1,0x0,777⟩,
  ⟨[26,20,13,7],0x1,0x0,783⟩,
  ⟨[26,20,14,6],0x1,0x0,791⟩,
  ⟨[26,20,15,5],0x1,0x0,798⟩,
  ⟨[26,21,10,9],0x1,0x0,833⟩,
  ⟨[26,21,11,8],0x1,0x0,837⟩,
  ⟨[26,21,12,7],0x1,0x0,842⟩,
  ⟨[26,21,13,6],0x1,0x0,848⟩,
  ⟨[26,21,14,5],0x1,0x0,854⟩,
  ⟨[26,22,9,9],0x1,0x0,880⟩]
def gateData128 : Array RowGate := #[
  ⟨[26,22,10,8],0x1,0x0,882⟩,
  ⟨[26,22,11,7],0x1,0x0,886⟩,
  ⟨[26,22,12,6],0x1,0x0,891⟩,
  ⟨[26,23,9,8],0x1,0x0,913⟩,
  ⟨[26,23,10,7],0x1,0x0,915⟩,
  ⟨[26,23,11,6],0x1,0x0,919⟩,
  ⟨[27,13,13,13],0x1,0x0,390⟩,
  ⟨[27,14,13,12],0x1,0x0,416⟩,
  ⟨[27,14,14,11],0x1,0x0,424⟩,
  ⟨[27,15,12,12],0x1,0x0,449⟩,
  ⟨[27,15,13,11],0x1,0x0,455⟩,
  ⟨[27,15,14,10],0x1,0x0,463⟩,
  ⟨[27,15,15,9],0x1,0x0,472⟩,
  ⟨[27,16,12,11],0x1,0x0,496⟩,
  ⟨[27,16,13,10],0x1,0x0,502⟩,
  ⟨[27,16,14,9],0x1,0x0,510⟩]
def gateData129 : Array RowGate := #[
  ⟨[27,16,15,8],0x1,0x0,519⟩,
  ⟨[27,16,16,7],0x1,0x0,529⟩,
  ⟨[27,17,11,11],0x1,0x0,550⟩,
  ⟨[27,17,12,10],0x1,0x0,555⟩,
  ⟨[27,17,13,9],0x1,0x0,561⟩,
  ⟨[27,17,14,8],0x1,0x0,569⟩,
  ⟨[27,17,15,7],0x1,0x0,578⟩,
  ⟨[27,17,16,6],0x1,0x0,588⟩,
  ⟨[27,17,17,5],0x1,0x0,600⟩,
  ⟨[27,18,11,10],0x1,0x0,621⟩,
  ⟨[27,18,12,9],0x1,0x0,626⟩,
  ⟨[27,18,13,8],0x1,0x0,632⟩,
  ⟨[27,18,14,7],0x1,0x0,640⟩,
  ⟨[27,18,15,6],0x1,0x0,649⟩,
  ⟨[27,18,16,5],0x1,0x0,659⟩,
  ⟨[27,18,17,4],0x1,0x0,669⟩]
def gateData130 : Array RowGate := #[
  ⟨[27,19,10,10],0x1,0x0,693⟩,
  ⟨[27,19,11,9],0x1,0x0,697⟩,
  ⟨[27,19,12,8],0x1,0x0,702⟩,
  ⟨[27,19,13,7],0x1,0x0,708⟩,
  ⟨[27,19,14,6],0x1,0x0,716⟩,
  ⟨[27,19,15,5],0x1,0x0,725⟩,
  ⟨[27,20,10,9],0x1,0x0,767⟩,
  ⟨[27,20,11,8],0x1,0x0,771⟩,
  ⟨[27,20,12,7],0x1,0x0,776⟩,
  ⟨[27,20,13,6],0x1,0x0,782⟩,
  ⟨[27,20,14,5],0x1,0x0,790⟩,
  ⟨[27,21,9,9],0x1,0x0,830⟩,
  ⟨[27,21,10,8],0x1,0x0,832⟩,
  ⟨[27,21,11,7],0x1,0x0,836⟩,
  ⟨[27,21,12,6],0x1,0x0,841⟩,
  ⟨[27,22,9,8],0x1,0x0,879⟩]
def gateData131 : Array RowGate := #[
  ⟨[27,22,10,7],0x1,0x0,881⟩,
  ⟨[27,22,11,6],0x1,0x0,885⟩,
  ⟨[28,13,13,12],0x1,0x0,389⟩,
  ⟨[28,14,12,12],0x1,0x0,409⟩,
  ⟨[28,14,13,11],0x1,0x0,415⟩,
  ⟨[28,14,14,10],0x1,0x0,423⟩,
  ⟨[28,15,12,11],0x1,0x0,448⟩,
  ⟨[28,15,13,10],0x1,0x0,454⟩,
  ⟨[28,15,14,9],0x1,0x0,462⟩,
  ⟨[28,15,15,8],0x1,0x0,471⟩,
  ⟨[28,16,11,11],0x1,0x0,490⟩,
  ⟨[28,16,12,10],0x1,0x0,495⟩,
  ⟨[28,16,13,9],0x1,0x0,501⟩,
  ⟨[28,16,14,8],0x1,0x0,509⟩,
  ⟨[28,16,15,7],0x1,0x0,518⟩,
  ⟨[28,16,16,6],0x1,0x0,528⟩]
def gateData132 : Array RowGate := #[
  ⟨[28,17,11,10],0x1,0x0,549⟩,
  ⟨[28,17,12,9],0x1,0x0,554⟩,
  ⟨[28,17,13,8],0x1,0x0,560⟩,
  ⟨[28,17,14,7],0x1,0x0,568⟩,
  ⟨[28,17,15,6],0x1,0x0,577⟩,
  ⟨[28,17,16,5],0x1,0x0,587⟩,
  ⟨[28,17,17,4],0x1,0x0,599⟩,
  ⟨[28,18,10,10],0x1,0x0,616⟩,
  ⟨[28,18,11,9],0x1,0x0,620⟩,
  ⟨[28,18,12,8],0x1,0x0,625⟩,
  ⟨[28,18,13,7],0x1,0x0,631⟩,
  ⟨[28,18,14,6],0x1,0x0,639⟩,
  ⟨[28,18,15,5],0x1,0x0,648⟩,
  ⟨[28,19,10,9],0x1,0x0,692⟩,
  ⟨[28,19,11,8],0x1,0x0,696⟩,
  ⟨[28,19,12,7],0x1,0x0,701⟩]
def gateData133 : Array RowGate := #[
  ⟨[28,19,13,6],0x1,0x0,707⟩,
  ⟨[28,19,14,5],0x1,0x0,715⟩,
  ⟨[28,20,9,9],0x1,0x0,764⟩,
  ⟨[28,20,10,8],0x1,0x0,766⟩,
  ⟨[28,20,11,7],0x1,0x0,770⟩,
  ⟨[28,20,12,6],0x1,0x0,775⟩,
  ⟨[28,21,9,8],0x1,0x0,829⟩,
  ⟨[28,21,10,7],0x1,0x0,831⟩,
  ⟨[28,21,11,6],0x1,0x0,835⟩,
  ⟨[29,13,12,12],0x1,0x0,382⟩,
  ⟨[29,13,13,11],0x1,0x0,388⟩,
  ⟨[29,14,12,11],0x1,0x0,408⟩,
  ⟨[29,14,13,10],0x1,0x0,414⟩,
  ⟨[29,14,14,9],0x1,0x0,422⟩,
  ⟨[29,15,11,11],0x1,0x0,442⟩,
  ⟨[29,15,12,10],0x1,0x0,447⟩]
def gateData134 : Array RowGate := #[
  ⟨[29,15,13,9],0x1,0x0,453⟩,
  ⟨[29,15,14,8],0x1,0x0,461⟩,
  ⟨[29,15,15,7],0x1,0x0,470⟩,
  ⟨[29,16,11,10],0x1,0x0,489⟩,
  ⟨[29,16,12,9],0x1,0x0,494⟩,
  ⟨[29,16,13,8],0x1,0x0,500⟩,
  ⟨[29,16,14,7],0x1,0x0,508⟩,
  ⟨[29,16,15,6],0x1,0x0,517⟩,
  ⟨[29,16,16,5],0x1,0x0,527⟩,
  ⟨[29,17,10,10],0x1,0x0,544⟩,
  ⟨[29,17,11,9],0x1,0x0,548⟩,
  ⟨[29,17,12,8],0x1,0x0,553⟩,
  ⟨[29,17,13,7],0x1,0x0,559⟩,
  ⟨[29,17,14,6],0x1,0x0,567⟩,
  ⟨[29,17,15,5],0x1,0x0,576⟩,
  ⟨[29,18,10,9],0x1,0x0,615⟩]
def gateData135 : Array RowGate := #[
  ⟨[29,18,11,8],0x1,0x0,619⟩,
  ⟨[29,18,12,7],0x1,0x0,624⟩,
  ⟨[29,18,13,6],0x1,0x0,630⟩,
  ⟨[29,18,14,5],0x1,0x0,638⟩,
  ⟨[29,19,9,9],0x1,0x0,689⟩,
  ⟨[29,19,10,8],0x1,0x0,691⟩,
  ⟨[29,19,11,7],0x1,0x0,695⟩,
  ⟨[29,19,12,6],0x1,0x0,700⟩,
  ⟨[29,20,9,8],0x1,0x0,763⟩,
  ⟨[29,20,10,7],0x1,0x0,765⟩,
  ⟨[29,20,11,6],0x1,0x0,769⟩,
  ⟨[30,12,12,12],0x1,0x0,361⟩,
  ⟨[30,13,12,11],0x1,0x0,381⟩,
  ⟨[30,13,13,10],0x1,0x0,387⟩,
  ⟨[30,14,11,11],0x1,0x0,402⟩,
  ⟨[30,14,12,10],0x1,0x0,407⟩]
def gateData136 : Array RowGate := #[
  ⟨[30,14,13,9],0x1,0x0,413⟩,
  ⟨[30,14,14,8],0x1,0x0,421⟩,
  ⟨[30,15,11,10],0x1,0x0,441⟩,
  ⟨[30,15,12,9],0x1,0x0,446⟩,
  ⟨[30,15,13,8],0x1,0x0,452⟩,
  ⟨[30,15,14,7],0x1,0x0,460⟩,
  ⟨[30,15,15,6],0x1,0x0,469⟩,
  ⟨[30,16,10,10],0x1,0x0,484⟩,
  ⟨[30,16,11,9],0x1,0x0,488⟩,
  ⟨[30,16,12,8],0x1,0x0,493⟩,
  ⟨[30,16,13,7],0x1,0x0,499⟩,
  ⟨[30,16,14,6],0x1,0x0,507⟩,
  ⟨[30,16,15,5],0x1,0x0,516⟩,
  ⟨[30,17,10,9],0x1,0x0,543⟩,
  ⟨[30,17,11,8],0x1,0x0,547⟩,
  ⟨[30,17,12,7],0x1,0x0,552⟩]
def gateData137 : Array RowGate := #[
  ⟨[30,17,13,6],0x1,0x0,558⟩,
  ⟨[30,17,14,5],0x1,0x0,566⟩,
  ⟨[30,18,9,9],0x1,0x0,612⟩,
  ⟨[30,18,10,8],0x1,0x0,614⟩,
  ⟨[30,18,11,7],0x1,0x0,618⟩,
  ⟨[30,18,12,6],0x1,0x0,623⟩,
  ⟨[30,19,9,8],0x1,0x0,688⟩,
  ⟨[30,19,10,7],0x1,0x0,690⟩,
  ⟨[30,19,11,6],0x1,0x0,694⟩,
  ⟨[31,12,12,11],0x1,0x0,360⟩,
  ⟨[31,13,11,11],0x1,0x0,375⟩,
  ⟨[31,13,12,10],0x1,0x0,380⟩,
  ⟨[31,13,13,9],0x1,0x0,386⟩,
  ⟨[31,14,11,10],0x1,0x0,401⟩,
  ⟨[31,14,12,9],0x1,0x0,406⟩,
  ⟨[31,14,13,8],0x1,0x0,412⟩]
def gateData138 : Array RowGate := #[
  ⟨[31,14,14,7],0x1,0x0,420⟩,
  ⟨[31,15,10,10],0x1,0x0,436⟩,
  ⟨[31,15,11,9],0x1,0x0,440⟩,
  ⟨[31,15,12,8],0x1,0x0,445⟩,
  ⟨[31,15,13,7],0x1,0x0,451⟩,
  ⟨[31,15,14,6],0x1,0x0,459⟩,
  ⟨[31,15,15,5],0x1,0x0,468⟩,
  ⟨[31,16,10,9],0x1,0x0,483⟩,
  ⟨[31,16,11,8],0x1,0x0,487⟩,
  ⟨[31,16,12,7],0x1,0x0,492⟩,
  ⟨[31,16,13,6],0x1,0x0,498⟩,
  ⟨[31,16,14,5],0x1,0x0,506⟩,
  ⟨[31,17,9,9],0x1,0x0,540⟩,
  ⟨[31,17,10,8],0x1,0x0,542⟩,
  ⟨[31,17,11,7],0x1,0x0,546⟩,
  ⟨[31,17,12,6],0x1,0x0,551⟩]
def gateData139 : Array RowGate := #[
  ⟨[31,18,9,8],0x1,0x0,611⟩,
  ⟨[31,18,10,7],0x1,0x0,613⟩,
  ⟨[31,18,11,6],0x1,0x0,617⟩,
  ⟨[32,12,11,11],0x1,0x0,354⟩,
  ⟨[32,12,12,10],0x1,0x0,359⟩,
  ⟨[32,13,11,10],0x1,0x0,374⟩,
  ⟨[32,13,12,9],0x1,0x0,379⟩,
  ⟨[32,13,13,8],0x1,0x0,385⟩,
  ⟨[32,14,10,10],0x1,0x0,396⟩,
  ⟨[32,14,11,9],0x1,0x0,400⟩,
  ⟨[32,14,12,8],0x1,0x0,405⟩,
  ⟨[32,14,13,7],0x1,0x0,411⟩,
  ⟨[32,14,14,6],0x1,0x0,419⟩,
  ⟨[32,15,10,9],0x1,0x0,435⟩,
  ⟨[32,15,11,8],0x1,0x0,439⟩,
  ⟨[32,15,12,7],0x1,0x0,444⟩]
def gateData140 : Array RowGate := #[
  ⟨[32,15,13,6],0x1,0x0,450⟩,
  ⟨[32,15,14,5],0x1,0x0,458⟩,
  ⟨[32,16,9,9],0x1,0x0,480⟩,
  ⟨[32,16,10,8],0x1,0x0,482⟩,
  ⟨[32,16,11,7],0x1,0x0,486⟩,
  ⟨[32,16,12,6],0x1,0x0,491⟩,
  ⟨[32,17,9,8],0x1,0x0,539⟩,
  ⟨[32,17,10,7],0x1,0x0,541⟩,
  ⟨[32,17,11,6],0x1,0x0,545⟩,
  ⟨[33,11,11,11],0x1,0x0,340⟩,
  ⟨[33,12,11,10],0x1,0x0,353⟩,
  ⟨[33,12,12,9],0x1,0x0,358⟩,
  ⟨[33,13,10,10],0x1,0x0,369⟩,
  ⟨[33,13,11,9],0x1,0x0,373⟩,
  ⟨[33,13,12,8],0x1,0x0,378⟩,
  ⟨[33,13,13,7],0x1,0x0,384⟩]
def gateData141 : Array RowGate := #[
  ⟨[33,14,10,9],0x1,0x0,395⟩,
  ⟨[33,14,11,8],0x1,0x0,399⟩,
  ⟨[33,14,12,7],0x1,0x0,404⟩,
  ⟨[33,14,13,6],0x1,0x0,410⟩,
  ⟨[33,14,14,5],0x1,0x0,418⟩,
  ⟨[33,15,9,9],0x1,0x0,432⟩,
  ⟨[33,15,10,8],0x1,0x0,434⟩,
  ⟨[33,15,11,7],0x1,0x0,438⟩,
  ⟨[33,15,12,6],0x1,0x0,443⟩,
  ⟨[33,16,9,8],0x1,0x0,479⟩,
  ⟨[33,16,10,7],0x1,0x0,481⟩,
  ⟨[33,16,11,6],0x1,0x0,485⟩,
  ⟨[34,11,11,10],0x1,0x0,339⟩,
  ⟨[34,12,10,10],0x1,0x0,348⟩,
  ⟨[34,12,11,9],0x1,0x0,352⟩,
  ⟨[34,12,12,8],0x1,0x0,357⟩]
def gateData142 : Array RowGate := #[
  ⟨[34,13,10,9],0x1,0x0,368⟩,
  ⟨[34,13,11,8],0x1,0x0,372⟩,
  ⟨[34,13,12,7],0x1,0x0,377⟩,
  ⟨[34,13,13,6],0x1,0x0,383⟩,
  ⟨[34,14,9,9],0x1,0x0,392⟩,
  ⟨[34,14,10,8],0x1,0x0,394⟩,
  ⟨[34,14,11,7],0x1,0x0,398⟩,
  ⟨[34,14,12,6],0x1,0x0,403⟩,
  ⟨[34,15,9,8],0x1,0x0,431⟩,
  ⟨[34,15,10,7],0x1,0x0,433⟩,
  ⟨[34,15,11,6],0x1,0x0,437⟩,
  ⟨[35,11,10,10],0x1,0x0,334⟩,
  ⟨[35,11,11,9],0x1,0x0,338⟩,
  ⟨[35,12,10,9],0x1,0x0,347⟩,
  ⟨[35,12,11,8],0x1,0x0,351⟩,
  ⟨[35,12,12,7],0x1,0x0,356⟩]
def gateData143 : Array RowGate := #[
  ⟨[35,13,9,9],0x1,0x0,365⟩,
  ⟨[35,13,10,8],0x1,0x0,367⟩,
  ⟨[35,13,11,7],0x1,0x0,371⟩,
  ⟨[35,13,12,6],0x1,0x0,376⟩,
  ⟨[35,14,9,8],0x1,0x0,391⟩,
  ⟨[35,14,10,7],0x1,0x0,393⟩,
  ⟨[35,14,11,6],0x1,0x0,397⟩,
  ⟨[36,10,10,10],0x1,0x0,328⟩,
  ⟨[36,11,10,9],0x1,0x0,333⟩,
  ⟨[36,11,11,8],0x1,0x0,337⟩,
  ⟨[36,12,9,9],0x1,0x0,344⟩,
  ⟨[36,12,10,8],0x1,0x0,346⟩,
  ⟨[36,12,11,7],0x1,0x0,350⟩,
  ⟨[36,12,12,6],0x1,0x0,355⟩,
  ⟨[36,13,9,8],0x1,0x0,364⟩,
  ⟨[36,13,10,7],0x1,0x0,366⟩]
def gateData144 : Array RowGate := #[
  ⟨[36,13,11,6],0x1,0x0,370⟩,
  ⟨[37,10,10,9],0x1,0x0,327⟩,
  ⟨[37,11,9,9],0x1,0x0,330⟩,
  ⟨[37,11,10,8],0x1,0x0,332⟩,
  ⟨[37,11,11,7],0x1,0x0,336⟩,
  ⟨[37,12,9,8],0x1,0x0,343⟩,
  ⟨[37,12,10,7],0x1,0x0,345⟩,
  ⟨[37,12,11,6],0x1,0x0,349⟩,
  ⟨[38,10,9,9],0x1,0x0,324⟩,
  ⟨[38,10,10,8],0x1,0x0,326⟩,
  ⟨[38,11,9,8],0x1,0x0,329⟩,
  ⟨[38,11,10,7],0x1,0x0,331⟩,
  ⟨[38,11,11,6],0x1,0x0,335⟩,
  ⟨[39,9,9,9],0x1,0x0,322⟩,
  ⟨[39,10,9,8],0x1,0x0,323⟩,
  ⟨[39,10,10,7],0x1,0x0,325⟩]
def gateData145 : Array RowGate := #[
  ⟨[40,9,9,8],0x1,0x0,321⟩,
  ⟨[5,14,14,14,19],0x1,0x0,1421⟩,
  ⟨[5,14,14,15,18],0x1,0x0,1422⟩,
  ⟨[5,14,14,16,17],0x1,0x0,1423⟩,
  ⟨[9,9,9,9,8],0x2,0x0,1187⟩,
  ⟨[9,9,9,9,9],0x2,0x100,1188⟩,
  ⟨[10,9,9,9,8],0x2,0x100,1187⟩,
  ⟨[10,9,9,9,9],0x2,0x200,1188⟩,
  ⟨[10,10,9,9,8],0x2,0x200,1189⟩,
  ⟨[10,10,9,9,9],0x1,0x0,1190⟩,
  ⟨[10,10,10,9,8],0x1,0x0,1191⟩,
  ⟨[10,10,10,9,9],0x1,0x0,1192⟩,
  ⟨[10,10,10,10,7],0x1,0x0,1193⟩,
  ⟨[10,10,10,10,8],0x1,0x0,1194⟩,
  ⟨[10,10,10,10,9],0x1,0x0,1195⟩,
  ⟨[10,10,10,10,10],0x1,0x0,1196⟩]
def gateData146 : Array RowGate := #[
  ⟨[11,9,9,9,8],0x1,0x0,1187⟩,
  ⟨[11,9,9,9,9],0x1,0x0,1188⟩,
  ⟨[11,10,9,9,8],0x1,0x0,1189⟩,
  ⟨[11,10,9,9,9],0x1,0x0,1190⟩,
  ⟨[11,10,10,9,8],0x1,0x0,1191⟩,
  ⟨[11,10,10,9,9],0x1,0x0,1192⟩,
  ⟨[11,10,10,10,7],0x1,0x0,1193⟩,
  ⟨[11,10,10,10,8],0x1,0x0,1194⟩,
  ⟨[11,10,10,10,9],0x1,0x0,1195⟩,
  ⟨[11,10,10,10,10],0x1,0x0,1196⟩,
  ⟨[11,11,9,9,8],0x1,0x0,1197⟩,
  ⟨[11,11,9,9,9],0x1,0x0,1198⟩,
  ⟨[11,11,10,9,8],0x1,0x0,1199⟩,
  ⟨[11,11,10,9,9],0x1,0x0,1200⟩,
  ⟨[11,11,10,10,7],0x1,0x0,1201⟩,
  ⟨[11,11,10,10,8],0x1,0x0,1202⟩]
def gateData147 : Array RowGate := #[
  ⟨[11,11,10,10,9],0x1,0x0,1203⟩,
  ⟨[11,11,10,10,10],0x1,0x0,1204⟩,
  ⟨[11,11,11,9,8],0x1,0x0,1205⟩,
  ⟨[11,11,11,9,9],0x1,0x0,1206⟩,
  ⟨[11,11,11,10,7],0x1,0x0,1207⟩,
  ⟨[11,11,11,10,8],0x1,0x0,1208⟩,
  ⟨[11,11,11,10,9],0x1,0x0,1209⟩,
  ⟨[11,11,11,10,10],0x1,0x0,1210⟩,
  ⟨[11,11,11,11,6],0x1,0x0,1211⟩,
  ⟨[11,11,11,11,7],0x1,0x0,1212⟩,
  ⟨[11,11,11,11,8],0x1,0x0,1213⟩,
  ⟨[11,11,11,11,10],0x1,0x0,1215⟩,
  ⟨[11,11,11,11,11],0x1,0x0,1216⟩,
  ⟨[11,11,11,11,13],0x1,0x0,1217⟩,
  ⟨[11,11,11,12,12],0x1,0x0,1218⟩,
  ⟨[11,11,12,12,14],0x1,0x0,1219⟩]
def gateData148 : Array RowGate := #[
  ⟨[11,11,12,13,13],0x1,0x0,1220⟩,
  ⟨[12,9,9,9,8],0x1,0x0,1187⟩,
  ⟨[12,9,9,9,9],0x1,0x0,1188⟩,
  ⟨[12,10,9,9,8],0x1,0x0,1189⟩,
  ⟨[12,10,9,9,9],0x1,0x0,1190⟩,
  ⟨[12,10,10,9,8],0x1,0x0,1191⟩,
  ⟨[12,10,10,9,9],0x1,0x0,1192⟩,
  ⟨[12,10,10,10,7],0x1,0x0,1193⟩,
  ⟨[12,10,10,10,8],0x1,0x0,1194⟩,
  ⟨[12,10,10,10,9],0x1,0x0,1195⟩,
  ⟨[12,10,10,10,10],0x1,0x0,1196⟩,
  ⟨[12,11,9,9,8],0x1,0x0,1197⟩,
  ⟨[12,11,9,9,9],0x1,0x0,1198⟩,
  ⟨[12,11,10,9,8],0x1,0x0,1199⟩,
  ⟨[12,11,10,9,9],0x1,0x0,1200⟩,
  ⟨[12,11,10,10,7],0x1,0x0,1201⟩]
def gateData149 : Array RowGate := #[
  ⟨[12,11,10,10,8],0x1,0x0,1202⟩,
  ⟨[12,11,10,10,9],0x1,0x0,1203⟩,
  ⟨[12,11,10,10,10],0x1,0x0,1204⟩,
  ⟨[12,11,11,9,8],0x1,0x0,1205⟩,
  ⟨[12,11,11,9,9],0x1,0x0,1206⟩,
  ⟨[12,11,11,10,7],0x1,0x0,1207⟩,
  ⟨[12,11,11,10,8],0x1,0x0,1208⟩,
  ⟨[12,11,11,10,9],0x1,0x0,1209⟩,
  ⟨[12,11,11,10,10],0x1,0x0,1210⟩,
  ⟨[12,11,11,11,6],0x1,0x0,1211⟩,
  ⟨[12,11,11,11,7],0x1,0x0,1212⟩,
  ⟨[12,11,11,11,8],0x1,0x0,1213⟩,
  ⟨[12,12,9,9,8],0x1,0x0,1221⟩,
  ⟨[12,12,9,9,9],0x1,0x0,1222⟩,
  ⟨[12,12,10,9,8],0x1,0x0,1223⟩,
  ⟨[12,12,10,9,9],0x1,0x0,1224⟩]
def gateData150 : Array RowGate := #[
  ⟨[12,12,10,10,7],0x1,0x0,1225⟩,
  ⟨[12,12,10,10,8],0x1,0x0,1226⟩,
  ⟨[12,12,10,10,9],0x1,0x0,1227⟩,
  ⟨[12,12,10,10,10],0x1,0x0,1228⟩,
  ⟨[12,12,11,9,8],0x1,0x0,1229⟩,
  ⟨[12,12,11,9,9],0x1,0x0,1230⟩,
  ⟨[12,12,11,10,7],0x1,0x0,1231⟩,
  ⟨[12,12,11,10,8],0x1,0x0,1232⟩,
  ⟨[12,12,11,10,9],0x1,0x0,1233⟩,
  ⟨[12,12,11,11,7],0x1,0x0,1236⟩,
  ⟨[12,12,11,11,8],0x1,0x0,1237⟩,
  ⟨[12,12,12,9,8],0x1,0x0,1241⟩,
  ⟨[12,12,12,9,9],0x1,0x0,1242⟩,
  ⟨[12,12,12,10,7],0x1,0x0,1243⟩,
  ⟨[12,12,12,10,8],0x1,0x0,1244⟩,
  ⟨[12,12,12,11,6],0x1,0x0,1247⟩]
def gateData151 : Array RowGate := #[
  ⟨[12,12,12,11,7],0x1,0x0,1248⟩,
  ⟨[12,12,12,12,6],0x1,0x0,1253⟩,
  ⟨[13,9,9,9,8],0x1,0x0,1187⟩,
  ⟨[13,9,9,9,9],0x1,0x0,1188⟩,
  ⟨[13,10,9,9,8],0x1,0x0,1189⟩,
  ⟨[13,10,9,9,9],0x1,0x0,1190⟩,
  ⟨[13,10,10,9,8],0x1,0x0,1191⟩,
  ⟨[13,10,10,9,9],0x1,0x0,1192⟩,
  ⟨[13,10,10,10,7],0x1,0x0,1193⟩,
  ⟨[13,10,10,10,8],0x1,0x0,1194⟩,
  ⟨[13,10,10,10,9],0x1,0x0,1195⟩,
  ⟨[13,10,10,10,10],0x1,0x0,1196⟩,
  ⟨[13,11,9,9,8],0x1,0x0,1197⟩,
  ⟨[13,11,9,9,9],0x1,0x0,1198⟩,
  ⟨[13,11,10,9,8],0x1,0x0,1199⟩,
  ⟨[13,11,10,9,9],0x1,0x0,1200⟩]
def gateData152 : Array RowGate := #[
  ⟨[13,11,10,10,7],0x1,0x0,1201⟩,
  ⟨[13,11,10,10,8],0x1,0x0,1202⟩,
  ⟨[13,11,10,10,9],0x1,0x0,1203⟩,
  ⟨[13,11,11,9,8],0x1,0x0,1205⟩,
  ⟨[13,11,11,9,9],0x1,0x0,1206⟩,
  ⟨[13,11,11,10,7],0x1,0x0,1207⟩,
  ⟨[13,11,11,10,8],0x1,0x0,1208⟩,
  ⟨[13,11,11,11,6],0x1,0x0,1211⟩,
  ⟨[13,11,11,11,7],0x1,0x0,1212⟩,
  ⟨[13,12,9,9,8],0x1,0x0,1221⟩,
  ⟨[13,12,9,9,9],0x1,0x0,1222⟩,
  ⟨[13,12,10,9,8],0x1,0x0,1223⟩,
  ⟨[13,12,10,9,9],0x1,0x0,1224⟩,
  ⟨[13,12,10,10,7],0x1,0x0,1225⟩,
  ⟨[13,12,10,10,8],0x1,0x0,1226⟩,
  ⟨[13,12,11,9,8],0x1,0x0,1229⟩]
def gateData153 : Array RowGate := #[
  ⟨[13,12,11,10,7],0x1,0x0,1231⟩,
  ⟨[13,13,9,9,8],0x1,0x0,1260⟩,
  ⟨[13,13,9,9,9],0x1,0x0,1261⟩,
  ⟨[13,13,10,9,8],0x1,0x0,1262⟩,
  ⟨[13,13,10,10,7],0x1,0x0,1264⟩,
  ⟨[14,9,9,9,8],0x1,0x0,1187⟩,
  ⟨[14,9,9,9,9],0x1,0x0,1188⟩,
  ⟨[14,10,9,9,8],0x1,0x0,1189⟩,
  ⟨[14,10,9,9,9],0x1,0x0,1190⟩,
  ⟨[14,10,10,9,8],0x1,0x0,1191⟩,
  ⟨[14,10,10,9,9],0x1,0x0,1192⟩,
  ⟨[14,10,10,10,7],0x1,0x0,1193⟩,
  ⟨[14,10,10,10,8],0x1,0x0,1194⟩,
  ⟨[14,11,9,9,8],0x1,0x0,1197⟩,
  ⟨[14,11,9,9,9],0x1,0x0,1198⟩,
  ⟨[14,11,10,9,8],0x1,0x0,1199⟩]
def gateData154 : Array RowGate := #[
  ⟨[14,11,10,10,7],0x1,0x0,1201⟩,
  ⟨[14,12,9,9,8],0x1,0x0,1221⟩,
  ⟨[14,13,13,13,13],0x1,0x0,1325⟩,
  ⟨[14,14,13,13,12],0x1,0x0,1390⟩,
  ⟨[14,14,14,12,12],0x1,0x0,1409⟩,
  ⟨[14,14,14,13,11],0x1,0x0,1415⟩,
  ⟨[14,14,14,14,10],0x1,0x0,1420⟩,
  ⟨[15,9,9,9,8],0x1,0x0,1187⟩,
  ⟨[15,9,9,9,9],0x1,0x0,1188⟩,
  ⟨[15,10,9,9,8],0x1,0x0,1189⟩,
  ⟨[15,13,13,13,12],0x1,0x0,1324⟩,
  ⟨[15,14,13,12,12],0x1,0x0,1383⟩,
  ⟨[15,14,13,13,11],0x1,0x0,1389⟩,
  ⟨[15,14,14,12,11],0x1,0x0,1408⟩,
  ⟨[15,14,14,13,10],0x1,0x0,1414⟩,
  ⟨[15,14,14,14,9],0x1,0x0,1419⟩]
def gateData155 : Array RowGate := #[
  ⟨[15,15,12,12,12],0x1,0x0,1462⟩,
  ⟨[15,15,13,12,11],0x1,0x0,1480⟩,
  ⟨[15,15,13,13,10],0x1,0x0,1485⟩,
  ⟨[15,15,14,11,11],0x1,0x0,1497⟩,
  ⟨[15,15,14,12,10],0x1,0x0,1502⟩,
  ⟨[15,15,14,13,9],0x1,0x0,1506⟩,
  ⟨[15,15,14,14,8],0x1,0x0,1509⟩,
  ⟨[15,15,15,11,10],0x1,0x0,1520⟩,
  ⟨[15,15,15,12,9],0x1,0x0,1524⟩,
  ⟨[15,15,15,13,8],0x1,0x0,1527⟩,
  ⟨[15,15,15,14,7],0x1,0x0,1530⟩,
  ⟨[15,15,15,15,6],0x1,0x0,1532⟩,
  ⟨[16,13,13,12,12],0x1,0x0,1317⟩,
  ⟨[16,13,13,13,11],0x1,0x0,1323⟩,
  ⟨[16,14,12,12,12],0x1,0x0,1364⟩,
  ⟨[16,14,13,12,11],0x1,0x0,1382⟩]
def gateData156 : Array RowGate := #[
  ⟨[16,14,13,13,10],0x1,0x0,1388⟩,
  ⟨[16,14,14,11,11],0x1,0x0,1402⟩,
  ⟨[16,14,14,12,10],0x1,0x0,1407⟩,
  ⟨[16,14,14,13,9],0x1,0x0,1413⟩,
  ⟨[16,14,14,14,8],0x1,0x0,1418⟩,
  ⟨[16,15,12,12,11],0x1,0x0,1461⟩,
  ⟨[16,15,13,11,11],0x1,0x0,1474⟩,
  ⟨[16,15,13,12,10],0x1,0x0,1479⟩,
  ⟨[16,15,13,13,9],0x1,0x0,1484⟩,
  ⟨[16,15,14,11,10],0x1,0x0,1496⟩,
  ⟨[16,15,14,12,9],0x1,0x0,1501⟩,
  ⟨[16,15,14,13,8],0x1,0x0,1505⟩,
  ⟨[16,15,14,14,7],0x1,0x0,1508⟩,
  ⟨[16,15,15,10,10],0x1,0x0,1515⟩,
  ⟨[16,15,15,11,9],0x1,0x0,1519⟩,
  ⟨[16,15,15,12,8],0x1,0x0,1523⟩]
def gateData157 : Array RowGate := #[
  ⟨[16,15,15,13,7],0x1,0x0,1526⟩,
  ⟨[16,15,15,14,6],0x1,0x0,1529⟩,
  ⟨[16,15,15,15,5],0x1,0x0,1531⟩,
  ⟨[16,16,12,11,11],0x1,0x0,1564⟩,
  ⟨[16,16,12,12,10],0x1,0x0,1569⟩,
  ⟨[16,16,13,11,10],0x1,0x0,1580⟩,
  ⟨[16,16,13,12,9],0x1,0x0,1584⟩,
  ⟨[16,16,13,13,8],0x1,0x0,1587⟩,
  ⟨[16,16,14,10,10],0x1,0x0,1593⟩,
  ⟨[16,16,14,11,9],0x1,0x0,1597⟩,
  ⟨[16,16,14,12,8],0x1,0x0,1600⟩,
  ⟨[16,16,14,13,7],0x1,0x0,1602⟩,
  ⟨[16,16,14,14,6],0x1,0x0,1603⟩,
  ⟨[16,16,15,10,9],0x1,0x0,1608⟩,
  ⟨[16,16,15,11,8],0x1,0x0,1611⟩,
  ⟨[16,16,15,12,7],0x1,0x0,1613⟩]
def gateData158 : Array RowGate := #[
  ⟨[16,16,15,13,6],0x1,0x0,1614⟩,
  ⟨[16,16,15,14,5],0x1,0x0,1615⟩,
  ⟨[16,16,16,9,9],0x1,0x0,1617⟩,
  ⟨[16,16,16,10,8],0x1,0x0,1619⟩,
  ⟨[16,16,16,11,7],0x1,0x0,1621⟩,
  ⟨[16,16,16,12,6],0x1,0x0,1622⟩,
  ⟨[17,13,12,12,12],0x1,0x0,1298⟩,
  ⟨[17,13,13,12,11],0x1,0x0,1316⟩,
  ⟨[17,13,13,13,10],0x1,0x0,1322⟩,
  ⟨[17,14,12,12,11],0x1,0x0,1363⟩,
  ⟨[17,14,13,11,11],0x1,0x0,1376⟩,
  ⟨[17,14,13,12,10],0x1,0x0,1381⟩,
  ⟨[17,14,13,13,9],0x1,0x0,1387⟩,
  ⟨[17,14,14,11,10],0x1,0x0,1401⟩,
  ⟨[17,14,14,12,9],0x1,0x0,1406⟩,
  ⟨[17,14,14,13,8],0x1,0x0,1412⟩]
def gateData159 : Array RowGate := #[
  ⟨[17,14,14,14,7],0x1,0x0,1417⟩,
  ⟨[17,15,12,11,11],0x1,0x0,1455⟩,
  ⟨[17,15,12,12,10],0x1,0x0,1460⟩,
  ⟨[17,15,13,11,10],0x1,0x0,1473⟩,
  ⟨[17,15,13,12,9],0x1,0x0,1478⟩,
  ⟨[17,15,13,13,8],0x1,0x0,1483⟩,
  ⟨[17,15,14,10,10],0x1,0x0,1491⟩,
  ⟨[17,15,14,11,9],0x1,0x0,1495⟩,
  ⟨[17,15,14,12,8],0x1,0x0,1500⟩,
  ⟨[17,15,14,13,7],0x1,0x0,1504⟩,
  ⟨[17,15,14,14,6],0x1,0x0,1507⟩,
  ⟨[17,15,15,10,9],0x1,0x0,1514⟩,
  ⟨[17,15,15,11,8],0x1,0x0,1518⟩,
  ⟨[17,15,15,12,7],0x1,0x0,1522⟩,
  ⟨[17,15,15,13,6],0x1,0x0,1525⟩,
  ⟨[17,15,15,14,5],0x1,0x0,1528⟩]
def gateData160 : Array RowGate := #[
  ⟨[17,16,11,11,11],0x1,0x0,1552⟩,
  ⟨[17,16,12,11,10],0x1,0x0,1563⟩,
  ⟨[17,16,12,12,9],0x1,0x0,1568⟩,
  ⟨[17,16,13,10,10],0x1,0x0,1575⟩,
  ⟨[17,16,13,11,9],0x1,0x0,1579⟩,
  ⟨[17,16,13,12,8],0x1,0x0,1583⟩,
  ⟨[17,16,13,13,7],0x1,0x0,1586⟩,
  ⟨[17,16,14,10,9],0x1,0x0,1592⟩,
  ⟨[17,16,14,11,8],0x1,0x0,1596⟩,
  ⟨[17,16,14,12,7],0x1,0x0,1599⟩,
  ⟨[17,16,14,13,6],0x1,0x0,1601⟩,
  ⟨[17,16,15,9,9],0x1,0x0,1605⟩,
  ⟨[17,16,15,10,8],0x1,0x0,1607⟩,
  ⟨[17,16,15,11,7],0x1,0x0,1610⟩,
  ⟨[17,16,15,12,6],0x1,0x0,1612⟩,
  ⟨[17,16,16,9,8],0x1,0x0,1616⟩]
def gateData161 : Array RowGate := #[
  ⟨[17,16,16,10,7],0x1,0x0,1618⟩,
  ⟨[17,16,16,11,6],0x1,0x0,1620⟩,
  ⟨[17,17,11,11,10],0x1,0x0,1641⟩,
  ⟨[17,17,12,10,10],0x1,0x0,1647⟩,
  ⟨[17,17,12,11,9],0x1,0x0,1651⟩,
  ⟨[17,17,12,12,8],0x1,0x0,1654⟩,
  ⟨[17,17,13,10,9],0x1,0x0,1659⟩,
  ⟨[17,17,13,11,8],0x1,0x0,1662⟩,
  ⟨[17,17,13,12,7],0x1,0x0,1664⟩,
  ⟨[17,17,13,13,6],0x1,0x0,1665⟩,
  ⟨[17,17,14,9,9],0x1,0x0,1667⟩,
  ⟨[17,17,14,10,8],0x1,0x0,1669⟩,
  ⟨[17,17,14,11,7],0x1,0x0,1671⟩,
  ⟨[17,17,14,12,6],0x1,0x0,1672⟩,
  ⟨[17,17,15,9,8],0x1,0x0,1673⟩,
  ⟨[17,17,15,10,7],0x1,0x0,1674⟩]
def gateData162 : Array RowGate := #[
  ⟨[17,17,15,11,6],0x1,0x0,1675⟩,
  ⟨[18,12,12,12,12],0x1,0x0,1259⟩,
  ⟨[18,13,12,12,11],0x1,0x0,1297⟩,
  ⟨[18,13,13,11,11],0x1,0x0,1310⟩,
  ⟨[18,13,13,12,10],0x1,0x0,1315⟩,
  ⟨[18,13,13,13,9],0x1,0x0,1321⟩,
  ⟨[18,14,12,11,11],0x1,0x0,1357⟩,
  ⟨[18,14,12,12,10],0x1,0x0,1362⟩,
  ⟨[18,14,13,11,10],0x1,0x0,1375⟩,
  ⟨[18,14,13,12,9],0x1,0x0,1380⟩,
  ⟨[18,14,13,13,8],0x1,0x0,1386⟩,
  ⟨[18,14,14,10,10],0x1,0x0,1396⟩,
  ⟨[18,14,14,11,9],0x1,0x0,1400⟩,
  ⟨[18,14,14,12,8],0x1,0x0,1405⟩,
  ⟨[18,14,14,13,7],0x1,0x0,1411⟩,
  ⟨[18,14,14,14,6],0x1,0x0,1416⟩]
def gateData163 : Array RowGate := #[
  ⟨[18,15,11,11,11],0x1,0x0,1443⟩,
  ⟨[18,15,12,11,10],0x1,0x0,1454⟩,
  ⟨[18,15,12,12,9],0x1,0x0,1459⟩,
  ⟨[18,15,13,10,10],0x1,0x0,1468⟩,
  ⟨[18,15,13,11,9],0x1,0x0,1472⟩,
  ⟨[18,15,13,12,8],0x1,0x0,1477⟩,
  ⟨[18,15,13,13,7],0x1,0x0,1482⟩,
  ⟨[18,15,14,10,9],0x1,0x0,1490⟩,
  ⟨[18,15,14,11,8],0x1,0x0,1494⟩,
  ⟨[18,15,14,12,7],0x1,0x0,1499⟩,
  ⟨[18,15,14,13,6],0x1,0x0,1503⟩,
  ⟨[18,15,15,9,9],0x1,0x0,1511⟩,
  ⟨[18,15,15,10,8],0x1,0x0,1513⟩,
  ⟨[18,15,15,11,7],0x1,0x0,1517⟩,
  ⟨[18,15,15,12,6],0x1,0x0,1521⟩,
  ⟨[18,16,11,11,10],0x1,0x0,1551⟩]
def gateData164 : Array RowGate := #[
  ⟨[18,16,12,10,10],0x1,0x0,1558⟩,
  ⟨[18,16,12,11,9],0x1,0x0,1562⟩,
  ⟨[18,16,12,12,8],0x1,0x0,1567⟩,
  ⟨[18,16,13,10,9],0x1,0x0,1574⟩,
  ⟨[18,16,13,11,8],0x1,0x0,1578⟩,
  ⟨[18,16,13,12,7],0x1,0x0,1582⟩,
  ⟨[18,16,13,13,6],0x1,0x0,1585⟩,
  ⟨[18,16,14,9,9],0x1,0x0,1589⟩,
  ⟨[18,16,14,10,8],0x1,0x0,1591⟩,
  ⟨[18,16,14,11,7],0x1,0x0,1595⟩,
  ⟨[18,16,14,12,6],0x1,0x0,1598⟩,
  ⟨[18,16,15,9,8],0x1,0x0,1604⟩,
  ⟨[18,16,15,10,7],0x1,0x0,1606⟩,
  ⟨[18,16,15,11,6],0x1,0x0,1609⟩,
  ⟨[18,17,11,10,10],0x1,0x0,1636⟩,
  ⟨[18,17,11,11,9],0x1,0x0,1640⟩]
def gateData165 : Array RowGate := #[
  ⟨[18,17,12,10,9],0x1,0x0,1646⟩,
  ⟨[18,17,12,11,8],0x1,0x0,1650⟩,
  ⟨[18,17,12,12,7],0x1,0x0,1653⟩,
  ⟨[18,17,13,9,9],0x1,0x0,1656⟩,
  ⟨[18,17,13,10,8],0x1,0x0,1658⟩,
  ⟨[18,17,13,11,7],0x1,0x0,1661⟩,
  ⟨[18,17,13,12,6],0x1,0x0,1663⟩,
  ⟨[18,17,14,9,8],0x1,0x0,1666⟩,
  ⟨[18,17,14,10,7],0x1,0x0,1668⟩,
  ⟨[18,17,14,11,6],0x1,0x0,1670⟩,
  ⟨[18,18,10,10,10],0x1,0x0,1685⟩,
  ⟨[18,18,11,10,9],0x1,0x0,1690⟩,
  ⟨[18,18,11,11,8],0x1,0x0,1693⟩,
  ⟨[18,18,12,9,9],0x1,0x0,1695⟩,
  ⟨[18,18,12,10,8],0x1,0x0,1697⟩,
  ⟨[18,18,12,11,7],0x1,0x0,1699⟩]
def gateData166 : Array RowGate := #[
  ⟨[18,18,12,12,6],0x1,0x0,1700⟩,
  ⟨[18,18,13,9,8],0x1,0x0,1701⟩,
  ⟨[18,18,13,10,7],0x1,0x0,1702⟩,
  ⟨[18,18,13,11,6],0x1,0x0,1703⟩,
  ⟨[19,12,12,12,11],0x1,0x0,1258⟩,
  ⟨[19,13,12,11,11],0x1,0x0,1291⟩,
  ⟨[19,13,12,12,10],0x1,0x0,1296⟩,
  ⟨[19,13,13,11,10],0x1,0x0,1309⟩,
  ⟨[19,13,13,12,9],0x1,0x0,1314⟩,
  ⟨[19,13,13,13,8],0x1,0x0,1320⟩,
  ⟨[19,14,11,11,11],0x1,0x0,1345⟩,
  ⟨[19,14,12,11,10],0x1,0x0,1356⟩,
  ⟨[19,14,12,12,9],0x1,0x0,1361⟩,
  ⟨[19,14,13,10,10],0x1,0x0,1370⟩,
  ⟨[19,14,13,11,9],0x1,0x0,1374⟩,
  ⟨[19,14,13,12,8],0x1,0x0,1379⟩]
def gateData167 : Array RowGate := #[
  ⟨[19,14,13,13,7],0x1,0x0,1385⟩,
  ⟨[19,14,14,10,9],0x1,0x0,1395⟩,
  ⟨[19,14,14,11,8],0x1,0x0,1399⟩,
  ⟨[19,14,14,12,7],0x1,0x0,1404⟩,
  ⟨[19,14,14,13,6],0x1,0x0,1410⟩,
  ⟨[19,15,11,11,10],0x1,0x0,1442⟩,
  ⟨[19,15,12,10,10],0x1,0x0,1449⟩,
  ⟨[19,15,12,11,9],0x1,0x0,1453⟩,
  ⟨[19,15,12,12,8],0x1,0x0,1458⟩,
  ⟨[19,15,13,10,9],0x1,0x0,1467⟩,
  ⟨[19,15,13,11,8],0x1,0x0,1471⟩,
  ⟨[19,15,13,12,7],0x1,0x0,1476⟩,
  ⟨[19,15,13,13,6],0x1,0x0,1481⟩,
  ⟨[19,15,14,9,9],0x1,0x0,1487⟩,
  ⟨[19,15,14,10,8],0x1,0x0,1489⟩,
  ⟨[19,15,14,11,7],0x1,0x0,1493⟩]
def gateData168 : Array RowGate := #[
  ⟨[19,15,14,12,6],0x1,0x0,1498⟩,
  ⟨[19,15,15,9,8],0x1,0x0,1510⟩,
  ⟨[19,15,15,10,7],0x1,0x0,1512⟩,
  ⟨[19,15,15,11,6],0x1,0x0,1516⟩,
  ⟨[19,16,11,10,10],0x1,0x0,1546⟩,
  ⟨[19,16,11,11,9],0x1,0x0,1550⟩,
  ⟨[19,16,12,10,9],0x1,0x0,1557⟩,
  ⟨[19,16,12,11,8],0x1,0x0,1561⟩,
  ⟨[19,16,12,12,7],0x1,0x0,1566⟩,
  ⟨[19,16,13,9,9],0x1,0x0,1571⟩,
  ⟨[19,16,13,10,8],0x1,0x0,1573⟩,
  ⟨[19,16,13,11,7],0x1,0x0,1577⟩,
  ⟨[19,16,13,12,6],0x1,0x0,1581⟩,
  ⟨[19,16,14,9,8],0x1,0x0,1588⟩,
  ⟨[19,16,14,10,7],0x1,0x0,1590⟩,
  ⟨[19,16,14,11,6],0x1,0x0,1594⟩]
def gateData169 : Array RowGate := #[
  ⟨[19,17,10,10,10],0x1,0x0,1630⟩,
  ⟨[19,17,11,10,9],0x1,0x0,1635⟩,
  ⟨[19,17,11,11,8],0x1,0x0,1639⟩,
  ⟨[19,17,12,9,9],0x1,0x0,1643⟩,
  ⟨[19,17,12,10,8],0x1,0x0,1645⟩,
  ⟨[19,17,12,11,7],0x1,0x0,1649⟩,
  ⟨[19,17,12,12,6],0x1,0x0,1652⟩,
  ⟨[19,17,13,9,8],0x1,0x0,1655⟩,
  ⟨[19,17,13,10,7],0x1,0x0,1657⟩,
  ⟨[19,17,13,11,6],0x1,0x0,1660⟩,
  ⟨[19,18,10,10,9],0x1,0x0,1684⟩,
  ⟨[19,18,11,9,9],0x1,0x0,1687⟩,
  ⟨[19,18,11,10,8],0x1,0x0,1689⟩,
  ⟨[19,18,11,11,7],0x1,0x0,1692⟩,
  ⟨[19,18,12,9,8],0x1,0x0,1694⟩,
  ⟨[19,18,12,10,7],0x1,0x0,1696⟩]
def gateData170 : Array RowGate := #[
  ⟨[19,18,12,11,6],0x1,0x0,1698⟩,
  ⟨[19,19,10,9,9],0x1,0x0,1714⟩,
  ⟨[19,19,10,10,8],0x1,0x0,1716⟩,
  ⟨[19,19,11,9,8],0x1,0x0,1717⟩,
  ⟨[19,19,11,10,7],0x1,0x0,1718⟩,
  ⟨[19,19,11,11,6],0x1,0x0,1719⟩,
  ⟨[20,12,12,11,11],0x1,0x0,1252⟩,
  ⟨[20,12,12,12,10],0x1,0x0,1257⟩,
  ⟨[20,13,11,11,11],0x1,0x0,1279⟩,
  ⟨[20,13,12,11,10],0x1,0x0,1290⟩,
  ⟨[20,13,12,12,9],0x1,0x0,1295⟩,
  ⟨[20,13,13,10,10],0x1,0x0,1304⟩,
  ⟨[20,13,13,11,9],0x1,0x0,1308⟩,
  ⟨[20,13,13,12,8],0x1,0x0,1313⟩,
  ⟨[20,13,13,13,7],0x1,0x0,1319⟩,
  ⟨[20,14,11,11,10],0x1,0x0,1344⟩]
def gateData171 : Array RowGate := #[
  ⟨[20,14,12,10,10],0x1,0x0,1351⟩,
  ⟨[20,14,12,11,9],0x1,0x0,1355⟩,
  ⟨[20,14,12,12,8],0x1,0x0,1360⟩,
  ⟨[20,14,13,10,9],0x1,0x0,1369⟩,
  ⟨[20,14,13,11,8],0x1,0x0,1373⟩,
  ⟨[20,14,13,12,7],0x1,0x0,1378⟩,
  ⟨[20,14,13,13,6],0x1,0x0,1384⟩,
  ⟨[20,14,14,9,9],0x1,0x0,1392⟩,
  ⟨[20,14,14,10,8],0x1,0x0,1394⟩,
  ⟨[20,14,14,11,7],0x1,0x0,1398⟩,
  ⟨[20,14,14,12,6],0x1,0x0,1403⟩,
  ⟨[20,15,11,10,10],0x1,0x0,1437⟩,
  ⟨[20,15,11,11,9],0x1,0x0,1441⟩,
  ⟨[20,15,12,10,9],0x1,0x0,1448⟩,
  ⟨[20,15,12,11,8],0x1,0x0,1452⟩,
  ⟨[20,15,12,12,7],0x1,0x0,1457⟩]
def gateData172 : Array RowGate := #[
  ⟨[20,15,13,9,9],0x1,0x0,1464⟩,
  ⟨[20,15,13,10,8],0x1,0x0,1466⟩,
  ⟨[20,15,13,11,7],0x1,0x0,1470⟩,
  ⟨[20,15,13,12,6],0x1,0x0,1475⟩,
  ⟨[20,15,14,9,8],0x1,0x0,1486⟩,
  ⟨[20,15,14,10,7],0x1,0x0,1488⟩,
  ⟨[20,15,14,11,6],0x1,0x0,1492⟩,
  ⟨[20,16,10,10,10],0x1,0x0,1540⟩,
  ⟨[20,16,11,10,9],0x1,0x0,1545⟩,
  ⟨[20,16,11,11,8],0x1,0x0,1549⟩,
  ⟨[20,16,12,9,9],0x1,0x0,1554⟩,
  ⟨[20,16,12,10,8],0x1,0x0,1556⟩,
  ⟨[20,16,12,11,7],0x1,0x0,1560⟩,
  ⟨[20,16,12,12,6],0x1,0x0,1565⟩,
  ⟨[20,16,13,9,8],0x1,0x0,1570⟩,
  ⟨[20,16,13,10,7],0x1,0x0,1572⟩]
def gateData173 : Array RowGate := #[
  ⟨[20,16,13,11,6],0x1,0x0,1576⟩,
  ⟨[20,17,10,10,9],0x1,0x0,1629⟩,
  ⟨[20,17,11,9,9],0x1,0x0,1632⟩,
  ⟨[20,17,11,10,8],0x1,0x0,1634⟩,
  ⟨[20,17,11,11,7],0x1,0x0,1638⟩,
  ⟨[20,17,12,9,8],0x1,0x0,1642⟩,
  ⟨[20,17,12,10,7],0x1,0x0,1644⟩,
  ⟨[20,17,12,11,6],0x1,0x0,1648⟩,
  ⟨[20,18,10,9,9],0x1,0x0,1681⟩,
  ⟨[20,18,10,10,8],0x1,0x0,1683⟩,
  ⟨[20,18,11,9,8],0x1,0x0,1686⟩,
  ⟨[20,18,11,10,7],0x1,0x0,1688⟩,
  ⟨[20,18,11,11,6],0x1,0x0,1691⟩,
  ⟨[20,19,9,9,9],0x1,0x0,1712⟩,
  ⟨[20,19,10,9,8],0x1,0x0,1713⟩,
  ⟨[20,19,10,10,7],0x1,0x0,1715⟩]
def gateData174 : Array RowGate := #[
  ⟨[20,20,9,9,8],0x1,0x0,1734⟩,
  ⟨[21,12,11,11,11],0x1,0x0,1240⟩,
  ⟨[21,12,12,11,10],0x1,0x0,1251⟩,
  ⟨[21,12,12,12,9],0x1,0x0,1256⟩,
  ⟨[21,13,11,11,10],0x1,0x0,1278⟩,
  ⟨[21,13,12,10,10],0x1,0x0,1285⟩,
  ⟨[21,13,12,11,9],0x1,0x0,1289⟩,
  ⟨[21,13,12,12,8],0x1,0x0,1294⟩,
  ⟨[21,13,13,10,9],0x1,0x0,1303⟩,
  ⟨[21,13,13,11,8],0x1,0x0,1307⟩,
  ⟨[21,13,13,12,7],0x1,0x0,1312⟩,
  ⟨[21,13,13,13,6],0x1,0x0,1318⟩,
  ⟨[21,14,11,10,10],0x1,0x0,1339⟩,
  ⟨[21,14,11,11,9],0x1,0x0,1343⟩,
  ⟨[21,14,12,10,9],0x1,0x0,1350⟩,
  ⟨[21,14,12,11,8],0x1,0x0,1354⟩]
def gateData175 : Array RowGate := #[
  ⟨[21,14,12,12,7],0x1,0x0,1359⟩,
  ⟨[21,14,13,9,9],0x1,0x0,1366⟩,
  ⟨[21,14,13,10,8],0x1,0x0,1368⟩,
  ⟨[21,14,13,11,7],0x1,0x0,1372⟩,
  ⟨[21,14,13,12,6],0x1,0x0,1377⟩,
  ⟨[21,14,14,9,8],0x1,0x0,1391⟩,
  ⟨[21,14,14,10,7],0x1,0x0,1393⟩,
  ⟨[21,14,14,11,6],0x1,0x0,1397⟩,
  ⟨[21,15,10,10,10],0x1,0x0,1431⟩,
  ⟨[21,15,11,10,9],0x1,0x0,1436⟩,
  ⟨[21,15,11,11,8],0x1,0x0,1440⟩,
  ⟨[21,15,12,9,9],0x1,0x0,1445⟩,
  ⟨[21,15,12,10,8],0x1,0x0,1447⟩,
  ⟨[21,15,12,11,7],0x1,0x0,1451⟩,
  ⟨[21,15,12,12,6],0x1,0x0,1456⟩,
  ⟨[21,15,13,9,8],0x1,0x0,1463⟩]
def gateData176 : Array RowGate := #[
  ⟨[21,15,13,10,7],0x1,0x0,1465⟩,
  ⟨[21,15,13,11,6],0x1,0x0,1469⟩,
  ⟨[21,16,10,10,9],0x1,0x0,1539⟩,
  ⟨[21,16,11,9,9],0x1,0x0,1542⟩,
  ⟨[21,16,11,10,8],0x1,0x0,1544⟩,
  ⟨[21,16,11,11,7],0x1,0x0,1548⟩,
  ⟨[21,16,12,9,8],0x1,0x0,1553⟩,
  ⟨[21,16,12,10,7],0x1,0x0,1555⟩,
  ⟨[21,16,12,11,6],0x1,0x0,1559⟩,
  ⟨[21,17,10,9,9],0x1,0x0,1626⟩,
  ⟨[21,17,10,10,8],0x1,0x0,1628⟩,
  ⟨[21,17,11,9,8],0x1,0x0,1631⟩,
  ⟨[21,17,11,10,7],0x1,0x0,1633⟩,
  ⟨[21,17,11,11,6],0x1,0x0,1637⟩,
  ⟨[21,18,9,9,9],0x1,0x0,1679⟩,
  ⟨[21,18,10,9,8],0x1,0x0,1680⟩]
def gateData177 : Array RowGate := #[
  ⟨[21,18,10,10,7],0x1,0x0,1682⟩,
  ⟨[21,19,9,9,8],0x1,0x0,1711⟩,
  ⟨[22,11,11,11,11],0x1,0x0,1216⟩,
  ⟨[22,12,11,11,10],0x1,0x0,1239⟩,
  ⟨[22,12,12,10,10],0x1,0x0,1246⟩,
  ⟨[22,12,12,11,9],0x1,0x0,1250⟩,
  ⟨[22,12,12,12,8],0x1,0x0,1255⟩,
  ⟨[22,13,11,10,10],0x1,0x0,1273⟩,
  ⟨[22,13,11,11,9],0x1,0x0,1277⟩,
  ⟨[22,13,12,10,9],0x1,0x0,1284⟩,
  ⟨[22,13,12,11,8],0x1,0x0,1288⟩,
  ⟨[22,13,12,12,7],0x1,0x0,1293⟩,
  ⟨[22,13,13,9,9],0x1,0x0,1300⟩,
  ⟨[22,13,13,10,8],0x1,0x0,1302⟩,
  ⟨[22,13,13,11,7],0x1,0x0,1306⟩,
  ⟨[22,13,13,12,6],0x1,0x0,1311⟩]
def gateData178 : Array RowGate := #[
  ⟨[22,14,10,10,10],0x1,0x0,1333⟩,
  ⟨[22,14,11,10,9],0x1,0x0,1338⟩,
  ⟨[22,14,11,11,8],0x1,0x0,1342⟩,
  ⟨[22,14,12,9,9],0x1,0x0,1347⟩,
  ⟨[22,14,12,10,8],0x1,0x0,1349⟩,
  ⟨[22,14,12,11,7],0x1,0x0,1353⟩,
  ⟨[22,14,12,12,6],0x1,0x0,1358⟩,
  ⟨[22,14,13,9,8],0x1,0x0,1365⟩,
  ⟨[22,14,13,10,7],0x1,0x0,1367⟩,
  ⟨[22,14,13,11,6],0x1,0x0,1371⟩,
  ⟨[22,15,10,10,9],0x1,0x0,1430⟩,
  ⟨[22,15,11,9,9],0x1,0x0,1433⟩,
  ⟨[22,15,11,10,8],0x1,0x0,1435⟩,
  ⟨[22,15,11,11,7],0x1,0x0,1439⟩,
  ⟨[22,15,12,9,8],0x1,0x0,1444⟩,
  ⟨[22,15,12,10,7],0x1,0x0,1446⟩]
def gateData179 : Array RowGate := #[
  ⟨[22,15,12,11,6],0x1,0x0,1450⟩,
  ⟨[22,16,10,9,9],0x1,0x0,1536⟩,
  ⟨[22,16,10,10,8],0x1,0x0,1538⟩,
  ⟨[22,16,11,9,8],0x1,0x0,1541⟩,
  ⟨[22,16,11,10,7],0x1,0x0,1543⟩,
  ⟨[22,16,11,11,6],0x1,0x0,1547⟩,
  ⟨[22,17,9,9,9],0x1,0x0,1624⟩,
  ⟨[22,17,10,9,8],0x1,0x0,1625⟩,
  ⟨[22,17,10,10,7],0x1,0x0,1627⟩,
  ⟨[22,18,9,9,8],0x1,0x0,1678⟩,
  ⟨[23,11,11,11,10],0x1,0x0,1215⟩,
  ⟨[23,12,11,10,10],0x1,0x0,1234⟩,
  ⟨[23,12,11,11,9],0x1,0x0,1238⟩,
  ⟨[23,12,12,10,9],0x1,0x0,1245⟩,
  ⟨[23,12,12,11,8],0x1,0x0,1249⟩,
  ⟨[23,12,12,12,7],0x1,0x0,1254⟩]
def gateData180 : Array RowGate := #[
  ⟨[23,13,10,10,10],0x1,0x0,1267⟩,
  ⟨[23,13,11,10,9],0x1,0x0,1272⟩,
  ⟨[23,13,11,11,8],0x1,0x0,1276⟩,
  ⟨[23,13,12,9,9],0x1,0x0,1281⟩,
  ⟨[23,13,12,10,8],0x1,0x0,1283⟩,
  ⟨[23,13,12,11,7],0x1,0x0,1287⟩,
  ⟨[23,13,12,12,6],0x1,0x0,1292⟩,
  ⟨[23,13,13,9,8],0x1,0x0,1299⟩,
  ⟨[23,13,13,10,7],0x1,0x0,1301⟩,
  ⟨[23,13,13,11,6],0x1,0x0,1305⟩,
  ⟨[23,14,10,10,9],0x1,0x0,1332⟩,
  ⟨[23,14,11,9,9],0x1,0x0,1335⟩,
  ⟨[23,14,11,10,8],0x1,0x0,1337⟩,
  ⟨[23,14,11,11,7],0x1,0x0,1341⟩,
  ⟨[23,14,12,9,8],0x1,0x0,1346⟩,
  ⟨[23,14,12,10,7],0x1,0x0,1348⟩]
def gateData181 : Array RowGate := #[
  ⟨[23,14,12,11,6],0x1,0x0,1352⟩,
  ⟨[23,15,10,9,9],0x1,0x0,1427⟩,
  ⟨[23,15,10,10,8],0x1,0x0,1429⟩,
  ⟨[23,15,11,9,8],0x1,0x0,1432⟩,
  ⟨[23,15,11,10,7],0x1,0x0,1434⟩,
  ⟨[23,15,11,11,6],0x1,0x0,1438⟩,
  ⟨[23,16,9,9,9],0x1,0x0,1534⟩,
  ⟨[23,16,10,9,8],0x1,0x0,1535⟩,
  ⟨[23,16,10,10,7],0x1,0x0,1537⟩,
  ⟨[23,17,9,9,8],0x1,0x0,1623⟩,
  ⟨[24,11,11,10,10],0x1,0x0,1210⟩,
  ⟨[24,11,11,11,9],0x1,0x0,1214⟩,
  ⟨[24,12,10,10,10],0x1,0x0,1228⟩,
  ⟨[24,12,11,10,9],0x1,0x0,1233⟩,
  ⟨[24,12,11,11,8],0x1,0x0,1237⟩,
  ⟨[24,12,12,9,9],0x1,0x0,1242⟩]
def gateData182 : Array RowGate := #[
  ⟨[24,12,12,10,8],0x1,0x0,1244⟩,
  ⟨[24,12,12,11,7],0x1,0x0,1248⟩,
  ⟨[24,12,12,12,6],0x1,0x0,1253⟩,
  ⟨[24,13,10,10,9],0x1,0x0,1266⟩,
  ⟨[24,13,11,9,9],0x1,0x0,1269⟩,
  ⟨[24,13,11,10,8],0x1,0x0,1271⟩,
  ⟨[24,13,11,11,7],0x1,0x0,1275⟩,
  ⟨[24,13,12,9,8],0x1,0x0,1280⟩,
  ⟨[24,13,12,10,7],0x1,0x0,1282⟩,
  ⟨[24,13,12,11,6],0x1,0x0,1286⟩,
  ⟨[24,14,10,9,9],0x1,0x0,1329⟩,
  ⟨[24,14,10,10,8],0x1,0x0,1331⟩,
  ⟨[24,14,11,9,8],0x1,0x0,1334⟩,
  ⟨[24,14,11,10,7],0x1,0x0,1336⟩,
  ⟨[24,14,11,11,6],0x1,0x0,1340⟩,
  ⟨[24,15,9,9,9],0x1,0x0,1425⟩]
def gateData183 : Array RowGate := #[
  ⟨[24,15,10,9,8],0x1,0x0,1426⟩,
  ⟨[24,15,10,10,7],0x1,0x0,1428⟩,
  ⟨[24,16,9,9,8],0x1,0x0,1533⟩,
  ⟨[25,11,10,10,10],0x1,0x0,1204⟩,
  ⟨[25,11,11,10,9],0x1,0x0,1209⟩,
  ⟨[25,11,11,11,8],0x1,0x0,1213⟩,
  ⟨[25,12,10,10,9],0x1,0x0,1227⟩,
  ⟨[25,12,11,9,9],0x1,0x0,1230⟩,
  ⟨[25,12,11,10,8],0x1,0x0,1232⟩,
  ⟨[25,12,11,11,7],0x1,0x0,1236⟩,
  ⟨[25,12,12,9,8],0x1,0x0,1241⟩,
  ⟨[25,12,12,10,7],0x1,0x0,1243⟩,
  ⟨[25,12,12,11,6],0x1,0x0,1247⟩,
  ⟨[25,13,10,9,9],0x1,0x0,1263⟩,
  ⟨[25,13,10,10,8],0x1,0x0,1265⟩,
  ⟨[25,13,11,9,8],0x1,0x0,1268⟩]
def gateData184 : Array RowGate := #[
  ⟨[25,13,11,10,7],0x1,0x0,1270⟩,
  ⟨[25,13,11,11,6],0x1,0x0,1274⟩,
  ⟨[25,14,9,9,9],0x1,0x0,1327⟩,
  ⟨[25,14,10,9,8],0x1,0x0,1328⟩,
  ⟨[25,14,10,10,7],0x1,0x0,1330⟩,
  ⟨[25,15,9,9,8],0x1,0x0,1424⟩,
  ⟨[26,10,10,10,10],0x1,0x0,1196⟩,
  ⟨[26,11,10,10,9],0x1,0x0,1203⟩,
  ⟨[26,11,11,9,9],0x1,0x0,1206⟩,
  ⟨[26,11,11,10,8],0x1,0x0,1208⟩,
  ⟨[26,11,11,11,7],0x1,0x0,1212⟩,
  ⟨[26,12,10,9,9],0x1,0x0,1224⟩,
  ⟨[26,12,10,10,8],0x1,0x0,1226⟩,
  ⟨[26,12,11,9,8],0x1,0x0,1229⟩,
  ⟨[26,12,11,10,7],0x1,0x0,1231⟩,
  ⟨[26,12,11,11,6],0x1,0x0,1235⟩]
def gateData185 : Array RowGate := #[
  ⟨[26,13,9,9,9],0x1,0x0,1261⟩,
  ⟨[26,13,10,9,8],0x1,0x0,1262⟩,
  ⟨[26,13,10,10,7],0x1,0x0,1264⟩,
  ⟨[26,14,9,9,8],0x1,0x0,1326⟩,
  ⟨[27,10,10,10,9],0x1,0x0,1195⟩,
  ⟨[27,11,10,9,9],0x1,0x0,1200⟩,
  ⟨[27,11,10,10,8],0x1,0x0,1202⟩,
  ⟨[27,11,11,9,8],0x1,0x0,1205⟩,
  ⟨[27,11,11,10,7],0x1,0x0,1207⟩,
  ⟨[27,11,11,11,6],0x1,0x0,1211⟩,
  ⟨[27,12,9,9,9],0x1,0x0,1222⟩,
  ⟨[27,12,10,9,8],0x1,0x0,1223⟩,
  ⟨[27,12,10,10,7],0x1,0x0,1225⟩,
  ⟨[27,13,9,9,8],0x1,0x0,1260⟩,
  ⟨[28,10,10,9,9],0x1,0x0,1192⟩,
  ⟨[28,10,10,10,8],0x1,0x0,1194⟩]
def gateData186 : Array RowGate := #[
  ⟨[28,11,9,9,9],0x1,0x0,1198⟩,
  ⟨[28,11,10,9,8],0x1,0x0,1199⟩,
  ⟨[28,11,10,10,7],0x1,0x0,1201⟩,
  ⟨[28,12,9,9,8],0x1,0x0,1221⟩,
  ⟨[29,10,9,9,9],0x1,0x0,1190⟩,
  ⟨[29,10,10,9,8],0x1,0x0,1191⟩,
  ⟨[29,10,10,10,7],0x1,0x0,1193⟩,
  ⟨[29,11,9,9,8],0x1,0x0,1197⟩,
  ⟨[30,9,9,9,9],0x1,0x0,1188⟩,
  ⟨[30,10,9,9,8],0x1,0x0,1189⟩,
  ⟨[31,9,9,9,8],0x1,0x0,1187⟩,
  ⟨[6,11,11,12,12,14],0x1,0x0,2367⟩,
  ⟨[6,11,11,12,13,13],0x1,0x0,2368⟩,
  ⟨[9,9,9,9,9,8],0x1,0x0,2324⟩,
  ⟨[9,9,9,9,9,9],0x1,0x0,2325⟩,
  ⟨[9,11,11,11,11,13],0x1,0x0,2365⟩]
def gateData187 : Array RowGate := #[
  ⟨[9,11,11,11,12,12],0x1,0x0,2366⟩,
  ⟨[10,9,9,9,9,8],0x1,0x0,2324⟩,
  ⟨[10,9,9,9,9,9],0x1,0x0,2325⟩,
  ⟨[10,10,9,9,9,8],0x1,0x0,2326⟩,
  ⟨[10,10,9,9,9,9],0x1,0x0,2327⟩,
  ⟨[10,10,10,9,9,8],0x1,0x0,2328⟩,
  ⟨[11,9,9,9,9,8],0x1,0x0,2324⟩,
  ⟨[11,11,11,11,11,11],0x1,0x0,2364⟩,
  ⟨[12,11,11,11,11,10],0x1,0x0,2363⟩,
  ⟨[12,12,11,11,10,10],0x1,0x0,2392⟩,
  ⟨[12,12,12,10,10,10],0x1,0x0,2403⟩,
  ⟨[12,12,12,11,10,9],0x1,0x0,2408⟩,
  ⟨[12,12,12,11,11,8],0x1,0x0,2410⟩,
  ⟨[12,12,12,12,9,9],0x1,0x0,2412⟩,
  ⟨[12,12,12,12,10,8],0x1,0x0,2414⟩,
  ⟨[12,12,12,12,11,7],0x1,0x0,2416⟩]
def gateData188 : Array RowGate := #[
  ⟨[12,12,12,12,12,6],0x1,0x0,2417⟩,
  ⟨[13,11,11,11,10,10],0x1,0x0,2359⟩,
  ⟨[13,12,11,10,10,10],0x1,0x0,2386⟩,
  ⟨[13,12,11,11,10,9],0x1,0x0,2391⟩,
  ⟨[13,12,11,11,11,8],0x1,0x0,2395⟩,
  ⟨[13,12,12,10,10,9],0x1,0x0,2402⟩,
  ⟨[13,12,12,11,9,9],0x1,0x0,2405⟩,
  ⟨[13,12,12,11,10,8],0x1,0x0,2407⟩,
  ⟨[13,12,12,11,11,7],0x1,0x0,2409⟩,
  ⟨[13,12,12,12,9,8],0x1,0x0,2411⟩,
  ⟨[13,12,12,12,10,7],0x1,0x0,2413⟩,
  ⟨[13,12,12,12,11,6],0x1,0x0,2415⟩,
  ⟨[13,13,10,10,10,10],0x1,0x0,2427⟩,
  ⟨[13,13,11,10,10,9],0x1,0x0,2434⟩,
  ⟨[13,13,11,11,9,9],0x1,0x0,2436⟩,
  ⟨[13,13,11,11,10,8],0x1,0x0,2438⟩]
def gateData189 : Array RowGate := #[
  ⟨[13,13,11,11,11,7],0x1,0x0,2440⟩,
  ⟨[13,13,12,10,9,9],0x1,0x0,2444⟩,
  ⟨[13,13,12,10,10,8],0x1,0x0,2446⟩,
  ⟨[13,13,12,11,9,8],0x1,0x0,2447⟩,
  ⟨[13,13,12,11,10,7],0x1,0x0,2448⟩,
  ⟨[13,13,13,9,9,9],0x1,0x0,2450⟩,
  ⟨[13,13,13,10,9,8],0x1,0x0,2451⟩,
  ⟨[13,13,13,10,10,7],0x1,0x0,2452⟩,
  ⟨[14,11,11,10,10,10],0x1,0x0,2353⟩,
  ⟨[14,11,11,11,10,9],0x1,0x0,2358⟩,
  ⟨[14,11,11,11,11,8],0x1,0x0,2362⟩,
  ⟨[14,12,10,10,10,10],0x1,0x0,2378⟩,
  ⟨[14,12,11,10,10,9],0x1,0x0,2385⟩,
  ⟨[14,12,11,11,9,9],0x1,0x0,2388⟩,
  ⟨[14,12,11,11,10,8],0x1,0x0,2390⟩,
  ⟨[14,12,11,11,11,7],0x1,0x0,2394⟩]
def gateData190 : Array RowGate := #[
  ⟨[14,12,12,10,9,9],0x1,0x0,2399⟩,
  ⟨[14,12,12,10,10,8],0x1,0x0,2401⟩,
  ⟨[14,12,12,11,9,8],0x1,0x0,2404⟩,
  ⟨[14,12,12,11,10,7],0x1,0x0,2406⟩,
  ⟨[14,13,10,10,10,9],0x1,0x0,2426⟩,
  ⟨[14,13,11,10,9,9],0x1,0x0,2431⟩,
  ⟨[14,13,11,10,10,8],0x1,0x0,2433⟩,
  ⟨[14,13,11,11,9,8],0x1,0x0,2435⟩,
  ⟨[14,13,11,11,10,7],0x1,0x0,2437⟩,
  ⟨[14,13,11,11,11,6],0x1,0x0,2439⟩,
  ⟨[14,13,12,9,9,9],0x1,0x0,2442⟩,
  ⟨[14,13,12,10,9,8],0x1,0x0,2443⟩,
  ⟨[14,13,12,10,10,7],0x1,0x0,2445⟩,
  ⟨[14,13,13,9,9,8],0x1,0x0,2449⟩,
  ⟨[14,14,10,10,9,9],0x1,0x0,2458⟩,
  ⟨[14,14,10,10,10,8],0x1,0x0,2460⟩]
def gateData191 : Array RowGate := #[
  ⟨[14,14,11,9,9,9],0x1,0x0,2462⟩,
  ⟨[14,14,11,10,9,8],0x1,0x0,2463⟩,
  ⟨[14,14,11,10,10,7],0x1,0x0,2464⟩,
  ⟨[14,14,12,9,9,8],0x1,0x0,2465⟩,
  ⟨[15,11,10,10,10,10],0x1,0x0,2345⟩,
  ⟨[15,11,11,10,10,9],0x1,0x0,2352⟩,
  ⟨[15,11,11,11,9,9],0x1,0x0,2355⟩,
  ⟨[15,11,11,11,10,8],0x1,0x0,2357⟩,
  ⟨[15,11,11,11,11,7],0x1,0x0,2361⟩,
  ⟨[15,12,10,10,10,9],0x1,0x0,2377⟩,
  ⟨[15,12,11,10,9,9],0x1,0x0,2382⟩,
  ⟨[15,12,11,10,10,8],0x1,0x0,2384⟩,
  ⟨[15,12,11,11,9,8],0x1,0x0,2387⟩,
  ⟨[15,12,11,11,10,7],0x1,0x0,2389⟩,
  ⟨[15,12,11,11,11,6],0x1,0x0,2393⟩,
  ⟨[15,12,12,9,9,9],0x1,0x0,2397⟩]
def gateData192 : Array RowGate := #[
  ⟨[15,12,12,10,9,8],0x1,0x0,2398⟩,
  ⟨[15,12,12,10,10,7],0x1,0x0,2400⟩,
  ⟨[15,13,10,10,9,9],0x1,0x0,2423⟩,
  ⟨[15,13,10,10,10,8],0x1,0x0,2425⟩,
  ⟨[15,13,11,9,9,9],0x1,0x0,2429⟩,
  ⟨[15,13,11,10,9,8],0x1,0x0,2430⟩,
  ⟨[15,13,11,10,10,7],0x1,0x0,2432⟩,
  ⟨[15,13,12,9,9,8],0x1,0x0,2441⟩,
  ⟨[15,14,10,9,9,9],0x1,0x0,2456⟩,
  ⟨[15,14,10,10,9,8],0x1,0x0,2457⟩,
  ⟨[15,14,10,10,10,7],0x1,0x0,2459⟩,
  ⟨[15,14,11,9,9,8],0x1,0x0,2461⟩,
  ⟨[15,15,9,9,9,9],0x1,0x0,2472⟩,
  ⟨[15,15,10,9,9,8],0x1,0x0,2473⟩,
  ⟨[16,10,10,10,10,10],0x1,0x0,2335⟩,
  ⟨[16,11,10,10,10,9],0x1,0x0,2344⟩]
def gateData193 : Array RowGate := #[
  ⟨[16,11,11,10,9,9],0x1,0x0,2349⟩,
  ⟨[16,11,11,10,10,8],0x1,0x0,2351⟩,
  ⟨[16,11,11,11,9,8],0x1,0x0,2354⟩,
  ⟨[16,11,11,11,10,7],0x1,0x0,2356⟩,
  ⟨[16,11,11,11,11,6],0x1,0x0,2360⟩,
  ⟨[16,12,10,10,9,9],0x1,0x0,2374⟩,
  ⟨[16,12,10,10,10,8],0x1,0x0,2376⟩,
  ⟨[16,12,11,9,9,9],0x1,0x0,2380⟩,
  ⟨[16,12,11,10,9,8],0x1,0x0,2381⟩,
  ⟨[16,12,11,10,10,7],0x1,0x0,2383⟩,
  ⟨[16,12,12,9,9,8],0x1,0x0,2396⟩,
  ⟨[16,13,10,9,9,9],0x1,0x0,2421⟩,
  ⟨[16,13,10,10,9,8],0x1,0x0,2422⟩,
  ⟨[16,13,10,10,10,7],0x1,0x0,2424⟩,
  ⟨[16,13,11,9,9,8],0x1,0x0,2428⟩,
  ⟨[16,14,9,9,9,9],0x1,0x0,2454⟩]
def gateData194 : Array RowGate := #[
  ⟨[16,14,10,9,9,8],0x1,0x0,2455⟩,
  ⟨[16,15,9,9,9,8],0x1,0x0,2471⟩,
  ⟨[17,10,10,10,10,9],0x1,0x0,2334⟩,
  ⟨[17,11,10,10,9,9],0x1,0x0,2341⟩,
  ⟨[17,11,10,10,10,8],0x1,0x0,2343⟩,
  ⟨[17,11,11,9,9,9],0x1,0x0,2347⟩,
  ⟨[17,11,11,10,9,8],0x1,0x0,2348⟩,
  ⟨[17,11,11,10,10,7],0x1,0x0,2350⟩,
  ⟨[17,12,10,9,9,9],0x1,0x0,2372⟩,
  ⟨[17,12,10,10,9,8],0x1,0x0,2373⟩,
  ⟨[17,12,10,10,10,7],0x1,0x0,2375⟩,
  ⟨[17,12,11,9,9,8],0x1,0x0,2379⟩,
  ⟨[17,13,9,9,9,9],0x1,0x0,2419⟩,
  ⟨[17,13,10,9,9,8],0x1,0x0,2420⟩,
  ⟨[17,14,9,9,9,8],0x1,0x0,2453⟩,
  ⟨[18,10,10,10,9,9],0x1,0x0,2331⟩]
def gateData195 : Array RowGate := #[
  ⟨[18,10,10,10,10,8],0x1,0x0,2333⟩,
  ⟨[18,11,10,9,9,9],0x1,0x0,2339⟩,
  ⟨[18,11,10,10,9,8],0x1,0x0,2340⟩,
  ⟨[18,11,10,10,10,7],0x1,0x0,2342⟩,
  ⟨[18,11,11,9,9,8],0x1,0x0,2346⟩,
  ⟨[18,12,9,9,9,9],0x1,0x0,2370⟩,
  ⟨[18,12,10,9,9,8],0x1,0x0,2371⟩,
  ⟨[18,13,9,9,9,8],0x1,0x0,2418⟩,
  ⟨[19,10,10,9,9,9],0x1,0x0,2329⟩,
  ⟨[19,10,10,10,9,8],0x1,0x0,2330⟩,
  ⟨[19,10,10,10,10,7],0x1,0x0,2332⟩,
  ⟨[19,11,9,9,9,9],0x1,0x0,2337⟩,
  ⟨[19,11,10,9,9,8],0x1,0x0,2338⟩,
  ⟨[19,12,9,9,9,8],0x1,0x0,2369⟩,
  ⟨[20,10,9,9,9,9],0x1,0x0,2327⟩,
  ⟨[20,10,10,9,9,8],0x1,0x0,2328⟩]
def gateData196 : Array RowGate := #[
  ⟨[20,11,9,9,9,8],0x1,0x0,2336⟩,
  ⟨[21,9,9,9,9,9],0x1,0x0,2325⟩,
  ⟨[21,10,9,9,9,8],0x1,0x0,2326⟩,
  ⟨[22,9,9,9,9,8],0x1,0x0,2324⟩,
  ⟨[10,10,10,9,9,9,9],0x1,0x0,2996⟩,
  ⟨[10,10,10,10,9,9,8],0x1,0x0,2997⟩,
  ⟨[11,10,9,9,9,9,9],0x1,0x0,2994⟩,
  ⟨[11,10,10,9,9,9,8],0x1,0x0,2995⟩,
  ⟨[11,11,9,9,9,9,8],0x1,0x0,2998⟩,
  ⟨[12,9,9,9,9,9,9],0x1,0x0,2990⟩,
  ⟨[12,10,9,9,9,9,8],0x1,0x0,2993⟩,
  ⟨[13,9,9,9,9,9,8],0x1,0x0,2989⟩]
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
  | 182 => gateData182[i%16]?.getD default
  | 183 => gateData183[i%16]?.getD default
  | 184 => gateData184[i%16]?.getD default
  | 185 => gateData185[i%16]?.getD default
  | 186 => gateData186[i%16]?.getD default
  | 187 => gateData187[i%16]?.getD default
  | 188 => gateData188[i%16]?.getD default
  | 189 => gateData189[i%16]?.getD default
  | 190 => gateData190[i%16]?.getD default
  | 191 => gateData191[i%16]?.getD default
  | 192 => gateData192[i%16]?.getD default
  | 193 => gateData193[i%16]?.getD default
  | 194 => gateData194[i%16]?.getD default
  | 195 => gateData195[i%16]?.getD default
  | 196 => gateData196[i%16]?.getD default
  | _ => default
def gateCount : ℕ := 3148
def rootIDs : List ℕ := [320,1136,1126,1115,1104,1092,1080,1067,1054,1040,1026,319,2118,2079,2035,1986,1935,1887,1168,2028,1979,1928,1880,1840,1161,1920,1872,1832,1153,1824,1794,1145,1135,1125,1114,1103,1091,1079,1066,1053,1039,1025,1011,318,2321,2322,2323,2260,2559,2529,2241,2219,2193,2163,2129,2090,2046,1997,1946,1179,2514,2214,2188,2158,2124,2085,2041,1992,1941,1893,1174,2152,2117,2078,2034,1985,1934,1886,1167,2072,2027,1978,1927,1879,1839,1160,1971,1919,1871,1831,1152,1864,1823,1793,1144,1785,1134,1124,1113,1102,1090,1078,1065,1052,1038,1024,1010,317,3092,3070,3049,2969,2987,2988,2959,2945,2926,2901,2869,2829,2780,2725,2316,3019,2940,2921,2896,2864,2824,2775,2720,2311,2889,2857,2817,2768,2713,2659,2304,2807,2758,2703,2649,2294,2691,2637,2592,2282,2577,2267,2248,2226,2200,2170,2136,2097,2053,2004,1186,3008,2914,2886,2854,2814,2765,2710,2656,2301,2847,2804,2755,2700,2646,2291,2746,2688,2634,2589,2279,2622,2574,2264,2533,2245,2223,2197,2167,2133,2094,2050,2001,1950,1183,2795,2742,2684,2630,2585,2275,2676,2618,2570,2259,2558,2528,2240,2218,2192,2162,2128,2089,2045,1996,1945,1178,2607,2554,2524,2236,2513,2213,2187,2157,2123,2084,2040,1991,1940,1892,1173,2491,2182,2151,2116,2077,2033,1984,1933,1885,1166,2111,2071,2026,1977,1926,1878,1838,1159,2020,1970,1918,1870,1830,1151,1912,1863,1822,1792,1143,1815,1784,1133,1758,1123,1112,1101,1089,1077,1064,1051,1037,1023,1009,997,316,3130,3123,3114,3101,3082,2982,3111,3097,3078,3058,2978,3073,3052,2972,3031,2962,2948,2929,2904,2872,2832,2783,2319,3091,3069,3048,2968,3043,3028,2958,2944,2925,2900,2868,2828,2779,2724,2315,3018,2939,2920,2895,2863,2823,2774,2719,2310,2888,2856,2816,2767,2712,2658,2303,2806,2757,2702,2648,2293,2690,2636,2591,2281,2576,2266,2247,2225,2199,2169,2135,2096,2052,2003,1185,3064,3039,3024,2954,3016,2937,2918,2893,2861,2821,2772,2717,2308,3007,2913,2885,2853,2813,2764,2709,2655,2300,2846,2803,2754,2699,2645,2290,2745,2687,2633,2588,2278,2621,2573,2263,2532,2244,2222,2196,2166,2132,2093,2049,2000,1949,1182,2879,2843,2800,2751,2696,2642,2287,2794,2741,2683,2629,2584,2274,2675,2617,2569,2258,2557,2527,2239,2217,2191,2161,2127,2088,2044,1995,1944,1177,2734,2672,2614,2566,2255,2606,2553,2523,2235,2512,2212,2186,2156,2122,2083,2039,1990,1939,1891,1172,2544,2508,2208,2490,2181,2150,2115,2076,2032,1983,1932,1884,1165,2146,2110,2070,2025,1976,1925,1877,1837,1158,2065,2019,1969,1917,1869,1829,1150,1964,1911,1862,1821,1791,1142,1856,1814,1783,1132,1777,1757,1122,1111,1100,1088,1076,1063,1050,1036,1022,1008,996,315,3147,3146,3144,3139,3143,3138,3136,3133,3127,3118,3105,2986,3141,3135,3132,3126,3117,3104,3085,2985,3124,3115,3102,3083,2983,3098,3079,3059,2979,3053,2973,2963,2949,2930,2905,2873,2833,2784,2320,3129,3122,3113,3100,3081,2981,3110,3096,3077,3057,2977,3072,3051,2971,3030,2961,2947,2928,2903,2871,2831,2782,2318,3090,3068,3047,2967,3042,3027,2957,2943,2924,2899,2867,2827,2778,2723,2314,3017,2938,2919,2894,2862,2822,2773,2718,2309,2887,2855,2815,2766,2711,2657,2302,2805,2756,2701,2647,2292,2689,2635,2590,2280,2575,2265,2246,2224,2198,2168,2134,2095,2051,2002,1184,3120,3108,3094,3075,3055,2975,3089,3067,3046,2966,3041,3026,2956,2942,2923,2898,2866,2826,2777,2722,2313,3063,3038,3023,2953,3015,2936,2917,2892,2860,2820,2771,2716,2307,3006,2912,2884,2852,2812,2763,2708,2654,2299,2845,2802,2753,2698,2644,2289,2744,2686,2632,2587,2277,2620,2572,2262,2531,2243,2221,2195,2165,2131,2092,2048,1999,1948,1181,3034,3012,2933,3004,2910,2882,2850,2810,2761,2706,2652,2297,2878,2842,2799,2750,2695,2641,2286,2793,2740,2682,2628,2583,2273,2674,2616,2568,2257,2556,2526,2238,2216,2190,2160,2126,2087,2043,1994,1943,1176,2838,2791,2738,2680,2626,2581,2271,2733,2671,2613,2565,2254,2605,2552,2522,2234,2511,2211,2185,2155,2121,2082,2038,1989,1938,1890,1171,2665,2602,2549,2519,2231,2543,2507,2207,2489,2180,2149,2114,2075,2031,1982,1931,1883,1164,2500,2486,2177,2145,2109,2069,2024,1975,1924,1876,1836,1157,2105,2064,2018,1968,1916,1868,1828,1149,2014,1963,1910,1861,1820,1790,1141,1905,1855,1813,1782,1131,1808,1776,1756,1121,1750,1110,1099,1087,1075,1062,1049,1035,1021,1007,995,984,314,3145,3142,3137,3140,3134,3131,3125,3116,3103,3084,2984,3128,3121,3112,3099,3080,2980,3109,3095,3076,3056,2976,3071,3050,2970,3029,2960,2946,2927,2902,2870,2830,2781,2317,3119,3107,3093,3074,3054,2974,3088,3066,3045,2965,3040,3025,2955,2941,2922,2897,2865,2825,2776,2721,2312,3062,3037,3022,2952,3014,2935,2916,2891,2859,2819,2770,2715,2306,3005,2911,2883,2851,2811,2762,2707,2653,2298,2844,2801,2752,2697,2643,2288,2743,2685,2631,2586,2276,2619,2571,2261,2530,2242,2220,2194,2164,2130,2091,2047,1998,1947,1180,3106,3087,3065,3044,2964,3061,3036,3021,2951,3013,2934,2915,2890,2858,2818,2769,2714,2305,3033,3011,2932,3003,2909,2881,2849,2809,2760,2705,2651,2296,2877,2841,2798,2749,2694,2640,2285,2792,2739,2681,2627,2582,2272,2673,2615,2567,2256,2555,2525,2237,2215,2189,2159,2125,2086,2042,1993,1942,1175,2991,2992,2907,2876,2840,2797,2748,2693,2639,2284,2837,2790,2737,2679,2625,2580,2270,2732,2670,2612,2564,2253,2604,2551,2521,2233,2510,2210,2184,2154,2120,2081,2037,1988,1937,1889,1170,2787,2730,2668,2610,2562,2251,2664,2601,2548,2518,2230,2542,2506,2206,2488,2179,2148,2113,2074,2030,1981,1930,1882,1163,2597,2540,2504,2204,2499,2485,2176,2144,2108,2068,2023,1974,1923,1875,1835,1156,2479,2141,2104,2063,2017,1967,1915,1867,1827,1148,2060,2013,1962,1909,1860,1819,1789,1140,1958,1904,1854,1812,1781,1130,1850,1807,1775,1755,1120,1770,1749,1109,1733,1098,1086,1074,1061,1048,1034,1020,1006,994,983,313,3086,3060,3035,3020,2950,3032,3010,2931,3002,2908,2880,2848,2808,2759,2704,2650,2295,3009,3001,2906,2875,2839,2796,2747,2692,2638,2283,2836,2789,2736,2678,2624,2579,2269,2731,2669,2611,2563,2252,2603,2550,2520,2232,2509,2209,2183,2153,2119,2080,2036,1987,1936,1888,1169,3000,2874,2835,2788,2735,2677,2623,2578,2268,2786,2729,2667,2609,2561,2250,2663,2600,2547,2517,2229,2541,2505,2205,2487,2178,2147,2112,2073,2029,1980,1929,1881,1162,2727,2662,2599,2546,2516,2228,2596,2539,2503,2203,2498,2484,2175,2143,2107,2067,2022,1973,1922,1874,1834,1155,2536,2496,2482,2173,2478,2140,2103,2062,2016,1966,1914,1866,1826,1147,2470,2101,2059,2012,1961,1908,1859,1818,1788,1139,2009,1957,1903,1853,1811,1780,1129,1900,1849,1806,1774,1754,1119,1802,1769,1748,1108,1744,1732,1097,1085,1073,1060,1047,1033,1019,1005,993,982,973,312,2999,2834,2785,2728,2666,2608,2560,2249,2726,2661,2598,2545,2515,2227,2595,2538,2502,2202,2497,2483,2174,2142,2106,2066,2021,1972,1921,1873,1833,1154,2660,2594,2537,2501,2201,2535,2495,2481,2172,2477,2139,2102,2061,2015,1965,1913,1865,1825,1146,2493,2476,2138,2469,2100,2058,2011,1960,1907,1858,1817,1787,1138,2056,2008,1956,1902,1852,1810,1779,1128,1954,1899,1848,1805,1773,1753,1118,1845,1801,1768,1747,1107,1765,1743,1731,1096,1727,1084,1072,1059,1046,1032,1018,1004,992,981,972,311,2593,2534,2494,2480,2171,2492,2475,2137,2468,2099,2057,2010,1959,1906,1857,1816,1786,1137,2474,2467,2098,2055,2007,1955,1901,1851,1809,1778,1127,2006,1953,1898,1847,1804,1772,1752,1117,1896,1844,1800,1767,1746,1106,1798,1764,1742,1730,1095,1739,1726,1083,1710,1071,1058,1045,1031,1017,1003,991,980,971,963,310,2466,2054,2005,1952,1897,1846,1803,1771,1751,1116,1951,1895,1843,1799,1766,1745,1105,1842,1797,1763,1741,1729,1094,1761,1738,1725,1082,1723,1709,1070,1057,1044,1030,1016,1002,990,979,970,962,309,1894,1841,1796,1762,1740,1728,1093,1795,1760,1737,1724,1081,1736,1722,1708,1069,1706,1056,1043,1029,1015,1001,989,978,969,961,955,308,1759,1735,1721,1707,1068,1720,1705,1055,1677,1042,1028,1014,1000,988,977,968,960,954,307,1704,1676,1041,1027,1013,999,987,976,967,959,953,948,306,1012,998,986,975,966,958,952,947,305,985,974,965,957,951,946,943,304,964,956,950,945,942,303,949,944,941,932,302,940,931,301,912,300,299,298,297,296,295,294,293,292,291,290,289,33]

end ToroidalSide66Irreducible
end

section
namespace ToroidalSide66Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide66Irreducible
end

section
namespace ToroidalSide66Irreducible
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
end ToroidalSide66Irreducible
end

section
namespace ToroidalSide66Irreducible
set_option maxRecDepth 16000 in
theorem gateBlocks (b:ℕ) (h:b < 197) : gateBlock b=true := by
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
  · exact gateBlock182
  · exact gateBlock183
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
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 3148:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide66Irreducible
end

section
namespace ToroidalSide66Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 66 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 33 2 0 66

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 66 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 66 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=66) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 66 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 33 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide66Irreducible
end

section
namespace ToroidalSide66Irreducible
open ToroidalSide66Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=66 ∧ 0 < width (gateData id).cap 0)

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
    ∃w,w.Perm s ∧ Wins w [66,0,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=66 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide66Irreducible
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
namespace ToroidalSide66Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 66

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

end ToroidalSide66Strong
end

section
namespace ToroidalSide66Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 66 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [66,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[66,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [66,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide66Strong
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
namespace ToroidalSide66Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide66Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→66 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 66 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [66,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=66)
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
  change c.sum=66 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 66 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=66)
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

end ToroidalSide66Irreducible
end

section
namespace ToroidalSide66Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide66Strong
theorem shape66 (A : K→Finset K) (mass : (∑i,(A i).card)=66)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide66Irreducible
end
end ToroidalR8Vertical66

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H3 :=
  ToroidalR8Vertical66.ToroidalSide66Irreducible.shape66
