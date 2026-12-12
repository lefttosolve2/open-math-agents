import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 91 by 91 board to meet the bounds for rows of size two to four.
The ordinary orders begin with two columns meeting in at most their mean overlap.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
One exceptional profile starts with four columns meeting in one common row.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical91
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
namespace ToroidalSide91Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (91*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 91+15 ∧ 3*(3*t+4*q) ≤ 91+8 ∧ 3*p+2*(3*t+4*q) ≤ 91+1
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

end ToroidalSide91Strong
end

section
namespace ToroidalSide91Irreducible
open ToroidalSide91Strong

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
  let y:=91-r-2*p-3*t-4*q
  [91-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=91-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 91 ∧ (q=0 ∨ bound < 91*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 91*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 91*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((91*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(91*(e:ℤ)-a*x)+(b:ℤ)*(91*f-a*y)+(c:ℤ)*(91*g-a*p)+(d:ℤ)*(91*k-a*t)+(u:ℤ)*(91*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=91-(a+rest.sum)-2*p-3*t-4*q
  let x:=91-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 91 ∧ (q=0 ∨ bound < 91*u) := of_decide_eq_true ok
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
  have sc : 91*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((91*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 91*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 91*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [91-a,a,0,0,0]) : Wins (a::rest) [91,0,0,0,0] := by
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
  change Wins rest [91-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=91)
    (later : ∀ f : ℕ, f ≤ b*a/91 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [91,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 91-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 91*f ≤ b*a := by
    change score 4 b [91-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((91*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [91-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [91-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [91] [91,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,91,0,0,0] = true)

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
end ToroidalSide91Irreducible

end

section
namespace ToroidalSide91Irreducible
set_option maxRecDepth 16000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,2,0),(1,2,1,0),(1,2,3,0),(1,1,1,9),(1,1,1,11),(1,1,1,10),(1,1,1,8),(1,1,1,12),(1,1,1,5),(1,2,2,0),(1,1,1,6),(1,1,1,7),(1,1,1,13),(1,1,1,14),(1,1,1,15),(1,1,1,4),(1,2,1,10),(1,2,1,11),(1,1,1,16),(1,2,1,9),(1,2,1,13),(1,2,1,8),(1,2,1,12),(1,1,1,17),(1,2,1,7),(1,1,2,9),(1,1,2,10),(1,1,1,18),(1,2,3,10),(1,1,2,12),(1,1,2,8),(1,2,1,14),(1,2,3,9),(1,2,1,6),(1,1,2,11),(1,2,1,5),(1,2,2,11),(1,3,2,0),(1,1,2,7),(1,1,1,19),(1,2,2,10),(1,2,2,9),(1,1,1,20),(1,2,2,8),(1,2,1,15),(1,2,2,6),(1,2,3,12),(1,2,3,8),(1,2,2,12),(1,1,2,6),(1,2,3,11),(1,1,2,13),(1,2,3,13),(1,1,1,21),(1,3,2,12),(1,3,2,10),(1,2,1,4),(1,1,2,5),(1,2,2,7),(1,2,2,13),(1,1,1,22),(1,3,2,14),(1,2,3,6),(1,2,1,16),(1,1,1,23),(1,3,2,6),(1,2,2,5),(1,3,2,8),(1,2,3,15),(1,3,2,15),(1,3,3,9),(1,1,1,24),(1,1,2,14),(1,2,1,17),(1,1,1,29),(1,3,2,11),(1,2,3,14),(1,1,2,15),(1,2,2,14),(1,1,1,25),(1,3,2,9),(1,3,2,5),(12,1,44,0),(1,2,3,7),(1,2,2,15),(1,1,0,0),(1,1,1,26),(1,3,2,17),(1,3,3,11),(1,3,2,7),(1,3,3,0),(13,26,52,0),(1,2,3,16),(1,1,1,30),(1,1,1,35),(1,3,2,19),(1,1,1,28),(1,3,2,13),(1,3,3,12),(1,1,0,8),(12,17,48,0),(14,21,49,0),(364,546,1,0),(1,3,2,16),(1,3,3,6),(11,19,41,0),(14,1,56,0),(13,1,43,0),(14,28,49,0),(182,364,637,0),(461,461,1465,0),(158,222,536,0),(62,61,184,0),(1001,1771,3388,9703),(14,14,42,0),(21,21,56,0),(156,78,624,1483),(468,78,1872,4213),(1404,1404,5616,12403),(21,28,1,0),(1092,1638,3588,9751),(10823,15484,79,80581),(6241,79,24964,52141),(16827,13509,63990,136513),(9954,79,37920,85321),(2760,69,12351,23530),(637,819,1,0),(637,910,1,0),(1,1,0,9),(1,2,1,18),(1,2,3,17),(1,3,2,21),(1,3,3,10),(1,2,3,5),(1,1,0,4),(13,19,1,0),(121,190,1,0),(83,185,319,0),(24,48,109,0),(15,1,80,0),(15,1,79,0),(20,13,82,0),(9,25,43,0),(50,55,187,0),(15,1,55,0),(29,48,109,0),(26,52,91,0),(15,30,53,0),(82,84,247,0),(10,19,41,0),(3,14,16,0),(21,35,77,0),(5,1,25,0),(19,13,69,0),(16,25,1,0),(17,27,58,0),(3,1,16,0),(10,16,1,0),(28,33,93,0),(30,50,104,0),(13,26,44,0),(11,19,37,0),(152,299,603,0),(273,364,910,0),(216,316,751,0),(82,1,296,0),(91,182,364,0),(49,75,1,0),(277,380,913,0),(193,239,478,0),(109,218,403,0),(193,229,1,0),(110,155,263,0),(216,322,725,0),(6241,79,24964,42661),(6241,12482,24964,43609),(6400,80,25600,39601),(2720,80,13760,17601),(6400,12800,25600,41361),(2592,5265,10449,15391),(506,539,2474,0),(546,637,2275,0),(364,530,1431,0),(375,596,1617,0),(663,522,2297,0),(546,546,1911,0),(691,860,2504,0),(256,384,839,0),(95,137,1,0),(54,1,245,0),(273,546,1001,0),(128,286,463,0),(865,1045,2179,0),(94,279,665,0),(350,319,1403,0),(65,102,315,0),(273,455,1001,0),(257,297,945,0),(382,319,1295,0),(244,219,868,0),(513,541,1806,0),(579,468,2026,0),(131,112,600,0),(82,124,370,0),(516,465,1996,0),(340,717,1381,0),(513,541,1715,0),(402,456,1277,0),(118,167,495,0),(23,1,154,0),(125,295,765,0),(182,218,874,0),(57,114,259,0),(107,161,437,0),(82,123,346,0),(244,377,793,0),(354,393,1129,0),(109,248,690,0),(301,322,1225,0),(321,535,1449,0),(160,174,612,0),(155,193,547,0),(321,165,1018,0),(257,384,771,0),(354,405,1117,0),(237,1,789,0),(369,603,1308,0),(276,326,866,0),(425,568,1137,0),(273,364,819,0),(354,353,1078,0),(123,185,400,0),(153,323,633,0),(22,1,106,0),(243,440,1078,0),(158,1,674,0),(233,212,1038,0),(182,1,910,0),(38,38,222,0),(262,398,1,0),(68,57,261,0),(157,122,593,0),(528,526,2092,0),(59,41,235,0),(102,117,389,0),(106,1,686,0),(40,38,182,0),(446,598,1429,0),(162,1,612,0),(339,418,1441,0),(329,198,1349,0),(431,643,1800,0),(66,64,254,0),(301,331,1110,0),(695,954,2388,0),(301,240,1033,0),(92,169,360,0),(42,92,151,0),(318,321,889,0),(682,574,1971,0),(352,639,1343,0),(387,327,1488,0),(228,367,987,0),(272,398,1,0),(424,449,1387,0),(176,215,602,0),(272,350,1002,0),(305,319,938,0),(294,566,1018,0),(92,182,321,0),(1338,1490,3173,0),(139,174,434,0),(82,22,246,0),(137,198,408,0),(512,574,1,0),(94,113,302,0),(81,8,237,0),(402,519,1089,0),(64,107,171,0),(15,1,100,0),(15,16,68,0),(26,48,134,0),(35,68,141,0),(43,69,213,0),(50,35,226,0),(66,102,296,0),(89,95,306,0),(85,131,281,0),(26,39,91,0),(96,122,337,0),(116,158,390,0),(37,28,135,0),(52,68,193,0),(11,17,1,0),(30,40,102,0),(17,34,62,0),(3234,3619,11011,29261),(79,63,300,0),(41,61,201,0),(23,1,94,0),(16,19,1,0),(39,50,146,0),(44,53,150,0),(770,77,3465,6931),(39,52,1,0),(47,43,168,0),(69,67,206,0),(4389,5544,13013,39117),(72,87,127,0),(31,41,93,0),(4158,4543,13860,37577),(1001,1386,3773,9703),(14,24,1,0),(78,91,247,0),(36,60,130,0),(70,73,213,0),(30,37,1,0),(1540,2156,77,13553),(5082,6776,15246,45585),(34,39,81,0),(1771,2233,77,15401),(1386,1925,4697,13245),(72,88,143,0),(72,96,163,0),(4158,5390,77,36345),(21,30,1,0),(42,70,147,0),(45,41,176,0),(24,49,108,0),(19,30,76,0),(12,1,45,0),(13,29,60,0),(14,28,56,0),(468,780,78,3667),(468,78,2808,3979),(9,13,1,0),(7,11,34,0),(23,30,84,0),(1872,2808,78,14665),(468,78,2340,3979),(468,936,2340,3979),(14,21,1,0),(36,48,121,0),(1872,2808,78,14821),(1404,2340,6084,11857),(20,26,1,0),(1092,1716,4134,9673),(13,16,42,0),(57,76,158,0),(84,112,224,0),(9,17,24,0),(1872,1872,6552,16225),(9,13,31,0),(19,27,57,0),(390,546,78,3199),(1404,2106,6552,12559),(1404,1872,5616,12091),(1092,1404,3822,9751),(28,42,1,0),(70,98,238,0),(936,1404,4212,7957),(468,936,2340,4057),(1872,3276,7488,15991),(32,36,1,0),(31,45,81,0),(79,108,222,0),(13,19,39,0),(22,34,1,0),(1872,2340,78,14899),(1716,2574,6396,15289),(39,52,101,0),(30,43,78,0),(624,780,78,5071),(1716,2028,5616,14353),(1092,1638,3822,9829),(1326,2028,4680,11857),(53,63,151,0),(936,1872,3744,8269),(19,23,1,0),(14,20,39,0),(1482,1014,5928,13261),(33,40,72,0),(93,125,241,0),(2340,2808,78,18877),(74,101,202,0),(22,35,60,0),(936,1404,78,7801),(624,1014,2574,5539),(784,956,2524,0),(139,209,487,0),(793,819,2379,0),(22120,34049,88243,171589),(5925,79,25991,49297),(140,165,336,0),(28045,40290,96380,218041),(142,200,375,0),(115,160,294,0),(19987,22199,79,145045),(31284,40290,88638,238897),(16195,24095,56485,132721),(224,291,549,0),(141,190,352,0),(3476,4898,79,26545),(25517,27097,78526,202873),(5135,8532,17538,43609),(11376,21409,48190,92905),(254,342,1,0),(249,355,293,0),(151,227,378,0),(9164,12640,79,68257),(27413,45899,100725,220885),(17933,11850,68414,147889),(9954,12245,37130,81529),(455,546,1,0),(3555,5293,79,27493),(25517,27413,78052,202873),(195,282,1,0),(18407,27571,62173,151681),(4221,6298,67,37789),(156,211,1,0),(728,910,1911,0),(347,505,1169,0),(786,1027,2358,0),(157,166,463,0),(12800,19200,80,88001),(33120,52080,128880,240241),(4240,12320,27520,36081),(11920,16480,47680,89761),(12800,80,51200,100321),(156,199,1,0),(800,1066,1866,0),(254,502,632,0),(537,816,1323,0),(18560,27520,80,128481),(31280,46320,109280,225281),(24320,27040,91360,183041),(22960,32080,91840,174241),(12800,80,51200,102081),(11920,23680,47680,95041),(3519,5382,69,28084),(378,449,1,0),(844,1186,1990,0),(364,455,910,0),(95,1,245,0),(19200,25600,80,132001),(6400,12800,22400,50161),(361,543,684,0),(546,728,1183,0),(157,238,395,0),(286,438,706,0),(272,550,680,0),(16320,29520,55840,125841),(168,202,1,0),(249,363,373,0),(273,364,637,0),(2430,4131,81,16201),(36936,55404,103032,243001),(26244,40986,95175,183061),(29565,44064,88128,204121),(4331,7668,16330,32661),(2,3,1,0),(141,173,301,0),(198,286,247,0),(307,517,1,0),(169,297,1,0),(861,1007,1,0),(316,485,1057,0),(398,583,1592,0),(484,799,1733,0),(1039,1298,3718,0),(978,1376,3060,0),(910,1183,1,0),(1672,2042,1686,0),(1634,2451,1931,0),(289,412,1058,0),(540,785,2648,0),(737,1080,2008,0),(420,717,1576,0),(488,784,2203,0),(364,455,1365,0),(209,222,774,0),(820,1155,3280,0),(305,427,1098,0),(574,617,1903,0),(223,374,896,0),(802,1137,3208,0),(391,691,1561,0),(990,1149,2836,0),(607,777,1835,0),(243,385,815,0),(868,1025,1786,0),(833,1102,1621,0),(312,480,809,0),(633,739,31,0),(371,404,1,0),(463,889,1936,0),(322,609,1631,0),(626,569,2224,0),(199,306,791,0),(484,661,1,0),(236,340,1085,0),(660,1083,2549,0),(118,130,425,0),(535,707,1,0),(1061,1184,3317,0),(961,1276,3166,0),(699,1130,2813,0),(990,1394,3105,0),(819,1274,2730,0),(633,835,878,0),(2782,3657,2815,0),(760,975,762,0),(3152,4340,3061,0),(8732,12876,74,115737),(39220,58608,78440,522071),(16872,29526,31376,231473),(54316,87616,83028,714545),(16428,74,38332,226441),(185,287,1,0),(343,433,1179,0),(280,402,1004,0),(364,273,1183,0),(533,727,1,0),(331,421,1143,0),(356,534,1464,0),(337,545,1217,0),(131,262,459,0),(533,644,1,0),(353,567,1632,0),(467,662,1519,0),(369,615,1313,0),(861,1408,2009,0),(904,1197,1864,0),(881,1358,2086,0),(131,311,344,0),(101,129,1,0),(264,366,471,0),(1331,1782,2277,0),(1687,2410,3553,0),(1271,1815,2964,0),(1108,1718,2359,0),(900,1500,1976,0),(6075,8325,75,69601),(462,707,532,0),(757,1085,1413,0),(147,1,376,0),(50625,73125,75,598801),(35100,46350,75,400801),(5369,8201,59,80241),(1609,2244,2654,0),(50625,67500,75,597601),(17405,24367,59,259601),(388,637,375,0),(1305,2189,2260,0),(995,1446,1413,0),(3003,4823,4186,0),(38625,45750,75,445201),(69450,99600,96075,834001),(61425,88725,123825,748801),(10738,14514,59,160481),(1,1,2,16),(2405,2817,1012,0),(1692,2071,1538,0),(2692,3726,2488,0),(1087,1745,1405,0),(2010,2960,2291,0),(535,964,635,0),(50625,67500,75,604801),(50625,73125,101250,620401),(17625,30300,31800,223201),(52425,80325,66675,626401),(20475,75,45525,259201),(8555,59,11210,127441),(295,343,230,0),(1094,1539,823,0),(2652,3686,2472,0),(826,1204,805,0),(825,1736,1303,0),(830,1459,972,0),(18703,21122,59,278481),(481,602,1,0),(119,155,1,0),(512,706,1102,0),(181,193,528,0),(35,67,187,0),(547,841,2112,0),(934,1033,2553,0),(638,1053,2461,0),(242,498,847,0),(16872,25080,76,177841),(14212,24396,64828,161881),(25080,25688,100928,267901),(7144,5016,27512,80941),(481,523,1,0),(497,613,1,0),(227,311,950,0),(574,730,1825,0),(1002,1412,3138,0),(398,581,1357,0),(344,543,1123,0),(289,578,978,0),(26980,24320,124868,294121),(11020,17100,48184,124261),(9044,11932,39596,106021),(67,73,1,0),(34656,51984,76,372781),(17860,25536,54416,196081),(11856,19760,43168,137941),(280,307,1,0),(487,522,1,0),(510,580,1106,0),(841,1070,1512,0),(172,236,441,0),(306,439,695,0),(196,341,486,0),(17328,25992,76,188101),(548,602,1,0),(903,1089,655,0),(1034,1265,1714,0),(487,662,1097,0),(366,527,810,0),(458,742,1054,0),(32832,42712,76,349981),(40432,57760,76,436621),(11628,13148,29032,133381),(324,358,1,0),(270,295,343,0),(955,1270,1260,0),(184,258,383,0),(366,523,680,0),(37848,47728,76,402421),(23104,31768,76,248521),(59888,89452,106932,664621),(7752,13072,18392,90061),(7752,76,18392,90061),(11590,18971,61,160126),(1814,2224,1600,0),(707,981,1000,0),(13528,16264,76,144781),(64296,89756,44004,701101),(62244,92644,96292,694261),(18605,26047,61,253456),(13054,19581,31842,181171),(623,714,707,0),(531,716,775,0),(1082,1677,1395,0),(859,1424,1207,0),(2736,3876,76,30781),(46208,57760,76,494761),(79040,106476,61256,861841),(45600,65512,56848,503881),(63688,103056,84360,712501),(16226,23607,61,224176),(24217,34831,53253,335806),(1119,1281,456,0),(1667,2027,1270,0),(1785,2496,1391,0),(1041,1465,1087,0),(1675,2772,1790,0),(1365,1967,1796,0),(17328,23104,76,192661),(59432,75468,73340,647521),(68856,95760,72276,755821),(12768,21964,26068,151621),(177080,258856,229064,1939141),(26047,29768,61,352276),(20496,16958,27328,276331),(37,57,1,0),(63,72,1,0),(98,135,156,0),(167,208,520,0),(75,105,265,0),(141,192,441,0),(847,1309,6160,9395),(4235,6776,21175,45123),(3157,3080,13090,33419),(91,117,1,0),(37,43,1,0),(111,148,197,0),(28,39,94,0),(4235,6776,16940,44815),(75,85,1,0),(80,113,123,0),(95,135,204,0),(216,279,458,0),(173,240,408,0),(85,120,174,0),(86,138,202,0),(13,30,29,0),(3311,5313,77,34343),(1155,2156,3850,12937),(1694,1694,5082,18481),(136,177,185,0),(61,71,81,0),(139,191,252,0),(89,121,222,0),(105,149,245,0),(212,296,430,0),(62,109,160,0),(40,80,96,0),(19,1,45,0),(5929,8470,77,60061),(4543,7084,10010,47279),(1463,2541,3927,16017),(77,106,104,0),(102,130,216,0),(17,31,41,0),(4312,6314,77,44353),(1771,2387,77,17557),(10164,15246,25410,106261),(2079,3619,5236,22793),(2835,4536,63,35659),(1134,1134,3402,14617),(144,204,138,0),(173,267,254,0),(159,215,271,0),(91,138,151,0),(39,1,65,0),(6776,8470,77,67761),(3388,4235,77,33419),(9548,13783,8547,97791),(10626,15477,19866,110881),(4158,6237,7546,43429),(3969,5670,63,49393),(1890,2835,4158,23815),(245,882,49,4033),(43,57,56,0),(183,274,261,0),(248,309,325,0),(171,299,208,0),(45,68,67,0),(6776,8470,77,68069),(7469,11165,6160,77771),(7161,9933,14322,74845),(8932,14245,13090,93479),(6391,10241,12936,68685),(3969,5670,63,49771),(2457,3654,4536,30997),(2457,3843,5733,31627),(100,125,63,0),(95,108,82,0),(381,472,368,0),(404,526,385,0),(246,354,251,0),(207,318,240,0),(325,520,390,0),(100,193,136,0),(5698,6314,77,56365),(7623,9317,77,76385),(4774,5313,77,45739),(1540,2233,4620,16633),(4536,5670,63,56449),(3276,4032,4977,40699),(49,63,1,0),(17,24,1,0),(60,80,97,0),(44,58,86,0),(59,78,177,0),(64,96,187,0),(2808,4212,78,26209),(3744,5616,13104,36193),(2028,3198,8112,19813),(1794,3198,6396,18253),(468,78,1872,5071),(41,45,1,0),(97,127,115,0),(51,59,70,0),(67,90,150,0),(91,120,200,0),(45,70,110,0),(49,84,126,0),(2808,4212,78,26443),(1248,2106,4290,12403),(936,1872,3588,10063),(49,56,1,0),(45,59,88,0),(44,50,64,0),(78,104,124,0),(35,54,100,0),(86,123,186,0),(62,102,146,0),(1092,1560,78,10219),(1404,2262,3588,13729),(72,85,62,0),(59,71,83,0),(108,147,192,0),(25,39,50,0),(2808,3744,78,25897),(650,975,65,7346),(585,585,1690,6761),(57,67,70,0),(81,101,91,0),(83,119,155,0),(140,168,224,0),(110,165,168,0),(101,165,172,0),(126,231,217,0),(3744,4680,78,34477),(2808,3276,78,24961),(5616,7488,7488,52417),(2184,3276,5070,21529),(3822,5616,7020,36817),(4290,6786,8580,42121),(2275,3250,65,25676),(1430,2015,3055,16186),(49,56,49,0),(88,105,100,0),(63,78,122,0),(95,114,136,0),(60,105,81,0),(71,121,122,0),(62,113,113,0),(1872,2340,78,17317),(1092,1248,78,9673),(4212,5226,6084,38845),(4368,6318,7176,42043),(7488,11700,11856,72697),(3510,6084,6084,34711),(1430,2145,65,16446),(2470,3705,4615,28341),(1105,1820,2210,12871),(165,194,172,0),(55,67,60,0),(94,127,75,0),(197,262,196,0),(190,285,208,0),(111,173,129,0),(36,84,48,0),(92,184,107,0),(3276,3744,78,29095),(5070,5928,6396,46723),(5382,6552,7956,49609),(3276,4680,6552,32059),(1872,2808,3588,18487),(2340,78,3744,22309),(455,650,65,5266),(3445,4485,4810,38936),(163,193,208,0),(318,448,620,0),(1082,1478,2480,0),(5609,8295,79,48349),(19197,30494,56801,171589),(211,247,278,0),(85,134,147,0),(867,1172,1966,0),(29230,36498,79,240793),(4661,6873,10981,40765),(160,221,348,0),(667,871,1274,0),(1157,1979,2588,0),(28598,35866,79,237001),(51666,70784,101831,442717),(766,879,1172,0),(73,96,113,0),(337,533,559,0),(32,47,57,0),(15563,21725,79,137461),(62884,82002,70942,532777),(45741,59329,80422,392473),(10586,15879,21014,94801),(31423,44890,67,319993),(12596,18894,31155,131857),(790,900,1089,0),(465,588,611,0),(413,660,660,0),(77,153,128,0),(10112,11060,79,83425),(52614,66439,57749,443665),(41080,55537,69915,357397),(12008,18170,20461,107125),(8690,16511,20856,83425),(31423,44890,67,322405),(24053,37453,42612,250849),(246,286,528,0),(780,1198,1352,0),(712,829,1302,0),(807,1257,2095,0),(1004,1506,2247,0),(1456,2366,3367,0),(252,507,631,0),(182,364,455,0),(38400,51200,80,293921),(32000,44800,83200,252561),(262,295,408,0),(807,984,1581,0),(171,273,377,0),(19200,25600,80,149601),(16000,23040,80,126721),(32000,44800,70400,252561),(29760,46000,80400,249041),(32000,51200,89600,273681),(44400,74880,109200,380161),(11920,30000,29600,106481),(561,638,822,0),(1365,1638,2184,0),(810,1238,1429,0),(1092,1365,1820,0),(21600,27360,80,166321),(45600,57440,80480,352001),(26240,35360,49040,207681),(33327,47610,69,304360),(23805,33327,69,214039),(5244,8280,14283,50095),(355,386,663,0),(199,275,398,0),(19683,26244,81,138511),(16281,21384,81,112591),(37017,50463,56538,261631),(18549,25515,49086,136081),(19683,33534,48114,153091),(2257,61,1586,20131),(292,442,1,0),(256,439,160,0),(82,128,1,0),(34,46,1,0),(204,262,193,0),(60,93,23,0),(461,1093,267,0),(257,312,1,0),(864,1053,1203,0),(3332,7921,1650,0),(1816,2281,2614,0),(1199,2021,1240,0),(2586,6838,2213,0),(955,1132,1877,0),(806,1139,1244,0),(537,646,463,0),(1651,2432,503,0),(1202,2980,1090,0),(34529,61028,73,563707),(26645,42632,73,419167),(10293,18469,10074,164251),(21170,47888,25039,352153),(1,2,2,17),(1427,1933,1427,0),(1209,1428,1081,0),(919,1024,655,0),(2030,2915,1625,0),(1996,2506,1908,0),(3450,5304,2147,0),(1911,2821,1274,0),(1286,3152,855,0),(2514,5680,1862,0),(1716,4803,3202,0),(54760,87616,74,815185),(27380,41070,74,396271),(34188,56166,24420,498169),(37518,70004,37518,557295),(171902,380508,144522,2567579),(43956,93906,43068,656677),(1,2,2,16),(19018,47360,18278,283051),(19388,57350,19388,284309),(27750,21312,74592,426463),(9842,9990,24716,147187),(1,1,1,27),(872,1154,875,0),(3003,3822,2457,0),(266,312,253,0),(1167,1827,772,0),(2534,4329,1646,0),(452,1183,523,0),(437,1011,360,0),(1183,2474,857,0),(36525,58575,75,510001),(28125,39375,75,372001),(20625,28125,75,267601),(63825,95100,26175,841201),(4575,7875,4575,62401),(68550,164625,50100,940801),(13275,30825,13275,184801),(15375,43200,14475,212401),(11250,11250,28125,158401),(21075,75,54375,306001),(506,641,744,0),(888,947,420,0),(1305,1857,853,0),(3390,4262,1855,0),(99,149,83,0),(1129,2859,1906,0),(637,2184,1092,0),(841,2824,1725,0),(25232,42560,76,335161),(5548,8512,76,70681),(14136,17328,76,164161),(28728,41648,23864,352261),(8892,12084,9120,106021),(35948,56392,35948,445741),(63764,116204,63764,808261),(138396,320568,75544,1759021),(6536,14212,6536,84361),(24472,72960,25080,323761),(12236,31844,12236,158461),(14972,34200,36404,205201),(25992,14364,64372,343141),(2806,61,9760,48571),(296,383,169,0),(295,351,193,0),(297,436,206,0),(234,325,156,0),(144,256,88,0),(91,218,140,0),(105,374,187,0),(155,498,249,0),(121,582,194,0),(5467,7854,77,63603),(4235,5082,77,45739),(2849,3696,77,31263),(8085,10010,1617,86395),(4389,5621,6699,47895),(3080,4620,2541,34805),(4466,6160,4466,48973),(4004,6699,3234,45739),(26873,67375,22407,318627),(3696,8855,3696,44199),(2205,63,6867,34091),(2205,2205,6741,33461),(1,3,3,21),(320,414,169,0),(171,208,101,0),(197,258,122,0),(76,129,60,0),(93,216,191,0),(91,189,134,0),(85,244,122,0),(64,321,107,0),(13,1,37,0),(3588,4056,2652,35101),(5538,6552,5850,54445),(2106,2574,4212,20983),(3198,4212,3198,32215),(1248,1560,1560,12325),(11466,16692,8190,115831),(2106,3744,2106,22387),(12480,29094,10842,136579),(1950,7254,4836,25273),(1365,2080,65,17421),(1690,2795,2080,21776),(4420,8190,4160,57071),(1,3,2,18),(1,3,3,18),(104,52,520,1925),(156,624,780,2965),(234,1014,39,5929),(234,39,2106,6241),(4073,5230,2093,0),(2415,2744,1484,0),(945,1340,607,0),(713,1386,924,0),(577,1538,855,0),(817,4278,1426,0),(637,2730,910,0),(16037,21488,16037,148837),(12482,14220,11060,108073),(25122,36340,33891,239845),(51982,66439,50876,464521),(9717,16985,9717,94801),(4977,18723,9559,54985),(10184,12328,67,109345),(11859,14271,67,125425),(13467,19363,1072,147937),(7169,9782,7169,77989),(35778,59563,23919,403609),(21507,51925,22914,253261),(1,3,3,14),(3410,8305,33055,66085),(2365,55,9130,36349),(2365,2365,8965,35689),(2365,2365,8800,35029),(550,55,2200,8641),(1333,4429,43,26389),(1247,4257,43,25369),(1333,5719,6665,28441),(1333,43,9331,27901),(1333,1333,9159,27385),(589,31,9889,19741),(2616,3604,1736,0),(1894,2367,1228,0),(1109,1839,1306,0),(1077,2978,1489,0),(502,1869,623,0),(571,2337,779,0),(736,2943,927,0),(342,2516,855,0),(62240,72960,40800,491041),(65840,73600,65840,513921),(20960,29440,14080,171601),(33200,57840,28080,286001),(76800,192000,128000,755041),(26960,124640,62320,293041),(28800,98560,49280,287761),(14160,71040,23680,139041),(5589,5934,69,51613),(39537,50094,5382,375706),(19044,23805,19044,180643),(38088,53268,32706,367357),(14283,23805,14283,142693),(30360,67689,21597,311950),(64860,199755,166290,766591),(2726,58,8990,35773),(5452,10904,17922,71501),(2726,5452,8990,35773),(2204,17284,24302,49171),(10266,58,33872,135312),(3422,10266,11542,45992),(2820,9353,8460,46586),(7943,25897,7943,129317),(3384,13489,3384,53813),(5076,47,28482,85339),(5076,5076,27965,83788),(1692,2538,9353,27952),(4559,47,26931,80697),(180,828,36,4016),(900,36,10728,21407),(900,1800,10728,21407),(350,25,14600,14587),(609,612,404,0),(851,1023,567,0),(271,511,356,0),(697,1020,748,0),(747,1754,877,0),(488,2047,1021,0),(532,1821,681,0),(847,3534,1178,0),(637,2184,728,0),(128,827,282,0),(26649,34911,23652,196021),(5184,8019,5184,39691),(36126,80109,54189,311041),(7209,42768,28593,85051),(567,6642,3564,9721),(8343,25434,14175,75331),(11097,33372,16929,99631),(14013,79218,26406,130411),(14175,65367,21789,127981),(12393,81,40581,121591),(59995,76822,57794,503391),(35358,54883,22933,303881),(20306,36920,18744,180341),(213,6319,5183,8521),(4899,25347,16188,54031),(11712,14213,61,112851),(5673,28792,46421,93991),(4182,13311,2091,53081),(561,2346,3927,9231),(3672,12291,1836,49021),(6273,51,28611,85711),(2091,6273,9741,29101),(6273,6273,27591,82651),(4743,28101,28101,79561),(5763,51,27081,81131),(5763,5763,26571,79601),(1271,4223,41,20961),(1189,4059,41,20151),(1107,3895,41,19341),(1271,5371,2542,21361),(1271,41,11316,22571),(1271,1271,11111,22161),(1271,1271,10906,21751),(41,41,451,851),(217,31,5611,5591),(651,651,16461,16441),(1480,1859,1378,0),(556,1647,563,0),(248,1624,910,0),(67,412,142,0),(22632,23534,16974,138007),(154816,199998,121196,992611),(18614,50102,25748,146125),(5002,27142,12382,44281),(9266,52808,23780,87085),(4756,19434,6642,38377),(3772,47314,18286,43543),(42705,54385,24820,305506),(76504,121545,57232,574219),(18104,39785,31828,154396),(10512,31317,18542,92638),(26134,122567,67744,237898),(32193,176587,74387,302221),(2701,73,16498,32923),(27776,34048,27264,229249),(9024,15104,2432,77761),(12352,27264,64,108865),(24768,101632,89344,269038),(24384,107776,68288,261505),(512,16384,4672,9847),(2530,55,9460,28243),(2530,2530,9295,27748),(2530,1265,8965,26758),(2035,11440,11440,28216),(1870,9845,10780,26731),(2365,55,8965,26767),(2365,2365,8800,26272),(1870,15235,9845,26731),(2200,55,8470,25291),(6808,21574,6808,86149),(6394,20746,6394,82846),(5980,19918,5980,79543),(1702,46,11638,23203),(1702,3404,11638,23203),(1702,1702,11224,22375),(1288,10580,13294,24013),(2990,46,21988,43912),(2990,2990,21574,43084),(2072,8362,37,33337),(3811,16021,37,63982),(1036,37,18352,18325),(1036,1036,18019,17992),(1036,518,17353,17326),(703,37,17353,17335),(546,546,273,0),(1424,1424,940,0),(1574,1574,1030,0),(1558,1558,1014,0),(1815,1815,1180,0),(1088,1447,947,0),(375,412,300,0),(662,1647,893,0),(637,1638,546,0),(76,377,513,0),(102,601,381,0),(61,326,116,0),(3,1,401,0),(128318,139357,95367,690561),(37599,76443,46231,249001),(8715,13197,8715,51793),(30959,77273,35939,209161),(16019,71463,23821,110889),(15023,69471,23157,108897),(14027,67479,22493,106905),(14608,52954,17347,102257),(12699,116283,35939,103585),(3569,52539,17513,41833),(46275,61575,48225,295201),(32625,59625,46125,228001),(19125,46875,28125,139801),(24300,131025,43725,190201),(22200,125025,38475,182401),(3225,75,15375,30665),(375,12225,7425,9601),(27470,36448,12462,191889),(35912,44890,26934,246561),(4556,24187,34371,55257),(3216,26867,12663,34305),(737,67,26867,26857),(8142,10738,59,64193),(9027,59,27435,82153),(9027,9027,26963,80737),(1003,9027,3835,11353),(7611,28025,28025,76465),(7139,34043,34043,80713),(6667,33099,33099,79297),(1711,59,5251,15609),(8555,8555,25547,76497),(7139,45607,28025,76937),(6431,44191,27317,75521),(8083,59,24603,73673),(6667,81243,27081,74577),(2193,51,11679,23273),(2193,2193,11475,22865),(2193,2193,11271,22457),(1785,9945,17595,24481),(4947,23001,36975,64057),(663,51,3723,7369),(153,1989,1071,2065),(1581,12801,12801,22441),(1785,51,10455,20841),(1333,4085,43,16217),(215,43,2795,2761),(1505,1505,18963,18929),(1505,1505,18619,18585),(3483,19049,57147,53665),(1161,43,18275,18249),(387,1161,6235,6209),(110,147,95,0),(124,267,89,0),(6,54,58,0),(25,126,63,0),(24,120,88,0),(29,149,54,0),(2,1,52,0),(1,62,62,0),(3276,4032,3276,16045),(2436,9576,3192,14281),(924,8568,2856,7897),(1092,4536,1512,6889),(4116,17640,5880,27049),(4116,15624,5208,26377),(4872,14448,4872,28729),(672,7308,2436,5293),(252,4788,1596,3025),(1512,12684,4116,12181),(10241,12474,7546,53593),(12474,17479,13860,68685),(5544,15323,8239,36422),(9240,18249,10934,54517),(1925,8932,4235,13245),(5390,20636,9086,35421),(5005,19558,8701,34035),(4081,16555,6468,28337),(539,77,2079,4061),(462,5236,2387,4313),(385,4851,2618,4467),(8890,11550,8120,51591),(5460,14350,9520,37941),(2240,13300,4690,15793),(1400,8260,3780,10921),(2520,16240,8120,21841),(70,70,1260,1240),(140,4130,4130,3991),(945,1512,63,6553),(819,1197,1953,5545),(2268,3969,2268,15499),(1,3,3,8),(630,3969,2016,5419),(2331,11151,7434,19972),(1071,6111,3717,10081),(1953,10395,6930,18838),(1197,11340,3780,10144),(1008,10269,3591,9766),(392,56,1680,3263),(56,784,336,575),(392,392,1624,3151),(504,2352,3528,5041),(952,3248,4872,8793),(112,1232,1848,1905),(840,3024,4536,8233),(728,56,3136,6182),(728,728,3080,6070),(616,3752,3752,6273),(560,3640,3640,6161),(504,3416,3080,5825),(168,56,784,1485),(56,1456,728,897),(98,49,980,939),(294,294,2793,2752),(294,147,2695,2654),(245,980,3430,2696),(98,539,1960,1275),(637,2646,7938,7302),(245,49,2695,2661),(245,245,2646,2612),(196,1519,2842,2647),(343,2695,5390,5048),(196,49,2548,2521),(25,1,313,0),(19,391,391,0),(13,379,379,0),(14450,36125,14450,70381),(5185,36805,15725,31621),(935,15385,8245,10711),(4165,34765,14365,30601),(3655,33745,13685,30091),(15089,20540,15089,68731),(3871,32311,18091,28441),(3397,31363,17380,27967),(2923,30415,16669,27493),(12848,16571,16060,62197),(11388,44165,35113,70555),(11607,50662,27448,70519),(10731,52925,24455,68329),(9855,44822,25258,65263),(2263,73,22849,22819),(73,6205,6205,4381),(1387,26353,26353,24967),(1,1,0,5),(67,4958,4489,2815),(3350,14606,9179,22513),(3149,14606,10787,22915),(2948,13601,7839,21307),(2747,13802,10117,22111),(3417,26733,11189,23317),(603,8241,2345,5227),(871,9715,5561,8845),(14396,15311,61,76129),(5307,7503,3477,29647),(3355,61,10858,21607),(3355,3355,10675,21241),(61,3355,610,1111),(2989,10065,13603,21229),(2867,9821,13298,20863),(2745,6893,12261,19033),(2623,9333,12688,20131),(2501,9089,12383,19765),(793,61,2623,5143),(1586,3172,5185,10267),(1403,6893,8296,10981),(2623,12871,12871,20497),(305,2440,4270,3661),(2257,12139,12139,19765),(2989,61,9760,19423),(2623,23119,12871,20497),(2257,22387,12322,20131),(2695,55,19195,19147),(385,2695,3025,2977),(2695,2695,18535,18487),(2365,8525,20845,18481),(2255,8305,20405,18151),(715,4565,9405,7261),(2035,7865,19525,17491),(2365,55,18205,18163),(2365,2365,17875,17833),(2035,11110,20185,18151),(1870,10615,18425,17491),(1705,10450,19195,17491),(2035,55,17215,17179),(1705,19525,19525,17821),(36,1,266,0),(31,346,346,0),(26,318,331,0),(21,302,316,0),(17028,87118,23994,70091),(5246,44118,14706,28381),(2064,19006,9546,14191),(13158,80238,23822,67081),(2268,21222,7209,12151),(4131,28431,16281,24301),(1863,21222,8748,13771),(3116,76,20216,20176),(912,12236,12236,9501),(2356,24396,24396,22041),(12283,71568,23856,59286),(11218,62764,22791,57156),(10153,67308,22436,57156),(3366,25872,12936,19141),(3036,20526,9504,17491),(3416,61,18056,18001),(3416,3416,17751,17696),(3416,1708,17141,17086),(9333,19886,59658,50326),(9028,16714,56913,47886),(8723,18666,55998,47276),(3111,61,17141,17091),(1037,3111,5856,5806),(1403,7381,11956,9151),(5307,16897,37332,32026),(2806,61,16226,16181),(2501,19276,19276,16776),(47,1,217,0),(43,299,299,0),(39,291,291,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x24b34f00000000000a30e4120000000002cd3d14d500000024b34f45355700000a30e41251661a0002cd3d14d55d96dd24b34f45355765b75f,0x0,0⟩,
  ⟨[3],0x16,0x10,0⟩,
  ⟨[4],0xc51c92cd3d14d55d9,0xb43682cf802004008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d707a0075306f0067705e80543048803b702d001d300c0,0⟩,
  ⟨[5],0x8418800000000000314724b00000000010620a3500000000c51c92ce45300000418828c3d251600014724b3504d55d910724b34f45459869c,0x59eb3b672cdd9ab33662cbd96b2b652c98220440881100901202c05d92b220fc348690d20fc1f83f07e0fc1f83f07e0fc120240480901200901202404809012024048090120240480901202ec858fb1c0e8210520a41481d03a08610c218430860e81d03a10e21c12024048090048090120240800901202404809012024048090120240481002002404809012024048090120240480901202404d8db1962c290520a42181d04308610c218430740e80801002010c2183a0740e81d010020040048090120240480901202408010020040048090120240480901202404809020040080100200240480901202404809012024048090120400801002004004809012024048090120240480901202404809b15626c40860720e41c839074040120240480901201001202408010020040080100120240480902004008010020040048090120240480902004008010020040080090120240480901202404810020040080100200400800901202404809012024048090120400801002004008010020024048090120240480901202404809012040080100200400801002002404809012024048090120240480901202404d87b0d616c203a0720e41c839072040080390720e41c839072040080100200400801002004008010020024048100200400801002004008010012024048090200400801002004008010020040048090120240480902004008010020040080100200400800901202404809012024048100200400801002004008010020040048090120240480901202404809020040080100200400801002004008009012024048090120240480901202404810020040080100200400801002004004809012024048090120240480901202404809b0760ac0d8004c0981302604c00c000020040080100200400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020e520b92077201f00000000000000000000000000001ffe1fc71f7a1f171e9e0000000000000000000000001e721e301dd81d6a1cdb1c2b00000000000000001c0a1bd31b861b231aaa1a10195518840000000000001858181617be175016cc162715611485139300000000135c130f12ac123311a410f410230f3c0e3f0d2c0d000cb30c500bd70b480aa309e8090c081a071205f404c0,0⟩,
  ⟨[6],0x851c90000000000031882cd00000000010728c3900000000c520b34f4530000041ca30e4125160001492ce41151661a0c624c39049459869b,0x2bfd7eafb5f2bdd7aaf35e2bbd76aeb5d2b9d720320640c8190320300600c0195c6b856fadd5b6b656bad55a6b4567acd596b2563ac5586b00190320640c81903202c0600c01957c0c8190320640c8190320300600c018032af55dab80caadd5aab3562ab8320640b81702e05c0b81702e0640c819022044088110220440881100b01602c058090135580c8190320640c81901602c0580b0180240480b01602c0580b01602c0580b01602c0600c019556aa553aa5546a854f0640b81702e05c0b8170320655381702e05c0b81702e05c0c819032012024048090120241102206402c0580b016024048090120240480b01602c0580b01602c0580b012024048090120240580b01602c0580b01602c0580b016024048090120240480b01602c0580b01602c0580b01602c0580ca9b532a583f084108210420840b80482404809012024048090190090135281702e05c0b81702e05c0240483206402404809012024048090120240480b01602c05809012024048090120240480901202c0580b01602c05809012024048090120240480901202c0580b01602c0580b01602404809012024048090120240480b01602c0580b01602c0580b01602404809012024048090120240480b01602c0580b01602c0580b01602c05d49a9151ea3032a8a10821042084108210320120901202404809012024048024048090200901202404809012024048090048090120240800901202404809012024048090120240480901202c0480901202404809012024048090120240480901602c058100120240480901202404809012024048090120240580b01602c058100120240480901202404809012024048090120240580b01602c0580b0160400480901202404809012024048090120240480901602c0580b01602c0580b0160400480901202404809012024048090120240480901602c0580b01602c0580b01602c05d44a875082d85b0b616c2d801004008010020040080100000000000000004008010020040040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d4229d225021ed000000000000000000000000000021cc218a213220b9202a0000000000000000000000001ffe1fb11f431ebf1e251d7500000000000000001d541d1d1cc51c4c1bbd1b181a5d198c0000000000001960191318a51821178716d716111535144300000000140c13a91330129611e6112b104f0f5d0e550d370d160cd40c710bed0b530aa309dd0901080f070705e904c0,0⟩,
  ⟨[7],0x4418800000000000214724b0000000000c620b34f0000000841c930e4120000031892cd3d14d500010828d3d14d55d908524b34f45355765b,0x1506a053fa7d4f69e53ba754e69c5370700e01c03800801002004a6d4d69a533a654c69852fa5d4b69652ba554a40b01602c0580b00700e01c038140280500a01402801c0380700e0129452706149a92d24a460c01804708e11c23d220600c01852102c0580b01602c0580600c00e01e9001602c0580b01602c0580600700e01c03d1f02c0580b01602c0580b01600e01c0380700e01e8f51da3946e8d027a32110220440b409c1383b0760ec1d83b07609c13827a300640c8190320640c8190180300600c01602c0580b0160640c81904e0300600c0180300580b01602c0580c0180300600c0180300600c01801c0580b01602c0580c0180300600c0180300600c01801c03807a2f45a8ad14a2744a8885404f4428785a0b41682d03b04e09e8703b0760ec1d83b07609c1382704f4340c8190320640c81903202c0580c0180300580b01602c0580b01602c0580b0180300600c01802c0580b01602c0580b01602c0580c0180300600c0180300580b01602c0580b01602c0580b0180300600c0180300600c01802c0580b01602c0580b01602c0580c0180300600c0180300600c0180328650ba140ca84d08a0f41a82d0406402c11022044088110220440c80580ba06088110220440881102204402c0580b01602404809012088110220440881100b01602c0580b0120240480901602c0580b01602c0580b01602c0580b0180240480901202c0580b01602c0580b01602c0580b0160300600c0120240480901602c0580b01602c0580b01602c0580b0180300600c0180240480901202c0580b01602c0580b01602c0580b0160300600c0180300600c0120240480901602c0580b01602c0580b01602c0580b0180300600c0180300600c01940a80d009ff3fa7e8019f80280500a014028050010013ec010020040080100200400000000000000000000000000000200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002082205620141fbc00000000000000000000000000001fa61f6f1f221ebf1e460000000000000000000000001e251de31d8b1d121c831bde00000000000000001bc81b9c1b4f1aec1a6819ce191e1858000000000000183717f517921719168a15e5152a1459137200000000134612ee128011f1114c10910fc00ed90ddc0cc90cb30c7c0c190ba00b110a6c09b108e007f906fc05e904c0,0⟩,
  ⟨[8],0x21070000000000010c520a0000000000841892ce00000004314728d3d100000210728c3d14d50000c624c39049459804420a34f45355765a,0x27d4f99f13de7b4f59e80dc1b80500a01402cf39e53c6784ef9dd3b6764eb0981302604c00c01803006022044088110220180300600c01a754e99d139e734e59c938e714e19c137c1c0380700e01c004008010020140280500a014028010020040080126f0110220440881102204402004008010020069bb3726d81f08e11c2381f03e2144284704207c0f82102c0580b01602c0580380700e01e6d4d90280500a0140280500380700e01c0200c018030060140280500a01f00e01c038040080100600c0180300380700e01c0380700e01c02004008010024d89af35a6a84703f350220440880b00f81f9a60b01602c0580b01601f03e07e6901602c0580b01602c07c0600c00e01c0580b02c0580b01602c0580b00c01801c0380700e02c0580c0180300600c0180300600c00e01c0380700e01c0580b0180300600c0180300600c01801c0380700e01c0380700e02c0580c0180300600c0180300600c00e01c0380700e01c0380700e01268cd006133e674cd99809c13ccb0881102204408809c138279953241602c0580b01602c04e09c1381f9900640c8190320640c8190320300600c0180300580b01602c0580b0160640c8190180300600c0180300580b01602c0580b0160300600c0180300600c0180300600701602c0580b01602c0580c0180300600c0180300600c01801c0380701602c0580b01602c0580c0180300600c0180300600c01801c0380700e01c0580b01602c0580b0160300600c0180300600c0180300600700e01c0380700e01e63cc698b31000cc39840981302604c0040000200400801002004008000000013066000200400801002004008000000000025f8000000000000000000000000000000000000012f8000000000000000000000000000000000000000000025e800000000000000000000000000000000000000000000000012f000000000000000000000000000000000000000000000000000000025d8000000000000000000000000000000000000000000000000000000000000158000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df41dc81d7b00000000000000000000000000001d701d4f1d181cc01c520000000000000000000000001c3c1c101bce1b6b1af21a5800000000000000001a4d1a2c19f519a8193a18ab1806174b0000000000001735170916bc164e15ca1525146a139912b2000000001291124f11ec116810ce101e0f580e7c0d8a0c820c770c4b0bf30b850af60a51099608c507de06e105ce04b0,0⟩,
  ⟨[9],0x10c60000000000000841c900000000004314828c00000000210624b3500000010c620b35049400008520a34f4535570031c930e41251661a,0x9752e65c4b796d2d40700e01c03e5a4b39652c6584af95d2b6560080100200403e07c0f81f0080100200400d9572aa54ca894f29a52ca49460dc1b83706e0180300600a1881b83706e0dc0300600a01402812024048090120240180280500a01402ca203b2865001d03a1642c85903a0740ec9f0520a4148290080100200693c044088110220440200400c0180349d022044088110220440200600c0180300600e01c08811022044088110080180300600c0180300693926e4d01a9321442881d03406a4c0380700e01501a03406a4b8140280500a01402801c038040092580a0140280500a01403401c020040080100600c0280500a0140280500a007008010020040080100600c00e01c0380700e01c0380700801002004008010020040180300380700e01c0380700e01c02004008010020040080100300692a0864a4939240b00fc910a21442885103e07c0f82c0580b01602c05807c0f81f03f2400b01602c0580b01602c07c0380700e01e4781602c0580b01602c0580b00700e01c0380700e0300600c0180300600c0180580b00700e01c0380700e01c0600c0180300600c0180300380700e01c0380700e01c038040080300600c0180300600c01801c0380700e01c0380700e01c020040080100600c0180300600c0180300380700e01c0380700e01c038040080100200400923a468019180981302604c00400002004008010020040040000091600801002004008010020000000000000000000000004008010020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b811b601b1e000000000000000000000000000000001b081adc1a8f1a2c0000000000000000000000001a211a0019c919711903187f000000000000000000001869183d17fb1798171f169015e000000000000015d515b41572151a14a114121362129c11c00000000011aa1173111b10ad101e0f790ebe0ded0d060c0900000be80b9b0b380ab40a1a096a08a407c806d605ce04b0,0⟩,
  ⟨[10],0x8400000000000004314800000000000210724b0000000010c51c92ce00000008418a30e4530000441c930e4535570021882cd4114d55d9,0x2454890380701402891121e434859080380700f01f20e4148101c03c0780f01f2023fc7e8fb1f23dc7a8f31e0040080100202303e07c0f8040080100340684608c1182303e0100200680d01a03417c7705e0bc3186305e0bc1783706e0dc0300500a014090120240480280500a014028120240480901200a0140280500a0163b01702e05c0b81700a0140280500a014040088ea06e3a03803606c2c85905206c0d81b8e6044088110220440200400c01a39011022044088110220100300600c01a388110220440881102206c0300600c0180300600e01c32012024048090120240180300600c0180300600a01c03804008010020040080100900600c0180300600c014028058e11be3701d0351b63646b8d40a80d01a8d20e01c0380700680d01a0351a00a0140280500a01403401c0200400919c0a0140280500a01402801c020040080100200c0180500a0140280500a01402801002004008010020040180300380700e01c0380700e01c32004008010020040080100300c01801c0380700e01c0380700e0100200400801002004008018030060180300380700e01c0380700e01c02004008010020040080100300600c01803466003196324638c40040046104c0981300300200400c608be0280500a014028008010020062f00200400801002004008000000000000045d000000000000000000000200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191418e80000000000000000000000000000000018dd18bc1885182d0000000000000000000000000000181717eb179e173b16c20000000000000000000016b71696165f161215af1536149c00000000000000001486145a141813aa1326128c11d111000000000010f510c9107c10190f950efb0e400d6f0c880b8b00000b750b330adb0a6209d309230868079706b005b304a0,0⟩,
  ⟨[11],0x430000000000000021060000000000010c51c900000000008418828c0000000431482cd3d20000031482cd41251600214728d3d14d55d9,0x22e0480a01422dc5a0300700e01c8b20700e01c0500a22c4578ad1562a00e01c03807c538a40380700f01e03c2c0580b00380780f01e03c07c518a113e2744d8980f81f0080100200403e07c0d4040080100200681502a0540a8080100200680d01a0540a81502a0200400801a0340680d01a0bc3182f05f12c1782f05e0be2503706e0940300600a016248120240480901200c0140280500b120090120240480901200a0140280500a01623c4602e05c0b81702e0140280500a014028080100100244502e05c0b81702e05c0280500a014028080100200444406606e21c4205206c0dc410981302602903606c0dc400220440881102206c0200400801a1f8110220440881102206c0200400c0180343e87a04408811022044088110080100300600c0180300700e01c038640c8044088110220100300600c0180300600c01c0380700e010020040080100200400c0180300600c0180300500a01c0380700e010020040080100200400c0180300600c0180300500a01402c3c0070ee1d4390020061c02604c098008010030dc0500a0140280500100200400c3686a008010020040080100000000000000000000010020040080100200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170f16ee00000000000000000000000000000000000016d816ac166a0000000000000000000000000000165f163e160715ba15570000000000000000000000001541151514d3147b140d13890000000000000000137e135d132612ce125511c61121105b000000000000103a10030fab0f320ea30df30d2d0c510b5f00000b490b120ac50a5709c809230868079706b005b304a0,0⟩,
  ⟨[12],0x20000000000000010c500000000000008418800000000004314724b00000000210724b39000000210628c3d14d500110624c390494598,0x2f85f8680f41e84107a0f4208410830ce190130260600c4310260600c0180390c2178180300600e01c0390ba16c2c8570a80680d01c0383406801a0380700e01c1603404501c0380700e01c03c1682d05a0380700e01c0380780f01e0d41ac2906a0d41ac280c40d4028050100200b81702e05c028080100200442702a0540a815010020040080100361342502a0540a815010020040080100340680d84908c0a81502a0540a8080100200400d01a0340680d0c608e1102f04608c1b83704a08c11823022044088110220440300600c01a10812024048090120460180300600a0161041f024048090120240481180600c0140280500b07a0e812024048090120240480300600a0140280500a014020040080100208102e05c0b81700c0140280500a01402805010010020040080100300600c0180300600a0140280500a0140280801002001c1c83602800c1a04c098008010030640500a014028008010020060c00200400801002004004000000000020bc160040080100200400800000000000000000000000000000000801002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000014d914b8148100000000000000000000000000000000146b143f13fd13a5000000000000000000000000139a1379134212f51292121900000000000000000000120311d7118a112710ae10140f640000000000000f4e0f220ee00e720dee0d490c8e0bbd0ad600000acb0a9f0a5d09fa097608dc082c0766068a05980490,0⟩,
  ⟨[13],0x8400000000000004314700000000000210620a0000000010c51ca30e0000010c520b3504940010c620b350494598,0x610961842584b0bd0541402b0560a01582b0560da0a02b0560ac1b03606d04e0900f01e03c09c1101e03c098130261820800f02604c098130301803000f02604c098130300600c04508a114228460100340680d08c13c0680d01a03406c0f0400801000d01a0340680e01d038100200400340680d01a0380700e01d0341682d05a0b40680d01a0380700e01c0380781e06a0780f40c0620780f01e8161883101200a0140280581405c0b81702e08c0280500a0140440902e05c0b81702e08c0280500a0200400881101c0b81702e05c0b81700a014028080100200400880d0160201502a0540a81502a01402808010020040080100340300600c0180301502a0540a81500a020040080100200400d01a03601c020140060082604c00400801800ffc13026002004008017fc0080100200400800800000000003fd004008010020040080080000000000000000ff1fd8020040080100200400000000000000000000000000000000000000000004004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001271124500000000000000000000000000000000123a121911e211950000000000000000000000000000117f1153111110b9104b000000000000000000001040101f0fe80f9b0f2d0ea90e0f0000000000000e040de30dac0d540cdb0c4c0b9c0ad609fa000009ef09ce098c093408bb082c077c06b605da04e803e0,0⟩,
  ⟨[14],0x1060000000000000c51c900000000008418828c00000008420a30f4540000c51ca34f453557,0x4108212024041082120240500a00600c0180300600c01c038fe80c0180380700e0281080600c01c03807014028050fe5fc00d01c0380705d01c0380700e01e1602a80e01c0380780f01e0b41680e01c0380780f01e03c078400801000700e01e03c0780f01e04c0981e09a1340f04d09afddfb03e0780140400801005c0b81702e05c04008010020043f502a0540a81503c0200400801003406bf47e60540a81502a054040080100200680d01a035f93f102a0540a81502a054040080100340680d01a034068067e0fbdf7020040080100200400200400d01a0340680d01a038073ed006005f63eb01400400bea04c09800801002005f480200400801001000000000007d0f9c010020040080100100000000000000f99f280200400801002004000000000000000000000000000000004008010020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb70f75000000000000000000000000000000000f540f1d0ed00e6d0000000000000000000000000e570e2b0de90d910d230c9f00000000000000000c890c5d0c050b970b130a6e09b308d70000000008b6087f083207c40735069005d50504041d0320,0⟩,
  ⟨[15],0x4500000000000004418800000000004314724b0000000841c92cd41200008418930e453557,0x961843084b096178140280500ac158280500ac1582b06c0a01402b0560ac1b03606cf900780f01e03c0780f02604c4180f01e04c098130261800780f02604c098130260602504a01e04c0981302604c0c018030f8c22be208a11422be17c013c0400801a035efbde08c0540400d01a03406bdd0400801002001a0340680d01a039ee0200400801000d01a0340680d01c038073db7b4080100200400800680d01a0340700e01c038073d97b0f5c1682d05a0b41680d01a0340700e01c0380700f01ef5800bd501400400bd404c004008010020080100200400400000000001e98020040080100200200000000000001e93d1004008010020040040000000000000000000f41e7802004008010020040000000000000000000000000000000000000000000400800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e990e62000000000000000000000000000000000e570e2b0de90d910000000000000000000000000d860d650d2e0ce10c7e0c0500000000000000000bef0bc30b760b130a9a0a0b095b089500000000087f0853081107ae072a069005d50504041d0320,0⟩,
  ⟨[16],0x200000000000000210700000000000310620a00000004318828c3910000431492cd411516,0x2f85f07a0f41e83d0821041e83d07a1042084809004c098180260600c0180260600c018030070098180300600c01c038070420180300600c01c0380700e02879cf342e85d7981180680d01a039e5bca0aa0340680e01c038100200400800680e01c0380700e7920b41682d01a0380700e01c0380780f7900b41682d05a0380700e01c0380780f01e03de3bc678a100200400800380700e01c03c0780f01e03c098010140040082601400400801788f0de102600200000000000f04010020040080080000000000000780008010020040080080000000000000000efddf3bd0040080100200400000000000000000000000000000200400801002004000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d080000000000000000000000000000000000000cf20cc60c7900000000000000000000000000000c580c2c0bea0b920b2400000000000000000b190af80ab60a5e09f0096c08d2081700000000080c07eb07b4075106d80649059904de04020310,0⟩,
  ⟨[17],0xc50000000000010c51c900000000314724b34f00004314828d3d24d6,0x280570ae1402b8570aeef00e01c0380700e01c0380a01401c038070140280500ac0e01c0380a0140280560ac15bbb77420ddc80e01c038073b876e0380700e01e03ddb3b505a0380700f01e03c07bb40801000700e01e03c0780f01e04dd98400801000700f01e03c0780f02604c09bb27621282504a01e03c0780f01e04c0981302606000826002005d800a00200400baf75c09800800000000000020040080100100000000000000eb5d60020040080100100000000000000001d5baa004008010020040000000000000000000000001d4ba874e00801002004008000000000000000000000000000000000000000040080100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b450b0e00000000000000000000000000000b030ae20aab0a5e09fb0000000000000000000009da09a3095608f3087a07eb074600000000073b071a06e3068b061d058e04e9042303520260,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x30000000000000031880000000000c51c930e00000210620b350495,0x4b0bc1781582b0560a01582b0560d81b0280560ac1583606c0d81e80f01e03c0780f01e03c09ba601e03c0781302604dd280f01e03c0981302604c0c3a40941280780f02604c098130300600c3a37442084100f02604c098130300600c0180380040080a00200400ba1014000000000000080100100000000000000008010020040040000000000000000740008010020040000000000000000000000e7dcf0020040080100200000000000000000000000000000039d00400801002004000000000000000000000000000000000000000000000000000200000000000000000000000000000000009720000000000000000000000000000000000000951090f08b70000000000000000000000000896085f081207af072b0691000000000000067b064f060d05b5053c04ad03fd03370250,0⟩,
  ⟨[19],0x10620a30e412,0x1400400801738028000000000000100200200000000000000010020040040000000000000000004008010020000000000000000000000736008010020040000000000000000000000001cd0020040080100200000000000000000000000000000000000000801002000000000000000000000000000000000041c03da03820314029001f601460080,0⟩,
  ⟨[20],0xc51c92cd3d1,0x20040180a0000000000073200800000000000000020040040000000000000000004008010000000000000000000000002004008010000000000000000000000000730008010020040000000000000000000000000003970040080100200000000000000000000000000000000003cf0398034b02e8026f01e0013b0080,0⟩,
  ⟨[21],0x51c92cd3d1,0xa0000000000072c0080000000000000002004004000000000000000000400801000000000000000000000039500400801000000000000000000000000072800801002004000000000000000000000000000393724008010020000000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[22],0x418828c390,0x50000000000000000400800000000000000000040080000000000000000000000010020040000000000000000000000001c8802004008000000000000000000000000000720008010020000000000000000000000000000000000346030402ac023e01ba01200070,0⟩,
  ⟨[23],0xd,0x20000000000000000000000000000000000010,0⟩,
  ⟨[24],0xd,0x20000000000000000000000000000000000010,0⟩,
  ⟨[25],0xc,0x10,0⟩,
  ⟨[26],0xc,0x10,0⟩,
  ⟨[27],0xc,0x10,0⟩,
  ⟨[28],0xb,0x10,0⟩,
  ⟨[29],0xb,0x10,0⟩,
  ⟨[30],0xb,0x10,0⟩,
  ⟨[10,10],0x10000000000000010c500000000000110624b00000000110724c39100000210624b350494,0xae3c4080600c0440300600c0180382100e01c0202100e01c020040080841500700e010020040080100a01400e01c020040080100200400807c1600c01801dc702c0180300380700e0841600c01801c0380700e01dc682104e0300600700e01c0380700e01dc602704e0300600700e01c0380700e01c03804716e280600c0180300380700e01c0380700e01c02004008004008030020000000a0140000000000000c0500a00000000000000001c480a0140000000000000000000000e2000801000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc90000000000000000000000000000000000000bbe0b9d0b6600000000000000000000000000000b5b0b2f0aed0a8a0a11000000000000000000000a0609da098d092a08a6080c0751000000000000073b070f06cd066a05f1056204b203ec0310,8⟩,
  ⟨[11,9],0x10000000000000010c500000000000210724c00000000214724c39000000214724c390494,0x1a0140280500a05c028050100200a0040520100200670e0a40200400c018030290220100200600c0180300670ce14090040080180300600c018030050340681501600e01c0382a05401c0380700e0101502a00e01c03807008010023840540500380700e01c020040080100238302801c0380700e01c0200400801002004008e080380700e01c03807008010020040080100200600c0040000a01400000000014028000000000000000a0140080000000000000000702e000500000000000000000000000006fe004000000000000000000000000000000001bf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c210000000000000000000000000000000000000c160bf50bbe00000000000000000000000000000ba80b7c0b2f0acc0a48000000000000000000000a3209fb09ae094b08c7082d077d0000000000000767073006e3068005fc056204b203ec0310,7⟩,
  ⟨[11,10],0x430000000000010c520a00000000010624b3900000010c624a34f453,0xa0140280803a0740200403a0100200600c074148040080180300600c044088040080180300600c0180337d05401c03b7c03e01c0380700edec0e82a00e01c03807008011bd02a05401c0380700e01002004008de41501403e01c0380700e01002004008010023786ee01c0380700e01c0380400801002004008010030010020000000a01400000000000dd80500a000000000000000000500a00000000000000000000006ea004008000000000000000000000000000dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3d0a1c00000000000000000000000000000a1109f009b9096108f300000000000000000000000008c70885082207a9070f065f0000000000000654063305f1058e0520049103ec03310260,8⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,11],0x20000000000000841890000000000c520a34f0000000c620a30f453,0x140281d0080740200400c0740200400c018030110220100200600c018030060420a80382103e01c038070420840f80700e01c038040420841500700e01c03804008011b982a02807c0380700e01c02004008010023720280500380700e01c0380400801002004008011b8801000dc0050010000000036f014028000000000000036e0140280000000000000000000db4008010000000000000000000000000db1b58010000000000000000000000000000000006d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000967000000000000000000000000000000000951092508e30880000000000000000000000000085f082807d0076206d3062e0000000000000000060d05cb05730505048103dc03210250,9⟩,
  ⟨[12,8],0x10000000000000010c500000000000214724b00000000314728c39000000314728c3904d3,0x260d00a80d01a0540680d01a0340880604a0940300500a0940900600a014028056d20480300500a0140280500ada00b80600a0140280500a014040086ce06c0d829034010020040520500200400801002366052044020040080100200600cd9414811022010020040080180300600cd9008811008010020040080180300600c018030076c6010020040080100200600c0180300600c01402b620020040500a0020040080a00400000000000001b080a01400800000000000000006c00280100200000000000000000000006be00001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4d0000000000000000000000000000000000000c420c210bea00000000000000000000000000000bd40b9d0b500aed0a74000000000000000000000a530a1c09cf096108dd084307930000000000000772073b06ee068005fc056204b203e10310,6⟩,
  ⟨[12,9],0x440000000000010c620a00000000210624b34f00000210624b34f494,0x340a80d01a0340302500c015af02500c0140280504a0480300500a014028056ba05c0300500a0140280500a0200d01b0520680200405206802004008011ae029052010020040080100335b052044020040080100200600c019ad011022010020040080100300600c018030076b2010020040080100200600c0180300600c015ac0010140040080101400800000000001ab80a00400000000000000003560140280100000000000000000001aa800004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8a0a5e00000000000000000000000000000a530a3209f00998092a00000000000000000000091408e808a6084307ca073b069600000000000006800654061205af053604a70402033c0260,7⟩,
  ⟨[12,10],0x20000000000000841c90000000000c520a34f0000000c520a30e453,0xa80d0660181980600a0141982500c0140280500a0480900600a0140280500a0140e81a0080740d0040080100e81d034010020040080100e82905201002004008010030066a80a408811008010020040080180300600cd4c03811008010020040080100300600c018030060020040080a002000000006a402805000000000000006a20280500000000000000000001a800a014000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095c000000000000000000000000000000000946091a08cd086a0000000000000000000000000849081207ba074c06bd0618000000000000000005f705c0056804fa047603dc03210250,8⟩,
  ⟨[12,11],0x431480000000000841c930e0000000851c930e453,0x1983300c0141980600a014028120240180280500a0140282a0340740d0040080740e81a0080100200403a0740d0040080100200400cd3c14811022010020040080100300600cd3808811008010020040080100300600c0180300100200c008010000000180a0020000000000000c0500100000000000000001a68030140040000000000000000000001a600a0000040000000000000000000000000006960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000827080607cf07770000000000000000000000000761073506e806850601056700000000000000000551051a04cd046a03e6034c029101c0,9⟩,
  ⟨[12,12],0x11060000000000431482cd0000000441882cd412,0x6036018028050240180280500a0140d02a0340100e81a0080100201d03a068020040080100234a03a0a40d0040080100200400c019a4811022010020040080100200600c0180300100600400800006004008000000000180a00200000000000001a40030140040000000000000000000d1c050000020000000000000000000000001a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000730070406c200000000000000000000000006b70696065f0607058e04ff000000000000000004f404c80486042e03b50326027601b0,10⟩,
  ⟨[13,7],0x10000000000000010c500000000000210620a00000004314728c39100000314724c390493,0x501380700f01e0b40780f01e03c0280800a0200400802e02004008010021a281e0100200400801a035a20150100200400801a0340680d68606c1182304a06c0300600c0940880600c018030066840940901b00c0180300600a015a08250240480300600c0180280500a015a033f0240480900600c0180280500a0140280567c0100201700c0180300600c0140280500a01402808010cf40080167802800801002cec01000000000000006740080100000000000000000ce59c0020000040000000000000000000cdd9b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c210000000000000000000000000000000000000c160bf50bbe00000000000000000000000000000ba80b7c0b3a0ae20a7400000000000000000a690a480a1109c4095608d20838077d000000000000075c072506d8067505f1055704a703e10310,5⟩,
  ⟨[13,8],0x8400000000000110620a00000000210724b35000000210724b390493,0x5501e0b40780f01e014188310100219a81703c020040086680f00f0080100200400d6660540a8080100200400d01a0340d82304a06c030066640940d80600c0180333104a0480300600c018030056600940900600c0180300600a01402b2f0240480900600c0180300500a0140280565ccb40201700c0180300600c0140280500a01402808002004050010020059600a00000000000000cac0500200000000000000001950020040000000000000000000000ca59400a000000000000000000000000000000327000000000000000000000000000000000000000003260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac10a9500000000000000000000000000000a8a0a5e0a1c09c40956000000000000000000000940091408c7086407eb075c06ac0000000000000696066a061d05ba054104a703f703310260,6⟩,
  ⟨[13,9],0x30000000000000841c90000000010c620a30f00000110620a34f453,0x4601e03c028080620200400864a05c0f0080100200432402a020040080100200680d03606c0d8066460940d80600c019910250360180300600c019908250240180300600c018028056400480900600c0180300600a0140280563ec780201200c0180300600c0140280500a014028010140040080163a028000000000018e00a000000000000000018d80a0040000000000000000000634c64050000000000000000000000000000c600080000000000000000000000000000000000062e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099e000000000000000000000000000000000988095c090f08ac0000000000000000000008a10880083e07e6077806f4064f0000000000000644061805d6057e0510048103dc03210250,7⟩,
  ⟨[13,10],0x10000000000000031480000000000841882ce0000000851c92ce412,0x1ec580f00806207804008010c540a8150100200400801a0a40d833036018030330360180300600c0940d80600c0180300600a0940901200c0180300600c014028056280480201200c0180300600c0140280500a014008010140040000000000c05000000000000006260280000000000000000000c4805000000000000000000000000062200400800000000000000000000000000000188000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008750000000000000000000000000000000000000854081d07c500000000000000000000000007af0783074106e9067005d6000000000000000005c00589053c04d9046003c603160250,8⟩,
  ⟨[13,11],0x21070000000000431882cd0000000441c92cd412,0x1781e05e0780400802e05c040080100200401b05206c0303306606c0300600c0cc1981b00c0180300600cc3c128120360180300600c0180280561c0480201200c0180300600c0140280500a004050010000018680a00200000000000c300180a00000000000000001858030140000000000000000000000c2800801000000000000000000000000000184b080000000000000000000000000000000000000018380000000000000000000000000000000000000000000000075c073006e300000000000000000000000006d806b70675061d05a405150000000000000000050a04de0491042e03b50326027601b0,9⟩,
  ⟨[13,12],0xc500000000000214728c00000000318828c3d1,0xbc0f00800a0200400801006c0db0605206c030060660cc0d80600c018033050660940d80600c0180300600ac100900400c0180300600c0180280500a02800800606028008000000018100a002000000000000018080301400000000000000000006000040080000000000000000000000005febf8008000000000000000000000000000000002fd00000000000000000000000000000000000000000000067006390000000000000000000000000000062305ec059f053104ad00000000000000000000048c044a03f203840300025b01a0,10⟩,
  ⟨[13,13],0x430000000000010c624b00000000210728c3d1,0x1e010020042fc05206c032fb05206c0300600cbe97c8330360180300600c0197c0120080180300600c0180300500a00c0080300200000003014004000000000017b80300200400000000000000005ec00c0080100000000000000000000005eabd0008010000000000000000000000000000002f35e40000000000000000000000000000000000000000005ec05cb000000000000000000000000000005c0059f055d04fa048100000000000000000000046b043f03f203840300025b01a0,11⟩,
  ⟨[14,7],0x840000000000010c51c900000000210620a35000000214724b34f493,0x1303004c0c0180300d01a00d01a0d00680d01a0357880d01a0340680e01cbc00680d01a0340700e01c03811823046018028050620180280500a0140901200a0140280500a0141881700a0140280500a014040085de0c40b81700a0140280500a02004008010bb976aec00c0540a80500a014028080100200400801a00400aeb014004008015d400801000000000002e95d000800000000000000005ce0080100200000000000000000002e60040080000000000000000000000000005cab90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a690a3d00000000000000000000000000000a320a1109da098d092a00000000000000000000091408e808a6084e07e0075106a1000000000000068b0654060705a4052b049c03f703310260,5⟩,
  ⟨[14,8],0x430000000000000c51c900000000110620a30e0000010c620b34f3d1,0x2604c0c0180780d006ae302a0340680d5c413c1a00d01a034072e10400340680d01a0380700e0460941180600ab801880600a01402adf0240180280500a01402ade0620180280500a01402805010b740b81700a0140280500a01404008010b700b80602e0140280500a01404008010020040010020040080a004000000000000280500000000000000000b6d6d00200400000000000000000005b2b600100200000000000000000000000000016b802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b90998000000000000000000000000000000000977094008f308900000000000000000000008850859081707bf075106cd06330000000000000628060705c5056d04f4046503c0031b0260,6⟩,
  ⟨[14,9],0x20000000000000431880000000000c51c92ce0000010c51ca30e411,0x16b0180680d00680d5aa0540680d01a0356a02001a0340680d01c0381282300c0941180600a0156983100c0140280500ab480900600a0140280500a0156881700c0140280500a01402808010b416781700c0140280500a01402808010020042ce0140040080a0020000000001400800000000000002cd0140280000000000000000000b31658020040000000000000000000000b2801002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d80000000000000000000000000000000008cd08ac086a081200000000000000000000000007f107ba076d070a069105f700000000000005ec05cb0594054704d9045503bb030b0250,7⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,10],0x21070000000000441882ce0000000841882cd3d2,0x1648340780d00680d5900800680d01a0340702358e0940300505e0940300500a0141783100c0140280500a0156303102e0180280500a01402805010b156201702e0180280500a01402805010020042c300200400800000028008000000000000a01400000000000000002c20140280000000000000000000001608020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075c073006e300000000000000000000000006d806ac066a0612059904ff000000000000000004e904bd047b042303aa031b027601b0,8⟩,
  ⟨[14,11],0x10c600000000000314728c0000000441882cd411,0xd41a83401a0540a80d01a03406ac00460181782500c0140282f04a0180280500a0155f8120360180280500a0140280557c05c0b80600a0140280500a0140400857aaf000801000aec00801000000002ba01400400000000000002b957002800800000000000000000015b80a0040040000000000000000000000002b656a000008000000000000000000000000000000000000000000000000000000000000000000000000000000006ee06cd068b0000000000000000000000000000066a063305e6057804f4000000000000000004e904bd047b042303aa031b026b01b0,9⟩,
  ⟨[14,12],0x8400000000000210620b00000000314728c391,0x350680540680d01aad011ab30460180282f04a0180280500a0940d80600a0140280500aac80b80600c0140280500a0140280856200400ab00020040000055e00400800000000002ae55a0280080000000000000000ab00500a0020000000000000000000000aac010010000000000000000000000000000002aa00000000000000000000000000000000000000000000060d05e1000000000000000000000000000005cb059f055d0505048c00000000000000000000046b043403e7037902f5025b01a0,10⟩,
  ⟨[14,13],0x20000000000000c520a00000000210724c391,0xd01a0cc128060660940300500aaa41981b00c0140280500a0480900600c0140280500a0140280300200c0080100000c018010020000000000600c0080100000000000000aa0018030020040000000000000000000a9c008020020000000000000000000000000002a654a000000000000000000000000000000000000000000579000000000000000000000000000000000558052104c9045b000000000000000000000445041903cc036902e5024b0190,11⟩,
  ⟨[14,14],0x441ca0000000010c520b350,0xcd5203300c01551aa20360180280500a0480901200c0180280500a01402803006004008030020040000054200c0080100000000000540a7c01801002000000000000000029e00200800800000000000000000000000053aa7000000000000000000000000000000000000000045a042e03e103730000000000000000000003680347031002b8023f01b00100,12⟩,
  ⟨[15,7],0x300000000000008418800000000210620a30e00000110620a30e3d1,0xe028050a6c0704901c0380784901c0380780f01ea680700e01e03c0780f0260c40f03100a01402a9903c01402808010a600b80500a02004008010a5c1e00500a0200400801002006a96078054028080100200400801a03406a9502a0540a8080100200400801a0340680d01a0054a001002005498020000000000052400800000000000000005220080100000000000000000001480020000040000000000000000000001478000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095100000000000000000000000000000000093b090f08cd087500000000000000000000085f083307f10799072b06a7060d000000000000060205d60594053c04ce044a03b0030b0250,5⟩,
  ⟨[15,8],0x20000000000000431880000000000c51c92ce0000010c520a30e411,0x701404e0920380728e0aa0380700f01ea341680e01c03c0780f01e0c40f00506207802805010a300b80500a0200400851605c0280501002004008010a280a80500a020040080100200680d512a200a81500a020040080100200680d01a03400801002004050000000000028701400000000000000002860040080000000000000000000a14050020000000000000000000000000a1001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e30000000000000000000000000000000008d808b70875081d00000000000000000000000007fc07c507780715069c060200000000000005f705d6059f054704d9045503bb030b0250,6⟩,
  ⟨[15,9],0x214700000000008418828c0000000841882cd390,0x2480e5061240700e01ea081680e01c03c0780f0620141881e00a0141881e00a0140400850208c028050100200400850005402805010020040080100353f81500a014040080100200400d01a03400801002000000000140000000000000005000000000000000000013f00a00400000000000000000000009f40100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073006f906ac0000000000000000000000000696066a062805d0056204de000000000000000004c8049c045a0402038902fa026001b0,7⟩,
  ⟨[15,10],0xc600000000004314728d00000004418828c3d1,0x450920393e00e01c0380780f4f69e80f00506a0c4028050100c41180500a020040084f205c1180500a020040080100213c27702a05402805010020040080100340680101400400000006004000000000013b00a000000000000000013a80a00000000000000000000004e80080000000000000000000000000004e6000000000000000000000000000000000000002720000000000000000000000000000000000000000000006b2067000000000000000000000000006650644060d05c0055204c3000000000000000004b8048c044a03f203840300025b01a0,8⟩,
  ⟨[15,11],0x4400000000000210624c00000000318828c390,0x1240700e01c03d3881e06a0780280506a08c028050100201881704601402808010020042704de0540280500a020040080100200680a0020013700a002000000004da00c00800000000000004d800c05000000000000000000013580a0020000000000000000000000001350010000000000000000000000000000000004d200000000000000000000000000000000000000000062e0602000000000000000000000000000005ec05c0057e051b0497000000000000000000000476043403dc036e02ea025001a0,9⟩,
  ⟨[15,12],0x30000000000010c520b00000000214724b350,0x1000e01c0bc1181e00a0bc1180500a02017831046014028080100213401702e014028050100200400801002800a67014004000004cc028008000000000026500600400000000000000004c80280080000000000000000000002630020000000000000000000000000000004c49840000000000000000000000000000000000000005790000000000000000000000000000056e054d051604be044500000000000000000000042f03f803ab034802cf02400190,10⟩,
  ⟨[15,13],0x451ca0000000010c520a30f,0x1e4c00bc1180500a97c1782300a014040084bc05c0b80500a0140400801002001803002000050010000000000300200400000000000000030020040000000000000000000028008000000000000000000000000000974000000000000000000000000000000000000000444040d03c00352000000000000000000000347032602ef0297022901a50100,11⟩,
  ⟨[15,14],0x31890000000000c520a30f,0x970118054b69681180500a0200b81702e01402805010020042590060052c003002000002574ac00400800000000002554a8004008000000000000000000801001000000000000000000000000094d2900000000000000000000000000000000000003dc039a0337000000000000000000000000031602df02870219019500f0,12⟩,
  ⟨[15,15],0x21480000000000841ca30f,0x2510469412782300a0152701700a014028050100203700349a00c0080049892c008010000000024a492920008010000000000000091c0500100000000000000000000000009192280200000000000000000000000000000000003a5036e0316000000000000000000000000030002d402870219019500f0,13⟩,
  ⟨[16,6],0x30000000000000841880000000011051c92cd00000110724b30e3d1,0xd81b03d01e03c0780f02604c2700f02604c0981848803c098130260600c01809a0f0040080100d0040080100340a8080100200680d01a13c040080100340680d01a038278200100200680d01a0340700e01c080100200100340680d01a0380700e01c0380080a00200400a434840080000000000120802004004000000000000024000400801000000000000000000011f80200400800000000000000000000011f0020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093000000000000000000000000000000000091a08ee08ac0854000000000000000000000849081d07e60799073606bd062e000000000000062305f705aa054704ce044a03b0030b0250,4⟩,
  ⟨[16,7],0x20000000000000431470000000010c51c92cd0000010c620a30d3d1,0x6c0d91e80f01e04c2700f02604c0980f01e04c098130300611e03c0100200f0080100200423b03c0200400801a0351d0150100200400d01a03406a3909e0200400801a0340680d01c0391c0200400200400d01a0340680e01c0380700100200400a37004000000000008d91a802000000000000008d00100200000000000000000002330040080100000000000000000000002320040000000000000000000000000000000ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c20000000000000000000000000000000008b70896085f081200000000000000000000080707e607af076206ff068605f700000000000005ec05cb0589053104c3043f03b0030b0250,5⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,8],0x210700000000008418828c0000000841c930d390,0x46203c2700f02604d1800f01e04c098130300f00401e0680200403c03c0200400801a8bc0f0080100200680d01a8b8100080100200680d01a0340722d0400200400801a0340680d01c0380700100200400000000028050000000000000045800800000000000000000008ad1500200400000000000000000000008a40100200000000000000000000000000002b000000000000000000000000000000000000000000000000000000000000000000000000000000000746071a06cd00000000000000000000000006b7068b064905f1058304ff000000000000000004e904bd0470040d038902fa026001b0,6⟩,
  ⟨[16,9],0xc600000000004314724b00000008418828c390,0x4e01e04d1400f01e04c098130680780400803c078040080100f00f0080100200680d02a078040080100340680d01a89c100080100200680d01a0340700e014004050010000000500100000000000014028000000000000000044c00800000000000000000000000100200400000000000000000000000000005600000000000000000000000000000000000000000000000000000000000000000000000000000068606440000000000000000000000000639061805e10594053104b8000000000000000004a20476043403dc036e02ea025001a0,7⟩,
  ⟨[16,10],0x8500000000000210624c00000004314728c38f,0x17407a2501e03c0981303c0d02681e0100201e01e0100200400d0780540f0080100200680d01a891118200100200400801a0340680d01c888050010000040080000000005001000000000000008840500a000000000000000000022000400800000000000000000000000000000015800000000000000000000000000000000000000000000000000000000000000000000000062305ec000000000000000000000000000005d605aa056805050481000000000000000004760455041e03d1036302df024501a0,8⟩,
  ⟨[16,11],0x300000000000010620b00000000214728c390,0x780f0260d40f01e0100d41a81e0100200403c02a0780400801003406a1f02a054040080100200680d01a0340500143c00400800000874008010000000000043886c05001000000000000000010d00a00400400000000000000000000010c8010000000000000000000000000000000004300000000000000000000000000000000000000000005a5000000000000000000000000000000000579053704df0466000000000000000000000450041903cc035e02da02400190,9⟩,
  ⟨[16,12],0x210620a30e,0x42e0050b0010020010a80100200000000428004008000000000000001402800800000000000000000000080000000000000000000000000000000000000000000000000000000000000000000002c20296025401fc018e010a0070,10⟩,
  ⟨[16,13],0xc51c92cd,0x6004008030020040000000600400800000000000030020040000000000000000002000000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,11⟩,
  ⟨[16,14],0x51c92ce,0x1098030020040021200600400800000001088030020040000000000000002002000000000000000000000000108000000000000000000000000000000000000021301c6016300ea0050,12⟩,
  ⟨[16,15],0x841882ce,0x20f00683801801002834018010020000020c00600400800000000000030020000000000000000000000001058020000000000000000000000000000000000239020d01cb017300fa0060,13⟩,
  ⟨[16,16],0x314728d,0x10500300282401801002001040030020040000000000c00800000000000000000000020700400000000000000000000000000000001d1019a014d00df0050,14⟩,
  ⟨[17,6],0x10000000000000011060000000010c51c92cd0000010c51ca34e3d1,0x240180300600e01c0300600e01c0380710300801a0341a00d01a03406a050680340680d01c0390202001a0340680e01c038072030aa0340680d01c0380700e01e03d0102d05a0340680e01c0380700f01e03c07801014004008020000000000000400400000000000002010040080080000000000000000800ff8020040080000000000000000000000ff0020000080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088b00000000000000000000000000000000000008800854081200000000000000000000080707e607af076206ff068605f700000000000005ec05cb0594054704d9044a03b0030b0250,4⟩,
  ⟨[17,7],0x418828c390,0x1000000000000000040000000000000000000004008000000000000000000000001000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,5⟩,
  ⟨[17,8],0x314724b34f,0x4000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,6⟩,
  ⟨[17,9],0x314724b34f,0x400000002000000000000280000000000000000014000000000000000000000000801000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,7⟩,
  ⟨[17,10],0x210620a30e,0x2000008000000000080000000000000014000000000000000000000400000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000002c20296025401fc018e010a0070,8⟩,
  ⟨[17,11],0x10620a30e,0x5001000000018010000000000000600400000000000000000140040000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,9⟩,
  ⟨[17,12],0xc51c92cd,0x140040000a00200000000002004000000000000000a0020000000000000000000004000000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,10⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,13],0x51c92ce,0x180a002000000030020040000000000001801002000000000000000000a002000000000000000000000000000002000000000000000000000000000000000021301c6016300ea0050,11⟩,
  ⟨[17,14],0x41882ce,0x7f4018010007f000801000000001fb002004000000000000000200400400000000000000000000003f80000000000000000000000000000000000001fd01bb016300ea0050,12⟩,
  ⟨[17,15],0x114728d,0x27e800801000000fc801002000000000000280080000000000000000000001f800000000000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[17,16],0x314728d,0xfb8030067d801801002000fa8030020040000000000c0500100000000000000000001f400400000000000000000000000000000001d1019a014d00df0050,14⟩,
  ⟨[17,17],0x14724c,0x1f33e400c008013e27c0018010020000000100600000000000000000000040000000000000000000000000000000174012700c40040,15⟩,
  ⟨[18,6],0x418828c390,0x1000000000000000040040000000000000000004008000000000000000000000001002004000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,4⟩,
  ⟨[18,7],0x314724b34f,0x80000000000000000004000000000000000000000000800800000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,5⟩,
  ⟨[18,8],0x314724b34f,0x40000000200000000000008000000000000000000400000000000000000000000080100000000000000000000000000040080000000000000000000000000000007bc00000000000000000000000000000000000000030402cd0280021d01a401150070,6⟩,
  ⟨[18,9],0x10620a30e,0x800000000008000000000000000400000000000000000000040000000000000000000000000010020000000000000000000000000000010000000000000000000000000000000000000286024401ec017e00fa0060,7⟩,
  ⟨[18,10],0x10620a30e,0x801000000008010000000000001400400000000000000000040080000000000000000000000f70020000000000000000000000000000000020000000000000000000000000000000000286024401ec017e00fa0060,8⟩,
  ⟨[18,11],0xc51c92cd,0x2004000010020000000000200400000000000000020020000000000000000000000004000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,9⟩,
  ⟨[18,12],0xc51c92cd,0x3da004009ec002004000003d6004008000000000000a0020040000000000000000004000000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,10⟩,
  ⟨[18,13],0x418828c,0x60040080000600400800000000018010020000000000000000800000000000000000000000000000000000000000000000000000000001dc019a014200d40050,11⟩,
  ⟨[18,14],0x418828c,0x3d400c008013d200c00801000000f40030020040000000000001001000000000000000000000000000000000000000000000000000000001dc019a014200d40050,12⟩,
  ⟨[18,15],0x114728d,0x279c01801002000f30030020040000000000c00800000000000000000000008000400000000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[18,16],0x14724c,0x1e53c800c008013c6788018010020000000300200000000000000000001000080000000000000000000000000000174012700c40040,14⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,17],0x10620a,0x3c2780018013be77801801002000ee800000000000000000000000000000000000000000000000148010600ae0040,15⟩,
  ⟨[18,18],0x8520b,0x18033b800c0180100276c01801000000000000000080100000000000000000000000000148011100b90040,16⟩,
  ⟨[19,5],0x418828c390,0x8000000000000000400400000000000000000040080000000000000000000000ed002004000000000000000000000000000002004004000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,3⟩,
  ⟨[19,6],0x314724b34f,0x40000000000000000004000000000000000000000000801000000000000000000000000000000800800000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,4⟩,
  ⟨[19,7],0x14724b34f,0x8000000000000000000400000000000000000000000080100000000000000000000000003b20000080000000000000000000000000000000000000000000000000000000000000000000002bd0270020d019401050060,5⟩,
  ⟨[19,8],0x10620a30e,0x40000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,6⟩,
  ⟨[19,9],0x10620a30e,0x800000000008000000000000000400000000000000000000040000000000000000000000000010020000000000000000000000000000ec0000000000000000000000000000000000000286024401ec017e00fa0060,7⟩,
  ⟨[19,10],0xc51c92cd,0x2000000010000000000000200000000000000000020000000000000000000000004000000000000000000000000000002000000000000000000000000000000000024f021801cb016800ef0060,8⟩,
  ⟨[19,11],0x51c92cd,0xa0020000000000200400000000000000020020000000000000000000004004000000000000000000000000002000000000000000000000000000000000020801bb015800df0050,9⟩,
  ⟨[19,12],0x418828c,0x140040000000200400000000000008010000000000000000001000000000000000000000000000400000000000000000000000000000001dc019a014200d40050,10⟩,
  ⟨[19,13],0x418828c,0x60280080000600400800000000018010020000000000000001001000000000000000000000000400000000000000000000000000000001dc019a014200d40050,11⟩,
  ⟨[19,14],0x114728d,0x275c00801000000eb0010020000000000000801001000000000000000000007f00000800000000000000000000000000001d1019a014d00df0050,12⟩,
  ⟨[19,15],0x14724b,0x3aa00c00801000750018010020000000001400400000000000000000000000000000000000000000000000000169011c00b90040,13⟩,
  ⟨[19,16],0x9,0x10,14⟩,
  ⟨[19,17],0x9,0x10,15⟩,
  ⟨[19,18],0x9,0x10,16⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,19],0x8,0x10,17⟩,
  ⟨[20,5],0x14724b34f,0x4000000000000000000400000000000000000000000080100000000000000000000000003a60080100000000000000000000000000000000000000000000000000000000000000000000002bd0270020d019401050060,3⟩,
  ⟨[20,6],0x14724b34f,0x8000000000000000000400000000000000000000000080100000000000000000000000000040080080000000000000000000000000007480000000000000000000000000000000000000002bd0270020d019401050060,4⟩,
  ⟨[20,7],0x10620a30e,0x40000000000000000000000000010010000000000000000000000000000e88000000000000000000000000000000000000286024401ec017e00fa0060,5⟩,
  ⟨[20,8],0x10620a30e,0x40000000000000000000000000010020000000000000000000000000000000020000000000000000000000000000000000286024401ec017e00fa0060,6⟩,
  ⟨[20,9],0x51c92cd,0x4000000000000000000000000000000004000000000000000000000000000000020801bb015800df0050,7⟩,
  ⟨[20,10],0x51c92cd,0x100000000000002000000000000000000200000000000000000000000040000000000000000000000000001d0000000000000000000000000000000000020801bb015800df0050,8⟩,
  ⟨[20,11],0x418828c,0x20000000000200000000000000008000000000000000000000800000000000000000000000000000000000000000000000000000000001dc019a014200d40050,9⟩,
  ⟨[20,12],0xa,0x10,10⟩,
  ⟨[20,13],0xa,0x10,11⟩,
  ⟨[20,14],0x9,0x10,12⟩,
  ⟨[20,15],0x9,0x10,13⟩,
  ⟨[20,16],0x9,0x10,14⟩,
  ⟨[20,17],0x9,0x10,15⟩,
  ⟨[20,18],0x8,0x10,16⟩,
  ⟨[20,19],0x8,0x10,17⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,20],0x8,0x10,18⟩,
  ⟨[21,5],0x14724b34f,0x40000000000000000004000000000000000000000073c01000000000000000000000000039c008010000000000000000000000000000000e680200000000000000000000000000000000002bd0270020d019401050060,3⟩,
  ⟨[21,6],0x10620a30e,0x40000000000000000000000000010020000000000000000000000000000000020000000000000000000000000000000000286024401ec017e00fa0060,4⟩,
  ⟨[21,7],0x51c92cd,0x4000000000000000000000000000000000000000000000000000000000000000020801bb015800df0050,5⟩,
  ⟨[21,8],0xb,0x10,6⟩,
  ⟨[21,9],0xb,0x10,7⟩,
  ⟨[21,10],0xa,0x10,8⟩,
  ⟨[21,11],0xa,0x10,9⟩,
  ⟨[21,12],0xa,0x10,10⟩,
  ⟨[21,13],0x9,0x10,11⟩,
  ⟨[21,14],0x9,0x10,12⟩,
  ⟨[21,15],0x9,0x10,13⟩,
  ⟨[21,16],0x9,0x10,14⟩,
  ⟨[21,17],0x8,0x10,15⟩,
  ⟨[21,18],0x8,0x10,16⟩,
  ⟨[21,19],0x8,0x10,17⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,20],0x7,0x10,18⟩,
  ⟨[21,21],0x7,0x10,19⟩,
  ⟨[22,5],0xc,0x10,3⟩,
  ⟨[22,6],0xb,0x10,4⟩,
  ⟨[22,7],0xb,0x10,5⟩,
  ⟨[22,8],0xb,0x10,6⟩,
  ⟨[22,9],0xa,0x10,7⟩,
  ⟨[22,10],0xa,0x10,8⟩,
  ⟨[22,11],0xa,0x10,9⟩,
  ⟨[22,12],0x9,0x10,10⟩,
  ⟨[22,13],0x9,0x10,11⟩,
  ⟨[22,14],0x9,0x10,12⟩,
  ⟨[22,15],0x9,0x10,13⟩,
  ⟨[22,16],0x8,0x10,14⟩,
  ⟨[22,17],0x8,0x10,15⟩,
  ⟨[22,18],0x8,0x10,16⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,19],0x7,0x10,17⟩,
  ⟨[22,20],0x7,0x10,18⟩,
  ⟨[22,21],0x7,0x10,19⟩,
  ⟨[22,22],0x7,0x10,20⟩,
  ⟨[23,4],0xc,0x10,2⟩,
  ⟨[23,5],0xb,0x10,3⟩,
  ⟨[23,6],0xb,0x10,4⟩,
  ⟨[23,7],0xb,0x10,5⟩,
  ⟨[23,8],0xa,0x10,6⟩,
  ⟨[23,9],0xa,0x10,7⟩,
  ⟨[23,10],0xa,0x10,8⟩,
  ⟨[23,11],0x9,0x10,9⟩,
  ⟨[23,12],0x9,0x10,10⟩,
  ⟨[23,13],0x9,0x10,11⟩,
  ⟨[23,14],0x9,0x10,12⟩,
  ⟨[23,15],0x8,0x10,13⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,16],0x8,0x10,14⟩,
  ⟨[23,17],0x8,0x10,15⟩,
  ⟨[23,18],0x7,0x10,16⟩,
  ⟨[23,19],0x7,0x10,17⟩,
  ⟨[23,20],0x7,0x10,18⟩,
  ⟨[23,21],0x7,0x10,19⟩,
  ⟨[23,22],0x6,0x10,20⟩,
  ⟨[24,4],0xb,0x10,2⟩,
  ⟨[24,5],0xb,0x10,3⟩,
  ⟨[24,6],0xb,0x10,4⟩,
  ⟨[24,7],0xa,0x10,5⟩,
  ⟨[24,8],0xa,0x10,6⟩,
  ⟨[24,9],0xa,0x10,7⟩,
  ⟨[24,10],0x9,0x10,8⟩,
  ⟨[24,11],0x9,0x10,9⟩,
  ⟨[24,12],0x9,0x10,10⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,13],0x9,0x10,11⟩,
  ⟨[24,14],0x8,0x10,12⟩,
  ⟨[24,15],0x8,0x10,13⟩,
  ⟨[24,16],0x8,0x10,14⟩,
  ⟨[24,17],0x7,0x10,15⟩,
  ⟨[24,18],0x7,0x10,16⟩,
  ⟨[24,19],0x7,0x10,17⟩,
  ⟨[25,4],0xb,0x10,2⟩,
  ⟨[25,5],0xb,0x10,3⟩,
  ⟨[25,6],0xa,0x10,4⟩,
  ⟨[25,7],0xa,0x10,5⟩,
  ⟨[25,8],0xa,0x10,6⟩,
  ⟨[25,9],0x9,0x10,7⟩,
  ⟨[25,10],0x9,0x10,8⟩,
  ⟨[25,11],0x9,0x10,9⟩,
  ⟨[25,12],0x9,0x10,10⟩]
def gateData13 : Array RowGate := #[
  ⟨[25,13],0x8,0x10,11⟩,
  ⟨[25,14],0x8,0x10,12⟩,
  ⟨[25,15],0x8,0x10,13⟩,
  ⟨[25,16],0x7,0x10,14⟩,
  ⟨[26,4],0xb,0x10,2⟩,
  ⟨[26,5],0xa,0x10,3⟩,
  ⟨[26,6],0xa,0x10,4⟩,
  ⟨[26,7],0xa,0x10,5⟩,
  ⟨[26,8],0x9,0x10,6⟩,
  ⟨[26,9],0x9,0x10,7⟩,
  ⟨[26,10],0x9,0x10,8⟩,
  ⟨[26,11],0x9,0x10,9⟩,
  ⟨[26,12],0x8,0x10,10⟩,
  ⟨[26,13],0x8,0x10,11⟩,
  ⟨[27,4],0xa,0x10,2⟩,
  ⟨[27,5],0xa,0x10,3⟩]
def gateData14 : Array RowGate := #[
  ⟨[27,6],0xa,0x10,4⟩,
  ⟨[27,7],0x9,0x10,5⟩,
  ⟨[27,8],0x9,0x10,6⟩,
  ⟨[27,9],0x9,0x10,7⟩,
  ⟨[27,10],0x9,0x10,8⟩,
  ⟨[28,4],0xa,0x10,2⟩,
  ⟨[28,5],0xa,0x10,3⟩,
  ⟨[28,6],0x9,0x10,4⟩,
  ⟨[28,7],0x9,0x10,5⟩,
  ⟨[29,4],0xa,0x10,2⟩,
  ⟨[10,10,10],0x840000000000000c520b0000000000c520a34f,0x7301801600e01c039cb06009ce503004e09c061c90760641380c018030061c802c0580b00c0180300600c01801c0180300200c00801002004e38010020040080000000001801002000000000000000000038c008000000000000000000000000000000714000000000000000000000000000000000000000547051b0000000000000000000000000000000004fa04c3046b03f200000000000000000000000003d1039a034202d4024501a0,29⟩,
  ⟨[11,10,10],0x430000000000000851ca0000000000c51ca30e,0x1f8038040080c0181c40600c00f81f0600b00b00700e01c0381602c0580600700e01c0380700e70c0180138400c00801002704018010020040000038000c0080100200000000000000df80000000000000000000000000000000000000000000000000000000000000000000004fa04d90000000000000000000000000000000004c3048c043f03d100000000000000000000000003b00379032c02be023a01a0,29⟩,
  ⟨[11,11,9],0x440000000000000851ca0000000010c520a30f,0x1f80a0070080101803037c0c01801f03e0b01380c00e01c0380737a0580600c00e01c0380700e01cde1bb00600401803002004009ba00600c008010020000000101400400800000000000000000040000000000000000000000000000006e400000000000000000000000000000000000000052604fa0000000000000000000000000000000004e404ad046003f20000000000000000000003e703c6038f033702c9024501a0,30⟩,
  ⟨[11,11,10],0x30000000000000841ca0000000000841c92ce,0x1b800e010db9b636a6d0180303660c01380c00e01c039b202c0580b00c00e01c0380700e00c019b100600c009b000600c01801002004d780a00200400000000000000010000000000000000000000000000d7000000000000000000000000000000000000049200000000000000000000000000000000047c045004030395000000000000000000000000037f0353030602a3022a0190,31⟩,
  ⟨[11,11,11],0x20000000000000431890000000000841892ce,0x58039ad3586ac181aa06009c0600700e6a40b0160180300380700e01cd400334e00c0180334c00c01803002004d280301400400800000000000010020000000000000000000000000d2000000000000000000000000000000000000045b000000000000000000000000000000000450042f03ed038a00000000000000000000000003740348030602a3022a0190,32⟩,
  ⟨[12,10,10],0x30000000000000441890000000000841892ce,0x1a3008018109a204207c0d02105401c038070080500a01400e01c038040080100180300600400801006004008010000000180100200400000000000000020020000000000000000000000000d0802000000000000000000000000000000000046600000000000000000000000000000000045b042f03ed038a00000000000000000000000003740348030602a3022a0190,29⟩]
def gateData15 : Array RowGate := #[
  ⟨[12,11,9],0x30000000000000441890000000000841892ce,0x4008018109a004207c0d02a03e01c0380700867c0a00700e01c038040080100180300600400801006004008010000000500100200000000000000000010000000000000000000000000000cf000000000000000000000000000000000000046600000000000000000000000000000000045b042f03ed038a00000000000000000000000003740348030602a3022a0190,30⟩,
  ⟨[12,11,10],0x20000000000000431890000000000431892cd,0x80103e99d338084cd82103e01c038073340500a00700e01c0380400800c0180300600c01803002004009990060040080000000000000330008000000000000000000000000197000000000000000000000000000000000043a00000000000000000000000000000000042f040e03cc0369000000000000000000000000035e033d02fb0298021f0190,31⟩,
  ⟨[12,11,11],0x100000000000000214800000000004314828d,0x81f03d99605807c038070f40500380700e01c0380400600c0180300600c0180100200c018010020000000000002800800000000000000000000000000000000000000000000000000000000003ed00000000000000000000000000000000000003d703a00348000000000000000000000000033d031c02e5028d021f0190,32⟩,
  ⟨[12,12,8],0x30000000000000841890000000000c520a30d,0x100200632a084ca02103e0681081f00e01c038043260500380700e01c0200400800c0180300600c00801002648018030020040080000064400801002000000000000000000300200000000000000000000000000000000000000000000000000000000000000004a80000000000000000000000000000000004920466042403c100000000000000000000000003a00369031102a3021f0190,33⟩,
  ⟨[12,12,9],0x20000000000000431880000000000841c92ce,0x100207d3200840f98f04207c0380700e6380380700e01c0380400800c0180300600c0198d00600c00801002000c60010020040000000000000003002000000000000000000000000000002000000000000000000000000000000000045b000000000000000000000000000000000450042f03ed0395000000000000000000000000037f0353030602a3022a0190,34⟩,
  ⟨[12,12,10],0x100000000000000214800000000004314828d,0x81f03d98b05807c038070f40500380700e01c0380400600c0180300600c01801002628018010020000000000002800800000000000000000000000000400000000000000000000000000000003ed00000000000000000000000000000000000003d703a00348000000000000000000000000033d031c02e5028d021f0190,35⟩,
  ⟨[12,12,11],0x110700000000000210728d,0x3120c01601f00e0580b00700e01c0380700600c0180300600c018030020040000000000c05001000000000000000000006700000000000000000000000000000000002f502c9027c00000000000000000000000000000266023a01ed017f00f0,36⟩,
  ⟨[12,12,12],0xc600000000000010724c,0x18806007c0b01600e01c0380730e00c0180330c6140180a0020000000300400400000000000000000ce0000000000000000000000000000000282024000000000000000000000000000000000021401c7016400e0,37⟩,
  ⟨[13,10,10],0x100000000000000318900000000004418828d,0x50f20740d1840540680200400860c088110080100200400801801982006004009810060040080100000c05001002000000000000040000100000000000000000000780000000000000000000000000000000000424000000000000000000000000000000000000040303c1035e0000000000000000000000000353032702e5028d021f0190,29⟩,
  ⟨[13,11,9],0x20000000000000031880000000000841c92cc,0xc0143c81d0340a80a01a00801002180022010020040080100307400600c018010025fc01803002004008002fc0280080100000000000000004000000000000000000000000000000000000000000000000000000000000043a000000000000000000000000000000000000041903d7037f0000000000000000000000000369033d02f0028d02140190,30⟩,
  ⟨[13,11,10],0x100000000000000214800000000004314728d,0x18be8210420a80d0040080500a0040080100200400800cbe00300600c018030020040500a0020000000000000800000002000000000000000017b00000000000000000000000000000000003e200000000000000000000000000000000000003cc0395033d0000000000000000000000000332031102da028d021f0190,31⟩,
  ⟨[13,11,11],0x214700000000000314728d,0xee1d8bd0210540680201400e01002004008010398030065e4018030060040180a00200400000000028008000000000000000000000078000000000000000000000000000000000031602df029200000000000000000000000000000271023a01ed017f00f0,32⟩,
  ⟨[13,12,8],0x20000000000000441880000000000851c92cc,0x18028752f05dc0e81a2ec0a802004008010ba80400801002004008018018032e800c018010025cc018030020040080000200c0080100000000000000004000000000000000000000000000000000000000000000000000000000000045b000000000000000000000000000000000450042403e2038a0000000000000000000000000374033d02f0028d02140190,33⟩,
  ⟨[13,12,9],0x100000000000000314800000000004314728d,0xc5c8108210420a8020040085c4038040080100200400800c0180300600c0180a002004050010020000000000000400000000000000000000000017000000000000000000000000000000000003ed00000000000000000000000000000000000003cc0395033d0000000000000000000000000332031102da028d021f0190,34⟩,
  ⟨[13,12,10],0x210700000000000314728c,0x3b8760420a80200402801c020040080100216f00600cb700300600c0096d014004008000000000500100000000000000000000002d8000000000000000000000000000000030002d4028700000000000000000000000000000266022f01e2017400f0,35⟩,
  ⟨[13,12,11],0x10600000000000210728c,0x16b0420a80201400e0100200400800c0180300600c01803006028008010000000180a002000000000000000000000400000000000000000000000000000002a302610000000000000000000000000000024b021f01d2016400e0,36⟩]
def gateData16 : Array RowGate := #[
  ⟨[13,12,12],0xc500000000000010624c,0x5a8b482102801c020040081b4018030065a0018030140040000301400400000000000000002ce008000000000000000000000000000026c023500000000000000000000000000000000020901c7016400e0,37⟩,
  ⟨[13,13,7],0x431890000000000841c92cc,0xea5980e81a2ca5900d004008010b1807008010020040080100307400600c0180100258801803002004008002c200c008010000000000000000400000000000000000000000000000000000000000000000000000000000003b50394035202ef00000000000000000000000002d902ad026001fd01840100,38⟩,
  ⟨[13,13,8],0x10000000000000031480000000000841892cc,0x62c0084108210340100200402801c02004008010020042be00caf00300600401803006004008012ba00400801002000000000005700080000000000000000000000000000000000000000000000000000000000424000000000000000000000000000000000000040303cc0374000000000000000000000000035e033202f0028d02140190,39⟩,
  ⟨[13,13,9],0x210700000000000314728d,0x56c108210540100201400e010020040080103980300600c018030140040180a0020040000000000400800000000000000000000015a000000000000000000000000000000000030b02df029200000000000000000000000000000271023a01ed017f00f0,40⟩,
  ⟨[13,13,10],0x210620b,0xc0180300600c01803014028008000000040000000000000000000000000000000000000000000000000018f0163012100c90050,41⟩,
  ⟨[13,13,11],0xc600000000000210624c,0xac8210345600a0070080100206600655c0180300600c0180a0020040000301400400000000000000002ac008000000000000000000000000000028d024b00000000000000000000000000000235020901c7016400e0,42⟩,
  ⟨[13,13,12],0x850000000000000c520b,0xaa9542a601c03804008548018032a200c0180100200c0500100000000000000540010000000000000000000000000024002090000000000000000000000000000000001e801b1015900e0,43⟩,
  ⟨[13,13,13],0x440000000000000c520a,0x53ca700700e010a694c296528a494800600ca380301400400000000000010020000000000000000000000022a01fe0000000000000000000000000000000001dd01a6014e00e0,44⟩,
  ⟨[14,10,10],0x100000000000000314800000000004314728d,0xa1c80e81d03a0680200600c044088040080180300600c00c0180300200c00801002000050010020000000000000800801000000000000000000014600400000000000000000000000000000003ed00000000000000000000000000000000000003cc0395033d0000000000000000000000000332031102da028d021f0190,29⟩,
  ⟨[14,11,9],0x20000000000000031480000000000431892cd,0x1200a1c80e81d0520680200600c514088040080180300600c00c0180300200c01801002004001440140040080000000000000286028008000000000000000000000000000000000000000000000000000000000041900000000000000000000000000000000000003f803c10369000000000000000000000000035e033d02fb0298021f0190,30⟩,
  ⟨[14,11,10],0x210624c,0x300600c018030020280080000000000002002004000000000000000000000800000000000000000000000000001a50179013700d40050,31⟩,
  ⟨[14,11,11],0x210620b,0xc0180300600c01803002004000000000080080000000000000000000000000000000000000000000000018f0163012100c90050,32⟩,
  ⟨[14,12,8],0x10000000000000031480000000000841892cc,0x52840740e81d008010030062820100200400c0180300600600c01803006004018030020040080028000c008010000000000000000c0080000000000000000000000000000000000000000000000000000000000424000000000000000000000000000000000000040303cc0374000000000000000000000000035e033202f0028d02140190,33⟩,
  ⟨[14,12,9],0x114700000000004314728d,0x3a4fc0e8040080189f0040080100300600c00c0180300600c01803014004018010020000000000000c00800000000000000000000013d000000000000000000000000000000000032102ea029d00000000000000000000000002920271023a01ed017f00f0,34⟩,
  ⟨[14,12,10],0x210620b,0xc0180300600c01803002004000000000080080000000000000000000000000000000000000000000000018f0163012100c90050,35⟩,
  ⟨[14,12,11],0x10620b,0x13c00600c018030060040080000002800800000000000000000000000000000000000000000000000153011100b90040,36⟩]
def gateData17 : Array RowGate := #[
  ⟨[14,12,12],0xc520b,0x4ec0180327400c0500100000c01001000000000000004e40000000000000000000000000000148011100b90040,37⟩,
  ⟨[14,13,7],0x31480000000000431892cd,0x4e00e81d26e0680200600c044020040080180300600c00c0180300200c0180100200400136006004008000000000000026a0040000000000000000000000000000000000000000000000000000000000000358032102c900000000000000000000000002be029d025b01f8017f00f0,38⟩,
  ⟨[14,13,8],0x114700000000004314728d,0x3a4d00d004008018088040080100300600c00c0180300600c018010020040080100200000000000028008000000000000000000000000000000000000000000000000000000000032102ea029d00000000000000000000000002920271023a01ed017f00f0,39⟩,
  ⟨[14,13,9],0x210620b,0xc0180300600c00803002004000000000040000000000000000000000000000000000000000000000000018f0163012100c90050,40⟩,
  ⟨[14,13,10],0x10620b,0x13300600c018030060280080000002800800000000000000000000000000000000000000000000000153011100b90040,41⟩,
  ⟨[14,13,11],0xc520b,0x4c8018030060280080100000c01001000000000000004c40000000000000000000000000000148011100b90040,42⟩,
  ⟨[14,13,12],0x440000000000000451ca,0x2600500200400800c9792e0060040080a00400400000000000968000000000000000000000000020901dd0000000000000000000000000000000001d2019b014e00e0,43⟩,
  ⟨[14,13,13],0x441ca,0x9612b25400c0180301400800800000000010020000000000000000000000012700fb00ae0040,44⟩,
  ⟨[14,14,7],0x110700000000004314728d,0x749481a008018088040080100300600c00c0180300600c018010020040180100200000000000028008000000000000000000000000000000000000000000000000000000000031602ea029d00000000000000000000000002920271023a01ed017f00f0,45⟩,
  ⟨[14,14,8],0x314724b,0xc0180300600c0180100200c0080100000000000000004000000000000000000000000000000000000000000000000001b00179012c00c90050,46⟩,
  ⟨[14,14,9],0x210620a,0x9400300600c0180100600c00801000000000010000000000000000000000000000000000000000000001840158011600be0050,47⟩,
  ⟨[14,14,10],0xc520b,0x49c018030060280080100000401001000000000000004980000000000000000000000000000148011100b90040,48⟩,
  ⟨[14,14,11],0x440000000000000c624a,0x210280100200424a4900192324400c050010004849000100400000000000000000000000000000000000000000024002140000000000000000000000000000000001f301b1014e00e0,49⟩,
  ⟨[14,14,12],0x441ca,0x191f00600c0080300200000000000000010000000000000000000000000012700fb00ae0040,50⟩,
  ⟨[14,14,13],0x4189,0x4788e91c00600c0500000000000002000000000000000000000000d500930030,51⟩,
  ⟨[14,14,14],0x4189,0x46c8d11923000c0500200000000002004000000000000000000000d500930030,52⟩]
def gateData18 : Array RowGate := #[
  ⟨[15,10,10],0x314724b,0x45c0180122c00c008010020280500100000000000002004000000000000000000000000000000000000000000000000001b00179012c00c90050,29⟩,
  ⟨[15,11,9],0x314724b,0xc0180100600c008010020040080000000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,30⟩,
  ⟨[15,11,10],0x210620b,0x4540191400600c0080a00200000000000004008000000000000000044c000000000000000000000000000018f0163012100c90050,31⟩,
  ⟨[15,11,11],0x210620a,0x180300600c0180300600400800000000010010000000000000000000000000000000000000000000001840158011600be0050,32⟩,
  ⟨[15,12,8],0x314724b,0xc0180100600c008010020040080000000000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,33⟩,
  ⟨[15,12,9],0x314724b,0x4488880322000c0180a00243c0080100000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,34⟩,
  ⟨[15,12,10],0x210620a,0x180300600c0180300600400800000000010010000000000000000000000000000000000000000000001840158011600be0050,35⟩,
  ⟨[15,12,11],0x10620a,0x21c00c0180300600c0080100000005001000000000000000000100000000000000000000000000148010600ae0040,36⟩,
  ⟨[15,12,12],0xc51c9,0x21a00c0190c00600c0080001400400000000000000020000000000000000000000012700f000a30040,37⟩,
  ⟨[15,13,7],0x314724b,0xc0180100600c008010020040080000000000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,38⟩,
  ⟨[15,13,8],0x314724b,0x1c40180321600c018010020040080100000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,39⟩,
  ⟨[15,13,9],0x210620a,0x180300600c0180100600400800000000008000000000000000000000000000000000000000000000001840158011600be0050,40⟩,
  ⟨[15,13,10],0xc51ca,0x300600c0180a0020000000100000000000000000010000000000000000000000000013200fb00ae0040,41⟩,
  ⟨[15,13,11],0xc51c9,0x21400c018030060040080001400400000000000000020000000000000000000000012700f000a30040,42⟩,
  ⟨[15,13,12],0x441ca,0x19090060040080301400400000000000840020040000000000000000000012700fb00ae0040,43⟩,
  ⟨[15,13,13],0x4189,0x41c8310500600c0100100000000002004000000000000000000000d500930030,44⟩]
def gateData19 : Array RowGate := #[
  ⟨[15,14,7],0x314724b,0x1c40180320800c0180100240c0080100000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,45⟩,
  ⟨[15,14,8],0x210620a,0x180300600c0180100200400000000000008000000000000000000000000000000000000000000000001840158011600be0050,46⟩,
  ⟨[15,14,9],0x10620a,0x600c0180300600c0080100000000801000000000000000000000000000000000000000000000148010600ae0040,47⟩,
  ⟨[15,14,10],0xc51c9,0x20400c018030060040080000400400000000000000000000000000000000000000012700f000a30040,48⟩,
  ⟨[15,14,11],0xc51c9,0x202400018ff00600c0080000602800000000000000020000000000000000000000012700f000a30040,49⟩,
  ⟨[15,14,12],0x4189,0x3f87e80300200c0080000000000000004000000000000000000000d500930030,50⟩,
  ⟨[15,14,13],0x4189,0x3f07d8fa1f23e00500100000000002000000000000000000000000d500930030,51⟩,
  ⟨[15,14,14],0x2148,0x3dc7b00a00400400000004000000000000000000000bf00880030,52⟩,
  ⟨[15,15,7],0x210620a,0x180300600c0180100600400800000000000000000000000000000000000000000000000000000000001840158011600be0050,53⟩,
  ⟨[15,15,8],0x10620a,0x600c0180300600c0080100000000801000000000000000000000000000000000000000000000148010600ae0040,54⟩,
  ⟨[15,15,9],0xc51c9,0x600c018030060040000000200000000000000000000000000000000000000000012700f000a30040,55⟩,
  ⟨[15,15,10],0x441ca,0x18030060040000a00200000000000000000020000000000000000000000012700fb00ae0040,56⟩,
  ⟨[15,15,11],0x4189,0x3d47a0030020080080000000000000004000000000000000000000d500930030,57⟩,
  ⟨[15,15,12],0x4189,0x3cc790f100602801001000000000f0000000000000000000000000d500930030,58⟩,
  ⟨[15,15,13],0x2148,0x3bc7700a00400000000004000000000000000000000bf00880030,59⟩,
  ⟨[15,15,14],0x2148,0x3b47600301400800000004008000000000000000000bf00880030,60⟩]
def gateData20 : Array RowGate := #[
  ⟨[15,15,15],0x2148,0x3ac750e900602800800004008000000000000000000bf00880030,61⟩,
  ⟨[16,10,10],0x10620b,0x30020040080a0020000000000000800800000000000000000000000000000000000000000000000153011100b90040,29⟩,
  ⟨[16,11,9],0x314724b,0xc0180100600c008010020280080100000000000014004000000000000000000000000000000000000000000000000001b00179012c00c90050,30⟩,
  ⟨[16,11,10],0x10620a,0x1d000c018010060040080000000001002000000000000000000000000000000000000000000000148010600ae0040,31⟩,
  ⟨[16,11,11],0x10620a,0x1ce1c0018030060280080100000001002000000000000000000000000000000000000000000000148010600ae0040,32⟩,
  ⟨[16,12,8],0x314724b,0xc0180100600c0080100200c0080100000000000000004000000000000000000000000000000000000000000000000001b00179012c00c90050,33⟩,
  ⟨[16,12,9],0x10620a,0x600c050010060040080000000000000000000000000000000000000000000000000000000000148010600ae0040,34⟩,
  ⟨[16,12,10],0x10620a,0x1cc1c0018031ca0280080100000001002000000000000000000000000000000000000000000000148010600ae0040,35⟩,
  ⟨[16,12,11],0xc51c9,0x1c838c710030140040080000200000000000000000000000000000000000000000012700f000a30040,36⟩,
  ⟨[16,12,12],0x441ca,0x18030060040080a00200000000000000010020000000000000000000000012700fb00ae0040,37⟩,
  ⟨[16,13,7],0x314724b,0xc0180100600c0080100200c0080100000000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,38⟩,
  ⟨[16,13,8],0x10620a,0x600c008010060040000000000000000000000000000000000000000000000000000000000000148010600ae0040,39⟩,
  ⟨[16,13,9],0x10620a,0x1c200c018010060280080100000000800000000000000000000000000000000000000000000000148010600ae0040,40⟩,
  ⟨[16,13,10],0xc51c9,0x1c037c018030140040080000200000000000000000000000000000000000000000012700f000a30040,41⟩,
  ⟨[16,13,11],0xc51c9,0x1bc00c018030060280080001400400000000000000020000000000000000000000012700f000a30040,42⟩,
  ⟨[16,13,12],0x4189,0x374018030020280080000000000002004000000000000000000000d500930030,43⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,13,13],0x4188,0x6e0db1b400c0180a00200000000004000000000000000000000ca00880030,44⟩,
  ⟨[16,14,7],0x10620a,0x600c008010060040080000000000000000000000000000000000000000000000000000000000148010600ae0040,45⟩,
  ⟨[16,14,8],0x10620a,0x1b200c018010060280080000000000800000000000000000000000000000000000000000000000148010600ae0040,46⟩,
  ⟨[16,14,9],0xc51c9,0x1b000c018030140040000000200000000000000000000000000000000000000000012700f000a30040,47⟩,
  ⟨[16,14,10],0x441ca,0x18030140040000200200000000000000010000000000000000000000000012700fb00ae0040,48⟩,
  ⟨[16,14,11],0x4189,0xc0180a0020280000000000000002000000000000000000000000d500930030,49⟩,
  ⟨[16,14,12],0x4188,0x6b8d600600c0180100000000000004000000000000000000000ca00880030,50⟩,
  ⟨[16,14,13],0x4188,0x6a8d41a63486880300200000000004000000000000000000000ca00880030,51⟩,
  ⟨[16,14,14],0x7,0x800000000000000000010,52⟩,
  ⟨[16,15,7],0x10620a,0x1a000c0180119e00c0080100000000000000000000000000000000000000000000000000000000148010600ae0040,53⟩,
  ⟨[16,15,8],0xc51c9,0x19c00c018030140040000000200000000000000000000000000000000000000000012700f000a30040,54⟩,
  ⟨[16,15,9],0xc51c9,0x600c018030060280080000200000000000000000000000000000000000000000012700f000a30040,55⟩,
  ⟨[16,15,10],0x4189,0xc0180a0020040000000000000002000000000000000000000000d500930030,56⟩,
  ⟨[16,15,11],0x4188,0x668cc00600c0500100000000000004000000000000000000000ca00880030,57⟩,
  ⟨[16,15,12],0x2148,0x32c0180a00200000000004000000000000000000000bf00880030,58⟩,
  ⟨[16,15,13],0x7,0x800000000000000000010,59⟩]
def gateData22 : Array RowGate := #[
  ⟨[16,15,14],0x6,0x10,60⟩,
  ⟨[16,15,15],0x6,0x1000000000000000010,61⟩,
  ⟨[16,16,6],0x10620a,0x19400c0180119200c0080100000000800000000000000000000000000000000000000000000000148010600ae0040,62⟩,
  ⟨[16,16,7],0xc51c9,0x19000c018c70060040080000000000000000000000000000000000000000000000012700f000a30040,63⟩,
  ⟨[16,16,8],0xc51c9,0x18c00c018030060280080000200000000000000000000000000000000000000000012700f000a30040,64⟩,
  ⟨[16,16,9],0x4189,0xc0180a0020040000000000000000000000000000000000000000d500930030,65⟩,
  ⟨[16,16,10],0x4188,0x628030060040500100000000000000000000000000000000000ca00880030,66⟩,
  ⟨[16,16,11],0x4188,0x620c318400c0180a00000000000004000000000000000000000ca00880030,67⟩,
  ⟨[16,16,12],0x7,0x10,68⟩,
  ⟨[16,16,13],0x6,0x10,69⟩,
  ⟨[16,16,14],0x6,0x1000000000000000010,70⟩,
  ⟨[16,16,15],0x6,0x10,71⟩,
  ⟨[16,16,16],0x6,0x1000000000000000010,72⟩,
  ⟨[17,10,10],0x10620a,0x18200c008010140040000000000001001000000000000000000000000000000000000000000000148010600ae0040,29⟩,
  ⟨[17,11,9],0x10620a,0x600c008010020040000000000000800000000000000000000000000000000000000000000000148010600ae0040,30⟩,
  ⟨[17,11,10],0x451ca,0xc008010000000000200000000000000000010000000000000000000000000013200fb00ae0040,31⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,11,11],0xc51c9,0xde00c018030020040000000400000000000000000020000000000000000000000012700f000a30040,32⟩,
  ⟨[17,12,8],0x10620a,0x600c008010020040000000000000800000000000000000000000000000000000000000000000148010600ae0040,33⟩,
  ⟨[17,12,9],0x10620a,0x600c018010060040080000000000800000000000000000000000000000000000000000000000148010600ae0040,34⟩,
  ⟨[17,12,10],0xc51c9,0xde00c018030020040000000400000000000000000020000000000000000000000012700f000a30040,35⟩,
  ⟨[17,12,11],0xc51c9,0x1802fc5f0030060040080001400400000000000000020000000000000000000000012700f000a30040,36⟩,
  ⟨[17,12,12],0x7,0x10,37⟩,
  ⟨[17,13,7],0x10620a,0x600c008010020040000000000000000000000000000000000000000000000000000000000000148010600ae0040,38⟩,
  ⟨[17,13,8],0x10620a,0x600c018010060040000000000000800000000000000000000000000000000000000000000000148010600ae0040,39⟩,
  ⟨[17,13,9],0xc51c9,0x600c018030020040000000200000000000000000000000000000000000000000012700f000a30040,40⟩,
  ⟨[17,13,10],0x441ca,0x18030020040000a002000000000000005e8020000000000000000000000012700fb00ae0040,41⟩,
  ⟨[17,13,11],0x7,0x10,42⟩,
  ⟨[17,13,12],0x7,0x10,43⟩,
  ⟨[17,13,13],0x7,0x10,44⟩,
  ⟨[17,14,7],0x10620a,0x600c018010060040080000000000800000000000000000000000000000000000000000000000148010600ae0040,45⟩,
  ⟨[17,14,8],0xc51c9,0x600c018030020000000000200000000000000000000000000000000000000000012700f000a30040,46⟩,
  ⟨[17,14,9],0xc51c9,0x17800c018030060040000001400000000000000000000000000000000000000000012700f000a30040,47⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,14,10],0x7,0x10,48⟩,
  ⟨[17,14,11],0x7,0x10,49⟩,
  ⟨[17,14,12],0x7,0x10,50⟩,
  ⟨[17,14,13],0x7,0x10,51⟩,
  ⟨[17,14,14],0x6,0x10,52⟩,
  ⟨[17,15,7],0xc51c9,0x600c018030020040000000000000000000000000000000000000000000000000012700f000a30040,53⟩,
  ⟨[17,15,8],0xc51c9,0x17600c018030060040000001400000000000000000000000000000000000000000012700f000a30040,54⟩,
  ⟨[17,15,9],0x7,0x10,55⟩,
  ⟨[17,15,10],0x7,0x10,56⟩,
  ⟨[17,15,11],0x7,0x10,57⟩,
  ⟨[17,15,12],0x7,0x10,58⟩,
  ⟨[17,15,13],0x6,0x10,59⟩,
  ⟨[17,15,14],0x6,0x10,60⟩,
  ⟨[17,15,15],0x6,0x1000000000000000010,61⟩,
  ⟨[17,16,6],0xc51c9,0x600c018030020040000000200000000000000000000000000000000000000000012700f000a30040,62⟩,
  ⟨[17,16,7],0xc51c9,0x17400c018b90060040080000200000000000000000000000000000000000000000012700f000a30040,63⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,16,8],0x7,0x10,64⟩,
  ⟨[17,16,9],0x7,0x10,65⟩,
  ⟨[17,16,10],0x7,0x10,66⟩,
  ⟨[17,16,11],0x7,0x10,67⟩,
  ⟨[17,16,12],0x6,0x10,68⟩,
  ⟨[17,16,13],0x6,0x10,69⟩,
  ⟨[17,16,14],0x6,0x1000000000000000010,70⟩,
  ⟨[17,16,15],0x6,0x1000000000000000010,71⟩,
  ⟨[17,16,16],0x5,0x2000000000000010,72⟩,
  ⟨[17,17,6],0xc51c9,0x1702dc018b616a00c0080100200000000000000000000000000000000000000000012700f000a30040,73⟩,
  ⟨[17,17,7],0x7,0x10,74⟩,
  ⟨[17,17,8],0x7,0x10,75⟩,
  ⟨[17,17,9],0x7,0x10,76⟩,
  ⟨[17,17,10],0x7,0x10,77⟩,
  ⟨[17,17,11],0x6,0x10,78⟩,
  ⟨[17,17,12],0x6,0x10,79⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,17,13],0x6,0x1000000000000000010,80⟩,
  ⟨[17,17,14],0x6,0x1000000000000000010,81⟩,
  ⟨[17,17,15],0x5,0x2000000000000010,82⟩,
  ⟨[17,17,16],0x5,0x10,83⟩,
  ⟨[17,17,17],0x5,0x2000000000000010,84⟩,
  ⟨[18,10,10],0x8,0x10,29⟩,
  ⟨[18,11,9],0x8,0x10,30⟩,
  ⟨[18,11,10],0x8,0x10,31⟩,
  ⟨[18,11,11],0x8,0x10,32⟩,
  ⟨[18,12,8],0x8,0x10,33⟩,
  ⟨[18,12,9],0x8,0x10,34⟩,
  ⟨[18,12,10],0x8,0x10,35⟩,
  ⟨[18,12,11],0x7,0x10,36⟩,
  ⟨[18,12,12],0x7,0x10,37⟩,
  ⟨[18,13,7],0x8,0x10,38⟩,
  ⟨[18,13,8],0x8,0x10,39⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,13,9],0x8,0x10,40⟩,
  ⟨[18,13,10],0x7,0x10,41⟩,
  ⟨[18,13,11],0x7,0x10,42⟩,
  ⟨[18,13,12],0x7,0x10,43⟩,
  ⟨[18,13,13],0x7,0x800000000000000000010,44⟩,
  ⟨[18,14,7],0x8,0x10,45⟩,
  ⟨[18,14,8],0x8,0x10,46⟩,
  ⟨[18,14,9],0x7,0x10,47⟩,
  ⟨[18,14,10],0x7,0x10,48⟩,
  ⟨[18,14,11],0x7,0x10,49⟩,
  ⟨[18,14,12],0x7,0x10,50⟩,
  ⟨[18,14,13],0x6,0x10,51⟩,
  ⟨[18,14,14],0x6,0x10,52⟩,
  ⟨[18,15,7],0x8,0x10,53⟩,
  ⟨[18,15,8],0x7,0x10,54⟩,
  ⟨[18,15,9],0x7,0x10,55⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,15,10],0x7,0x10,56⟩,
  ⟨[18,15,11],0x7,0x10,57⟩,
  ⟨[18,15,12],0x6,0x10,58⟩,
  ⟨[18,15,13],0x6,0x10,59⟩,
  ⟨[18,15,14],0x6,0x10,60⟩,
  ⟨[18,15,15],0x6,0x1000000000000000010,61⟩,
  ⟨[18,16,6],0x8,0x10,62⟩,
  ⟨[18,16,7],0x7,0x10,63⟩,
  ⟨[18,16,8],0x7,0x10,64⟩,
  ⟨[18,16,9],0x7,0x10,65⟩,
  ⟨[18,16,10],0x7,0x10,66⟩,
  ⟨[18,16,11],0x6,0x10,67⟩,
  ⟨[18,16,12],0x6,0x10,68⟩,
  ⟨[18,16,13],0x6,0x10,69⟩,
  ⟨[18,16,14],0x6,0x1000000000000000010,70⟩,
  ⟨[18,16,15],0x5,0x10,71⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,16,16],0x5,0x2000000000000010,72⟩,
  ⟨[18,17,6],0x7,0x10,73⟩,
  ⟨[18,17,7],0x7,0x10,74⟩,
  ⟨[18,17,8],0x7,0x10,75⟩,
  ⟨[18,17,9],0x7,0x10,76⟩,
  ⟨[18,17,10],0x6,0x10,77⟩,
  ⟨[18,17,11],0x6,0x10,78⟩,
  ⟨[18,17,12],0x6,0x10,79⟩,
  ⟨[18,17,13],0x6,0x1000000000000000010,80⟩,
  ⟨[18,17,14],0x5,0x10,81⟩,
  ⟨[18,17,15],0x5,0x2000000000000010,82⟩,
  ⟨[18,17,16],0x5,0x2000000000000010,83⟩,
  ⟨[18,17,17],0x5,0x2000000000000010,84⟩,
  ⟨[18,18,6],0x7,0x10,85⟩,
  ⟨[18,18,7],0x7,0x10,86⟩,
  ⟨[18,18,8],0x7,0x10,87⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,18,9],0x6,0x10,88⟩,
  ⟨[18,18,10],0x6,0x10,89⟩,
  ⟨[18,18,11],0x6,0x10,90⟩,
  ⟨[18,18,12],0x6,0x10,91⟩,
  ⟨[18,18,13],0x5,0x10,92⟩,
  ⟨[18,18,14],0x5,0x10,93⟩,
  ⟨[18,18,15],0x5,0x2000000000000010,94⟩,
  ⟨[18,18,16],0x5,0x2000000000000010,95⟩,
  ⟨[18,18,17],0x4,0x10,96⟩,
  ⟨[18,18,18],0x4,0x4000000000010,97⟩,
  ⟨[19,10,10],0x8,0x10,29⟩,
  ⟨[19,11,9],0x8,0x10,30⟩,
  ⟨[19,11,10],0x8,0x10,31⟩,
  ⟨[19,11,11],0x7,0x10,32⟩,
  ⟨[19,12,8],0x8,0x10,33⟩,
  ⟨[19,12,9],0x8,0x10,34⟩]
def gateData31 : Array RowGate := #[
  ⟨[19,12,10],0x7,0x10,35⟩,
  ⟨[19,12,11],0x7,0x10,36⟩,
  ⟨[19,12,12],0x7,0x10,37⟩,
  ⟨[19,13,7],0x8,0x10,38⟩,
  ⟨[19,13,8],0x8,0x10,39⟩,
  ⟨[19,13,9],0x7,0x10,40⟩,
  ⟨[19,13,10],0x7,0x10,41⟩,
  ⟨[19,13,11],0x7,0x10,42⟩,
  ⟨[19,13,12],0x7,0x10,43⟩,
  ⟨[19,13,13],0x6,0x10,44⟩,
  ⟨[19,14,7],0x8,0x10,45⟩,
  ⟨[19,14,8],0x7,0x10,46⟩,
  ⟨[19,14,9],0x7,0x10,47⟩,
  ⟨[19,14,10],0x7,0x10,48⟩,
  ⟨[19,14,11],0x7,0x10,49⟩,
  ⟨[19,14,12],0x6,0x10,50⟩]
def gateData32 : Array RowGate := #[
  ⟨[19,14,13],0x6,0x10,51⟩,
  ⟨[19,14,14],0x6,0x1000000000000000010,52⟩,
  ⟨[19,15,7],0x7,0x10,53⟩,
  ⟨[19,15,8],0x7,0x10,54⟩,
  ⟨[19,15,9],0x7,0x10,55⟩,
  ⟨[19,15,10],0x7,0x10,56⟩,
  ⟨[19,15,11],0x6,0x10,57⟩,
  ⟨[19,15,12],0x6,0x10,58⟩,
  ⟨[19,15,13],0x6,0x1000000000000000010,59⟩,
  ⟨[19,15,14],0x6,0x10,60⟩,
  ⟨[19,15,15],0x5,0x10,61⟩,
  ⟨[19,16,6],0x7,0x10,62⟩,
  ⟨[19,16,7],0x7,0x10,63⟩,
  ⟨[19,16,8],0x7,0x10,64⟩,
  ⟨[19,16,9],0x7,0x10,65⟩,
  ⟨[19,16,10],0x6,0x10,66⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,16,11],0x6,0x10,67⟩,
  ⟨[19,16,12],0x6,0x10,68⟩,
  ⟨[19,16,13],0x6,0x10,69⟩,
  ⟨[19,16,14],0x5,0x10,70⟩,
  ⟨[19,16,15],0x5,0x10,71⟩,
  ⟨[19,16,16],0x5,0x2000000000000010,72⟩,
  ⟨[19,17,6],0x7,0x10,73⟩,
  ⟨[19,17,7],0x7,0x10,74⟩,
  ⟨[19,17,8],0x7,0x10,75⟩,
  ⟨[19,17,9],0x6,0x10,76⟩,
  ⟨[19,17,10],0x6,0x10,77⟩,
  ⟨[19,17,11],0x6,0x10,78⟩,
  ⟨[19,17,12],0x6,0x10,79⟩,
  ⟨[19,17,13],0x5,0x10,80⟩,
  ⟨[19,17,14],0x5,0x10,81⟩,
  ⟨[19,17,15],0x5,0x2000000000000010,82⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,17,16],0x5,0x2000000000000010,83⟩,
  ⟨[19,17,17],0x4,0x10,84⟩,
  ⟨[19,18,6],0x7,0x10,85⟩,
  ⟨[19,18,7],0x7,0x10,86⟩,
  ⟨[19,18,8],0x6,0x10,87⟩,
  ⟨[19,18,9],0x6,0x10,88⟩,
  ⟨[19,18,10],0x6,0x10,89⟩,
  ⟨[19,18,11],0x6,0x10,90⟩,
  ⟨[19,18,12],0x5,0x10,91⟩,
  ⟨[19,18,13],0x5,0x10,92⟩,
  ⟨[19,18,14],0x5,0x10,93⟩,
  ⟨[19,18,15],0x5,0x2000000000000010,94⟩,
  ⟨[19,18,16],0x4,0x10,95⟩,
  ⟨[19,19,5],0x7,0x10,98⟩,
  ⟨[19,19,6],0x7,0x10,99⟩,
  ⟨[19,19,7],0x6,0x10,100⟩]
def gateData35 : Array RowGate := #[
  ⟨[19,19,8],0x6,0x10,101⟩,
  ⟨[19,19,9],0x6,0x10,102⟩,
  ⟨[19,19,10],0x6,0x10,103⟩,
  ⟨[19,19,11],0x5,0x10,104⟩,
  ⟨[19,19,12],0x5,0x10,105⟩,
  ⟨[19,19,13],0x5,0x10,106⟩,
  ⟨[19,19,14],0x5,0x2000000000000010,107⟩,
  ⟨[19,19,15],0x4,0x10,108⟩,
  ⟨[20,10,10],0x8,0x10,29⟩,
  ⟨[20,11,9],0x8,0x10,30⟩,
  ⟨[20,11,10],0x7,0x10,31⟩,
  ⟨[20,11,11],0x7,0x10,32⟩,
  ⟨[20,12,8],0x8,0x10,33⟩,
  ⟨[20,12,9],0x7,0x10,34⟩,
  ⟨[20,12,10],0x7,0x10,35⟩,
  ⟨[20,12,11],0x7,0x10,36⟩]
def gateData36 : Array RowGate := #[
  ⟨[20,12,12],0x7,0x10,37⟩,
  ⟨[20,13,7],0x8,0x10,38⟩,
  ⟨[20,13,8],0x7,0x10,39⟩,
  ⟨[20,13,9],0x7,0x10,40⟩,
  ⟨[20,13,10],0x7,0x10,41⟩,
  ⟨[20,13,11],0x7,0x10,42⟩,
  ⟨[20,13,12],0x6,0x10,43⟩,
  ⟨[20,13,13],0x6,0x10,44⟩,
  ⟨[20,14,7],0x7,0x10,45⟩,
  ⟨[20,14,8],0x7,0x10,46⟩,
  ⟨[20,14,9],0x7,0x10,47⟩,
  ⟨[20,14,10],0x7,0x10,48⟩,
  ⟨[20,14,11],0x6,0x10,49⟩,
  ⟨[20,14,12],0x6,0x10,50⟩,
  ⟨[20,14,13],0x6,0x10,51⟩,
  ⟨[20,14,14],0x6,0x1000000000000000010,52⟩]
def gateData37 : Array RowGate := #[
  ⟨[20,15,7],0x7,0x10,53⟩,
  ⟨[20,15,8],0x7,0x10,54⟩,
  ⟨[20,15,9],0x7,0x10,55⟩,
  ⟨[20,15,10],0x6,0x10,56⟩,
  ⟨[20,15,11],0x6,0x10,57⟩,
  ⟨[20,15,12],0x6,0x10,58⟩,
  ⟨[20,15,13],0x6,0x1000000000000000010,59⟩,
  ⟨[20,15,14],0x5,0x10,60⟩,
  ⟨[20,15,15],0x5,0x2000000000000010,61⟩,
  ⟨[20,16,6],0x7,0x10,62⟩,
  ⟨[20,16,7],0x7,0x10,63⟩,
  ⟨[20,16,8],0x7,0x10,64⟩,
  ⟨[20,16,9],0x6,0x10,65⟩,
  ⟨[20,16,10],0x6,0x10,66⟩,
  ⟨[20,16,11],0x6,0x10,67⟩,
  ⟨[20,16,12],0x6,0x10,68⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,16,13],0x5,0x10,69⟩,
  ⟨[20,16,14],0x5,0x10,70⟩,
  ⟨[20,16,15],0x5,0x10,71⟩,
  ⟨[20,17,6],0x7,0x10,73⟩,
  ⟨[20,17,7],0x7,0x10,74⟩,
  ⟨[20,17,8],0x6,0x10,75⟩,
  ⟨[20,17,9],0x6,0x10,76⟩,
  ⟨[20,17,10],0x6,0x10,77⟩,
  ⟨[20,17,11],0x6,0x10,78⟩,
  ⟨[20,17,12],0x5,0x10,79⟩,
  ⟨[20,17,13],0x5,0x10,80⟩,
  ⟨[20,17,14],0x5,0x10,81⟩,
  ⟨[20,18,6],0x7,0x10,85⟩,
  ⟨[20,18,7],0x6,0x10,86⟩,
  ⟨[20,18,8],0x6,0x10,87⟩,
  ⟨[20,18,9],0x6,0x10,88⟩]
def gateData39 : Array RowGate := #[
  ⟨[20,18,10],0x6,0x10,89⟩,
  ⟨[20,18,11],0x5,0x10,90⟩,
  ⟨[20,18,12],0x5,0x10,91⟩,
  ⟨[20,18,13],0x5,0x10,92⟩,
  ⟨[20,19,5],0x7,0x10,98⟩,
  ⟨[20,19,6],0x6,0x10,99⟩,
  ⟨[20,19,7],0x6,0x10,100⟩,
  ⟨[20,19,8],0x6,0x10,101⟩,
  ⟨[20,19,9],0x6,0x10,102⟩,
  ⟨[20,19,10],0x5,0x10,103⟩,
  ⟨[20,19,11],0x5,0x10,104⟩,
  ⟨[20,19,12],0x5,0x10,105⟩,
  ⟨[20,20,5],0x6,0x10,113⟩,
  ⟨[20,20,6],0x6,0x10,114⟩,
  ⟨[20,20,7],0x6,0x10,115⟩,
  ⟨[20,20,8],0x6,0x10,116⟩]
def gateData40 : Array RowGate := #[
  ⟨[20,20,9],0x5,0x10,117⟩,
  ⟨[20,20,10],0x5,0x10,118⟩,
  ⟨[20,20,11],0x5,0x10,119⟩,
  ⟨[21,10,10],0x7,0x10,29⟩,
  ⟨[21,11,9],0x7,0x10,30⟩,
  ⟨[21,11,10],0x7,0x10,31⟩,
  ⟨[21,11,11],0x7,0x10,32⟩,
  ⟨[21,12,8],0x7,0x10,33⟩,
  ⟨[21,12,9],0x7,0x10,34⟩,
  ⟨[21,12,10],0x7,0x10,35⟩,
  ⟨[21,12,11],0x7,0x10,36⟩,
  ⟨[21,12,12],0x6,0x10,37⟩,
  ⟨[21,13,7],0x7,0x10,38⟩,
  ⟨[21,13,8],0x7,0x10,39⟩,
  ⟨[21,13,9],0x7,0x10,40⟩,
  ⟨[21,13,10],0x7,0x10,41⟩]
def gateData41 : Array RowGate := #[
  ⟨[21,13,11],0x6,0x10,42⟩,
  ⟨[21,13,12],0x6,0x10,43⟩,
  ⟨[21,13,13],0x6,0x1000000000000000010,44⟩,
  ⟨[21,14,7],0x7,0x10,45⟩,
  ⟨[21,14,8],0x7,0x10,46⟩,
  ⟨[21,14,9],0x7,0x10,47⟩,
  ⟨[21,14,10],0x6,0x10,48⟩,
  ⟨[21,14,11],0x6,0x10,49⟩,
  ⟨[21,14,12],0x6,0x10,50⟩,
  ⟨[21,14,13],0x6,0x10,51⟩,
  ⟨[21,14,14],0x5,0x10,52⟩,
  ⟨[21,15,7],0x7,0x10,53⟩,
  ⟨[21,15,8],0x7,0x10,54⟩,
  ⟨[21,15,9],0x6,0x10,55⟩,
  ⟨[21,15,10],0x6,0x10,56⟩,
  ⟨[21,15,11],0x6,0x10,57⟩]
def gateData42 : Array RowGate := #[
  ⟨[21,15,12],0x6,0x10,58⟩,
  ⟨[21,15,13],0x5,0x10,59⟩,
  ⟨[21,16,6],0x7,0x10,62⟩,
  ⟨[21,16,7],0x7,0x10,63⟩,
  ⟨[21,16,8],0x6,0x10,64⟩,
  ⟨[21,16,9],0x6,0x10,65⟩,
  ⟨[21,16,10],0x6,0x10,66⟩,
  ⟨[21,16,11],0x6,0x10,67⟩,
  ⟨[21,16,12],0x5,0x10,68⟩,
  ⟨[21,17,6],0x7,0x10,73⟩,
  ⟨[21,17,7],0x6,0x10,74⟩,
  ⟨[21,17,8],0x6,0x10,75⟩,
  ⟨[21,17,9],0x6,0x10,76⟩,
  ⟨[21,17,10],0x6,0x10,77⟩,
  ⟨[21,17,11],0x5,0x10,78⟩,
  ⟨[21,18,6],0x6,0x10,85⟩]
def gateData43 : Array RowGate := #[
  ⟨[21,18,7],0x6,0x10,86⟩,
  ⟨[21,18,8],0x6,0x10,87⟩,
  ⟨[21,18,9],0x6,0x10,88⟩,
  ⟨[21,18,10],0x5,0x10,89⟩,
  ⟨[21,19,5],0x6,0x10,98⟩,
  ⟨[21,19,6],0x6,0x10,99⟩,
  ⟨[21,19,7],0x6,0x10,100⟩,
  ⟨[21,19,8],0x6,0x10,101⟩,
  ⟨[21,19,9],0x5,0x10,102⟩,
  ⟨[21,20,5],0x6,0x10,113⟩,
  ⟨[21,20,6],0x6,0x10,114⟩,
  ⟨[21,20,7],0x6,0x10,115⟩,
  ⟨[21,20,8],0x5,0x10,116⟩,
  ⟨[21,21,5],0x6,0x10,129⟩,
  ⟨[21,21,6],0x6,0x10,130⟩,
  ⟨[21,21,7],0x5,0x10,131⟩]
def gateData44 : Array RowGate := #[
  ⟨[22,10,10],0x7,0x10,29⟩,
  ⟨[22,11,9],0x7,0x10,30⟩,
  ⟨[22,11,10],0x7,0x10,31⟩,
  ⟨[22,11,11],0x7,0x10,32⟩,
  ⟨[22,12,8],0x7,0x10,33⟩,
  ⟨[22,12,9],0x7,0x10,34⟩,
  ⟨[22,12,10],0x7,0x10,35⟩,
  ⟨[22,12,11],0x6,0x10,36⟩,
  ⟨[22,12,12],0x6,0x10,37⟩,
  ⟨[22,13,7],0x7,0x10,38⟩,
  ⟨[22,13,8],0x7,0x10,39⟩,
  ⟨[22,13,9],0x7,0x10,40⟩,
  ⟨[22,13,10],0x6,0x10,41⟩,
  ⟨[22,13,11],0x6,0x10,42⟩,
  ⟨[22,13,12],0x6,0x10,43⟩,
  ⟨[22,14,7],0x7,0x10,45⟩]
def gateData45 : Array RowGate := #[
  ⟨[22,14,8],0x7,0x10,46⟩,
  ⟨[22,14,9],0x6,0x10,47⟩,
  ⟨[22,14,10],0x6,0x10,48⟩,
  ⟨[22,14,11],0x6,0x10,49⟩,
  ⟨[22,15,7],0x7,0x10,53⟩,
  ⟨[22,15,8],0x6,0x10,54⟩,
  ⟨[22,15,9],0x6,0x10,55⟩,
  ⟨[22,15,10],0x6,0x10,56⟩,
  ⟨[22,16,6],0x7,0x10,62⟩,
  ⟨[22,16,7],0x6,0x10,63⟩,
  ⟨[22,16,8],0x6,0x10,64⟩,
  ⟨[22,16,9],0x6,0x10,65⟩,
  ⟨[22,17,6],0x6,0x10,73⟩,
  ⟨[22,17,7],0x6,0x10,74⟩,
  ⟨[22,17,8],0x6,0x10,75⟩,
  ⟨[22,18,6],0x6,0x10,85⟩]
def gateData46 : Array RowGate := #[
  ⟨[22,18,7],0x6,0x10,86⟩,
  ⟨[22,19,5],0x6,0x10,98⟩,
  ⟨[22,19,6],0x6,0x10,99⟩,
  ⟨[22,20,5],0x6,0x10,113⟩,
  ⟨[23,10,10],0x7,0x10,29⟩,
  ⟨[23,11,9],0x7,0x10,30⟩,
  ⟨[23,11,10],0x7,0x10,31⟩,
  ⟨[23,11,11],0x6,0x10,32⟩,
  ⟨[23,12,8],0x7,0x10,33⟩,
  ⟨[23,12,9],0x7,0x10,34⟩,
  ⟨[23,12,10],0x6,0x10,35⟩,
  ⟨[23,13,7],0x7,0x10,38⟩,
  ⟨[23,13,8],0x7,0x10,39⟩,
  ⟨[23,13,9],0x6,0x10,40⟩,
  ⟨[23,14,7],0x7,0x10,45⟩,
  ⟨[23,14,8],0x6,0x10,46⟩]
def gateData47 : Array RowGate := #[
  ⟨[23,15,7],0x6,0x10,53⟩,
  ⟨[23,16,6],0x6,0x10,62⟩,
  ⟨[10,10,10,10],0xc60000000000000c520a,0x2d01f8320440880580b01602c0180300200c018010020000500100000000000000000010000000000000000000000000024001fe0000000000000000000000000000000001dd01a6014e00e0,234⟩,
  ⟨[11,10,10,10],0x850000000000000841ca,0x5985403202c0600c01800c008030020040000200400400000000000338020000000000000000000000021401dd0000000000000000000000000000000001c7019b014e00e0,234⟩,
  ⟨[11,11,10,10],0x440000000000000841c9,0x2c80c80b0180300180300600c008010140080080000000000000000000000000000000000001fe01d20000000000000000000000000000000001bc0190014300e0,235⟩,
  ⟨[11,11,11,9],0x440000000000000c51c9,0x5403202c0600c00600c018030060280080001400800800000000000000000000000000000000000021401e80000000000000000000000000000000001c70190014300e0,236⟩,
  ⟨[11,11,11,10],0x44000000000000084189,0x5881901602c0600300600c0180a0020080080000000000002000000000000000000000001f301c70000000000000000000000000000000001b10185014300e0,237⟩,
  ⟨[11,11,11,11],0x4000000000000043189,0x881100b01600c018030020280100100000000002000000000000000000000001a10000000000000000000000000000000001960175013300d0,238⟩,
  ⟨[12,10,10,10],0x850000000000000841c9,0xb00a80640c80c018030018030060040080001400800800000000000020000000000000000000000020901d20000000000000000000000000000000001bc0190014300e0,234⟩,
  ⟨[12,11,10,10],0x440000000000000441c9,0x578190180300600315c00c0080115a02800800000000000ac000000000000000000000001f301c70000000000000000000000000000000001bc0190014300e0,235⟩,
  ⟨[12,11,11,9],0x440000000000000841c9,0x1500c80c0180305580300600c008001540280080000000000002000000000000000000000001fe01d20000000000000000000000000000000001bc0190014300e0,236⟩,
  ⟨[12,11,11,10],0x3148,0x60280080100000000000004000000000000000000000bf00880030,237⟩,
  ⟨[12,11,11,11],0x3148,0x15200c0080200200000000004000000000000000000000bf00880030,238⟩,
  ⟨[12,12,10,10],0x3148,0x60280080200200000000004000000000000000000000bf00880030,239⟩,
  ⟨[12,12,11,9],0x3148,0x60280080200200000000004000000000000000000000bf00880030,240⟩,
  ⟨[12,12,11,10],0x3148,0xdc00c0080200200000000150008000000000000000000bf00880030,241⟩]
def gateData48 : Array RowGate := #[
  ⟨[12,12,11,11],0x3147,0xc0180301400800800000008000000000000000000b4007d0030,242⟩,
  ⟨[12,12,12,8],0x84188,0x14e2985280301400401801000000000000000000000000000000000010600da00980040,243⟩,
  ⟨[12,12,12,9],0x3148,0x14800c0080a00200000000004000000000000000000000bf00880030,244⟩,
  ⟨[12,12,12,10],0x3147,0xc0180301400800800000008000000000000000000b4007d0030,245⟩,
  ⟨[12,12,12,11],0x2107,0x300602801000000008010000000000000000a9007d0030,246⟩,
  ⟨[12,12,12,12],0x2107,0xa300600c05001000008010020000000000000a9007d0030,247⟩,
  ⟨[13,10,10,10],0x84188,0x600c0180300200401002000000000000000080000000000000000010600da00980040,234⟩,
  ⟨[13,11,10,10],0x3148,0x600c0080200200000000000000000000000000000000bf00880030,235⟩,
  ⟨[13,11,11,9],0x84188,0xda00c0180301400405002002000000000000000000000000000000010600da00980040,236⟩,
  ⟨[13,11,11,10],0x3147,0xc0180100200000000000000000000000000000000b4007d0030,237⟩,
  ⟨[13,11,11,11],0x3147,0x2880180301400400000000000000000000000000000b4007d0030,238⟩,
  ⟨[13,12,10,10],0x3147,0xc0180101400800000000000000000000000000000b4007d0030,239⟩,
  ⟨[13,12,11,9],0x3147,0xc0180101400800000000000000000000000000000b4007d0030,240⟩,
  ⟨[13,12,11,10],0x3147,0x2840180301400400000000008000000000000000000b4007d0030,241⟩,
  ⟨[13,12,11,11],0x1107,0x602800800000008000000000000000000a9007d0030,242⟩,
  ⟨[13,12,12,8],0x3147,0xc0180100200000000000000000000000000000000b4007d0030,243⟩]
def gateData49 : Array RowGate := #[
  ⟨[13,12,12,9],0x3147,0x1980180300600400000000000000000000000000000b4007d0030,244⟩,
  ⟨[13,12,12,10],0x1107,0x602800800000008000000000000000000a9007d0030,245⟩,
  ⟨[13,12,12,11],0x1107,0xd600c01000000008010000000000000000a9007d0030,246⟩,
  ⟨[13,12,12,12],0x5,0x2000000000000010,247⟩,
  ⟨[13,13,10,10],0x1107,0x600800000000008000000000000000000a9007d0030,248⟩,
  ⟨[13,13,11,9],0x3147,0x2800180300602800000000000000000000000000000b4007d0030,249⟩,
  ⟨[13,13,11,10],0x1107,0x602800800000008000000000000000000a9007d0030,250⟩,
  ⟨[13,13,11,11],0x1107,0xd800c00800000008010000000000000000a9007d0030,251⟩,
  ⟨[13,13,12,8],0x3147,0x27c0180300600400000000000000000000000000000b4007d0030,252⟩,
  ⟨[13,13,12,9],0x1107,0x602800000000008000000000000000000a9007d0030,253⟩,
  ⟨[13,13,12,10],0x1107,0xd800c00800000278010000000000000000a9007d0030,254⟩,
  ⟨[13,13,12,11],0x1107,0x13a2700500000026c010000000000000000a9007d0030,255⟩,
  ⟨[13,13,12,12],0xc7,0x18010000080100200000000000006d0020,256⟩,
  ⟨[13,13,13,7],0x3147,0x1984d09901400400000000000000000000000000000b4007d0030,257⟩,
  ⟨[13,13,13,8],0x3147,0x2604b80300602800000000000000000000000000000b4007d0030,258⟩,
  ⟨[13,13,13,9],0x1107,0xd600c00800000008010000000000000000a9007d0030,259⟩]
def gateData50 : Array RowGate := #[
  ⟨[13,13,13,10],0x5,0x10,260⟩,
  ⟨[13,13,13,11],0x1107,0x600c05001000008010000000000000000a9007d0030,261⟩,
  ⟨[13,13,13,12],0xc6,0x3014000010020000000000000620020,262⟩,
  ⟨[13,13,13,13],0xc5,0x12c00c008020000000000000570020,263⟩,
  ⟨[14,10,10,10],0x3147,0xc0080100400000000000008000000000000000000b4007d0030,234⟩,
  ⟨[14,11,10,10],0x3147,0x2540180100400400000000008000000000000000000b4007d0030,235⟩,
  ⟨[14,11,11,9],0x3147,0xc0500100400400000000000000000000000000000b4007d0030,236⟩,
  ⟨[14,11,11,10],0x3147,0xc0180100400400000000008000000000000000000b4007d0030,237⟩,
  ⟨[14,11,11,11],0x3147,0x2500180301400800800000000000000000000000000b4007d0030,238⟩,
  ⟨[14,12,10,10],0x3147,0xc0180101400800000000008000000000000000000b4007d0030,239⟩,
  ⟨[14,12,11,9],0x3147,0xc0180101400800000000008000000000000000000b4007d0030,240⟩,
  ⟨[14,12,11,10],0x3147,0x24c0180301400800800000008010000000000000000b4007d0030,241⟩,
  ⟨[14,12,11,11],0x1107,0x602801000000008000000000000000000a9007d0030,242⟩,
  ⟨[14,12,12,8],0x3147,0xc0180101400400000000008000000000000000000b4007d0030,243⟩,
  ⟨[14,12,12,9],0x3147,0x1a80180300602800800000000000000000000000000b4007d0030,244⟩,
  ⟨[14,12,12,10],0x1107,0x602801000000008000000000000000000a9007d0030,245⟩]
def gateData51 : Array RowGate := #[
  ⟨[14,12,12,11],0x1107,0xa600c05001000008010000000000000000a9007d0030,246⟩,
  ⟨[14,12,12,12],0x5,0x2000000000000010,247⟩,
  ⟨[14,13,10,10],0x1107,0x600800800000008010000000000000000a9007d0030,248⟩,
  ⟨[14,13,11,9],0x3147,0x2480180300602800800000000000000000000000000b4007d0030,249⟩,
  ⟨[14,13,11,10],0x1107,0x602801000000008000000000000000000a9007d0030,250⟩,
  ⟨[14,13,11,11],0x1107,0x12200c05000000008010000000000000000a9007d0030,251⟩,
  ⟨[14,13,12,8],0x3147,0x2400180300602800000000000000000000000000000b4007d0030,252⟩,
  ⟨[14,13,12,9],0x1107,0x602800800000008000000000000000000a9007d0030,253⟩,
  ⟨[14,13,12,10],0x5,0x10,254⟩,
  ⟨[14,13,12,11],0x5,0x10,255⟩,
  ⟨[14,13,12,12],0xc5,0x11e004000020000000000000570020,256⟩,
  ⟨[14,13,13,7],0x3147,0x1a84708d01400800800000000000000000000000000b4007d0030,257⟩,
  ⟨[14,13,13,8],0x3147,0x1703280300602800800000000000000000000000000b4007d0030,258⟩,
  ⟨[14,13,13,9],0x1107,0xa600c05001000008010000000000000000a9007d0030,259⟩,
  ⟨[14,13,13,10],0x5,0x10,260⟩,
  ⟨[14,13,13,11],0x5,0x10,261⟩]
def gateData52 : Array RowGate := #[
  ⟨[14,13,13,12],0x5,0x2000000000000010,262⟩,
  ⟨[14,13,13,13],0x85,0xc008020000000000000570020,263⟩,
  ⟨[14,14,10,10],0x1107,0x602800800000008000000000000000000a9007d0030,264⟩,
  ⟨[14,14,11,9],0x3147,0x1700180300602800800000008000000000000000000b4007d0030,265⟩,
  ⟨[14,14,11,10],0x5,0x10,266⟩,
  ⟨[14,14,11,11],0x5,0x10,267⟩,
  ⟨[14,14,12,8],0x3147,0x1703280300602800800000000000000000000000000b4007d0030,268⟩,
  ⟨[14,14,12,9],0x1107,0xa600c05000000008000000000000000000a9007d0030,269⟩,
  ⟨[14,14,12,10],0x5,0x10,270⟩,
  ⟨[14,14,12,11],0x5,0x2000000000000010,271⟩,
  ⟨[14,14,12,12],0x5,0x2000000000000010,272⟩,
  ⟨[14,14,13,7],0x3147,0x1703288c00602800800000008000000000000000000b4007d0030,273⟩,
  ⟨[14,14,13,8],0x1107,0xa600c05000000008000000000000000000a9007d0030,274⟩,
  ⟨[14,14,13,9],0x5,0x10,275⟩,
  ⟨[14,14,13,10],0x5,0x2000000000000010,276⟩,
  ⟨[14,14,13,11],0x5,0x2000000000000010,277⟩]
def gateData53 : Array RowGate := #[
  ⟨[14,14,13,12],0x85,0xc008020040000000000570020,278⟩,
  ⟨[14,14,13,13],0x4,0x4000000000010,279⟩,
  ⟨[14,14,14,7],0x1107,0xa600c05001000008000000000000000000a9007d0030,280⟩,
  ⟨[14,14,14,8],0x5,0x10,281⟩,
  ⟨[14,14,14,9],0x5,0x10,282⟩,
  ⟨[14,14,14,10],0x5,0x2000000000000010,283⟩,
  ⟨[14,14,14,11],0xc5,0x11600c008020000000000000570020,284⟩,
  ⟨[14,14,14,12],0x4,0x4000000000010,285⟩,
  ⟨[14,14,14,13],0x4,0x4000000000010,286⟩,
  ⟨[14,14,14,14],0x4,0x4000000000010,287⟩,
  ⟨[15,10,10,10],0x3147,0xc0180100400000000000008000000000000000000b4007d0030,234⟩,
  ⟨[15,11,10,10],0x3147,0x2280180301400400000000008000000000000000000b4007d0030,235⟩,
  ⟨[15,11,11,9],0x3147,0xc0180101400400000000000000000000000000000b4007d0030,236⟩,
  ⟨[15,11,11,10],0x6,0x10,237⟩,
  ⟨[15,11,11,11],0x6,0x10,238⟩,
  ⟨[15,12,10,10],0x6,0x10,239⟩]
def gateData54 : Array RowGate := #[
  ⟨[15,12,11,9],0x6,0x10,240⟩,
  ⟨[15,12,11,10],0x6,0x1000000000000000010,241⟩,
  ⟨[15,12,11,11],0x5,0x10,242⟩,
  ⟨[15,12,12,8],0x6,0x10,243⟩,
  ⟨[15,12,12,9],0x6,0x10,244⟩,
  ⟨[15,12,12,10],0x5,0x10,245⟩,
  ⟨[15,12,12,11],0x5,0x2000000000000010,246⟩,
  ⟨[15,12,12,12],0x5,0x2000000000000010,247⟩,
  ⟨[15,13,10,10],0x6,0x1000000000000000010,248⟩,
  ⟨[15,13,11,9],0x6,0x10,249⟩,
  ⟨[15,13,11,10],0x5,0x10,250⟩,
  ⟨[15,13,11,11],0x5,0x10,251⟩,
  ⟨[15,13,12,8],0x6,0x10,252⟩,
  ⟨[15,13,12,9],0x5,0x10,253⟩,
  ⟨[15,13,12,10],0x5,0x10,254⟩,
  ⟨[15,13,12,11],0x5,0x10,255⟩]
def gateData55 : Array RowGate := #[
  ⟨[15,13,12,12],0x5,0x2000000000000010,256⟩,
  ⟨[15,13,13,7],0x6,0x10,257⟩,
  ⟨[15,13,13,8],0x5,0x10,258⟩,
  ⟨[15,13,13,9],0x5,0x10,259⟩,
  ⟨[15,13,13,10],0x5,0x10,260⟩,
  ⟨[15,13,13,11],0x5,0x10,261⟩,
  ⟨[15,13,13,12],0x4,0x10,262⟩,
  ⟨[15,13,13,13],0x4,0x10,263⟩,
  ⟨[15,14,10,10],0x5,0x10,264⟩,
  ⟨[15,14,11,9],0x5,0x10,265⟩,
  ⟨[15,14,11,10],0x5,0x2000000000000010,266⟩,
  ⟨[15,14,11,11],0x5,0x10,267⟩,
  ⟨[15,14,12,8],0x5,0x10,268⟩,
  ⟨[15,14,12,9],0x5,0x10,269⟩,
  ⟨[15,14,12,10],0x5,0x10,270⟩,
  ⟨[15,14,12,11],0x5,0x2000000000000010,271⟩]
def gateData56 : Array RowGate := #[
  ⟨[15,14,12,12],0x4,0x10,272⟩,
  ⟨[15,14,13,7],0x5,0x10,273⟩,
  ⟨[15,14,13,8],0x5,0x10,274⟩,
  ⟨[15,14,13,9],0x5,0x10,275⟩,
  ⟨[15,14,13,10],0x5,0x2000000000000010,276⟩,
  ⟨[15,14,13,11],0x4,0x10,277⟩,
  ⟨[15,14,13,12],0x4,0x4000000000010,278⟩,
  ⟨[15,14,13,13],0x4,0x4000000000010,279⟩,
  ⟨[15,14,14,7],0x5,0x10,280⟩,
  ⟨[15,14,14,8],0x5,0x10,281⟩,
  ⟨[15,14,14,9],0x5,0x10,282⟩,
  ⟨[15,14,14,10],0x4,0x10,283⟩,
  ⟨[15,14,14,11],0x4,0x10,284⟩,
  ⟨[15,14,14,12],0x4,0x4000000000010,285⟩,
  ⟨[15,14,14,13],0x4,0x4000000000010,286⟩,
  ⟨[15,14,14,14],0x4,0x4000000000010,287⟩]
def gateData57 : Array RowGate := #[
  ⟨[15,15,10,10],0x5,0x10,288⟩,
  ⟨[15,15,11,9],0x5,0x10,289⟩,
  ⟨[15,15,11,10],0x5,0x10,290⟩,
  ⟨[15,15,11,11],0x5,0x10,291⟩,
  ⟨[15,15,12,8],0x5,0x10,292⟩,
  ⟨[15,15,12,9],0x5,0x10,293⟩,
  ⟨[15,15,12,10],0x5,0x10,294⟩,
  ⟨[15,15,12,11],0x4,0x10,295⟩,
  ⟨[15,15,12,12],0x4,0x10,296⟩,
  ⟨[15,15,13,7],0x5,0x10,297⟩,
  ⟨[15,15,13,8],0x5,0x10,298⟩,
  ⟨[15,15,13,9],0x5,0x10,299⟩,
  ⟨[15,15,13,10],0x4,0x10,300⟩,
  ⟨[15,15,13,11],0x4,0x10,301⟩,
  ⟨[15,15,13,12],0x4,0x4000000000010,302⟩,
  ⟨[15,15,13,13],0x4,0x4000000000010,303⟩]
def gateData58 : Array RowGate := #[
  ⟨[15,15,14,7],0x5,0x10,304⟩,
  ⟨[15,15,14,8],0x5,0x10,305⟩,
  ⟨[15,15,14,9],0x4,0x10,306⟩,
  ⟨[15,15,14,10],0x4,0x10,307⟩,
  ⟨[15,15,14,11],0x4,0x10,308⟩,
  ⟨[15,15,14,12],0x4,0x4000000000010,309⟩,
  ⟨[15,15,14,13],0x4,0x4000000000010,310⟩,
  ⟨[15,15,14,14],0x3,0x8000000010,311⟩,
  ⟨[15,15,15,7],0x5,0x10,312⟩,
  ⟨[15,15,15,8],0x4,0x10,313⟩,
  ⟨[15,15,15,9],0x4,0x10,314⟩,
  ⟨[15,15,15,10],0x4,0x4000000000010,315⟩,
  ⟨[15,15,15,11],0x4,0x4000000000010,316⟩,
  ⟨[15,15,15,12],0x4,0x4000000000010,317⟩,
  ⟨[15,15,15,13],0x3,0x8000000010,318⟩,
  ⟨[15,15,15,14],0x3,0x8000000010,319⟩]
def gateData59 : Array RowGate := #[
  ⟨[15,15,15,15],0x3,0x8000000010,320⟩,
  ⟨[16,10,10,10],0x6,0x10,234⟩,
  ⟨[16,11,10,10],0x6,0x10,235⟩,
  ⟨[16,11,11,9],0x6,0x10,236⟩,
  ⟨[16,11,11,10],0x6,0x10,237⟩,
  ⟨[16,11,11,11],0x5,0x10,238⟩,
  ⟨[16,12,10,10],0x6,0x10,239⟩,
  ⟨[16,12,11,9],0x6,0x10,240⟩,
  ⟨[16,12,11,10],0x5,0x10,241⟩,
  ⟨[16,12,11,11],0x5,0x10,242⟩,
  ⟨[16,12,12,8],0x6,0x10,243⟩,
  ⟨[16,12,12,9],0x5,0x10,244⟩,
  ⟨[16,12,12,10],0x5,0x10,245⟩,
  ⟨[16,12,12,11],0x5,0x2000000000000010,246⟩,
  ⟨[16,12,12,12],0x5,0x2000000000000010,247⟩,
  ⟨[16,13,10,10],0x5,0x10,248⟩]
def gateData60 : Array RowGate := #[
  ⟨[16,13,11,9],0x5,0x10,249⟩,
  ⟨[16,13,11,10],0x5,0x10,250⟩,
  ⟨[16,13,11,11],0x5,0x10,251⟩,
  ⟨[16,13,12,8],0x5,0x10,252⟩,
  ⟨[16,13,12,9],0x5,0x10,253⟩,
  ⟨[16,13,12,10],0x5,0x10,254⟩,
  ⟨[16,13,12,11],0x5,0x2000000000000010,255⟩,
  ⟨[16,13,12,12],0x4,0x10,256⟩,
  ⟨[16,13,13,7],0x5,0x10,257⟩,
  ⟨[16,13,13,8],0x5,0x10,258⟩,
  ⟨[16,13,13,9],0x5,0x10,259⟩,
  ⟨[16,13,13,10],0x5,0x2000000000000010,260⟩,
  ⟨[16,13,13,11],0x4,0x10,261⟩,
  ⟨[16,13,13,12],0x4,0x10,262⟩,
  ⟨[16,13,13,13],0x4,0x10,263⟩,
  ⟨[16,14,10,10],0x5,0x10,264⟩]
def gateData61 : Array RowGate := #[
  ⟨[16,14,11,9],0x5,0x10,265⟩,
  ⟨[16,14,11,10],0x5,0x2000000000000010,266⟩,
  ⟨[16,14,11,11],0x5,0x2000000000000010,267⟩,
  ⟨[16,14,12,8],0x5,0x10,268⟩,
  ⟨[16,14,12,9],0x5,0x10,269⟩,
  ⟨[16,14,12,10],0x5,0x2000000000000010,270⟩,
  ⟨[16,14,12,11],0x4,0x10,271⟩,
  ⟨[16,14,12,12],0x4,0x10,272⟩,
  ⟨[16,14,13,7],0x5,0x10,273⟩,
  ⟨[16,14,13,8],0x5,0x10,274⟩,
  ⟨[16,14,13,9],0x5,0x2000000000000010,275⟩,
  ⟨[16,14,13,10],0x4,0x10,276⟩,
  ⟨[16,14,13,11],0x4,0x10,277⟩,
  ⟨[16,14,13,12],0x4,0x4000000000010,278⟩,
  ⟨[16,14,13,13],0x4,0x4000000000010,279⟩,
  ⟨[16,14,14,7],0x5,0x10,280⟩]
def gateData62 : Array RowGate := #[
  ⟨[16,14,14,8],0x5,0x10,281⟩,
  ⟨[16,14,14,9],0x4,0x10,282⟩,
  ⟨[16,14,14,10],0x4,0x10,283⟩,
  ⟨[16,14,14,11],0x4,0x10,284⟩,
  ⟨[16,14,14,12],0x4,0x4000000000010,285⟩,
  ⟨[16,14,14,13],0x4,0x4000000000010,286⟩,
  ⟨[16,14,14,14],0x3,0x10,287⟩,
  ⟨[16,15,10,10],0x5,0x10,288⟩,
  ⟨[16,15,11,9],0x5,0x10,289⟩,
  ⟨[16,15,11,10],0x5,0x2000000000000010,290⟩,
  ⟨[16,15,11,11],0x4,0x10,291⟩,
  ⟨[16,15,12,8],0x5,0x10,292⟩,
  ⟨[16,15,12,9],0x5,0x10,293⟩,
  ⟨[16,15,12,10],0x4,0x10,294⟩,
  ⟨[16,15,12,11],0x4,0x10,295⟩,
  ⟨[16,15,12,12],0x4,0x10,296⟩]
def gateData63 : Array RowGate := #[
  ⟨[16,15,13,7],0x5,0x10,297⟩,
  ⟨[16,15,13,8],0x5,0x10,298⟩,
  ⟨[16,15,13,9],0x4,0x10,299⟩,
  ⟨[16,15,13,10],0x4,0x10,300⟩,
  ⟨[16,15,13,11],0x4,0x10,301⟩,
  ⟨[16,15,13,12],0x4,0x4000000000010,302⟩,
  ⟨[16,15,13,13],0x4,0x4000000000010,303⟩,
  ⟨[16,15,14,7],0x5,0x10,304⟩,
  ⟨[16,15,14,8],0x4,0x10,305⟩,
  ⟨[16,15,14,9],0x4,0x10,306⟩,
  ⟨[16,15,14,10],0x4,0x10,307⟩,
  ⟨[16,15,14,11],0x4,0x10,308⟩,
  ⟨[16,15,14,12],0x4,0x4000000000010,309⟩,
  ⟨[16,15,14,13],0x3,0x10,310⟩,
  ⟨[16,15,14,14],0x3,0x8000000010,311⟩,
  ⟨[16,15,15,7],0x4,0x10,312⟩]
def gateData64 : Array RowGate := #[
  ⟨[16,15,15,8],0x4,0x10,313⟩,
  ⟨[16,15,15,9],0x4,0x10,314⟩,
  ⟨[16,15,15,10],0x4,0x4000000000010,315⟩,
  ⟨[16,15,15,11],0x4,0x4000000000010,316⟩,
  ⟨[16,15,15,12],0x3,0x10,317⟩,
  ⟨[16,15,15,13],0x3,0x8000000010,318⟩,
  ⟨[16,16,10,10],0x5,0x2000000000000010,321⟩,
  ⟨[16,16,11,9],0x5,0x10,322⟩,
  ⟨[16,16,11,10],0x4,0x10,323⟩,
  ⟨[16,16,11,11],0x4,0x10,324⟩,
  ⟨[16,16,12,8],0x5,0x10,325⟩,
  ⟨[16,16,12,9],0x4,0x10,326⟩,
  ⟨[16,16,12,10],0x4,0x10,327⟩,
  ⟨[16,16,12,11],0x4,0x10,328⟩,
  ⟨[16,16,12,12],0x4,0x4000000000010,329⟩,
  ⟨[16,16,13,7],0x5,0x10,330⟩]
def gateData65 : Array RowGate := #[
  ⟨[16,16,13,8],0x4,0x10,331⟩,
  ⟨[16,16,13,9],0x4,0x10,332⟩,
  ⟨[16,16,13,10],0x4,0x10,333⟩,
  ⟨[16,16,13,11],0x4,0x10,334⟩,
  ⟨[16,16,13,12],0x4,0x4000000000010,335⟩,
  ⟨[16,16,13,13],0x3,0x10,336⟩,
  ⟨[16,16,14,7],0x4,0x10,337⟩,
  ⟨[16,16,14,8],0x4,0x10,338⟩,
  ⟨[16,16,14,9],0x4,0x10,339⟩,
  ⟨[16,16,14,10],0x4,0x4000000000010,340⟩,
  ⟨[16,16,14,11],0x4,0x4000000000010,341⟩,
  ⟨[16,16,14,12],0x3,0x10,342⟩,
  ⟨[16,16,14,13],0x3,0x10,343⟩,
  ⟨[16,16,15,7],0x4,0x10,345⟩,
  ⟨[16,16,15,8],0x4,0x10,346⟩,
  ⟨[16,16,15,9],0x4,0x10,347⟩]
def gateData66 : Array RowGate := #[
  ⟨[16,16,15,10],0x4,0x4000000000010,348⟩,
  ⟨[16,16,15,11],0x3,0x10,349⟩,
  ⟨[16,16,15,12],0x3,0x8000000010,350⟩,
  ⟨[16,16,16,6],0x4,0x10,354⟩,
  ⟨[16,16,16,7],0x4,0x10,355⟩,
  ⟨[16,16,16,8],0x4,0x10,356⟩,
  ⟨[16,16,16,9],0x4,0x4000000000010,357⟩,
  ⟨[16,16,16,10],0x3,0x10,358⟩,
  ⟨[16,16,16,11],0x3,0x10,359⟩,
  ⟨[17,10,10,10],0x6,0x10,234⟩,
  ⟨[17,11,10,10],0x6,0x10,235⟩,
  ⟨[17,11,11,9],0x6,0x10,236⟩,
  ⟨[17,11,11,10],0x5,0x10,237⟩,
  ⟨[17,11,11,11],0x5,0x10,238⟩,
  ⟨[17,12,10,10],0x5,0x10,239⟩,
  ⟨[17,12,11,9],0x5,0x10,240⟩]
def gateData67 : Array RowGate := #[
  ⟨[17,12,11,10],0x5,0x10,241⟩,
  ⟨[17,12,11,11],0x5,0x10,242⟩,
  ⟨[17,12,12,8],0x5,0x10,243⟩,
  ⟨[17,12,12,9],0x5,0x10,244⟩,
  ⟨[17,12,12,10],0x5,0x10,245⟩,
  ⟨[17,12,12,11],0x5,0x2000000000000010,246⟩,
  ⟨[17,12,12,12],0x4,0x10,247⟩,
  ⟨[17,13,10,10],0x5,0x10,248⟩,
  ⟨[17,13,11,9],0x5,0x10,249⟩,
  ⟨[17,13,11,10],0x5,0x10,250⟩,
  ⟨[17,13,11,11],0x5,0x10,251⟩,
  ⟨[17,13,12,8],0x5,0x10,252⟩,
  ⟨[17,13,12,9],0x5,0x10,253⟩,
  ⟨[17,13,12,10],0x5,0x10,254⟩,
  ⟨[17,13,12,11],0x4,0x10,255⟩,
  ⟨[17,13,12,12],0x4,0x10,256⟩]
def gateData68 : Array RowGate := #[
  ⟨[17,13,13,7],0x5,0x10,257⟩,
  ⟨[17,13,13,8],0x5,0x10,258⟩,
  ⟨[17,13,13,9],0x5,0x10,259⟩,
  ⟨[17,13,13,10],0x4,0x10,260⟩,
  ⟨[17,13,13,11],0x4,0x10,261⟩,
  ⟨[17,13,13,12],0x4,0x4000000000010,262⟩,
  ⟨[17,13,13,13],0x4,0x10,263⟩,
  ⟨[17,14,10,10],0x5,0x10,264⟩,
  ⟨[17,14,11,9],0x5,0x10,265⟩,
  ⟨[17,14,11,10],0x5,0x2000000000000010,266⟩,
  ⟨[17,14,11,11],0x4,0x10,267⟩,
  ⟨[17,14,12,8],0x5,0x10,268⟩,
  ⟨[17,14,12,9],0x5,0x10,269⟩,
  ⟨[17,14,12,10],0x4,0x10,270⟩,
  ⟨[17,14,12,11],0x4,0x10,271⟩,
  ⟨[17,14,12,12],0x4,0x4000000000010,272⟩]
def gateData69 : Array RowGate := #[
  ⟨[17,14,13,7],0x5,0x10,273⟩,
  ⟨[17,14,13,8],0x5,0x10,274⟩,
  ⟨[17,14,13,9],0x4,0x10,275⟩,
  ⟨[17,14,13,10],0x4,0x10,276⟩,
  ⟨[17,14,13,11],0x4,0x4000000000010,277⟩,
  ⟨[17,14,13,12],0x4,0x4000000000010,278⟩,
  ⟨[17,14,13,13],0x4,0x4000000000010,279⟩,
  ⟨[17,14,14,7],0x5,0x10,280⟩,
  ⟨[17,14,14,8],0x4,0x10,281⟩,
  ⟨[17,14,14,9],0x4,0x10,282⟩,
  ⟨[17,14,14,10],0x4,0x4000000000010,283⟩,
  ⟨[17,14,14,11],0x4,0x10,284⟩,
  ⟨[17,14,14,12],0x4,0x4000000000010,285⟩,
  ⟨[17,15,10,10],0x5,0x10,288⟩,
  ⟨[17,15,11,9],0x5,0x10,289⟩,
  ⟨[17,15,11,10],0x4,0x10,290⟩]
def gateData70 : Array RowGate := #[
  ⟨[17,15,11,11],0x4,0x10,291⟩,
  ⟨[17,15,12,8],0x5,0x10,292⟩,
  ⟨[17,15,12,9],0x4,0x10,293⟩,
  ⟨[17,15,12,10],0x4,0x10,294⟩,
  ⟨[17,15,12,11],0x4,0x10,295⟩,
  ⟨[17,15,12,12],0x4,0x10,296⟩,
  ⟨[17,15,13,7],0x5,0x10,297⟩,
  ⟨[17,15,13,8],0x4,0x10,298⟩,
  ⟨[17,15,13,9],0x4,0x10,299⟩,
  ⟨[17,15,13,10],0x4,0x4000000000010,300⟩,
  ⟨[17,15,13,11],0x4,0x10,301⟩,
  ⟨[17,15,13,12],0x4,0x4000000000010,302⟩,
  ⟨[17,15,14,7],0x4,0x10,304⟩,
  ⟨[17,15,14,8],0x4,0x10,305⟩,
  ⟨[17,15,14,9],0x4,0x10,306⟩,
  ⟨[17,15,14,10],0x4,0x10,307⟩]
def gateData71 : Array RowGate := #[
  ⟨[17,15,14,11],0x4,0x10,308⟩,
  ⟨[17,15,15,7],0x4,0x10,312⟩,
  ⟨[17,15,15,8],0x4,0x10,313⟩,
  ⟨[17,15,15,9],0x4,0x10,314⟩,
  ⟨[17,15,15,10],0x4,0x4000000000010,315⟩,
  ⟨[17,16,10,10],0x4,0x10,321⟩,
  ⟨[17,16,11,9],0x4,0x10,322⟩,
  ⟨[17,16,11,10],0x4,0x10,323⟩,
  ⟨[17,16,11,11],0x4,0x10,324⟩,
  ⟨[17,16,12,8],0x4,0x10,325⟩,
  ⟨[17,16,12,9],0x4,0x10,326⟩,
  ⟨[17,16,12,10],0x4,0x10,327⟩,
  ⟨[17,16,12,11],0x4,0x10,328⟩,
  ⟨[17,16,12,12],0x4,0x4000000000010,329⟩,
  ⟨[17,16,13,7],0x4,0x10,330⟩,
  ⟨[17,16,13,8],0x4,0x10,331⟩]
def gateData72 : Array RowGate := #[
  ⟨[17,16,13,9],0x4,0x10,332⟩,
  ⟨[17,16,13,10],0x4,0x10,333⟩,
  ⟨[17,16,13,11],0x4,0x10,334⟩,
  ⟨[17,16,14,7],0x4,0x10,337⟩,
  ⟨[17,16,14,8],0x4,0x10,338⟩,
  ⟨[17,16,14,9],0x4,0x10,339⟩,
  ⟨[17,16,14,10],0x4,0x4000000000010,340⟩,
  ⟨[17,16,15,7],0x4,0x10,345⟩,
  ⟨[17,16,15,8],0x4,0x10,346⟩,
  ⟨[17,16,15,9],0x4,0x10,347⟩,
  ⟨[17,16,16,6],0x4,0x10,354⟩,
  ⟨[17,16,16,7],0x4,0x10,355⟩,
  ⟨[17,16,16,8],0x4,0x10,356⟩,
  ⟨[17,17,10,10],0x4,0x10,365⟩,
  ⟨[17,17,11,9],0x4,0x10,366⟩,
  ⟨[17,17,11,10],0x4,0x4000000000010,367⟩]
def gateData73 : Array RowGate := #[
  ⟨[17,17,11,11],0x4,0x10,368⟩,
  ⟨[17,17,12,8],0x4,0x10,369⟩,
  ⟨[17,17,12,9],0x4,0x10,370⟩,
  ⟨[17,17,12,10],0x4,0x10,371⟩,
  ⟨[17,17,12,11],0x4,0x10,372⟩,
  ⟨[17,17,13,7],0x4,0x10,374⟩,
  ⟨[17,17,13,8],0x4,0x10,375⟩,
  ⟨[17,17,13,9],0x4,0x10,376⟩,
  ⟨[17,17,13,10],0x4,0x4000000000010,377⟩,
  ⟨[17,17,14,7],0x4,0x10,381⟩,
  ⟨[17,17,14,8],0x4,0x10,382⟩,
  ⟨[17,17,14,9],0x4,0x10,383⟩,
  ⟨[17,17,15,7],0x4,0x10,389⟩,
  ⟨[17,17,15,8],0x4,0x10,390⟩,
  ⟨[17,17,16,6],0x4,0x10,398⟩,
  ⟨[17,17,16,7],0x4,0x10,399⟩]
def gateData74 : Array RowGate := #[
  ⟨[17,17,17,6],0x4,0x10,409⟩,
  ⟨[18,10,10,10],0x6,0x10,234⟩,
  ⟨[18,11,10,10],0x5,0x10,235⟩,
  ⟨[18,11,11,9],0x5,0x10,236⟩,
  ⟨[18,11,11,10],0x5,0x10,237⟩,
  ⟨[18,11,11,11],0x5,0x10,238⟩,
  ⟨[18,12,10,10],0x5,0x10,239⟩,
  ⟨[18,12,11,9],0x5,0x10,240⟩,
  ⟨[18,12,11,10],0x5,0x2000000000000010,241⟩,
  ⟨[18,12,11,11],0x5,0x10,242⟩,
  ⟨[18,12,12,8],0x5,0x10,243⟩,
  ⟨[18,12,12,9],0x5,0x10,244⟩,
  ⟨[18,12,12,10],0x5,0x10,245⟩,
  ⟨[18,12,12,11],0x4,0x10,246⟩,
  ⟨[18,12,12,12],0x4,0x10,247⟩,
  ⟨[18,13,10,10],0x5,0x10,248⟩]
def gateData75 : Array RowGate := #[
  ⟨[18,13,11,9],0x5,0x10,249⟩,
  ⟨[18,13,11,10],0x5,0x10,250⟩,
  ⟨[18,13,11,11],0x4,0x10,251⟩,
  ⟨[18,13,12,8],0x5,0x10,252⟩,
  ⟨[18,13,12,9],0x5,0x10,253⟩,
  ⟨[18,13,12,10],0x4,0x10,254⟩,
  ⟨[18,13,12,11],0x4,0x10,255⟩,
  ⟨[18,13,12,12],0x4,0x10,256⟩,
  ⟨[18,13,13,7],0x5,0x10,257⟩,
  ⟨[18,13,13,8],0x5,0x10,258⟩,
  ⟨[18,13,13,9],0x4,0x10,259⟩,
  ⟨[18,13,13,10],0x4,0x10,260⟩,
  ⟨[18,13,13,11],0x4,0x10,261⟩,
  ⟨[18,14,10,10],0x5,0x10,264⟩,
  ⟨[18,14,11,9],0x5,0x10,265⟩,
  ⟨[18,14,11,10],0x4,0x10,266⟩]
def gateData76 : Array RowGate := #[
  ⟨[18,14,11,11],0x4,0x10,267⟩,
  ⟨[18,14,12,8],0x5,0x10,268⟩,
  ⟨[18,14,12,9],0x4,0x10,269⟩,
  ⟨[18,14,12,10],0x4,0x10,270⟩,
  ⟨[18,14,12,11],0x4,0x10,271⟩,
  ⟨[18,14,13,7],0x5,0x10,273⟩,
  ⟨[18,14,13,8],0x4,0x10,274⟩,
  ⟨[18,14,13,9],0x4,0x10,275⟩,
  ⟨[18,14,13,10],0x4,0x10,276⟩,
  ⟨[18,14,14,7],0x4,0x10,280⟩,
  ⟨[18,14,14,8],0x4,0x10,281⟩,
  ⟨[18,14,14,9],0x4,0x10,282⟩,
  ⟨[18,15,10,10],0x4,0x10,288⟩,
  ⟨[18,15,11,9],0x4,0x10,289⟩,
  ⟨[18,15,11,10],0x4,0x10,290⟩,
  ⟨[18,15,11,11],0x4,0x10,291⟩]
def gateData77 : Array RowGate := #[
  ⟨[18,15,12,8],0x4,0x10,292⟩,
  ⟨[18,15,12,9],0x4,0x10,293⟩,
  ⟨[18,15,12,10],0x4,0x10,294⟩,
  ⟨[18,15,13,7],0x4,0x10,297⟩,
  ⟨[18,15,13,8],0x4,0x10,298⟩,
  ⟨[18,15,13,9],0x4,0x10,299⟩,
  ⟨[18,15,14,7],0x4,0x10,304⟩,
  ⟨[18,15,14,8],0x4,0x10,305⟩,
  ⟨[18,15,15,7],0x4,0x10,312⟩,
  ⟨[18,16,10,10],0x4,0x10,321⟩,
  ⟨[18,16,11,9],0x4,0x10,322⟩,
  ⟨[18,16,11,10],0x4,0x10,323⟩,
  ⟨[18,16,12,8],0x4,0x10,325⟩,
  ⟨[18,16,12,9],0x4,0x10,326⟩,
  ⟨[18,16,13,7],0x4,0x10,330⟩,
  ⟨[18,16,13,8],0x4,0x10,331⟩]
def gateData78 : Array RowGate := #[
  ⟨[18,16,14,7],0x4,0x10,337⟩,
  ⟨[18,17,10,10],0x4,0x10,365⟩,
  ⟨[18,17,11,9],0x4,0x10,366⟩,
  ⟨[18,17,12,8],0x4,0x10,369⟩,
  ⟨[18,17,13,7],0x4,0x10,374⟩,
  ⟨[19,10,10,10],0x5,0x10,234⟩,
  ⟨[19,11,10,10],0x5,0x10,235⟩,
  ⟨[19,11,11,9],0x5,0x10,236⟩,
  ⟨[19,11,11,10],0x5,0x10,237⟩,
  ⟨[19,11,11,11],0x5,0x10,238⟩,
  ⟨[19,12,10,10],0x5,0x10,239⟩,
  ⟨[19,12,11,9],0x5,0x10,240⟩,
  ⟨[19,12,11,10],0x5,0x2000000000000010,241⟩,
  ⟨[19,12,11,11],0x4,0x10,242⟩,
  ⟨[19,12,12,8],0x5,0x10,243⟩,
  ⟨[19,12,12,9],0x5,0x10,244⟩]
def gateData79 : Array RowGate := #[
  ⟨[19,12,12,10],0x4,0x10,245⟩,
  ⟨[19,13,10,10],0x5,0x10,248⟩,
  ⟨[19,13,11,9],0x5,0x10,249⟩,
  ⟨[19,13,11,10],0x4,0x10,250⟩,
  ⟨[19,13,12,8],0x5,0x10,252⟩,
  ⟨[19,13,12,9],0x4,0x10,253⟩,
  ⟨[19,13,13,7],0x5,0x10,257⟩,
  ⟨[19,13,13,8],0x4,0x10,258⟩,
  ⟨[19,14,10,10],0x4,0x10,264⟩,
  ⟨[19,14,11,9],0x4,0x10,265⟩,
  ⟨[19,14,12,8],0x4,0x10,268⟩,
  ⟨[19,14,13,7],0x4,0x10,273⟩,
  ⟨[20,10,10,10],0x5,0x10,234⟩,
  ⟨[20,11,10,10],0x5,0x10,235⟩,
  ⟨[20,11,11,9],0x5,0x10,236⟩,
  ⟨[10,10,10,10,10],0x1106,0xc050020000000000200000000000009e00720030,754⟩]
def gateData80 : Array RowGate := #[
  ⟨[11,10,10,10,10],0x10000000000000000c6,0x4802000000010020000000000001330000000000000000000000000000000000000000011200d0,754⟩,
  ⟨[11,11,10,10,10],0xc6,0xa002000010020000000000000620020,755⟩,
  ⟨[11,11,11,10,10],0xc5,0x6028000020000000000000570020,756⟩,
  ⟨[11,11,11,11,9],0xc6,0x3014000000020000000000000620020,757⟩,
  ⟨[11,11,11,11,10],0x85,0x28000000000000000000570020,758⟩,
  ⟨[11,11,11,11,11],0x85,0xc000020000000000000570020,759⟩,
  ⟨[12,10,10,10,10],0xc6,0x2000000448020000000000000620020,754⟩,
  ⟨[12,11,10,10,10],0xc5,0x14004000020000000000000570020,755⟩,
  ⟨[12,11,11,10,10],0xc5,0x6028000020000000000000570020,756⟩,
  ⟨[12,11,11,11,9],0xc5,0x6028000020000000000000570020,757⟩,
  ⟨[12,11,11,11,10],0x85,0x28000020000000000000570020,758⟩,
  ⟨[12,11,11,11,11],0x4,0x4000000000010,759⟩,
  ⟨[12,12,10,10,10],0xc5,0x14004000020000000000000570020,760⟩,
  ⟨[12,12,11,10,10],0xc5,0x6028000020040000000000570020,761⟩,
  ⟨[12,12,11,11,9],0xc5,0x6028000020000000000000570020,762⟩,
  ⟨[12,12,11,11,10],0x4,0x4000000000010,763⟩]
def gateData81 : Array RowGate := #[
  ⟨[12,12,11,11,11],0x4,0x4000000000010,764⟩,
  ⟨[12,12,12,10,10],0x4,0x4000000000010,765⟩,
  ⟨[12,12,12,11,9],0x4,0x4000000000010,766⟩,
  ⟨[12,12,12,11,10],0x4,0x4000000000010,767⟩,
  ⟨[12,12,12,11,11],0x3,0x10,768⟩,
  ⟨[12,12,12,12,8],0x4,0x10,769⟩,
  ⟨[12,12,12,12,9],0x4,0x4000000000010,770⟩,
  ⟨[12,12,12,12,10],0x3,0x10,771⟩,
  ⟨[12,12,12,12,11],0x3,0x10,772⟩,
  ⟨[12,12,12,12,12],0x3,0x10,773⟩,
  ⟨[13,10,10,10,10],0x4,0x10,754⟩,
  ⟨[13,11,10,10,10],0x4,0x10,755⟩,
  ⟨[13,11,11,10,10],0x4,0x10,756⟩,
  ⟨[13,11,11,11,9],0x4,0x10,757⟩,
  ⟨[13,11,11,11,10],0x4,0x10,758⟩,
  ⟨[13,11,11,11,11],0x4,0x4000000000010,759⟩]
def gateData82 : Array RowGate := #[
  ⟨[13,12,10,10,10],0x4,0x10,760⟩,
  ⟨[13,12,11,10,10],0x4,0x4000000000010,761⟩,
  ⟨[13,12,11,11,9],0x4,0x10,762⟩,
  ⟨[13,12,11,11,10],0x4,0x4000000000010,763⟩,
  ⟨[13,12,11,11,11],0x3,0x10,764⟩,
  ⟨[13,12,12,10,10],0x4,0x4000000000010,765⟩,
  ⟨[13,12,12,11,9],0x4,0x4000000000010,766⟩,
  ⟨[13,12,12,11,10],0x3,0x10,767⟩,
  ⟨[13,12,12,11,11],0x3,0x10,768⟩,
  ⟨[13,12,12,12,8],0x4,0x10,769⟩,
  ⟨[13,12,12,12,9],0x3,0x10,770⟩,
  ⟨[13,12,12,12,10],0x3,0x10,771⟩,
  ⟨[13,12,12,12,11],0x3,0x8000000010,772⟩,
  ⟨[13,12,12,12,12],0x3,0x8000000010,773⟩,
  ⟨[13,13,10,10,10],0x4,0x10,774⟩,
  ⟨[13,13,11,10,10],0x4,0x4000000000010,775⟩]
def gateData83 : Array RowGate := #[
  ⟨[13,13,11,11,9],0x4,0x10,776⟩,
  ⟨[13,13,11,11,10],0x3,0x10,777⟩,
  ⟨[13,13,11,11,11],0x3,0x10,778⟩,
  ⟨[13,13,12,10,10],0x3,0x10,779⟩,
  ⟨[13,13,12,11,9],0x3,0x10,780⟩,
  ⟨[13,13,12,11,10],0x3,0x10,781⟩,
  ⟨[13,13,12,11,11],0x3,0x8000000010,782⟩,
  ⟨[13,13,12,12,8],0x3,0x10,783⟩,
  ⟨[13,13,12,12,9],0x3,0x10,784⟩,
  ⟨[13,13,12,12,10],0x3,0x8000000010,785⟩,
  ⟨[13,13,12,12,11],0x3,0x8000000010,786⟩,
  ⟨[13,13,13,10,10],0x3,0x8000000010,788⟩,
  ⟨[13,13,13,11,9],0x3,0x10,789⟩,
  ⟨[13,13,13,11,10],0x3,0x8000000010,790⟩,
  ⟨[13,13,13,11,11],0x3,0x8000000010,791⟩,
  ⟨[13,13,13,12,8],0x3,0x10,792⟩]
def gateData84 : Array RowGate := #[
  ⟨[13,13,13,12,9],0x3,0x8000000010,793⟩,
  ⟨[13,13,13,12,10],0x3,0x8000000010,794⟩,
  ⟨[13,13,13,12,11],0x3,0x8000000010,795⟩,
  ⟨[13,13,13,12,12],0x3,0x98000000010,796⟩,
  ⟨[13,13,13,13,7],0x3,0x10,797⟩,
  ⟨[13,13,13,13,8],0x3,0x10,798⟩,
  ⟨[13,13,13,13,9],0x3,0x8000000010,799⟩,
  ⟨[13,13,13,13,11],0x3,0x8000000010,801⟩,
  ⟨[13,13,13,13,12],0x3,0x8000000010,802⟩,
  ⟨[13,13,13,13,13],0x2,0x10,803⟩,
  ⟨[14,10,10,10,10],0x4,0x10,754⟩,
  ⟨[14,11,10,10,10],0x4,0x4000000000010,755⟩,
  ⟨[14,11,11,10,10],0x4,0x10,756⟩,
  ⟨[14,11,11,11,9],0x4,0x10,757⟩,
  ⟨[14,11,11,11,10],0x4,0x10,758⟩,
  ⟨[14,11,11,11,11],0x3,0x10,759⟩]
def gateData85 : Array RowGate := #[
  ⟨[14,12,10,10,10],0x4,0x10,760⟩,
  ⟨[14,12,11,10,10],0x4,0x4000000000010,761⟩,
  ⟨[14,12,11,11,9],0x4,0x10,762⟩,
  ⟨[14,12,11,11,10],0x3,0x10,763⟩,
  ⟨[14,12,11,11,11],0x3,0x10,764⟩,
  ⟨[14,12,12,10,10],0x3,0x10,765⟩,
  ⟨[14,12,12,11,9],0x3,0x10,766⟩,
  ⟨[14,12,12,11,10],0x3,0x10,767⟩,
  ⟨[14,12,12,11,11],0x3,0x10,768⟩,
  ⟨[14,12,12,12,8],0x3,0x10,769⟩,
  ⟨[14,12,12,12,9],0x3,0x10,770⟩,
  ⟨[14,12,12,12,10],0x3,0x10,771⟩,
  ⟨[14,12,12,12,11],0x3,0x8000000010,772⟩,
  ⟨[14,12,12,12,12],0x3,0x8000000010,773⟩,
  ⟨[14,13,10,10,10],0x4,0x10,774⟩,
  ⟨[14,13,11,10,10],0x3,0x10,775⟩]
def gateData86 : Array RowGate := #[
  ⟨[14,13,11,11,9],0x3,0x10,776⟩,
  ⟨[14,13,11,11,10],0x3,0x10,777⟩,
  ⟨[14,13,11,11,11],0x3,0x10,778⟩,
  ⟨[14,13,12,10,10],0x3,0x10,779⟩,
  ⟨[14,13,12,11,9],0x3,0x10,780⟩,
  ⟨[14,13,12,11,10],0x3,0x10,781⟩,
  ⟨[14,13,12,11,11],0x3,0x8000000010,782⟩,
  ⟨[14,13,12,12,8],0x3,0x10,783⟩,
  ⟨[14,13,12,12,9],0x3,0x10,784⟩,
  ⟨[14,13,12,12,10],0x3,0x8000000010,785⟩,
  ⟨[14,13,12,12,11],0x3,0x8000000010,786⟩,
  ⟨[14,13,13,10,10],0x3,0x8000000010,788⟩,
  ⟨[14,13,13,11,9],0x3,0x10,789⟩,
  ⟨[14,13,13,11,10],0x3,0x8000000010,790⟩,
  ⟨[14,13,13,11,11],0x3,0x8000000010,791⟩,
  ⟨[14,13,13,12,8],0x3,0x10,792⟩]
def gateData87 : Array RowGate := #[
  ⟨[14,13,13,12,9],0x3,0x8000000010,793⟩,
  ⟨[14,13,13,12,10],0x3,0x8000000010,794⟩,
  ⟨[14,13,13,12,11],0x3,0x8000000010,795⟩,
  ⟨[14,13,13,12,12],0x2,0x10000010,796⟩,
  ⟨[14,13,13,13,7],0x3,0x10,797⟩,
  ⟨[14,13,13,13,8],0x3,0x10,798⟩,
  ⟨[14,13,13,13,9],0x3,0x8000000010,799⟩,
  ⟨[14,13,13,13,13],0x2,0x10,803⟩,
  ⟨[14,14,10,10,10],0x3,0x10,804⟩,
  ⟨[14,14,11,10,10],0x3,0x10,805⟩,
  ⟨[14,14,11,11,9],0x3,0x10,806⟩,
  ⟨[14,14,11,11,10],0x3,0x10,807⟩,
  ⟨[14,14,11,11,11],0x3,0x10,808⟩,
  ⟨[14,14,12,10,10],0x3,0x10,809⟩,
  ⟨[14,14,12,11,9],0x3,0x10,810⟩,
  ⟨[14,14,12,11,10],0x3,0x10,811⟩]
def gateData88 : Array RowGate := #[
  ⟨[14,14,12,11,11],0x3,0x8000000010,812⟩,
  ⟨[14,14,12,12,8],0x3,0x10,813⟩,
  ⟨[14,14,12,12,9],0x3,0x10,814⟩,
  ⟨[14,14,12,12,10],0x3,0x8000000010,815⟩,
  ⟨[14,14,12,12,11],0x3,0x8000000010,816⟩,
  ⟨[14,14,13,10,10],0x3,0x8000000010,818⟩,
  ⟨[14,14,13,11,9],0x3,0x10,819⟩,
  ⟨[14,14,13,11,10],0x3,0x8000000010,820⟩,
  ⟨[14,14,13,11,11],0x3,0x8000000010,821⟩,
  ⟨[14,14,13,12,8],0x3,0x10,822⟩,
  ⟨[14,14,13,12,9],0x3,0x8000000010,823⟩,
  ⟨[14,14,13,12,12],0x2,0x10,826⟩,
  ⟨[14,14,13,13,7],0x3,0x10,827⟩,
  ⟨[14,14,13,13,8],0x3,0x10,828⟩,
  ⟨[14,14,13,13,9],0x3,0x8000000010,829⟩,
  ⟨[14,14,13,13,13],0x2,0x10000010,833⟩]
def gateData89 : Array RowGate := #[
  ⟨[14,14,14,10,10],0x3,0x8000000010,834⟩,
  ⟨[14,14,14,11,9],0x3,0x10,835⟩,
  ⟨[14,14,14,12,8],0x3,0x10,838⟩,
  ⟨[14,14,14,12,9],0x3,0x8000000010,839⟩,
  ⟨[14,14,14,13,7],0x3,0x10,843⟩,
  ⟨[14,14,14,13,8],0x3,0x8000000010,844⟩,
  ⟨[14,14,14,13,12],0x2,0x10000010,848⟩,
  ⟨[14,14,14,14,7],0x3,0x8000000010,850⟩,
  ⟨[14,14,14,14,11],0x2,0x10,854⟩,
  ⟨[15,10,10,10,10],0x4,0x10,754⟩,
  ⟨[15,11,10,10,10],0x4,0x4000000000010,755⟩,
  ⟨[15,11,11,10,10],0x4,0x4000000000010,756⟩,
  ⟨[15,11,11,11,9],0x4,0x10,757⟩,
  ⟨[15,11,11,11,10],0x3,0x10,758⟩,
  ⟨[15,11,11,11,11],0x3,0x10,759⟩,
  ⟨[15,12,10,10,10],0x4,0x4000000000010,760⟩]
def gateData90 : Array RowGate := #[
  ⟨[15,12,11,10,10],0x3,0x10,761⟩,
  ⟨[15,12,11,11,9],0x3,0x10,762⟩,
  ⟨[15,12,11,11,10],0x3,0x10,763⟩,
  ⟨[15,12,11,11,11],0x3,0x10,764⟩,
  ⟨[15,12,12,10,10],0x3,0x10,765⟩,
  ⟨[15,12,12,11,9],0x3,0x10,766⟩,
  ⟨[15,12,12,11,10],0x3,0x10,767⟩,
  ⟨[15,12,12,11,11],0x3,0x10,768⟩,
  ⟨[15,12,12,12,8],0x3,0x10,769⟩,
  ⟨[15,12,12,12,9],0x3,0x10,770⟩,
  ⟨[15,12,12,12,10],0x3,0x10,771⟩,
  ⟨[15,13,10,10,10],0x3,0x10,774⟩,
  ⟨[15,13,11,10,10],0x3,0x10,775⟩,
  ⟨[15,13,11,11,9],0x3,0x10,776⟩,
  ⟨[15,13,11,11,10],0x3,0x10,777⟩,
  ⟨[15,13,11,11,11],0x3,0x10,778⟩]
def gateData91 : Array RowGate := #[
  ⟨[15,13,12,10,10],0x3,0x10,779⟩,
  ⟨[15,13,12,11,9],0x3,0x10,780⟩,
  ⟨[15,13,12,11,10],0x3,0x10,781⟩,
  ⟨[15,13,12,12,8],0x3,0x10,783⟩,
  ⟨[15,13,12,12,9],0x3,0x10,784⟩,
  ⟨[15,13,13,10,10],0x3,0x8000000010,788⟩,
  ⟨[15,13,13,11,9],0x3,0x10,789⟩,
  ⟨[15,13,13,12,8],0x3,0x10,792⟩,
  ⟨[15,13,13,13,7],0x3,0x10,797⟩,
  ⟨[15,14,10,10,10],0x3,0x10,804⟩,
  ⟨[15,14,11,10,10],0x3,0x10,805⟩,
  ⟨[15,14,11,11,9],0x3,0x10,806⟩,
  ⟨[15,14,11,11,10],0x3,0x10,807⟩,
  ⟨[15,14,12,10,10],0x3,0x10,809⟩,
  ⟨[15,14,12,11,9],0x3,0x10,810⟩,
  ⟨[15,14,12,12,8],0x3,0x10,813⟩]
def gateData92 : Array RowGate := #[
  ⟨[15,15,10,10,10],0x3,0x10,858⟩,
  ⟨[15,15,11,10,10],0x3,0x10,859⟩,
  ⟨[15,15,11,11,9],0x3,0x10,860⟩,
  ⟨[16,10,10,10,10],0x4,0x10,754⟩,
  ⟨[16,11,10,10,10],0x4,0x4000000000010,755⟩,
  ⟨[16,11,11,10,10],0x3,0x10,756⟩,
  ⟨[16,11,11,11,9],0x3,0x10,757⟩,
  ⟨[16,11,11,11,10],0x3,0x10,758⟩,
  ⟨[16,12,10,10,10],0x3,0x10,760⟩,
  ⟨[16,12,11,10,10],0x3,0x10,761⟩,
  ⟨[16,12,11,11,9],0x3,0x10,762⟩,
  ⟨[16,13,10,10,10],0x3,0x10,774⟩,
  ⟨[17,10,10,10,10],0x4,0x10,754⟩,
  ⟨[10,10,10,10,10,10],0x3,0x8000000010,1279⟩,
  ⟨[11,10,10,10,10,10],0x3,0x8000000010,1279⟩,
  ⟨[11,11,10,10,10,10],0x3,0x8000000010,1280⟩]
def gateData93 : Array RowGate := #[
  ⟨[11,11,11,10,10,10],0x3,0x8000000010,1281⟩,
  ⟨[11,11,11,11,10,10],0x2,0x10,1282⟩,
  ⟨[11,11,11,11,11,9],0x3,0x8000000010,1283⟩,
  ⟨[11,11,11,11,11,10],0x2,0x10000010,1284⟩,
  ⟨[11,11,11,11,11,11],0x2,0x10,1285⟩,
  ⟨[12,10,10,10,10,10],0x3,0x8000000010,1279⟩,
  ⟨[12,11,10,10,10,10],0x3,0x8000000010,1280⟩,
  ⟨[12,11,11,10,10,10],0x3,0x8000000010,1281⟩,
  ⟨[12,11,11,11,10,10],0x2,0x10,1282⟩,
  ⟨[12,11,11,11,11,9],0x2,0x10,1283⟩,
  ⟨[12,11,11,11,11,10],0x2,0x10000010,1284⟩,
  ⟨[12,11,11,11,11,11],0x2,0x10000010,1285⟩,
  ⟨[12,12,10,10,10,10],0x3,0x8000000010,1286⟩,
  ⟨[12,12,11,10,10,10],0x2,0x10,1287⟩,
  ⟨[12,12,11,11,10,10],0x2,0x10,1288⟩,
  ⟨[12,12,11,11,11,9],0x2,0x10,1289⟩]
def gateData94 : Array RowGate := #[
  ⟨[12,12,11,11,11,10],0x2,0x10000010,1290⟩,
  ⟨[12,12,12,10,10,10],0x2,0x10,1292⟩,
  ⟨[12,12,12,11,10,10],0x2,0x10,1293⟩,
  ⟨[12,12,12,11,11,9],0x2,0x10,1294⟩,
  ⟨[13,10,10,10,10,10],0x3,0x220000000010,1279⟩,
  ⟨[13,11,10,10,10,10],0x3,0x8000000010,1280⟩,
  ⟨[13,11,11,10,10,10],0x2,0x10,1281⟩,
  ⟨[13,11,11,11,11,10],0x2,0x10000010,1284⟩,
  ⟨[13,12,10,10,10,10],0x2,0x10,1286⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 1513
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [164,164,164,164,164,164,164,164,164,164,2,183,183,183,183,183,183,183,183,2,199,199,199,199,199,199,199,2,212,212,212,212,212,2,222,222,222,222,2,229,229,2,233,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [557,557,557,557,557,557,98,628,628,628,628,98,692,692,692,98,737,98,98,98,98,98,98,98,98,98,98,98,98,3,636,636,636,636,113,697,697,113,739,113,113,113,113,113,113,113,113,113,113,113,113,3,701,701,129,129,129,129,129,129,129,129,129,129,129,129,3,146,146,146,146,146,146,146,146,146,146,146,3,165,165,165,165,165,165,165,165,165,3,184,184,184,184,184,184,184,184,3,200,200,200,200,200,200,3,213,213,213,213,213,3,223,223,223,3,230,230,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [1059,1059,1059,354,1162,1162,354,354,354,354,354,354,354,354,354,354,62,1182,398,398,398,398,398,398,398,398,398,398,62,454,454,454,454,454,454,454,454,62,523,523,523,523,523,523,523,62,601,601,601,601,601,62,674,674,674,674,62,728,728,62,753,62,62,62,62,62,62,62,62,62,62,62,62,4,1184,409,409,409,409,409,409,409,409,409,73,465,465,465,465,465,465,465,465,73,534,534,534,534,534,534,73,611,611,611,611,611,73,681,681,681,73,732,732,73,73,73,73,73,73,73,73,73,73,73,73,73,4,477,477,477,477,477,477,477,85,546,546,546,546,546,546,85,620,620,620,620,85,687,687,687,85,735,85,85,85,85,85,85,85,85,85,85,85,85,4,558,558,558,558,558,99,629,629,629,629,99,693,693,99,738,99,99,99,99,99,99,99,99,99,99,99,99,4,637,637,637,114,698,698,114,114,114,114,114,114,114,114,114,114,114,114,4,702,130,130,130,130,130,130,130,130,130,130,130,130,4,147,147,147,147,147,147,147,147,147,147,4,166,166,166,166,166,166,166,166,166,4,185,185,185,185,185,185,185,4,201,201,201,201,201,201,4,214,214,214,214,4,224,224,224,4,231,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [1348,1348,1348,1348,797,1396,1396,797,1464,797,797,797,797,797,797,797,797,257,1420,1420,827,827,827,827,827,827,827,827,827,257,881,881,881,881,881,881,881,257,968,968,968,968,968,968,257,1088,1088,1088,1088,257,1208,1208,1208,257,1270,257,257,257,257,257,257,257,257,257,257,257,38,1428,843,843,843,843,843,843,843,843,273,897,897,897,897,897,897,897,273,984,984,984,984,984,273,1104,1104,1104,1104,273,1221,1221,273,1275,273,273,273,273,273,273,273,273,273,273,38,921,921,921,921,921,921,297,1008,1008,1008,1008,1008,297,1126,1126,1126,297,1235,1235,297,297,297,297,297,297,297,297,297,297,297,38,1039,1039,1039,1039,330,1150,1150,1150,330,1246,330,330,330,330,330,330,330,330,330,330,38,1173,1173,374,1252,374,374,374,374,374,374,374,374,374,374,38,430,430,430,430,430,430,430,430,430,38,499,499,499,499,499,499,499,499,38,577,577,577,577,577,577,38,652,652,652,652,652,38,713,713,713,38,747,747,38,38,38,38,38,38,38,38,38,38,38,38,38,5,1431,850,850,850,850,850,850,850,850,280,904,904,904,904,904,904,280,991,991,991,991,991,280,1111,1111,1111,280,1225,1225,280,280,280,280,280,280,280,280,280,280,280,45,928,928,928,928,928,928,304,1015,1015,1015,1015,304,1132,1132,1132,304,1238,304,304,304,304,304,304,304,304,304,304,45,1046,1046,1046,1046,337,1155,1155,337,1248,337,337,337,337,337,337,337,337,337,337,45,1177,1177,381,381,381,381,381,381,381,381,381,381,45,437,437,437,437,437,437,437,437,437,45,506,506,506,506,506,506,506,45,584,584,584,584,584,584,45,659,659,659,659,45,719,719,719,45,750,45,45,45,45,45,45,45,45,45,45,45,45,45,5,936,936,936,936,936,312,1023,1023,1023,1023,312,1137,1137,312,1240,312,312,312,312,312,312,312,312,312,312,53,1053,1053,1053,345,1159,1159,345,345,345,345,345,345,345,345,345,345,53,1180,389,389,389,389,389,389,389,389,389,389,53,445,445,445,445,445,445,445,445,53,514,514,514,514,514,514,514,53,592,592,592,592,592,53,667,667,667,667,53,724,724,53,752,53,53,53,53,53,53,53,53,53,53,53,53,5,1060,1060,1060,355,1163,355,355,355,355,355,355,355,355,355,355,63,1183,399,399,399,399,399,399,399,399,399,63,455,455,455,455,455,455,455,455,63,524,524,524,524,524,524,63,602,602,602,602,602,63,675,675,675,63,729,729,63,63,63,63,63,63,63,63,63,63,63,63,63,5,410,410,410,410,410,410,410,410,410,74,466,466,466,466,466,466,466,74,535,535,535,535,535,535,74,612,612,612,612,74,682,682,682,74,733,74,74,74,74,74,74,74,74,74,74,74,74,5,478,478,478,478,478,478,478,86,547,547,547,547,547,86,621,621,621,621,86,688,688,86,736,86,86,86,86,86,86,86,86,86,86,86,86,5,559,559,559,559,559,100,630,630,630,100,694,694,100,100,100,100,100,100,100,100,100,100,100,100,5,638,638,638,115,699,115,115,115,115,115,115,115,115,115,115,115,115,5,703,131,131,131,131,131,131,131,131,131,131,131,5,148,148,148,148,148,148,148,148,148,148,5,167,167,167,167,167,167,167,167,5,186,186,186,186,186,186,186,5,202,202,202,202,202,5,215,215,215,215,5,225,225,5,232,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [1301,1301,1301,1301,1301,1301,769,1321,1321,1321,1321,1321,769,1369,1369,1369,769,1448,1448,769,769,769,769,769,769,769,769,769,243,1335,1335,1335,1335,783,1383,1383,1383,783,1459,783,783,783,783,783,783,783,783,783,243,1409,1409,813,1471,813,813,813,813,813,813,813,813,243,867,867,867,867,867,867,867,867,243,954,954,954,954,954,954,243,1074,1074,1074,1074,1074,243,1194,1194,1194,243,1262,1262,243,243,243,243,243,243,243,243,243,243,243,33,1343,1343,1343,1343,792,1391,1391,792,1463,792,792,792,792,792,792,792,792,252,1417,1417,822,822,822,822,822,822,822,822,822,252,876,876,876,876,876,876,876,252,963,963,963,963,963,963,252,1083,1083,1083,1083,252,1203,1203,1203,252,1268,252,252,252,252,252,252,252,252,252,252,252,33,1426,838,838,838,838,838,838,838,838,268,892,892,892,892,892,892,892,268,979,979,979,979,979,268,1099,1099,1099,1099,268,1217,1217,268,1274,268,268,268,268,268,268,268,268,268,268,33,916,916,916,916,916,916,292,1003,1003,1003,1003,1003,292,1121,1121,1121,292,1232,1232,292,292,292,292,292,292,292,292,292,292,292,33,1034,1034,1034,1034,325,1145,1145,1145,325,1244,325,325,325,325,325,325,325,325,325,325,33,1169,1169,369,1251,369,369,369,369,369,369,369,369,369,369,33,425,425,425,425,425,425,425,425,425,33,494,494,494,494,494,494,494,494,33,572,572,572,572,572,572,33,647,647,647,647,647,33,708,708,708,33,744,744,33,33,33,33,33,33,33,33,33,33,33,33,33,6,1349,1349,1349,798,1397,1397,798,798,798,798,798,798,798,798,798,258,1421,828,828,828,828,828,828,828,828,258,882,882,882,882,882,882,882,258,969,969,969,969,969,258,1089,1089,1089,1089,258,1209,1209,258,1271,258,258,258,258,258,258,258,258,258,258,39,1429,844,844,844,844,844,844,844,844,274,898,898,898,898,898,898,274,985,985,985,985,985,274,1105,1105,1105,274,1222,1222,274,274,274,274,274,274,274,274,274,274,274,39,922,922,922,922,922,922,298,1009,1009,1009,1009,298,1127,1127,1127,298,1236,298,298,298,298,298,298,298,298,298,298,39,1040,1040,1040,1040,331,1151,1151,331,1247,331,331,331,331,331,331,331,331,331,331,39,1174,1174,375,375,375,375,375,375,375,375,375,375,39,431,431,431,431,431,431,431,431,431,39,500,500,500,500,500,500,500,39,578,578,578,578,578,578,39,653,653,653,653,39,714,714,714,39,748,39,39,39,39,39,39,39,39,39,39,39,39,39,6,851,851,851,851,851,851,851,281,905,905,905,905,905,905,281,992,992,992,992,281,1112,1112,1112,281,1226,281,281,281,281,281,281,281,281,281,281,46,929,929,929,929,929,305,1016,1016,1016,1016,305,1133,1133,305,1239,305,305,305,305,305,305,305,305,305,305,46,1047,1047,1047,338,1156,1156,338,338,338,338,338,338,338,338,338,338,46,1178,382,382,382,382,382,382,382,382,382,382,46,438,438,438,438,438,438,438,438,46,507,507,507,507,507,507,507,46,585,585,585,585,585,46,660,660,660,660,46,720,720,46,751,46,46,46,46,46,46,46,46,46,46,46,46,6,937,937,937,937,937,313,1024,1024,1024,313,1138,1138,313,313,313,313,313,313,313,313,313,313,54,1054,1054,1054,346,1160,346,346,346,346,346,346,346,346,346,346,54,1181,390,390,390,390,390,390,390,390,390,54,446,446,446,446,446,446,446,446,54,515,515,515,515,515,515,54,593,593,593,593,593,54,668,668,668,54,725,725,54,54,54,54,54,54,54,54,54,54,54,54,54,6,1061,1061,356,1164,356,356,356,356,356,356,356,356,356,64,400,400,400,400,400,400,400,400,400,64,456,456,456,456,456,456,456,64,525,525,525,525,525,525,64,603,603,603,603,64,676,676,676,64,730,64,64,64,64,64,64,64,64,64,64,64,64,6,411,411,411,411,411,411,411,411,75,467,467,467,467,467,467,467,75,536,536,536,536,536,75,613,613,613,613,75,683,683,75,734,75,75,75,75,75,75,75,75,75,75,75,75,6,479,479,479,479,479,479,87,548,548,548,548,548,87,622,622,622,87,689,689,87,87,87,87,87,87,87,87,87,87,87,87,6,560,560,560,560,101,631,631,631,101,695,101,101,101,101,101,101,101,101,101,101,101,101,6,639,639,116,700,116,116,116,116,116,116,116,116,116,116,116,6,132,132,132,132,132,132,132,132,132,132,132,6,149,149,149,149,149,149,149,149,149,6,168,168,168,168,168,168,168,168,6,187,187,187,187,187,187,6,203,203,203,203,203,6,216,216,216,6,226,226,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [1490,1490,1490,1283,1497,1497,1283,1283,1283,1283,1283,1283,1283,1283,757,1503,1289,1289,1289,1289,1289,1289,1289,757,1309,1309,1309,1309,1309,1309,757,1357,1357,1357,1357,757,1436,1436,1436,757,1478,757,757,757,757,757,757,757,757,757,236,1507,1294,1294,1294,1294,1294,1294,1294,762,1314,1314,1314,1314,1314,762,1362,1362,1362,1362,762,1441,1441,762,1482,762,762,762,762,762,762,762,762,762,236,1328,1328,1328,1328,1328,776,1376,1376,1376,776,1453,1453,776,776,776,776,776,776,776,776,776,236,1402,1402,1402,806,1467,806,806,806,806,806,806,806,806,806,236,1474,860,860,860,860,860,860,860,860,236,947,947,947,947,947,947,947,236,1067,1067,1067,1067,1067,236,1187,1187,1187,1187,236,1255,1255,236,1278,236,236,236,236,236,236,236,236,236,236,236,30,1298,1298,1298,1298,1298,1298,766,1318,1318,1318,1318,1318,766,1366,1366,1366,766,1445,1445,766,766,766,766,766,766,766,766,766,240,1332,1332,1332,1332,780,1380,1380,1380,780,1457,780,780,780,780,780,780,780,780,780,240,1406,1406,810,1470,810,810,810,810,810,810,810,810,240,864,864,864,864,864,864,864,864,240,951,951,951,951,951,951,240,1071,1071,1071,1071,1071,240,1191,1191,1191,240,1259,1259,240,240,240,240,240,240,240,240,240,240,240,30,1340,1340,1340,1340,789,1388,1388,789,1462,789,789,789,789,789,789,789,789,249,1414,1414,819,819,819,819,819,819,819,819,819,249,873,873,873,873,873,873,873,249,960,960,960,960,960,960,249,1080,1080,1080,1080,249,1200,1200,1200,249,1266,249,249,249,249,249,249,249,249,249,249,249,30,1425,835,835,835,835,835,835,835,835,265,889,889,889,889,889,889,889,265,976,976,976,976,976,265,1096,1096,1096,1096,265,1214,1214,265,1273,265,265,265,265,265,265,265,265,265,265,30,913,913,913,913,913,913,289,1000,1000,1000,1000,1000,289,1118,1118,1118,289,1229,1229,289,289,289,289,289,289,289,289,289,289,289,30,1031,1031,1031,1031,322,1142,1142,1142,322,1242,322,322,322,322,322,322,322,322,322,322,30,1166,1166,366,1250,366,366,366,366,366,366,366,366,366,366,30,422,422,422,422,422,422,422,422,422,30,491,491,491,491,491,491,491,491,30,569,569,569,569,569,569,30,644,644,644,644,644,30,705,705,705,30,741,741,30,30,30,30,30,30,30,30,30,30,30,30,30,7,1302,1302,1302,1302,1302,1302,770,1322,1322,1322,1322,770,1370,1370,1370,770,1449,770,770,770,770,770,770,770,770,770,244,1336,1336,1336,1336,784,1384,1384,784,1460,784,784,784,784,784,784,784,784,244,1410,1410,814,814,814,814,814,814,814,814,814,244,868,868,868,868,868,868,868,244,955,955,955,955,955,955,244,1075,1075,1075,1075,244,1195,1195,1195,244,1263,244,244,244,244,244,244,244,244,244,244,244,34,1344,1344,1344,793,1392,1392,793,793,793,793,793,793,793,793,793,253,1418,823,823,823,823,823,823,823,823,253,877,877,877,877,877,877,877,253,964,964,964,964,964,253,1084,1084,1084,1084,253,1204,1204,253,1269,253,253,253,253,253,253,253,253,253,253,34,1427,839,839,839,839,839,839,839,839,269,893,893,893,893,893,893,269,980,980,980,980,980,269,1100,1100,1100,269,1218,1218,269,269,269,269,269,269,269,269,269,269,269,34,917,917,917,917,917,917,293,1004,1004,1004,1004,293,1122,1122,1122,293,1233,293,293,293,293,293,293,293,293,293,293,34,1035,1035,1035,1035,326,1146,1146,326,1245,326,326,326,326,326,326,326,326,326,326,34,1170,1170,370,370,370,370,370,370,370,370,370,370,34,426,426,426,426,426,426,426,426,426,34,495,495,495,495,495,495,495,34,573,573,573,573,573,573,34,648,648,648,648,34,709,709,709,34,745,34,34,34,34,34,34,34,34,34,34,34,34,34,7,1350,1350,1350,799,1398,799,799,799,799,799,799,799,799,259,1422,829,829,829,829,829,829,829,829,259,883,883,883,883,883,883,259,970,970,970,970,970,259,1090,1090,1090,259,1210,1210,259,259,259,259,259,259,259,259,259,259,259,40,845,845,845,845,845,845,845,275,899,899,899,899,899,899,275,986,986,986,986,275,1106,1106,1106,275,1223,275,275,275,275,275,275,275,275,275,275,40,923,923,923,923,923,299,1010,1010,1010,1010,299,1128,1128,299,1237,299,299,299,299,299,299,299,299,299,299,40,1041,1041,1041,332,1152,1152,332,332,332,332,332,332,332,332,332,332,40,1175,376,376,376,376,376,376,376,376,376,376,40,432,432,432,432,432,432,432,432,40,501,501,501,501,501,501,501,40,579,579,579,579,579,40,654,654,654,654,40,715,715,40,749,40,40,40,40,40,40,40,40,40,40,40,40,7,852,852,852,852,852,852,852,282,906,906,906,906,906,282,993,993,993,993,282,1113,1113,282,1227,282,282,282,282,282,282,282,282,282,282,47,930,930,930,930,930,306,1017,1017,1017,306,1134,1134,306,306,306,306,306,306,306,306,306,306,47,1048,1048,1048,339,1157,339,339,339,339,339,339,339,339,339,339,47,1179,383,383,383,383,383,383,383,383,383,47,439,439,439,439,439,439,439,439,47,508,508,508,508,508,508,47,586,586,586,586,586,47,661,661,661,47,721,721,47,47,47,47,47,47,47,47,47,47,47,47,47,7,938,938,938,938,314,1025,1025,1025,314,1139,314,314,314,314,314,314,314,314,314,314,55,1055,1055,347,1161,347,347,347,347,347,347,347,347,347,55,391,391,391,391,391,391,391,391,391,55,447,447,447,447,447,447,447,55,516,516,516,516,516,516,55,594,594,594,594,55,669,669,669,55,726,55,55,55,55,55,55,55,55,55,55,55,55,7,1062,1062,357,357,357,357,357,357,357,357,357,357,65,401,401,401,401,401,401,401,401,65,457,457,457,457,457,457,457,65,526,526,526,526,526,65,604,604,604,604,65,677,677,65,731,65,65,65,65,65,65,65,65,65,65,65,65,7,412,412,412,412,412,412,412,412,76,468,468,468,468,468,468,76,537,537,537,537,537,76,614,614,614,76,684,684,76,76,76,76,76,76,76,76,76,76,76,76,7,480,480,480,480,480,480,88,549,549,549,549,88,623,623,623,88,690,88,88,88,88,88,88,88,88,88,88,88,88,7,561,561,561,561,102,632,632,102,696,102,102,102,102,102,102,102,102,102,102,102,7,640,640,117,117,117,117,117,117,117,117,117,117,117,117,7,133,133,133,133,133,133,133,133,133,133,7,150,150,150,150,150,150,150,150,150,7,169,169,169,169,169,169,169,7,188,188,188,188,188,188,7,204,204,204,204,7,217,217,217,7,227,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [0,1485,1485,1485,1485,1485,1485,1279,1486,1486,1486,1486,1486,1279,1493,1493,1493,1279,1508,1508,1279,1279,1279,1279,1279,1279,1279,1279,754,1487,1487,1487,1487,1280,1494,1494,1494,1280,1509,1280,1280,1280,1280,1280,1280,1280,1280,754,1500,1500,1286,1512,1286,1286,1286,1286,1286,1286,1286,754,1306,1306,1306,1306,1306,1306,1306,754,1354,1354,1354,1354,1354,754,1433,1433,1433,1433,754,1475,1475,754,1484,754,754,754,754,754,754,754,754,754,234,1488,1488,1488,1488,1281,1495,1495,1281,1510,1281,1281,1281,1281,1281,1281,1281,755,1501,1501,1287,1287,1287,1287,1287,1287,1287,1287,755,1307,1307,1307,1307,1307,1307,755,1355,1355,1355,1355,1355,755,1434,1434,1434,755,1476,1476,755,755,755,755,755,755,755,755,755,755,234,1505,1292,1292,1292,1292,1292,1292,1292,760,1312,1312,1312,1312,1312,1312,760,1360,1360,1360,1360,760,1439,1439,1439,760,1480,760,760,760,760,760,760,760,760,760,234,1326,1326,1326,1326,1326,774,1374,1374,1374,1374,774,1451,1451,774,1483,774,774,774,774,774,774,774,774,774,234,1400,1400,1400,804,1465,1465,804,804,804,804,804,804,804,804,804,234,1472,858,858,858,858,858,858,858,858,858,234,945,945,945,945,945,945,945,234,1065,1065,1065,1065,1065,1065,234,1185,1185,1185,1185,234,1253,1253,1253,234,1276,234,234,234,234,234,234,234,234,234,234,234,29,1489,1489,1511,1282,1496,1496,1282,1282,1282,1282,1282,1282,1282,1282,756,1502,1288,1288,1288,1288,1288,1288,1288,756,1308,1308,1308,1308,1308,1308,756,1356,1356,1356,1356,756,1435,1435,1435,756,1477,756,756,756,756,756,756,756,756,756,235,1506,1293,1293,1293,1293,1293,1293,1293,761,1313,1313,1313,1313,1313,761,1361,1361,1361,1361,761,1440,1440,761,1481,761,761,761,761,761,761,761,761,761,235,1327,1327,1327,1327,1327,775,1375,1375,1375,775,1452,1452,775,775,775,775,775,775,775,775,775,235,1401,1401,1401,805,1466,805,805,805,805,805,805,805,805,805,235,1473,859,859,859,859,859,859,859,859,235,946,946,946,946,946,946,946,235,1066,1066,1066,1066,1066,235,1186,1186,1186,1186,235,1254,1254,235,1277,235,235,235,235,235,235,235,235,235,235,235,29,1297,1297,1297,1297,1297,1297,765,1317,1317,1317,1317,1317,765,1365,1365,1365,765,1444,1444,765,765,765,765,765,765,765,765,765,239,1331,1331,1331,1331,779,1379,1379,1379,779,1456,779,779,779,779,779,779,779,779,779,239,1405,1405,809,1469,809,809,809,809,809,809,809,809,239,863,863,863,863,863,863,863,863,239,950,950,950,950,950,950,239,1070,1070,1070,1070,1070,239,1190,1190,1190,239,1258,1258,239,239,239,239,239,239,239,239,239,239,239,29,1339,1339,1339,1339,788,1387,1387,788,1461,788,788,788,788,788,788,788,788,248,1413,1413,818,818,818,818,818,818,818,818,818,248,872,872,872,872,872,872,872,248,959,959,959,959,959,959,248,1079,1079,1079,1079,248,1199,1199,1199,248,1265,248,248,248,248,248,248,248,248,248,248,248,29,1424,834,834,834,834,834,834,834,834,264,888,888,888,888,888,888,888,264,975,975,975,975,975,264,1095,1095,1095,1095,264,1213,1213,264,1272,264,264,264,264,264,264,264,264,264,264,29,912,912,912,912,912,912,288,999,999,999,999,999,288,1117,1117,1117,288,1228,1228,288,288,288,288,288,288,288,288,288,288,288,29,1030,1030,1030,1030,321,1141,1141,1141,321,1241,321,321,321,321,321,321,321,321,321,321,29,1165,1165,365,1249,365,365,365,365,365,365,365,365,365,365,29,421,421,421,421,421,421,421,421,421,29,490,490,490,490,490,490,490,490,29,568,568,568,568,568,568,29,643,643,643,643,643,29,704,704,704,29,740,740,29,29,29,29,29,29,29,29,29,29,29,29,29,8,1491,1491,1491,1284,1498,1284,1284,1284,1284,1284,1284,1284,758,1504,1290,1290,1290,1290,1290,1290,1290,758,1310,1310,1310,1310,1310,758,1358,1358,1358,1358,758,1437,1437,758,1479,758,758,758,758,758,758,758,758,758,237,1295,1295,1295,1295,1295,1295,763,1315,1315,1315,1315,1315,763,1363,1363,1363,763,1442,1442,763,763,763,763,763,763,763,763,763,237,1329,1329,1329,1329,777,1377,1377,1377,777,1454,777,777,777,777,777,777,777,777,777,237,1403,1403,807,1468,807,807,807,807,807,807,807,807,237,861,861,861,861,861,861,861,861,237,948,948,948,948,948,948,237,1068,1068,1068,1068,1068,237,1188,1188,1188,237,1256,1256,237,237,237,237,237,237,237,237,237,237,237,31,1299,1299,1299,1299,1299,1299,767,1319,1319,1319,1319,767,1367,1367,1367,767,1446,767,767,767,767,767,767,767,767,767,241,1333,1333,1333,1333,781,1381,1381,781,1458,781,781,781,781,781,781,781,781,241,1407,1407,811,811,811,811,811,811,811,811,811,241,865,865,865,865,865,865,865,241,952,952,952,952,952,952,241,1072,1072,1072,1072,241,1192,1192,1192,241,1260,241,241,241,241,241,241,241,241,241,241,241,31,1341,1341,1341,790,1389,1389,790,790,790,790,790,790,790,790,790,250,1415,820,820,820,820,820,820,820,820,250,874,874,874,874,874,874,874,250,961,961,961,961,961,250,1081,1081,1081,1081,250,1201,1201,250,1267,250,250,250,250,250,250,250,250,250,250,31,1432,836,836,836,836,836,836,836,836,266,890,890,890,890,890,890,266,977,977,977,977,977,266,1097,1097,1097,266,1215,1215,266,266,266,266,266,266,266,266,266,266,266,31,914,914,914,914,914,914,290,1001,1001,1001,1001,290,1119,1119,1119,290,1230,290,290,290,290,290,290,290,290,290,290,31,1032,1032,1032,1032,323,1143,1143,323,1243,323,323,323,323,323,323,323,323,323,323,31,1167,1167,367,367,367,367,367,367,367,367,367,367,31,423,423,423,423,423,423,423,423,423,31,492,492,492,492,492,492,492,31,570,570,570,570,570,570,31,645,645,645,645,31,706,706,706,31,742,31,31,31,31,31,31,31,31,31,31,31,31,31,8,1303,1303,1303,1303,1303,771,1323,1323,1323,1323,771,1371,1371,771,1450,771,771,771,771,771,771,771,771,245,1337,1337,1337,785,1385,1385,785,785,785,785,785,785,785,785,785,245,1411,815,815,815,815,815,815,815,815,245,869,869,869,869,869,869,869,245,956,956,956,956,956,245,1076,1076,1076,1076,245,1196,1196,245,1264,245,245,245,245,245,245,245,245,245,245,35,1345,1345,1345,794,1393,794,794,794,794,794,794,794,794,254,1430,824,824,824,824,824,824,824,824,254,878,878,878,878,878,878,254,965,965,965,965,965,254,1085,1085,1085,254,1205,1205,254,254,254,254,254,254,254,254,254,254,254,35,840,840,840,840,840,840,840,270,894,894,894,894,894,894,270,981,981,981,981,270,1101,1101,1101,270,1219,270,270,270,270,270,270,270,270,270,270,35,918,918,918,918,918,294,1005,1005,1005,1005,294,1123,1123,294,1234,294,294,294,294,294,294,294,294,294,294,35,1036,1036,1036,327,1147,1147,327,327,327,327,327,327,327,327,327,327,35,1171,371,371,371,371,371,371,371,371,371,371,35,427,427,427,427,427,427,427,427,35,496,496,496,496,496,496,496,35,574,574,574,574,574,35,649,649,649,649,35,710,710,35,746,35,35,35,35,35,35,35,35,35,35,35,35,8,1353,1399,800,1423,800,800,800,800,800,800,800,800,260,830,830,830,830,830,830,830,260,884,884,884,884,884,884,260,971,971,971,971,260,1091,1091,1091,260,1211,260,260,260,260,260,260,260,260,260,260,41,846,846,846,846,846,846,846,276,900,900,900,900,900,276,987,987,987,987,276,1107,1107,276,1224,276,276,276,276,276,276,276,276,276,276,41,924,924,924,924,924,300,1011,1011,1011,300,1129,1129,300,300,300,300,300,300,300,300,300,300,41,1042,1042,1042,333,1153,333,333,333,333,333,333,333,333,333,333,41,1176,377,377,377,377,377,377,377,377,377,41,433,433,433,433,433,433,433,433,41,502,502,502,502,502,502,41,580,580,580,580,580,41,655,655,655,41,716,716,41,41,41,41,41,41,41,41,41,41,41,41,41,8,853,853,853,853,853,853,283,907,907,907,907,907,283,994,994,994,283,1114,1114,283,283,283,283,283,283,283,283,283,283,48,931,931,931,931,307,1018,1018,1018,307,1135,307,307,307,307,307,307,307,307,307,307,48,1049,1049,340,1158,340,340,340,340,340,340,340,340,340,48,384,384,384,384,384,384,384,384,384,48,440,440,440,440,440,440,440,48,509,509,509,509,509,509,48,587,587,587,587,48,662,662,662,48,722,48,48,48,48,48,48,48,48,48,48,48,48,8,939,939,939,939,315,1026,1026,315,1140,315,315,315,315,315,315,315,315,315,56,1056,1056,348,348,348,348,348,348,348,348,348,348,56,392,392,392,392,392,392,392,392,56,448,448,448,448,448,448,448,56,517,517,517,517,517,56,595,595,595,595,56,670,670,56,727,56,56,56,56,56,56,56,56,56,56,56,56,8,1063,358,358,358,358,358,358,358,358,358,66,402,402,402,402,402,402,402,402,66,458,458,458,458,458,458,66,527,527,527,527,527,66,605,605,605,66,678,678,66,66,66,66,66,66,66,66,66,66,66,66,8,413,413,413,413,413,413,413,77,469,469,469,469,469,469,77,538,538,538,538,77,615,615,615,77,685,77,77,77,77,77,77,77,77,77,77,77,77,8,481,481,481,481,481,89,550,550,550,550,89,624,624,89,691,89,89,89,89,89,89,89,89,89,89,89,8,562,562,562,103,633,633,103,103,103,103,103,103,103,103,103,103,103,103,8,641,118,118,118,118,118,118,118,118,118,118,118,8,134,134,134,134,134,134,134,134,134,134,8,151,151,151,151,151,151,151,151,8,170,170,170,170,170,170,170,8,189,189,189,189,189,8,205,205,205,205,8,218,218,8,228,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [1492,1492,1285,1499,1285,1285,1285,1285,1285,1285,1285,759,1291,1291,1291,1291,1291,1291,759,1311,1311,1311,1311,1311,759,1359,1359,1359,759,1438,1438,759,759,759,759,759,759,759,759,759,238,1296,1296,1296,1296,1296,1296,764,1316,1316,1316,1316,764,1364,1364,1364,764,1443,764,764,764,764,764,764,764,764,764,238,1330,1330,1330,1330,778,1378,1378,778,1455,778,778,778,778,778,778,778,778,238,1404,1404,808,808,808,808,808,808,808,808,808,238,862,862,862,862,862,862,862,238,949,949,949,949,949,949,238,1069,1069,1069,1069,238,1189,1189,1189,238,1257,238,238,238,238,238,238,238,238,238,238,238,32,1300,1300,1300,1300,1300,768,1320,1320,1320,1320,768,1368,1368,768,1447,768,768,768,768,768,768,768,768,242,1334,1334,1334,782,1382,1382,782,782,782,782,782,782,782,782,782,242,1408,812,812,812,812,812,812,812,812,242,866,866,866,866,866,866,866,242,953,953,953,953,953,242,1073,1073,1073,1073,242,1193,1193,242,1261,242,242,242,242,242,242,242,242,242,242,32,1342,1342,1342,791,1390,791,791,791,791,791,791,791,791,251,1416,821,821,821,821,821,821,821,821,251,875,875,875,875,875,875,251,962,962,962,962,962,251,1082,1082,1082,251,1202,1202,251,251,251,251,251,251,251,251,251,251,251,32,837,837,837,837,837,837,837,267,891,891,891,891,891,891,267,978,978,978,978,267,1098,1098,1098,267,1216,267,267,267,267,267,267,267,267,267,267,32,915,915,915,915,915,291,1002,1002,1002,1002,291,1120,1120,291,1231,291,291,291,291,291,291,291,291,291,291,32,1033,1033,1033,324,1144,1144,324,324,324,324,324,324,324,324,324,324,32,1168,368,368,368,368,368,368,368,368,368,368,32,424,424,424,424,424,424,424,424,32,493,493,493,493,493,493,493,32,571,571,571,571,571,32,646,646,646,646,32,707,707,32,743,32,32,32,32,32,32,32,32,32,32,32,32,9,1304,1304,1304,1304,1304,772,1324,1324,1324,772,1372,1372,772,772,772,772,772,772,772,772,772,246,1338,1338,1338,786,1386,786,786,786,786,786,786,786,786,246,1412,816,816,816,816,816,816,816,816,246,870,870,870,870,870,870,246,957,957,957,957,957,246,1077,1077,1077,246,1197,1197,246,246,246,246,246,246,246,246,246,246,246,36,1346,1346,795,1394,795,795,795,795,795,795,795,795,255,825,825,825,825,825,825,825,255,879,879,879,879,879,879,255,966,966,966,966,255,1086,1086,1086,255,1206,255,255,255,255,255,255,255,255,255,255,36,841,841,841,841,841,841,841,271,895,895,895,895,895,271,982,982,982,982,271,1102,1102,271,1220,271,271,271,271,271,271,271,271,271,271,36,919,919,919,919,919,295,1006,1006,1006,295,1124,1124,295,295,295,295,295,295,295,295,295,295,36,1037,1037,1037,328,1148,328,328,328,328,328,328,328,328,328,328,36,1172,372,372,372,372,372,372,372,372,372,36,428,428,428,428,428,428,428,428,36,497,497,497,497,497,497,36,575,575,575,575,575,36,650,650,650,36,711,711,36,36,36,36,36,36,36,36,36,36,36,36,36,9,1351,1351,801,801,801,801,801,801,801,801,261,831,831,831,831,831,831,831,261,885,885,885,885,885,261,972,972,972,972,261,1092,1092,261,1212,261,261,261,261,261,261,261,261,261,261,42,847,847,847,847,847,847,277,901,901,901,901,901,277,988,988,988,277,1108,1108,277,277,277,277,277,277,277,277,277,277,42,925,925,925,925,301,1012,1012,1012,301,1130,301,301,301,301,301,301,301,301,301,301,42,1043,1043,334,1154,334,334,334,334,334,334,334,334,334,42,378,378,378,378,378,378,378,378,378,42,434,434,434,434,434,434,434,42,503,503,503,503,503,503,42,581,581,581,581,42,656,656,656,42,717,42,42,42,42,42,42,42,42,42,42,42,42,9,854,854,854,854,854,854,284,908,908,908,908,284,995,995,995,284,1115,284,284,284,284,284,284,284,284,284,284,49,932,932,932,932,308,1019,1019,308,1136,308,308,308,308,308,308,308,308,308,49,1050,1050,341,341,341,341,341,341,341,341,341,341,49,385,385,385,385,385,385,385,385,49,441,441,441,441,441,441,441,49,510,510,510,510,510,49,588,588,588,588,49,663,663,49,723,49,49,49,49,49,49,49,49,49,49,49,49,9,940,940,940,316,1027,1027,316,316,316,316,316,316,316,316,316,316,57,1057,349,349,349,349,349,349,349,349,349,57,393,393,393,393,393,393,393,393,57,449,449,449,449,449,449,57,518,518,518,518,518,57,596,596,596,57,671,671,57,57,57,57,57,57,57,57,57,57,57,57,9,1064,359,359,359,359,359,359,359,359,359,67,403,403,403,403,403,403,403,67,459,459,459,459,459,459,67,528,528,528,528,67,606,606,606,67,679,67,67,67,67,67,67,67,67,67,67,67,67,9,414,414,414,414,414,414,414,78,470,470,470,470,470,78,539,539,539,539,78,616,616,78,686,78,78,78,78,78,78,78,78,78,78,78,9,482,482,482,482,482,90,551,551,551,90,625,625,90,90,90,90,90,90,90,90,90,90,90,90,9,563,563,563,104,634,104,104,104,104,104,104,104,104,104,104,104,9,642,119,119,119,119,119,119,119,119,119,119,119,9,135,135,135,135,135,135,135,135,135,9,152,152,152,152,152,152,152,152,9,171,171,171,171,171,171,9,190,190,190,190,190,9,206,206,206,9,219,219,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [1305,1305,1305,1305,773,1325,1325,1325,773,1373,773,773,773,773,773,773,773,773,247,1347,1395,787,1419,787,787,787,787,787,787,787,787,247,817,817,817,817,817,817,817,247,871,871,871,871,871,871,247,958,958,958,958,247,1078,1078,1078,247,1198,247,247,247,247,247,247,247,247,247,247,37,1347,1347,796,796,796,796,796,796,796,796,256,826,826,826,826,826,826,826,256,880,880,880,880,880,256,967,967,967,967,256,1087,1087,256,1207,256,256,256,256,256,256,256,256,256,256,37,842,842,842,842,842,842,272,896,896,896,896,896,272,983,983,983,272,1103,1103,272,272,272,272,272,272,272,272,272,272,37,920,920,920,920,296,1007,1007,1007,296,1125,296,296,296,296,296,296,296,296,296,296,37,1038,1038,329,1149,329,329,329,329,329,329,329,329,329,37,373,373,373,373,373,373,373,373,373,37,429,429,429,429,429,429,429,37,498,498,498,498,498,498,37,576,576,576,576,37,651,651,651,37,712,37,37,37,37,37,37,37,37,37,37,37,37,10,1352,802,802,802,802,802,802,802,802,262,832,832,832,832,832,832,262,886,886,886,886,886,262,973,973,973,262,1093,1093,262,262,262,262,262,262,262,262,262,262,43,848,848,848,848,848,848,278,902,902,902,902,278,989,989,989,278,1109,278,278,278,278,278,278,278,278,278,278,43,926,926,926,926,302,1013,1013,302,1131,302,302,302,302,302,302,302,302,302,43,1044,1044,335,335,335,335,335,335,335,335,335,335,43,379,379,379,379,379,379,379,379,43,435,435,435,435,435,435,435,43,504,504,504,504,504,43,582,582,582,582,43,657,657,43,718,43,43,43,43,43,43,43,43,43,43,43,43,10,855,855,855,855,855,285,909,909,909,909,285,996,996,285,1116,285,285,285,285,285,285,285,285,285,50,933,933,933,309,1020,1020,309,309,309,309,309,309,309,309,309,309,50,1051,342,342,342,342,342,342,342,342,342,50,386,386,386,386,386,386,386,386,50,442,442,442,442,442,442,50,511,511,511,511,511,50,589,589,589,50,664,664,50,50,50,50,50,50,50,50,50,50,50,50,10,941,941,941,317,1028,317,317,317,317,317,317,317,317,317,58,1058,350,350,350,350,350,350,350,350,350,58,394,394,394,394,394,394,394,58,450,450,450,450,450,450,58,519,519,519,519,58,597,597,597,58,672,58,58,58,58,58,58,58,58,58,58,58,58,10,360,360,360,360,360,360,360,360,68,404,404,404,404,404,404,404,68,460,460,460,460,460,68,529,529,529,529,68,607,607,68,680,68,68,68,68,68,68,68,68,68,68,68,10,415,415,415,415,415,415,79,471,471,471,471,471,79,540,540,540,79,617,617,79,79,79,79,79,79,79,79,79,79,79,79,10,483,483,483,483,91,552,552,552,91,626,91,91,91,91,91,91,91,91,91,91,91,10,564,564,105,635,105,105,105,105,105,105,105,105,105,105,105,10,120,120,120,120,120,120,120,120,120,120,10,136,136,136,136,136,136,136,136,136,10,153,153,153,153,153,153,153,10,172,172,172,172,172,172,10,191,191,191,191,10,207,207,207,10,220,10,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [1353,803,803,803,803,803,803,803,263,833,833,833,833,833,833,263,887,887,887,887,263,974,974,974,263,1094,263,263,263,263,263,263,263,263,263,263,44,849,849,849,849,849,279,903,903,903,903,279,990,990,279,1110,279,279,279,279,279,279,279,279,279,44,927,927,927,303,1014,1014,303,303,303,303,303,303,303,303,303,303,44,1045,336,336,336,336,336,336,336,336,336,44,380,380,380,380,380,380,380,380,44,436,436,436,436,436,436,44,505,505,505,505,505,44,583,583,583,44,658,658,44,44,44,44,44,44,44,44,44,44,44,44,11,856,856,856,856,856,286,910,910,910,286,997,997,286,286,286,286,286,286,286,286,286,286,51,934,934,934,310,1021,310,310,310,310,310,310,310,310,310,51,1052,343,343,343,343,343,343,343,343,343,51,387,387,387,387,387,387,387,51,443,443,443,443,443,443,51,512,512,512,512,51,590,590,590,51,665,51,51,51,51,51,51,51,51,51,51,51,51,11,942,942,318,1029,318,318,318,318,318,318,318,318,318,59,351,351,351,351,351,351,351,351,59,395,395,395,395,395,395,395,59,451,451,451,451,451,59,520,520,520,520,59,598,598,59,673,59,59,59,59,59,59,59,59,59,59,59,11,361,361,361,361,361,361,361,361,69,405,405,405,405,405,405,69,461,461,461,461,461,69,530,530,530,69,608,608,69,69,69,69,69,69,69,69,69,69,69,69,11,416,416,416,416,416,416,80,472,472,472,472,80,541,541,541,80,618,80,80,80,80,80,80,80,80,80,80,80,11,484,484,484,484,92,553,553,92,627,92,92,92,92,92,92,92,92,92,92,92,11,565,565,106,106,106,106,106,106,106,106,106,106,106,11,121,121,121,121,121,121,121,121,121,121,11,137,137,137,137,137,137,137,137,11,154,154,154,154,154,154,154,11,173,173,173,173,173,11,192,192,192,192,11,208,208,11,221,11,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [857,857,857,857,287,911,911,911,287,998,287,287,287,287,287,287,287,287,287,52,935,935,311,1022,311,311,311,311,311,311,311,311,311,52,344,344,344,344,344,344,344,344,52,388,388,388,388,388,388,388,52,444,444,444,444,444,52,513,513,513,513,52,591,591,52,666,52,52,52,52,52,52,52,52,52,52,52,12,943,943,319,319,319,319,319,319,319,319,319,60,352,352,352,352,352,352,352,352,60,396,396,396,396,396,396,60,452,452,452,452,452,60,521,521,521,60,599,599,60,60,60,60,60,60,60,60,60,60,60,60,12,362,362,362,362,362,362,362,70,406,406,406,406,406,406,70,462,462,462,462,70,531,531,531,70,609,70,70,70,70,70,70,70,70,70,70,70,12,417,417,417,417,417,81,473,473,473,473,81,542,542,81,619,81,81,81,81,81,81,81,81,81,81,81,12,485,485,485,93,554,554,93,93,93,93,93,93,93,93,93,93,93,12,566,107,107,107,107,107,107,107,107,107,107,107,12,122,122,122,122,122,122,122,122,122,12,138,138,138,138,138,138,138,138,12,155,155,155,155,155,155,12,174,174,174,174,174,12,193,193,193,12,209,209,12,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [944,320,320,320,320,320,320,320,320,320,61,353,353,353,353,353,353,353,61,397,397,397,397,397,397,61,453,453,453,453,61,522,522,522,61,600,61,61,61,61,61,61,61,61,61,61,61,13,363,363,363,363,363,363,363,71,407,407,407,407,407,71,463,463,463,463,71,532,532,71,610,71,71,71,71,71,71,71,71,71,71,71,13,418,418,418,418,418,82,474,474,474,82,543,543,82,82,82,82,82,82,82,82,82,82,82,13,486,486,486,94,555,94,94,94,94,94,94,94,94,94,94,94,13,567,108,108,108,108,108,108,108,108,108,108,13,123,123,123,123,123,123,123,123,123,13,139,139,139,139,139,139,139,13,156,156,156,156,156,156,13,175,175,175,175,13,194,194,194,13,210,13,13,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [364,364,364,364,364,364,72,408,408,408,408,408,72,464,464,464,72,533,533,72,72,72,72,72,72,72,72,72,72,72,14,419,419,419,419,83,475,475,475,83,544,83,83,83,83,83,83,83,83,83,83,83,14,487,487,95,556,95,95,95,95,95,95,95,95,95,95,14,109,109,109,109,109,109,109,109,109,109,14,124,124,124,124,124,124,124,124,14,140,140,140,140,140,140,140,14,157,157,157,157,157,14,176,176,176,176,14,195,195,14,211,14,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [420,420,420,420,84,476,476,84,545,84,84,84,84,84,84,84,84,84,84,15,488,488,96,96,96,96,96,96,96,96,96,96,96,15,110,110,110,110,110,110,110,110,110,15,125,125,125,125,125,125,125,125,15,141,141,141,141,141,141,15,158,158,158,158,158,15,177,177,177,15,196,196,15,15,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [489,97,97,97,97,97,97,97,97,97,97,16,111,111,111,111,111,111,111,111,111,16,126,126,126,126,126,126,126,16,142,142,142,142,142,142,16,159,159,159,159,16,178,178,178,16,197,16,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [112,112,112,112,112,112,112,112,17,127,127,127,127,127,127,127,17,143,143,143,143,143,17,160,160,160,160,17,179,179,17,198,17,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [128,128,128,128,128,128,18,144,144,144,144,144,18,161,161,161,18,180,180,18,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [145,145,145,145,19,162,162,162,19,181,19,19,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [163,163,20,182,20,20,20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,21,21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,23,23,23,23,0]
  | 26 => [24,24,24,24,24,24,24,0]
  | 27 => [25,25,25,25,25,25,0]
  | 28 => [26,26,26,26,0]
  | 29 => [27,27,27,0]
  | 30 => [28,0]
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
  | 91 => [0]
  | _ => []


end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 2).all (fun j=> if 2*b+j < gateCount then gateOK gateData coeffId (2*b+j) else true)


end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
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
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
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
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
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
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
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
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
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
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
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
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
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
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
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
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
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
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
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
end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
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

private theorem gateBlocks_11_23 (b : ℕ) (low : 11 ≤ b) (high : b < 23) : gateBlock b=true := by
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
  · exact gateBlock22

private theorem gateBlocks_0_23 (b : ℕ) (low : 0 ≤ b) (high : b < 23) : gateBlock b=true := by
  by_cases bound : b < 11
  · exact gateBlocks_0_11 b low bound
  · exact gateBlocks_11_23 b (by omega) high

private theorem gateBlocks_23_35 (b : ℕ) (low : 23 ≤ b) (high : b < 35) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_35_47 (b : ℕ) (low : 35 ≤ b) (high : b < 47) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_23_47 (b : ℕ) (low : 23 ≤ b) (high : b < 47) : gateBlock b=true := by
  by_cases bound : b < 35
  · exact gateBlocks_23_35 b low bound
  · exact gateBlocks_35_47 b (by omega) high

private theorem gateBlocks_0_47 (b : ℕ) (low : 0 ≤ b) (high : b < 47) : gateBlock b=true := by
  by_cases bound : b < 23
  · exact gateBlocks_0_23 b low bound
  · exact gateBlocks_23_47 b (by omega) high

private theorem gateBlocks_47_58 (b : ℕ) (low : 47 ≤ b) (high : b < 58) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_58_70 (b : ℕ) (low : 58 ≤ b) (high : b < 70) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_47_70 (b : ℕ) (low : 47 ≤ b) (high : b < 70) : gateBlock b=true := by
  by_cases bound : b < 58
  · exact gateBlocks_47_58 b low bound
  · exact gateBlocks_58_70 b (by omega) high

private theorem gateBlocks_70_82 (b : ℕ) (low : 70 ≤ b) (high : b < 82) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_82_94 (b : ℕ) (low : 82 ≤ b) (high : b < 94) : gateBlock b=true := by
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
  · exact gateBlock91
  · exact gateBlock92
  · exact gateBlock93

private theorem gateBlocks_70_94 (b : ℕ) (low : 70 ≤ b) (high : b < 94) : gateBlock b=true := by
  by_cases bound : b < 82
  · exact gateBlocks_70_82 b low bound
  · exact gateBlocks_82_94 b (by omega) high

private theorem gateBlocks_47_94 (b : ℕ) (low : 47 ≤ b) (high : b < 94) : gateBlock b=true := by
  by_cases bound : b < 70
  · exact gateBlocks_47_70 b low bound
  · exact gateBlocks_70_94 b (by omega) high

private theorem gateBlocks_0_94 (b : ℕ) (low : 0 ≤ b) (high : b < 94) : gateBlock b=true := by
  by_cases bound : b < 47
  · exact gateBlocks_0_47 b low bound
  · exact gateBlocks_47_94 b (by omega) high

private theorem gateBlocks_94_105 (b : ℕ) (low : 94 ≤ b) (high : b < 105) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_105_117 (b : ℕ) (low : 105 ≤ b) (high : b < 117) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_94_117 (b : ℕ) (low : 94 ≤ b) (high : b < 117) : gateBlock b=true := by
  by_cases bound : b < 105
  · exact gateBlocks_94_105 b low bound
  · exact gateBlocks_105_117 b (by omega) high

private theorem gateBlocks_117_129 (b : ℕ) (low : 117 ≤ b) (high : b < 129) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_129_141 (b : ℕ) (low : 129 ≤ b) (high : b < 141) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_117_141 (b : ℕ) (low : 117 ≤ b) (high : b < 141) : gateBlock b=true := by
  by_cases bound : b < 129
  · exact gateBlocks_117_129 b low bound
  · exact gateBlocks_129_141 b (by omega) high

private theorem gateBlocks_94_141 (b : ℕ) (low : 94 ≤ b) (high : b < 141) : gateBlock b=true := by
  by_cases bound : b < 117
  · exact gateBlocks_94_117 b low bound
  · exact gateBlocks_117_141 b (by omega) high

private theorem gateBlocks_141_153 (b : ℕ) (low : 141 ≤ b) (high : b < 153) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_153_165 (b : ℕ) (low : 153 ≤ b) (high : b < 165) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_141_165 (b : ℕ) (low : 141 ≤ b) (high : b < 165) : gateBlock b=true := by
  by_cases bound : b < 153
  · exact gateBlocks_141_153 b low bound
  · exact gateBlocks_153_165 b (by omega) high

private theorem gateBlocks_165_177 (b : ℕ) (low : 165 ≤ b) (high : b < 177) : gateBlock b=true := by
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
  · exact gateBlock174
  · exact gateBlock175
  · exact gateBlock176

private theorem gateBlocks_177_189 (b : ℕ) (low : 177 ≤ b) (high : b < 189) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_165_189 (b : ℕ) (low : 165 ≤ b) (high : b < 189) : gateBlock b=true := by
  by_cases bound : b < 177
  · exact gateBlocks_165_177 b low bound
  · exact gateBlocks_177_189 b (by omega) high

private theorem gateBlocks_141_189 (b : ℕ) (low : 141 ≤ b) (high : b < 189) : gateBlock b=true := by
  by_cases bound : b < 165
  · exact gateBlocks_141_165 b low bound
  · exact gateBlocks_165_189 b (by omega) high

private theorem gateBlocks_94_189 (b : ℕ) (low : 94 ≤ b) (high : b < 189) : gateBlock b=true := by
  by_cases bound : b < 141
  · exact gateBlocks_94_141 b low bound
  · exact gateBlocks_141_189 b (by omega) high

private theorem gateBlocks_0_189 (b : ℕ) (low : 0 ≤ b) (high : b < 189) : gateBlock b=true := by
  by_cases bound : b < 94
  · exact gateBlocks_0_94 b low bound
  · exact gateBlocks_94_189 b (by omega) high

private theorem gateBlocks_189_200 (b : ℕ) (low : 189 ≤ b) (high : b < 200) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_200_212 (b : ℕ) (low : 200 ≤ b) (high : b < 212) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock200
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

private theorem gateBlocks_189_212 (b : ℕ) (low : 189 ≤ b) (high : b < 212) : gateBlock b=true := by
  by_cases bound : b < 200
  · exact gateBlocks_189_200 b low bound
  · exact gateBlocks_200_212 b (by omega) high

private theorem gateBlocks_212_224 (b : ℕ) (low : 212 ≤ b) (high : b < 224) : gateBlock b=true := by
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
  · exact gateBlock223

private theorem gateBlocks_224_236 (b : ℕ) (low : 224 ≤ b) (high : b < 236) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock234
  · exact gateBlock235

private theorem gateBlocks_212_236 (b : ℕ) (low : 212 ≤ b) (high : b < 236) : gateBlock b=true := by
  by_cases bound : b < 224
  · exact gateBlocks_212_224 b low bound
  · exact gateBlocks_224_236 b (by omega) high

private theorem gateBlocks_189_236 (b : ℕ) (low : 189 ≤ b) (high : b < 236) : gateBlock b=true := by
  by_cases bound : b < 212
  · exact gateBlocks_189_212 b low bound
  · exact gateBlocks_212_236 b (by omega) high

private theorem gateBlocks_236_247 (b : ℕ) (low : 236 ≤ b) (high : b < 247) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock246

private theorem gateBlocks_247_259 (b : ℕ) (low : 247 ≤ b) (high : b < 259) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock258

private theorem gateBlocks_236_259 (b : ℕ) (low : 236 ≤ b) (high : b < 259) : gateBlock b=true := by
  by_cases bound : b < 247
  · exact gateBlocks_236_247 b low bound
  · exact gateBlocks_247_259 b (by omega) high

private theorem gateBlocks_259_271 (b : ℕ) (low : 259 ≤ b) (high : b < 271) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_259_283 (b : ℕ) (low : 259 ≤ b) (high : b < 283) : gateBlock b=true := by
  by_cases bound : b < 271
  · exact gateBlocks_259_271 b low bound
  · exact gateBlocks_271_283 b (by omega) high

private theorem gateBlocks_236_283 (b : ℕ) (low : 236 ≤ b) (high : b < 283) : gateBlock b=true := by
  by_cases bound : b < 259
  · exact gateBlocks_236_259 b low bound
  · exact gateBlocks_259_283 b (by omega) high

private theorem gateBlocks_189_283 (b : ℕ) (low : 189 ≤ b) (high : b < 283) : gateBlock b=true := by
  by_cases bound : b < 236
  · exact gateBlocks_189_236 b low bound
  · exact gateBlocks_236_283 b (by omega) high

private theorem gateBlocks_283_294 (b : ℕ) (low : 283 ≤ b) (high : b < 294) : gateBlock b=true := by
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

private theorem gateBlocks_294_306 (b : ℕ) (low : 294 ≤ b) (high : b < 306) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock294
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

private theorem gateBlocks_283_306 (b : ℕ) (low : 283 ≤ b) (high : b < 306) : gateBlock b=true := by
  by_cases bound : b < 294
  · exact gateBlocks_283_294 b low bound
  · exact gateBlocks_294_306 b (by omega) high

private theorem gateBlocks_306_318 (b : ℕ) (low : 306 ≤ b) (high : b < 318) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock306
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

private theorem gateBlocks_318_330 (b : ℕ) (low : 318 ≤ b) (high : b < 330) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock318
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

private theorem gateBlocks_306_330 (b : ℕ) (low : 306 ≤ b) (high : b < 330) : gateBlock b=true := by
  by_cases bound : b < 318
  · exact gateBlocks_306_318 b low bound
  · exact gateBlocks_318_330 b (by omega) high

private theorem gateBlocks_283_330 (b : ℕ) (low : 283 ≤ b) (high : b < 330) : gateBlock b=true := by
  by_cases bound : b < 306
  · exact gateBlocks_283_306 b low bound
  · exact gateBlocks_306_330 b (by omega) high

private theorem gateBlocks_330_342 (b : ℕ) (low : 330 ≤ b) (high : b < 342) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock330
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

private theorem gateBlocks_342_354 (b : ℕ) (low : 342 ≤ b) (high : b < 354) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock352
  · exact gateBlock353

private theorem gateBlocks_330_354 (b : ℕ) (low : 330 ≤ b) (high : b < 354) : gateBlock b=true := by
  by_cases bound : b < 342
  · exact gateBlocks_330_342 b low bound
  · exact gateBlocks_342_354 b (by omega) high

private theorem gateBlocks_354_366 (b : ℕ) (low : 354 ≤ b) (high : b < 366) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock364
  · exact gateBlock365

private theorem gateBlocks_366_378 (b : ℕ) (low : 366 ≤ b) (high : b < 378) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock377

private theorem gateBlocks_354_378 (b : ℕ) (low : 354 ≤ b) (high : b < 378) : gateBlock b=true := by
  by_cases bound : b < 366
  · exact gateBlocks_354_366 b low bound
  · exact gateBlocks_366_378 b (by omega) high

private theorem gateBlocks_330_378 (b : ℕ) (low : 330 ≤ b) (high : b < 378) : gateBlock b=true := by
  by_cases bound : b < 354
  · exact gateBlocks_330_354 b low bound
  · exact gateBlocks_354_378 b (by omega) high

private theorem gateBlocks_283_378 (b : ℕ) (low : 283 ≤ b) (high : b < 378) : gateBlock b=true := by
  by_cases bound : b < 330
  · exact gateBlocks_283_330 b low bound
  · exact gateBlocks_330_378 b (by omega) high

private theorem gateBlocks_189_378 (b : ℕ) (low : 189 ≤ b) (high : b < 378) : gateBlock b=true := by
  by_cases bound : b < 283
  · exact gateBlocks_189_283 b low bound
  · exact gateBlocks_283_378 b (by omega) high

private theorem gateBlocks_0_378 (b : ℕ) (low : 0 ≤ b) (high : b < 378) : gateBlock b=true := by
  by_cases bound : b < 189
  · exact gateBlocks_0_189 b low bound
  · exact gateBlocks_189_378 b (by omega) high

private theorem gateBlocks_378_389 (b : ℕ) (low : 378 ≤ b) (high : b < 389) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_389_401 (b : ℕ) (low : 389 ≤ b) (high : b < 401) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock389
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

private theorem gateBlocks_378_401 (b : ℕ) (low : 378 ≤ b) (high : b < 401) : gateBlock b=true := by
  by_cases bound : b < 389
  · exact gateBlocks_378_389 b low bound
  · exact gateBlocks_389_401 b (by omega) high

private theorem gateBlocks_401_413 (b : ℕ) (low : 401 ≤ b) (high : b < 413) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock401
  · exact gateBlock402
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

private theorem gateBlocks_413_425 (b : ℕ) (low : 413 ≤ b) (high : b < 425) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock413
  · exact gateBlock414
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

private theorem gateBlocks_401_425 (b : ℕ) (low : 401 ≤ b) (high : b < 425) : gateBlock b=true := by
  by_cases bound : b < 413
  · exact gateBlocks_401_413 b low bound
  · exact gateBlocks_413_425 b (by omega) high

private theorem gateBlocks_378_425 (b : ℕ) (low : 378 ≤ b) (high : b < 425) : gateBlock b=true := by
  by_cases bound : b < 401
  · exact gateBlocks_378_401 b low bound
  · exact gateBlocks_401_425 b (by omega) high

private theorem gateBlocks_425_436 (b : ℕ) (low : 425 ≤ b) (high : b < 436) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock425
  · exact gateBlock426
  · exact gateBlock427
  · exact gateBlock428
  · exact gateBlock429
  · exact gateBlock430
  · exact gateBlock431
  · exact gateBlock432
  · exact gateBlock433
  · exact gateBlock434
  · exact gateBlock435

private theorem gateBlocks_436_448 (b : ℕ) (low : 436 ≤ b) (high : b < 448) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock436
  · exact gateBlock437
  · exact gateBlock438
  · exact gateBlock439
  · exact gateBlock440
  · exact gateBlock441
  · exact gateBlock442
  · exact gateBlock443
  · exact gateBlock444
  · exact gateBlock445
  · exact gateBlock446
  · exact gateBlock447

private theorem gateBlocks_425_448 (b : ℕ) (low : 425 ≤ b) (high : b < 448) : gateBlock b=true := by
  by_cases bound : b < 436
  · exact gateBlocks_425_436 b low bound
  · exact gateBlocks_436_448 b (by omega) high

private theorem gateBlocks_448_460 (b : ℕ) (low : 448 ≤ b) (high : b < 460) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock448
  · exact gateBlock449
  · exact gateBlock450
  · exact gateBlock451
  · exact gateBlock452
  · exact gateBlock453
  · exact gateBlock454
  · exact gateBlock455
  · exact gateBlock456
  · exact gateBlock457
  · exact gateBlock458
  · exact gateBlock459

private theorem gateBlocks_460_472 (b : ℕ) (low : 460 ≤ b) (high : b < 472) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock460
  · exact gateBlock461
  · exact gateBlock462
  · exact gateBlock463
  · exact gateBlock464
  · exact gateBlock465
  · exact gateBlock466
  · exact gateBlock467
  · exact gateBlock468
  · exact gateBlock469
  · exact gateBlock470
  · exact gateBlock471

private theorem gateBlocks_448_472 (b : ℕ) (low : 448 ≤ b) (high : b < 472) : gateBlock b=true := by
  by_cases bound : b < 460
  · exact gateBlocks_448_460 b low bound
  · exact gateBlocks_460_472 b (by omega) high

private theorem gateBlocks_425_472 (b : ℕ) (low : 425 ≤ b) (high : b < 472) : gateBlock b=true := by
  by_cases bound : b < 448
  · exact gateBlocks_425_448 b low bound
  · exact gateBlocks_448_472 b (by omega) high

private theorem gateBlocks_378_472 (b : ℕ) (low : 378 ≤ b) (high : b < 472) : gateBlock b=true := by
  by_cases bound : b < 425
  · exact gateBlocks_378_425 b low bound
  · exact gateBlocks_425_472 b (by omega) high

private theorem gateBlocks_472_483 (b : ℕ) (low : 472 ≤ b) (high : b < 483) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock472
  · exact gateBlock473
  · exact gateBlock474
  · exact gateBlock475
  · exact gateBlock476
  · exact gateBlock477
  · exact gateBlock478
  · exact gateBlock479
  · exact gateBlock480
  · exact gateBlock481
  · exact gateBlock482

private theorem gateBlocks_483_495 (b : ℕ) (low : 483 ≤ b) (high : b < 495) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock483
  · exact gateBlock484
  · exact gateBlock485
  · exact gateBlock486
  · exact gateBlock487
  · exact gateBlock488
  · exact gateBlock489
  · exact gateBlock490
  · exact gateBlock491
  · exact gateBlock492
  · exact gateBlock493
  · exact gateBlock494

private theorem gateBlocks_472_495 (b : ℕ) (low : 472 ≤ b) (high : b < 495) : gateBlock b=true := by
  by_cases bound : b < 483
  · exact gateBlocks_472_483 b low bound
  · exact gateBlocks_483_495 b (by omega) high

private theorem gateBlocks_495_507 (b : ℕ) (low : 495 ≤ b) (high : b < 507) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock495
  · exact gateBlock496
  · exact gateBlock497
  · exact gateBlock498
  · exact gateBlock499
  · exact gateBlock500
  · exact gateBlock501
  · exact gateBlock502
  · exact gateBlock503
  · exact gateBlock504
  · exact gateBlock505
  · exact gateBlock506

private theorem gateBlocks_507_519 (b : ℕ) (low : 507 ≤ b) (high : b < 519) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock507
  · exact gateBlock508
  · exact gateBlock509
  · exact gateBlock510
  · exact gateBlock511
  · exact gateBlock512
  · exact gateBlock513
  · exact gateBlock514
  · exact gateBlock515
  · exact gateBlock516
  · exact gateBlock517
  · exact gateBlock518

private theorem gateBlocks_495_519 (b : ℕ) (low : 495 ≤ b) (high : b < 519) : gateBlock b=true := by
  by_cases bound : b < 507
  · exact gateBlocks_495_507 b low bound
  · exact gateBlocks_507_519 b (by omega) high

private theorem gateBlocks_472_519 (b : ℕ) (low : 472 ≤ b) (high : b < 519) : gateBlock b=true := by
  by_cases bound : b < 495
  · exact gateBlocks_472_495 b low bound
  · exact gateBlocks_495_519 b (by omega) high

private theorem gateBlocks_519_531 (b : ℕ) (low : 519 ≤ b) (high : b < 531) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock519
  · exact gateBlock520
  · exact gateBlock521
  · exact gateBlock522
  · exact gateBlock523
  · exact gateBlock524
  · exact gateBlock525
  · exact gateBlock526
  · exact gateBlock527
  · exact gateBlock528
  · exact gateBlock529
  · exact gateBlock530

private theorem gateBlocks_531_543 (b : ℕ) (low : 531 ≤ b) (high : b < 543) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock531
  · exact gateBlock532
  · exact gateBlock533
  · exact gateBlock534
  · exact gateBlock535
  · exact gateBlock536
  · exact gateBlock537
  · exact gateBlock538
  · exact gateBlock539
  · exact gateBlock540
  · exact gateBlock541
  · exact gateBlock542

private theorem gateBlocks_519_543 (b : ℕ) (low : 519 ≤ b) (high : b < 543) : gateBlock b=true := by
  by_cases bound : b < 531
  · exact gateBlocks_519_531 b low bound
  · exact gateBlocks_531_543 b (by omega) high

private theorem gateBlocks_543_555 (b : ℕ) (low : 543 ≤ b) (high : b < 555) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock553
  · exact gateBlock554

private theorem gateBlocks_555_567 (b : ℕ) (low : 555 ≤ b) (high : b < 567) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock565
  · exact gateBlock566

private theorem gateBlocks_543_567 (b : ℕ) (low : 543 ≤ b) (high : b < 567) : gateBlock b=true := by
  by_cases bound : b < 555
  · exact gateBlocks_543_555 b low bound
  · exact gateBlocks_555_567 b (by omega) high

private theorem gateBlocks_519_567 (b : ℕ) (low : 519 ≤ b) (high : b < 567) : gateBlock b=true := by
  by_cases bound : b < 543
  · exact gateBlocks_519_543 b low bound
  · exact gateBlocks_543_567 b (by omega) high

private theorem gateBlocks_472_567 (b : ℕ) (low : 472 ≤ b) (high : b < 567) : gateBlock b=true := by
  by_cases bound : b < 519
  · exact gateBlocks_472_519 b low bound
  · exact gateBlocks_519_567 b (by omega) high

private theorem gateBlocks_378_567 (b : ℕ) (low : 378 ≤ b) (high : b < 567) : gateBlock b=true := by
  by_cases bound : b < 472
  · exact gateBlocks_378_472 b low bound
  · exact gateBlocks_472_567 b (by omega) high

private theorem gateBlocks_567_578 (b : ℕ) (low : 567 ≤ b) (high : b < 578) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_578_590 (b : ℕ) (low : 578 ≤ b) (high : b < 590) : gateBlock b=true := by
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

private theorem gateBlocks_567_590 (b : ℕ) (low : 567 ≤ b) (high : b < 590) : gateBlock b=true := by
  by_cases bound : b < 578
  · exact gateBlocks_567_578 b low bound
  · exact gateBlocks_578_590 b (by omega) high

private theorem gateBlocks_590_602 (b : ℕ) (low : 590 ≤ b) (high : b < 602) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock590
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

private theorem gateBlocks_602_614 (b : ℕ) (low : 602 ≤ b) (high : b < 614) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock602
  · exact gateBlock603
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

private theorem gateBlocks_590_614 (b : ℕ) (low : 590 ≤ b) (high : b < 614) : gateBlock b=true := by
  by_cases bound : b < 602
  · exact gateBlocks_590_602 b low bound
  · exact gateBlocks_602_614 b (by omega) high

private theorem gateBlocks_567_614 (b : ℕ) (low : 567 ≤ b) (high : b < 614) : gateBlock b=true := by
  by_cases bound : b < 590
  · exact gateBlocks_567_590 b low bound
  · exact gateBlocks_590_614 b (by omega) high

private theorem gateBlocks_614_626 (b : ℕ) (low : 614 ≤ b) (high : b < 626) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock614
  · exact gateBlock615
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

private theorem gateBlocks_626_638 (b : ℕ) (low : 626 ≤ b) (high : b < 638) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock626
  · exact gateBlock627
  · exact gateBlock628
  · exact gateBlock629
  · exact gateBlock630
  · exact gateBlock631
  · exact gateBlock632
  · exact gateBlock633
  · exact gateBlock634
  · exact gateBlock635
  · exact gateBlock636
  · exact gateBlock637

private theorem gateBlocks_614_638 (b : ℕ) (low : 614 ≤ b) (high : b < 638) : gateBlock b=true := by
  by_cases bound : b < 626
  · exact gateBlocks_614_626 b low bound
  · exact gateBlocks_626_638 b (by omega) high

private theorem gateBlocks_638_650 (b : ℕ) (low : 638 ≤ b) (high : b < 650) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock638
  · exact gateBlock639
  · exact gateBlock640
  · exact gateBlock641
  · exact gateBlock642
  · exact gateBlock643
  · exact gateBlock644
  · exact gateBlock645
  · exact gateBlock646
  · exact gateBlock647
  · exact gateBlock648
  · exact gateBlock649

private theorem gateBlocks_650_662 (b : ℕ) (low : 650 ≤ b) (high : b < 662) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock650
  · exact gateBlock651
  · exact gateBlock652
  · exact gateBlock653
  · exact gateBlock654
  · exact gateBlock655
  · exact gateBlock656
  · exact gateBlock657
  · exact gateBlock658
  · exact gateBlock659
  · exact gateBlock660
  · exact gateBlock661

private theorem gateBlocks_638_662 (b : ℕ) (low : 638 ≤ b) (high : b < 662) : gateBlock b=true := by
  by_cases bound : b < 650
  · exact gateBlocks_638_650 b low bound
  · exact gateBlocks_650_662 b (by omega) high

private theorem gateBlocks_614_662 (b : ℕ) (low : 614 ≤ b) (high : b < 662) : gateBlock b=true := by
  by_cases bound : b < 638
  · exact gateBlocks_614_638 b low bound
  · exact gateBlocks_638_662 b (by omega) high

private theorem gateBlocks_567_662 (b : ℕ) (low : 567 ≤ b) (high : b < 662) : gateBlock b=true := by
  by_cases bound : b < 614
  · exact gateBlocks_567_614 b low bound
  · exact gateBlocks_614_662 b (by omega) high

private theorem gateBlocks_662_673 (b : ℕ) (low : 662 ≤ b) (high : b < 673) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock662
  · exact gateBlock663
  · exact gateBlock664
  · exact gateBlock665
  · exact gateBlock666
  · exact gateBlock667
  · exact gateBlock668
  · exact gateBlock669
  · exact gateBlock670
  · exact gateBlock671
  · exact gateBlock672

private theorem gateBlocks_673_685 (b : ℕ) (low : 673 ≤ b) (high : b < 685) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock673
  · exact gateBlock674
  · exact gateBlock675
  · exact gateBlock676
  · exact gateBlock677
  · exact gateBlock678
  · exact gateBlock679
  · exact gateBlock680
  · exact gateBlock681
  · exact gateBlock682
  · exact gateBlock683
  · exact gateBlock684

private theorem gateBlocks_662_685 (b : ℕ) (low : 662 ≤ b) (high : b < 685) : gateBlock b=true := by
  by_cases bound : b < 673
  · exact gateBlocks_662_673 b low bound
  · exact gateBlocks_673_685 b (by omega) high

private theorem gateBlocks_685_697 (b : ℕ) (low : 685 ≤ b) (high : b < 697) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock685
  · exact gateBlock686
  · exact gateBlock687
  · exact gateBlock688
  · exact gateBlock689
  · exact gateBlock690
  · exact gateBlock691
  · exact gateBlock692
  · exact gateBlock693
  · exact gateBlock694
  · exact gateBlock695
  · exact gateBlock696

private theorem gateBlocks_697_709 (b : ℕ) (low : 697 ≤ b) (high : b < 709) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock697
  · exact gateBlock698
  · exact gateBlock699
  · exact gateBlock700
  · exact gateBlock701
  · exact gateBlock702
  · exact gateBlock703
  · exact gateBlock704
  · exact gateBlock705
  · exact gateBlock706
  · exact gateBlock707
  · exact gateBlock708

private theorem gateBlocks_685_709 (b : ℕ) (low : 685 ≤ b) (high : b < 709) : gateBlock b=true := by
  by_cases bound : b < 697
  · exact gateBlocks_685_697 b low bound
  · exact gateBlocks_697_709 b (by omega) high

private theorem gateBlocks_662_709 (b : ℕ) (low : 662 ≤ b) (high : b < 709) : gateBlock b=true := by
  by_cases bound : b < 685
  · exact gateBlocks_662_685 b low bound
  · exact gateBlocks_685_709 b (by omega) high

private theorem gateBlocks_709_721 (b : ℕ) (low : 709 ≤ b) (high : b < 721) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock709
  · exact gateBlock710
  · exact gateBlock711
  · exact gateBlock712
  · exact gateBlock713
  · exact gateBlock714
  · exact gateBlock715
  · exact gateBlock716
  · exact gateBlock717
  · exact gateBlock718
  · exact gateBlock719
  · exact gateBlock720

private theorem gateBlocks_721_733 (b : ℕ) (low : 721 ≤ b) (high : b < 733) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock721
  · exact gateBlock722
  · exact gateBlock723
  · exact gateBlock724
  · exact gateBlock725
  · exact gateBlock726
  · exact gateBlock727
  · exact gateBlock728
  · exact gateBlock729
  · exact gateBlock730
  · exact gateBlock731
  · exact gateBlock732

private theorem gateBlocks_709_733 (b : ℕ) (low : 709 ≤ b) (high : b < 733) : gateBlock b=true := by
  by_cases bound : b < 721
  · exact gateBlocks_709_721 b low bound
  · exact gateBlocks_721_733 b (by omega) high

private theorem gateBlocks_733_745 (b : ℕ) (low : 733 ≤ b) (high : b < 745) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock733
  · exact gateBlock734
  · exact gateBlock735
  · exact gateBlock736
  · exact gateBlock737
  · exact gateBlock738
  · exact gateBlock739
  · exact gateBlock740
  · exact gateBlock741
  · exact gateBlock742
  · exact gateBlock743
  · exact gateBlock744

private theorem gateBlocks_745_757 (b : ℕ) (low : 745 ≤ b) (high : b < 757) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock755
  · exact gateBlock756

private theorem gateBlocks_733_757 (b : ℕ) (low : 733 ≤ b) (high : b < 757) : gateBlock b=true := by
  by_cases bound : b < 745
  · exact gateBlocks_733_745 b low bound
  · exact gateBlocks_745_757 b (by omega) high

private theorem gateBlocks_709_757 (b : ℕ) (low : 709 ≤ b) (high : b < 757) : gateBlock b=true := by
  by_cases bound : b < 733
  · exact gateBlocks_709_733 b low bound
  · exact gateBlocks_733_757 b (by omega) high

private theorem gateBlocks_662_757 (b : ℕ) (low : 662 ≤ b) (high : b < 757) : gateBlock b=true := by
  by_cases bound : b < 709
  · exact gateBlocks_662_709 b low bound
  · exact gateBlocks_709_757 b (by omega) high

private theorem gateBlocks_567_757 (b : ℕ) (low : 567 ≤ b) (high : b < 757) : gateBlock b=true := by
  by_cases bound : b < 662
  · exact gateBlocks_567_662 b low bound
  · exact gateBlocks_662_757 b (by omega) high

private theorem gateBlocks_378_757 (b : ℕ) (low : 378 ≤ b) (high : b < 757) : gateBlock b=true := by
  by_cases bound : b < 567
  · exact gateBlocks_378_567 b low bound
  · exact gateBlocks_567_757 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 757) : gateBlock b=true := by
  by_cases bound : b < 378
  · exact gateBlocks_0_378 b low bound
  · exact gateBlocks_378_757 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 1513:=hi
  have group:=gateBlocks (i/2) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%2) (List.mem_range.mpr (by omega))
  rw [show 2*(i/2)+i%2=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 91 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 45 2 0 91

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 91 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 91 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=91) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 91 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 45 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
open ToroidalSide91Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 91)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=91 ∧ b*a/91 < width (gateData id).cap 0 0)
  | [],_ => false

def alternative : List ℕ → List ℕ
  | a::xs => a::xs.reverse
  | [] => []

private theorem alternative_perm (w : List ℕ) : (alternative w).Perm w := by
  rcases w with _|⟨a,xs⟩
  · exact List.Perm.refl _
  · exact (List.reverse_perm xs).cons a

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  if s=[10,10,10,10,10,10,10,10,11] then true else canStart s.reverse id || canStart (alternative s) id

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
  (enum 44 b b (91-b)).map (b::·)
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

private theorem byFirst_58_69 (b : ℕ) (low : 58 ≤ b) (high : b < 69) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_47_69 (b : ℕ) (low : 47 ≤ b) (high : b < 69) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 58
  · exact byFirst_47_58 b low bound
  · exact byFirst_58_69 b (by omega) high

private theorem byFirst_69_80 (b : ℕ) (low : 69 ≤ b) (high : b < 80) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first69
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

private theorem byFirst_80_92 (b : ℕ) (low : 80 ≤ b) (high : b < 92) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first80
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

private theorem byFirst_69_92 (b : ℕ) (low : 69 ≤ b) (high : b < 92) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 80
  · exact byFirst_69_80 b low bound
  · exact byFirst_80_92 b (by omega) high

private theorem byFirst_47_92 (b : ℕ) (low : 47 ≤ b) (high : b < 92) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 69
  · exact byFirst_47_69 b low bound
  · exact byFirst_69_92 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 92) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 47
  · exact byFirst_2_47 b low bound
  · exact byFirst_47_92 b (by omega) high

private theorem launch (s : List ℕ) (mem : s∈profiles) : ∃id,rootOK s id=true := by
  unfold profiles at mem
  rw [enum, if_neg (by decide)] at mem
  obtain ⟨b,hb,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨less,ok⟩ := List.mem_filter.mp hb
  have lo : 2 ≤ b := (of_decide_eq_true ok).1
  exact cover_mem (initial b) (origins b) (byFirst b lo (List.mem_range.mp less)) s here

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem afterAnchors : Wins [11,10,10,10,10] [91-37,36,0,0,1] := by
  let i : ℕ := 1280
  have good : i < gateCount ∧ (gateData i).order = [11,10,10,10,10] ∧
      0 < width (gateData i).cap 0 1 := by unfold i; decide +kernel
  obtain ⟨bound,eq,low⟩ := good
  have win := gates_win gateData coeffId gateCount checkedGate i bound 0 0 1 low
  rw [eq] at win
  exact win

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) (ne : s ≠ [10,10,10,10,10,10,10,10,11]) :
    ∃w,w.Perm s ∧ Wins w [91,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  rw [rootOK, if_neg ne] at h
  have chosen : ∃w,w.Perm s ∧ canStart w id=true := by
    rcases Bool.or_eq_true_iff.mp h with deflt|alt
    · exact ⟨_,List.reverse_perm s,deflt⟩
    · exact ⟨_,alternative_perm s,alt⟩
  obtain ⟨w,ord,good⟩ := chosen
  refine ⟨_,ord,?_⟩
  clear h
  have h := good
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 91 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=91 ∧
      b*a/91 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide91Irreducible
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
namespace ToroidalSide91Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 91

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

end ToroidalSide91Strong
end

section
namespace ToroidalSide91Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 91 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [91,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[91,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [91,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide91Strong
end

namespace TorAnchor
open Finset

variable {V : Type} [DecidableEq V]

private def links (R : V → V → Prop) [DecidableRel R] (s t : Finset V) :=
  ∑ x∈s, (t.filter (R x)).card

private theorem reverseLinks (R : V → V → Prop) [DecidableRel R]
    (sym : ∀ x y, R x y → R y x) (s t : Finset V) :
    links R s t = links R t s := by
  simp only [links,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  have eq : R x y ↔ R y x := ⟨sym x y,sym y x⟩
  simp only [eq]

/-- Remove all vertices outside the neighborhood of a maximum-degree vertex.
Each removed vertex accounts for at most twice the maximum degree in the sum. -/
private theorem descend (s : Finset V) (R : V → V → Prop) [DecidableRel R]
    (sym : ∀ x y, R x y → R y x) (pos : 0 < links R s s) :
    ∃ x∈s, let t := s.filter (R x)
      t.Nonempty ∧ links R s s + 2*t.card^2 ≤ links R t t + 2*s.card*t.card := by
  have ns : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at pos
    simp [links] at pos
  obtain ⟨x,hx,greatest⟩ := s.exists_max_image (fun x => (s.filter (R x)).card) ns
  let t := s.filter (R x)
  let u := s \ t
  have sub : t ⊆ s := filter_subset _ _
  have apart : Disjoint t u :=
    disjoint_left.mpr fun _ ht hu => (mem_sdiff.mp hu).2 ht
  have together : t∪u=s := by
    ext y
    simp only [u,mem_union,mem_sdiff]
    constructor
    · rintro (h|⟨h,_⟩)
      · exact sub h
      · exact h
    · intro h
      by_cases ht : y∈t
      · exact Or.inl ht
      · exact Or.inr ⟨h,ht⟩
  have separate (w : Finset V) : links R s w = links R t w + links R u w := by
    unfold links
    rw [← sum_union apart,together]
  have us : links R u s ≤ u.card*t.card := by
    calc
      _ ≤ ∑ _∈u, t.card := by
        apply sum_le_sum
        intro y hy
        exact greatest y (mem_sdiff.mp hy).1
      _ = _ := by rw [sum_const,smul_eq_mul]
  have ut : links R u t ≤ u.card*t.card := by
    calc
      _ ≤ ∑ _∈u, t.card := by
        apply sum_le_sum
        intro y _
        exact card_le_card (filter_subset _ _)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have count : s.card = t.card+u.card := by
    rw [← card_union_of_disjoint apart,together]
  have eq : links R s s = links R t t + links R u t + links R u s := by
    rw [separate s,reverseLinks R sym t s,separate t]
  have bound : links R s s + 2*t.card^2 ≤ links R t t + 2*s.card*t.card := by
    nlinarith only [eq,us,ut,congrArg (fun a => a*t.card) count]
  refine ⟨x,hx,?_,bound⟩
  change t.Nonempty
  by_contra h
  have empty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have noEdges : links R t t = 0 := by rw [empty]; simp [links]
  have noVertices : t.card = 0 := by rw [empty,card_empty]
  rw [noEdges,noVertices,Nat.mul_zero] at bound
  omega

private def hasClique (s : Finset V) (R : V → V → Prop) (k : ℕ) :=
  ∃ t : Finset V, t ⊆ s ∧ t.card=k ∧ ∀ x∈t, ∀ y∈t, x≠y → R x y

private theorem addVertex (s : Finset V) (R : V → V → Prop) [DecidableRel R]
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x) (x : V) (hx : x∈s)
    {k : ℕ} (found : hasClique (s.filter (R x)) R k) : hasClique s R (k+1) := by
  obtain ⟨t,ht,ct,complete⟩ := found
  have adj : ∀ y∈t, R x y := fun _ hy => (mem_filter.mp (ht hy)).2
  have fresh : x∉t := fun h => irr x (adj x h)
  refine ⟨insert x t,insert_subset hx (ht.trans (filter_subset _ _)),?_,?_⟩
  · rw [card_insert_of_notMem fresh,ct]
  intro a ha b hb ne
  rcases mem_insert.mp ha with ha|ha
  · subst a
    exact adj b ((mem_insert.mp hb).resolve_left ne.symm)
  rcases mem_insert.mp hb with hb|hb
  · subst b
    exact sym x a (adj a ha)
  exact complete a ha b hb ne

theorem clique {V : Type} [DecidableEq V] (s : Finset V) (R : V → V → Prop)
    [DecidableRel R] (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (dense : 2*s.card^2 < 3*(∑ x∈s, (s.filter (R x)).card)) :
    ∃ t : Finset V, t ⊆ s ∧ t.card=4 ∧ (∀ x∈t, ∀ y∈t, x≠y → R x y) := by
  change 2*s.card^2 < 3*links R s s at dense
  obtain ⟨x,hx,_,first⟩ := descend s R sym (by omega)
  let t := s.filter (R x)
  have triangle : t.card^2 < 2*links R t t := by
    change links R s s + 2*t.card^2 ≤ links R t t + 2*s.card*t.card at first
    zify at dense first ⊢
    nlinarith only [dense,first,sq_nonneg (2*(s.card : ℤ)-3*t.card)]
  obtain ⟨y,hy,_,second⟩ := descend t R sym (by omega)
  let u := t.filter (R y)
  have edge : 0 < links R u u := by
    change links R t t + 2*u.card^2 ≤ links R u u + 2*t.card*u.card at second
    zify at triangle second ⊢
    nlinarith only [triangle,second,sq_nonneg ((t.card : ℤ)-2*u.card)]
  obtain ⟨z,hz,⟨w,hw⟩,_⟩ := descend u R sym edge
  have one : hasClique (u.filter (R z)) R 1 := by
    refine ⟨{w},singleton_subset_iff.mpr hw,card_singleton _,?_⟩
    simp
  exact addVertex s R sym irr x hx
    (addVertex t R sym irr y hy (addVertex u R sym irr z hz one))

end TorAnchor

namespace TorAnchor
open Finset
variable {n : ℕ} [NeZero n]

def good (A : Fin n → Finset (Fin n)) (x y : Fin n × Fin n) : Prop :=
  x.1 ≠ y.1 ∧ ∀ u∈A x.1, ∀ v∈A y.1, u-v=x.2-y.2 → u=x.2

def points (A : Fin n → Finset (Fin n)) (I : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  I.biUnion (fun i => (A i).image (fun x => (i,x)))

private theorem anchorSym (A : Fin n → Finset (Fin n)) (x y : Fin n × Fin n)
    (h : good A x y) : good A y x := by
  refine ⟨h.1.symm,?_⟩
  intro u hu v hv he
  have ev : v=x.2 := h.2 v hv u hu (by rw [← neg_sub,he,neg_sub])
  rw [ev] at he
  exact sub_left_inj.mp he

private theorem pointSum (A : Fin n → Finset (Fin n)) (I : Finset (Fin n))
    (f : Fin n × Fin n → ℕ) :
    (∑ x∈points A I, f x) = ∑ i∈I, ∑ u∈A i, f (i,u) := by
  classical
  have apart : (↑I : Set (Fin n)).PairwiseDisjoint
      (fun i => (A i).image (fun u => (i,u))) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,eq⟩ := mem_image.mp hy
    exact ne (congrArg Prod.fst eq.symm)
  rw [points, Finset.sum_biUnion apart]
  apply sum_congr rfl
  intro i _
  exact sum_image (fun _ _ _ _ eq => congrArg Prod.snd eq)

/-- Of the 100 pairs of marked points, at least 80 have a unique difference. -/
private theorem manyGood (large : 90 ≤ n) (A : Fin n → Finset (Fin n))
    [DecidableRel (good A)] (i j : Fin n) (ne : i ≠ j)
    (si : (A i).card=10) (sj : (A j).card=10)
    (cover : ∀ z : Fin n, ∃ y ∈ A i, y-z ∈ A j) :
    80 ≤ ∑ u∈A i, ((A j).filter (fun v => good A (i,u) (j,v))).card := by
  classical
  let P := A i ×ˢ A j
  let diff (p : Fin n × Fin n) := p.1-p.2
  let fiber (z : Fin n) := P.filter (fun p => diff p=z)
  let U := univ.filter (fun z => (fiber z).card=1)
  let G := P.filter (fun p => good A (i,p.1) (j,p.2))
  have total : (∑ z, (fiber z).card) = 100 := by
    simpa [fiber,P,si,sj] using sum_card_fiberwise_eq_card_filter P univ diff
  have enough : 80 ≤ U.card := by
    have h : 2*n ≤ (∑ z, (fiber z).card) + U.card := by
      dsimp only [U]
      rw [card_filter, ← sum_add_distrib]
      calc
        2*n = ∑ _z : Fin n, (2:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := by
          apply sum_le_sum
          intro z _
          obtain ⟨y,hy,hz⟩ := cover z
          have mem : (y,y-z) ∈ fiber z :=
            mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,by simp [diff]⟩
          have pos : 0 < (fiber z).card := card_pos.mpr ⟨_,mem⟩
          split <;> omega
    omega
  have incl : U ⊆ G.image diff := by
    intro z hz
    obtain ⟨p,hp⟩ := card_eq_one.mp (mem_filter.mp hz).2
    have mem : p ∈ fiber z := by rw [hp]; exact mem_singleton_self _
    obtain ⟨old,eq⟩ := mem_filter.mp mem
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨old,ne,?_⟩,eq⟩
    intro u hu v hv same
    have uv : (u,v) ∈ fiber z :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,same.trans eq⟩
    rw [hp,mem_singleton] at uv
    exact congrArg Prod.fst uv
  have count : 80 ≤ G.card := enough.trans ((card_le_card incl).trans card_image_le)
  simpa only [G,P,card_filter,Finset.sum_product] using count

theorem anchors (large : 90 ≤ n) (A : Fin n → Finset (Fin n)) (I : Finset (Fin n))
    (num : I.card = 8) (size : ∀ i ∈ I, (A i).card=10)
    (cover : ∀ i∈I, ∀ j∈I, i≠j → ∀ z : Fin n, ∃ y ∈ A i, y-z ∈ A j) :
    ∃ t : Finset (Fin n × Fin n), t ⊆ points A I ∧ t.card=4 ∧
      (∀ x∈t, ∀ y∈t, x≠y → good A x y) := by
  classical
  have numPoints : (points A I).card = 80 := by
    calc
      _ = ∑ _x∈points A I, (1:ℕ) := by simp
      _ = ∑ i∈I, ∑ _u∈A i, (1:ℕ) := pointSum A I (fun _ => 1)
      _ = ∑ _i∈I, (10:ℕ) := sum_congr rfl (fun i hi => by simp [size i hi])
      _ = 80 := by simp [num]
  have edges : 4480 ≤ ∑ x∈points A I, ((points A I).filter (good A x)).card := by
    rw [pointSum]
    calc
      4480 = ∑ _i∈I, (560:ℕ) := by simp [num]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        let c (j : Fin n) := ∑ u∈A i, ((A j).filter (fun v => good A (i,u) (j,v))).card
        calc
          560 = ∑ _j∈I.erase i, (80:ℕ) := by simp [card_erase_of_mem hi,num]
          _ ≤ ∑ j∈I.erase i, c j := by
            apply sum_le_sum
            intro j hj
            obtain ⟨ji,mem⟩ := mem_erase.mp hj
            exact manyGood large A i j ji.symm (size i hi) (size j mem)
              (cover i hi j mem ji.symm)
          _ ≤ ∑ j∈I, c j := sum_le_sum_of_subset (erase_subset i I)
          _ = ∑ u∈A i, ∑ j∈I, ((A j).filter (fun v => good A (i,u) (j,v))).card :=
            Finset.sum_comm
          _ = _ := by
            apply sum_congr rfl
            intro u _
            simp only [card_filter]
            exact (pointSum A I (fun y => if good A (i,u) y then 1 else 0)).symm
  apply clique (points A I) (good A) (anchorSym A) (fun x h => h.1 rfl)
  rw [numPoints]
  omega

end TorAnchor

namespace TorAnchor
open Finset ToroidalSmallColumns
variable {n : ℕ} [NeZero n]

theorem align (A : Fin n → Finset (Fin n)) (I : Finset (Fin n))
    (t : Finset (Fin n × Fin n)) (sub : t ⊆ points A I) (num : t.card=4)
    (ok : ∀ x∈t, ∀ y∈t, x≠y → good A x y) :
    ∃ (U : Finset (Fin n)) (v : Fin n → Fin n), U ⊆ I ∧ U.card=4 ∧
      (row A U v 0).card=4 ∧ (∀ y : Fin n, y≠0 → (row A U v y).card ≤ 1) := by
  classical
  let U := t.image Prod.fst
  have count : U.card=4 := by
    change (t.image Prod.fst).card=4
    rw [← num]
    apply card_image_iff.mpr
    intro x hx y hy same
    by_contra ne
    exact (ok x hx y hy ne).1 same
  have selected : ∀ i : Fin n, ∃ z : Fin n, i ∈ U → (i,z) ∈ t := by
    intro i
    by_cases hi : i ∈ U
    · obtain ⟨⟨j,z⟩,hz,eq⟩ := mem_image.mp hi
      change j=i at eq
      subst j
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose a mem using selected
  have marked (i : Fin n) (hi : i ∈ U) : i ∈ I ∧ a i ∈ A i := by
    obtain ⟨j,hj,hit⟩ := mem_biUnion.mp (sub (mem i hi))
    obtain ⟨z,hz,eq⟩ := mem_image.mp hit
    have ej : j=i := congrArg Prod.fst eq
    have ez : z=a i := congrArg Prod.snd eq
    subst j
    subst z
    exact ⟨hj,hz⟩
  let v := fun i => -a i
  have center : row A U v 0 = U := by
    ext i
    simp only [row,mem_filter,v,sub_neg_eq_add,zero_add]
    exact ⟨And.left,fun hi => ⟨hi,(marked i hi).2⟩⟩
  refine ⟨U,v,fun i hi => (marked i hi).1,count,by rw [center,count],?_⟩
  intro y hy
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨iu,left⟩ := mem_filter.mp hi
  obtain ⟨ju,right⟩ := mem_filter.mp hj
  by_contra ne
  have apart : (i,a i) ≠ (j,a j) := fun e => ne (congrArg Prod.fst e)
  have unique := (ok _ (mem i iu) _ (mem j ju) apart).2
  have li : y+a i ∈ A i := by simpa only [v,sub_neg_eq_add] using left
  have lj : y+a j ∈ A j := by simpa only [v,sub_neg_eq_add] using right
  have same : y+a i=a i := unique _ li _ lj (show y+a i-(y+a j)=a i-a j by abel)
  exact hy (add_right_cancel (same.trans (zero_add _).symm))

end TorAnchor

namespace ToroidalSide91Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide91Strong

theorem anchor_hist (l : K → ℕ) (sum : (∑ y,l y)=40) (center : l 0=4)
    (small : ∀ y : K, y≠0 → l y ≤ 1) : hist 4 l = [91-37,36,0,0,1] := by
  have shape (y : K) : l y = 0 ∨ l y = 1 ∨ l y = 4 := by
    by_cases h : y=0
    · exact Or.inr (Or.inr (h ▸ center))
    · have := small y h
      omega
  have unique : level l 4 = {0} := by
    ext y
    simp only [level,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      by_contra ne
      have := small y ne
      omega
    · rintro rfl
      exact center
  have missing (k : ℕ) (hk : k=2 ∨ k=3) : level l k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have atLevel : l y=k := (mem_filter.mp hy).2
    have := shape y
    omega
  have marks : (level l 1).card + 4*(level l 4).card = ∑ y, l y := by
    simp only [level,card_filter]
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rcases shape y with h|h|h <;> simp [h]
  have rows : (level l 0).card + (level l 1).card + (level l 4).card = 91 := by
    have total : (univ : Finset K).card = 91 := by rw [card_univ,Fintype.card_fin]
    simp only [level,card_filter]
    refine Eq.trans ?_ total
    rw [card_eq_sum_ones, ←sum_add_distrib, ←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rcases shape y with h|h|h <;> simp [h]
  rw [unique,card_singleton,sum] at marks
  rw [unique,card_singleton] at rows
  have one : (level l 1).card = 36 := by omega
  have zero : (level l 0).card = 91-37 := by omega
  change [(level l 0).card,(level l 1).card,(level l 2).card,(level l 3).card,
    (level l 4).card] = _
  rw [zero,one,missing 2 (Or.inl rfl),missing 3 (Or.inr rfl),unique,card_singleton,card_empty]

end ToroidalSide91Irreducible


namespace ToroidalSide91Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide91Strong

/-- Start with a quadruple at zero and 36 singleton rows, and follow the certified order on the other five columns. -/
theorem play_anchor (B : K → Finset K) (C : Finset K)
    (cover : ∀ i, (B i).Nonempty → i∈C)
    (meet : ∀ i j, i≠j → (B i).Nonempty → (B j).Nonempty → ∀z:K,hits (B i) (B j) z ≠ 0)
    (xs : List K) (p : xs.Perm C.toList)
    (sizes : xs.map (fun i => (B i).card) = [10,10,10,10,10,10,10,10,11])
    (win : Wins [11,10,10,10,10] [91-37,36,0,0,1]) :
    ∃ v : K→K, Reached (load B v) := by
  classical
  let f := fun i => (B i).card
  change xs.map f = [10,10,10,10,10,10,10,10,11] at sizes
  let I := (xs.take 8).toFinset
  have inc : I ⊆ C := by
    intro i hi
    exact mem_toList.mp (p.mem_iff.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi)))
  have eight : I.card = 8 := by
    have nd := (p.nodup_iff.mpr C.nodup_toList).sublist (List.take_sublist 8 xs)
    have len : xs.length=9 := by
      have eq := congrArg List.length sizes
      rw [List.length_map] at eq
      exact eq
    simp [I,List.toFinset_card_of_nodup nd,len]
  have ten (i : K) (hi : i ∈ I) : (B i).card=10 := by
    have mem : f i ∈ (xs.take 8).map f := List.mem_map_of_mem (List.mem_toFinset.mp hi)
    rw [List.map_take,sizes] at mem
    simpa [f,List.take] using mem
  have live (i : K) (hi : i∈I) : (B i).Nonempty := card_pos.mp (by rw [ten i hi]; decide)
  have all : ∀ i∈I, ∀ j∈I, i≠j → ∀z:K, ∃y∈B i, y-z∈B j := by
    intro i hi j hj ne z
    have pos := Nat.pos_of_ne_zero (meet i j ne (live i hi) (live j hj) z)
    obtain ⟨y,hy⟩ := card_pos.mp pos
    exact ⟨y,mem_filter.mp hy⟩
  obtain ⟨t,inside,num,ok⟩ := TorAnchor.anchors (n:=91) (by decide) B I eight ten all
  obtain ⟨U,v,sub,four,center,small⟩ := TorAnchor.align B I t inside num ok
  let l := fun y => (row B U v y).card
  have total : (∑ y, l y)=40 := by
    rw [show (∑ y,l y)=∑ j∈U,(B j).card from row_sum B U v]
    have c : (∑ j∈U,(B j).card) = U.card*10 := sum_const_nat (fun j hj => ten j (sub hj))
    rw [c,four]
  have history := anchor_hist l total center small
  have upper (y : K) : l y ≤ 4 := by
    by_cases z : y=0
    · subst y; exact center.le
    exact (small y z).trans (by decide)
  let V := C \ U
  have dis : Disjoint U V := disjoint_left.mpr (fun _ hi hv => (mem_sdiff.mp hv).2 hi)
  have joined : U ∪ V = C := by
    ext i
    simp only [V,mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun m => inc (sub m)) And.left,
      fun hi => or_iff_not_imp_left.mpr (fun no => ⟨hi,no⟩)⟩
  have nd : (U.toList++V.toList).Nodup := by
    refine List.nodup_append.mpr ⟨U.nodup_toList,V.nodup_toList,?_⟩
    intro i hi j hj eq
    subst j
    exact disjoint_left.mp dis (mem_toList.mp hi) (mem_toList.mp hj)
  have perm : (U.toList++V.toList).Perm C.toList := by
    apply (List.perm_ext_iff_of_nodup nd C.nodup_toList).mpr
    intro i
    simp only [List.mem_append,mem_toList,← mem_union,joined]
  have head : U.toList.map f = [10,10,10,10] := by
    have e := (List.map_eq_replicate_iff (l:=U.toList) (f:=f) (b:=10)).mpr
      (fun i hi => ten i (sub (mem_toList.mp hi)))
    rw [length_toList,four] at e
    exact e
  have rest : [11,10,10,10,10].Perm (V.toList.map f) := by
    have both := (p.trans perm.symm).map f
    rw [sizes,List.map_append,head] at both
    have regroup : ([10,10,10,10,10,10,10,10,11] : List ℕ).Perm ([10,10,10,10] ++ [11,10,10,10,10]) := by decide
    exact (List.perm_append_left_iff [10,10,10,10]).mp (regroup.symm.trans both)
  have lift : Relation.Comp (fun vals ids => vals=List.map f ids) List.Perm [11,10,10,10,10] V.toList := by
    rw [List.eq_map_comp_perm]
    exact rest
  obtain ⟨cols,eq,ord⟩ := lift
  rw [eq,←history] at win
  obtain ⟨w,done⟩ := follow B cols (ord.nodup_iff.mpr V.nodup_toList) l upper win
  let z := fun i => if i∈U then v i else w i
  have same : load B z = finish B l cols w := by
    funext y
    have vs : cols.toFinset=V := by
      ext i
      rw [List.mem_toFinset,ord.mem_iff,mem_toList]
    have split : row B univ z y = row B U v y ∪ row B V w y := by
      ext i
      simp only [row,mem_union,mem_filter,mem_univ,true_and,z]
      by_cases hi : i∈U
      · have no : i∉V := fun m => disjoint_left.mp dis hi m
        simp [hi,no]
      · have ins : y-w i ∈ B i → i∈V := fun h => mem_sdiff.mpr ⟨cover i ⟨_,h⟩,hi⟩
        simp only [hi,if_false,false_and,false_or]
        exact ⟨fun h => ⟨ins h,h⟩,And.right⟩
    have apart : Disjoint (row B U v y) (row B V w y) :=
      dis.mono (filter_subset _ _) (filter_subset _ _)
    unfold load finish
    rw [split,card_union_of_disjoint apart,vs]
  exact ⟨z,by rw [same]; exact done⟩

end ToroidalSide91Irreducible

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
namespace ToroidalSide91Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide91Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→91 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 91 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,s ≠ [10,10,10,10,10,10,10,10,11] → ∃w,w.Perm s ∧ Wins w [91,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=91)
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
  change c.sum=91 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 91 ≤ x*y) := by
    rw [eq]
    apply sizes_pairwise _ _ (p.nodup_iff.mpr C.nodup_toList)
    intro i hi j hj ne
    have h : (∑ _z:K, 1) ≤ ∑ z:K,hits (B i) (B j) z :=
      sum_le_sum (fun z _ => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (separated i j ne (on i hi) (on j hj) z)))
    rw [sum_hits] at h
    simpa [f,K] using h
  have mem := listed s (order.sum_eq.trans data.1) (fun x h=> data.2 _ (order.mem_iff.mp h)) sorted large
  by_cases same : s = [10,10,10,10,10,10,10,10,11]
  · exact play_anchor B C cover separated xs p (eq.symm.trans same) afterAnchors
  obtain ⟨w,ord,win⟩:=winner s mem same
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=91)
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

end ToroidalSide91Irreducible
end

section
namespace ToroidalSide91Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide91Strong
theorem shape91 (A : K→Finset K) (mass : (∑i,(A i).card)=91)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide91Irreducible
end
end ToroidalR8Vertical91

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  ToroidalR8Vertical91.ToroidalSide91Irreducible.shape91
