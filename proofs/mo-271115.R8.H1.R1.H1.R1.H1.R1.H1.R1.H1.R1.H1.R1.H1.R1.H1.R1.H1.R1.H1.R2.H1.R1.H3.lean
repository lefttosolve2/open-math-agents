import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-! Rotate columns of a 63 by 63 board to meet the bounds for rows of size two to four.
Only the final column may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical63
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
namespace ToroidalSide63Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (63*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 63+15 ∧ 3*(3*t+4*q) ≤ 63+8 ∧ 3*p+2*(3*t+4*q) ≤ 63+1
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

end ToroidalSide63Strong
end

section
namespace ToroidalSide63Irreducible
open ToroidalSide63Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t < 8 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=63-r-2*p-3*t
  [63-(y+p+t),y,p,t,0]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=63-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 63 ∧ (t=0 ∨ bound < 63*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound < 63*(b*first+c*j)))
/-- All permitted last moves are bounded by the greatest affordable number of
single hits. Hits on triple rows now create rows of size four. -/
def finalMove (a p t : ℕ) (prices : ℕ×ℕ×ℕ) : Bool :=
  let y:=63-a-2*p-3*t
  let (b,c,d):=prices
  let limit:=a*(b*y+c*p+d*t)/63
  decide (0 < b) &&
    (List.range (min t a+1)).all (fun k =>
      (List.range (min p (a-k)+1)).all (fun g =>
        let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
        decide (limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k)))

def stepOK (rest : List ℕ) (a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  if rest=[] then finalMove a p t prices else smallMove (a+rest.sum) a p t prices nextCap

private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 4 a [x,y,p,t,0] [e,f,g,k,0] [0,b,c,d,0] =
      ((63*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(63*(e:ℤ)-a*x)+(b:ℤ)*(63*f-a*y)+(c:ℤ)*(63*g-a*p)+(d:ℤ)*(63*k-a*t)+0*(63*0-a*0)=_
  push_cast
  ring

private theorem final_bound (a p t e f g k b c d : ℕ)
    (check : finalMove a p t (b,c,d)=true)
    (mass : e+(f+(g+(k+0)))=a) (hy : f ≤ 63-a-2*p-3*t) (hp : g ≤ p) (ht : k ≤ t)
    (sc : 63*(b*f+c*g+d*k) ≤ a*(b*(63-a-2*p-3*t)+c*p+d*t)) :
    permitted (p-g+f) (t-k+g) k := by
  let y:=63-a-2*p-3*t
  let limit:=a*(b*y+c*p+d*t)/63
  let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
  obtain ⟨bpos,all⟩:=Bool.and_eq_true_iff.mp check
  have hb : 0 < b := of_decide_eq_true bpos
  have ik : k∈List.range (min t a+1) := List.mem_range.mpr (by omega)
  have ig : g∈List.range (min p (a-k)+1) := List.mem_range.mpr (by omega)
  have rule : limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k ik) g ig)
  have cost : b*f+c*g+d*k ≤ limit := by
    change 63*(b*f+c*g+d*k) ≤ a*(b*y+c*p+d*t) at sc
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
  let y:=63-(a+rest.sum)-2*p-3*t
  let x:=63-(y+p+t)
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
  have sc : 63*(b*f+c*g+d*k) ≤ bound := by
    have z : ((63*(b*f+c*g+d*k):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  have input : a+rest.sum+2*p+3*t ≤ 63 ∧ (t=0 ∨ bound < 63*d) := of_decide_eq_true ok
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound < 63*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
end ToroidalSide63Irreducible
end

section
namespace ToroidalSide63Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,1,9),(1,3,0),(1,1,7),(1,1,10),(1,1,8),(1,1,2),(1,1,11),(1,1,6),(1,1,12),(1,2,7),(1,3,7),(1,2,6),(1,2,8),(1,4,0),(1,2,10),(1,1,14),(1,2,9),(1,2,2),(1,1,13),(1,1,5),(2,3,0),(1,2,11),(2,5,0),(1,3,6),(3,4,0),(1,1,4),(1,3,8),(2,3,22),(2,3,16),(2,3,20),(3,4,24),(2,3,17),(2,3,14),(2,3,15),(1,2,3),(1,3,5),(1,2,5),(1,5,0),(126,567,0),(1,4,7),(2,5,12),(1,1,15),(441,504,0),(1,2,12),(17500,25000,172901),(1,1,17),(8405,11767,83436),(14045,19663,96991),(3,4,21),(2,3,18),(2,3,13),(168,231,1),(327,759,159),(186,237,243),(91,108,13),(36,57,33),(299,806,137),(244,316,162),(378,441,378),(373,621,447),(835,2505,1447),(332,1214,589),(1065,1413,517),(242,423,225),(209,627,403),(204,531,342),(61,244,97),(90,100,60),(35,105,63),(105,280,168),(73,165,99),(11,58,20),(70,245,98),(705,1643,873),(700,1435,861),(285,665,523),(725,1425,845),(235,723,283),(375,1417,525),(92,113,77),(107,173,107),(2,47,12),(90,315,126),(35,99,38),(27,189,63),(40,53,39),(83,274,93),(26,87,27),(81,195,78),(76,167,71),(43,267,89),(46,251,87),(139,714,238),(124,607,223),(125,561,187),(149,621,207),(137,597,199)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x0,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0xf,0x4081020408102040810204081,0⟩,
  ⟨[4],0xc51c92cd3d1,0xc98c080000000000000000000000000c18302040000000000000000000000810204081020000000000000000001020408102040810000000000000002040810204081020408000000000004081020408102040810204000000008102040810204081020408102000010204081020408102040810204081,0⟩,
  ⟨[5],0x10724b34f453,0x62c380480000000000000000000003060c183020400000000000000000060c183060c081020000000000000004081020408102040810000000000008102040810204081020408000000010204081020408102040810204000020408102040810204081020408102040810204081020408102040810204081,0⟩,
  ⟨[6],0xc624b34f453,0xbf78480000000000000000000000bb72dda120400000000000000000b20c183060c081020000000000000004081060c18302040810000000000008102040810204081020408000000010204081020408102040810204000020408102040810204081020408102040810204081020408102040810204081,0⟩,
  ⟨[7],0x8520a30e412,0x160480000000000000000000000015eb551204000000000000000000150a952a54089120000000000000002983060c1830204081000000000000010204081020c081020408000000000204081020408102040810204000000408102040810204081020408102000810204081020408102040810204081,0⟩,
  ⟨[8],0x441c930e412,0x13000000000000000000000000002951122400000000000000000000284f9d34489120000000000000000003060c183020408100000000000001020c183060c081020408000000000204081020408102040810204000000408102040810204081020408102000810204081020408102040810204081,0⟩,
  ⟨[9],0x441882cd3d1,0x1300000000000000000000000000264b122400000000000000000000004a9320489120000000000000000000060c1831204081000000000000008e0c183060c081020408000000000004081020000302040810204000000008102040810204081020408102000010204081020408102040810204081,0⟩,
  ⟨[10],0x314828d3d1,0x462a240000000000000000000000008b10489120000000000000000000860c1831204081000000000000000108183060c081020408000000000004000060c18302040810204000000008102040810204081020408102000010204081020408102040810204081,0⟩,
  ⟨[11],0x210724c390,0x82240000000000000000000000000100489120000000000000000000000c1831204081000000000000000001f83060c481020408000000000001f3d060c1830204081020400000000010204080060c081020408102000000204081020408102040810204081,0⟩,
  ⟨[12],0x10c524b34f,0x240000000000000000000000000000a89120000000000000000000000003c1204081000000000000000001d83060c48102040800000000000003a060c18302040810204000000000000e4183060c081020408102000000004081020418302040810204081,0⟩,
  ⟨[13],0x8418828c,0x912000000000000000000000000001204081000000000000000000000000c48102040800000000000000000001830204081020400000000000000003060c081020408102000000000000060c18302040810204081,0⟩,
  ⟨[14],0x418828c,0x2a04081000000000000000000000000c48102040800000000000000000001830204081020400000000000000003060c081020408102000000000000060c18302040810204081,0⟩,
  ⟨[15],0x418828c,0x2a0408100000000000000000000000e048102040800000000000000000001830204081020400000000000000003060c0810204081020000000000006e0c18302040810204081,0⟩,
  ⟨[16],0x9,0x302040810204081,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x9,0x302040810204081,0⟩,
  ⟨[18],0x9,0x302040810204081,0⟩,
  ⟨[19],0x8,0x2040810204081,0⟩,
  ⟨[20],0x8,0x2040810204081,0⟩,
  ⟨[21],0x8,0x2040810204081,0⟩,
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
  ⟨[63],0x1,0x1,0⟩]
def gateData2 : Array RowGate := #[
  ⟨[8,8],0x11482cd,0x70000000000000000000000000810102040000000000000000000068d1a183060c1800000000000000b8d162c58b162c3060c000000000000000000000000000000000,7⟩,
  ⟨[9,7],0x10c728e,0xc00000000000000000000000000000e1c380000000000000000000020282040808100000000000000000b20183060c1840810000000000000000000000000000000000,6⟩,
  ⟨[9,8],0xc728d,0x81c380000000000000000000025282040810100000000000000003616403060c1830810000000000000000000000000000000000,7⟩,
  ⟨[9,9],0x8624c,0x103800000000000000000000002020408102000000000000000000162c3060c1830610000000000000000000000000000000000,8⟩,
  ⟨[10,7],0x8628d,0x286000000000000000000000006a102040e1c000000000000000344a18308102040808000000000000000000000000000000000,6⟩,
  ⟨[10,8],0x8628c,0x645000000000000000000000004648204081c000000000000000332040306102040810000000000000000000000000000000000,7⟩,
  ⟨[10,9],0x4524c,0x500000000000000000000000002020408100000000000000000048403060c2040810000000000000380000000000000000000,8⟩,
  ⟨[10,10],0x524b,0x5040408100000000000000000048408060c1840810000000000000000800000000000000000,9⟩,
  ⟨[11,6],0x8628e,0x4c980000000000000000000000641c38a142800000000000000022464840408102040e000000000000000000000000000000000,5⟩,
  ⟨[11,7],0x4524d,0x98000000000000000000000000843871428000000000000000004450408081020408000000000000000000000000000000000,6⟩,
  ⟨[11,8],0x4524b,0xb0000000000000000000000000843870e28000000000000000004050a08101020408000000000000000000000000000000000,7⟩,
  ⟨[11,9],0x41cb,0x9070e1c000000000000000000000a08102020408000000000000000000000000000000000,8⟩,
  ⟨[11,10],0x418a,0x9070e1c000000000000000000000008102040408000000000000000000000000000000000,9⟩,
  ⟨[11,11],0x3189,0x40e1c000000000000000000000006102040808000000000000000000000000000000000,10⟩,
  ⟨[12,6],0x4420c,0x1880000000000000000000000000060c1858000000000000000000048204081c3870e000000000000000000000000000000000,5⟩,
  ⟨[12,7],0x41cb,0x50c183000000000000000000000090408103870e000000000000000000000000000000000,6⟩]
def gateData3 : Array RowGate := #[
  ⟨[12,8],0x41cb,0xf8a183000000000000000000000090408102070e000000000000006000000000000000000,7⟩,
  ⟨[12,9],0x318a,0x1f143000000000000000000000000408102040e000000000000000000000000000000000,8⟩,
  ⟨[12,10],0x3189,0x191428000000000000000000000008081020408000000000000000000000000000000000,9⟩,
  ⟨[12,11],0x2149,0x3228000000000000000000000000101020408000000000000000000200000000000000,10⟩,
  ⟨[12,12],0x2148,0xe28000000000000000000000000282020408000000000000000000004000000000000,11⟩,
  ⟨[13,5],0x220d,0x264c0000000000000000000c03870e2850a14000000000000380000000000000000000,4⟩,
  ⟨[13,6],0x31cb,0x16264c000000000000000000000c870e1c50a14000000000000006000000000000000000,5⟩,
  ⟨[13,7],0x218b,0x2c4c0000000000000000000000070e1c38a14000000000000000010000000000000000,6⟩,
  ⟨[13,8],0x218a,0x2c580000000000000000000000040e1c38714000000000000000000200000000000000,7⟩,
  ⟨[13,9],0x218a,0x1858000000000000000000000004081c3870e000000000000000000000000000000000,8⟩,
  ⟨[13,10],0x2148,0x5e3000000000000000000000000008103870e000000000000000000000000000000000,9⟩,
  ⟨[13,11],0x148,0x24102070e000000000000000000000000000000000,10⟩,
  ⟨[13,12],0x6,0x0,11⟩,
  ⟨[13,13],0x6,0x0,12⟩,
  ⟨[14,5],0x18c,0xa142860c180000000000005c0000200000000000000,4⟩,
  ⟨[14,6],0x118b,0xb400000000000000000000000a142850c18000000000000006000000000000000000,5⟩]
def gateData4 : Array RowGate := #[
  ⟨[14,7],0x18b,0x7142850a180000000000000070c0000000000000000,6⟩,
  ⟨[14,8],0x7,0x0,7⟩,
  ⟨[14,9],0x7,0x0,8⟩,
  ⟨[14,10],0x7,0x0,9⟩,
  ⟨[14,11],0x6,0x0,10⟩,
  ⟨[14,12],0x6,0x0,11⟩,
  ⟨[14,13],0x6,0x0,12⟩,
  ⟨[14,14],0x5,0x0,13⟩,
  ⟨[15,5],0x8,0x0,4⟩,
  ⟨[15,6],0x8,0x0,5⟩,
  ⟨[15,7],0x7,0x0,6⟩,
  ⟨[15,8],0x7,0x0,7⟩,
  ⟨[15,9],0x7,0x0,8⟩,
  ⟨[15,10],0x6,0x0,9⟩,
  ⟨[15,11],0x6,0x0,10⟩,
  ⟨[15,12],0x6,0x0,11⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,13],0x5,0x0,12⟩,
  ⟨[15,14],0x5,0x0,13⟩,
  ⟨[15,15],0x5,0x0,14⟩,
  ⟨[16,4],0x8,0x0,3⟩,
  ⟨[16,5],0x8,0x0,4⟩,
  ⟨[16,6],0x7,0x0,5⟩,
  ⟨[16,7],0x7,0x0,6⟩,
  ⟨[16,8],0x7,0x0,7⟩,
  ⟨[16,9],0x6,0x0,8⟩,
  ⟨[16,10],0x6,0x0,9⟩,
  ⟨[16,11],0x6,0x0,10⟩,
  ⟨[16,12],0x5,0x0,11⟩,
  ⟨[16,13],0x5,0x0,12⟩,
  ⟨[16,14],0x5,0x0,13⟩,
  ⟨[16,15],0x5,0x0,14⟩,
  ⟨[16,16],0x1,0x0,15⟩]
def gateData6 : Array RowGate := #[
  ⟨[17,4],0x8,0x0,3⟩,
  ⟨[17,5],0x7,0x0,4⟩,
  ⟨[17,6],0x7,0x0,5⟩,
  ⟨[17,7],0x7,0x0,6⟩,
  ⟨[17,8],0x6,0x0,7⟩,
  ⟨[17,9],0x6,0x0,8⟩,
  ⟨[17,10],0x6,0x0,9⟩,
  ⟨[17,11],0x5,0x0,10⟩,
  ⟨[17,12],0x5,0x0,11⟩,
  ⟨[17,13],0x1,0x0,12⟩,
  ⟨[17,14],0x1,0x0,13⟩,
  ⟨[17,15],0x1,0x0,14⟩,
  ⟨[17,16],0x1,0x0,15⟩,
  ⟨[17,17],0x1,0x0,16⟩,
  ⟨[18,4],0x7,0x0,3⟩,
  ⟨[18,5],0x7,0x0,4⟩]
def gateData7 : Array RowGate := #[
  ⟨[18,6],0x7,0x0,5⟩,
  ⟨[18,7],0x6,0x0,6⟩,
  ⟨[18,8],0x6,0x0,7⟩,
  ⟨[18,9],0x6,0x0,8⟩,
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
  ⟨[19,5],0x7,0x0,4⟩,
  ⟨[19,6],0x6,0x0,5⟩]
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
  ⟨[22,15],0x1,0x0,14⟩,
  ⟨[22,16],0x1,0x0,15⟩,
  ⟨[22,17],0x1,0x0,16⟩]
def gateData12 : Array RowGate := #[
  ⟨[22,18],0x1,0x0,17⟩,
  ⟨[22,19],0x1,0x0,18⟩,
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
  ⟨[23,16],0x1,0x0,15⟩]
def gateData13 : Array RowGate := #[
  ⟨[23,17],0x1,0x0,16⟩,
  ⟨[24,3],0x1,0x0,2⟩,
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
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩]
def gateData14 : Array RowGate := #[
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[25,6],0x1,0x0,5⟩,
  ⟨[25,7],0x1,0x0,6⟩,
  ⟨[25,8],0x1,0x0,7⟩,
  ⟨[25,9],0x1,0x0,8⟩,
  ⟨[25,10],0x1,0x0,9⟩,
  ⟨[25,11],0x1,0x0,10⟩,
  ⟨[25,12],0x1,0x0,11⟩,
  ⟨[25,13],0x1,0x0,12⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩,
  ⟨[26,5],0x1,0x0,4⟩,
  ⟨[26,6],0x1,0x0,5⟩,
  ⟨[26,7],0x1,0x0,6⟩,
  ⟨[26,8],0x1,0x0,7⟩,
  ⟨[26,9],0x1,0x0,8⟩]
def gateData15 : Array RowGate := #[
  ⟨[26,10],0x1,0x0,9⟩,
  ⟨[26,11],0x1,0x0,10⟩,
  ⟨[27,3],0x1,0x0,2⟩,
  ⟨[27,4],0x1,0x0,3⟩,
  ⟨[27,5],0x1,0x0,4⟩,
  ⟨[27,6],0x1,0x0,5⟩,
  ⟨[27,7],0x1,0x0,6⟩,
  ⟨[27,8],0x1,0x0,7⟩,
  ⟨[27,9],0x1,0x0,8⟩,
  ⟨[28,3],0x1,0x0,2⟩,
  ⟨[28,4],0x1,0x0,3⟩,
  ⟨[28,5],0x1,0x0,4⟩,
  ⟨[28,6],0x1,0x0,5⟩,
  ⟨[28,7],0x1,0x0,6⟩,
  ⟨[29,3],0x1,0x0,2⟩,
  ⟨[29,4],0x1,0x0,3⟩]
def gateData16 : Array RowGate := #[
  ⟨[29,5],0x1,0x0,4⟩,
  ⟨[30,3],0x1,0x0,2⟩,
  ⟨[32,31],0x1,0x0,30⟩,
  ⟨[33,30],0x1,0x0,29⟩,
  ⟨[34,29],0x1,0x0,28⟩,
  ⟨[35,28],0x1,0x0,27⟩,
  ⟨[36,27],0x1,0x0,26⟩,
  ⟨[37,26],0x1,0x0,25⟩,
  ⟨[38,25],0x1,0x0,24⟩,
  ⟨[39,24],0x1,0x0,23⟩,
  ⟨[40,23],0x1,0x0,22⟩,
  ⟨[41,22],0x1,0x0,21⟩,
  ⟨[42,21],0x1,0x0,20⟩,
  ⟨[43,20],0x1,0x0,19⟩,
  ⟨[44,19],0x1,0x0,18⟩,
  ⟨[45,18],0x1,0x0,17⟩]
def gateData17 : Array RowGate := #[
  ⟨[46,17],0x1,0x0,16⟩,
  ⟨[47,16],0x1,0x0,15⟩,
  ⟨[48,15],0x1,0x0,14⟩,
  ⟨[49,14],0x1,0x0,13⟩,
  ⟨[50,13],0x1,0x0,12⟩,
  ⟨[51,12],0x1,0x0,11⟩,
  ⟨[52,11],0x1,0x0,10⟩,
  ⟨[53,10],0x1,0x0,9⟩,
  ⟨[54,9],0x1,0x0,8⟩,
  ⟨[55,8],0x1,0x0,7⟩,
  ⟨[56,7],0x1,0x0,6⟩,
  ⟨[57,6],0x1,0x0,5⟩,
  ⟨[58,5],0x1,0x0,4⟩,
  ⟨[59,4],0x1,0x0,3⟩,
  ⟨[60,3],0x1,0x0,2⟩,
  ⟨[61,2],0x1,0x0,1⟩]
def gateData18 : Array RowGate := #[
  ⟨[8,8,8],0x3189,0x1b162c00000000000000000000000f1e3cb8b16000000000000000000204081000000000,32⟩,
  ⟨[9,8,8],0x2188,0x1a1800000000000000000000000f1e3c58b16000000000000000000004081000000000,32⟩,
  ⟨[9,9,7],0x1108,0x18000000000000000000000000003c78b16000000000000000000004081000000000,33⟩,
  ⟨[9,9,8],0x1108,0x18000000000000000000000000003c78b16000000000000000000004081020000000,34⟩,
  ⟨[9,9,9],0x107,0xb078b16000000000000000000000081020000000,35⟩,
  ⟨[9,10,10],0x107,0x6cd8b16000000000000000000000081020400000,39⟩,
  ⟨[10,8,8],0x1107,0x2000000000000000000000000000343060c000000000000000000000081020000000,32⟩,
  ⟨[10,9,7],0x108,0x386860c000000000000000000004081020000000,33⟩,
  ⟨[10,9,8],0x1107,0x1800000000000000000000000000386860c000000000000000000000081020000000,34⟩,
  ⟨[10,9,9],0xc7,0x70b0c000000000000000000000081020400000,35⟩,
  ⟨[10,10,7],0x107,0x387060c000000000000000000000081020400000,36⟩,
  ⟨[10,10,8],0x107,0x3870b0c000000000000000000000081020400000,37⟩,
  ⟨[10,10,9],0xc7,0x70b16000000000000000000000681020400000,38⟩,
  ⟨[10,10,10],0xc6,0x158b16000000000000000000000001020400000,39⟩,
  ⟨[11,8,8],0x107,0x343060c000000000000000000000081020000000,32⟩,
  ⟨[11,9,7],0xc7,0x6860c000000000000000000000141020000000,33⟩]
def gateData19 : Array RowGate := #[
  ⟨[11,9,8],0xc7,0x6860c000000000000000000000681020000000,34⟩,
  ⟨[11,9,9],0xc7,0x7060c000000000000000000000081020400000,35⟩,
  ⟨[11,10,7],0xc7,0xf060c000000000000000000000682820400000,36⟩,
  ⟨[11,10,8],0xc7,0x7060c000000000000000000000081020400000,37⟩,
  ⟨[11,10,9],0xc5,0x70d0c000000000000000000000000020400000,38⟩,
  ⟨[11,10,10],0x5,0x20400000,39⟩,
  ⟨[11,11,6],0xc7,0xf060c000000000000000000000142820400000,40⟩,
  ⟨[11,11,7],0xc7,0x70d0c000000000000000000000141020400000,41⟩,
  ⟨[11,11,8],0xc5,0x70d0c000000000000000000000000020400000,42⟩,
  ⟨[11,11,9],0x5,0x20400000,43⟩,
  ⟨[11,11,10],0x4,0x400000,44⟩,
  ⟨[11,11,11],0x4,0x400000,45⟩,
  ⟨[12,8,8],0x5,0x20000000,32⟩,
  ⟨[12,9,7],0x5,0x20400000,33⟩,
  ⟨[12,9,8],0x5,0x20000000,34⟩,
  ⟨[12,9,9],0x5,0x20400000,35⟩]
def gateData20 : Array RowGate := #[
  ⟨[12,10,7],0x5,0x20400000,36⟩,
  ⟨[12,10,8],0x5,0x20400000,37⟩,
  ⟨[12,10,9],0x5,0x50400000,38⟩,
  ⟨[12,10,10],0x4,0x400000,39⟩,
  ⟨[12,11,6],0x5,0x20400000,40⟩,
  ⟨[12,11,7],0x5,0x50400000,41⟩,
  ⟨[12,11,8],0x5,0x50400000,42⟩,
  ⟨[12,11,9],0x4,0x400000,43⟩,
  ⟨[12,11,10],0x4,0x400000,44⟩,
  ⟨[12,11,11],0x4,0x408000,45⟩,
  ⟨[12,12,6],0x5,0x50400000,46⟩,
  ⟨[12,12,7],0x5,0x50a00000,47⟩,
  ⟨[12,12,8],0x4,0x400000,48⟩,
  ⟨[12,12,9],0x4,0x408000,49⟩,
  ⟨[12,12,10],0x4,0x408000,50⟩,
  ⟨[12,12,11],0x4,0xa08000,51⟩]
def gateData21 : Array RowGate := #[
  ⟨[12,12,12],0x3,0x8000,52⟩,
  ⟨[13,8,8],0x5,0x20000000,32⟩,
  ⟨[13,9,7],0x5,0x20400000,33⟩,
  ⟨[13,9,8],0x5,0x20400000,34⟩,
  ⟨[13,9,9],0x5,0x20400000,35⟩,
  ⟨[13,10,7],0x5,0x20400000,36⟩,
  ⟨[13,10,8],0x5,0x20400000,37⟩,
  ⟨[13,10,9],0x4,0x400000,38⟩,
  ⟨[13,10,10],0x4,0xa00000,39⟩,
  ⟨[13,11,6],0x5,0x20400000,40⟩,
  ⟨[13,11,7],0x5,0x50400000,41⟩,
  ⟨[13,11,8],0x4,0x400000,42⟩,
  ⟨[13,11,9],0x4,0xa00000,43⟩,
  ⟨[13,11,10],0x4,0x400000,44⟩,
  ⟨[13,11,11],0x4,0x408000,45⟩,
  ⟨[13,12,6],0x5,0x50408000,46⟩]
def gateData22 : Array RowGate := #[
  ⟨[13,12,7],0x4,0xa00000,47⟩,
  ⟨[13,12,8],0x4,0xa00000,48⟩,
  ⟨[13,12,9],0x4,0x408000,49⟩,
  ⟨[13,12,10],0x4,0x408000,50⟩,
  ⟨[13,12,11],0x3,0x8000,51⟩,
  ⟨[13,12,12],0x3,0x8000,52⟩,
  ⟨[13,13,5],0x5,0x2a2214000,53⟩,
  ⟨[13,13,6],0x4,0xa08000,54⟩,
  ⟨[13,13,7],0x4,0xa14000,55⟩,
  ⟨[13,13,8],0x4,0xa08000,56⟩,
  ⟨[13,13,9],0x4,0xa08000,57⟩,
  ⟨[13,13,10],0x3,0x8000,58⟩,
  ⟨[13,13,11],0x3,0x14000,59⟩,
  ⟨[13,13,12],0x1,0x0,60⟩,
  ⟨[13,13,13],0x1,0x0,61⟩,
  ⟨[14,8,8],0x5,0x20000000,32⟩]
def gateData23 : Array RowGate := #[
  ⟨[14,9,7],0x5,0x20400000,33⟩,
  ⟨[14,9,8],0x5,0x20400000,34⟩,
  ⟨[14,9,9],0x4,0x400000,35⟩,
  ⟨[14,10,7],0x5,0x50400000,36⟩,
  ⟨[14,10,8],0x4,0x400000,37⟩,
  ⟨[14,10,9],0x4,0x400000,38⟩,
  ⟨[14,10,10],0x4,0xa00000,39⟩,
  ⟨[14,11,6],0x5,0x50400000,40⟩,
  ⟨[14,11,7],0x4,0x400000,41⟩,
  ⟨[14,11,8],0x4,0x400000,42⟩,
  ⟨[14,11,9],0x4,0xa08000,43⟩,
  ⟨[14,11,10],0x4,0xa00000,44⟩,
  ⟨[14,11,11],0x1,0x0,45⟩,
  ⟨[14,12,6],0x4,0x408000,46⟩,
  ⟨[14,12,7],0x4,0xa08000,47⟩,
  ⟨[14,12,8],0x4,0xa08000,48⟩]
def gateData24 : Array RowGate := #[
  ⟨[14,12,9],0x4,0xa08000,49⟩,
  ⟨[14,12,10],0x1,0x0,50⟩,
  ⟨[14,12,11],0x1,0x0,51⟩,
  ⟨[14,12,12],0x1,0x0,52⟩,
  ⟨[14,13,5],0x4,0x2214000,53⟩,
  ⟨[14,13,6],0x4,0xa08000,54⟩,
  ⟨[14,13,7],0x4,0x2214000,55⟩,
  ⟨[14,13,8],0x4,0xa14000,56⟩,
  ⟨[14,13,9],0x1,0x0,57⟩,
  ⟨[14,13,10],0x1,0x0,58⟩,
  ⟨[14,13,11],0x1,0x0,59⟩,
  ⟨[14,13,12],0x1,0x0,60⟩,
  ⟨[14,13,13],0x1,0x0,61⟩,
  ⟨[14,14,5],0x4,0x5244000,62⟩,
  ⟨[14,14,6],0x4,0x2214000,63⟩,
  ⟨[14,14,7],0x4,0x2244000,64⟩]
def gateData25 : Array RowGate := #[
  ⟨[14,14,8],0x1,0x0,65⟩,
  ⟨[14,14,9],0x1,0x0,66⟩,
  ⟨[14,14,10],0x1,0x0,67⟩,
  ⟨[14,14,11],0x1,0x0,68⟩,
  ⟨[14,14,12],0x1,0x0,69⟩,
  ⟨[14,14,13],0x1,0x0,70⟩,
  ⟨[14,14,14],0x1,0x0,71⟩,
  ⟨[15,8,8],0x5,0x20000000,32⟩,
  ⟨[15,9,7],0x5,0x20400000,33⟩,
  ⟨[15,9,8],0x4,0x400000,34⟩,
  ⟨[15,9,9],0x4,0x400000,35⟩,
  ⟨[15,10,7],0x4,0x400000,36⟩,
  ⟨[15,10,8],0x4,0x400000,37⟩,
  ⟨[15,10,9],0x1,0x0,38⟩,
  ⟨[15,10,10],0x1,0x0,39⟩,
  ⟨[15,11,6],0x4,0x400000,40⟩]
def gateData26 : Array RowGate := #[
  ⟨[15,11,7],0x4,0xa00000,41⟩,
  ⟨[15,11,8],0x1,0x0,42⟩,
  ⟨[15,11,9],0x1,0x0,43⟩,
  ⟨[15,11,10],0x1,0x0,44⟩,
  ⟨[15,11,11],0x1,0x0,45⟩,
  ⟨[15,12,6],0x4,0xa08000,46⟩,
  ⟨[15,12,7],0x1,0x0,47⟩,
  ⟨[15,12,8],0x1,0x0,48⟩,
  ⟨[15,12,9],0x1,0x0,49⟩,
  ⟨[15,12,10],0x1,0x0,50⟩,
  ⟨[15,12,11],0x1,0x0,51⟩,
  ⟨[15,12,12],0x1,0x0,52⟩,
  ⟨[15,13,5],0x4,0x2214000,53⟩,
  ⟨[15,13,6],0x1,0x0,54⟩,
  ⟨[15,13,7],0x1,0x0,55⟩,
  ⟨[15,13,8],0x1,0x0,56⟩]
def gateData27 : Array RowGate := #[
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
  ⟨[15,14,10],0x1,0x0,67⟩,
  ⟨[15,14,11],0x1,0x0,68⟩,
  ⟨[15,14,12],0x1,0x0,69⟩,
  ⟨[15,14,13],0x1,0x0,70⟩,
  ⟨[15,14,14],0x1,0x0,71⟩,
  ⟨[15,15,5],0x1,0x0,72⟩]
def gateData28 : Array RowGate := #[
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
  ⟨[16,8,8],0x1,0x0,32⟩,
  ⟨[16,9,7],0x1,0x0,33⟩,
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
  ⟨[17,8,8],0x1,0x0,32⟩,
  ⟨[17,9,7],0x1,0x0,33⟩,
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
  ⟨[17,16,4],0x1,0x0,83⟩,
  ⟨[17,16,5],0x1,0x0,84⟩,
  ⟨[17,16,6],0x1,0x0,85⟩,
  ⟨[17,16,7],0x1,0x0,86⟩,
  ⟨[17,16,8],0x1,0x0,87⟩]
def gateData36 : Array RowGate := #[
  ⟨[17,16,9],0x1,0x0,88⟩,
  ⟨[17,16,10],0x1,0x0,89⟩,
  ⟨[17,16,11],0x1,0x0,90⟩,
  ⟨[17,16,12],0x1,0x0,91⟩,
  ⟨[17,16,13],0x1,0x0,92⟩,
  ⟨[17,17,4],0x1,0x0,96⟩,
  ⟨[17,17,5],0x1,0x0,97⟩,
  ⟨[17,17,6],0x1,0x0,98⟩,
  ⟨[17,17,7],0x1,0x0,99⟩,
  ⟨[17,17,8],0x1,0x0,100⟩,
  ⟨[17,17,9],0x1,0x0,101⟩,
  ⟨[17,17,10],0x1,0x0,102⟩,
  ⟨[17,17,11],0x1,0x0,103⟩,
  ⟨[17,17,12],0x1,0x0,104⟩,
  ⟨[18,8,8],0x1,0x0,32⟩,
  ⟨[18,9,7],0x1,0x0,33⟩]
def gateData37 : Array RowGate := #[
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
  ⟨[18,12,8],0x1,0x0,48⟩,
  ⟨[18,12,9],0x1,0x0,49⟩]
def gateData38 : Array RowGate := #[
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
  ⟨[18,14,7],0x1,0x0,64⟩,
  ⟨[18,14,8],0x1,0x0,65⟩]
def gateData39 : Array RowGate := #[
  ⟨[18,14,9],0x1,0x0,66⟩,
  ⟨[18,14,10],0x1,0x0,67⟩,
  ⟨[18,14,11],0x1,0x0,68⟩,
  ⟨[18,14,12],0x1,0x0,69⟩,
  ⟨[18,14,13],0x1,0x0,70⟩,
  ⟨[18,15,5],0x1,0x0,72⟩,
  ⟨[18,15,6],0x1,0x0,73⟩,
  ⟨[18,15,7],0x1,0x0,74⟩,
  ⟨[18,15,8],0x1,0x0,75⟩,
  ⟨[18,15,9],0x1,0x0,76⟩,
  ⟨[18,15,10],0x1,0x0,77⟩,
  ⟨[18,15,11],0x1,0x0,78⟩,
  ⟨[18,15,12],0x1,0x0,79⟩,
  ⟨[18,16,4],0x1,0x0,83⟩,
  ⟨[18,16,5],0x1,0x0,84⟩,
  ⟨[18,16,6],0x1,0x0,85⟩]
def gateData40 : Array RowGate := #[
  ⟨[18,16,7],0x1,0x0,86⟩,
  ⟨[18,16,8],0x1,0x0,87⟩,
  ⟨[18,16,9],0x1,0x0,88⟩,
  ⟨[18,16,10],0x1,0x0,89⟩,
  ⟨[18,16,11],0x1,0x0,90⟩,
  ⟨[18,17,4],0x1,0x0,96⟩,
  ⟨[18,17,5],0x1,0x0,97⟩,
  ⟨[18,17,6],0x1,0x0,98⟩,
  ⟨[18,17,7],0x1,0x0,99⟩,
  ⟨[18,17,8],0x1,0x0,100⟩,
  ⟨[18,17,9],0x1,0x0,101⟩,
  ⟨[18,17,10],0x1,0x0,102⟩,
  ⟨[18,18,4],0x1,0x0,110⟩,
  ⟨[18,18,5],0x1,0x0,111⟩,
  ⟨[18,18,6],0x1,0x0,112⟩,
  ⟨[18,18,7],0x1,0x0,113⟩]
def gateData41 : Array RowGate := #[
  ⟨[18,18,8],0x1,0x0,114⟩,
  ⟨[18,18,9],0x1,0x0,115⟩,
  ⟨[19,8,8],0x1,0x0,32⟩,
  ⟨[19,9,7],0x1,0x0,33⟩,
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
  ⟨[19,11,11],0x1,0x0,45⟩]
def gateData42 : Array RowGate := #[
  ⟨[19,12,6],0x1,0x0,46⟩,
  ⟨[19,12,7],0x1,0x0,47⟩,
  ⟨[19,12,8],0x1,0x0,48⟩,
  ⟨[19,12,9],0x1,0x0,49⟩,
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
  ⟨[19,13,12],0x1,0x0,60⟩,
  ⟨[19,14,5],0x1,0x0,62⟩]
def gateData43 : Array RowGate := #[
  ⟨[19,14,6],0x1,0x0,63⟩,
  ⟨[19,14,7],0x1,0x0,64⟩,
  ⟨[19,14,8],0x1,0x0,65⟩,
  ⟨[19,14,9],0x1,0x0,66⟩,
  ⟨[19,14,10],0x1,0x0,67⟩,
  ⟨[19,14,11],0x1,0x0,68⟩,
  ⟨[19,15,5],0x1,0x0,72⟩,
  ⟨[19,15,6],0x1,0x0,73⟩,
  ⟨[19,15,7],0x1,0x0,74⟩,
  ⟨[19,15,8],0x1,0x0,75⟩,
  ⟨[19,15,9],0x1,0x0,76⟩,
  ⟨[19,15,10],0x1,0x0,77⟩,
  ⟨[19,16,4],0x1,0x0,83⟩,
  ⟨[19,16,5],0x1,0x0,84⟩,
  ⟨[19,16,6],0x1,0x0,85⟩,
  ⟨[19,16,7],0x1,0x0,86⟩]
def gateData44 : Array RowGate := #[
  ⟨[19,16,8],0x1,0x0,87⟩,
  ⟨[19,16,9],0x1,0x0,88⟩,
  ⟨[19,17,4],0x1,0x0,96⟩,
  ⟨[19,17,5],0x1,0x0,97⟩,
  ⟨[19,17,6],0x1,0x0,98⟩,
  ⟨[19,17,7],0x1,0x0,99⟩,
  ⟨[19,17,8],0x1,0x0,100⟩,
  ⟨[19,18,4],0x1,0x0,110⟩,
  ⟨[19,18,5],0x1,0x0,111⟩,
  ⟨[19,18,6],0x1,0x0,112⟩,
  ⟨[19,18,7],0x1,0x0,113⟩,
  ⟨[19,19,4],0x1,0x0,125⟩,
  ⟨[19,19,5],0x1,0x0,126⟩,
  ⟨[19,19,6],0x1,0x0,127⟩,
  ⟨[20,8,8],0x1,0x0,32⟩,
  ⟨[20,9,7],0x1,0x0,33⟩]
def gateData45 : Array RowGate := #[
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
  ⟨[20,11,10],0x1,0x0,44⟩,
  ⟨[20,11,11],0x1,0x0,45⟩,
  ⟨[20,12,6],0x1,0x0,46⟩,
  ⟨[20,12,7],0x1,0x0,47⟩,
  ⟨[20,12,8],0x1,0x0,48⟩,
  ⟨[20,12,9],0x1,0x0,49⟩]
def gateData46 : Array RowGate := #[
  ⟨[20,12,10],0x1,0x0,50⟩,
  ⟨[20,12,11],0x1,0x0,51⟩,
  ⟨[20,13,5],0x1,0x0,53⟩,
  ⟨[20,13,6],0x1,0x0,54⟩,
  ⟨[20,13,7],0x1,0x0,55⟩,
  ⟨[20,13,8],0x1,0x0,56⟩,
  ⟨[20,13,9],0x1,0x0,57⟩,
  ⟨[20,13,10],0x1,0x0,58⟩,
  ⟨[20,14,5],0x1,0x0,62⟩,
  ⟨[20,14,6],0x1,0x0,63⟩,
  ⟨[20,14,7],0x1,0x0,64⟩,
  ⟨[20,14,8],0x1,0x0,65⟩,
  ⟨[20,14,9],0x1,0x0,66⟩,
  ⟨[20,15,5],0x1,0x0,72⟩,
  ⟨[20,15,6],0x1,0x0,73⟩,
  ⟨[20,15,7],0x1,0x0,74⟩]
def gateData47 : Array RowGate := #[
  ⟨[20,15,8],0x1,0x0,75⟩,
  ⟨[20,16,4],0x1,0x0,83⟩,
  ⟨[20,16,5],0x1,0x0,84⟩,
  ⟨[20,16,6],0x1,0x0,85⟩,
  ⟨[20,16,7],0x1,0x0,86⟩,
  ⟨[20,17,4],0x1,0x0,96⟩,
  ⟨[20,17,5],0x1,0x0,97⟩,
  ⟨[20,17,6],0x1,0x0,98⟩,
  ⟨[20,18,4],0x1,0x0,110⟩,
  ⟨[20,18,5],0x1,0x0,111⟩,
  ⟨[20,19,4],0x1,0x0,125⟩,
  ⟨[21,8,8],0x1,0x0,32⟩,
  ⟨[21,9,7],0x1,0x0,33⟩,
  ⟨[21,9,8],0x1,0x0,34⟩,
  ⟨[21,9,9],0x1,0x0,35⟩,
  ⟨[21,10,7],0x1,0x0,36⟩]
def gateData48 : Array RowGate := #[
  ⟨[21,10,8],0x1,0x0,37⟩,
  ⟨[21,10,9],0x1,0x0,38⟩,
  ⟨[21,10,10],0x1,0x0,39⟩,
  ⟨[21,11,6],0x1,0x0,40⟩,
  ⟨[21,11,7],0x1,0x0,41⟩,
  ⟨[21,11,8],0x1,0x0,42⟩,
  ⟨[21,11,9],0x1,0x0,43⟩,
  ⟨[21,11,10],0x1,0x0,44⟩,
  ⟨[21,12,6],0x1,0x0,46⟩,
  ⟨[21,12,7],0x1,0x0,47⟩,
  ⟨[21,12,8],0x1,0x0,48⟩,
  ⟨[21,12,9],0x1,0x0,49⟩,
  ⟨[21,13,5],0x1,0x0,53⟩,
  ⟨[21,13,6],0x1,0x0,54⟩,
  ⟨[21,13,7],0x1,0x0,55⟩,
  ⟨[21,13,8],0x1,0x0,56⟩]
def gateData49 : Array RowGate := #[
  ⟨[21,14,5],0x1,0x0,62⟩,
  ⟨[21,14,6],0x1,0x0,63⟩,
  ⟨[21,14,7],0x1,0x0,64⟩,
  ⟨[21,15,5],0x1,0x0,72⟩,
  ⟨[21,15,6],0x1,0x0,73⟩,
  ⟨[21,16,4],0x1,0x0,83⟩,
  ⟨[21,16,5],0x1,0x0,84⟩,
  ⟨[21,17,4],0x1,0x0,96⟩,
  ⟨[21,21,21],0x1,0x0,176⟩,
  ⟨[22,8,8],0x1,0x0,32⟩,
  ⟨[22,9,7],0x1,0x0,33⟩,
  ⟨[22,9,8],0x1,0x0,34⟩,
  ⟨[22,9,9],0x1,0x0,35⟩,
  ⟨[22,10,7],0x1,0x0,36⟩,
  ⟨[22,10,8],0x1,0x0,37⟩,
  ⟨[22,10,9],0x1,0x0,38⟩]
def gateData50 : Array RowGate := #[
  ⟨[22,11,6],0x1,0x0,40⟩,
  ⟨[22,11,7],0x1,0x0,41⟩,
  ⟨[22,11,8],0x1,0x0,42⟩,
  ⟨[22,12,6],0x1,0x0,46⟩,
  ⟨[22,12,7],0x1,0x0,47⟩,
  ⟨[22,13,5],0x1,0x0,53⟩,
  ⟨[22,13,6],0x1,0x0,54⟩,
  ⟨[22,14,5],0x1,0x0,62⟩,
  ⟨[22,21,20],0x1,0x0,175⟩,
  ⟨[22,22,19],0x1,0x0,193⟩,
  ⟨[23,8,8],0x1,0x0,32⟩,
  ⟨[23,9,7],0x1,0x0,33⟩,
  ⟨[23,9,8],0x1,0x0,34⟩,
  ⟨[23,10,7],0x1,0x0,36⟩,
  ⟨[23,11,6],0x1,0x0,40⟩,
  ⟨[23,20,20],0x1,0x0,157⟩]
def gateData51 : Array RowGate := #[
  ⟨[23,21,19],0x1,0x0,174⟩,
  ⟨[23,22,18],0x1,0x0,192⟩,
  ⟨[23,23,17],0x1,0x0,208⟩,
  ⟨[24,20,19],0x1,0x0,156⟩,
  ⟨[24,21,18],0x1,0x0,173⟩,
  ⟨[24,22,17],0x1,0x0,191⟩,
  ⟨[24,23,16],0x1,0x0,207⟩,
  ⟨[24,24,15],0x1,0x0,221⟩,
  ⟨[25,19,19],0x1,0x0,140⟩,
  ⟨[25,20,18],0x1,0x0,155⟩,
  ⟨[25,21,17],0x1,0x0,172⟩,
  ⟨[25,22,16],0x1,0x0,190⟩,
  ⟨[25,23,15],0x1,0x0,206⟩,
  ⟨[25,24,14],0x1,0x0,220⟩,
  ⟨[25,25,13],0x1,0x0,232⟩,
  ⟨[26,19,18],0x1,0x0,139⟩]
def gateData52 : Array RowGate := #[
  ⟨[26,20,17],0x1,0x0,154⟩,
  ⟨[26,21,16],0x1,0x0,171⟩,
  ⟨[26,22,15],0x1,0x0,189⟩,
  ⟨[26,23,14],0x1,0x0,205⟩,
  ⟨[26,24,13],0x1,0x0,219⟩,
  ⟨[26,25,12],0x1,0x0,231⟩,
  ⟨[26,26,11],0x1,0x0,241⟩,
  ⟨[27,18,18],0x1,0x0,124⟩,
  ⟨[27,19,17],0x1,0x0,138⟩,
  ⟨[27,20,16],0x1,0x0,153⟩,
  ⟨[27,21,15],0x1,0x0,170⟩,
  ⟨[27,22,14],0x1,0x0,188⟩,
  ⟨[27,23,13],0x1,0x0,204⟩,
  ⟨[27,24,12],0x1,0x0,218⟩,
  ⟨[27,25,11],0x1,0x0,230⟩,
  ⟨[27,26,10],0x1,0x0,240⟩]
def gateData53 : Array RowGate := #[
  ⟨[27,27,9],0x1,0x0,248⟩,
  ⟨[28,18,17],0x1,0x0,123⟩,
  ⟨[28,19,16],0x1,0x0,137⟩,
  ⟨[28,20,15],0x1,0x0,152⟩,
  ⟨[28,21,14],0x1,0x0,169⟩,
  ⟨[28,22,13],0x1,0x0,187⟩,
  ⟨[28,23,12],0x1,0x0,203⟩,
  ⟨[28,24,11],0x1,0x0,217⟩,
  ⟨[28,25,10],0x1,0x0,229⟩,
  ⟨[28,26,9],0x1,0x0,239⟩,
  ⟨[28,27,8],0x1,0x0,247⟩,
  ⟨[28,28,7],0x1,0x0,253⟩,
  ⟨[29,17,17],0x1,0x0,109⟩,
  ⟨[29,18,16],0x1,0x0,122⟩,
  ⟨[29,19,15],0x1,0x0,136⟩,
  ⟨[29,20,14],0x1,0x0,151⟩]
def gateData54 : Array RowGate := #[
  ⟨[29,21,13],0x1,0x0,168⟩,
  ⟨[29,22,12],0x1,0x0,186⟩,
  ⟨[29,23,11],0x1,0x0,202⟩,
  ⟨[29,24,10],0x1,0x0,216⟩,
  ⟨[29,25,9],0x1,0x0,228⟩,
  ⟨[29,26,8],0x1,0x0,238⟩,
  ⟨[29,27,7],0x1,0x0,246⟩,
  ⟨[29,28,6],0x1,0x0,252⟩,
  ⟨[29,29,5],0x1,0x0,256⟩,
  ⟨[30,17,16],0x1,0x0,108⟩,
  ⟨[30,18,15],0x1,0x0,121⟩,
  ⟨[30,19,14],0x1,0x0,135⟩,
  ⟨[30,20,13],0x1,0x0,150⟩,
  ⟨[30,21,12],0x1,0x0,167⟩,
  ⟨[30,22,11],0x1,0x0,185⟩,
  ⟨[30,23,10],0x1,0x0,201⟩]
def gateData55 : Array RowGate := #[
  ⟨[30,24,9],0x1,0x0,215⟩,
  ⟨[30,25,8],0x1,0x0,227⟩,
  ⟨[30,26,7],0x1,0x0,237⟩,
  ⟨[30,27,6],0x1,0x0,245⟩,
  ⟨[30,28,5],0x1,0x0,251⟩,
  ⟨[30,29,4],0x1,0x0,255⟩,
  ⟨[30,30,3],0x1,0x0,257⟩,
  ⟨[31,16,16],0x1,0x0,95⟩,
  ⟨[31,17,15],0x1,0x0,107⟩,
  ⟨[31,18,14],0x1,0x0,120⟩,
  ⟨[31,19,13],0x1,0x0,134⟩,
  ⟨[31,20,12],0x1,0x0,149⟩,
  ⟨[31,21,11],0x1,0x0,166⟩,
  ⟨[31,22,10],0x1,0x0,184⟩,
  ⟨[31,23,9],0x1,0x0,200⟩,
  ⟨[31,24,8],0x1,0x0,214⟩]
def gateData56 : Array RowGate := #[
  ⟨[31,25,7],0x1,0x0,226⟩,
  ⟨[31,26,6],0x1,0x0,236⟩,
  ⟨[31,27,5],0x1,0x0,244⟩,
  ⟨[31,28,4],0x1,0x0,250⟩,
  ⟨[31,29,3],0x1,0x0,254⟩,
  ⟨[32,16,15],0x1,0x0,94⟩,
  ⟨[32,17,14],0x1,0x0,106⟩,
  ⟨[32,18,13],0x1,0x0,119⟩,
  ⟨[32,19,12],0x1,0x0,133⟩,
  ⟨[32,20,11],0x1,0x0,148⟩,
  ⟨[32,21,10],0x1,0x0,165⟩,
  ⟨[32,22,9],0x1,0x0,183⟩,
  ⟨[32,23,8],0x1,0x0,199⟩,
  ⟨[32,24,7],0x1,0x0,213⟩,
  ⟨[32,25,6],0x1,0x0,225⟩,
  ⟨[32,26,5],0x1,0x0,235⟩]
def gateData57 : Array RowGate := #[
  ⟨[32,27,4],0x1,0x0,243⟩,
  ⟨[32,28,3],0x1,0x0,249⟩,
  ⟨[33,15,15],0x1,0x0,82⟩,
  ⟨[33,16,14],0x1,0x0,93⟩,
  ⟨[33,17,13],0x1,0x0,105⟩,
  ⟨[33,18,12],0x1,0x0,118⟩,
  ⟨[33,19,11],0x1,0x0,132⟩,
  ⟨[33,20,10],0x1,0x0,147⟩,
  ⟨[33,21,9],0x1,0x0,164⟩,
  ⟨[33,22,8],0x1,0x0,182⟩,
  ⟨[33,23,7],0x1,0x0,198⟩,
  ⟨[33,24,6],0x1,0x0,212⟩,
  ⟨[33,25,5],0x1,0x0,224⟩,
  ⟨[33,26,4],0x1,0x0,234⟩,
  ⟨[33,27,3],0x1,0x0,242⟩,
  ⟨[34,15,14],0x1,0x0,81⟩]
def gateData58 : Array RowGate := #[
  ⟨[34,16,13],0x1,0x0,92⟩,
  ⟨[34,17,12],0x1,0x0,104⟩,
  ⟨[34,18,11],0x1,0x0,117⟩,
  ⟨[34,19,10],0x1,0x0,131⟩,
  ⟨[34,20,9],0x1,0x0,146⟩,
  ⟨[34,21,8],0x1,0x0,163⟩,
  ⟨[34,22,7],0x1,0x0,181⟩,
  ⟨[34,23,6],0x1,0x0,197⟩,
  ⟨[34,24,5],0x1,0x0,211⟩,
  ⟨[34,25,4],0x1,0x0,223⟩,
  ⟨[34,26,3],0x1,0x0,233⟩,
  ⟨[35,14,14],0x1,0x0,71⟩,
  ⟨[35,15,13],0x1,0x0,80⟩,
  ⟨[35,16,12],0x1,0x0,91⟩,
  ⟨[35,17,11],0x1,0x0,103⟩,
  ⟨[35,18,10],0x1,0x0,116⟩]
def gateData59 : Array RowGate := #[
  ⟨[35,19,9],0x1,0x0,130⟩,
  ⟨[35,20,8],0x1,0x0,145⟩,
  ⟨[35,21,7],0x1,0x0,162⟩,
  ⟨[35,22,6],0x1,0x0,180⟩,
  ⟨[35,23,5],0x1,0x0,196⟩,
  ⟨[35,24,4],0x1,0x0,210⟩,
  ⟨[35,25,3],0x1,0x0,222⟩,
  ⟨[36,14,13],0x1,0x0,70⟩,
  ⟨[36,15,12],0x1,0x0,79⟩,
  ⟨[36,16,11],0x1,0x0,90⟩,
  ⟨[36,17,10],0x1,0x0,102⟩,
  ⟨[36,18,9],0x1,0x0,115⟩,
  ⟨[36,19,8],0x1,0x0,129⟩,
  ⟨[36,20,7],0x1,0x0,144⟩,
  ⟨[36,21,6],0x1,0x0,161⟩,
  ⟨[36,22,5],0x1,0x0,179⟩]
def gateData60 : Array RowGate := #[
  ⟨[36,23,4],0x1,0x0,195⟩,
  ⟨[36,24,3],0x1,0x0,209⟩,
  ⟨[37,13,13],0x1,0x0,61⟩,
  ⟨[37,14,12],0x1,0x0,69⟩,
  ⟨[37,15,11],0x1,0x0,78⟩,
  ⟨[37,16,10],0x1,0x0,89⟩,
  ⟨[37,17,9],0x1,0x0,101⟩,
  ⟨[37,18,8],0x1,0x0,114⟩,
  ⟨[37,19,7],0x1,0x0,128⟩,
  ⟨[37,20,6],0x1,0x0,143⟩,
  ⟨[37,21,5],0x1,0x0,160⟩,
  ⟨[37,22,4],0x1,0x0,178⟩,
  ⟨[37,23,3],0x1,0x0,194⟩,
  ⟨[38,13,12],0x1,0x0,60⟩,
  ⟨[38,14,11],0x1,0x0,68⟩,
  ⟨[38,15,10],0x1,0x0,77⟩]
def gateData61 : Array RowGate := #[
  ⟨[38,16,9],0x1,0x0,88⟩,
  ⟨[38,17,8],0x1,0x0,100⟩,
  ⟨[38,18,7],0x1,0x0,113⟩,
  ⟨[38,19,6],0x1,0x0,127⟩,
  ⟨[38,20,5],0x1,0x0,142⟩,
  ⟨[38,21,4],0x1,0x0,159⟩,
  ⟨[38,22,3],0x1,0x0,177⟩,
  ⟨[39,12,12],0x1,0x0,52⟩,
  ⟨[39,13,11],0x1,0x0,59⟩,
  ⟨[39,14,10],0x1,0x0,67⟩,
  ⟨[39,15,9],0x1,0x0,76⟩,
  ⟨[39,16,8],0x1,0x0,87⟩,
  ⟨[39,17,7],0x1,0x0,99⟩,
  ⟨[39,18,6],0x1,0x0,112⟩,
  ⟨[39,19,5],0x1,0x0,126⟩,
  ⟨[39,20,4],0x1,0x0,141⟩]
def gateData62 : Array RowGate := #[
  ⟨[39,21,3],0x1,0x0,158⟩,
  ⟨[40,12,11],0x1,0x0,51⟩,
  ⟨[40,13,10],0x1,0x0,58⟩,
  ⟨[40,14,9],0x1,0x0,66⟩,
  ⟨[40,15,8],0x1,0x0,75⟩,
  ⟨[40,16,7],0x1,0x0,86⟩,
  ⟨[40,17,6],0x1,0x0,98⟩,
  ⟨[40,18,5],0x1,0x0,111⟩,
  ⟨[40,19,4],0x1,0x0,125⟩,
  ⟨[41,11,11],0x1,0x0,45⟩,
  ⟨[41,12,10],0x1,0x0,50⟩,
  ⟨[41,13,9],0x1,0x0,57⟩,
  ⟨[41,14,8],0x1,0x0,65⟩,
  ⟨[41,15,7],0x1,0x0,74⟩,
  ⟨[41,16,6],0x1,0x0,85⟩,
  ⟨[41,17,5],0x1,0x0,97⟩]
def gateData63 : Array RowGate := #[
  ⟨[41,18,4],0x1,0x0,110⟩,
  ⟨[42,11,10],0x1,0x0,44⟩,
  ⟨[42,12,9],0x1,0x0,49⟩,
  ⟨[42,13,8],0x1,0x0,56⟩,
  ⟨[42,14,7],0x1,0x0,64⟩,
  ⟨[42,15,6],0x1,0x0,73⟩,
  ⟨[42,16,5],0x1,0x0,84⟩,
  ⟨[42,17,4],0x1,0x0,96⟩,
  ⟨[43,10,10],0x1,0x0,39⟩,
  ⟨[43,11,9],0x1,0x0,43⟩,
  ⟨[43,12,8],0x1,0x0,48⟩,
  ⟨[43,13,7],0x1,0x0,55⟩,
  ⟨[43,14,6],0x1,0x0,63⟩,
  ⟨[43,15,5],0x1,0x0,72⟩,
  ⟨[43,16,4],0x1,0x0,83⟩,
  ⟨[44,10,9],0x1,0x0,38⟩]
def gateData64 : Array RowGate := #[
  ⟨[44,11,8],0x1,0x0,42⟩,
  ⟨[44,12,7],0x1,0x0,47⟩,
  ⟨[44,13,6],0x1,0x0,54⟩,
  ⟨[44,14,5],0x1,0x0,62⟩,
  ⟨[45,9,9],0x1,0x0,35⟩,
  ⟨[45,10,8],0x1,0x0,37⟩,
  ⟨[45,11,7],0x1,0x0,41⟩,
  ⟨[45,12,6],0x1,0x0,46⟩,
  ⟨[45,13,5],0x1,0x0,53⟩,
  ⟨[46,9,8],0x1,0x0,34⟩,
  ⟨[46,10,7],0x1,0x0,36⟩,
  ⟨[46,11,6],0x1,0x0,40⟩,
  ⟨[47,8,8],0x1,0x0,32⟩,
  ⟨[47,9,7],0x1,0x0,33⟩,
  ⟨[8,8,8,8],0x85,0x1d2e000000000000000000000000020400000,288⟩,
  ⟨[9,8,8,8],0x85,0x282e000000000000000000000000020400000,288⟩]
def gateData65 : Array RowGate := #[
  ⟨[9,9,8,8],0x84,0x272e000000000000000000000000000400000,289⟩,
  ⟨[9,9,9,7],0x4,0xa08000,290⟩,
  ⟨[9,9,9,8],0x4,0xa08000,291⟩,
  ⟨[9,9,9,9],0x4,0x408000,292⟩,
  ⟨[9,9,10,10],0x44,0x3a000000000000000000000000000408000,293⟩,
  ⟨[10,8,8,8],0x4,0x400000,288⟩,
  ⟨[10,9,8,8],0x4,0x408000,289⟩,
  ⟨[10,9,9,7],0x4,0xa08000,290⟩,
  ⟨[10,9,9,8],0x3,0x8000,291⟩,
  ⟨[10,9,9,9],0x3,0x14000,292⟩,
  ⟨[10,10,8,8],0x3,0x8000,294⟩,
  ⟨[10,10,9,7],0x3,0x14000,295⟩,
  ⟨[10,10,9,8],0x3,0x8000,296⟩,
  ⟨[10,10,9,9],0x3,0x8000,297⟩,
  ⟨[10,10,10,7],0x3,0x14000,298⟩,
  ⟨[10,10,10,8],0x3,0x8000,299⟩]
def gateData66 : Array RowGate := #[
  ⟨[10,10,10,9],0x3,0x8000,300⟩,
  ⟨[10,10,10,10],0x3,0x8000,301⟩,
  ⟨[11,8,8,8],0x4,0x400000,288⟩,
  ⟨[11,9,8,8],0x3,0x8000,289⟩,
  ⟨[11,9,9,7],0x3,0x8000,290⟩,
  ⟨[11,9,9,8],0x3,0x8000,291⟩,
  ⟨[11,9,9,9],0x3,0x14000,292⟩,
  ⟨[11,10,8,8],0x3,0x8000,294⟩,
  ⟨[11,10,9,7],0x3,0x14000,295⟩,
  ⟨[11,10,9,8],0x3,0x8000,296⟩,
  ⟨[11,10,9,9],0x3,0x14100,297⟩,
  ⟨[11,10,10,7],0x3,0x14000,298⟩,
  ⟨[11,10,10,8],0x3,0x14000,299⟩,
  ⟨[11,10,10,9],0x3,0x14000,300⟩,
  ⟨[11,10,10,10],0x2,0x0,301⟩,
  ⟨[11,11,8,8],0x3,0x14000,302⟩]
def gateData67 : Array RowGate := #[
  ⟨[11,11,9,7],0x3,0x14100,303⟩,
  ⟨[11,11,9,8],0x3,0x14100,304⟩,
  ⟨[11,11,9,9],0x3,0x14000,305⟩,
  ⟨[11,11,10,7],0x3,0x14100,306⟩,
  ⟨[11,11,10,8],0x3,0x14000,307⟩,
  ⟨[11,11,10,9],0x2,0x0,308⟩,
  ⟨[11,11,10,10],0x1,0x0,309⟩,
  ⟨[11,11,11,6],0x3,0x14100,310⟩,
  ⟨[11,11,11,7],0x3,0x14000,311⟩,
  ⟨[11,11,11,8],0x2,0x0,312⟩,
  ⟨[11,11,11,9],0x1,0x0,313⟩,
  ⟨[11,11,11,10],0x1,0x0,314⟩,
  ⟨[11,11,11,11],0x1,0x0,315⟩,
  ⟨[12,8,8,8],0x3,0x0,288⟩,
  ⟨[12,9,8,8],0x3,0x8000,289⟩,
  ⟨[12,9,9,7],0x3,0x8000,290⟩]
def gateData68 : Array RowGate := #[
  ⟨[12,9,9,8],0x3,0x8000,291⟩,
  ⟨[12,9,9,9],0x3,0x14000,292⟩,
  ⟨[12,10,8,8],0x3,0x8000,294⟩,
  ⟨[12,10,9,7],0x3,0x14000,295⟩,
  ⟨[12,10,9,8],0x3,0x8000,296⟩,
  ⟨[12,10,9,9],0x1,0x0,297⟩,
  ⟨[12,10,10,7],0x3,0x14000,298⟩,
  ⟨[12,10,10,8],0x1,0x0,299⟩,
  ⟨[12,10,10,9],0x1,0x0,300⟩,
  ⟨[12,10,10,10],0x1,0x0,301⟩,
  ⟨[12,11,8,8],0x3,0x14000,302⟩,
  ⟨[12,11,9,7],0x3,0x14100,303⟩,
  ⟨[12,11,9,8],0x1,0x0,304⟩,
  ⟨[12,11,9,9],0x1,0x0,305⟩,
  ⟨[12,11,10,7],0x1,0x0,306⟩,
  ⟨[12,11,10,8],0x1,0x0,307⟩]
def gateData69 : Array RowGate := #[
  ⟨[12,11,10,9],0x1,0x0,308⟩,
  ⟨[12,11,10,10],0x1,0x0,309⟩,
  ⟨[12,11,11,6],0x1,0x0,310⟩,
  ⟨[12,11,11,7],0x1,0x0,311⟩,
  ⟨[12,11,11,8],0x1,0x0,312⟩,
  ⟨[12,11,11,9],0x1,0x0,313⟩,
  ⟨[12,11,11,10],0x1,0x0,314⟩,
  ⟨[12,11,11,11],0x1,0x0,315⟩,
  ⟨[12,12,8,8],0x1,0x0,316⟩,
  ⟨[12,12,9,7],0x1,0x0,317⟩,
  ⟨[12,12,9,8],0x1,0x0,318⟩,
  ⟨[12,12,9,9],0x1,0x0,319⟩,
  ⟨[12,12,10,7],0x1,0x0,320⟩,
  ⟨[12,12,10,8],0x1,0x0,321⟩,
  ⟨[12,12,10,9],0x1,0x0,322⟩,
  ⟨[12,12,10,10],0x1,0x0,323⟩]
def gateData70 : Array RowGate := #[
  ⟨[12,12,11,6],0x1,0x0,324⟩,
  ⟨[12,12,11,7],0x1,0x0,325⟩,
  ⟨[12,12,11,8],0x1,0x0,326⟩,
  ⟨[12,12,11,9],0x1,0x0,327⟩,
  ⟨[12,12,11,10],0x1,0x0,328⟩,
  ⟨[12,12,11,11],0x1,0x0,329⟩,
  ⟨[12,12,12,6],0x1,0x0,330⟩,
  ⟨[12,12,12,7],0x1,0x0,331⟩,
  ⟨[12,12,12,8],0x1,0x0,332⟩,
  ⟨[12,12,12,9],0x1,0x0,333⟩,
  ⟨[12,12,12,10],0x1,0x0,334⟩,
  ⟨[12,12,12,11],0x1,0x0,335⟩,
  ⟨[12,12,12,12],0x1,0x0,336⟩,
  ⟨[13,8,8,8],0x3,0x0,288⟩,
  ⟨[13,9,8,8],0x1,0x0,289⟩,
  ⟨[13,9,9,7],0x1,0x0,290⟩]
def gateData71 : Array RowGate := #[
  ⟨[13,9,9,8],0x1,0x0,291⟩,
  ⟨[13,9,9,9],0x1,0x0,292⟩,
  ⟨[13,10,8,8],0x1,0x0,294⟩,
  ⟨[13,10,9,7],0x1,0x0,295⟩,
  ⟨[13,10,9,8],0x1,0x0,296⟩,
  ⟨[13,10,9,9],0x1,0x0,297⟩,
  ⟨[13,10,10,7],0x1,0x0,298⟩,
  ⟨[13,10,10,8],0x1,0x0,299⟩,
  ⟨[13,10,10,9],0x1,0x0,300⟩,
  ⟨[13,10,10,10],0x1,0x0,301⟩,
  ⟨[13,11,8,8],0x1,0x0,302⟩,
  ⟨[13,11,9,7],0x1,0x0,303⟩,
  ⟨[13,11,9,8],0x1,0x0,304⟩,
  ⟨[13,11,9,9],0x1,0x0,305⟩,
  ⟨[13,11,10,7],0x1,0x0,306⟩,
  ⟨[13,11,10,8],0x1,0x0,307⟩]
def gateData72 : Array RowGate := #[
  ⟨[13,11,10,9],0x1,0x0,308⟩,
  ⟨[13,11,10,10],0x1,0x0,309⟩,
  ⟨[13,11,11,6],0x1,0x0,310⟩,
  ⟨[13,11,11,7],0x1,0x0,311⟩,
  ⟨[13,11,11,8],0x1,0x0,312⟩,
  ⟨[13,11,11,9],0x1,0x0,313⟩,
  ⟨[13,11,11,10],0x1,0x0,314⟩,
  ⟨[13,11,11,11],0x1,0x0,315⟩,
  ⟨[13,12,8,8],0x1,0x0,316⟩,
  ⟨[13,12,9,7],0x1,0x0,317⟩,
  ⟨[13,12,9,8],0x1,0x0,318⟩,
  ⟨[13,12,9,9],0x1,0x0,319⟩,
  ⟨[13,12,10,7],0x1,0x0,320⟩,
  ⟨[13,12,10,8],0x1,0x0,321⟩,
  ⟨[13,12,10,9],0x1,0x0,322⟩,
  ⟨[13,12,10,10],0x1,0x0,323⟩]
def gateData73 : Array RowGate := #[
  ⟨[13,12,11,6],0x1,0x0,324⟩,
  ⟨[13,12,11,7],0x1,0x0,325⟩,
  ⟨[13,12,11,8],0x1,0x0,326⟩,
  ⟨[13,12,11,9],0x1,0x0,327⟩,
  ⟨[13,12,11,10],0x1,0x0,328⟩,
  ⟨[13,12,11,11],0x1,0x0,329⟩,
  ⟨[13,12,12,6],0x1,0x0,330⟩,
  ⟨[13,12,12,7],0x1,0x0,331⟩,
  ⟨[13,12,12,8],0x1,0x0,332⟩,
  ⟨[13,12,12,9],0x1,0x0,333⟩,
  ⟨[13,12,12,10],0x1,0x0,334⟩,
  ⟨[13,12,12,11],0x1,0x0,335⟩,
  ⟨[13,12,12,12],0x1,0x0,336⟩,
  ⟨[13,13,8,8],0x1,0x0,337⟩,
  ⟨[13,13,9,7],0x1,0x0,338⟩,
  ⟨[13,13,9,8],0x1,0x0,339⟩]
def gateData74 : Array RowGate := #[
  ⟨[13,13,9,9],0x1,0x0,340⟩,
  ⟨[13,13,10,7],0x1,0x0,341⟩,
  ⟨[13,13,10,8],0x1,0x0,342⟩,
  ⟨[13,13,10,9],0x1,0x0,343⟩,
  ⟨[13,13,10,10],0x1,0x0,344⟩,
  ⟨[13,13,11,6],0x1,0x0,345⟩,
  ⟨[13,13,11,7],0x1,0x0,346⟩,
  ⟨[13,13,11,8],0x1,0x0,347⟩,
  ⟨[13,13,11,9],0x1,0x0,348⟩,
  ⟨[13,13,11,10],0x1,0x0,349⟩,
  ⟨[13,13,11,11],0x1,0x0,350⟩,
  ⟨[13,13,12,6],0x1,0x0,351⟩,
  ⟨[13,13,12,7],0x1,0x0,352⟩,
  ⟨[13,13,12,8],0x1,0x0,353⟩,
  ⟨[13,13,12,9],0x1,0x0,354⟩,
  ⟨[13,13,12,10],0x1,0x0,355⟩]
def gateData75 : Array RowGate := #[
  ⟨[13,13,12,11],0x1,0x0,356⟩,
  ⟨[13,13,12,12],0x1,0x0,357⟩,
  ⟨[13,13,13,5],0x1,0x0,358⟩,
  ⟨[13,13,13,6],0x1,0x0,359⟩,
  ⟨[13,13,13,7],0x1,0x0,360⟩,
  ⟨[13,13,13,8],0x1,0x0,361⟩,
  ⟨[13,13,13,9],0x1,0x0,362⟩,
  ⟨[13,13,13,10],0x1,0x0,363⟩,
  ⟨[13,13,13,11],0x1,0x0,364⟩,
  ⟨[14,8,8,8],0x1,0x0,288⟩,
  ⟨[14,9,8,8],0x1,0x0,289⟩,
  ⟨[14,9,9,7],0x1,0x0,290⟩,
  ⟨[14,9,9,8],0x1,0x0,291⟩,
  ⟨[14,9,9,9],0x1,0x0,292⟩,
  ⟨[14,10,8,8],0x1,0x0,294⟩,
  ⟨[14,10,9,7],0x1,0x0,295⟩]
def gateData76 : Array RowGate := #[
  ⟨[14,10,9,8],0x1,0x0,296⟩,
  ⟨[14,10,9,9],0x1,0x0,297⟩,
  ⟨[14,10,10,7],0x1,0x0,298⟩,
  ⟨[14,10,10,8],0x1,0x0,299⟩,
  ⟨[14,10,10,9],0x1,0x0,300⟩,
  ⟨[14,10,10,10],0x1,0x0,301⟩,
  ⟨[14,11,8,8],0x1,0x0,302⟩,
  ⟨[14,11,9,7],0x1,0x0,303⟩,
  ⟨[14,11,9,8],0x1,0x0,304⟩,
  ⟨[14,11,9,9],0x1,0x0,305⟩,
  ⟨[14,11,10,7],0x1,0x0,306⟩,
  ⟨[14,11,10,8],0x1,0x0,307⟩,
  ⟨[14,11,10,9],0x1,0x0,308⟩,
  ⟨[14,11,10,10],0x1,0x0,309⟩,
  ⟨[14,11,11,6],0x1,0x0,310⟩,
  ⟨[14,11,11,7],0x1,0x0,311⟩]
def gateData77 : Array RowGate := #[
  ⟨[14,11,11,8],0x1,0x0,312⟩,
  ⟨[14,11,11,9],0x1,0x0,313⟩,
  ⟨[14,11,11,10],0x1,0x0,314⟩,
  ⟨[14,11,11,11],0x1,0x0,315⟩,
  ⟨[14,12,8,8],0x1,0x0,316⟩,
  ⟨[14,12,9,7],0x1,0x0,317⟩,
  ⟨[14,12,9,8],0x1,0x0,318⟩,
  ⟨[14,12,9,9],0x1,0x0,319⟩,
  ⟨[14,12,10,7],0x1,0x0,320⟩,
  ⟨[14,12,10,8],0x1,0x0,321⟩,
  ⟨[14,12,10,9],0x1,0x0,322⟩,
  ⟨[14,12,10,10],0x1,0x0,323⟩,
  ⟨[14,12,11,6],0x1,0x0,324⟩,
  ⟨[14,12,11,7],0x1,0x0,325⟩,
  ⟨[14,12,11,8],0x1,0x0,326⟩,
  ⟨[14,12,11,9],0x1,0x0,327⟩]
def gateData78 : Array RowGate := #[
  ⟨[14,12,11,10],0x1,0x0,328⟩,
  ⟨[14,12,11,11],0x1,0x0,329⟩,
  ⟨[14,12,12,6],0x1,0x0,330⟩,
  ⟨[14,12,12,7],0x1,0x0,331⟩,
  ⟨[14,12,12,8],0x1,0x0,332⟩,
  ⟨[14,12,12,9],0x1,0x0,333⟩,
  ⟨[14,12,12,10],0x1,0x0,334⟩,
  ⟨[14,12,12,11],0x1,0x0,335⟩,
  ⟨[14,13,8,8],0x1,0x0,337⟩,
  ⟨[14,13,9,7],0x1,0x0,338⟩,
  ⟨[14,13,9,8],0x1,0x0,339⟩,
  ⟨[14,13,9,9],0x1,0x0,340⟩,
  ⟨[14,13,10,7],0x1,0x0,341⟩,
  ⟨[14,13,10,8],0x1,0x0,342⟩,
  ⟨[14,13,10,9],0x1,0x0,343⟩,
  ⟨[14,13,10,10],0x1,0x0,344⟩]
def gateData79 : Array RowGate := #[
  ⟨[14,13,11,6],0x1,0x0,345⟩,
  ⟨[14,13,11,7],0x1,0x0,346⟩,
  ⟨[14,13,11,8],0x1,0x0,347⟩,
  ⟨[14,13,11,9],0x1,0x0,348⟩,
  ⟨[14,13,11,10],0x1,0x0,349⟩,
  ⟨[14,13,11,11],0x1,0x0,350⟩,
  ⟨[14,13,12,6],0x1,0x0,351⟩,
  ⟨[14,13,12,7],0x1,0x0,352⟩,
  ⟨[14,13,12,8],0x1,0x0,353⟩,
  ⟨[14,13,12,9],0x1,0x0,354⟩,
  ⟨[14,13,12,10],0x1,0x0,355⟩,
  ⟨[14,13,13,5],0x1,0x0,358⟩,
  ⟨[14,13,13,6],0x1,0x0,359⟩,
  ⟨[14,13,13,7],0x1,0x0,360⟩,
  ⟨[14,13,13,8],0x1,0x0,361⟩,
  ⟨[14,13,13,9],0x1,0x0,362⟩]
def gateData80 : Array RowGate := #[
  ⟨[14,14,8,8],0x1,0x0,367⟩,
  ⟨[14,14,9,7],0x1,0x0,368⟩,
  ⟨[14,14,9,8],0x1,0x0,369⟩,
  ⟨[14,14,9,9],0x1,0x0,370⟩,
  ⟨[14,14,10,7],0x1,0x0,371⟩,
  ⟨[14,14,10,8],0x1,0x0,372⟩,
  ⟨[14,14,10,9],0x1,0x0,373⟩,
  ⟨[14,14,10,10],0x1,0x0,374⟩,
  ⟨[14,14,11,6],0x1,0x0,375⟩,
  ⟨[14,14,11,7],0x1,0x0,376⟩,
  ⟨[14,14,11,8],0x1,0x0,377⟩,
  ⟨[14,14,11,9],0x1,0x0,378⟩,
  ⟨[14,14,11,10],0x1,0x0,379⟩,
  ⟨[14,14,12,6],0x1,0x0,381⟩,
  ⟨[14,14,12,7],0x1,0x0,382⟩,
  ⟨[14,14,12,8],0x1,0x0,383⟩]
def gateData81 : Array RowGate := #[
  ⟨[14,14,12,9],0x1,0x0,384⟩,
  ⟨[14,14,13,5],0x1,0x0,388⟩,
  ⟨[14,14,13,6],0x1,0x0,389⟩,
  ⟨[14,14,13,7],0x1,0x0,390⟩,
  ⟨[14,14,13,8],0x1,0x0,391⟩,
  ⟨[14,14,14,5],0x1,0x0,397⟩,
  ⟨[14,14,14,6],0x1,0x0,398⟩,
  ⟨[14,14,14,7],0x1,0x0,399⟩,
  ⟨[15,8,8,8],0x1,0x0,288⟩,
  ⟨[15,9,8,8],0x1,0x0,289⟩,
  ⟨[15,9,9,7],0x1,0x0,290⟩,
  ⟨[15,9,9,8],0x1,0x0,291⟩,
  ⟨[15,9,9,9],0x1,0x0,292⟩,
  ⟨[15,10,8,8],0x1,0x0,294⟩,
  ⟨[15,10,9,7],0x1,0x0,295⟩,
  ⟨[15,10,9,8],0x1,0x0,296⟩]
def gateData82 : Array RowGate := #[
  ⟨[15,10,9,9],0x1,0x0,297⟩,
  ⟨[15,10,10,7],0x1,0x0,298⟩,
  ⟨[15,10,10,8],0x1,0x0,299⟩,
  ⟨[15,10,10,9],0x1,0x0,300⟩,
  ⟨[15,10,10,10],0x1,0x0,301⟩,
  ⟨[15,11,8,8],0x1,0x0,302⟩,
  ⟨[15,11,9,7],0x1,0x0,303⟩,
  ⟨[15,11,9,8],0x1,0x0,304⟩,
  ⟨[15,11,9,9],0x1,0x0,305⟩,
  ⟨[15,11,10,7],0x1,0x0,306⟩,
  ⟨[15,11,10,8],0x1,0x0,307⟩,
  ⟨[15,11,10,9],0x1,0x0,308⟩,
  ⟨[15,11,10,10],0x1,0x0,309⟩,
  ⟨[15,11,11,6],0x1,0x0,310⟩,
  ⟨[15,11,11,7],0x1,0x0,311⟩,
  ⟨[15,11,11,8],0x1,0x0,312⟩]
def gateData83 : Array RowGate := #[
  ⟨[15,11,11,9],0x1,0x0,313⟩,
  ⟨[15,11,11,10],0x1,0x0,314⟩,
  ⟨[15,11,11,11],0x1,0x0,315⟩,
  ⟨[15,12,8,8],0x1,0x0,316⟩,
  ⟨[15,12,9,7],0x1,0x0,317⟩,
  ⟨[15,12,9,8],0x1,0x0,318⟩,
  ⟨[15,12,9,9],0x1,0x0,319⟩,
  ⟨[15,12,10,7],0x1,0x0,320⟩,
  ⟨[15,12,10,8],0x1,0x0,321⟩,
  ⟨[15,12,10,9],0x1,0x0,322⟩,
  ⟨[15,12,10,10],0x1,0x0,323⟩,
  ⟨[15,12,11,6],0x1,0x0,324⟩,
  ⟨[15,12,11,7],0x1,0x0,325⟩,
  ⟨[15,12,11,8],0x1,0x0,326⟩,
  ⟨[15,12,11,9],0x1,0x0,327⟩,
  ⟨[15,12,11,10],0x1,0x0,328⟩]
def gateData84 : Array RowGate := #[
  ⟨[15,12,12,6],0x1,0x0,330⟩,
  ⟨[15,12,12,7],0x1,0x0,331⟩,
  ⟨[15,12,12,8],0x1,0x0,332⟩,
  ⟨[15,12,12,9],0x1,0x0,333⟩,
  ⟨[15,13,8,8],0x1,0x0,337⟩,
  ⟨[15,13,9,7],0x1,0x0,338⟩,
  ⟨[15,13,9,8],0x1,0x0,339⟩,
  ⟨[15,13,9,9],0x1,0x0,340⟩,
  ⟨[15,13,10,7],0x1,0x0,341⟩,
  ⟨[15,13,10,8],0x1,0x0,342⟩,
  ⟨[15,13,10,9],0x1,0x0,343⟩,
  ⟨[15,13,10,10],0x1,0x0,344⟩,
  ⟨[15,13,11,6],0x1,0x0,345⟩,
  ⟨[15,13,11,7],0x1,0x0,346⟩,
  ⟨[15,13,11,8],0x1,0x0,347⟩,
  ⟨[15,13,11,9],0x1,0x0,348⟩]
def gateData85 : Array RowGate := #[
  ⟨[15,13,12,6],0x1,0x0,351⟩,
  ⟨[15,13,12,7],0x1,0x0,352⟩,
  ⟨[15,13,12,8],0x1,0x0,353⟩,
  ⟨[15,13,13,5],0x1,0x0,358⟩,
  ⟨[15,13,13,6],0x1,0x0,359⟩,
  ⟨[15,13,13,7],0x1,0x0,360⟩,
  ⟨[15,14,8,8],0x1,0x0,367⟩,
  ⟨[15,14,9,7],0x1,0x0,368⟩,
  ⟨[15,14,9,8],0x1,0x0,369⟩,
  ⟨[15,14,9,9],0x1,0x0,370⟩,
  ⟨[15,14,10,7],0x1,0x0,371⟩,
  ⟨[15,14,10,8],0x1,0x0,372⟩,
  ⟨[15,14,10,9],0x1,0x0,373⟩,
  ⟨[15,14,11,6],0x1,0x0,375⟩,
  ⟨[15,14,11,7],0x1,0x0,376⟩,
  ⟨[15,14,11,8],0x1,0x0,377⟩]
def gateData86 : Array RowGate := #[
  ⟨[15,14,12,6],0x1,0x0,381⟩,
  ⟨[15,14,12,7],0x1,0x0,382⟩,
  ⟨[15,14,13,5],0x1,0x0,388⟩,
  ⟨[15,14,13,6],0x1,0x0,389⟩,
  ⟨[15,14,14,5],0x1,0x0,397⟩,
  ⟨[15,15,8,8],0x1,0x0,407⟩,
  ⟨[15,15,9,7],0x1,0x0,408⟩,
  ⟨[15,15,9,8],0x1,0x0,409⟩,
  ⟨[15,15,9,9],0x1,0x0,410⟩,
  ⟨[15,15,10,7],0x1,0x0,411⟩,
  ⟨[15,15,10,8],0x1,0x0,412⟩,
  ⟨[15,15,11,6],0x1,0x0,415⟩,
  ⟨[15,15,11,7],0x1,0x0,416⟩,
  ⟨[15,15,12,6],0x1,0x0,421⟩,
  ⟨[15,15,13,5],0x1,0x0,428⟩,
  ⟨[16,8,8,8],0x1,0x0,288⟩]
def gateData87 : Array RowGate := #[
  ⟨[16,9,8,8],0x1,0x0,289⟩,
  ⟨[16,9,9,7],0x1,0x0,290⟩,
  ⟨[16,9,9,8],0x1,0x0,291⟩,
  ⟨[16,9,9,9],0x1,0x0,292⟩,
  ⟨[16,10,8,8],0x1,0x0,294⟩,
  ⟨[16,10,9,7],0x1,0x0,295⟩,
  ⟨[16,10,9,8],0x1,0x0,296⟩,
  ⟨[16,10,9,9],0x1,0x0,297⟩,
  ⟨[16,10,10,7],0x1,0x0,298⟩,
  ⟨[16,10,10,8],0x1,0x0,299⟩,
  ⟨[16,10,10,9],0x1,0x0,300⟩,
  ⟨[16,10,10,10],0x1,0x0,301⟩,
  ⟨[16,11,8,8],0x1,0x0,302⟩,
  ⟨[16,11,9,7],0x1,0x0,303⟩,
  ⟨[16,11,9,8],0x1,0x0,304⟩,
  ⟨[16,11,9,9],0x1,0x0,305⟩]
def gateData88 : Array RowGate := #[
  ⟨[16,11,10,7],0x1,0x0,306⟩,
  ⟨[16,11,10,8],0x1,0x0,307⟩,
  ⟨[16,11,10,9],0x1,0x0,308⟩,
  ⟨[16,11,10,10],0x1,0x0,309⟩,
  ⟨[16,11,11,6],0x1,0x0,310⟩,
  ⟨[16,11,11,7],0x1,0x0,311⟩,
  ⟨[16,11,11,8],0x1,0x0,312⟩,
  ⟨[16,11,11,9],0x1,0x0,313⟩,
  ⟨[16,12,8,8],0x1,0x0,316⟩,
  ⟨[16,12,9,7],0x1,0x0,317⟩,
  ⟨[16,12,9,8],0x1,0x0,318⟩,
  ⟨[16,12,9,9],0x1,0x0,319⟩,
  ⟨[16,12,10,7],0x1,0x0,320⟩,
  ⟨[16,12,10,8],0x1,0x0,321⟩,
  ⟨[16,12,10,9],0x1,0x0,322⟩,
  ⟨[16,12,11,6],0x1,0x0,324⟩]
def gateData89 : Array RowGate := #[
  ⟨[16,12,11,7],0x1,0x0,325⟩,
  ⟨[16,12,11,8],0x1,0x0,326⟩,
  ⟨[16,12,12,6],0x1,0x0,330⟩,
  ⟨[16,12,12,7],0x1,0x0,331⟩,
  ⟨[16,13,8,8],0x1,0x0,337⟩,
  ⟨[16,13,9,7],0x1,0x0,338⟩,
  ⟨[16,13,9,8],0x1,0x0,339⟩,
  ⟨[16,13,9,9],0x1,0x0,340⟩,
  ⟨[16,13,10,7],0x1,0x0,341⟩,
  ⟨[16,13,10,8],0x1,0x0,342⟩,
  ⟨[16,13,11,6],0x1,0x0,345⟩,
  ⟨[16,13,11,7],0x1,0x0,346⟩,
  ⟨[16,13,12,6],0x1,0x0,351⟩,
  ⟨[16,13,13,5],0x1,0x0,358⟩,
  ⟨[16,14,8,8],0x1,0x0,367⟩,
  ⟨[16,14,9,7],0x1,0x0,368⟩]
def gateData90 : Array RowGate := #[
  ⟨[16,14,9,8],0x1,0x0,369⟩,
  ⟨[16,14,10,7],0x1,0x0,371⟩,
  ⟨[16,14,11,6],0x1,0x0,375⟩,
  ⟨[16,15,8,8],0x1,0x0,407⟩,
  ⟨[16,15,9,7],0x1,0x0,408⟩,
  ⟨[16,16,16,15],0x1,0x0,520⟩,
  ⟨[17,8,8,8],0x1,0x0,288⟩,
  ⟨[17,9,8,8],0x1,0x0,289⟩,
  ⟨[17,9,9,7],0x1,0x0,290⟩,
  ⟨[17,9,9,8],0x1,0x0,291⟩,
  ⟨[17,9,9,9],0x1,0x0,292⟩,
  ⟨[17,10,8,8],0x1,0x0,294⟩,
  ⟨[17,10,9,7],0x1,0x0,295⟩,
  ⟨[17,10,9,8],0x1,0x0,296⟩,
  ⟨[17,10,9,9],0x1,0x0,297⟩,
  ⟨[17,10,10,7],0x1,0x0,298⟩]
def gateData91 : Array RowGate := #[
  ⟨[17,10,10,8],0x1,0x0,299⟩,
  ⟨[17,10,10,9],0x1,0x0,300⟩,
  ⟨[17,11,8,8],0x1,0x0,302⟩,
  ⟨[17,11,9,7],0x1,0x0,303⟩,
  ⟨[17,11,9,8],0x1,0x0,304⟩,
  ⟨[17,11,9,9],0x1,0x0,305⟩,
  ⟨[17,11,10,7],0x1,0x0,306⟩,
  ⟨[17,11,10,8],0x1,0x0,307⟩,
  ⟨[17,11,11,6],0x1,0x0,310⟩,
  ⟨[17,11,11,7],0x1,0x0,311⟩,
  ⟨[17,12,8,8],0x1,0x0,316⟩,
  ⟨[17,12,9,7],0x1,0x0,317⟩,
  ⟨[17,12,9,8],0x1,0x0,318⟩,
  ⟨[17,12,10,7],0x1,0x0,320⟩,
  ⟨[17,12,11,6],0x1,0x0,324⟩,
  ⟨[17,13,8,8],0x1,0x0,337⟩]
def gateData92 : Array RowGate := #[
  ⟨[17,13,9,7],0x1,0x0,338⟩,
  ⟨[17,16,15,15],0x1,0x0,508⟩,
  ⟨[17,16,16,14],0x1,0x0,519⟩,
  ⟨[17,17,15,14],0x1,0x0,570⟩,
  ⟨[17,17,16,13],0x1,0x0,580⟩,
  ⟨[17,17,17,12],0x1,0x0,589⟩,
  ⟨[18,8,8,8],0x1,0x0,288⟩,
  ⟨[18,9,8,8],0x1,0x0,289⟩,
  ⟨[18,9,9,7],0x1,0x0,290⟩,
  ⟨[18,9,9,8],0x1,0x0,291⟩,
  ⟨[18,9,9,9],0x1,0x0,292⟩,
  ⟨[18,10,8,8],0x1,0x0,294⟩,
  ⟨[18,10,9,7],0x1,0x0,295⟩,
  ⟨[18,10,9,8],0x1,0x0,296⟩,
  ⟨[18,10,10,7],0x1,0x0,298⟩,
  ⟨[18,11,8,8],0x1,0x0,302⟩]
def gateData93 : Array RowGate := #[
  ⟨[18,11,9,7],0x1,0x0,303⟩,
  ⟨[18,15,15,15],0x1,0x0,457⟩,
  ⟨[18,16,15,14],0x1,0x0,507⟩,
  ⟨[18,16,16,13],0x1,0x0,518⟩,
  ⟨[18,17,14,14],0x1,0x0,560⟩,
  ⟨[18,17,15,13],0x1,0x0,569⟩,
  ⟨[18,17,16,12],0x1,0x0,579⟩,
  ⟨[18,17,17,11],0x1,0x0,588⟩,
  ⟨[18,18,14,13],0x1,0x0,628⟩,
  ⟨[18,18,15,12],0x1,0x0,636⟩,
  ⟨[18,18,16,11],0x1,0x0,644⟩,
  ⟨[18,18,17,10],0x1,0x0,651⟩,
  ⟨[18,18,18,9],0x1,0x0,657⟩,
  ⟨[19,8,8,8],0x1,0x0,288⟩,
  ⟨[19,9,8,8],0x1,0x0,289⟩,
  ⟨[19,9,9,7],0x1,0x0,290⟩]
def gateData94 : Array RowGate := #[
  ⟨[19,15,15,14],0x1,0x0,456⟩,
  ⟨[19,16,14,14],0x1,0x0,497⟩,
  ⟨[19,16,15,13],0x1,0x0,506⟩,
  ⟨[19,16,16,12],0x1,0x0,517⟩,
  ⟨[19,17,14,13],0x1,0x0,559⟩,
  ⟨[19,17,15,12],0x1,0x0,568⟩,
  ⟨[19,17,16,11],0x1,0x0,578⟩,
  ⟨[19,17,17,10],0x1,0x0,587⟩,
  ⟨[19,18,13,13],0x1,0x0,619⟩,
  ⟨[19,18,14,12],0x1,0x0,627⟩,
  ⟨[19,18,15,11],0x1,0x0,635⟩,
  ⟨[19,18,16,10],0x1,0x0,643⟩,
  ⟨[19,18,17,9],0x1,0x0,650⟩,
  ⟨[19,18,18,8],0x1,0x0,656⟩,
  ⟨[19,19,13,12],0x1,0x0,686⟩,
  ⟨[19,19,14,11],0x1,0x0,693⟩]
def gateData95 : Array RowGate := #[
  ⟨[19,19,15,10],0x1,0x0,699⟩,
  ⟨[19,19,16,9],0x1,0x0,705⟩,
  ⟨[19,19,17,8],0x1,0x0,710⟩,
  ⟨[19,19,18,7],0x1,0x0,714⟩,
  ⟨[19,19,19,6],0x1,0x0,717⟩,
  ⟨[20,15,14,14],0x1,0x0,446⟩,
  ⟨[20,15,15,13],0x1,0x0,455⟩,
  ⟨[20,16,14,13],0x1,0x0,496⟩,
  ⟨[20,16,15,12],0x1,0x0,505⟩,
  ⟨[20,16,16,11],0x1,0x0,516⟩,
  ⟨[20,17,13,13],0x1,0x0,550⟩,
  ⟨[20,17,14,12],0x1,0x0,558⟩,
  ⟨[20,17,15,11],0x1,0x0,567⟩,
  ⟨[20,17,16,10],0x1,0x0,577⟩,
  ⟨[20,17,17,9],0x1,0x0,586⟩,
  ⟨[20,18,13,12],0x1,0x0,618⟩]
def gateData96 : Array RowGate := #[
  ⟨[20,18,14,11],0x1,0x0,626⟩,
  ⟨[20,18,15,10],0x1,0x0,634⟩,
  ⟨[20,18,16,9],0x1,0x0,642⟩,
  ⟨[20,18,17,8],0x1,0x0,649⟩,
  ⟨[20,18,18,7],0x1,0x0,655⟩,
  ⟨[20,19,12,12],0x1,0x0,678⟩,
  ⟨[20,19,13,11],0x1,0x0,685⟩,
  ⟨[20,19,14,10],0x1,0x0,692⟩,
  ⟨[20,19,15,9],0x1,0x0,698⟩,
  ⟨[20,19,16,8],0x1,0x0,704⟩,
  ⟨[20,19,17,7],0x1,0x0,709⟩,
  ⟨[20,19,18,6],0x1,0x0,713⟩,
  ⟨[20,19,19,5],0x1,0x0,716⟩,
  ⟨[20,20,12,11],0x1,0x0,737⟩,
  ⟨[20,20,13,10],0x1,0x0,743⟩,
  ⟨[20,20,14,9],0x1,0x0,748⟩]
def gateData97 : Array RowGate := #[
  ⟨[20,20,15,8],0x1,0x0,752⟩,
  ⟨[20,20,16,7],0x1,0x0,756⟩,
  ⟨[20,20,17,6],0x1,0x0,759⟩,
  ⟨[20,20,18,5],0x1,0x0,761⟩,
  ⟨[20,20,19,4],0x1,0x0,762⟩,
  ⟨[21,14,14,14],0x1,0x0,406⟩,
  ⟨[21,15,14,13],0x1,0x0,445⟩,
  ⟨[21,15,15,12],0x1,0x0,454⟩,
  ⟨[21,16,13,13],0x1,0x0,487⟩,
  ⟨[21,16,14,12],0x1,0x0,495⟩,
  ⟨[21,16,15,11],0x1,0x0,504⟩,
  ⟨[21,16,16,10],0x1,0x0,515⟩,
  ⟨[21,17,13,12],0x1,0x0,549⟩,
  ⟨[21,17,14,11],0x1,0x0,557⟩,
  ⟨[21,17,15,10],0x1,0x0,566⟩,
  ⟨[21,17,16,9],0x1,0x0,576⟩]
def gateData98 : Array RowGate := #[
  ⟨[21,17,17,8],0x1,0x0,585⟩,
  ⟨[21,18,12,12],0x1,0x0,610⟩,
  ⟨[21,18,13,11],0x1,0x0,617⟩,
  ⟨[21,18,14,10],0x1,0x0,625⟩,
  ⟨[21,18,15,9],0x1,0x0,633⟩,
  ⟨[21,18,16,8],0x1,0x0,641⟩,
  ⟨[21,18,17,7],0x1,0x0,648⟩,
  ⟨[21,18,18,6],0x1,0x0,654⟩,
  ⟨[21,19,12,11],0x1,0x0,677⟩,
  ⟨[21,19,13,10],0x1,0x0,684⟩,
  ⟨[21,19,14,9],0x1,0x0,691⟩,
  ⟨[21,19,15,8],0x1,0x0,697⟩,
  ⟨[21,19,16,7],0x1,0x0,703⟩,
  ⟨[21,19,17,6],0x1,0x0,708⟩,
  ⟨[21,19,18,5],0x1,0x0,712⟩,
  ⟨[21,19,19,4],0x1,0x0,715⟩]
def gateData99 : Array RowGate := #[
  ⟨[21,20,11,11],0x1,0x0,731⟩,
  ⟨[21,20,12,10],0x1,0x0,736⟩,
  ⟨[21,20,13,9],0x1,0x0,742⟩,
  ⟨[21,20,14,8],0x1,0x0,747⟩,
  ⟨[21,20,15,7],0x1,0x0,751⟩,
  ⟨[21,20,16,6],0x1,0x0,755⟩,
  ⟨[21,20,17,5],0x1,0x0,758⟩,
  ⟨[21,20,18,4],0x1,0x0,760⟩,
  ⟨[21,21,11,10],0x1,0x0,775⟩,
  ⟨[21,21,12,9],0x1,0x0,779⟩,
  ⟨[21,21,13,8],0x1,0x0,783⟩,
  ⟨[21,21,14,7],0x1,0x0,786⟩,
  ⟨[21,21,15,6],0x1,0x0,788⟩,
  ⟨[21,21,16,5],0x1,0x0,790⟩,
  ⟨[21,21,17,4],0x1,0x0,791⟩,
  ⟨[22,14,14,13],0x1,0x0,405⟩]
def gateData100 : Array RowGate := #[
  ⟨[22,15,13,13],0x1,0x0,436⟩,
  ⟨[22,15,14,12],0x1,0x0,444⟩,
  ⟨[22,15,15,11],0x1,0x0,453⟩,
  ⟨[22,16,13,12],0x1,0x0,486⟩,
  ⟨[22,16,14,11],0x1,0x0,494⟩,
  ⟨[22,16,15,10],0x1,0x0,503⟩,
  ⟨[22,16,16,9],0x1,0x0,514⟩,
  ⟨[22,17,12,12],0x1,0x0,541⟩,
  ⟨[22,17,13,11],0x1,0x0,548⟩,
  ⟨[22,17,14,10],0x1,0x0,556⟩,
  ⟨[22,17,15,9],0x1,0x0,565⟩,
  ⟨[22,17,16,8],0x1,0x0,575⟩,
  ⟨[22,17,17,7],0x1,0x0,584⟩,
  ⟨[22,18,12,11],0x1,0x0,609⟩,
  ⟨[22,18,13,10],0x1,0x0,616⟩,
  ⟨[22,18,14,9],0x1,0x0,624⟩]
def gateData101 : Array RowGate := #[
  ⟨[22,18,15,8],0x1,0x0,632⟩,
  ⟨[22,18,16,7],0x1,0x0,640⟩,
  ⟨[22,18,17,6],0x1,0x0,647⟩,
  ⟨[22,18,18,5],0x1,0x0,653⟩,
  ⟨[22,19,11,11],0x1,0x0,671⟩,
  ⟨[22,19,12,10],0x1,0x0,676⟩,
  ⟨[22,19,13,9],0x1,0x0,683⟩,
  ⟨[22,19,14,8],0x1,0x0,690⟩,
  ⟨[22,19,15,7],0x1,0x0,696⟩,
  ⟨[22,19,16,6],0x1,0x0,702⟩,
  ⟨[22,19,17,5],0x1,0x0,707⟩,
  ⟨[22,19,18,4],0x1,0x0,711⟩,
  ⟨[22,20,11,10],0x1,0x0,730⟩,
  ⟨[22,20,12,9],0x1,0x0,735⟩,
  ⟨[22,20,13,8],0x1,0x0,741⟩,
  ⟨[22,20,14,7],0x1,0x0,746⟩]
def gateData102 : Array RowGate := #[
  ⟨[22,20,15,6],0x1,0x0,750⟩,
  ⟨[22,20,16,5],0x1,0x0,754⟩,
  ⟨[22,20,17,4],0x1,0x0,757⟩,
  ⟨[22,21,10,10],0x1,0x0,770⟩,
  ⟨[22,21,11,9],0x1,0x0,774⟩,
  ⟨[22,21,12,8],0x1,0x0,778⟩,
  ⟨[22,21,13,7],0x1,0x0,782⟩,
  ⟨[22,21,14,6],0x1,0x0,785⟩,
  ⟨[22,21,15,5],0x1,0x0,787⟩,
  ⟨[22,21,16,4],0x1,0x0,789⟩,
  ⟨[22,22,10,9],0x1,0x0,799⟩,
  ⟨[22,22,11,8],0x1,0x0,802⟩,
  ⟨[22,22,12,7],0x1,0x0,804⟩,
  ⟨[22,22,13,6],0x1,0x0,806⟩,
  ⟨[22,22,14,5],0x1,0x0,807⟩,
  ⟨[23,14,13,13],0x1,0x0,396⟩]
def gateData103 : Array RowGate := #[
  ⟨[23,14,14,12],0x1,0x0,404⟩,
  ⟨[23,15,13,12],0x1,0x0,435⟩,
  ⟨[23,15,14,11],0x1,0x0,443⟩,
  ⟨[23,15,15,10],0x1,0x0,452⟩,
  ⟨[23,16,12,12],0x1,0x0,478⟩,
  ⟨[23,16,13,11],0x1,0x0,485⟩,
  ⟨[23,16,14,10],0x1,0x0,493⟩,
  ⟨[23,16,15,9],0x1,0x0,502⟩,
  ⟨[23,16,16,8],0x1,0x0,513⟩,
  ⟨[23,17,12,11],0x1,0x0,540⟩,
  ⟨[23,17,13,10],0x1,0x0,547⟩,
  ⟨[23,17,14,9],0x1,0x0,555⟩,
  ⟨[23,17,15,8],0x1,0x0,564⟩,
  ⟨[23,17,16,7],0x1,0x0,574⟩,
  ⟨[23,17,17,6],0x1,0x0,583⟩,
  ⟨[23,18,11,11],0x1,0x0,603⟩]
def gateData104 : Array RowGate := #[
  ⟨[23,18,12,10],0x1,0x0,608⟩,
  ⟨[23,18,13,9],0x1,0x0,615⟩,
  ⟨[23,18,14,8],0x1,0x0,623⟩,
  ⟨[23,18,15,7],0x1,0x0,631⟩,
  ⟨[23,18,16,6],0x1,0x0,639⟩,
  ⟨[23,18,17,5],0x1,0x0,646⟩,
  ⟨[23,18,18,4],0x1,0x0,652⟩,
  ⟨[23,19,11,10],0x1,0x0,670⟩,
  ⟨[23,19,12,9],0x1,0x0,675⟩,
  ⟨[23,19,13,8],0x1,0x0,682⟩,
  ⟨[23,19,14,7],0x1,0x0,689⟩,
  ⟨[23,19,15,6],0x1,0x0,695⟩,
  ⟨[23,19,16,5],0x1,0x0,701⟩,
  ⟨[23,19,17,4],0x1,0x0,706⟩,
  ⟨[23,20,10,10],0x1,0x0,725⟩,
  ⟨[23,20,11,9],0x1,0x0,729⟩]
def gateData105 : Array RowGate := #[
  ⟨[23,20,12,8],0x1,0x0,734⟩,
  ⟨[23,20,13,7],0x1,0x0,740⟩,
  ⟨[23,20,14,6],0x1,0x0,745⟩,
  ⟨[23,20,15,5],0x1,0x0,749⟩,
  ⟨[23,20,16,4],0x1,0x0,753⟩,
  ⟨[23,21,10,9],0x1,0x0,769⟩,
  ⟨[23,21,11,8],0x1,0x0,773⟩,
  ⟨[23,21,12,7],0x1,0x0,777⟩,
  ⟨[23,21,13,6],0x1,0x0,781⟩,
  ⟨[23,21,14,5],0x1,0x0,784⟩,
  ⟨[23,22,9,9],0x1,0x0,796⟩,
  ⟨[23,22,10,8],0x1,0x0,798⟩,
  ⟨[23,22,11,7],0x1,0x0,801⟩,
  ⟨[23,22,12,6],0x1,0x0,803⟩,
  ⟨[23,22,13,5],0x1,0x0,805⟩,
  ⟨[23,23,9,8],0x1,0x0,812⟩]
def gateData106 : Array RowGate := #[
  ⟨[23,23,10,7],0x1,0x0,813⟩,
  ⟨[23,23,11,6],0x1,0x0,814⟩,
  ⟨[24,13,13,13],0x1,0x0,366⟩,
  ⟨[24,14,13,12],0x1,0x0,395⟩,
  ⟨[24,14,14,11],0x1,0x0,403⟩,
  ⟨[24,15,12,12],0x1,0x0,427⟩,
  ⟨[24,15,13,11],0x1,0x0,434⟩,
  ⟨[24,15,14,10],0x1,0x0,442⟩,
  ⟨[24,15,15,9],0x1,0x0,451⟩,
  ⟨[24,16,12,11],0x1,0x0,477⟩,
  ⟨[24,16,13,10],0x1,0x0,484⟩,
  ⟨[24,16,14,9],0x1,0x0,492⟩,
  ⟨[24,16,15,8],0x1,0x0,501⟩,
  ⟨[24,16,16,7],0x1,0x0,512⟩,
  ⟨[24,17,11,11],0x1,0x0,534⟩,
  ⟨[24,17,12,10],0x1,0x0,539⟩]
def gateData107 : Array RowGate := #[
  ⟨[24,17,13,9],0x1,0x0,546⟩,
  ⟨[24,17,14,8],0x1,0x0,554⟩,
  ⟨[24,17,15,7],0x1,0x0,563⟩,
  ⟨[24,17,16,6],0x1,0x0,573⟩,
  ⟨[24,17,17,5],0x1,0x0,582⟩,
  ⟨[24,18,11,10],0x1,0x0,602⟩,
  ⟨[24,18,12,9],0x1,0x0,607⟩,
  ⟨[24,18,13,8],0x1,0x0,614⟩,
  ⟨[24,18,14,7],0x1,0x0,622⟩,
  ⟨[24,18,15,6],0x1,0x0,630⟩,
  ⟨[24,18,16,5],0x1,0x0,638⟩,
  ⟨[24,18,17,4],0x1,0x0,645⟩,
  ⟨[24,19,10,10],0x1,0x0,665⟩,
  ⟨[24,19,11,9],0x1,0x0,669⟩,
  ⟨[24,19,12,8],0x1,0x0,674⟩,
  ⟨[24,19,13,7],0x1,0x0,681⟩]
def gateData108 : Array RowGate := #[
  ⟨[24,19,14,6],0x1,0x0,688⟩,
  ⟨[24,19,15,5],0x1,0x0,694⟩,
  ⟨[24,19,16,4],0x1,0x0,700⟩,
  ⟨[24,20,10,9],0x1,0x0,724⟩,
  ⟨[24,20,11,8],0x1,0x0,728⟩,
  ⟨[24,20,12,7],0x1,0x0,733⟩,
  ⟨[24,20,13,6],0x1,0x0,739⟩,
  ⟨[24,20,14,5],0x1,0x0,744⟩,
  ⟨[24,21,9,9],0x1,0x0,766⟩,
  ⟨[24,21,10,8],0x1,0x0,768⟩,
  ⟨[24,21,11,7],0x1,0x0,772⟩,
  ⟨[24,21,12,6],0x1,0x0,776⟩,
  ⟨[24,21,13,5],0x1,0x0,780⟩,
  ⟨[24,22,9,8],0x1,0x0,795⟩,
  ⟨[24,22,10,7],0x1,0x0,797⟩,
  ⟨[24,22,11,6],0x1,0x0,800⟩]
def gateData109 : Array RowGate := #[
  ⟨[24,23,8,8],0x1,0x0,810⟩,
  ⟨[24,23,9,7],0x1,0x0,811⟩,
  ⟨[25,13,13,12],0x1,0x0,365⟩,
  ⟨[25,14,12,12],0x1,0x0,387⟩,
  ⟨[25,14,13,11],0x1,0x0,394⟩,
  ⟨[25,14,14,10],0x1,0x0,402⟩,
  ⟨[25,15,12,11],0x1,0x0,426⟩,
  ⟨[25,15,13,10],0x1,0x0,433⟩,
  ⟨[25,15,14,9],0x1,0x0,441⟩,
  ⟨[25,15,15,8],0x1,0x0,450⟩,
  ⟨[25,16,11,11],0x1,0x0,471⟩,
  ⟨[25,16,12,10],0x1,0x0,476⟩,
  ⟨[25,16,13,9],0x1,0x0,483⟩,
  ⟨[25,16,14,8],0x1,0x0,491⟩,
  ⟨[25,16,15,7],0x1,0x0,500⟩,
  ⟨[25,16,16,6],0x1,0x0,511⟩]
def gateData110 : Array RowGate := #[
  ⟨[25,17,11,10],0x1,0x0,533⟩,
  ⟨[25,17,12,9],0x1,0x0,538⟩,
  ⟨[25,17,13,8],0x1,0x0,545⟩,
  ⟨[25,17,14,7],0x1,0x0,553⟩,
  ⟨[25,17,15,6],0x1,0x0,562⟩,
  ⟨[25,17,16,5],0x1,0x0,572⟩,
  ⟨[25,17,17,4],0x1,0x0,581⟩,
  ⟨[25,18,10,10],0x1,0x0,597⟩,
  ⟨[25,18,11,9],0x1,0x0,601⟩,
  ⟨[25,18,12,8],0x1,0x0,606⟩,
  ⟨[25,18,13,7],0x1,0x0,613⟩,
  ⟨[25,18,14,6],0x1,0x0,621⟩,
  ⟨[25,18,15,5],0x1,0x0,629⟩,
  ⟨[25,18,16,4],0x1,0x0,637⟩,
  ⟨[25,19,10,9],0x1,0x0,664⟩,
  ⟨[25,19,11,8],0x1,0x0,668⟩]
def gateData111 : Array RowGate := #[
  ⟨[25,19,12,7],0x1,0x0,673⟩,
  ⟨[25,19,13,6],0x1,0x0,680⟩,
  ⟨[25,19,14,5],0x1,0x0,687⟩,
  ⟨[25,20,9,9],0x1,0x0,721⟩,
  ⟨[25,20,10,8],0x1,0x0,723⟩,
  ⟨[25,20,11,7],0x1,0x0,727⟩,
  ⟨[25,20,12,6],0x1,0x0,732⟩,
  ⟨[25,20,13,5],0x1,0x0,738⟩,
  ⟨[25,21,9,8],0x1,0x0,765⟩,
  ⟨[25,21,10,7],0x1,0x0,767⟩,
  ⟨[25,21,11,6],0x1,0x0,771⟩,
  ⟨[25,22,8,8],0x1,0x0,793⟩,
  ⟨[25,22,9,7],0x1,0x0,794⟩,
  ⟨[26,13,12,12],0x1,0x0,357⟩,
  ⟨[26,13,13,11],0x1,0x0,364⟩,
  ⟨[26,14,12,11],0x1,0x0,386⟩]
def gateData112 : Array RowGate := #[
  ⟨[26,14,13,10],0x1,0x0,393⟩,
  ⟨[26,14,14,9],0x1,0x0,401⟩,
  ⟨[26,15,11,11],0x1,0x0,420⟩,
  ⟨[26,15,12,10],0x1,0x0,425⟩,
  ⟨[26,15,13,9],0x1,0x0,432⟩,
  ⟨[26,15,14,8],0x1,0x0,440⟩,
  ⟨[26,15,15,7],0x1,0x0,449⟩,
  ⟨[26,16,11,10],0x1,0x0,470⟩,
  ⟨[26,16,12,9],0x1,0x0,475⟩,
  ⟨[26,16,13,8],0x1,0x0,482⟩,
  ⟨[26,16,14,7],0x1,0x0,490⟩,
  ⟨[26,16,15,6],0x1,0x0,499⟩,
  ⟨[26,16,16,5],0x1,0x0,510⟩,
  ⟨[26,17,10,10],0x1,0x0,528⟩,
  ⟨[26,17,11,9],0x1,0x0,532⟩,
  ⟨[26,17,12,8],0x1,0x0,537⟩]
def gateData113 : Array RowGate := #[
  ⟨[26,17,13,7],0x1,0x0,544⟩,
  ⟨[26,17,14,6],0x1,0x0,552⟩,
  ⟨[26,17,15,5],0x1,0x0,561⟩,
  ⟨[26,17,16,4],0x1,0x0,571⟩,
  ⟨[26,18,10,9],0x1,0x0,596⟩,
  ⟨[26,18,11,8],0x1,0x0,600⟩,
  ⟨[26,18,12,7],0x1,0x0,605⟩,
  ⟨[26,18,13,6],0x1,0x0,612⟩,
  ⟨[26,18,14,5],0x1,0x0,620⟩,
  ⟨[26,19,9,9],0x1,0x0,661⟩,
  ⟨[26,19,10,8],0x1,0x0,663⟩,
  ⟨[26,19,11,7],0x1,0x0,667⟩,
  ⟨[26,19,12,6],0x1,0x0,672⟩,
  ⟨[26,19,13,5],0x1,0x0,679⟩,
  ⟨[26,20,9,8],0x1,0x0,720⟩,
  ⟨[26,20,10,7],0x1,0x0,722⟩]
def gateData114 : Array RowGate := #[
  ⟨[26,20,11,6],0x1,0x0,726⟩,
  ⟨[26,21,8,8],0x1,0x0,763⟩,
  ⟨[26,21,9,7],0x1,0x0,764⟩,
  ⟨[27,12,12,12],0x1,0x0,336⟩,
  ⟨[27,13,12,11],0x1,0x0,356⟩,
  ⟨[27,13,13,10],0x1,0x0,363⟩,
  ⟨[27,14,11,11],0x1,0x0,380⟩,
  ⟨[27,14,12,10],0x1,0x0,385⟩,
  ⟨[27,14,13,9],0x1,0x0,392⟩,
  ⟨[27,14,14,8],0x1,0x0,400⟩,
  ⟨[27,15,11,10],0x1,0x0,419⟩,
  ⟨[27,15,12,9],0x1,0x0,424⟩,
  ⟨[27,15,13,8],0x1,0x0,431⟩,
  ⟨[27,15,14,7],0x1,0x0,439⟩,
  ⟨[27,15,15,6],0x1,0x0,448⟩,
  ⟨[27,16,10,10],0x1,0x0,465⟩]
def gateData115 : Array RowGate := #[
  ⟨[27,16,11,9],0x1,0x0,469⟩,
  ⟨[27,16,12,8],0x1,0x0,474⟩,
  ⟨[27,16,13,7],0x1,0x0,481⟩,
  ⟨[27,16,14,6],0x1,0x0,489⟩,
  ⟨[27,16,15,5],0x1,0x0,498⟩,
  ⟨[27,16,16,4],0x1,0x0,509⟩,
  ⟨[27,17,10,9],0x1,0x0,527⟩,
  ⟨[27,17,11,8],0x1,0x0,531⟩,
  ⟨[27,17,12,7],0x1,0x0,536⟩,
  ⟨[27,17,13,6],0x1,0x0,543⟩,
  ⟨[27,17,14,5],0x1,0x0,551⟩,
  ⟨[27,18,9,9],0x1,0x0,593⟩,
  ⟨[27,18,10,8],0x1,0x0,595⟩,
  ⟨[27,18,11,7],0x1,0x0,599⟩,
  ⟨[27,18,12,6],0x1,0x0,604⟩,
  ⟨[27,18,13,5],0x1,0x0,611⟩]
def gateData116 : Array RowGate := #[
  ⟨[27,19,9,8],0x1,0x0,660⟩,
  ⟨[27,19,10,7],0x1,0x0,662⟩,
  ⟨[27,19,11,6],0x1,0x0,666⟩,
  ⟨[27,20,8,8],0x1,0x0,718⟩,
  ⟨[27,20,9,7],0x1,0x0,719⟩,
  ⟨[28,12,12,11],0x1,0x0,335⟩,
  ⟨[28,13,11,11],0x1,0x0,350⟩,
  ⟨[28,13,12,10],0x1,0x0,355⟩,
  ⟨[28,13,13,9],0x1,0x0,362⟩,
  ⟨[28,14,11,10],0x1,0x0,379⟩,
  ⟨[28,14,12,9],0x1,0x0,384⟩,
  ⟨[28,14,13,8],0x1,0x0,391⟩,
  ⟨[28,14,14,7],0x1,0x0,399⟩,
  ⟨[28,15,10,10],0x1,0x0,414⟩,
  ⟨[28,15,11,9],0x1,0x0,418⟩,
  ⟨[28,15,12,8],0x1,0x0,423⟩]
def gateData117 : Array RowGate := #[
  ⟨[28,15,13,7],0x1,0x0,430⟩,
  ⟨[28,15,14,6],0x1,0x0,438⟩,
  ⟨[28,15,15,5],0x1,0x0,447⟩,
  ⟨[28,16,10,9],0x1,0x0,464⟩,
  ⟨[28,16,11,8],0x1,0x0,468⟩,
  ⟨[28,16,12,7],0x1,0x0,473⟩,
  ⟨[28,16,13,6],0x1,0x0,480⟩,
  ⟨[28,16,14,5],0x1,0x0,488⟩,
  ⟨[28,17,9,9],0x1,0x0,524⟩,
  ⟨[28,17,10,8],0x1,0x0,526⟩,
  ⟨[28,17,11,7],0x1,0x0,530⟩,
  ⟨[28,17,12,6],0x1,0x0,535⟩,
  ⟨[28,17,13,5],0x1,0x0,542⟩,
  ⟨[28,18,9,8],0x1,0x0,592⟩,
  ⟨[28,18,10,7],0x1,0x0,594⟩,
  ⟨[28,18,11,6],0x1,0x0,598⟩]
def gateData118 : Array RowGate := #[
  ⟨[28,19,8,8],0x1,0x0,658⟩,
  ⟨[28,19,9,7],0x1,0x0,659⟩,
  ⟨[29,12,11,11],0x1,0x0,329⟩,
  ⟨[29,12,12,10],0x1,0x0,334⟩,
  ⟨[29,13,11,10],0x1,0x0,349⟩,
  ⟨[29,13,12,9],0x1,0x0,354⟩,
  ⟨[29,13,13,8],0x1,0x0,361⟩,
  ⟨[29,14,10,10],0x1,0x0,374⟩,
  ⟨[29,14,11,9],0x1,0x0,378⟩,
  ⟨[29,14,12,8],0x1,0x0,383⟩,
  ⟨[29,14,13,7],0x1,0x0,390⟩,
  ⟨[29,14,14,6],0x1,0x0,398⟩,
  ⟨[29,15,10,9],0x1,0x0,413⟩,
  ⟨[29,15,11,8],0x1,0x0,417⟩,
  ⟨[29,15,12,7],0x1,0x0,422⟩,
  ⟨[29,15,13,6],0x1,0x0,429⟩]
def gateData119 : Array RowGate := #[
  ⟨[29,15,14,5],0x1,0x0,437⟩,
  ⟨[29,16,9,9],0x1,0x0,461⟩,
  ⟨[29,16,10,8],0x1,0x0,463⟩,
  ⟨[29,16,11,7],0x1,0x0,467⟩,
  ⟨[29,16,12,6],0x1,0x0,472⟩,
  ⟨[29,16,13,5],0x1,0x0,479⟩,
  ⟨[29,17,9,8],0x1,0x0,523⟩,
  ⟨[29,17,10,7],0x1,0x0,525⟩,
  ⟨[29,17,11,6],0x1,0x0,529⟩,
  ⟨[29,18,8,8],0x1,0x0,590⟩,
  ⟨[29,18,9,7],0x1,0x0,591⟩,
  ⟨[30,11,11,11],0x1,0x0,315⟩,
  ⟨[30,12,11,10],0x1,0x0,328⟩,
  ⟨[30,12,12,9],0x1,0x0,333⟩,
  ⟨[30,13,10,10],0x1,0x0,344⟩,
  ⟨[30,13,11,9],0x1,0x0,348⟩]
def gateData120 : Array RowGate := #[
  ⟨[30,13,12,8],0x1,0x0,353⟩,
  ⟨[30,13,13,7],0x1,0x0,360⟩,
  ⟨[30,14,10,9],0x1,0x0,373⟩,
  ⟨[30,14,11,8],0x1,0x0,377⟩,
  ⟨[30,14,12,7],0x1,0x0,382⟩,
  ⟨[30,14,13,6],0x1,0x0,389⟩,
  ⟨[30,14,14,5],0x1,0x0,397⟩,
  ⟨[30,15,9,9],0x1,0x0,410⟩,
  ⟨[30,15,10,8],0x1,0x0,412⟩,
  ⟨[30,15,11,7],0x1,0x0,416⟩,
  ⟨[30,15,12,6],0x1,0x0,421⟩,
  ⟨[30,15,13,5],0x1,0x0,428⟩,
  ⟨[30,16,9,8],0x1,0x0,460⟩,
  ⟨[30,16,10,7],0x1,0x0,462⟩,
  ⟨[30,16,11,6],0x1,0x0,466⟩,
  ⟨[30,17,8,8],0x1,0x0,521⟩]
def gateData121 : Array RowGate := #[
  ⟨[30,17,9,7],0x1,0x0,522⟩,
  ⟨[31,11,11,10],0x1,0x0,314⟩,
  ⟨[31,12,10,10],0x1,0x0,323⟩,
  ⟨[31,12,11,9],0x1,0x0,327⟩,
  ⟨[31,12,12,8],0x1,0x0,332⟩,
  ⟨[31,13,10,9],0x1,0x0,343⟩,
  ⟨[31,13,11,8],0x1,0x0,347⟩,
  ⟨[31,13,12,7],0x1,0x0,352⟩,
  ⟨[31,13,13,6],0x1,0x0,359⟩,
  ⟨[31,14,9,9],0x1,0x0,370⟩,
  ⟨[31,14,10,8],0x1,0x0,372⟩,
  ⟨[31,14,11,7],0x1,0x0,376⟩,
  ⟨[31,14,12,6],0x1,0x0,381⟩,
  ⟨[31,14,13,5],0x1,0x0,388⟩,
  ⟨[31,15,9,8],0x1,0x0,409⟩,
  ⟨[31,15,10,7],0x1,0x0,411⟩]
def gateData122 : Array RowGate := #[
  ⟨[31,15,11,6],0x1,0x0,415⟩,
  ⟨[31,16,8,8],0x1,0x0,458⟩,
  ⟨[31,16,9,7],0x1,0x0,459⟩,
  ⟨[32,11,10,10],0x1,0x0,309⟩,
  ⟨[32,11,11,9],0x1,0x0,313⟩,
  ⟨[32,12,10,9],0x1,0x0,322⟩,
  ⟨[32,12,11,8],0x1,0x0,326⟩,
  ⟨[32,12,12,7],0x1,0x0,331⟩,
  ⟨[32,13,9,9],0x1,0x0,340⟩,
  ⟨[32,13,10,8],0x1,0x0,342⟩,
  ⟨[32,13,11,7],0x1,0x0,346⟩,
  ⟨[32,13,12,6],0x1,0x0,351⟩,
  ⟨[32,13,13,5],0x1,0x0,358⟩,
  ⟨[32,14,9,8],0x1,0x0,369⟩,
  ⟨[32,14,10,7],0x1,0x0,371⟩,
  ⟨[32,14,11,6],0x1,0x0,375⟩]
def gateData123 : Array RowGate := #[
  ⟨[32,15,8,8],0x1,0x0,407⟩,
  ⟨[32,15,9,7],0x1,0x0,408⟩,
  ⟨[33,10,10,10],0x1,0x0,301⟩,
  ⟨[33,11,10,9],0x1,0x0,308⟩,
  ⟨[33,11,11,8],0x1,0x0,312⟩,
  ⟨[33,12,9,9],0x1,0x0,319⟩,
  ⟨[33,12,10,8],0x1,0x0,321⟩,
  ⟨[33,12,11,7],0x1,0x0,325⟩,
  ⟨[33,12,12,6],0x1,0x0,330⟩,
  ⟨[33,13,9,8],0x1,0x0,339⟩,
  ⟨[33,13,10,7],0x1,0x0,341⟩,
  ⟨[33,13,11,6],0x1,0x0,345⟩,
  ⟨[33,14,8,8],0x1,0x0,367⟩,
  ⟨[33,14,9,7],0x1,0x0,368⟩,
  ⟨[34,10,10,9],0x1,0x0,300⟩,
  ⟨[34,11,9,9],0x1,0x0,305⟩]
def gateData124 : Array RowGate := #[
  ⟨[34,11,10,8],0x1,0x0,307⟩,
  ⟨[34,11,11,7],0x1,0x0,311⟩,
  ⟨[34,12,9,8],0x1,0x0,318⟩,
  ⟨[34,12,10,7],0x1,0x0,320⟩,
  ⟨[34,12,11,6],0x1,0x0,324⟩,
  ⟨[34,13,8,8],0x1,0x0,337⟩,
  ⟨[34,13,9,7],0x1,0x0,338⟩,
  ⟨[35,10,9,9],0x1,0x0,297⟩,
  ⟨[35,10,10,8],0x1,0x0,299⟩,
  ⟨[35,11,9,8],0x1,0x0,304⟩,
  ⟨[35,11,10,7],0x1,0x0,306⟩,
  ⟨[35,11,11,6],0x1,0x0,310⟩,
  ⟨[35,12,8,8],0x1,0x0,316⟩,
  ⟨[35,12,9,7],0x1,0x0,317⟩,
  ⟨[36,9,9,9],0x1,0x0,292⟩,
  ⟨[36,10,9,8],0x1,0x0,296⟩]
def gateData125 : Array RowGate := #[
  ⟨[36,10,10,7],0x1,0x0,298⟩,
  ⟨[36,11,8,8],0x1,0x0,302⟩,
  ⟨[36,11,9,7],0x1,0x0,303⟩,
  ⟨[37,9,9,8],0x1,0x0,291⟩,
  ⟨[37,10,8,8],0x1,0x0,294⟩,
  ⟨[37,10,9,7],0x1,0x0,295⟩,
  ⟨[38,9,8,8],0x1,0x0,289⟩,
  ⟨[38,9,9,7],0x1,0x0,290⟩,
  ⟨[39,8,8,8],0x1,0x0,288⟩,
  ⟨[8,8,8,8,8],0x3,0x8000,1038⟩,
  ⟨[9,8,8,8,8],0x2,0x100,1038⟩,
  ⟨[9,9,8,8,8],0x2,0x0,1039⟩,
  ⟨[9,9,9,8,8],0x2,0x0,1040⟩,
  ⟨[9,9,9,9,7],0x1,0x0,1041⟩,
  ⟨[9,9,9,9,8],0x2,0x280,1042⟩,
  ⟨[9,9,9,9,9],0x2,0x280,1043⟩]
def gateData126 : Array RowGate := #[
  ⟨[9,9,9,10,10],0x2,0x100,1044⟩,
  ⟨[10,8,8,8,8],0x2,0x100,1038⟩,
  ⟨[10,9,8,8,8],0x2,0x100,1039⟩,
  ⟨[10,9,9,8,8],0x1,0x0,1040⟩,
  ⟨[10,9,9,9,7],0x1,0x0,1041⟩,
  ⟨[10,9,9,9,8],0x1,0x0,1042⟩,
  ⟨[10,9,9,9,9],0x1,0x0,1043⟩,
  ⟨[10,10,8,8,8],0x1,0x0,1045⟩,
  ⟨[10,10,9,8,8],0x1,0x0,1046⟩,
  ⟨[10,10,9,9,7],0x1,0x0,1047⟩,
  ⟨[10,10,9,9,8],0x1,0x0,1048⟩,
  ⟨[10,10,9,9,9],0x1,0x0,1049⟩,
  ⟨[10,10,10,8,8],0x1,0x0,1050⟩,
  ⟨[10,10,10,9,7],0x1,0x0,1051⟩,
  ⟨[10,10,10,9,8],0x1,0x0,1052⟩,
  ⟨[10,10,10,9,9],0x1,0x0,1053⟩]
def gateData127 : Array RowGate := #[
  ⟨[10,10,10,10,7],0x1,0x0,1054⟩,
  ⟨[10,10,10,10,8],0x1,0x0,1055⟩,
  ⟨[10,10,10,10,9],0x1,0x0,1056⟩,
  ⟨[10,10,10,10,10],0x1,0x0,1057⟩,
  ⟨[11,8,8,8,8],0x1,0x0,1038⟩,
  ⟨[11,9,8,8,8],0x1,0x0,1039⟩,
  ⟨[11,9,9,8,8],0x1,0x0,1040⟩,
  ⟨[11,9,9,9,7],0x1,0x0,1041⟩,
  ⟨[11,9,9,9,8],0x1,0x0,1042⟩,
  ⟨[11,9,9,9,9],0x2,0x280,1043⟩,
  ⟨[11,10,8,8,8],0x1,0x0,1045⟩,
  ⟨[11,10,9,8,8],0x1,0x0,1046⟩,
  ⟨[11,10,9,9,7],0x1,0x0,1047⟩,
  ⟨[11,10,9,9,8],0x1,0x0,1048⟩,
  ⟨[11,10,9,9,9],0x1,0x0,1049⟩,
  ⟨[11,10,10,8,8],0x1,0x0,1050⟩]
def gateData128 : Array RowGate := #[
  ⟨[11,10,10,9,7],0x1,0x0,1051⟩,
  ⟨[11,10,10,9,8],0x1,0x0,1052⟩,
  ⟨[11,10,10,9,9],0x1,0x0,1053⟩,
  ⟨[11,10,10,10,7],0x1,0x0,1054⟩,
  ⟨[11,10,10,10,8],0x1,0x0,1055⟩,
  ⟨[11,10,10,10,9],0x1,0x0,1056⟩,
  ⟨[11,10,10,10,10],0x1,0x0,1057⟩,
  ⟨[11,11,8,8,8],0x1,0x0,1058⟩,
  ⟨[11,11,9,8,8],0x1,0x0,1059⟩,
  ⟨[11,11,9,9,7],0x1,0x0,1060⟩,
  ⟨[11,11,9,9,8],0x1,0x0,1061⟩,
  ⟨[11,11,9,9,9],0x1,0x0,1062⟩,
  ⟨[11,11,10,8,8],0x1,0x0,1063⟩,
  ⟨[11,11,10,9,7],0x1,0x0,1064⟩,
  ⟨[11,11,10,9,8],0x1,0x0,1065⟩,
  ⟨[11,11,10,9,9],0x1,0x0,1066⟩]
def gateData129 : Array RowGate := #[
  ⟨[11,11,10,10,7],0x1,0x0,1067⟩,
  ⟨[11,11,10,10,8],0x1,0x0,1068⟩,
  ⟨[11,11,10,10,9],0x1,0x0,1069⟩,
  ⟨[11,11,10,10,10],0x1,0x0,1070⟩,
  ⟨[11,11,11,8,8],0x1,0x0,1071⟩,
  ⟨[11,11,11,9,7],0x1,0x0,1072⟩,
  ⟨[11,11,11,9,8],0x1,0x0,1073⟩,
  ⟨[11,11,11,9,9],0x1,0x0,1074⟩,
  ⟨[11,11,11,10,7],0x1,0x0,1075⟩,
  ⟨[11,11,11,10,8],0x1,0x0,1076⟩,
  ⟨[11,11,11,10,9],0x1,0x0,1077⟩,
  ⟨[11,11,11,11,6],0x1,0x0,1079⟩,
  ⟨[11,11,11,11,7],0x1,0x0,1080⟩,
  ⟨[11,11,11,11,8],0x1,0x0,1081⟩,
  ⟨[12,8,8,8,8],0x1,0x0,1038⟩,
  ⟨[12,9,8,8,8],0x1,0x0,1039⟩]
def gateData130 : Array RowGate := #[
  ⟨[12,9,9,8,8],0x1,0x0,1040⟩,
  ⟨[12,9,9,9,7],0x1,0x0,1041⟩,
  ⟨[12,9,9,9,8],0x1,0x0,1042⟩,
  ⟨[12,9,9,9,9],0x1,0x0,1043⟩,
  ⟨[12,10,8,8,8],0x1,0x0,1045⟩,
  ⟨[12,10,9,8,8],0x1,0x0,1046⟩,
  ⟨[12,10,9,9,7],0x1,0x0,1047⟩,
  ⟨[12,10,9,9,8],0x1,0x0,1048⟩,
  ⟨[12,10,9,9,9],0x1,0x0,1049⟩,
  ⟨[12,10,10,8,8],0x1,0x0,1050⟩,
  ⟨[12,10,10,9,7],0x1,0x0,1051⟩,
  ⟨[12,10,10,9,8],0x1,0x0,1052⟩,
  ⟨[12,10,10,9,9],0x1,0x0,1053⟩,
  ⟨[12,10,10,10,7],0x1,0x0,1054⟩,
  ⟨[12,10,10,10,8],0x1,0x0,1055⟩,
  ⟨[12,10,10,10,9],0x1,0x0,1056⟩]
def gateData131 : Array RowGate := #[
  ⟨[12,11,8,8,8],0x1,0x0,1058⟩,
  ⟨[12,11,9,8,8],0x1,0x0,1059⟩,
  ⟨[12,11,9,9,7],0x1,0x0,1060⟩,
  ⟨[12,11,9,9,8],0x1,0x0,1061⟩,
  ⟨[12,11,9,9,9],0x1,0x0,1062⟩,
  ⟨[12,11,10,8,8],0x1,0x0,1063⟩,
  ⟨[12,11,10,9,7],0x1,0x0,1064⟩,
  ⟨[12,11,10,9,8],0x1,0x0,1065⟩,
  ⟨[12,11,10,9,9],0x1,0x0,1066⟩,
  ⟨[12,11,10,10,7],0x1,0x0,1067⟩,
  ⟨[12,11,10,10,8],0x1,0x0,1068⟩,
  ⟨[12,11,11,8,8],0x1,0x0,1071⟩,
  ⟨[12,11,11,9,7],0x1,0x0,1072⟩,
  ⟨[12,11,11,9,8],0x1,0x0,1073⟩,
  ⟨[12,11,11,10,7],0x1,0x0,1075⟩,
  ⟨[12,11,11,11,6],0x1,0x0,1079⟩]
def gateData132 : Array RowGate := #[
  ⟨[12,12,8,8,8],0x1,0x0,1085⟩,
  ⟨[12,12,9,8,8],0x1,0x0,1086⟩,
  ⟨[12,12,9,9,7],0x1,0x0,1087⟩,
  ⟨[12,12,9,9,8],0x1,0x0,1088⟩,
  ⟨[12,12,9,9,9],0x1,0x0,1089⟩,
  ⟨[12,12,10,8,8],0x1,0x0,1090⟩,
  ⟨[12,12,10,9,7],0x1,0x0,1091⟩,
  ⟨[12,12,10,9,8],0x1,0x0,1092⟩,
  ⟨[12,12,10,10,7],0x1,0x0,1094⟩,
  ⟨[12,12,11,8,8],0x1,0x0,1098⟩,
  ⟨[12,12,11,9,7],0x1,0x0,1099⟩,
  ⟨[13,8,8,8,8],0x1,0x0,1038⟩,
  ⟨[13,9,8,8,8],0x1,0x0,1039⟩,
  ⟨[13,9,9,8,8],0x1,0x0,1040⟩,
  ⟨[13,9,9,9,7],0x1,0x0,1041⟩,
  ⟨[13,9,9,9,8],0x1,0x0,1042⟩]
def gateData133 : Array RowGate := #[
  ⟨[13,9,9,9,9],0x1,0x0,1043⟩,
  ⟨[13,10,8,8,8],0x1,0x0,1045⟩,
  ⟨[13,10,9,8,8],0x1,0x0,1046⟩,
  ⟨[13,10,9,9,7],0x1,0x0,1047⟩,
  ⟨[13,10,9,9,8],0x1,0x0,1048⟩,
  ⟨[13,10,9,9,9],0x1,0x0,1049⟩,
  ⟨[13,10,10,8,8],0x1,0x0,1050⟩,
  ⟨[13,10,10,9,7],0x1,0x0,1051⟩,
  ⟨[13,10,10,9,8],0x1,0x0,1052⟩,
  ⟨[13,10,10,10,7],0x1,0x0,1054⟩,
  ⟨[13,11,8,8,8],0x1,0x0,1058⟩,
  ⟨[13,11,9,8,8],0x1,0x0,1059⟩,
  ⟨[13,11,9,9,7],0x1,0x0,1060⟩,
  ⟨[13,11,9,9,8],0x1,0x0,1061⟩,
  ⟨[13,11,10,8,8],0x1,0x0,1063⟩,
  ⟨[13,11,10,9,7],0x1,0x0,1064⟩]
def gateData134 : Array RowGate := #[
  ⟨[13,12,8,8,8],0x1,0x0,1085⟩,
  ⟨[13,12,9,8,8],0x1,0x0,1086⟩,
  ⟨[13,12,9,9,7],0x1,0x0,1087⟩,
  ⟨[13,13,8,8,8],0x1,0x0,1133⟩,
  ⟨[13,13,13,12,12],0x1,0x0,1201⟩,
  ⟨[13,13,13,13,11],0x1,0x0,1208⟩,
  ⟨[14,8,8,8,8],0x1,0x0,1038⟩,
  ⟨[14,9,8,8,8],0x1,0x0,1039⟩,
  ⟨[14,9,9,8,8],0x1,0x0,1040⟩,
  ⟨[14,9,9,9,7],0x1,0x0,1041⟩,
  ⟨[14,9,9,9,8],0x1,0x0,1042⟩,
  ⟨[14,10,8,8,8],0x1,0x0,1045⟩,
  ⟨[14,10,9,8,8],0x1,0x0,1046⟩,
  ⟨[14,10,9,9,7],0x1,0x0,1047⟩,
  ⟨[14,11,8,8,8],0x1,0x0,1058⟩,
  ⟨[14,13,12,12,12],0x1,0x0,1180⟩]
def gateData135 : Array RowGate := #[
  ⟨[14,13,13,12,11],0x1,0x0,1200⟩,
  ⟨[14,13,13,13,10],0x1,0x0,1207⟩,
  ⟨[14,14,12,12,11],0x1,0x0,1255⟩,
  ⟨[14,14,13,11,11],0x1,0x0,1269⟩,
  ⟨[14,14,13,12,10],0x1,0x0,1274⟩,
  ⟨[14,14,13,13,9],0x1,0x0,1279⟩,
  ⟨[14,14,14,11,10],0x1,0x0,1292⟩,
  ⟨[14,14,14,12,9],0x1,0x0,1296⟩,
  ⟨[14,14,14,13,8],0x1,0x0,1300⟩,
  ⟨[14,14,14,14,7],0x1,0x0,1303⟩,
  ⟨[15,8,8,8,8],0x1,0x0,1038⟩,
  ⟨[15,9,8,8,8],0x1,0x0,1039⟩,
  ⟨[15,12,12,12,12],0x1,0x0,1132⟩,
  ⟨[15,13,12,12,11],0x1,0x0,1179⟩,
  ⟨[15,13,13,11,11],0x1,0x0,1194⟩,
  ⟨[15,13,13,12,10],0x1,0x0,1199⟩]
def gateData136 : Array RowGate := #[
  ⟨[15,13,13,13,9],0x1,0x0,1206⟩,
  ⟨[15,14,12,11,11],0x1,0x0,1249⟩,
  ⟨[15,14,12,12,10],0x1,0x0,1254⟩,
  ⟨[15,14,13,11,10],0x1,0x0,1268⟩,
  ⟨[15,14,13,12,9],0x1,0x0,1273⟩,
  ⟨[15,14,13,13,8],0x1,0x0,1278⟩,
  ⟨[15,14,14,10,10],0x1,0x0,1287⟩,
  ⟨[15,14,14,11,9],0x1,0x0,1291⟩,
  ⟨[15,14,14,12,8],0x1,0x0,1295⟩,
  ⟨[15,14,14,13,7],0x1,0x0,1299⟩,
  ⟨[15,14,14,14,6],0x1,0x0,1302⟩,
  ⟨[15,15,11,11,11],0x1,0x0,1330⟩,
  ⟨[15,15,12,11,10],0x1,0x0,1343⟩,
  ⟨[15,15,12,12,9],0x1,0x0,1347⟩,
  ⟨[15,15,13,10,10],0x1,0x0,1355⟩,
  ⟨[15,15,13,11,9],0x1,0x0,1359⟩]
def gateData137 : Array RowGate := #[
  ⟨[15,15,13,12,8],0x1,0x0,1362⟩,
  ⟨[15,15,13,13,7],0x1,0x0,1365⟩,
  ⟨[15,15,14,10,9],0x1,0x0,1372⟩,
  ⟨[15,15,14,11,8],0x1,0x0,1375⟩,
  ⟨[15,15,14,12,7],0x1,0x0,1377⟩,
  ⟨[15,15,14,13,6],0x1,0x0,1379⟩,
  ⟨[15,15,14,14,5],0x1,0x0,1380⟩,
  ⟨[15,15,15,9,9],0x1,0x0,1384⟩,
  ⟨[15,15,15,10,8],0x1,0x0,1386⟩,
  ⟨[15,15,15,11,7],0x1,0x0,1388⟩,
  ⟨[15,15,15,12,6],0x1,0x0,1389⟩,
  ⟨[15,15,15,13,5],0x1,0x0,1390⟩,
  ⟨[16,12,12,12,11],0x1,0x0,1131⟩,
  ⟨[16,13,12,11,11],0x1,0x0,1173⟩,
  ⟨[16,13,12,12,10],0x1,0x0,1178⟩,
  ⟨[16,13,13,11,10],0x1,0x0,1193⟩]
def gateData138 : Array RowGate := #[
  ⟨[16,13,13,12,9],0x1,0x0,1198⟩,
  ⟨[16,13,13,13,8],0x1,0x0,1205⟩,
  ⟨[16,14,11,11,11],0x1,0x0,1235⟩,
  ⟨[16,14,12,11,10],0x1,0x0,1248⟩,
  ⟨[16,14,12,12,9],0x1,0x0,1253⟩,
  ⟨[16,14,13,10,10],0x1,0x0,1263⟩,
  ⟨[16,14,13,11,9],0x1,0x0,1267⟩,
  ⟨[16,14,13,12,8],0x1,0x0,1272⟩,
  ⟨[16,14,13,13,7],0x1,0x0,1277⟩,
  ⟨[16,14,14,10,9],0x1,0x0,1286⟩,
  ⟨[16,14,14,11,8],0x1,0x0,1290⟩,
  ⟨[16,14,14,12,7],0x1,0x0,1294⟩,
  ⟨[16,14,14,13,6],0x1,0x0,1298⟩,
  ⟨[16,14,14,14,5],0x1,0x0,1301⟩,
  ⟨[16,15,11,11,10],0x1,0x0,1329⟩,
  ⟨[16,15,12,10,10],0x1,0x0,1338⟩]
def gateData139 : Array RowGate := #[
  ⟨[16,15,12,11,9],0x1,0x0,1342⟩,
  ⟨[16,15,12,12,8],0x1,0x0,1346⟩,
  ⟨[16,15,13,10,9],0x1,0x0,1354⟩,
  ⟨[16,15,13,11,8],0x1,0x0,1358⟩,
  ⟨[16,15,13,12,7],0x1,0x0,1361⟩,
  ⟨[16,15,13,13,6],0x1,0x0,1364⟩,
  ⟨[16,15,14,9,9],0x1,0x0,1369⟩,
  ⟨[16,15,14,10,8],0x1,0x0,1371⟩,
  ⟨[16,15,14,11,7],0x1,0x0,1374⟩,
  ⟨[16,15,14,12,6],0x1,0x0,1376⟩,
  ⟨[16,15,14,13,5],0x1,0x0,1378⟩,
  ⟨[16,15,15,9,8],0x1,0x0,1383⟩,
  ⟨[16,15,15,10,7],0x1,0x0,1385⟩,
  ⟨[16,15,15,11,6],0x1,0x0,1387⟩,
  ⟨[16,16,11,10,10],0x1,0x0,1411⟩,
  ⟨[16,16,11,11,9],0x1,0x0,1415⟩]
def gateData140 : Array RowGate := #[
  ⟨[16,16,12,10,9],0x1,0x0,1422⟩,
  ⟨[16,16,12,11,8],0x1,0x0,1425⟩,
  ⟨[16,16,12,12,7],0x1,0x0,1427⟩,
  ⟨[16,16,13,9,9],0x1,0x0,1431⟩,
  ⟨[16,16,13,10,8],0x1,0x0,1433⟩,
  ⟨[16,16,13,11,7],0x1,0x0,1435⟩,
  ⟨[16,16,13,12,6],0x1,0x0,1436⟩,
  ⟨[16,16,13,13,5],0x1,0x0,1437⟩,
  ⟨[16,16,14,9,8],0x1,0x0,1440⟩,
  ⟨[16,16,14,10,7],0x1,0x0,1441⟩,
  ⟨[16,16,14,11,6],0x1,0x0,1442⟩,
  ⟨[16,16,15,8,8],0x1,0x0,1443⟩,
  ⟨[16,16,15,9,7],0x1,0x0,1444⟩,
  ⟨[17,12,12,11,11],0x1,0x0,1125⟩,
  ⟨[17,12,12,12,10],0x1,0x0,1130⟩,
  ⟨[17,13,11,11,11],0x1,0x0,1159⟩]
def gateData141 : Array RowGate := #[
  ⟨[17,13,12,11,10],0x1,0x0,1172⟩,
  ⟨[17,13,12,12,9],0x1,0x0,1177⟩,
  ⟨[17,13,13,10,10],0x1,0x0,1188⟩,
  ⟨[17,13,13,11,9],0x1,0x0,1192⟩,
  ⟨[17,13,13,12,8],0x1,0x0,1197⟩,
  ⟨[17,13,13,13,7],0x1,0x0,1204⟩,
  ⟨[17,14,11,11,10],0x1,0x0,1234⟩,
  ⟨[17,14,12,10,10],0x1,0x0,1243⟩,
  ⟨[17,14,12,11,9],0x1,0x0,1247⟩,
  ⟨[17,14,12,12,8],0x1,0x0,1252⟩,
  ⟨[17,14,13,10,9],0x1,0x0,1262⟩,
  ⟨[17,14,13,11,8],0x1,0x0,1266⟩,
  ⟨[17,14,13,12,7],0x1,0x0,1271⟩,
  ⟨[17,14,13,13,6],0x1,0x0,1276⟩,
  ⟨[17,14,14,9,9],0x1,0x0,1283⟩,
  ⟨[17,14,14,10,8],0x1,0x0,1285⟩]
def gateData142 : Array RowGate := #[
  ⟨[17,14,14,11,7],0x1,0x0,1289⟩,
  ⟨[17,14,14,12,6],0x1,0x0,1293⟩,
  ⟨[17,14,14,13,5],0x1,0x0,1297⟩,
  ⟨[17,15,11,10,10],0x1,0x0,1324⟩,
  ⟨[17,15,11,11,9],0x1,0x0,1328⟩,
  ⟨[17,15,12,10,9],0x1,0x0,1337⟩,
  ⟨[17,15,12,11,8],0x1,0x0,1341⟩,
  ⟨[17,15,12,12,7],0x1,0x0,1345⟩,
  ⟨[17,15,13,9,9],0x1,0x0,1351⟩,
  ⟨[17,15,13,10,8],0x1,0x0,1353⟩,
  ⟨[17,15,13,11,7],0x1,0x0,1357⟩,
  ⟨[17,15,13,12,6],0x1,0x0,1360⟩,
  ⟨[17,15,13,13,5],0x1,0x0,1363⟩,
  ⟨[17,15,14,9,8],0x1,0x0,1368⟩,
  ⟨[17,15,14,10,7],0x1,0x0,1370⟩,
  ⟨[17,15,14,11,6],0x1,0x0,1373⟩]
def gateData143 : Array RowGate := #[
  ⟨[17,15,15,8,8],0x1,0x0,1381⟩,
  ⟨[17,15,15,9,7],0x1,0x0,1382⟩,
  ⟨[17,16,10,10,10],0x1,0x0,1403⟩,
  ⟨[17,16,11,10,9],0x1,0x0,1410⟩,
  ⟨[17,16,11,11,8],0x1,0x0,1414⟩,
  ⟨[17,16,12,9,9],0x1,0x0,1419⟩,
  ⟨[17,16,12,10,8],0x1,0x0,1421⟩,
  ⟨[17,16,12,11,7],0x1,0x0,1424⟩,
  ⟨[17,16,12,12,6],0x1,0x0,1426⟩,
  ⟨[17,16,13,9,8],0x1,0x0,1430⟩,
  ⟨[17,16,13,10,7],0x1,0x0,1432⟩,
  ⟨[17,16,13,11,6],0x1,0x0,1434⟩,
  ⟨[17,16,14,8,8],0x1,0x0,1438⟩,
  ⟨[17,16,14,9,7],0x1,0x0,1439⟩,
  ⟨[17,17,10,10,9],0x1,0x0,1457⟩,
  ⟨[17,17,11,9,9],0x1,0x0,1461⟩]
def gateData144 : Array RowGate := #[
  ⟨[17,17,11,10,8],0x1,0x0,1463⟩,
  ⟨[17,17,11,11,7],0x1,0x0,1465⟩,
  ⟨[17,17,12,9,8],0x1,0x0,1468⟩,
  ⟨[17,17,12,10,7],0x1,0x0,1469⟩,
  ⟨[17,17,12,11,6],0x1,0x0,1470⟩,
  ⟨[17,17,13,8,8],0x1,0x0,1471⟩,
  ⟨[17,17,13,9,7],0x1,0x0,1472⟩,
  ⟨[18,12,11,11,11],0x1,0x0,1111⟩,
  ⟨[18,12,12,11,10],0x1,0x0,1124⟩,
  ⟨[18,12,12,12,9],0x1,0x0,1129⟩,
  ⟨[18,13,11,11,10],0x1,0x0,1158⟩,
  ⟨[18,13,12,10,10],0x1,0x0,1167⟩,
  ⟨[18,13,12,11,9],0x1,0x0,1171⟩,
  ⟨[18,13,12,12,8],0x1,0x0,1176⟩,
  ⟨[18,13,13,10,9],0x1,0x0,1187⟩,
  ⟨[18,13,13,11,8],0x1,0x0,1191⟩]
def gateData145 : Array RowGate := #[
  ⟨[18,13,13,12,7],0x1,0x0,1196⟩,
  ⟨[18,13,13,13,6],0x1,0x0,1203⟩,
  ⟨[18,14,11,10,10],0x1,0x0,1229⟩,
  ⟨[18,14,11,11,9],0x1,0x0,1233⟩,
  ⟨[18,14,12,10,9],0x1,0x0,1242⟩,
  ⟨[18,14,12,11,8],0x1,0x0,1246⟩,
  ⟨[18,14,12,12,7],0x1,0x0,1251⟩,
  ⟨[18,14,13,9,9],0x1,0x0,1259⟩,
  ⟨[18,14,13,10,8],0x1,0x0,1261⟩,
  ⟨[18,14,13,11,7],0x1,0x0,1265⟩,
  ⟨[18,14,13,12,6],0x1,0x0,1270⟩,
  ⟨[18,14,13,13,5],0x1,0x0,1275⟩,
  ⟨[18,14,14,9,8],0x1,0x0,1282⟩,
  ⟨[18,14,14,10,7],0x1,0x0,1284⟩,
  ⟨[18,14,14,11,6],0x1,0x0,1288⟩,
  ⟨[18,15,10,10,10],0x1,0x0,1316⟩]
def gateData146 : Array RowGate := #[
  ⟨[18,15,11,10,9],0x1,0x0,1323⟩,
  ⟨[18,15,11,11,8],0x1,0x0,1327⟩,
  ⟨[18,15,12,9,9],0x1,0x0,1334⟩,
  ⟨[18,15,12,10,8],0x1,0x0,1336⟩,
  ⟨[18,15,12,11,7],0x1,0x0,1340⟩,
  ⟨[18,15,12,12,6],0x1,0x0,1344⟩,
  ⟨[18,15,13,9,8],0x1,0x0,1350⟩,
  ⟨[18,15,13,10,7],0x1,0x0,1352⟩,
  ⟨[18,15,13,11,6],0x1,0x0,1356⟩,
  ⟨[18,15,14,8,8],0x1,0x0,1366⟩,
  ⟨[18,15,14,9,7],0x1,0x0,1367⟩,
  ⟨[18,16,10,10,9],0x1,0x0,1402⟩,
  ⟨[18,16,11,9,9],0x1,0x0,1407⟩,
  ⟨[18,16,11,10,8],0x1,0x0,1409⟩,
  ⟨[18,16,11,11,7],0x1,0x0,1413⟩,
  ⟨[18,16,12,9,8],0x1,0x0,1418⟩]
def gateData147 : Array RowGate := #[
  ⟨[18,16,12,10,7],0x1,0x0,1420⟩,
  ⟨[18,16,12,11,6],0x1,0x0,1423⟩,
  ⟨[18,16,13,8,8],0x1,0x0,1428⟩,
  ⟨[18,16,13,9,7],0x1,0x0,1429⟩,
  ⟨[18,17,10,9,9],0x1,0x0,1454⟩,
  ⟨[18,17,10,10,8],0x1,0x0,1456⟩,
  ⟨[18,17,11,9,8],0x1,0x0,1460⟩,
  ⟨[18,17,11,10,7],0x1,0x0,1462⟩,
  ⟨[18,17,11,11,6],0x1,0x0,1464⟩,
  ⟨[18,17,12,8,8],0x1,0x0,1466⟩,
  ⟨[18,17,12,9,7],0x1,0x0,1467⟩,
  ⟨[18,18,9,9,9],0x1,0x0,1482⟩,
  ⟨[18,18,10,9,8],0x1,0x0,1485⟩,
  ⟨[18,18,10,10,7],0x1,0x0,1486⟩,
  ⟨[18,18,11,8,8],0x1,0x0,1487⟩,
  ⟨[18,18,11,9,7],0x1,0x0,1488⟩]
def gateData148 : Array RowGate := #[
  ⟨[19,11,11,11,11],0x1,0x0,1084⟩,
  ⟨[19,12,11,11,10],0x1,0x0,1110⟩,
  ⟨[19,12,12,10,10],0x1,0x0,1119⟩,
  ⟨[19,12,12,11,9],0x1,0x0,1123⟩,
  ⟨[19,12,12,12,8],0x1,0x0,1128⟩,
  ⟨[19,13,11,10,10],0x1,0x0,1153⟩,
  ⟨[19,13,11,11,9],0x1,0x0,1157⟩,
  ⟨[19,13,12,10,9],0x1,0x0,1166⟩,
  ⟨[19,13,12,11,8],0x1,0x0,1170⟩,
  ⟨[19,13,12,12,7],0x1,0x0,1175⟩,
  ⟨[19,13,13,9,9],0x1,0x0,1184⟩,
  ⟨[19,13,13,10,8],0x1,0x0,1186⟩,
  ⟨[19,13,13,11,7],0x1,0x0,1190⟩,
  ⟨[19,13,13,12,6],0x1,0x0,1195⟩,
  ⟨[19,13,13,13,5],0x1,0x0,1202⟩,
  ⟨[19,14,10,10,10],0x1,0x0,1221⟩]
def gateData149 : Array RowGate := #[
  ⟨[19,14,11,10,9],0x1,0x0,1228⟩,
  ⟨[19,14,11,11,8],0x1,0x0,1232⟩,
  ⟨[19,14,12,9,9],0x1,0x0,1239⟩,
  ⟨[19,14,12,10,8],0x1,0x0,1241⟩,
  ⟨[19,14,12,11,7],0x1,0x0,1245⟩,
  ⟨[19,14,12,12,6],0x1,0x0,1250⟩,
  ⟨[19,14,13,9,8],0x1,0x0,1258⟩,
  ⟨[19,14,13,10,7],0x1,0x0,1260⟩,
  ⟨[19,14,13,11,6],0x1,0x0,1264⟩,
  ⟨[19,14,14,8,8],0x1,0x0,1280⟩,
  ⟨[19,14,14,9,7],0x1,0x0,1281⟩,
  ⟨[19,15,10,10,9],0x1,0x0,1315⟩,
  ⟨[19,15,11,9,9],0x1,0x0,1320⟩,
  ⟨[19,15,11,10,8],0x1,0x0,1322⟩,
  ⟨[19,15,11,11,7],0x1,0x0,1326⟩,
  ⟨[19,15,12,9,8],0x1,0x0,1333⟩]
def gateData150 : Array RowGate := #[
  ⟨[19,15,12,10,7],0x1,0x0,1335⟩,
  ⟨[19,15,12,11,6],0x1,0x0,1339⟩,
  ⟨[19,15,13,8,8],0x1,0x0,1348⟩,
  ⟨[19,15,13,9,7],0x1,0x0,1349⟩,
  ⟨[19,16,10,9,9],0x1,0x0,1399⟩,
  ⟨[19,16,10,10,8],0x1,0x0,1401⟩,
  ⟨[19,16,11,9,8],0x1,0x0,1406⟩,
  ⟨[19,16,11,10,7],0x1,0x0,1408⟩,
  ⟨[19,16,11,11,6],0x1,0x0,1412⟩,
  ⟨[19,16,12,8,8],0x1,0x0,1416⟩,
  ⟨[19,16,12,9,7],0x1,0x0,1417⟩,
  ⟨[19,17,9,9,9],0x1,0x0,1450⟩,
  ⟨[19,17,10,9,8],0x1,0x0,1453⟩,
  ⟨[19,17,10,10,7],0x1,0x0,1455⟩,
  ⟨[19,17,11,8,8],0x1,0x0,1458⟩,
  ⟨[19,17,11,9,7],0x1,0x0,1459⟩]
def gateData151 : Array RowGate := #[
  ⟨[19,18,9,9,8],0x1,0x0,1481⟩,
  ⟨[19,18,10,8,8],0x1,0x0,1483⟩,
  ⟨[19,18,10,9,7],0x1,0x0,1484⟩,
  ⟨[19,19,9,8,8],0x1,0x0,1502⟩,
  ⟨[19,19,9,9,7],0x1,0x0,1503⟩,
  ⟨[20,11,11,11,10],0x1,0x0,1083⟩,
  ⟨[20,12,11,10,10],0x1,0x0,1105⟩,
  ⟨[20,12,11,11,9],0x1,0x0,1109⟩,
  ⟨[20,12,12,10,9],0x1,0x0,1118⟩,
  ⟨[20,12,12,11,8],0x1,0x0,1122⟩,
  ⟨[20,12,12,12,7],0x1,0x0,1127⟩,
  ⟨[20,13,10,10,10],0x1,0x0,1145⟩,
  ⟨[20,13,11,10,9],0x1,0x0,1152⟩,
  ⟨[20,13,11,11,8],0x1,0x0,1156⟩,
  ⟨[20,13,12,9,9],0x1,0x0,1163⟩,
  ⟨[20,13,12,10,8],0x1,0x0,1165⟩]
def gateData152 : Array RowGate := #[
  ⟨[20,13,12,11,7],0x1,0x0,1169⟩,
  ⟨[20,13,12,12,6],0x1,0x0,1174⟩,
  ⟨[20,13,13,9,8],0x1,0x0,1183⟩,
  ⟨[20,13,13,10,7],0x1,0x0,1185⟩,
  ⟨[20,13,13,11,6],0x1,0x0,1189⟩,
  ⟨[20,14,10,10,9],0x1,0x0,1220⟩,
  ⟨[20,14,11,9,9],0x1,0x0,1225⟩,
  ⟨[20,14,11,10,8],0x1,0x0,1227⟩,
  ⟨[20,14,11,11,7],0x1,0x0,1231⟩,
  ⟨[20,14,12,9,8],0x1,0x0,1238⟩,
  ⟨[20,14,12,10,7],0x1,0x0,1240⟩,
  ⟨[20,14,12,11,6],0x1,0x0,1244⟩,
  ⟨[20,14,13,8,8],0x1,0x0,1256⟩,
  ⟨[20,14,13,9,7],0x1,0x0,1257⟩,
  ⟨[20,15,10,9,9],0x1,0x0,1312⟩,
  ⟨[20,15,10,10,8],0x1,0x0,1314⟩]
def gateData153 : Array RowGate := #[
  ⟨[20,15,11,9,8],0x1,0x0,1319⟩,
  ⟨[20,15,11,10,7],0x1,0x0,1321⟩,
  ⟨[20,15,11,11,6],0x1,0x0,1325⟩,
  ⟨[20,15,12,8,8],0x1,0x0,1331⟩,
  ⟨[20,15,12,9,7],0x1,0x0,1332⟩,
  ⟨[20,16,9,9,9],0x1,0x0,1395⟩,
  ⟨[20,16,10,9,8],0x1,0x0,1398⟩,
  ⟨[20,16,10,10,7],0x1,0x0,1400⟩,
  ⟨[20,16,11,8,8],0x1,0x0,1404⟩,
  ⟨[20,16,11,9,7],0x1,0x0,1405⟩,
  ⟨[20,17,9,9,8],0x1,0x0,1449⟩,
  ⟨[20,17,10,8,8],0x1,0x0,1451⟩,
  ⟨[20,17,10,9,7],0x1,0x0,1452⟩,
  ⟨[20,18,9,8,8],0x1,0x0,1479⟩,
  ⟨[20,18,9,9,7],0x1,0x0,1480⟩,
  ⟨[20,19,8,8,8],0x1,0x0,1501⟩]
def gateData154 : Array RowGate := #[
  ⟨[21,11,11,10,10],0x1,0x0,1078⟩,
  ⟨[21,11,11,11,9],0x1,0x0,1082⟩,
  ⟨[21,12,10,10,10],0x1,0x0,1097⟩,
  ⟨[21,12,11,10,9],0x1,0x0,1104⟩,
  ⟨[21,12,11,11,8],0x1,0x0,1108⟩,
  ⟨[21,12,12,9,9],0x1,0x0,1115⟩,
  ⟨[21,12,12,10,8],0x1,0x0,1117⟩,
  ⟨[21,12,12,11,7],0x1,0x0,1121⟩,
  ⟨[21,12,12,12,6],0x1,0x0,1126⟩,
  ⟨[21,13,10,10,9],0x1,0x0,1144⟩,
  ⟨[21,13,11,9,9],0x1,0x0,1149⟩,
  ⟨[21,13,11,10,8],0x1,0x0,1151⟩,
  ⟨[21,13,11,11,7],0x1,0x0,1155⟩,
  ⟨[21,13,12,9,8],0x1,0x0,1162⟩,
  ⟨[21,13,12,10,7],0x1,0x0,1164⟩,
  ⟨[21,13,12,11,6],0x1,0x0,1168⟩]
def gateData155 : Array RowGate := #[
  ⟨[21,13,13,8,8],0x1,0x0,1181⟩,
  ⟨[21,13,13,9,7],0x1,0x0,1182⟩,
  ⟨[21,14,10,9,9],0x1,0x0,1217⟩,
  ⟨[21,14,10,10,8],0x1,0x0,1219⟩,
  ⟨[21,14,11,9,8],0x1,0x0,1224⟩,
  ⟨[21,14,11,10,7],0x1,0x0,1226⟩,
  ⟨[21,14,11,11,6],0x1,0x0,1230⟩,
  ⟨[21,14,12,8,8],0x1,0x0,1236⟩,
  ⟨[21,14,12,9,7],0x1,0x0,1237⟩,
  ⟨[21,15,9,9,9],0x1,0x0,1308⟩,
  ⟨[21,15,10,9,8],0x1,0x0,1311⟩,
  ⟨[21,15,10,10,7],0x1,0x0,1313⟩,
  ⟨[21,15,11,8,8],0x1,0x0,1317⟩,
  ⟨[21,15,11,9,7],0x1,0x0,1318⟩,
  ⟨[21,16,9,9,8],0x1,0x0,1394⟩,
  ⟨[21,16,10,8,8],0x1,0x0,1396⟩]
def gateData156 : Array RowGate := #[
  ⟨[21,16,10,9,7],0x1,0x0,1397⟩,
  ⟨[21,17,9,8,8],0x1,0x0,1447⟩,
  ⟨[21,17,9,9,7],0x1,0x0,1448⟩,
  ⟨[21,18,8,8,8],0x1,0x0,1478⟩,
  ⟨[22,11,10,10,10],0x1,0x0,1070⟩,
  ⟨[22,11,11,10,9],0x1,0x0,1077⟩,
  ⟨[22,11,11,11,8],0x1,0x0,1081⟩,
  ⟨[22,12,10,10,9],0x1,0x0,1096⟩,
  ⟨[22,12,11,9,9],0x1,0x0,1101⟩,
  ⟨[22,12,11,10,8],0x1,0x0,1103⟩,
  ⟨[22,12,11,11,7],0x1,0x0,1107⟩,
  ⟨[22,12,12,9,8],0x1,0x0,1114⟩,
  ⟨[22,12,12,10,7],0x1,0x0,1116⟩,
  ⟨[22,12,12,11,6],0x1,0x0,1120⟩,
  ⟨[22,13,10,9,9],0x1,0x0,1141⟩,
  ⟨[22,13,10,10,8],0x1,0x0,1143⟩]
def gateData157 : Array RowGate := #[
  ⟨[22,13,11,9,8],0x1,0x0,1148⟩,
  ⟨[22,13,11,10,7],0x1,0x0,1150⟩,
  ⟨[22,13,11,11,6],0x1,0x0,1154⟩,
  ⟨[22,13,12,8,8],0x1,0x0,1160⟩,
  ⟨[22,13,12,9,7],0x1,0x0,1161⟩,
  ⟨[22,14,9,9,9],0x1,0x0,1213⟩,
  ⟨[22,14,10,9,8],0x1,0x0,1216⟩,
  ⟨[22,14,10,10,7],0x1,0x0,1218⟩,
  ⟨[22,14,11,8,8],0x1,0x0,1222⟩,
  ⟨[22,14,11,9,7],0x1,0x0,1223⟩,
  ⟨[22,15,9,9,8],0x1,0x0,1307⟩,
  ⟨[22,15,10,8,8],0x1,0x0,1309⟩,
  ⟨[22,15,10,9,7],0x1,0x0,1310⟩,
  ⟨[22,16,9,8,8],0x1,0x0,1392⟩,
  ⟨[22,16,9,9,7],0x1,0x0,1393⟩,
  ⟨[22,17,8,8,8],0x1,0x0,1446⟩]
def gateData158 : Array RowGate := #[
  ⟨[23,10,10,10,10],0x1,0x0,1057⟩,
  ⟨[23,11,10,10,9],0x1,0x0,1069⟩,
  ⟨[23,11,11,9,9],0x1,0x0,1074⟩,
  ⟨[23,11,11,10,8],0x1,0x0,1076⟩,
  ⟨[23,11,11,11,7],0x1,0x0,1080⟩,
  ⟨[23,12,10,9,9],0x1,0x0,1093⟩,
  ⟨[23,12,10,10,8],0x1,0x0,1095⟩,
  ⟨[23,12,11,9,8],0x1,0x0,1100⟩,
  ⟨[23,12,11,10,7],0x1,0x0,1102⟩,
  ⟨[23,12,11,11,6],0x1,0x0,1106⟩,
  ⟨[23,12,12,8,8],0x1,0x0,1112⟩,
  ⟨[23,12,12,9,7],0x1,0x0,1113⟩,
  ⟨[23,13,9,9,9],0x1,0x0,1137⟩,
  ⟨[23,13,10,9,8],0x1,0x0,1140⟩,
  ⟨[23,13,10,10,7],0x1,0x0,1142⟩,
  ⟨[23,13,11,8,8],0x1,0x0,1146⟩]
def gateData159 : Array RowGate := #[
  ⟨[23,13,11,9,7],0x1,0x0,1147⟩,
  ⟨[23,14,9,9,8],0x1,0x0,1212⟩,
  ⟨[23,14,10,8,8],0x1,0x0,1214⟩,
  ⟨[23,14,10,9,7],0x1,0x0,1215⟩,
  ⟨[23,15,9,8,8],0x1,0x0,1305⟩,
  ⟨[23,15,9,9,7],0x1,0x0,1306⟩,
  ⟨[23,16,8,8,8],0x1,0x0,1391⟩,
  ⟨[24,10,10,10,9],0x1,0x0,1056⟩,
  ⟨[24,11,10,9,9],0x1,0x0,1066⟩,
  ⟨[24,11,10,10,8],0x1,0x0,1068⟩,
  ⟨[24,11,11,9,8],0x1,0x0,1073⟩,
  ⟨[24,11,11,10,7],0x1,0x0,1075⟩,
  ⟨[24,11,11,11,6],0x1,0x0,1079⟩,
  ⟨[24,12,9,9,9],0x1,0x0,1089⟩,
  ⟨[24,12,10,9,8],0x1,0x0,1092⟩,
  ⟨[24,12,10,10,7],0x1,0x0,1094⟩]
def gateData160 : Array RowGate := #[
  ⟨[24,12,11,8,8],0x1,0x0,1098⟩,
  ⟨[24,12,11,9,7],0x1,0x0,1099⟩,
  ⟨[24,13,9,9,8],0x1,0x0,1136⟩,
  ⟨[24,13,10,8,8],0x1,0x0,1138⟩,
  ⟨[24,13,10,9,7],0x1,0x0,1139⟩,
  ⟨[24,14,9,8,8],0x1,0x0,1210⟩,
  ⟨[24,14,9,9,7],0x1,0x0,1211⟩,
  ⟨[24,15,8,8,8],0x1,0x0,1304⟩,
  ⟨[25,10,10,9,9],0x1,0x0,1053⟩,
  ⟨[25,10,10,10,8],0x1,0x0,1055⟩,
  ⟨[25,11,9,9,9],0x1,0x0,1062⟩,
  ⟨[25,11,10,9,8],0x1,0x0,1065⟩,
  ⟨[25,11,10,10,7],0x1,0x0,1067⟩,
  ⟨[25,11,11,8,8],0x1,0x0,1071⟩,
  ⟨[25,11,11,9,7],0x1,0x0,1072⟩,
  ⟨[25,12,9,9,8],0x1,0x0,1088⟩]
def gateData161 : Array RowGate := #[
  ⟨[25,12,10,8,8],0x1,0x0,1090⟩,
  ⟨[25,12,10,9,7],0x1,0x0,1091⟩,
  ⟨[25,13,9,8,8],0x1,0x0,1134⟩,
  ⟨[25,13,9,9,7],0x1,0x0,1135⟩,
  ⟨[25,14,8,8,8],0x1,0x0,1209⟩,
  ⟨[26,10,9,9,9],0x1,0x0,1049⟩,
  ⟨[26,10,10,9,8],0x1,0x0,1052⟩,
  ⟨[26,10,10,10,7],0x1,0x0,1054⟩,
  ⟨[26,11,9,9,8],0x1,0x0,1061⟩,
  ⟨[26,11,10,8,8],0x1,0x0,1063⟩,
  ⟨[26,11,10,9,7],0x1,0x0,1064⟩,
  ⟨[26,12,9,8,8],0x1,0x0,1086⟩,
  ⟨[26,12,9,9,7],0x1,0x0,1087⟩,
  ⟨[26,13,8,8,8],0x1,0x0,1133⟩,
  ⟨[27,9,9,9,9],0x1,0x0,1043⟩,
  ⟨[27,10,9,9,8],0x1,0x0,1048⟩]
def gateData162 : Array RowGate := #[
  ⟨[27,10,10,8,8],0x1,0x0,1050⟩,
  ⟨[27,10,10,9,7],0x1,0x0,1051⟩,
  ⟨[27,11,9,8,8],0x1,0x0,1059⟩,
  ⟨[27,11,9,9,7],0x1,0x0,1060⟩,
  ⟨[27,12,8,8,8],0x1,0x0,1085⟩,
  ⟨[28,9,9,9,8],0x1,0x0,1042⟩,
  ⟨[28,10,9,8,8],0x1,0x0,1046⟩,
  ⟨[28,10,9,9,7],0x1,0x0,1047⟩,
  ⟨[28,11,8,8,8],0x1,0x0,1058⟩,
  ⟨[29,9,9,8,8],0x1,0x0,1040⟩,
  ⟨[29,9,9,9,7],0x1,0x0,1041⟩,
  ⟨[29,10,8,8,8],0x1,0x0,1045⟩,
  ⟨[30,9,8,8,8],0x1,0x0,1039⟩,
  ⟨[31,8,8,8,8],0x1,0x0,1038⟩,
  ⟨[8,8,8,8,8,8],0x1,0x0,2009⟩,
  ⟨[9,8,8,8,8,8],0x1,0x0,2009⟩]
def gateData163 : Array RowGate := #[
  ⟨[9,9,8,8,8,8],0x1,0x0,2010⟩,
  ⟨[9,9,9,8,8,8],0x1,0x0,2011⟩,
  ⟨[9,9,9,9,8,8],0x1,0x0,2012⟩,
  ⟨[9,9,9,9,9,8],0x1,0x0,2014⟩,
  ⟨[9,9,9,9,9,9],0x1,0x0,2015⟩,
  ⟨[9,9,9,9,10,10],0x1,0x0,2016⟩,
  ⟨[9,11,9,9,9,9],0x1,0x0,2041⟩,
  ⟨[10,8,8,8,8,8],0x1,0x0,2009⟩,
  ⟨[10,9,8,8,8,8],0x1,0x0,2010⟩,
  ⟨[10,9,9,8,8,8],0x1,0x0,2011⟩,
  ⟨[10,9,9,9,8,8],0x1,0x0,2012⟩,
  ⟨[10,10,8,8,8,8],0x1,0x0,2017⟩,
  ⟨[10,10,9,8,8,8],0x1,0x0,2018⟩,
  ⟨[11,8,8,8,8,8],0x1,0x0,2009⟩,
  ⟨[11,9,8,8,8,8],0x1,0x0,2010⟩,
  ⟨[11,11,11,10,10,10],0x1,0x0,2067⟩]
def gateData164 : Array RowGate := #[
  ⟨[11,11,11,11,10,9],0x1,0x0,2074⟩,
  ⟨[11,11,11,11,11,8],0x1,0x0,2077⟩,
  ⟨[12,11,10,10,10,10],0x1,0x0,2054⟩,
  ⟨[12,11,11,10,10,9],0x1,0x0,2066⟩,
  ⟨[12,11,11,11,9,9],0x1,0x0,2071⟩,
  ⟨[12,11,11,11,10,8],0x1,0x0,2073⟩,
  ⟨[12,11,11,11,11,7],0x1,0x0,2076⟩,
  ⟨[12,12,10,10,10,9],0x1,0x0,2095⟩,
  ⟨[12,12,11,10,9,9],0x1,0x0,2104⟩,
  ⟨[12,12,11,10,10,8],0x1,0x0,2106⟩,
  ⟨[12,12,11,11,9,8],0x1,0x0,2109⟩,
  ⟨[12,12,11,11,10,7],0x1,0x0,2110⟩,
  ⟨[12,12,11,11,11,6],0x1,0x0,2111⟩,
  ⟨[12,12,12,9,9,9],0x1,0x0,2116⟩,
  ⟨[12,12,12,10,9,8],0x1,0x0,2119⟩,
  ⟨[12,12,12,10,10,7],0x1,0x0,2120⟩]
def gateData165 : Array RowGate := #[
  ⟨[12,12,12,11,8,8],0x1,0x0,2121⟩,
  ⟨[12,12,12,11,9,7],0x1,0x0,2122⟩,
  ⟨[13,10,10,10,10,10],0x1,0x0,2035⟩,
  ⟨[13,11,10,10,10,9],0x1,0x0,2053⟩,
  ⟨[13,11,11,10,9,9],0x1,0x0,2063⟩,
  ⟨[13,11,11,10,10,8],0x1,0x0,2065⟩,
  ⟨[13,11,11,11,9,8],0x1,0x0,2070⟩,
  ⟨[13,11,11,11,10,7],0x1,0x0,2072⟩,
  ⟨[13,11,11,11,11,6],0x1,0x0,2075⟩,
  ⟨[13,12,10,10,9,9],0x1,0x0,2092⟩,
  ⟨[13,12,10,10,10,8],0x1,0x0,2094⟩,
  ⟨[13,12,11,9,9,9],0x1,0x0,2100⟩,
  ⟨[13,12,11,10,9,8],0x1,0x0,2103⟩,
  ⟨[13,12,11,10,10,7],0x1,0x0,2105⟩,
  ⟨[13,12,11,11,8,8],0x1,0x0,2107⟩,
  ⟨[13,12,11,11,9,7],0x1,0x0,2108⟩]
def gateData166 : Array RowGate := #[
  ⟨[13,12,12,9,9,8],0x1,0x0,2115⟩,
  ⟨[13,12,12,10,8,8],0x1,0x0,2117⟩,
  ⟨[13,12,12,10,9,7],0x1,0x0,2118⟩,
  ⟨[13,13,10,9,9,9],0x1,0x0,2133⟩,
  ⟨[13,13,10,10,9,8],0x1,0x0,2136⟩,
  ⟨[13,13,10,10,10,7],0x1,0x0,2137⟩,
  ⟨[13,13,11,9,9,8],0x1,0x0,2141⟩,
  ⟨[13,13,11,10,8,8],0x1,0x0,2142⟩,
  ⟨[13,13,11,10,9,7],0x1,0x0,2143⟩,
  ⟨[13,13,12,9,8,8],0x1,0x0,2145⟩,
  ⟨[13,13,12,9,9,7],0x1,0x0,2146⟩,
  ⟨[13,13,13,8,8,8],0x1,0x0,2147⟩,
  ⟨[14,10,10,10,10,9],0x1,0x0,2034⟩,
  ⟨[14,11,10,10,9,9],0x1,0x0,2050⟩,
  ⟨[14,11,10,10,10,8],0x1,0x0,2052⟩,
  ⟨[14,11,11,9,9,9],0x1,0x0,2059⟩]
def gateData167 : Array RowGate := #[
  ⟨[14,11,11,10,9,8],0x1,0x0,2062⟩,
  ⟨[14,11,11,10,10,7],0x1,0x0,2064⟩,
  ⟨[14,11,11,11,8,8],0x1,0x0,2068⟩,
  ⟨[14,11,11,11,9,7],0x1,0x0,2069⟩,
  ⟨[14,12,10,9,9,9],0x1,0x0,2088⟩,
  ⟨[14,12,10,10,9,8],0x1,0x0,2091⟩,
  ⟨[14,12,10,10,10,7],0x1,0x0,2093⟩,
  ⟨[14,12,11,9,9,8],0x1,0x0,2099⟩,
  ⟨[14,12,11,10,8,8],0x1,0x0,2101⟩,
  ⟨[14,12,11,10,9,7],0x1,0x0,2102⟩,
  ⟨[14,12,12,9,8,8],0x1,0x0,2113⟩,
  ⟨[14,12,12,9,9,7],0x1,0x0,2114⟩,
  ⟨[14,13,9,9,9,9],0x1,0x0,2128⟩,
  ⟨[14,13,10,9,9,8],0x1,0x0,2132⟩,
  ⟨[14,13,10,10,8,8],0x1,0x0,2134⟩,
  ⟨[14,13,10,10,9,7],0x1,0x0,2135⟩]
def gateData168 : Array RowGate := #[
  ⟨[14,13,11,9,8,8],0x1,0x0,2139⟩,
  ⟨[14,13,11,9,9,7],0x1,0x0,2140⟩,
  ⟨[14,13,12,8,8,8],0x1,0x0,2144⟩,
  ⟨[14,14,9,9,9,8],0x1,0x0,2154⟩,
  ⟨[14,14,10,9,8,8],0x1,0x0,2156⟩,
  ⟨[14,14,10,9,9,7],0x1,0x0,2157⟩,
  ⟨[14,14,11,8,8,8],0x1,0x0,2158⟩,
  ⟨[15,10,10,10,9,9],0x1,0x0,2031⟩,
  ⟨[15,10,10,10,10,8],0x1,0x0,2033⟩,
  ⟨[15,11,10,9,9,9],0x1,0x0,2046⟩,
  ⟨[15,11,10,10,9,8],0x1,0x0,2049⟩,
  ⟨[15,11,10,10,10,7],0x1,0x0,2051⟩,
  ⟨[15,11,11,9,9,8],0x1,0x0,2058⟩,
  ⟨[15,11,11,10,8,8],0x1,0x0,2060⟩,
  ⟨[15,11,11,10,9,7],0x1,0x0,2061⟩,
  ⟨[15,12,9,9,9,9],0x1,0x0,2083⟩]
def gateData169 : Array RowGate := #[
  ⟨[15,12,10,9,9,8],0x1,0x0,2087⟩,
  ⟨[15,12,10,10,8,8],0x1,0x0,2089⟩,
  ⟨[15,12,10,10,9,7],0x1,0x0,2090⟩,
  ⟨[15,12,11,9,8,8],0x1,0x0,2097⟩,
  ⟨[15,12,11,9,9,7],0x1,0x0,2098⟩,
  ⟨[15,12,12,8,8,8],0x1,0x0,2112⟩,
  ⟨[15,13,9,9,9,8],0x1,0x0,2127⟩,
  ⟨[15,13,10,9,8,8],0x1,0x0,2130⟩,
  ⟨[15,13,10,9,9,7],0x1,0x0,2131⟩,
  ⟨[15,13,11,8,8,8],0x1,0x0,2138⟩,
  ⟨[15,14,9,9,8,8],0x1,0x0,2152⟩,
  ⟨[15,14,9,9,9,7],0x1,0x0,2153⟩,
  ⟨[15,14,10,8,8,8],0x1,0x0,2155⟩,
  ⟨[15,15,9,8,8,8],0x1,0x0,2171⟩,
  ⟨[16,10,10,9,9,9],0x1,0x0,2027⟩,
  ⟨[16,10,10,10,9,8],0x1,0x0,2030⟩]
def gateData170 : Array RowGate := #[
  ⟨[16,10,10,10,10,7],0x1,0x0,2032⟩,
  ⟨[16,11,9,9,9,9],0x1,0x0,2041⟩,
  ⟨[16,11,10,9,9,8],0x1,0x0,2045⟩,
  ⟨[16,11,10,10,8,8],0x1,0x0,2047⟩,
  ⟨[16,11,10,10,9,7],0x1,0x0,2048⟩,
  ⟨[16,11,11,9,8,8],0x1,0x0,2056⟩,
  ⟨[16,11,11,9,9,7],0x1,0x0,2057⟩,
  ⟨[16,12,9,9,9,8],0x1,0x0,2082⟩,
  ⟨[16,12,10,9,8,8],0x1,0x0,2085⟩,
  ⟨[16,12,10,9,9,7],0x1,0x0,2086⟩,
  ⟨[16,12,11,8,8,8],0x1,0x0,2096⟩,
  ⟨[16,13,9,9,8,8],0x1,0x0,2125⟩,
  ⟨[16,13,9,9,9,7],0x1,0x0,2126⟩,
  ⟨[16,13,10,8,8,8],0x1,0x0,2129⟩,
  ⟨[16,14,9,8,8,8],0x1,0x0,2151⟩,
  ⟨[16,15,8,8,8,8],0x1,0x0,2170⟩]
def gateData171 : Array RowGate := #[
  ⟨[17,10,9,9,9,9],0x1,0x0,2022⟩,
  ⟨[17,10,10,9,9,8],0x1,0x0,2026⟩,
  ⟨[17,10,10,10,8,8],0x1,0x0,2028⟩,
  ⟨[17,10,10,10,9,7],0x1,0x0,2029⟩,
  ⟨[17,11,9,9,9,8],0x1,0x0,2040⟩,
  ⟨[17,11,10,9,8,8],0x1,0x0,2043⟩,
  ⟨[17,11,10,9,9,7],0x1,0x0,2044⟩,
  ⟨[17,11,11,8,8,8],0x1,0x0,2055⟩,
  ⟨[17,12,9,9,8,8],0x1,0x0,2080⟩,
  ⟨[17,12,9,9,9,7],0x1,0x0,2081⟩,
  ⟨[17,12,10,8,8,8],0x1,0x0,2084⟩,
  ⟨[17,13,9,8,8,8],0x1,0x0,2124⟩,
  ⟨[17,14,8,8,8,8],0x1,0x0,2150⟩,
  ⟨[18,9,9,9,9,9],0x1,0x0,2015⟩,
  ⟨[18,10,9,9,9,8],0x1,0x0,2021⟩,
  ⟨[18,10,10,9,8,8],0x1,0x0,2024⟩]
def gateData172 : Array RowGate := #[
  ⟨[18,10,10,9,9,7],0x1,0x0,2025⟩,
  ⟨[18,11,9,9,8,8],0x1,0x0,2038⟩,
  ⟨[18,11,9,9,9,7],0x1,0x0,2039⟩,
  ⟨[18,11,10,8,8,8],0x1,0x0,2042⟩,
  ⟨[18,12,9,8,8,8],0x1,0x0,2079⟩,
  ⟨[18,13,8,8,8,8],0x1,0x0,2123⟩,
  ⟨[19,9,9,9,9,8],0x1,0x0,2014⟩,
  ⟨[19,10,9,9,8,8],0x1,0x0,2019⟩,
  ⟨[19,10,9,9,9,7],0x1,0x0,2020⟩,
  ⟨[19,10,10,8,8,8],0x1,0x0,2023⟩,
  ⟨[19,11,9,8,8,8],0x1,0x0,2037⟩,
  ⟨[19,12,8,8,8,8],0x1,0x0,2078⟩,
  ⟨[20,9,9,9,8,8],0x1,0x0,2012⟩,
  ⟨[20,9,9,9,9,7],0x1,0x0,2013⟩,
  ⟨[20,10,9,8,8,8],0x1,0x0,2018⟩,
  ⟨[20,11,8,8,8,8],0x1,0x0,2036⟩]
def gateData173 : Array RowGate := #[
  ⟨[21,9,9,8,8,8],0x1,0x0,2011⟩,
  ⟨[21,10,8,8,8,8],0x1,0x0,2017⟩,
  ⟨[22,9,8,8,8,8],0x1,0x0,2010⟩,
  ⟨[23,8,8,8,8,8],0x1,0x0,2009⟩,
  ⟨[7,9,9,9,9,10,10],0x1,0x0,2613⟩,
  ⟨[7,9,11,9,9,9,9],0x1,0x0,2614⟩,
  ⟨[9,9,9,9,9,9,9],0x1,0x0,2612⟩,
  ⟨[10,9,9,9,9,9,8],0x1,0x0,2611⟩,
  ⟨[10,10,9,9,9,8,8],0x1,0x0,2618⟩,
  ⟨[10,10,10,9,8,8,8],0x1,0x0,2620⟩,
  ⟨[11,9,9,9,9,8,8],0x1,0x0,2610⟩,
  ⟨[11,10,9,9,8,8,8],0x1,0x0,2617⟩,
  ⟨[11,10,10,8,8,8,8],0x1,0x0,2619⟩,
  ⟨[11,11,9,8,8,8,8],0x1,0x0,2622⟩,
  ⟨[12,9,9,9,8,8,8],0x1,0x0,2609⟩,
  ⟨[12,10,9,8,8,8,8],0x1,0x0,2616⟩]
def gateData174 : Array RowGate := #[
  ⟨[12,11,8,8,8,8,8],0x1,0x0,2621⟩,
  ⟨[13,9,9,8,8,8,8],0x1,0x0,2608⟩,
  ⟨[13,10,8,8,8,8,8],0x1,0x0,2615⟩,
  ⟨[14,9,8,8,8,8,8],0x1,0x0,2607⟩,
  ⟨[15,8,8,8,8,8,8],0x1,0x0,2606⟩]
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
  | _ => default
def gateCount : ℕ := 2789
def rootIDs : List ℕ := [287,992,982,972,961,950,938,926,913,900,886,286,1845,1811,1773,1730,1684,1641,1022,1766,1723,1677,1634,1598,1015,1670,1627,1591,1008,1583,1556,1000,991,981,971,960,949,937,925,912,899,885,285,2382,2331,2284,2247,1964,2274,2234,1949,2203,1931,1909,1884,1855,1821,1783,1740,1694,1032,2221,2198,1926,1904,1879,1850,1816,1778,1735,1689,1646,1027,1874,1844,1810,1772,1729,1683,1640,1021,1804,1765,1722,1676,1633,1597,1014,1716,1669,1626,1590,1007,1619,1582,1555,999,1548,990,980,970,959,948,936,924,911,898,884,872,284,2648,2636,2556,2537,2514,2486,2450,2408,2360,1995,2509,2479,2443,2401,2353,2308,1988,2436,2392,2344,2299,1979,2334,2287,2250,1967,2237,1952,1934,1912,1887,1858,1824,1786,1743,1697,1035,2472,2433,2389,2341,2296,1976,2381,2330,2283,2246,1963,2273,2233,1948,2202,1930,1908,1883,1854,1820,1782,1739,1693,1031,2321,2269,2229,1944,2220,2197,1925,1903,1878,1849,1815,1777,1734,1688,1645,1026,2186,1899,1873,1843,1809,1771,1728,1682,1639,1020,1838,1803,1764,1721,1675,1632,1596,1013,1759,1715,1668,1625,1589,1006,1662,1618,1581,1554,998,1575,1547,989,1524,979,969,958,947,935,923,910,897,883,871,283,2773,2772,2765,2760,2754,2745,2732,2715,2602,2752,2742,2729,2712,2693,2599,2726,2708,2689,2595,2683,2666,2588,2579,2566,2549,2526,2498,2462,2420,2007,2739,2724,2706,2687,2593,2702,2681,2664,2586,2658,2577,2564,2547,2524,2496,2460,2418,2005,2675,2655,2574,2641,2561,2544,2521,2493,2457,2415,2367,2002,2539,2516,2488,2452,2410,2362,1997,2481,2445,2403,2355,2310,1990,2394,2346,2301,1981,2289,2252,1969,1954,1936,1914,1889,1860,1826,1788,1745,1037,2720,2699,2678,2661,2583,2673,2653,2572,2639,2559,2542,2519,2491,2455,2413,2365,2000,2647,2635,2555,2536,2513,2485,2449,2407,2359,1994,2508,2478,2442,2400,2352,2307,1987,2435,2391,2343,2298,1978,2333,2286,2249,1966,2236,1951,1933,1911,1886,1857,1823,1785,1742,1696,1034,2630,2532,2506,2476,2440,2398,2350,2305,1985,2471,2432,2388,2340,2295,1975,2380,2329,2282,2245,1962,2272,2232,1947,2201,1929,1907,1882,1853,1819,1781,1738,1692,1030,2426,2377,2326,2279,2242,1959,2320,2268,2228,1943,2219,2196,1924,1902,1877,1848,1814,1776,1733,1687,1644,1025,2261,2216,2193,1921,2185,1898,1872,1842,1808,1770,1727,1681,1638,1019,2169,1868,1837,1802,1763,1720,1674,1631,1595,1012,1798,1758,1714,1667,1624,1588,1005,1709,1661,1617,1580,1553,997,1612,1574,1546,988,1540,1523,978,968,957,946,934,922,909,896,882,870,859,282,2788,2787,2786,2784,2771,2785,2783,2781,2770,2780,2769,2767,2763,2757,2748,2735,2605,2782,2779,2768,2777,2766,2762,2756,2747,2734,2717,2604,2761,2755,2746,2733,2716,2603,2743,2730,2713,2694,2600,2709,2690,2596,2667,2589,2580,2567,2550,2527,2499,2463,2008,2778,2776,2764,2759,2753,2744,2731,2714,2601,2751,2741,2728,2711,2692,2598,2725,2707,2688,2594,2682,2665,2587,2578,2565,2548,2525,2497,2461,2419,2006,2738,2723,2705,2686,2592,2701,2680,2663,2585,2657,2576,2563,2546,2523,2495,2459,2417,2004,2674,2654,2573,2640,2560,2543,2520,2492,2456,2414,2366,2001,2538,2515,2487,2451,2409,2361,1996,2480,2444,2402,2354,2309,1989,2393,2345,2300,1980,2288,2251,1968,1953,1935,1913,1888,1859,1825,1787,1744,1036,2775,2758,2750,2740,2727,2710,2691,2597,2737,2722,2704,2685,2591,2700,2679,2662,2584,2656,2575,2562,2545,2522,2494,2458,2416,2003,2719,2698,2677,2660,2582,2672,2652,2571,2638,2558,2541,2518,2490,2454,2412,2364,1999,2646,2634,2554,2535,2512,2484,2448,2406,2358,1993,2507,2477,2441,2399,2351,2306,1986,2434,2390,2342,2297,1977,2332,2285,2248,1965,2235,1950,1932,1910,1885,1856,1822,1784,1741,1695,1033,2696,2670,2650,2569,2645,2633,2553,2534,2511,2483,2447,2405,2357,1992,2629,2531,2505,2475,2439,2397,2349,2304,1984,2470,2431,2387,2339,2294,1974,2379,2328,2281,2244,1961,2271,2231,1946,2200,1928,1906,1881,1852,1818,1780,1737,1691,1029,2625,2502,2468,2429,2385,2337,2292,1972,2425,2376,2325,2278,2241,1958,2319,2267,2227,1942,2218,2195,1923,1901,1876,1847,1813,1775,1732,1686,1643,1024,2372,2317,2265,2225,1940,2260,2215,2192,1920,2184,1897,1871,1841,1807,1769,1726,1680,1637,1018,2209,2181,1894,2168,1867,1836,1801,1762,1719,1673,1630,1594,1011,1833,1797,1757,1713,1666,1623,1587,1004,1753,1708,1660,1616,1579,1552,996,1656,1611,1573,1545,987,1568,1539,1522,977,1517,967,956,945,933,921,908,895,881,869,858,281,2774,2749,2736,2721,2703,2684,2590,2718,2697,2676,2659,2581,2671,2651,2570,2637,2557,2540,2517,2489,2453,2411,2363,1998,2695,2669,2649,2568,2644,2632,2552,2533,2510,2482,2446,2404,2356,1991,2628,2530,2504,2474,2438,2396,2348,2303,1983,2469,2430,2386,2338,2293,1973,2378,2327,2280,2243,1960,2270,2230,1945,2199,1927,1905,1880,1851,1817,1779,1736,1690,1028,2668,2643,2631,2551,2627,2529,2503,2473,2437,2395,2347,2302,1982,2624,2501,2467,2428,2384,2336,2291,1971,2424,2375,2324,2277,2240,1957,2318,2266,2226,1941,2217,2194,1922,1900,1875,1846,1812,1774,1731,1685,1642,1023,2465,2423,2374,2323,2276,2239,1956,2371,2316,2264,2224,1939,2259,2214,2191,1919,2183,1896,1870,1840,1806,1768,1725,1679,1636,1017,2313,2257,2212,2189,1917,2208,2180,1893,2167,1866,1835,1800,1761,1718,1672,1629,1593,1010,2176,2165,1864,1832,1796,1756,1712,1665,1622,1586,1003,1793,1752,1707,1659,1615,1578,1551,995,1704,1655,1610,1572,1544,986,1606,1567,1538,1521,976,1534,1516,966,1500,955,944,932,920,907,894,880,868,857,848,280,2642,2626,2528,2623,2500,2466,2427,2383,2335,2290,1970,2464,2422,2373,2322,2275,2238,1955,2370,2315,2263,2223,1938,2258,2213,2190,1918,2182,1895,1869,1839,1805,1767,1724,1678,1635,1016,2421,2369,2314,2262,2222,1937,2312,2256,2211,2188,1916,2207,2179,1892,2166,1865,1834,1799,1760,1717,1671,1628,1592,1009,2254,2206,2178,1891,2175,2164,1863,1831,1795,1755,1711,1664,1621,1585,1002,2161,1829,1792,1751,1706,1658,1614,1577,1550,994,1749,1703,1654,1609,1571,1543,985,1651,1605,1566,1537,1520,975,1563,1533,1515,965,1511,1499,954,943,931,919,906,893,879,867,856,847,279,2368,2311,2255,2210,2187,1915,2253,2205,2177,1890,2174,2163,1862,1830,1794,1754,1710,1663,1620,1584,1001,2204,2173,2162,1861,2160,1828,1791,1750,1705,1657,1613,1576,1549,993,2149,1790,1748,1702,1653,1608,1570,1542,984,1700,1650,1604,1565,1536,1519,974,1602,1562,1532,1514,964,1529,1510,1498,953,1495,942,930,918,905,892,878,866,855,846,838,278,2172,2159,1827,2148,1789,1747,1701,1652,1607,1569,1541,983,1746,1699,1649,1603,1564,1535,1518,973,1648,1601,1561,1531,1513,963,1559,1528,1509,1497,952,1507,1494,941,1477,929,917,904,891,877,865,854,845,837,277,1698,1647,1600,1560,1530,1512,962,1599,1558,1527,1508,1496,951,1526,1506,1493,940,1491,1476,928,916,903,890,876,864,853,844,836,830,276,1557,1525,1505,1492,939,1504,1490,1475,927,1474,915,902,889,875,863,852,843,835,829,275,1489,1473,914,1445,901,888,874,862,851,842,834,828,823,274,887,873,861,850,841,833,827,822,273,860,849,840,832,826,821,818,272,839,831,825,820,817,271,824,819,816,809,270,815,808,269,792,268,267,266,265,264,263,262,261,260,259,258,31]

end ToroidalSide63Irreducible
end

section
namespace ToroidalSide63Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide63Irreducible
end

section
namespace ToroidalSide63Irreducible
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
end ToroidalSide63Irreducible
end

section
namespace ToroidalSide63Irreducible
set_option maxRecDepth 16000 in
theorem gateBlocks (b:ℕ) (h:b < 175) : gateBlock b=true := by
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
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 2789:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide63Irreducible
end

section
namespace ToroidalSide63Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 63 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 31 2 0 63

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 63 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 63 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=63) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 63 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 31 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide63Irreducible
end

section
namespace ToroidalSide63Irreducible
open ToroidalSide63Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=63 ∧ 0 < width (gateData id).cap 0)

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
    ∃w,w.Perm s ∧ Wins w [63,0,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=63 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide63Irreducible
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
namespace ToroidalSide63Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 63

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

end ToroidalSide63Strong
end

section
namespace ToroidalSide63Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 63 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [63,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[63,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [63,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide63Strong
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
namespace ToroidalSide63Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide63Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→63 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 63 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [63,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=63)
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
  change c.sum=63 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 63 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=63)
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

end ToroidalSide63Irreducible
end

section
namespace ToroidalSide63Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide63Strong
theorem shape63 (A : K→Finset K) (mass : (∑i,(A i).card)=63)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide63Irreducible
end
end ToroidalR8Vertical63

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H3 :=
  ToroidalR8Vertical63.ToroidalSide63Irreducible.shape63
