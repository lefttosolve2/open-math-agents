import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 69 by 69 board to meet the bounds for rows of size two to four.
Only the final column may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical69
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
namespace ToroidalSide69Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (69*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 69+15 ∧ 3*(3*t+4*q) ≤ 69+8 ∧ 3*p+2*(3*t+4*q) ≤ 69+1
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

end ToroidalSide69Strong
end

section
namespace ToroidalSide69Irreducible
open ToroidalSide69Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t < 9 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=69-r-2*p-3*t
  [69-(y+p+t),y,p,t,0]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=69-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 69 ∧ (t=0 ∨ bound < 69*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound < 69*(b*first+c*j)))
/-- All permitted last moves are bounded by the greatest affordable number of
single hits. Hits on triple rows now create rows of size four. -/
def finalMove (a p t : ℕ) (prices : ℕ×ℕ×ℕ) : Bool :=
  let y:=69-a-2*p-3*t
  let (b,c,d):=prices
  let limit:=a*(b*y+c*p+d*t)/69
  decide (0 < b) &&
    (List.range (min t a+1)).all (fun k =>
      (List.range (min p (a-k)+1)).all (fun g =>
        let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
        decide (limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k)))

def stepOK (rest : List ℕ) (a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  if rest=[] then finalMove a p t prices else smallMove (a+rest.sum) a p t prices nextCap

private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 4 a [x,y,p,t,0] [e,f,g,k,0] [0,b,c,d,0] =
      ((69*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(69*(e:ℤ)-a*x)+(b:ℤ)*(69*f-a*y)+(c:ℤ)*(69*g-a*p)+(d:ℤ)*(69*k-a*t)+0*(69*0-a*0)=_
  push_cast
  ring

private theorem final_bound (a p t e f g k b c d : ℕ)
    (check : finalMove a p t (b,c,d)=true)
    (mass : e+(f+(g+(k+0)))=a) (hy : f ≤ 69-a-2*p-3*t) (hp : g ≤ p) (ht : k ≤ t)
    (sc : 69*(b*f+c*g+d*k) ≤ a*(b*(69-a-2*p-3*t)+c*p+d*t)) :
    permitted (p-g+f) (t-k+g) k := by
  let y:=69-a-2*p-3*t
  let limit:=a*(b*y+c*p+d*t)/69
  let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
  obtain ⟨bpos,all⟩:=Bool.and_eq_true_iff.mp check
  have hb : 0 < b := of_decide_eq_true bpos
  have ik : k∈List.range (min t a+1) := List.mem_range.mpr (by omega)
  have ig : g∈List.range (min p (a-k)+1) := List.mem_range.mpr (by omega)
  have rule : limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k ik) g ig)
  have cost : b*f+c*g+d*k ≤ limit := by
    change 69*(b*f+c*g+d*k) ≤ a*(b*y+c*p+d*t) at sc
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
  let y:=69-(a+rest.sum)-2*p-3*t
  let x:=69-(y+p+t)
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
  have sc : 69*(b*f+c*g+d*k) ≤ bound := by
    have z : ((69*(b*f+c*g+d*k):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  have input : a+rest.sum+2*p+3*t ≤ 69 ∧ (t=0 ∨ bound < 69*d) := of_decide_eq_true ok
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound < 69*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
end ToroidalSide69Irreducible
end

section
namespace ToroidalSide69Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,1,1),(1,2,0),(1,3,0),(1,2,1),(1,1,8),(1,1,9),(1,1,10),(1,1,7),(1,1,11),(1,1,12),(1,1,2),(1,1,13),(1,3,8),(1,2,8),(1,1,6),(1,2,9),(1,1,5),(1,2,7),(1,2,10),(2,3,0),(1,1,14),(2,5,0),(1,2,11),(1,1,15),(1,4,0),(1,3,7),(1,2,2),(2,3,16),(1,2,6),(2,3,18),(1,2,3),(1,3,6),(3,4,0),(2,3,22),(1,2,5),(1,5,0),(2,3,19),(1,2,12),(1,1,17),(1,1,16),(1,1,18),(2,3,14),(1,3,9),(1,4,6),(1,2,13),(483,552,0),(2,3,24),(2,3,20),(345,414,0),(2,3,17),(3,4,21),(2,3,15),(1,3,5),(138,621,0),(138,483,0),(207,483,0),(2,5,18),(207,552,0),(552,621,0),(1,1,19),(2,3,26),(276,345,0),(3,4,36),(3,4,33),(13254,22090,130285),(3,4,24),(207,345,0),(1,6,15),(20886,24367,141011),(14400,18000,85861),(1,3,11),(1,5,13),(312,498,1),(507,661,1),(434,531,1),(761,1184,602),(238,357,216),(113,183,1),(17,25,1),(55,79,16),(125,172,125),(186,313,145),(192,504,124),(468,564,1),(421,538,1),(502,549,1),(586,836,245),(552,759,552),(604,934,520),(477,555,1),(621,759,1),(509,545,1),(247,384,245),(69,87,60),(874,1377,899),(691,1535,799),(812,2390,835),(235,320,314),(135,149,18),(184,207,184),(81,111,59),(234,379,185),(230,577,147),(265,943,183),(286,384,218),(254,378,85),(387,508,296),(909,2749,753),(1012,2693,946),(832,1034,467),(651,712,444),(1707,2526,1037),(372,682,329),(1577,4196,1415),(207,483,207),(207,690,345),(271,346,343),(204,220,112),(359,468,180),(133,208,109),(444,1286,299),(356,860,284),(27,81,41),(1555,1921,829),(1863,2070,1173),(240,769,360),(157,939,313),(864,1029,629),(315,417,228),(581,1008,471),(111,411,251),(287,783,418),(109,459,261),(63,297,102),(89,102,65),(20,55,25),(31,87,50),(48,127,56),(186,836,313),(305,1145,401),(356,1369,523),(586,694,527),(494,846,430),(453,1492,649),(299,1003,362),(458,1615,575),(41,1,134),(43,57,42),(124,406,121),(94,348,110),(135,426,149),(124,328,132),(13,105,59),(44,293,108),(13,149,94),(49,241,145),(45,233,139)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x0,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0x10,0x1010101010101010101010101010101,0⟩,
  ⟨[4],0x314724b34f453,0x9d9c0b000000000000000000000000000000000404040101000000000000000000000000000001010101010101000000000000000000000000010101010101010101000000000000000000000101010101010101010101000000000000000001010101010101010101010101000000000000010101010101010101010101010101000000000101010101010101010101010101010101000001010101010101010101010101010101010101,0⟩,
  ⟨[5],0x31c92cd3d14d5,0x9b9a1f000000000000000000000000000004040404040b01000000000000000000000000040404040404010101000000000000000000000101010101010101010101000000000000000001010101010101010101010101000000000000010101010101010101010101010101000000000101010101010101010101010101010101000001010101010101010101010101010101010101010101010101010101010101010101010101010101,0⟩,
  ⟨[6],0x21892cd3d14d5,0x991f000000000000000000000000000000989796950b010000000000000000000000009404040404040b0101000000000000000000000101010404040401010101000000000000000001010101010101010101010101000000000000010101010101010101010101010101000000000101010101010101010101010101010101000001010101010101010101010101010101010101010101010101010101010101010101010101010101,0⟩,
  ⟨[7],0x114828c390494,0x93000000000000000000000000000000009291901b01000000000000000000000000008f040404040b010100000000000000000000008e040404040401010101000000000000000000010101010101010101010101000000000000000101010101010101010101010101000000000001010101010101010101010101010101000000010101010101010101010101010101010101000101010101010101010101010101010101010101,0⟩,
  ⟨[8],0x10724c390494,0x8d8c1f0b00000000000000000000000000000404040404010100000000000000000000000004040404040b010101000000000000000000010104040404040101010101000000000000000101010101010101010101010101000000000001010101010101010101010101010101000000010101010101010101010101010101010101000101010101010101010101010101010101010101,0⟩,
  ⟨[9],0xc620b34f453,0x8b1f0b0000000000000000000000000000008a89881b0b0b00000000000000000000000000040404040b010101000000000000000000008704040404040b01010101000000000000000001010101040404010101010101000000000000010101010101010101010101010101000000000101010101010101010101010101010101000001010101010101010101010101010101010101,0⟩,
  ⟨[10],0xc520a34f453,0x86850b0000000000000000000000000000000084831b0b0b000000000000000000000000008204040404010101000000000000000000000081040404040b01010101000000000000000001800404040404010101010101000000000000010101010101010101010101010101000000000101010101010101010101010101010101000001010101010101010101010101010101010101,0⟩,
  ⟨[11],0x841c930e412,0x7f0b00000000000000000000000000000000007e1f0b0b0000000000000000000000000000040404040b0101000000000000000000000000040404040b010101010000000000000000007d7c040404040b0101010101000000000000000101010404040401010101010101000000000001010101010101010101010101010101000000010101010101010101010101010101010101,0⟩,
  ⟨[12],0x441892ce412,0xb00000000000000000000000000000000007b1f0b0b0000000000000000000000000000007a791b0b01010000000000000000000000007804040404010101010000000000000000000077040404040b010101010100000000000000017675040404040b010101010101000000000001010101010100040101010101010101000000010101010101010101010101010101010101,0⟩,
  ⟨[13],0x4318828d3d1,0xb000000000000000000000000000000000000740b0b00000000000000000000000000000073721b0b010100000000000000000000000000710404040101010100000000000000000000007004040404010101010100000000000000006f6e040404040b010101010101000000000000010101000404040101010101010101000000000101010101010101010101010101010101,0⟩,
  ⟨[14],0x214724c3d1,0xb0b000000000000000000000000000000006d6c0b01010000000000000000000000000000040404010101010000000000000000000000000404040401010101010000000000000000006b6a0404040b010101010101000000000000010069040404040101010101010101000000000101010101010404010101010101010101,0⟩,
  ⟨[15],0x210624b390,0xb0b0000000000000000000000000000000000680b0101000000000000000000000000000000671b01010101000000000000000000000000660404040101010101000000000000000000006504040404010101010101000000000000006463620404040101010101010101000000000001010104040404010101010101010101,0⟩,
  ⟨[16],0x210620a350,0xb0b0000000000000000000000000000000000610b0101000000000000000000000000000000601b0101010100000000000000000000000000040404010101010100000000000000000000005f04040401010101010100000000000000005e5d04040401010101010101010000000000015c5b5a040404010101010101010101,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x10c51ca30f,0xb0000000000000000000000000000000000000b0101000000000000000000000000000000001b01010101000000000000000000000000000004040101010101000000000000000000000059040404010101010101000000000000000000585704040101010101010101000000000000565554040404010101010101010101,0⟩,
  ⟨[18],0xc51c930d,0xb010100000000000000000000000000000000530101010100000000000000000000000000000404010101010100000000000000000000000052040401010101010100000000000000000051500404010101010101010100000000000000004f4e0404010101010101010101,0⟩,
  ⟨[19],0x841882ce,0x1010000000000000000000000000000000000010101010000000000000000000000000000001b0101010101000000000000000000000000000404010101010101000000000000000000004d4c040101010101010101000000000000004b4a490404010101010101010101,0⟩,
  ⟨[20],0x9,0x10101010101010101,0⟩,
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
  ⟨[69],0x1,0x1,0⟩,
  ⟨[9,8],0x3149310,0x4809090000000000000000000000000000000013060607070000000000000000000000003410100505050505060000000000000000000f0f08080808080808050505000000000000000000000000000000000000000000,7⟩,
  ⟨[9,9],0x214830e,0x4709000000000000000000000000000000001e06060607000000000000000000000000000e0e050505050505000000000000000000460f0f080808080808080505000000000000000000000000000000000000000000,8⟩,
  ⟨[10,7],0x210830f,0x151500000000000000000000000000000000000909090a000000000000000000000000001e13060606060707000000000000000000450808080505050505050606000000000000000000000000000000000000000000,6⟩,
  ⟨[10,8],0x210830f,0x4415000000000000000000000000000000000017090909000000000000000000000000003213060606060607000000000000000000333408080805050505050506000000000000310000000000000000000000000000,7⟩,
  ⟨[10,9],0xc72ce,0x17090900000000000000000000000000001005060606060600000000000000000000330e080808050505050505000000000000002100000000000000000000000000,8⟩,
  ⟨[10,10],0xc72ce,0x70909000000000000000000000000000010050506060606000000000000000000002a0e080808080505050505000000000000002100000000000000000000000000,9⟩,
  ⟨[10,11],0x8728d,0x70900000000000000000000000000001c10050506060600000000000000000000002a0e0808080805050505000000000000000021000000000000000000000000,10⟩,
  ⟨[10,12],0x8628c,0x70700000000000000000000000000000010050505060600000000000000000000002a0e0e08080808050505000000000000000000020000000000000000000000,11⟩,
  ⟨[10,14],0x520c,0xe05050505000000000000000000000000000e0e080808080805000000000000000000430200000000000000000000,13⟩,
  ⟨[10,15],0x4420b,0x600000000000000000000000000000000000e05050500000000000000000000000000120f080808080808000000000000000000001402000000000000000000,14⟩,
  ⟨[11,7],0xc72cf,0xc0c0c000000000000000000000000000030070707090909000000000000000000004232130505060606060607000000000000000000000000000000000000000000,6⟩,
  ⟨[11,8],0xc72ce,0x2d0c0c000000000000000000000000000041170707070909000000000000000000001c10101005050606060606000000000000000000000000000000000000000000,7⟩,
  ⟨[11,9],0x8628d,0xa0c00000000000000000000000000000025070707070900000000000000000000001c101005050506060606000000000000000000000000000000000000000000,8⟩]
def gateData3 : Array RowGate := #[
  ⟨[11,10],0x8628d,0x260a00000000000000000000000000000013060707070700000000000000000000001c101005050505060606000000000000000000000000000000000000000000,9⟩,
  ⟨[11,11],0x4524c,0xa0000000000000000000000000000000013060707070000000000000000000000001c1005050505050606000000000000000000000000000000000000000000,10⟩,
  ⟨[11,14],0x420b,0x10060606000000000000000000000000000e0e080505050505000000000000000000001400000000000000000000,13⟩,
  ⟨[11,19],0x1148,0x5000000000000000000000000000000001208080808000000000000000000000000000200000000000000,18⟩,
  ⟨[12,6],0xc628e,0x18182800000000000000000000000000000009090a0a0a0c000000000000000000000025170606070707070709000000000000000000000000000000000000000000,5⟩,
  ⟨[12,7],0x8628e,0x18180000000000000000000000000000004009090a0a0a00000000000000000000001e131306060707070707000000000000000000000000000000000000000000,6⟩,
  ⟨[12,8],0x8628e,0x1818000000000000000000000000000000220909090a0a00000000000000000000001e131306060607070707000000000000003100000000000000000000000000,7⟩,
  ⟨[12,9],0x4520c,0x1800000000000000000000000000000000220909090a000000000000000000000000001306060606070707000000000000000000000000000000000000000000,8⟩,
  ⟨[12,10],0x4520c,0x15000000000000000000000000000000001709090909000000000000000000000000001306060606060707000000000000000000140000000000000000000000,9⟩,
  ⟨[12,11],0x41cb,0x7090909000000000000000000000000000005060606060607000000000000000000001400000000000000000000,10⟩,
  ⟨[12,12],0x420c,0x17070909000000000000000000000000001010050606060606000000000000000000140200000000000000000000,11⟩,
  ⟨[12,13],0x320b,0x70709000000000000000000000000001c10050506060606000000000000000000000002000000000000000000,12⟩,
  ⟨[12,15],0x218a,0x707000000000000000000000000000000100505050606000000000000000000000014000000000000000000,14⟩,
  ⟨[12,18],0x1148,0x6000000000000000000000000000000000808050505000000000000000000000000000000000000000000,17⟩,
  ⟨[13,6],0x8524d,0x2929000000000000000000000000000000000c0c0c1515000000000000000000000000171707070709090909000000000000000000000000000000000000000000,5⟩,
  ⟨[13,7],0x4524d,0x29000000000000000000000000000000000a0c0c0c15000000000000000000000000301707070707090909000000000000000000000000000000000000000000,6⟩]
def gateData4 : Array RowGate := #[
  ⟨[13,8],0x4520c,0x27000000000000000000000000000000003f0a0c0c0c000000000000000000000000001707070707070909000000000000000000000000000000000000000000,7⟩,
  ⟨[13,9],0x420c,0x2f0a0c0c000000000000000000000000002506070707070709000000000000000000000000000000000000000000,8⟩,
  ⟨[13,10],0x41cb,0x2f0a0a0c000000000000000000000000000006060707070707000000000000000000000000000000000000000000,9⟩,
  ⟨[13,11],0x320c,0x260a0a000000000000000000000000001e130606070707070000000000000000003e1400000000000000000000,10⟩,
  ⟨[13,12],0x318a,0x90a0a000000000000000000000000000000060606070707000000000000000000000000000000000000000000,11⟩,
  ⟨[13,13],0x21cb,0x90a00000000000000000000000000001e130606060707000000000000000000002114000000000000000000,12⟩,
  ⟨[13,14],0x218a,0x1709000000000000000000000000000000130606060607000000000000000000000002020000000000000000,13⟩,
  ⟨[13,16],0x149,0x505060606000000000000000000000000020000000000000000,15⟩,
  ⟨[13,17],0x1148,0x7000000000000000000000000000000001c05050606000000000000000000000000000200000000000000,16⟩,
  ⟨[14,5],0x324e,0x18182800000000000000000000000022260909090a0a0a0a000000000000000000000000000000000000000000,4⟩,
  ⟨[14,6],0x424e,0x151818180000000000000000000000002226090909090a0a0a000000000000002e00000000000000000000000000,5⟩,
  ⟨[14,7],0x320d,0x151818000000000000000000000000002207090909090a0a00000000000000002e000000000000000000000000,6⟩,
  ⟨[14,8],0x31cb,0x15151800000000000000000000000000000707090909090a000000000000000000000000000000000000000000,7⟩,
  ⟨[14,9],0x31cb,0xc1515000000000000000000000000000017070709090909000000000000000000001400000000000000000000,8⟩,
  ⟨[14,10],0x31cb,0x3d0c15000000000000000000000000000017070707090909000000000000000000001400000000000000000000,9⟩,
  ⟨[14,11],0x218a,0xc0c000000000000000000000000000000170707070909000000000000000000000002000000000000000000,10⟩]
def gateData5 : Array RowGate := #[
  ⟨[14,12],0x218a,0x2d0c000000000000000000000000000000060707070709000000000000000000000000020000000000000000,11⟩,
  ⟨[14,13],0x1149,0xc000000000000000000000000000000000607070707000000000000000000000000000000000000000000,12⟩,
  ⟨[14,14],0x7,0x0,13⟩,
  ⟨[14,15],0x149,0x1306060707000000000000000000000000140000000000000000,14⟩,
  ⟨[14,16],0x108,0x6060607000000000000000000000000000000000000000000,15⟩,
  ⟨[15,5],0x11cd,0x2700000000000000000000000000000a0a0a0a0c0c0c000000000000000021140000000000000000000000,4⟩,
  ⟨[15,6],0x21cc,0x28270000000000000000000000000000090a0a0a0a0c0c000000000000000000140200000000000000000000,5⟩,
  ⟨[15,7],0x18c,0x90a0a0a0a0c000000000000000000001402000000000000000000,6⟩,
  ⟨[15,8],0x18c,0x9090a0a0a0a000000000000000000140002020000000000000000,7⟩,
  ⟨[15,9],0x18b,0x909090a0a0a000000000000000000001400020000000000000000,8⟩,
  ⟨[15,10],0x8,0x0,9⟩,
  ⟨[15,11],0x7,0x0,10⟩,
  ⟨[15,12],0x7,0x0,11⟩,
  ⟨[15,13],0x7,0x0,12⟩,
  ⟨[15,14],0x6,0x0,13⟩,
  ⟨[15,15],0x148,0x2517070709000000000000000000000000000000000000000000,14⟩]
def gateData6 : Array RowGate := #[
  ⟨[15,19],0xc6,0x100606000000000000000000000000000000000000000000,18⟩,
  ⟨[16,5],0x11cd,0x3c00000000000000000000000000000a0c0c0c0c151500000000000000003b140002000000000000000000,4⟩,
  ⟨[16,6],0x9,0x0,5⟩,
  ⟨[16,7],0x8,0x0,6⟩,
  ⟨[16,8],0x8,0x0,7⟩,
  ⟨[16,9],0x8,0x0,8⟩,
  ⟨[16,10],0x7,0x0,9⟩,
  ⟨[16,11],0x7,0x0,10⟩,
  ⟨[16,12],0x7,0x0,11⟩,
  ⟨[16,13],0x6,0x0,12⟩,
  ⟨[16,14],0x6,0x0,13⟩,
  ⟨[16,15],0x6,0x0,14⟩,
  ⟨[16,16],0x5,0x0,15⟩,
  ⟨[16,18],0xc6,0x130707000000000000000000000000000000000000000000,17⟩,
  ⟨[17,5],0x9,0x0,4⟩,
  ⟨[17,6],0x8,0x0,5⟩]
def gateData7 : Array RowGate := #[
  ⟨[17,7],0x8,0x0,6⟩,
  ⟨[17,8],0x8,0x0,7⟩,
  ⟨[17,9],0x7,0x0,8⟩,
  ⟨[17,10],0x7,0x0,9⟩,
  ⟨[17,11],0x7,0x0,10⟩,
  ⟨[17,12],0x6,0x0,11⟩,
  ⟨[17,13],0x6,0x0,12⟩,
  ⟨[17,14],0x6,0x0,13⟩,
  ⟨[17,15],0x5,0x0,14⟩,
  ⟨[17,16],0x5,0x0,15⟩,
  ⟨[17,17],0x86,0x909000000000000000000000000000000000000000000,16⟩,
  ⟨[18,4],0x9,0x0,3⟩,
  ⟨[18,5],0x8,0x0,4⟩,
  ⟨[18,6],0x8,0x0,5⟩,
  ⟨[18,7],0x8,0x0,6⟩,
  ⟨[18,8],0x7,0x0,7⟩]
def gateData8 : Array RowGate := #[
  ⟨[18,9],0x7,0x0,8⟩,
  ⟨[18,10],0x7,0x0,9⟩,
  ⟨[18,11],0x6,0x0,10⟩,
  ⟨[18,12],0x6,0x0,11⟩,
  ⟨[18,13],0x6,0x0,12⟩,
  ⟨[18,14],0x5,0x0,13⟩,
  ⟨[18,15],0x5,0x0,14⟩,
  ⟨[18,16],0x1,0x0,15⟩,
  ⟨[18,17],0x1,0x0,16⟩,
  ⟨[18,18],0x1,0x0,17⟩,
  ⟨[19,4],0x8,0x0,3⟩,
  ⟨[19,5],0x8,0x0,4⟩,
  ⟨[19,6],0x8,0x0,5⟩,
  ⟨[19,7],0x7,0x0,6⟩,
  ⟨[19,8],0x7,0x0,7⟩,
  ⟨[19,9],0x7,0x0,8⟩]
def gateData9 : Array RowGate := #[
  ⟨[19,10],0x6,0x0,9⟩,
  ⟨[19,11],0x6,0x0,10⟩,
  ⟨[19,12],0x6,0x0,11⟩,
  ⟨[19,13],0x1,0x0,12⟩,
  ⟨[19,14],0x1,0x0,13⟩,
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
  ⟨[20,9],0x6,0x0,8⟩]
def gateData10 : Array RowGate := #[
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
  ⟨[21,4],0x8,0x0,3⟩,
  ⟨[21,5],0x7,0x0,4⟩,
  ⟨[21,6],0x7,0x0,5⟩,
  ⟨[21,7],0x1,0x0,6⟩,
  ⟨[21,8],0x1,0x0,7⟩]
def gateData11 : Array RowGate := #[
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
  ⟨[21,20],0x1,0x0,19⟩,
  ⟨[21,21],0x1,0x0,20⟩,
  ⟨[22,4],0x1,0x0,3⟩,
  ⟨[22,5],0x1,0x0,4⟩,
  ⟨[22,6],0x1,0x0,5⟩]
def gateData12 : Array RowGate := #[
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
  ⟨[22,18],0x1,0x0,17⟩,
  ⟨[22,19],0x1,0x0,18⟩,
  ⟨[22,20],0x1,0x0,19⟩,
  ⟨[22,21],0x1,0x0,20⟩,
  ⟨[22,22],0x1,0x0,21⟩]
def gateData13 : Array RowGate := #[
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
  ⟨[23,17],0x1,0x0,16⟩,
  ⟨[23,18],0x1,0x0,17⟩]
def gateData14 : Array RowGate := #[
  ⟨[23,19],0x1,0x0,18⟩,
  ⟨[23,20],0x1,0x0,19⟩,
  ⟨[23,21],0x1,0x0,20⟩,
  ⟨[23,22],0x1,0x0,21⟩,
  ⟨[23,23],0x1,0x0,22⟩,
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
  ⟨[24,13],0x1,0x0,12⟩]
def gateData15 : Array RowGate := #[
  ⟨[24,14],0x1,0x0,13⟩,
  ⟨[24,15],0x1,0x0,14⟩,
  ⟨[24,16],0x1,0x0,15⟩,
  ⟨[24,17],0x1,0x0,16⟩,
  ⟨[24,18],0x1,0x0,17⟩,
  ⟨[24,19],0x1,0x0,18⟩,
  ⟨[24,20],0x1,0x0,19⟩,
  ⟨[24,21],0x1,0x0,20⟩,
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[25,6],0x1,0x0,5⟩,
  ⟨[25,7],0x1,0x0,6⟩,
  ⟨[25,8],0x1,0x0,7⟩,
  ⟨[25,9],0x1,0x0,8⟩,
  ⟨[25,10],0x1,0x0,9⟩]
def gateData16 : Array RowGate := #[
  ⟨[25,11],0x1,0x0,10⟩,
  ⟨[25,12],0x1,0x0,11⟩,
  ⟨[25,13],0x1,0x0,12⟩,
  ⟨[25,14],0x1,0x0,13⟩,
  ⟨[25,15],0x1,0x0,14⟩,
  ⟨[25,16],0x1,0x0,15⟩,
  ⟨[25,17],0x1,0x0,16⟩,
  ⟨[25,18],0x1,0x0,17⟩,
  ⟨[25,19],0x1,0x0,18⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩,
  ⟨[26,5],0x1,0x0,4⟩,
  ⟨[26,6],0x1,0x0,5⟩,
  ⟨[26,7],0x1,0x0,6⟩,
  ⟨[26,8],0x1,0x0,7⟩,
  ⟨[26,9],0x1,0x0,8⟩]
def gateData17 : Array RowGate := #[
  ⟨[26,10],0x1,0x0,9⟩,
  ⟨[26,11],0x1,0x0,10⟩,
  ⟨[26,12],0x1,0x0,11⟩,
  ⟨[26,13],0x1,0x0,12⟩,
  ⟨[26,14],0x1,0x0,13⟩,
  ⟨[26,15],0x1,0x0,14⟩,
  ⟨[26,16],0x1,0x0,15⟩,
  ⟨[26,17],0x1,0x0,16⟩,
  ⟨[27,3],0x1,0x0,2⟩,
  ⟨[27,4],0x1,0x0,3⟩,
  ⟨[27,5],0x1,0x0,4⟩,
  ⟨[27,6],0x1,0x0,5⟩,
  ⟨[27,7],0x1,0x0,6⟩,
  ⟨[27,8],0x1,0x0,7⟩,
  ⟨[27,9],0x1,0x0,8⟩,
  ⟨[27,10],0x1,0x0,9⟩]
def gateData18 : Array RowGate := #[
  ⟨[27,11],0x1,0x0,10⟩,
  ⟨[27,12],0x1,0x0,11⟩,
  ⟨[27,13],0x1,0x0,12⟩,
  ⟨[27,14],0x1,0x0,13⟩,
  ⟨[27,15],0x1,0x0,14⟩,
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
  ⟨[28,13],0x1,0x0,12⟩]
def gateData19 : Array RowGate := #[
  ⟨[29,3],0x1,0x0,2⟩,
  ⟨[29,4],0x1,0x0,3⟩,
  ⟨[29,5],0x1,0x0,4⟩,
  ⟨[29,6],0x1,0x0,5⟩,
  ⟨[29,7],0x1,0x0,6⟩,
  ⟨[29,8],0x1,0x0,7⟩,
  ⟨[29,9],0x1,0x0,8⟩,
  ⟨[29,10],0x1,0x0,9⟩,
  ⟨[29,11],0x1,0x0,10⟩,
  ⟨[30,3],0x1,0x0,2⟩,
  ⟨[30,4],0x1,0x0,3⟩,
  ⟨[30,5],0x1,0x0,4⟩,
  ⟨[30,6],0x1,0x0,5⟩,
  ⟨[30,7],0x1,0x0,6⟩,
  ⟨[30,8],0x1,0x0,7⟩,
  ⟨[30,9],0x1,0x0,8⟩]
def gateData20 : Array RowGate := #[
  ⟨[31,3],0x1,0x0,2⟩,
  ⟨[31,4],0x1,0x0,3⟩,
  ⟨[31,5],0x1,0x0,4⟩,
  ⟨[31,6],0x1,0x0,5⟩,
  ⟨[31,7],0x1,0x0,6⟩,
  ⟨[32,3],0x1,0x0,2⟩,
  ⟨[32,4],0x1,0x0,3⟩,
  ⟨[32,5],0x1,0x0,4⟩,
  ⟨[33,3],0x1,0x0,2⟩,
  ⟨[35,34],0x1,0x0,33⟩,
  ⟨[36,33],0x1,0x0,32⟩,
  ⟨[37,32],0x1,0x0,31⟩,
  ⟨[38,31],0x1,0x0,30⟩,
  ⟨[39,30],0x1,0x0,29⟩,
  ⟨[40,29],0x1,0x0,28⟩,
  ⟨[41,28],0x1,0x0,27⟩]
def gateData21 : Array RowGate := #[
  ⟨[42,27],0x1,0x0,26⟩,
  ⟨[43,26],0x1,0x0,25⟩,
  ⟨[44,25],0x1,0x0,24⟩,
  ⟨[45,24],0x1,0x0,23⟩,
  ⟨[46,23],0x1,0x0,22⟩,
  ⟨[47,22],0x1,0x0,21⟩,
  ⟨[48,21],0x1,0x0,20⟩,
  ⟨[49,20],0x1,0x0,19⟩,
  ⟨[50,19],0x1,0x0,18⟩,
  ⟨[51,18],0x1,0x0,17⟩,
  ⟨[52,17],0x1,0x0,16⟩,
  ⟨[53,16],0x1,0x0,15⟩,
  ⟨[54,15],0x1,0x0,14⟩,
  ⟨[55,14],0x1,0x0,13⟩,
  ⟨[56,13],0x1,0x0,12⟩,
  ⟨[57,12],0x1,0x0,11⟩]
def gateData22 : Array RowGate := #[
  ⟨[58,11],0x1,0x0,10⟩,
  ⟨[59,10],0x1,0x0,9⟩,
  ⟨[60,9],0x1,0x0,8⟩,
  ⟨[61,8],0x1,0x0,7⟩,
  ⟨[62,7],0x1,0x0,6⟩,
  ⟨[63,6],0x1,0x0,5⟩,
  ⟨[64,5],0x1,0x0,4⟩,
  ⟨[65,4],0x1,0x0,3⟩,
  ⟨[66,3],0x1,0x0,2⟩,
  ⟨[67,2],0x1,0x0,1⟩,
  ⟨[9,9,8],0x3189,0x1a12080000000000000000000000000000001a120f0f0f08000000000000000000000000020200000000000000,35⟩,
  ⟨[9,9,9],0x2189,0x12080000000000000000000000000000001d1d1d0f0f0f000000000000000000000000020202000000000000,36⟩,
  ⟨[9,10,14],0xc7,0x201111000000000000000000000000000002020202000000,43⟩,
  ⟨[9,10,15],0xc7,0x231111000000000000000000000000000016020202000000,44⟩,
  ⟨[9,11,14],0xc7,0x201111000000000000000000000000000016020202000000,50⟩,
  ⟨[9,12,12],0xc7,0x201111000000000000000000000000000003020202000000,58⟩]
def gateData23 : Array RowGate := #[
  ⟨[9,12,13],0xc7,0x2c2311000000000000000000000000000016030202000000,59⟩,
  ⟨[9,13,11],0xc7,0x2c2311000000000000000000000000000003030202000000,67⟩,
  ⟨[10,9,8],0x2149,0xd05000000000000000000000000000000001212080808000000000000000000000000030202020000000000,35⟩,
  ⟨[10,9,9],0x1149,0x5000000000000000000000000000000001212080808000000000000000000000000020202020000000000,36⟩,
  ⟨[10,10,7],0x1149,0x5000000000000000000000000000000000d12120808000000000000000000000000160302020000000000,37⟩,
  ⟨[10,10,8],0x1149,0x5000000000000000000000000000000000d12120808000000000000000000000000020202020000000000,38⟩,
  ⟨[10,10,9],0x1148,0x8000000000000000000000000000000001a1a120808000000000000000000000000000202020200000000,39⟩,
  ⟨[10,10,10],0x1108,0x800000000000000000000000000000000001a120f08000000000000000000000000000202020200000000,40⟩,
  ⟨[10,10,11],0x1108,0x800000000000000000000000000000000001a1d0f0f000000000000000000000000000202020202000000,41⟩,
  ⟨[10,10,12],0x107,0x1a1d0f0f000000000000000000000000000002020200000000,42⟩,
  ⟨[10,10,14],0xc7,0x200f0f000000000000000000000000000003020202000000,43⟩,
  ⟨[10,12,12],0xc7,0x201d0f000000000000000000000000000003030202000000,58⟩,
  ⟨[11,9,8],0x1149,0x6000000000000000000000000000000000d0e080505000000000000000000000000030202020000000000,35⟩,
  ⟨[11,9,9],0x1148,0x5000000000000000000000000000000000d0e080805000000000000000000000000000202020000000000,36⟩,
  ⟨[11,10,7],0x148,0xd0d0e0505000000000000000000000000000302020000000000,37⟩,
  ⟨[11,10,8],0x1148,0x5000000000000000000000000000000000d0d0e0805000000000000000000000000000302020000000000,38⟩]
def gateData24 : Array RowGate := #[
  ⟨[11,10,9],0x108,0xd120808000000000000000000000000001603020200000000,39⟩,
  ⟨[11,10,10],0x107,0xd120808000000000000000000000000000003020200000000,40⟩,
  ⟨[11,10,11],0xc8,0x1a0808000000000000000000000000000202020202000000,41⟩,
  ⟨[11,11,7],0x108,0xd0d0805000000000000000000000000000303020200000000,45⟩,
  ⟨[11,11,8],0x108,0xd120808000000000000000000000000001603020200000000,46⟩,
  ⟨[11,11,9],0xc7,0xd0808000000000000000000000000000016030202000000,47⟩,
  ⟨[11,11,10],0xc7,0x1a0808000000000000000000000000000002020202000000,48⟩,
  ⟨[11,11,11],0xc6,0x1a1208000000000000000000000000000000020202000000,49⟩,
  ⟨[11,11,19],0x44,0x11000000000000000000000000000000000003020000,51⟩,
  ⟨[11,12,18],0x44,0x11000000000000000000000000000000000003020000,61⟩,
  ⟨[11,13,16],0x44,0x11000000000000000000000000000000000003030000,71⟩,
  ⟨[11,13,17],0x44,0x11000000000000000000000000000000000003020000,72⟩,
  ⟨[11,14,15],0x44,0x11000000000000000000000000000000000003030000,83⟩,
  ⟨[11,14,16],0x4,0x3030000,84⟩,
  ⟨[11,15,15],0x44,0x11000000000000000000000000000000000003030000,95⟩,
  ⟨[12,9,8],0x108,0xe0e0505000000000000000000000000000202020000000000,35⟩]
def gateData25 : Array RowGate := #[
  ⟨[12,9,9],0x108,0xe0e0505000000000000000000000000000202020200000000,36⟩,
  ⟨[12,10,7],0x108,0x2b0e0505000000000000000000000000003a02020200000000,37⟩,
  ⟨[12,10,8],0x108,0x2b0e0505000000000000000000000000001602020200000000,38⟩,
  ⟨[12,10,9],0xc7,0xd0505000000000000000000000000000003020202000000,39⟩,
  ⟨[12,10,10],0x107,0xd0d0805000000000000000000000000000003020200000000,40⟩,
  ⟨[12,11,7],0x6,0x20202000000,45⟩,
  ⟨[12,11,8],0xc7,0xd0505000000000000000000000000000003020202000000,46⟩,
  ⟨[12,11,9],0xc7,0xd0805000000000000000000000000000016030202000000,47⟩,
  ⟨[12,11,10],0xc7,0xd0808000000000000000000000000000016030202000000,48⟩,
  ⟨[12,11,11],0x5,0x302000000,49⟩,
  ⟨[12,12,6],0x6,0x20202000000,52⟩,
  ⟨[12,12,7],0xc7,0xd0e05000000000000000000000000000003030202000000,53⟩,
  ⟨[12,12,8],0xc7,0xd0805000000000000000000000000000003030202000000,54⟩,
  ⟨[12,12,9],0x5,0x302000000,55⟩,
  ⟨[12,12,10],0x5,0x302000000,56⟩,
  ⟨[12,12,11],0x5,0x202000000,57⟩]
def gateData26 : Array RowGate := #[
  ⟨[12,12,12],0x85,0x1a08000000000000000000000000000000000202000000,58⟩,
  ⟨[12,12,15],0x45,0xf000000000000000000000000000000000303020000,60⟩,
  ⟨[12,13,14],0x45,0xf000000000000000000000000000000000303020000,70⟩,
  ⟨[12,13,16],0x4,0x3030000,71⟩,
  ⟨[12,14,15],0x4,0x3030000,83⟩,
  ⟨[13,9,8],0x108,0x39100606000000000000000000000000000302020000000000,35⟩,
  ⟨[13,9,9],0x6,0x20200000000,36⟩,
  ⟨[13,10,7],0x6,0x20200000000,37⟩,
  ⟨[13,10,8],0x6,0x20200000000,38⟩,
  ⟨[13,10,9],0x5,0x202000000,39⟩,
  ⟨[13,10,10],0x5,0x202000000,40⟩,
  ⟨[13,10,11],0xc7,0xd0505000000000000000000000000000038030202000000,41⟩,
  ⟨[13,11,7],0x6,0x30202000000,45⟩,
  ⟨[13,11,8],0x5,0x202000000,46⟩,
  ⟨[13,11,9],0x5,0x202000000,47⟩,
  ⟨[13,11,10],0x5,0x202000000,48⟩]
def gateData27 : Array RowGate := #[
  ⟨[13,11,11],0x5,0x302000000,49⟩,
  ⟨[13,12,6],0x6,0x30202000000,52⟩,
  ⟨[13,12,7],0x5,0x202000000,53⟩,
  ⟨[13,12,8],0x5,0x202000000,54⟩,
  ⟨[13,12,9],0x5,0x302000000,55⟩,
  ⟨[13,12,10],0x5,0x302000000,56⟩,
  ⟨[13,12,11],0x4,0x3000000,57⟩,
  ⟨[13,12,12],0x4,0x3000000,58⟩,
  ⟨[13,13,6],0x5,0x202000000,62⟩,
  ⟨[13,13,7],0x5,0x302000000,63⟩,
  ⟨[13,13,8],0x5,0x302000000,64⟩,
  ⟨[13,13,9],0x5,0x303020000,65⟩,
  ⟨[13,13,10],0x4,0x3000000,66⟩,
  ⟨[13,13,11],0x4,0x3020000,67⟩,
  ⟨[13,13,12],0x4,0x2020000,68⟩,
  ⟨[13,13,13],0x45,0x8000000000000000000000000000000003703020000,69⟩]
def gateData28 : Array RowGate := #[
  ⟨[13,13,16],0x4,0x3030000,71⟩,
  ⟨[13,14,15],0x4,0x3030000,83⟩,
  ⟨[14,9,8],0x6,0x20000000000,35⟩,
  ⟨[14,9,9],0x5,0x200000000,36⟩,
  ⟨[14,10,7],0x6,0x20202000000,37⟩,
  ⟨[14,10,8],0x5,0x200000000,38⟩,
  ⟨[14,10,9],0x5,0x202000000,39⟩,
  ⟨[14,10,10],0x5,0x202000000,40⟩,
  ⟨[14,11,7],0x5,0x202000000,45⟩,
  ⟨[14,11,8],0x5,0x202000000,46⟩,
  ⟨[14,11,9],0x5,0x302000000,47⟩,
  ⟨[14,11,10],0x5,0x202000000,48⟩,
  ⟨[14,11,11],0x4,0x2000000,49⟩,
  ⟨[14,12,6],0x5,0x202000000,52⟩,
  ⟨[14,12,7],0x5,0x302000000,53⟩,
  ⟨[14,12,8],0x5,0x302000000,54⟩]
def gateData29 : Array RowGate := #[
  ⟨[14,12,9],0x5,0x302000000,55⟩,
  ⟨[14,12,10],0x4,0x2000000,56⟩,
  ⟨[14,12,11],0x4,0x3020000,57⟩,
  ⟨[14,12,12],0x4,0x3000000,58⟩,
  ⟨[14,13,6],0x5,0x302000000,62⟩,
  ⟨[14,13,7],0x5,0x303000000,63⟩,
  ⟨[14,13,8],0x5,0x302000000,64⟩,
  ⟨[14,13,9],0x4,0x3020000,65⟩,
  ⟨[14,13,10],0x4,0x3020000,66⟩,
  ⟨[14,13,11],0x4,0x3020000,67⟩,
  ⟨[14,13,12],0x4,0x3020000,68⟩,
  ⟨[14,13,13],0x4,0x3020000,69⟩,
  ⟨[14,14,5],0x5,0x1903030000,73⟩,
  ⟨[14,14,6],0x5,0x303020000,74⟩,
  ⟨[14,14,7],0x5,0x1903020000,75⟩,
  ⟨[14,14,8],0x4,0x3020000,76⟩]
def gateData30 : Array RowGate := #[
  ⟨[14,14,9],0x4,0x3020000,77⟩,
  ⟨[14,14,10],0x4,0x3020000,78⟩,
  ⟨[14,14,11],0x4,0x3030000,79⟩,
  ⟨[14,14,12],0x4,0x3020000,80⟩,
  ⟨[14,14,13],0x3,0x30000,81⟩,
  ⟨[14,14,14],0x1,0x0,82⟩,
  ⟨[15,9,8],0x5,0x200000000,35⟩,
  ⟨[15,9,9],0x5,0x200000000,36⟩,
  ⟨[15,10,7],0x5,0x202000000,37⟩,
  ⟨[15,10,8],0x5,0x202000000,38⟩,
  ⟨[15,10,9],0x5,0x202000000,39⟩,
  ⟨[15,10,10],0x5,0x202000000,40⟩,
  ⟨[15,11,7],0x5,0x202000000,45⟩,
  ⟨[15,11,8],0x5,0x202000000,46⟩,
  ⟨[15,11,9],0x5,0x302000000,47⟩,
  ⟨[15,11,10],0x4,0x2000000,48⟩]
def gateData31 : Array RowGate := #[
  ⟨[15,11,11],0x4,0x2000000,49⟩,
  ⟨[15,12,6],0x5,0x202000000,52⟩,
  ⟨[15,12,7],0x5,0x302000000,53⟩,
  ⟨[15,12,8],0x5,0x302000000,54⟩,
  ⟨[15,12,9],0x4,0x3000000,55⟩,
  ⟨[15,12,10],0x4,0x2000000,56⟩,
  ⟨[15,12,11],0x4,0x3020000,57⟩,
  ⟨[15,12,12],0x4,0x3020000,58⟩,
  ⟨[15,13,6],0x5,0x302020000,62⟩,
  ⟨[15,13,7],0x5,0x303000000,63⟩,
  ⟨[15,13,8],0x4,0x3000000,64⟩,
  ⟨[15,13,9],0x4,0x3020000,65⟩,
  ⟨[15,13,10],0x4,0x3020000,66⟩,
  ⟨[15,13,11],0x4,0x3020000,67⟩,
  ⟨[15,13,12],0x1,0x0,68⟩,
  ⟨[15,13,13],0x1,0x0,69⟩]
def gateData32 : Array RowGate := #[
  ⟨[15,14,5],0x5,0x3619030000,73⟩,
  ⟨[15,14,6],0x5,0x1903020000,74⟩,
  ⟨[15,14,7],0x4,0x3030000,75⟩,
  ⟨[15,14,8],0x4,0x3020000,76⟩,
  ⟨[15,14,9],0x4,0x3020000,77⟩,
  ⟨[15,14,10],0x4,0x3020000,78⟩,
  ⟨[15,14,11],0x1,0x0,79⟩,
  ⟨[15,14,12],0x1,0x0,80⟩,
  ⟨[15,14,13],0x1,0x0,81⟩,
  ⟨[15,14,14],0x1,0x0,82⟩,
  ⟨[15,15,5],0x1,0x0,85⟩,
  ⟨[15,15,6],0x4,0x19030000,86⟩,
  ⟨[15,15,7],0x4,0x24190000,87⟩,
  ⟨[15,15,8],0x4,0x24190000,88⟩,
  ⟨[15,15,9],0x4,0x19190000,89⟩,
  ⟨[15,15,10],0x1,0x0,90⟩]
def gateData33 : Array RowGate := #[
  ⟨[15,15,11],0x1,0x0,91⟩,
  ⟨[15,15,12],0x1,0x0,92⟩,
  ⟨[15,15,13],0x1,0x0,93⟩,
  ⟨[15,15,14],0x1,0x0,94⟩,
  ⟨[15,15,15],0x1,0x0,95⟩,
  ⟨[15,15,19],0x2,0x200,96⟩,
  ⟨[15,16,18],0x2,0x200,109⟩,
  ⟨[15,17,17],0x2,0x300,122⟩,
  ⟨[16,9,8],0x5,0x200000000,35⟩,
  ⟨[16,9,9],0x5,0x200000000,36⟩,
  ⟨[16,10,7],0x5,0x202000000,37⟩,
  ⟨[16,10,8],0x5,0x202000000,38⟩,
  ⟨[16,10,9],0x5,0x202000000,39⟩,
  ⟨[16,10,10],0x4,0x2000000,40⟩,
  ⟨[16,11,7],0x5,0x302000000,45⟩,
  ⟨[16,11,8],0x5,0x202000000,46⟩]
def gateData34 : Array RowGate := #[
  ⟨[16,11,9],0x4,0x2000000,47⟩,
  ⟨[16,11,10],0x4,0x2000000,48⟩,
  ⟨[16,11,11],0x1,0x0,49⟩,
  ⟨[16,12,6],0x5,0x302000000,52⟩,
  ⟨[16,12,7],0x5,0x302000000,53⟩,
  ⟨[16,12,8],0x4,0x2000000,54⟩,
  ⟨[16,12,9],0x4,0x3000000,55⟩,
  ⟨[16,12,10],0x1,0x0,56⟩,
  ⟨[16,12,11],0x1,0x0,57⟩,
  ⟨[16,12,12],0x1,0x0,58⟩,
  ⟨[16,13,6],0x5,0x302020000,62⟩,
  ⟨[16,13,7],0x4,0x3020000,63⟩,
  ⟨[16,13,8],0x4,0x3000000,64⟩,
  ⟨[16,13,9],0x1,0x0,65⟩,
  ⟨[16,13,10],0x1,0x0,66⟩,
  ⟨[16,13,11],0x1,0x0,67⟩]
def gateData35 : Array RowGate := #[
  ⟨[16,13,12],0x1,0x0,68⟩,
  ⟨[16,13,13],0x1,0x0,69⟩,
  ⟨[16,14,5],0x1,0x0,73⟩,
  ⟨[16,14,6],0x4,0x3020000,74⟩,
  ⟨[16,14,7],0x4,0x19030000,75⟩,
  ⟨[16,14,8],0x1,0x0,76⟩,
  ⟨[16,14,9],0x1,0x0,77⟩,
  ⟨[16,14,10],0x1,0x0,78⟩,
  ⟨[16,14,11],0x1,0x0,79⟩,
  ⟨[16,14,12],0x1,0x0,80⟩,
  ⟨[16,14,13],0x1,0x0,81⟩,
  ⟨[16,14,14],0x1,0x0,82⟩,
  ⟨[16,15,5],0x4,0x24190000,85⟩,
  ⟨[16,15,6],0x4,0x19030000,86⟩,
  ⟨[16,15,7],0x1,0x0,87⟩,
  ⟨[16,15,8],0x1,0x0,88⟩]
def gateData36 : Array RowGate := #[
  ⟨[16,15,9],0x1,0x0,89⟩,
  ⟨[16,15,10],0x1,0x0,90⟩,
  ⟨[16,15,11],0x1,0x0,91⟩,
  ⟨[16,15,12],0x1,0x0,92⟩,
  ⟨[16,15,13],0x1,0x0,93⟩,
  ⟨[16,15,14],0x1,0x0,94⟩,
  ⟨[16,15,15],0x1,0x0,95⟩,
  ⟨[16,16,5],0x4,0x24190000,97⟩,
  ⟨[16,16,6],0x1,0x0,98⟩,
  ⟨[16,16,7],0x1,0x0,99⟩,
  ⟨[16,16,8],0x1,0x0,100⟩,
  ⟨[16,16,9],0x1,0x0,101⟩,
  ⟨[16,16,10],0x1,0x0,102⟩,
  ⟨[16,16,11],0x1,0x0,103⟩,
  ⟨[16,16,12],0x1,0x0,104⟩,
  ⟨[16,16,13],0x1,0x0,105⟩]
def gateData37 : Array RowGate := #[
  ⟨[16,16,14],0x1,0x0,106⟩,
  ⟨[16,16,15],0x1,0x0,107⟩,
  ⟨[16,16,16],0x1,0x0,108⟩,
  ⟨[16,16,18],0x2,0x200,109⟩,
  ⟨[16,17,17],0x2,0x300,122⟩,
  ⟨[17,9,8],0x5,0x200000000,35⟩,
  ⟨[17,9,9],0x5,0x200000000,36⟩,
  ⟨[17,10,7],0x5,0x202000000,37⟩,
  ⟨[17,10,8],0x5,0x202000000,38⟩,
  ⟨[17,10,9],0x1,0x0,39⟩,
  ⟨[17,10,10],0x1,0x0,40⟩,
  ⟨[17,11,7],0x5,0x302000000,45⟩,
  ⟨[17,11,8],0x1,0x0,46⟩,
  ⟨[17,11,9],0x1,0x0,47⟩,
  ⟨[17,11,10],0x1,0x0,48⟩,
  ⟨[17,11,11],0x1,0x0,49⟩]
def gateData38 : Array RowGate := #[
  ⟨[17,12,6],0x5,0x302000000,52⟩,
  ⟨[17,12,7],0x1,0x0,53⟩,
  ⟨[17,12,8],0x1,0x0,54⟩,
  ⟨[17,12,9],0x1,0x0,55⟩,
  ⟨[17,12,10],0x1,0x0,56⟩,
  ⟨[17,12,11],0x1,0x0,57⟩,
  ⟨[17,12,12],0x1,0x0,58⟩,
  ⟨[17,13,6],0x1,0x0,62⟩,
  ⟨[17,13,7],0x1,0x0,63⟩,
  ⟨[17,13,8],0x1,0x0,64⟩,
  ⟨[17,13,9],0x1,0x0,65⟩,
  ⟨[17,13,10],0x1,0x0,66⟩,
  ⟨[17,13,11],0x1,0x0,67⟩,
  ⟨[17,13,12],0x1,0x0,68⟩,
  ⟨[17,13,13],0x1,0x0,69⟩,
  ⟨[17,14,5],0x1,0x0,73⟩]
def gateData39 : Array RowGate := #[
  ⟨[17,14,6],0x1,0x0,74⟩,
  ⟨[17,14,7],0x1,0x0,75⟩,
  ⟨[17,14,8],0x1,0x0,76⟩,
  ⟨[17,14,9],0x1,0x0,77⟩,
  ⟨[17,14,10],0x1,0x0,78⟩,
  ⟨[17,14,11],0x1,0x0,79⟩,
  ⟨[17,14,12],0x1,0x0,80⟩,
  ⟨[17,14,13],0x1,0x0,81⟩,
  ⟨[17,14,14],0x1,0x0,82⟩,
  ⟨[17,15,5],0x1,0x0,85⟩,
  ⟨[17,15,6],0x1,0x0,86⟩,
  ⟨[17,15,7],0x1,0x0,87⟩,
  ⟨[17,15,8],0x1,0x0,88⟩,
  ⟨[17,15,9],0x1,0x0,89⟩,
  ⟨[17,15,10],0x1,0x0,90⟩,
  ⟨[17,15,11],0x1,0x0,91⟩]
def gateData40 : Array RowGate := #[
  ⟨[17,15,12],0x1,0x0,92⟩,
  ⟨[17,15,13],0x1,0x0,93⟩,
  ⟨[17,15,14],0x1,0x0,94⟩,
  ⟨[17,15,15],0x1,0x0,95⟩,
  ⟨[17,16,5],0x1,0x0,97⟩,
  ⟨[17,16,6],0x1,0x0,98⟩,
  ⟨[17,16,7],0x1,0x0,99⟩,
  ⟨[17,16,8],0x1,0x0,100⟩,
  ⟨[17,16,9],0x1,0x0,101⟩,
  ⟨[17,16,10],0x1,0x0,102⟩,
  ⟨[17,16,11],0x1,0x0,103⟩,
  ⟨[17,16,12],0x1,0x0,104⟩,
  ⟨[17,16,13],0x1,0x0,105⟩,
  ⟨[17,16,14],0x1,0x0,106⟩,
  ⟨[17,16,15],0x1,0x0,107⟩,
  ⟨[17,16,16],0x1,0x0,108⟩]
def gateData41 : Array RowGate := #[
  ⟨[17,17,5],0x1,0x0,110⟩,
  ⟨[17,17,6],0x1,0x0,111⟩,
  ⟨[17,17,7],0x1,0x0,112⟩,
  ⟨[17,17,8],0x1,0x0,113⟩,
  ⟨[17,17,9],0x1,0x0,114⟩,
  ⟨[17,17,10],0x1,0x0,115⟩,
  ⟨[17,17,11],0x1,0x0,116⟩,
  ⟨[17,17,12],0x1,0x0,117⟩,
  ⟨[17,17,13],0x1,0x0,118⟩,
  ⟨[17,17,14],0x1,0x0,119⟩,
  ⟨[17,17,15],0x1,0x0,120⟩,
  ⟨[17,17,16],0x1,0x0,121⟩,
  ⟨[17,17,17],0x1,0x0,122⟩,
  ⟨[18,9,8],0x1,0x0,35⟩,
  ⟨[18,9,9],0x1,0x0,36⟩,
  ⟨[18,10,7],0x1,0x0,37⟩]
def gateData42 : Array RowGate := #[
  ⟨[18,10,8],0x1,0x0,38⟩,
  ⟨[18,10,9],0x1,0x0,39⟩,
  ⟨[18,10,10],0x1,0x0,40⟩,
  ⟨[18,11,7],0x1,0x0,45⟩,
  ⟨[18,11,8],0x1,0x0,46⟩,
  ⟨[18,11,9],0x1,0x0,47⟩,
  ⟨[18,11,10],0x1,0x0,48⟩,
  ⟨[18,11,11],0x1,0x0,49⟩,
  ⟨[18,12,6],0x1,0x0,52⟩,
  ⟨[18,12,7],0x1,0x0,53⟩,
  ⟨[18,12,8],0x1,0x0,54⟩,
  ⟨[18,12,9],0x1,0x0,55⟩,
  ⟨[18,12,10],0x1,0x0,56⟩,
  ⟨[18,12,11],0x1,0x0,57⟩,
  ⟨[18,12,12],0x1,0x0,58⟩,
  ⟨[18,13,6],0x1,0x0,62⟩]
def gateData43 : Array RowGate := #[
  ⟨[18,13,7],0x1,0x0,63⟩,
  ⟨[18,13,8],0x1,0x0,64⟩,
  ⟨[18,13,9],0x1,0x0,65⟩,
  ⟨[18,13,10],0x1,0x0,66⟩,
  ⟨[18,13,11],0x1,0x0,67⟩,
  ⟨[18,13,12],0x1,0x0,68⟩,
  ⟨[18,13,13],0x1,0x0,69⟩,
  ⟨[18,14,5],0x1,0x0,73⟩,
  ⟨[18,14,6],0x1,0x0,74⟩,
  ⟨[18,14,7],0x1,0x0,75⟩,
  ⟨[18,14,8],0x1,0x0,76⟩,
  ⟨[18,14,9],0x1,0x0,77⟩,
  ⟨[18,14,10],0x1,0x0,78⟩,
  ⟨[18,14,11],0x1,0x0,79⟩,
  ⟨[18,14,12],0x1,0x0,80⟩,
  ⟨[18,14,13],0x1,0x0,81⟩]
def gateData44 : Array RowGate := #[
  ⟨[18,14,14],0x1,0x0,82⟩,
  ⟨[18,15,5],0x1,0x0,85⟩,
  ⟨[18,15,6],0x1,0x0,86⟩,
  ⟨[18,15,7],0x1,0x0,87⟩,
  ⟨[18,15,8],0x1,0x0,88⟩,
  ⟨[18,15,9],0x1,0x0,89⟩,
  ⟨[18,15,10],0x1,0x0,90⟩,
  ⟨[18,15,11],0x1,0x0,91⟩,
  ⟨[18,15,12],0x1,0x0,92⟩,
  ⟨[18,15,13],0x1,0x0,93⟩,
  ⟨[18,15,14],0x1,0x0,94⟩,
  ⟨[18,15,15],0x1,0x0,95⟩,
  ⟨[18,16,5],0x1,0x0,97⟩,
  ⟨[18,16,6],0x1,0x0,98⟩,
  ⟨[18,16,7],0x1,0x0,99⟩,
  ⟨[18,16,8],0x1,0x0,100⟩]
def gateData45 : Array RowGate := #[
  ⟨[18,16,9],0x1,0x0,101⟩,
  ⟨[18,16,10],0x1,0x0,102⟩,
  ⟨[18,16,11],0x1,0x0,103⟩,
  ⟨[18,16,12],0x1,0x0,104⟩,
  ⟨[18,16,13],0x1,0x0,105⟩,
  ⟨[18,16,14],0x1,0x0,106⟩,
  ⟨[18,16,15],0x1,0x0,107⟩,
  ⟨[18,16,16],0x1,0x0,108⟩,
  ⟨[18,17,5],0x1,0x0,110⟩,
  ⟨[18,17,6],0x1,0x0,111⟩,
  ⟨[18,17,7],0x1,0x0,112⟩,
  ⟨[18,17,8],0x1,0x0,113⟩,
  ⟨[18,17,9],0x1,0x0,114⟩,
  ⟨[18,17,10],0x1,0x0,115⟩,
  ⟨[18,17,11],0x1,0x0,116⟩,
  ⟨[18,17,12],0x1,0x0,117⟩]
def gateData46 : Array RowGate := #[
  ⟨[18,17,13],0x1,0x0,118⟩,
  ⟨[18,17,14],0x1,0x0,119⟩,
  ⟨[18,17,15],0x1,0x0,120⟩,
  ⟨[18,17,16],0x1,0x0,121⟩,
  ⟨[18,18,4],0x1,0x0,123⟩,
  ⟨[18,18,5],0x1,0x0,124⟩,
  ⟨[18,18,6],0x1,0x0,125⟩,
  ⟨[18,18,7],0x1,0x0,126⟩,
  ⟨[18,18,8],0x1,0x0,127⟩,
  ⟨[18,18,9],0x1,0x0,128⟩,
  ⟨[18,18,10],0x1,0x0,129⟩,
  ⟨[18,18,11],0x1,0x0,130⟩,
  ⟨[18,18,12],0x1,0x0,131⟩,
  ⟨[18,18,13],0x1,0x0,132⟩,
  ⟨[18,18,14],0x1,0x0,133⟩,
  ⟨[18,18,15],0x1,0x0,134⟩]
def gateData47 : Array RowGate := #[
  ⟨[19,9,8],0x1,0x0,35⟩,
  ⟨[19,9,9],0x1,0x0,36⟩,
  ⟨[19,10,7],0x1,0x0,37⟩,
  ⟨[19,10,8],0x1,0x0,38⟩,
  ⟨[19,10,9],0x1,0x0,39⟩,
  ⟨[19,10,10],0x1,0x0,40⟩,
  ⟨[19,11,7],0x1,0x0,45⟩,
  ⟨[19,11,8],0x1,0x0,46⟩,
  ⟨[19,11,9],0x1,0x0,47⟩,
  ⟨[19,11,10],0x1,0x0,48⟩,
  ⟨[19,11,11],0x1,0x0,49⟩,
  ⟨[19,12,6],0x1,0x0,52⟩,
  ⟨[19,12,7],0x1,0x0,53⟩,
  ⟨[19,12,8],0x1,0x0,54⟩,
  ⟨[19,12,9],0x1,0x0,55⟩,
  ⟨[19,12,10],0x1,0x0,56⟩]
def gateData48 : Array RowGate := #[
  ⟨[19,12,11],0x1,0x0,57⟩,
  ⟨[19,12,12],0x1,0x0,58⟩,
  ⟨[19,13,6],0x1,0x0,62⟩,
  ⟨[19,13,7],0x1,0x0,63⟩,
  ⟨[19,13,8],0x1,0x0,64⟩,
  ⟨[19,13,9],0x1,0x0,65⟩,
  ⟨[19,13,10],0x1,0x0,66⟩,
  ⟨[19,13,11],0x1,0x0,67⟩,
  ⟨[19,13,12],0x1,0x0,68⟩,
  ⟨[19,13,13],0x1,0x0,69⟩,
  ⟨[19,14,5],0x1,0x0,73⟩,
  ⟨[19,14,6],0x1,0x0,74⟩,
  ⟨[19,14,7],0x1,0x0,75⟩,
  ⟨[19,14,8],0x1,0x0,76⟩,
  ⟨[19,14,9],0x1,0x0,77⟩,
  ⟨[19,14,10],0x1,0x0,78⟩]
def gateData49 : Array RowGate := #[
  ⟨[19,14,11],0x1,0x0,79⟩,
  ⟨[19,14,12],0x1,0x0,80⟩,
  ⟨[19,14,13],0x1,0x0,81⟩,
  ⟨[19,14,14],0x1,0x0,82⟩,
  ⟨[19,15,5],0x1,0x0,85⟩,
  ⟨[19,15,6],0x1,0x0,86⟩,
  ⟨[19,15,7],0x1,0x0,87⟩,
  ⟨[19,15,8],0x1,0x0,88⟩,
  ⟨[19,15,9],0x1,0x0,89⟩,
  ⟨[19,15,10],0x1,0x0,90⟩,
  ⟨[19,15,11],0x1,0x0,91⟩,
  ⟨[19,15,12],0x1,0x0,92⟩,
  ⟨[19,15,13],0x1,0x0,93⟩,
  ⟨[19,15,14],0x1,0x0,94⟩,
  ⟨[19,15,15],0x1,0x0,95⟩,
  ⟨[19,16,5],0x1,0x0,97⟩]
def gateData50 : Array RowGate := #[
  ⟨[19,16,6],0x1,0x0,98⟩,
  ⟨[19,16,7],0x1,0x0,99⟩,
  ⟨[19,16,8],0x1,0x0,100⟩,
  ⟨[19,16,9],0x1,0x0,101⟩,
  ⟨[19,16,10],0x1,0x0,102⟩,
  ⟨[19,16,11],0x1,0x0,103⟩,
  ⟨[19,16,12],0x1,0x0,104⟩,
  ⟨[19,16,13],0x1,0x0,105⟩,
  ⟨[19,16,14],0x1,0x0,106⟩,
  ⟨[19,16,15],0x1,0x0,107⟩,
  ⟨[19,17,5],0x1,0x0,110⟩,
  ⟨[19,17,6],0x1,0x0,111⟩,
  ⟨[19,17,7],0x1,0x0,112⟩,
  ⟨[19,17,8],0x1,0x0,113⟩,
  ⟨[19,17,9],0x1,0x0,114⟩,
  ⟨[19,17,10],0x1,0x0,115⟩]
def gateData51 : Array RowGate := #[
  ⟨[19,17,11],0x1,0x0,116⟩,
  ⟨[19,17,12],0x1,0x0,117⟩,
  ⟨[19,17,13],0x1,0x0,118⟩,
  ⟨[19,17,14],0x1,0x0,119⟩,
  ⟨[19,18,4],0x1,0x0,123⟩,
  ⟨[19,18,5],0x1,0x0,124⟩,
  ⟨[19,18,6],0x1,0x0,125⟩,
  ⟨[19,18,7],0x1,0x0,126⟩,
  ⟨[19,18,8],0x1,0x0,127⟩,
  ⟨[19,18,9],0x1,0x0,128⟩,
  ⟨[19,18,10],0x1,0x0,129⟩,
  ⟨[19,18,11],0x1,0x0,130⟩,
  ⟨[19,18,12],0x1,0x0,131⟩,
  ⟨[19,18,13],0x1,0x0,132⟩,
  ⟨[19,19,4],0x1,0x0,138⟩,
  ⟨[19,19,5],0x1,0x0,139⟩]
def gateData52 : Array RowGate := #[
  ⟨[19,19,6],0x1,0x0,140⟩,
  ⟨[19,19,7],0x1,0x0,141⟩,
  ⟨[19,19,8],0x1,0x0,142⟩,
  ⟨[19,19,9],0x1,0x0,143⟩,
  ⟨[19,19,10],0x1,0x0,144⟩,
  ⟨[19,19,11],0x1,0x0,145⟩,
  ⟨[19,19,12],0x1,0x0,146⟩,
  ⟨[20,9,8],0x1,0x0,35⟩,
  ⟨[20,9,9],0x1,0x0,36⟩,
  ⟨[20,10,7],0x1,0x0,37⟩,
  ⟨[20,10,8],0x1,0x0,38⟩,
  ⟨[20,10,9],0x1,0x0,39⟩,
  ⟨[20,10,10],0x1,0x0,40⟩,
  ⟨[20,11,7],0x1,0x0,45⟩,
  ⟨[20,11,8],0x1,0x0,46⟩,
  ⟨[20,11,9],0x1,0x0,47⟩]
def gateData53 : Array RowGate := #[
  ⟨[20,11,10],0x1,0x0,48⟩,
  ⟨[20,11,11],0x1,0x0,49⟩,
  ⟨[20,12,6],0x1,0x0,52⟩,
  ⟨[20,12,7],0x1,0x0,53⟩,
  ⟨[20,12,8],0x1,0x0,54⟩,
  ⟨[20,12,9],0x1,0x0,55⟩,
  ⟨[20,12,10],0x1,0x0,56⟩,
  ⟨[20,12,11],0x1,0x0,57⟩,
  ⟨[20,12,12],0x1,0x0,58⟩,
  ⟨[20,13,6],0x1,0x0,62⟩,
  ⟨[20,13,7],0x1,0x0,63⟩,
  ⟨[20,13,8],0x1,0x0,64⟩,
  ⟨[20,13,9],0x1,0x0,65⟩,
  ⟨[20,13,10],0x1,0x0,66⟩,
  ⟨[20,13,11],0x1,0x0,67⟩,
  ⟨[20,13,12],0x1,0x0,68⟩]
def gateData54 : Array RowGate := #[
  ⟨[20,13,13],0x1,0x0,69⟩,
  ⟨[20,14,5],0x1,0x0,73⟩,
  ⟨[20,14,6],0x1,0x0,74⟩,
  ⟨[20,14,7],0x1,0x0,75⟩,
  ⟨[20,14,8],0x1,0x0,76⟩,
  ⟨[20,14,9],0x1,0x0,77⟩,
  ⟨[20,14,10],0x1,0x0,78⟩,
  ⟨[20,14,11],0x1,0x0,79⟩,
  ⟨[20,14,12],0x1,0x0,80⟩,
  ⟨[20,14,13],0x1,0x0,81⟩,
  ⟨[20,14,14],0x1,0x0,82⟩,
  ⟨[20,15,5],0x1,0x0,85⟩,
  ⟨[20,15,6],0x1,0x0,86⟩,
  ⟨[20,15,7],0x1,0x0,87⟩,
  ⟨[20,15,8],0x1,0x0,88⟩,
  ⟨[20,15,9],0x1,0x0,89⟩]
def gateData55 : Array RowGate := #[
  ⟨[20,15,10],0x1,0x0,90⟩,
  ⟨[20,15,11],0x1,0x0,91⟩,
  ⟨[20,15,12],0x1,0x0,92⟩,
  ⟨[20,15,13],0x1,0x0,93⟩,
  ⟨[20,15,14],0x1,0x0,94⟩,
  ⟨[20,16,5],0x1,0x0,97⟩,
  ⟨[20,16,6],0x1,0x0,98⟩,
  ⟨[20,16,7],0x1,0x0,99⟩,
  ⟨[20,16,8],0x1,0x0,100⟩,
  ⟨[20,16,9],0x1,0x0,101⟩,
  ⟨[20,16,10],0x1,0x0,102⟩,
  ⟨[20,16,11],0x1,0x0,103⟩,
  ⟨[20,16,12],0x1,0x0,104⟩,
  ⟨[20,16,13],0x1,0x0,105⟩,
  ⟨[20,17,5],0x1,0x0,110⟩,
  ⟨[20,17,6],0x1,0x0,111⟩]
def gateData56 : Array RowGate := #[
  ⟨[20,17,7],0x1,0x0,112⟩,
  ⟨[20,17,8],0x1,0x0,113⟩,
  ⟨[20,17,9],0x1,0x0,114⟩,
  ⟨[20,17,10],0x1,0x0,115⟩,
  ⟨[20,17,11],0x1,0x0,116⟩,
  ⟨[20,17,12],0x1,0x0,117⟩,
  ⟨[20,18,4],0x1,0x0,123⟩,
  ⟨[20,18,5],0x1,0x0,124⟩,
  ⟨[20,18,6],0x1,0x0,125⟩,
  ⟨[20,18,7],0x1,0x0,126⟩,
  ⟨[20,18,8],0x1,0x0,127⟩,
  ⟨[20,18,9],0x1,0x0,128⟩,
  ⟨[20,18,10],0x1,0x0,129⟩,
  ⟨[20,18,11],0x1,0x0,130⟩,
  ⟨[20,19,4],0x1,0x0,138⟩,
  ⟨[20,19,5],0x1,0x0,139⟩]
def gateData57 : Array RowGate := #[
  ⟨[20,19,6],0x1,0x0,140⟩,
  ⟨[20,19,7],0x1,0x0,141⟩,
  ⟨[20,19,8],0x1,0x0,142⟩,
  ⟨[20,19,9],0x1,0x0,143⟩,
  ⟨[20,19,10],0x1,0x0,144⟩,
  ⟨[20,20,4],0x1,0x0,154⟩,
  ⟨[20,20,5],0x1,0x0,155⟩,
  ⟨[20,20,6],0x1,0x0,156⟩,
  ⟨[20,20,7],0x1,0x0,157⟩,
  ⟨[20,20,8],0x1,0x0,158⟩,
  ⟨[20,20,9],0x1,0x0,159⟩,
  ⟨[21,9,8],0x1,0x0,35⟩,
  ⟨[21,9,9],0x1,0x0,36⟩,
  ⟨[21,10,7],0x1,0x0,37⟩,
  ⟨[21,10,8],0x1,0x0,38⟩,
  ⟨[21,10,9],0x1,0x0,39⟩]
def gateData58 : Array RowGate := #[
  ⟨[21,10,10],0x1,0x0,40⟩,
  ⟨[21,11,7],0x1,0x0,45⟩,
  ⟨[21,11,8],0x1,0x0,46⟩,
  ⟨[21,11,9],0x1,0x0,47⟩,
  ⟨[21,11,10],0x1,0x0,48⟩,
  ⟨[21,11,11],0x1,0x0,49⟩,
  ⟨[21,12,6],0x1,0x0,52⟩,
  ⟨[21,12,7],0x1,0x0,53⟩,
  ⟨[21,12,8],0x1,0x0,54⟩,
  ⟨[21,12,9],0x1,0x0,55⟩,
  ⟨[21,12,10],0x1,0x0,56⟩,
  ⟨[21,12,11],0x1,0x0,57⟩,
  ⟨[21,12,12],0x1,0x0,58⟩,
  ⟨[21,13,6],0x1,0x0,62⟩,
  ⟨[21,13,7],0x1,0x0,63⟩,
  ⟨[21,13,8],0x1,0x0,64⟩]
def gateData59 : Array RowGate := #[
  ⟨[21,13,9],0x1,0x0,65⟩,
  ⟨[21,13,10],0x1,0x0,66⟩,
  ⟨[21,13,11],0x1,0x0,67⟩,
  ⟨[21,13,12],0x1,0x0,68⟩,
  ⟨[21,13,13],0x1,0x0,69⟩,
  ⟨[21,14,5],0x1,0x0,73⟩,
  ⟨[21,14,6],0x1,0x0,74⟩,
  ⟨[21,14,7],0x1,0x0,75⟩,
  ⟨[21,14,8],0x1,0x0,76⟩,
  ⟨[21,14,9],0x1,0x0,77⟩,
  ⟨[21,14,10],0x1,0x0,78⟩,
  ⟨[21,14,11],0x1,0x0,79⟩,
  ⟨[21,14,12],0x1,0x0,80⟩,
  ⟨[21,14,13],0x1,0x0,81⟩,
  ⟨[21,15,5],0x1,0x0,85⟩,
  ⟨[21,15,6],0x1,0x0,86⟩]
def gateData60 : Array RowGate := #[
  ⟨[21,15,7],0x1,0x0,87⟩,
  ⟨[21,15,8],0x1,0x0,88⟩,
  ⟨[21,15,9],0x1,0x0,89⟩,
  ⟨[21,15,10],0x1,0x0,90⟩,
  ⟨[21,15,11],0x1,0x0,91⟩,
  ⟨[21,15,12],0x1,0x0,92⟩,
  ⟨[21,16,5],0x1,0x0,97⟩,
  ⟨[21,16,6],0x1,0x0,98⟩,
  ⟨[21,16,7],0x1,0x0,99⟩,
  ⟨[21,16,8],0x1,0x0,100⟩,
  ⟨[21,16,9],0x1,0x0,101⟩,
  ⟨[21,16,10],0x1,0x0,102⟩,
  ⟨[21,16,11],0x1,0x0,103⟩,
  ⟨[21,17,5],0x1,0x0,110⟩,
  ⟨[21,17,6],0x1,0x0,111⟩,
  ⟨[21,17,7],0x1,0x0,112⟩]
def gateData61 : Array RowGate := #[
  ⟨[21,17,8],0x1,0x0,113⟩,
  ⟨[21,17,9],0x1,0x0,114⟩,
  ⟨[21,17,10],0x1,0x0,115⟩,
  ⟨[21,18,4],0x1,0x0,123⟩,
  ⟨[21,18,5],0x1,0x0,124⟩,
  ⟨[21,18,6],0x1,0x0,125⟩,
  ⟨[21,18,7],0x1,0x0,126⟩,
  ⟨[21,18,8],0x1,0x0,127⟩,
  ⟨[21,18,9],0x1,0x0,128⟩,
  ⟨[21,19,4],0x1,0x0,138⟩,
  ⟨[21,19,5],0x1,0x0,139⟩,
  ⟨[21,19,6],0x1,0x0,140⟩,
  ⟨[21,19,7],0x1,0x0,141⟩,
  ⟨[21,19,8],0x1,0x0,142⟩,
  ⟨[21,20,4],0x1,0x0,154⟩,
  ⟨[21,20,5],0x1,0x0,155⟩]
def gateData62 : Array RowGate := #[
  ⟨[21,20,6],0x1,0x0,156⟩,
  ⟨[21,20,7],0x1,0x0,157⟩,
  ⟨[21,21,4],0x1,0x0,171⟩,
  ⟨[21,21,5],0x1,0x0,172⟩,
  ⟨[21,21,6],0x1,0x0,173⟩,
  ⟨[22,9,8],0x1,0x0,35⟩,
  ⟨[22,9,9],0x1,0x0,36⟩,
  ⟨[22,10,7],0x1,0x0,37⟩,
  ⟨[22,10,8],0x1,0x0,38⟩,
  ⟨[22,10,9],0x1,0x0,39⟩,
  ⟨[22,10,10],0x1,0x0,40⟩,
  ⟨[22,11,7],0x1,0x0,45⟩,
  ⟨[22,11,8],0x1,0x0,46⟩,
  ⟨[22,11,9],0x1,0x0,47⟩,
  ⟨[22,11,10],0x1,0x0,48⟩,
  ⟨[22,11,11],0x1,0x0,49⟩]
def gateData63 : Array RowGate := #[
  ⟨[22,12,6],0x1,0x0,52⟩,
  ⟨[22,12,7],0x1,0x0,53⟩,
  ⟨[22,12,8],0x1,0x0,54⟩,
  ⟨[22,12,9],0x1,0x0,55⟩,
  ⟨[22,12,10],0x1,0x0,56⟩,
  ⟨[22,12,11],0x1,0x0,57⟩,
  ⟨[22,12,12],0x1,0x0,58⟩,
  ⟨[22,13,6],0x1,0x0,62⟩,
  ⟨[22,13,7],0x1,0x0,63⟩,
  ⟨[22,13,8],0x1,0x0,64⟩,
  ⟨[22,13,9],0x1,0x0,65⟩,
  ⟨[22,13,10],0x1,0x0,66⟩,
  ⟨[22,13,11],0x1,0x0,67⟩,
  ⟨[22,13,12],0x1,0x0,68⟩,
  ⟨[22,14,5],0x1,0x0,73⟩,
  ⟨[22,14,6],0x1,0x0,74⟩]
def gateData64 : Array RowGate := #[
  ⟨[22,14,7],0x1,0x0,75⟩,
  ⟨[22,14,8],0x1,0x0,76⟩,
  ⟨[22,14,9],0x1,0x0,77⟩,
  ⟨[22,14,10],0x1,0x0,78⟩,
  ⟨[22,14,11],0x1,0x0,79⟩,
  ⟨[22,15,5],0x1,0x0,85⟩,
  ⟨[22,15,6],0x1,0x0,86⟩,
  ⟨[22,15,7],0x1,0x0,87⟩,
  ⟨[22,15,8],0x1,0x0,88⟩,
  ⟨[22,15,9],0x1,0x0,89⟩,
  ⟨[22,15,10],0x1,0x0,90⟩,
  ⟨[22,16,5],0x1,0x0,97⟩,
  ⟨[22,16,6],0x1,0x0,98⟩,
  ⟨[22,16,7],0x1,0x0,99⟩,
  ⟨[22,16,8],0x1,0x0,100⟩,
  ⟨[22,16,9],0x1,0x0,101⟩]
def gateData65 : Array RowGate := #[
  ⟨[22,17,5],0x1,0x0,110⟩,
  ⟨[22,17,6],0x1,0x0,111⟩,
  ⟨[22,17,7],0x1,0x0,112⟩,
  ⟨[22,17,8],0x1,0x0,113⟩,
  ⟨[22,18,4],0x1,0x0,123⟩,
  ⟨[22,18,5],0x1,0x0,124⟩,
  ⟨[22,18,6],0x1,0x0,125⟩,
  ⟨[22,18,7],0x1,0x0,126⟩,
  ⟨[22,19,4],0x1,0x0,138⟩,
  ⟨[22,19,5],0x1,0x0,139⟩,
  ⟨[22,19,6],0x1,0x0,140⟩,
  ⟨[22,20,4],0x1,0x0,154⟩,
  ⟨[22,20,5],0x1,0x0,155⟩,
  ⟨[22,21,4],0x1,0x0,171⟩,
  ⟨[23,9,8],0x1,0x0,35⟩,
  ⟨[23,9,9],0x1,0x0,36⟩]
def gateData66 : Array RowGate := #[
  ⟨[23,10,7],0x1,0x0,37⟩,
  ⟨[23,10,8],0x1,0x0,38⟩,
  ⟨[23,10,9],0x1,0x0,39⟩,
  ⟨[23,10,10],0x1,0x0,40⟩,
  ⟨[23,11,7],0x1,0x0,45⟩,
  ⟨[23,11,8],0x1,0x0,46⟩,
  ⟨[23,11,9],0x1,0x0,47⟩,
  ⟨[23,11,10],0x1,0x0,48⟩,
  ⟨[23,11,11],0x1,0x0,49⟩,
  ⟨[23,12,6],0x1,0x0,52⟩,
  ⟨[23,12,7],0x1,0x0,53⟩,
  ⟨[23,12,8],0x1,0x0,54⟩,
  ⟨[23,12,9],0x1,0x0,55⟩,
  ⟨[23,12,10],0x1,0x0,56⟩,
  ⟨[23,12,11],0x1,0x0,57⟩,
  ⟨[23,13,6],0x1,0x0,62⟩]
def gateData67 : Array RowGate := #[
  ⟨[23,13,7],0x1,0x0,63⟩,
  ⟨[23,13,8],0x1,0x0,64⟩,
  ⟨[23,13,9],0x1,0x0,65⟩,
  ⟨[23,13,10],0x1,0x0,66⟩,
  ⟨[23,14,5],0x1,0x0,73⟩,
  ⟨[23,14,6],0x1,0x0,74⟩,
  ⟨[23,14,7],0x1,0x0,75⟩,
  ⟨[23,14,8],0x1,0x0,76⟩,
  ⟨[23,14,9],0x1,0x0,77⟩,
  ⟨[23,15,5],0x1,0x0,85⟩,
  ⟨[23,15,6],0x1,0x0,86⟩,
  ⟨[23,15,7],0x1,0x0,87⟩,
  ⟨[23,15,8],0x1,0x0,88⟩,
  ⟨[23,16,5],0x1,0x0,97⟩,
  ⟨[23,16,6],0x1,0x0,98⟩,
  ⟨[23,16,7],0x1,0x0,99⟩]
def gateData68 : Array RowGate := #[
  ⟨[23,17,5],0x1,0x0,110⟩,
  ⟨[23,17,6],0x1,0x0,111⟩,
  ⟨[23,18,4],0x1,0x0,123⟩,
  ⟨[23,18,5],0x1,0x0,124⟩,
  ⟨[23,19,4],0x1,0x0,138⟩,
  ⟨[23,23,23],0x1,0x0,228⟩,
  ⟨[24,9,8],0x1,0x0,35⟩,
  ⟨[24,9,9],0x1,0x0,36⟩,
  ⟨[24,10,7],0x1,0x0,37⟩,
  ⟨[24,10,8],0x1,0x0,38⟩,
  ⟨[24,10,9],0x1,0x0,39⟩,
  ⟨[24,10,10],0x1,0x0,40⟩,
  ⟨[24,11,7],0x1,0x0,45⟩,
  ⟨[24,11,8],0x1,0x0,46⟩,
  ⟨[24,11,9],0x1,0x0,47⟩,
  ⟨[24,11,10],0x1,0x0,48⟩]
def gateData69 : Array RowGate := #[
  ⟨[24,12,6],0x1,0x0,52⟩,
  ⟨[24,12,7],0x1,0x0,53⟩,
  ⟨[24,12,8],0x1,0x0,54⟩,
  ⟨[24,12,9],0x1,0x0,55⟩,
  ⟨[24,13,6],0x1,0x0,62⟩,
  ⟨[24,13,7],0x1,0x0,63⟩,
  ⟨[24,13,8],0x1,0x0,64⟩,
  ⟨[24,14,5],0x1,0x0,73⟩,
  ⟨[24,14,6],0x1,0x0,74⟩,
  ⟨[24,14,7],0x1,0x0,75⟩,
  ⟨[24,15,5],0x1,0x0,85⟩,
  ⟨[24,15,6],0x1,0x0,86⟩,
  ⟨[24,16,5],0x1,0x0,97⟩,
  ⟨[24,23,22],0x1,0x0,227⟩,
  ⟨[24,24,21],0x1,0x0,247⟩,
  ⟨[25,9,8],0x1,0x0,35⟩]
def gateData70 : Array RowGate := #[
  ⟨[25,9,9],0x1,0x0,36⟩,
  ⟨[25,10,7],0x1,0x0,37⟩,
  ⟨[25,10,8],0x1,0x0,38⟩,
  ⟨[25,10,9],0x1,0x0,39⟩,
  ⟨[25,11,7],0x1,0x0,45⟩,
  ⟨[25,11,8],0x1,0x0,46⟩,
  ⟨[25,12,6],0x1,0x0,52⟩,
  ⟨[25,12,7],0x1,0x0,53⟩,
  ⟨[25,13,6],0x1,0x0,62⟩,
  ⟨[25,14,5],0x1,0x0,73⟩,
  ⟨[25,22,22],0x1,0x0,207⟩,
  ⟨[25,23,21],0x1,0x0,226⟩,
  ⟨[25,24,20],0x1,0x0,246⟩,
  ⟨[25,25,19],0x1,0x0,264⟩,
  ⟨[26,9,8],0x1,0x0,35⟩,
  ⟨[26,10,7],0x1,0x0,37⟩]
def gateData71 : Array RowGate := #[
  ⟨[26,22,21],0x1,0x0,206⟩,
  ⟨[26,23,20],0x1,0x0,225⟩,
  ⟨[26,24,19],0x1,0x0,245⟩,
  ⟨[26,25,18],0x1,0x0,263⟩,
  ⟨[26,26,17],0x1,0x0,279⟩,
  ⟨[27,21,21],0x1,0x0,188⟩,
  ⟨[27,22,20],0x1,0x0,205⟩,
  ⟨[27,23,19],0x1,0x0,224⟩,
  ⟨[27,24,18],0x1,0x0,244⟩,
  ⟨[27,25,17],0x1,0x0,262⟩,
  ⟨[27,26,16],0x1,0x0,278⟩,
  ⟨[27,27,15],0x1,0x0,292⟩,
  ⟨[28,21,20],0x1,0x0,187⟩,
  ⟨[28,22,19],0x1,0x0,204⟩,
  ⟨[28,23,18],0x1,0x0,223⟩,
  ⟨[28,24,17],0x1,0x0,243⟩]
def gateData72 : Array RowGate := #[
  ⟨[28,25,16],0x1,0x0,261⟩,
  ⟨[28,26,15],0x1,0x0,277⟩,
  ⟨[28,27,14],0x1,0x0,291⟩,
  ⟨[28,28,13],0x1,0x0,303⟩,
  ⟨[29,20,20],0x1,0x0,170⟩,
  ⟨[29,21,19],0x1,0x0,186⟩,
  ⟨[29,22,18],0x1,0x0,203⟩,
  ⟨[29,23,17],0x1,0x0,222⟩,
  ⟨[29,24,16],0x1,0x0,242⟩,
  ⟨[29,25,15],0x1,0x0,260⟩,
  ⟨[29,26,14],0x1,0x0,276⟩,
  ⟨[29,27,13],0x1,0x0,290⟩,
  ⟨[29,28,12],0x1,0x0,302⟩,
  ⟨[29,29,11],0x1,0x0,312⟩,
  ⟨[30,20,19],0x1,0x0,169⟩,
  ⟨[30,21,18],0x1,0x0,185⟩]
def gateData73 : Array RowGate := #[
  ⟨[30,22,17],0x1,0x0,202⟩,
  ⟨[30,23,16],0x1,0x0,221⟩,
  ⟨[30,24,15],0x1,0x0,241⟩,
  ⟨[30,25,14],0x1,0x0,259⟩,
  ⟨[30,26,13],0x1,0x0,275⟩,
  ⟨[30,27,12],0x1,0x0,289⟩,
  ⟨[30,28,11],0x1,0x0,301⟩,
  ⟨[30,29,10],0x1,0x0,311⟩,
  ⟨[30,30,9],0x1,0x0,319⟩,
  ⟨[31,19,19],0x1,0x0,153⟩,
  ⟨[31,20,18],0x1,0x0,168⟩,
  ⟨[31,21,17],0x1,0x0,184⟩,
  ⟨[31,22,16],0x1,0x0,201⟩,
  ⟨[31,23,15],0x1,0x0,220⟩,
  ⟨[31,24,14],0x1,0x0,240⟩,
  ⟨[31,25,13],0x1,0x0,258⟩]
def gateData74 : Array RowGate := #[
  ⟨[31,26,12],0x1,0x0,274⟩,
  ⟨[31,27,11],0x1,0x0,288⟩,
  ⟨[31,28,10],0x1,0x0,300⟩,
  ⟨[31,29,9],0x1,0x0,310⟩,
  ⟨[31,30,8],0x1,0x0,318⟩,
  ⟨[31,31,7],0x1,0x0,324⟩,
  ⟨[32,19,18],0x1,0x0,152⟩,
  ⟨[32,20,17],0x1,0x0,167⟩,
  ⟨[32,21,16],0x1,0x0,183⟩,
  ⟨[32,22,15],0x1,0x0,200⟩,
  ⟨[32,23,14],0x1,0x0,219⟩,
  ⟨[32,24,13],0x1,0x0,239⟩,
  ⟨[32,25,12],0x1,0x0,257⟩,
  ⟨[32,26,11],0x1,0x0,273⟩,
  ⟨[32,27,10],0x1,0x0,287⟩,
  ⟨[32,28,9],0x1,0x0,299⟩]
def gateData75 : Array RowGate := #[
  ⟨[32,29,8],0x1,0x0,309⟩,
  ⟨[32,30,7],0x1,0x0,317⟩,
  ⟨[32,31,6],0x1,0x0,323⟩,
  ⟨[32,32,5],0x1,0x0,327⟩,
  ⟨[33,18,18],0x1,0x0,137⟩,
  ⟨[33,19,17],0x1,0x0,151⟩,
  ⟨[33,20,16],0x1,0x0,166⟩,
  ⟨[33,21,15],0x1,0x0,182⟩,
  ⟨[33,22,14],0x1,0x0,199⟩,
  ⟨[33,23,13],0x1,0x0,218⟩,
  ⟨[33,24,12],0x1,0x0,238⟩,
  ⟨[33,25,11],0x1,0x0,256⟩,
  ⟨[33,26,10],0x1,0x0,272⟩,
  ⟨[33,27,9],0x1,0x0,286⟩,
  ⟨[33,28,8],0x1,0x0,298⟩,
  ⟨[33,29,7],0x1,0x0,308⟩]
def gateData76 : Array RowGate := #[
  ⟨[33,30,6],0x1,0x0,316⟩,
  ⟨[33,31,5],0x1,0x0,322⟩,
  ⟨[33,32,4],0x1,0x0,326⟩,
  ⟨[33,33,3],0x1,0x0,328⟩,
  ⟨[34,18,17],0x1,0x0,136⟩,
  ⟨[34,19,16],0x1,0x0,150⟩,
  ⟨[34,20,15],0x1,0x0,165⟩,
  ⟨[34,21,14],0x1,0x0,181⟩,
  ⟨[34,22,13],0x1,0x0,198⟩,
  ⟨[34,23,12],0x1,0x0,217⟩,
  ⟨[34,24,11],0x1,0x0,237⟩,
  ⟨[34,25,10],0x1,0x0,255⟩,
  ⟨[34,26,9],0x1,0x0,271⟩,
  ⟨[34,27,8],0x1,0x0,285⟩,
  ⟨[34,28,7],0x1,0x0,297⟩,
  ⟨[34,29,6],0x1,0x0,307⟩]
def gateData77 : Array RowGate := #[
  ⟨[34,30,5],0x1,0x0,315⟩,
  ⟨[34,31,4],0x1,0x0,321⟩,
  ⟨[34,32,3],0x1,0x0,325⟩,
  ⟨[35,17,17],0x1,0x0,122⟩,
  ⟨[35,18,16],0x1,0x0,135⟩,
  ⟨[35,19,15],0x1,0x0,149⟩,
  ⟨[35,20,14],0x1,0x0,164⟩,
  ⟨[35,21,13],0x1,0x0,180⟩,
  ⟨[35,22,12],0x1,0x0,197⟩,
  ⟨[35,23,11],0x1,0x0,216⟩,
  ⟨[35,24,10],0x1,0x0,236⟩,
  ⟨[35,25,9],0x1,0x0,254⟩,
  ⟨[35,26,8],0x1,0x0,270⟩,
  ⟨[35,27,7],0x1,0x0,284⟩,
  ⟨[35,28,6],0x1,0x0,296⟩,
  ⟨[35,29,5],0x1,0x0,306⟩]
def gateData78 : Array RowGate := #[
  ⟨[35,30,4],0x1,0x0,314⟩,
  ⟨[35,31,3],0x1,0x0,320⟩,
  ⟨[36,17,16],0x1,0x0,121⟩,
  ⟨[36,18,15],0x1,0x0,134⟩,
  ⟨[36,19,14],0x1,0x0,148⟩,
  ⟨[36,20,13],0x1,0x0,163⟩,
  ⟨[36,21,12],0x1,0x0,179⟩,
  ⟨[36,22,11],0x1,0x0,196⟩,
  ⟨[36,23,10],0x1,0x0,215⟩,
  ⟨[36,24,9],0x1,0x0,235⟩,
  ⟨[36,25,8],0x1,0x0,253⟩,
  ⟨[36,26,7],0x1,0x0,269⟩,
  ⟨[36,27,6],0x1,0x0,283⟩,
  ⟨[36,28,5],0x1,0x0,295⟩,
  ⟨[36,29,4],0x1,0x0,305⟩,
  ⟨[36,30,3],0x1,0x0,313⟩]
def gateData79 : Array RowGate := #[
  ⟨[37,16,16],0x1,0x0,108⟩,
  ⟨[37,17,15],0x1,0x0,120⟩,
  ⟨[37,18,14],0x1,0x0,133⟩,
  ⟨[37,19,13],0x1,0x0,147⟩,
  ⟨[37,20,12],0x1,0x0,162⟩,
  ⟨[37,21,11],0x1,0x0,178⟩,
  ⟨[37,22,10],0x1,0x0,195⟩,
  ⟨[37,23,9],0x1,0x0,214⟩,
  ⟨[37,24,8],0x1,0x0,234⟩,
  ⟨[37,25,7],0x1,0x0,252⟩,
  ⟨[37,26,6],0x1,0x0,268⟩,
  ⟨[37,27,5],0x1,0x0,282⟩,
  ⟨[37,28,4],0x1,0x0,294⟩,
  ⟨[37,29,3],0x1,0x0,304⟩,
  ⟨[38,16,15],0x1,0x0,107⟩,
  ⟨[38,17,14],0x1,0x0,119⟩]
def gateData80 : Array RowGate := #[
  ⟨[38,18,13],0x1,0x0,132⟩,
  ⟨[38,19,12],0x1,0x0,146⟩,
  ⟨[38,20,11],0x1,0x0,161⟩,
  ⟨[38,21,10],0x1,0x0,177⟩,
  ⟨[38,22,9],0x1,0x0,194⟩,
  ⟨[38,23,8],0x1,0x0,213⟩,
  ⟨[38,24,7],0x1,0x0,233⟩,
  ⟨[38,25,6],0x1,0x0,251⟩,
  ⟨[38,26,5],0x1,0x0,267⟩,
  ⟨[38,27,4],0x1,0x0,281⟩,
  ⟨[38,28,3],0x1,0x0,293⟩,
  ⟨[39,15,15],0x1,0x0,95⟩,
  ⟨[39,16,14],0x1,0x0,106⟩,
  ⟨[39,17,13],0x1,0x0,118⟩,
  ⟨[39,18,12],0x1,0x0,131⟩,
  ⟨[39,19,11],0x1,0x0,145⟩]
def gateData81 : Array RowGate := #[
  ⟨[39,20,10],0x1,0x0,160⟩,
  ⟨[39,21,9],0x1,0x0,176⟩,
  ⟨[39,22,8],0x1,0x0,193⟩,
  ⟨[39,23,7],0x1,0x0,212⟩,
  ⟨[39,24,6],0x1,0x0,232⟩,
  ⟨[39,25,5],0x1,0x0,250⟩,
  ⟨[39,26,4],0x1,0x0,266⟩,
  ⟨[39,27,3],0x1,0x0,280⟩,
  ⟨[40,15,14],0x1,0x0,94⟩,
  ⟨[40,16,13],0x1,0x0,105⟩,
  ⟨[40,17,12],0x1,0x0,117⟩,
  ⟨[40,18,11],0x1,0x0,130⟩,
  ⟨[40,19,10],0x1,0x0,144⟩,
  ⟨[40,20,9],0x1,0x0,159⟩,
  ⟨[40,21,8],0x1,0x0,175⟩,
  ⟨[40,22,7],0x1,0x0,192⟩]
def gateData82 : Array RowGate := #[
  ⟨[40,23,6],0x1,0x0,211⟩,
  ⟨[40,24,5],0x1,0x0,231⟩,
  ⟨[40,25,4],0x1,0x0,249⟩,
  ⟨[40,26,3],0x1,0x0,265⟩,
  ⟨[41,14,14],0x1,0x0,82⟩,
  ⟨[41,15,13],0x1,0x0,93⟩,
  ⟨[41,16,12],0x1,0x0,104⟩,
  ⟨[41,17,11],0x1,0x0,116⟩,
  ⟨[41,18,10],0x1,0x0,129⟩,
  ⟨[41,19,9],0x1,0x0,143⟩,
  ⟨[41,20,8],0x1,0x0,158⟩,
  ⟨[41,21,7],0x1,0x0,174⟩,
  ⟨[41,22,6],0x1,0x0,191⟩,
  ⟨[41,23,5],0x1,0x0,210⟩,
  ⟨[41,24,4],0x1,0x0,230⟩,
  ⟨[41,25,3],0x1,0x0,248⟩]
def gateData83 : Array RowGate := #[
  ⟨[42,14,13],0x1,0x0,81⟩,
  ⟨[42,15,12],0x1,0x0,92⟩,
  ⟨[42,16,11],0x1,0x0,103⟩,
  ⟨[42,17,10],0x1,0x0,115⟩,
  ⟨[42,18,9],0x1,0x0,128⟩,
  ⟨[42,19,8],0x1,0x0,142⟩,
  ⟨[42,20,7],0x1,0x0,157⟩,
  ⟨[42,21,6],0x1,0x0,173⟩,
  ⟨[42,22,5],0x1,0x0,190⟩,
  ⟨[42,23,4],0x1,0x0,209⟩,
  ⟨[42,24,3],0x1,0x0,229⟩,
  ⟨[43,13,13],0x1,0x0,69⟩,
  ⟨[43,14,12],0x1,0x0,80⟩,
  ⟨[43,15,11],0x1,0x0,91⟩,
  ⟨[43,16,10],0x1,0x0,102⟩,
  ⟨[43,17,9],0x1,0x0,114⟩]
def gateData84 : Array RowGate := #[
  ⟨[43,18,8],0x1,0x0,127⟩,
  ⟨[43,19,7],0x1,0x0,141⟩,
  ⟨[43,20,6],0x1,0x0,156⟩,
  ⟨[43,21,5],0x1,0x0,172⟩,
  ⟨[43,22,4],0x1,0x0,189⟩,
  ⟨[43,23,3],0x1,0x0,208⟩,
  ⟨[44,13,12],0x1,0x0,68⟩,
  ⟨[44,14,11],0x1,0x0,79⟩,
  ⟨[44,15,10],0x1,0x0,90⟩,
  ⟨[44,16,9],0x1,0x0,101⟩,
  ⟨[44,17,8],0x1,0x0,113⟩,
  ⟨[44,18,7],0x1,0x0,126⟩,
  ⟨[44,19,6],0x1,0x0,140⟩,
  ⟨[44,20,5],0x1,0x0,155⟩,
  ⟨[44,21,4],0x1,0x0,171⟩,
  ⟨[45,12,12],0x1,0x0,58⟩]
def gateData85 : Array RowGate := #[
  ⟨[45,13,11],0x1,0x0,67⟩,
  ⟨[45,14,10],0x1,0x0,78⟩,
  ⟨[45,15,9],0x1,0x0,89⟩,
  ⟨[45,16,8],0x1,0x0,100⟩,
  ⟨[45,17,7],0x1,0x0,112⟩,
  ⟨[45,18,6],0x1,0x0,125⟩,
  ⟨[45,19,5],0x1,0x0,139⟩,
  ⟨[45,20,4],0x1,0x0,154⟩,
  ⟨[46,12,11],0x1,0x0,57⟩,
  ⟨[46,13,10],0x1,0x0,66⟩,
  ⟨[46,14,9],0x1,0x0,77⟩,
  ⟨[46,15,8],0x1,0x0,88⟩,
  ⟨[46,16,7],0x1,0x0,99⟩,
  ⟨[46,17,6],0x1,0x0,111⟩,
  ⟨[46,18,5],0x1,0x0,124⟩,
  ⟨[46,19,4],0x1,0x0,138⟩]
def gateData86 : Array RowGate := #[
  ⟨[47,11,11],0x1,0x0,49⟩,
  ⟨[47,12,10],0x1,0x0,56⟩,
  ⟨[47,13,9],0x1,0x0,65⟩,
  ⟨[47,14,8],0x1,0x0,76⟩,
  ⟨[47,15,7],0x1,0x0,87⟩,
  ⟨[47,16,6],0x1,0x0,98⟩,
  ⟨[47,17,5],0x1,0x0,110⟩,
  ⟨[47,18,4],0x1,0x0,123⟩,
  ⟨[48,11,10],0x1,0x0,48⟩,
  ⟨[48,12,9],0x1,0x0,55⟩,
  ⟨[48,13,8],0x1,0x0,64⟩,
  ⟨[48,14,7],0x1,0x0,75⟩,
  ⟨[48,15,6],0x1,0x0,86⟩,
  ⟨[48,16,5],0x1,0x0,97⟩,
  ⟨[49,10,10],0x1,0x0,40⟩,
  ⟨[49,11,9],0x1,0x0,47⟩]
def gateData87 : Array RowGate := #[
  ⟨[49,12,8],0x1,0x0,54⟩,
  ⟨[49,13,7],0x1,0x0,63⟩,
  ⟨[49,14,6],0x1,0x0,74⟩,
  ⟨[49,15,5],0x1,0x0,85⟩,
  ⟨[50,10,9],0x1,0x0,39⟩,
  ⟨[50,11,8],0x1,0x0,46⟩,
  ⟨[50,12,7],0x1,0x0,53⟩,
  ⟨[50,13,6],0x1,0x0,62⟩,
  ⟨[50,14,5],0x1,0x0,73⟩,
  ⟨[51,9,9],0x1,0x0,36⟩,
  ⟨[51,10,8],0x1,0x0,38⟩,
  ⟨[51,11,7],0x1,0x0,45⟩,
  ⟨[51,12,6],0x1,0x0,52⟩,
  ⟨[52,9,8],0x1,0x0,35⟩,
  ⟨[52,10,7],0x1,0x0,37⟩,
  ⟨[9,9,9,8],0x85,0x2311000000000000000000000000000000000202000000,362⟩]
def gateData88 : Array RowGate := #[
  ⟨[9,9,9,9],0x85,0x3511000000000000000000000000000000000302020000,363⟩,
  ⟨[9,9,10,14],0x4,0x3020000,364⟩,
  ⟨[9,9,10,15],0x4,0x3020000,365⟩,
  ⟨[9,9,11,14],0x4,0x3020000,366⟩,
  ⟨[9,9,12,12],0x4,0x3020000,367⟩,
  ⟨[9,9,12,13],0x4,0x3020000,368⟩,
  ⟨[9,9,13,11],0x4,0x3020000,369⟩,
  ⟨[9,10,10,14],0x4,0x3020000,378⟩,
  ⟨[9,10,12,12],0x4,0x3020000,379⟩,
  ⟨[9,13,10,11],0x4,0x3020000,427⟩,
  ⟨[10,9,9,8],0x45,0xf000000000000000000000000000000000202000000,362⟩,
  ⟨[10,9,9,9],0x45,0x11000000000000000000000000000000001602020000,363⟩,
  ⟨[10,10,9,8],0x4,0x2020000,370⟩,
  ⟨[10,10,9,9],0x4,0x3020000,371⟩,
  ⟨[10,10,10,7],0x4,0x3020000,372⟩,
  ⟨[10,10,10,8],0x4,0x3020000,373⟩]
def gateData89 : Array RowGate := #[
  ⟨[10,10,10,9],0x44,0x11000000000000000000000000000000000003020000,374⟩,
  ⟨[10,10,10,10],0x4,0x3020000,375⟩,
  ⟨[10,10,10,11],0x4,0x3020000,376⟩,
  ⟨[10,10,10,12],0x4,0x2020000,377⟩,
  ⟨[10,11,10,11],0x4,0x19020000,386⟩,
  ⟨[10,13,13,16],0x2,0x300,448⟩,
  ⟨[10,13,14,15],0x2,0x300,449⟩,
  ⟨[11,9,9,8],0x4,0x2000000,362⟩,
  ⟨[11,9,9,9],0x4,0x2020000,363⟩,
  ⟨[11,10,9,8],0x4,0x2020000,370⟩,
  ⟨[11,10,9,9],0x4,0x3020000,371⟩,
  ⟨[11,10,10,7],0x4,0x3020000,372⟩,
  ⟨[11,10,10,8],0x4,0x3020000,373⟩,
  ⟨[11,10,10,9],0x4,0x16020000,374⟩,
  ⟨[11,10,10,10],0x3,0x20000,375⟩,
  ⟨[11,11,9,8],0x4,0x3020000,380⟩]
def gateData90 : Array RowGate := #[
  ⟨[11,11,9,9],0x4,0x16020000,381⟩,
  ⟨[11,11,10,7],0x1,0x0,382⟩,
  ⟨[11,11,10,8],0x4,0x16020000,383⟩,
  ⟨[11,11,10,9],0x3,0x30000,384⟩,
  ⟨[11,11,10,10],0x3,0x30000,385⟩,
  ⟨[11,11,11,7],0x3,0x30000,387⟩,
  ⟨[11,11,11,8],0x3,0x30000,388⟩,
  ⟨[11,11,11,9],0x3,0x30200,389⟩,
  ⟨[11,11,11,10],0x3,0x30000,390⟩,
  ⟨[11,11,11,11],0x3,0x20000,391⟩,
  ⟨[11,11,11,19],0x2,0x200,392⟩,
  ⟨[11,11,12,18],0x2,0x200,393⟩,
  ⟨[11,11,13,16],0x2,0x200,394⟩,
  ⟨[11,11,13,17],0x2,0x200,395⟩,
  ⟨[11,11,14,15],0x2,0x200,396⟩,
  ⟨[11,11,14,16],0x2,0x300,397⟩]
def gateData91 : Array RowGate := #[
  ⟨[11,11,15,15],0x2,0x200,398⟩,
  ⟨[11,12,12,12],0x2,0x200,416⟩,
  ⟨[11,12,13,16],0x2,0x300,419⟩,
  ⟨[11,12,14,15],0x2,0x300,420⟩,
  ⟨[12,9,9,8],0x4,0x2020000,362⟩,
  ⟨[12,9,9,9],0x4,0x3020000,363⟩,
  ⟨[12,10,9,8],0x4,0x3020000,370⟩,
  ⟨[12,10,9,9],0x4,0x3030000,371⟩,
  ⟨[12,10,10,7],0x4,0x3030000,372⟩,
  ⟨[12,10,10,8],0x4,0x3030000,373⟩,
  ⟨[12,10,10,9],0x3,0x20000,374⟩,
  ⟨[12,10,10,10],0x3,0x20000,375⟩,
  ⟨[12,11,9,8],0x4,0x3030000,380⟩,
  ⟨[12,11,9,9],0x3,0x20000,381⟩,
  ⟨[12,11,10,7],0x3,0x30000,382⟩,
  ⟨[12,11,10,8],0x3,0x20000,383⟩]
def gateData92 : Array RowGate := #[
  ⟨[12,11,10,9],0x3,0x30000,384⟩,
  ⟨[12,11,10,10],0x3,0x30000,385⟩,
  ⟨[12,11,11,7],0x3,0x30000,387⟩,
  ⟨[12,11,11,8],0x3,0x30000,388⟩,
  ⟨[12,11,11,9],0x3,0x30200,389⟩,
  ⟨[12,11,11,10],0x3,0x30200,390⟩,
  ⟨[12,11,11,11],0x1,0x0,391⟩,
  ⟨[12,12,9,8],0x3,0x30000,399⟩,
  ⟨[12,12,9,9],0x3,0x30000,400⟩,
  ⟨[12,12,10,7],0x3,0x30000,401⟩,
  ⟨[12,12,10,8],0x3,0x30000,402⟩,
  ⟨[12,12,10,9],0x3,0x30200,403⟩,
  ⟨[12,12,10,10],0x3,0x30000,404⟩,
  ⟨[12,12,11,7],0x1,0x0,405⟩,
  ⟨[12,12,11,8],0x3,0x30200,406⟩,
  ⟨[12,12,11,9],0x3,0x30200,407⟩]
def gateData93 : Array RowGate := #[
  ⟨[12,12,11,10],0x3,0x30200,408⟩,
  ⟨[12,12,11,11],0x1,0x0,409⟩,
  ⟨[12,12,12,6],0x1,0x0,410⟩,
  ⟨[12,12,12,7],0x3,0x30200,411⟩,
  ⟨[12,12,12,8],0x3,0x30200,412⟩,
  ⟨[12,12,12,9],0x1,0x0,413⟩,
  ⟨[12,12,12,10],0x1,0x0,414⟩,
  ⟨[12,12,12,11],0x1,0x0,415⟩,
  ⟨[12,12,12,12],0x2,0x200,416⟩,
  ⟨[12,12,12,15],0x2,0x300,417⟩,
  ⟨[12,12,13,14],0x2,0x300,418⟩,
  ⟨[12,13,13,13],0x2,0x300,447⟩,
  ⟨[13,9,9,8],0x4,0x2020000,362⟩,
  ⟨[13,9,9,9],0x4,0x16020000,363⟩,
  ⟨[13,10,9,8],0x1,0x0,370⟩,
  ⟨[13,10,9,9],0x3,0x30000,371⟩]
def gateData94 : Array RowGate := #[
  ⟨[13,10,10,7],0x1,0x0,372⟩,
  ⟨[13,10,10,8],0x3,0x30000,373⟩,
  ⟨[13,10,10,9],0x3,0x30000,374⟩,
  ⟨[13,10,10,10],0x3,0x20000,375⟩,
  ⟨[13,11,9,8],0x3,0x30000,380⟩,
  ⟨[13,11,9,9],0x3,0x30000,381⟩,
  ⟨[13,11,10,7],0x3,0x30000,382⟩,
  ⟨[13,11,10,8],0x3,0x30000,383⟩,
  ⟨[13,11,10,9],0x3,0x30000,384⟩,
  ⟨[13,11,10,10],0x1,0x0,385⟩,
  ⟨[13,11,11,7],0x3,0x30000,387⟩,
  ⟨[13,11,11,8],0x3,0x30000,388⟩,
  ⟨[13,11,11,9],0x1,0x0,389⟩,
  ⟨[13,11,11,10],0x1,0x0,390⟩,
  ⟨[13,11,11,11],0x1,0x0,391⟩,
  ⟨[13,12,9,8],0x3,0x30000,399⟩]
def gateData95 : Array RowGate := #[
  ⟨[13,12,9,9],0x3,0x30000,400⟩,
  ⟨[13,12,10,7],0x3,0x30000,401⟩,
  ⟨[13,12,10,8],0x3,0x30000,402⟩,
  ⟨[13,12,10,9],0x1,0x0,403⟩,
  ⟨[13,12,10,10],0x1,0x0,404⟩,
  ⟨[13,12,11,7],0x1,0x0,405⟩,
  ⟨[13,12,11,8],0x1,0x0,406⟩,
  ⟨[13,12,11,9],0x1,0x0,407⟩,
  ⟨[13,12,11,10],0x1,0x0,408⟩,
  ⟨[13,12,11,11],0x1,0x0,409⟩,
  ⟨[13,12,12,6],0x1,0x0,410⟩,
  ⟨[13,12,12,7],0x1,0x0,411⟩,
  ⟨[13,12,12,8],0x1,0x0,412⟩,
  ⟨[13,12,12,9],0x1,0x0,413⟩,
  ⟨[13,12,12,10],0x1,0x0,414⟩,
  ⟨[13,12,12,11],0x1,0x0,415⟩]
def gateData96 : Array RowGate := #[
  ⟨[13,12,12,12],0x1,0x0,416⟩,
  ⟨[13,13,9,8],0x3,0x30000,421⟩,
  ⟨[13,13,9,9],0x1,0x0,422⟩,
  ⟨[13,13,10,7],0x1,0x0,423⟩,
  ⟨[13,13,10,8],0x1,0x0,424⟩,
  ⟨[13,13,10,9],0x1,0x0,425⟩,
  ⟨[13,13,10,10],0x1,0x0,426⟩,
  ⟨[13,13,11,7],0x1,0x0,428⟩,
  ⟨[13,13,11,8],0x1,0x0,429⟩,
  ⟨[13,13,11,9],0x1,0x0,430⟩,
  ⟨[13,13,11,10],0x1,0x0,431⟩,
  ⟨[13,13,11,11],0x1,0x0,432⟩,
  ⟨[13,13,12,6],0x1,0x0,433⟩,
  ⟨[13,13,12,7],0x1,0x0,434⟩,
  ⟨[13,13,12,8],0x1,0x0,435⟩,
  ⟨[13,13,12,9],0x1,0x0,436⟩]
def gateData97 : Array RowGate := #[
  ⟨[13,13,12,10],0x1,0x0,437⟩,
  ⟨[13,13,12,11],0x1,0x0,438⟩,
  ⟨[13,13,12,12],0x1,0x0,439⟩,
  ⟨[13,13,13,6],0x1,0x0,440⟩,
  ⟨[13,13,13,7],0x1,0x0,441⟩,
  ⟨[13,13,13,8],0x1,0x0,442⟩,
  ⟨[13,13,13,9],0x1,0x0,443⟩,
  ⟨[13,13,13,10],0x1,0x0,444⟩,
  ⟨[13,13,13,11],0x1,0x0,445⟩,
  ⟨[13,13,13,12],0x1,0x0,446⟩,
  ⟨[13,13,13,13],0x2,0x300,447⟩,
  ⟨[14,9,9,8],0x4,0x2020000,362⟩,
  ⟨[14,9,9,9],0x3,0x20000,363⟩,
  ⟨[14,10,9,8],0x3,0x20000,370⟩,
  ⟨[14,10,9,9],0x1,0x0,371⟩,
  ⟨[14,10,10,7],0x3,0x30000,372⟩]
def gateData98 : Array RowGate := #[
  ⟨[14,10,10,8],0x1,0x0,373⟩,
  ⟨[14,10,10,9],0x1,0x0,374⟩,
  ⟨[14,10,10,10],0x1,0x0,375⟩,
  ⟨[14,11,9,8],0x1,0x0,380⟩,
  ⟨[14,11,9,9],0x1,0x0,381⟩,
  ⟨[14,11,10,7],0x1,0x0,382⟩,
  ⟨[14,11,10,8],0x1,0x0,383⟩,
  ⟨[14,11,10,9],0x1,0x0,384⟩,
  ⟨[14,11,10,10],0x1,0x0,385⟩,
  ⟨[14,11,11,7],0x1,0x0,387⟩,
  ⟨[14,11,11,8],0x1,0x0,388⟩,
  ⟨[14,11,11,9],0x1,0x0,389⟩,
  ⟨[14,11,11,10],0x1,0x0,390⟩,
  ⟨[14,11,11,11],0x1,0x0,391⟩,
  ⟨[14,12,9,8],0x1,0x0,399⟩,
  ⟨[14,12,9,9],0x1,0x0,400⟩]
def gateData99 : Array RowGate := #[
  ⟨[14,12,10,7],0x1,0x0,401⟩,
  ⟨[14,12,10,8],0x1,0x0,402⟩,
  ⟨[14,12,10,9],0x1,0x0,403⟩,
  ⟨[14,12,10,10],0x1,0x0,404⟩,
  ⟨[14,12,11,7],0x1,0x0,405⟩,
  ⟨[14,12,11,8],0x1,0x0,406⟩,
  ⟨[14,12,11,9],0x1,0x0,407⟩,
  ⟨[14,12,11,10],0x1,0x0,408⟩,
  ⟨[14,12,11,11],0x1,0x0,409⟩,
  ⟨[14,12,12,6],0x1,0x0,410⟩,
  ⟨[14,12,12,7],0x1,0x0,411⟩,
  ⟨[14,12,12,8],0x1,0x0,412⟩,
  ⟨[14,12,12,9],0x1,0x0,413⟩,
  ⟨[14,12,12,10],0x1,0x0,414⟩,
  ⟨[14,12,12,11],0x1,0x0,415⟩,
  ⟨[14,12,12,12],0x1,0x0,416⟩]
def gateData100 : Array RowGate := #[
  ⟨[14,13,9,8],0x1,0x0,421⟩,
  ⟨[14,13,9,9],0x1,0x0,422⟩,
  ⟨[14,13,10,7],0x1,0x0,423⟩,
  ⟨[14,13,10,8],0x1,0x0,424⟩,
  ⟨[14,13,10,9],0x1,0x0,425⟩,
  ⟨[14,13,10,10],0x1,0x0,426⟩,
  ⟨[14,13,11,7],0x1,0x0,428⟩,
  ⟨[14,13,11,8],0x1,0x0,429⟩,
  ⟨[14,13,11,9],0x1,0x0,430⟩,
  ⟨[14,13,11,10],0x1,0x0,431⟩,
  ⟨[14,13,11,11],0x1,0x0,432⟩,
  ⟨[14,13,12,6],0x1,0x0,433⟩,
  ⟨[14,13,12,7],0x1,0x0,434⟩,
  ⟨[14,13,12,8],0x1,0x0,435⟩,
  ⟨[14,13,12,9],0x1,0x0,436⟩,
  ⟨[14,13,12,10],0x1,0x0,437⟩]
def gateData101 : Array RowGate := #[
  ⟨[14,13,12,11],0x1,0x0,438⟩,
  ⟨[14,13,12,12],0x1,0x0,439⟩,
  ⟨[14,13,13,6],0x1,0x0,440⟩,
  ⟨[14,13,13,7],0x1,0x0,441⟩,
  ⟨[14,13,13,8],0x1,0x0,442⟩,
  ⟨[14,13,13,9],0x1,0x0,443⟩,
  ⟨[14,13,13,10],0x1,0x0,444⟩,
  ⟨[14,13,13,11],0x1,0x0,445⟩,
  ⟨[14,13,13,12],0x1,0x0,446⟩,
  ⟨[14,13,13,13],0x1,0x0,447⟩,
  ⟨[14,14,9,8],0x1,0x0,450⟩,
  ⟨[14,14,9,9],0x1,0x0,451⟩,
  ⟨[14,14,10,7],0x1,0x0,452⟩,
  ⟨[14,14,10,8],0x1,0x0,453⟩,
  ⟨[14,14,10,9],0x1,0x0,454⟩,
  ⟨[14,14,10,10],0x1,0x0,455⟩]
def gateData102 : Array RowGate := #[
  ⟨[14,14,11,7],0x1,0x0,456⟩,
  ⟨[14,14,11,8],0x1,0x0,457⟩,
  ⟨[14,14,11,9],0x1,0x0,458⟩,
  ⟨[14,14,11,10],0x1,0x0,459⟩,
  ⟨[14,14,11,11],0x1,0x0,460⟩,
  ⟨[14,14,12,6],0x1,0x0,461⟩,
  ⟨[14,14,12,7],0x1,0x0,462⟩,
  ⟨[14,14,12,8],0x1,0x0,463⟩,
  ⟨[14,14,12,9],0x1,0x0,464⟩,
  ⟨[14,14,12,10],0x1,0x0,465⟩,
  ⟨[14,14,12,11],0x1,0x0,466⟩,
  ⟨[14,14,12,12],0x1,0x0,467⟩,
  ⟨[14,14,13,6],0x1,0x0,468⟩,
  ⟨[14,14,13,7],0x1,0x0,469⟩,
  ⟨[14,14,13,8],0x1,0x0,470⟩,
  ⟨[14,14,13,9],0x1,0x0,471⟩]
def gateData103 : Array RowGate := #[
  ⟨[14,14,13,10],0x1,0x0,472⟩,
  ⟨[14,14,13,11],0x1,0x0,473⟩,
  ⟨[14,14,13,12],0x1,0x0,474⟩,
  ⟨[14,14,13,13],0x1,0x0,475⟩,
  ⟨[14,14,14,5],0x1,0x0,476⟩,
  ⟨[14,14,14,6],0x1,0x0,477⟩,
  ⟨[14,14,14,7],0x1,0x0,478⟩,
  ⟨[14,14,14,8],0x1,0x0,479⟩,
  ⟨[14,14,14,9],0x1,0x0,480⟩,
  ⟨[14,14,14,10],0x1,0x0,481⟩,
  ⟨[14,14,14,11],0x1,0x0,482⟩,
  ⟨[14,14,14,12],0x1,0x0,483⟩,
  ⟨[14,14,14,13],0x1,0x0,484⟩,
  ⟨[14,16,16,18],0x1,0x0,595⟩,
  ⟨[14,16,17,17],0x1,0x0,596⟩,
  ⟨[15,9,9,8],0x1,0x0,362⟩]
def gateData104 : Array RowGate := #[
  ⟨[15,9,9,9],0x1,0x0,363⟩,
  ⟨[15,10,9,8],0x1,0x0,370⟩,
  ⟨[15,10,9,9],0x1,0x0,371⟩,
  ⟨[15,10,10,7],0x1,0x0,372⟩,
  ⟨[15,10,10,8],0x1,0x0,373⟩,
  ⟨[15,10,10,9],0x1,0x0,374⟩,
  ⟨[15,10,10,10],0x1,0x0,375⟩,
  ⟨[15,11,9,8],0x1,0x0,380⟩,
  ⟨[15,11,9,9],0x1,0x0,381⟩,
  ⟨[15,11,10,7],0x1,0x0,382⟩,
  ⟨[15,11,10,8],0x1,0x0,383⟩,
  ⟨[15,11,10,9],0x1,0x0,384⟩,
  ⟨[15,11,10,10],0x1,0x0,385⟩,
  ⟨[15,11,11,7],0x1,0x0,387⟩,
  ⟨[15,11,11,8],0x1,0x0,388⟩,
  ⟨[15,11,11,9],0x1,0x0,389⟩]
def gateData105 : Array RowGate := #[
  ⟨[15,11,11,10],0x1,0x0,390⟩,
  ⟨[15,11,11,11],0x1,0x0,391⟩,
  ⟨[15,12,9,8],0x1,0x0,399⟩,
  ⟨[15,12,9,9],0x1,0x0,400⟩,
  ⟨[15,12,10,7],0x1,0x0,401⟩,
  ⟨[15,12,10,8],0x1,0x0,402⟩,
  ⟨[15,12,10,9],0x1,0x0,403⟩,
  ⟨[15,12,10,10],0x1,0x0,404⟩,
  ⟨[15,12,11,7],0x1,0x0,405⟩,
  ⟨[15,12,11,8],0x1,0x0,406⟩,
  ⟨[15,12,11,9],0x1,0x0,407⟩,
  ⟨[15,12,11,10],0x1,0x0,408⟩,
  ⟨[15,12,11,11],0x1,0x0,409⟩,
  ⟨[15,12,12,6],0x1,0x0,410⟩,
  ⟨[15,12,12,7],0x1,0x0,411⟩,
  ⟨[15,12,12,8],0x1,0x0,412⟩]
def gateData106 : Array RowGate := #[
  ⟨[15,12,12,9],0x1,0x0,413⟩,
  ⟨[15,12,12,10],0x1,0x0,414⟩,
  ⟨[15,12,12,11],0x1,0x0,415⟩,
  ⟨[15,12,12,12],0x1,0x0,416⟩,
  ⟨[15,13,9,8],0x1,0x0,421⟩,
  ⟨[15,13,9,9],0x1,0x0,422⟩,
  ⟨[15,13,10,7],0x1,0x0,423⟩,
  ⟨[15,13,10,8],0x1,0x0,424⟩,
  ⟨[15,13,10,9],0x1,0x0,425⟩,
  ⟨[15,13,10,10],0x1,0x0,426⟩,
  ⟨[15,13,11,7],0x1,0x0,428⟩,
  ⟨[15,13,11,8],0x1,0x0,429⟩,
  ⟨[15,13,11,9],0x1,0x0,430⟩,
  ⟨[15,13,11,10],0x1,0x0,431⟩,
  ⟨[15,13,11,11],0x1,0x0,432⟩,
  ⟨[15,13,12,6],0x1,0x0,433⟩]
def gateData107 : Array RowGate := #[
  ⟨[15,13,12,7],0x1,0x0,434⟩,
  ⟨[15,13,12,8],0x1,0x0,435⟩,
  ⟨[15,13,12,9],0x1,0x0,436⟩,
  ⟨[15,13,12,10],0x1,0x0,437⟩,
  ⟨[15,13,12,11],0x1,0x0,438⟩,
  ⟨[15,13,12,12],0x1,0x0,439⟩,
  ⟨[15,13,13,6],0x1,0x0,440⟩,
  ⟨[15,13,13,7],0x1,0x0,441⟩,
  ⟨[15,13,13,8],0x1,0x0,442⟩,
  ⟨[15,13,13,9],0x1,0x0,443⟩,
  ⟨[15,13,13,10],0x1,0x0,444⟩,
  ⟨[15,13,13,11],0x1,0x0,445⟩,
  ⟨[15,13,13,12],0x1,0x0,446⟩,
  ⟨[15,13,13,13],0x1,0x0,447⟩,
  ⟨[15,14,9,8],0x1,0x0,450⟩,
  ⟨[15,14,9,9],0x1,0x0,451⟩]
def gateData108 : Array RowGate := #[
  ⟨[15,14,10,7],0x1,0x0,452⟩,
  ⟨[15,14,10,8],0x1,0x0,453⟩,
  ⟨[15,14,10,9],0x1,0x0,454⟩,
  ⟨[15,14,10,10],0x1,0x0,455⟩,
  ⟨[15,14,11,7],0x1,0x0,456⟩,
  ⟨[15,14,11,8],0x1,0x0,457⟩,
  ⟨[15,14,11,9],0x1,0x0,458⟩,
  ⟨[15,14,11,10],0x1,0x0,459⟩,
  ⟨[15,14,11,11],0x1,0x0,460⟩,
  ⟨[15,14,12,6],0x1,0x0,461⟩,
  ⟨[15,14,12,7],0x1,0x0,462⟩,
  ⟨[15,14,12,8],0x1,0x0,463⟩,
  ⟨[15,14,12,9],0x1,0x0,464⟩,
  ⟨[15,14,12,10],0x1,0x0,465⟩,
  ⟨[15,14,12,11],0x1,0x0,466⟩,
  ⟨[15,14,12,12],0x1,0x0,467⟩]
def gateData109 : Array RowGate := #[
  ⟨[15,14,13,6],0x1,0x0,468⟩,
  ⟨[15,14,13,7],0x1,0x0,469⟩,
  ⟨[15,14,13,8],0x1,0x0,470⟩,
  ⟨[15,14,13,9],0x1,0x0,471⟩,
  ⟨[15,14,13,10],0x1,0x0,472⟩,
  ⟨[15,14,13,11],0x1,0x0,473⟩,
  ⟨[15,14,13,12],0x1,0x0,474⟩,
  ⟨[15,14,14,5],0x1,0x0,476⟩,
  ⟨[15,14,14,6],0x1,0x0,477⟩,
  ⟨[15,14,14,7],0x1,0x0,478⟩,
  ⟨[15,14,14,8],0x1,0x0,479⟩,
  ⟨[15,14,14,9],0x1,0x0,480⟩,
  ⟨[15,14,14,10],0x1,0x0,481⟩,
  ⟨[15,14,14,11],0x1,0x0,482⟩,
  ⟨[15,15,9,8],0x1,0x0,486⟩,
  ⟨[15,15,9,9],0x1,0x0,487⟩]
def gateData110 : Array RowGate := #[
  ⟨[15,15,10,7],0x1,0x0,488⟩,
  ⟨[15,15,10,8],0x1,0x0,489⟩,
  ⟨[15,15,10,9],0x1,0x0,490⟩,
  ⟨[15,15,10,10],0x1,0x0,491⟩,
  ⟨[15,15,11,7],0x1,0x0,492⟩,
  ⟨[15,15,11,8],0x1,0x0,493⟩,
  ⟨[15,15,11,9],0x1,0x0,494⟩,
  ⟨[15,15,11,10],0x1,0x0,495⟩,
  ⟨[15,15,11,11],0x1,0x0,496⟩,
  ⟨[15,15,12,6],0x1,0x0,497⟩,
  ⟨[15,15,12,7],0x1,0x0,498⟩,
  ⟨[15,15,12,8],0x1,0x0,499⟩,
  ⟨[15,15,12,9],0x1,0x0,500⟩,
  ⟨[15,15,12,10],0x1,0x0,501⟩,
  ⟨[15,15,12,11],0x1,0x0,502⟩,
  ⟨[15,15,12,12],0x1,0x0,503⟩]
def gateData111 : Array RowGate := #[
  ⟨[15,15,13,6],0x1,0x0,504⟩,
  ⟨[15,15,13,7],0x1,0x0,505⟩,
  ⟨[15,15,13,8],0x1,0x0,506⟩,
  ⟨[15,15,13,9],0x1,0x0,507⟩,
  ⟨[15,15,13,10],0x1,0x0,508⟩,
  ⟨[15,15,13,11],0x1,0x0,509⟩,
  ⟨[15,15,14,5],0x1,0x0,512⟩,
  ⟨[15,15,14,6],0x1,0x0,513⟩,
  ⟨[15,15,14,7],0x1,0x0,514⟩,
  ⟨[15,15,14,8],0x1,0x0,515⟩,
  ⟨[15,15,14,9],0x1,0x0,516⟩,
  ⟨[15,15,14,10],0x1,0x0,517⟩,
  ⟨[15,15,15,6],0x1,0x0,523⟩,
  ⟨[15,15,15,7],0x1,0x0,524⟩,
  ⟨[15,15,15,8],0x1,0x0,525⟩,
  ⟨[15,15,15,9],0x1,0x0,526⟩]
def gateData112 : Array RowGate := #[
  ⟨[15,15,15,19],0x1,0x0,533⟩,
  ⟨[15,15,16,18],0x1,0x0,534⟩,
  ⟨[15,15,17,17],0x1,0x0,535⟩,
  ⟨[16,9,9,8],0x1,0x0,362⟩,
  ⟨[16,9,9,9],0x1,0x0,363⟩,
  ⟨[16,10,9,8],0x1,0x0,370⟩,
  ⟨[16,10,9,9],0x1,0x0,371⟩,
  ⟨[16,10,10,7],0x1,0x0,372⟩,
  ⟨[16,10,10,8],0x1,0x0,373⟩,
  ⟨[16,10,10,9],0x1,0x0,374⟩,
  ⟨[16,10,10,10],0x1,0x0,375⟩,
  ⟨[16,11,9,8],0x1,0x0,380⟩,
  ⟨[16,11,9,9],0x1,0x0,381⟩,
  ⟨[16,11,10,7],0x1,0x0,382⟩,
  ⟨[16,11,10,8],0x1,0x0,383⟩,
  ⟨[16,11,10,9],0x1,0x0,384⟩]
def gateData113 : Array RowGate := #[
  ⟨[16,11,10,10],0x1,0x0,385⟩,
  ⟨[16,11,11,7],0x1,0x0,387⟩,
  ⟨[16,11,11,8],0x1,0x0,388⟩,
  ⟨[16,11,11,9],0x1,0x0,389⟩,
  ⟨[16,11,11,10],0x1,0x0,390⟩,
  ⟨[16,11,11,11],0x1,0x0,391⟩,
  ⟨[16,12,9,8],0x1,0x0,399⟩,
  ⟨[16,12,9,9],0x1,0x0,400⟩,
  ⟨[16,12,10,7],0x1,0x0,401⟩,
  ⟨[16,12,10,8],0x1,0x0,402⟩,
  ⟨[16,12,10,9],0x1,0x0,403⟩,
  ⟨[16,12,10,10],0x1,0x0,404⟩,
  ⟨[16,12,11,7],0x1,0x0,405⟩,
  ⟨[16,12,11,8],0x1,0x0,406⟩,
  ⟨[16,12,11,9],0x1,0x0,407⟩,
  ⟨[16,12,11,10],0x1,0x0,408⟩]
def gateData114 : Array RowGate := #[
  ⟨[16,12,11,11],0x1,0x0,409⟩,
  ⟨[16,12,12,6],0x1,0x0,410⟩,
  ⟨[16,12,12,7],0x1,0x0,411⟩,
  ⟨[16,12,12,8],0x1,0x0,412⟩,
  ⟨[16,12,12,9],0x1,0x0,413⟩,
  ⟨[16,12,12,10],0x1,0x0,414⟩,
  ⟨[16,12,12,11],0x1,0x0,415⟩,
  ⟨[16,12,12,12],0x1,0x0,416⟩,
  ⟨[16,13,9,8],0x1,0x0,421⟩,
  ⟨[16,13,9,9],0x1,0x0,422⟩,
  ⟨[16,13,10,7],0x1,0x0,423⟩,
  ⟨[16,13,10,8],0x1,0x0,424⟩,
  ⟨[16,13,10,9],0x1,0x0,425⟩,
  ⟨[16,13,10,10],0x1,0x0,426⟩,
  ⟨[16,13,11,7],0x1,0x0,428⟩,
  ⟨[16,13,11,8],0x1,0x0,429⟩]
def gateData115 : Array RowGate := #[
  ⟨[16,13,11,9],0x1,0x0,430⟩,
  ⟨[16,13,11,10],0x1,0x0,431⟩,
  ⟨[16,13,11,11],0x1,0x0,432⟩,
  ⟨[16,13,12,6],0x1,0x0,433⟩,
  ⟨[16,13,12,7],0x1,0x0,434⟩,
  ⟨[16,13,12,8],0x1,0x0,435⟩,
  ⟨[16,13,12,9],0x1,0x0,436⟩,
  ⟨[16,13,12,10],0x1,0x0,437⟩,
  ⟨[16,13,12,11],0x1,0x0,438⟩,
  ⟨[16,13,12,12],0x1,0x0,439⟩,
  ⟨[16,13,13,6],0x1,0x0,440⟩,
  ⟨[16,13,13,7],0x1,0x0,441⟩,
  ⟨[16,13,13,8],0x1,0x0,442⟩,
  ⟨[16,13,13,9],0x1,0x0,443⟩,
  ⟨[16,13,13,10],0x1,0x0,444⟩,
  ⟨[16,13,13,11],0x1,0x0,445⟩]
def gateData116 : Array RowGate := #[
  ⟨[16,14,9,8],0x1,0x0,450⟩,
  ⟨[16,14,9,9],0x1,0x0,451⟩,
  ⟨[16,14,10,7],0x1,0x0,452⟩,
  ⟨[16,14,10,8],0x1,0x0,453⟩,
  ⟨[16,14,10,9],0x1,0x0,454⟩,
  ⟨[16,14,10,10],0x1,0x0,455⟩,
  ⟨[16,14,11,7],0x1,0x0,456⟩,
  ⟨[16,14,11,8],0x1,0x0,457⟩,
  ⟨[16,14,11,9],0x1,0x0,458⟩,
  ⟨[16,14,11,10],0x1,0x0,459⟩,
  ⟨[16,14,11,11],0x1,0x0,460⟩,
  ⟨[16,14,12,6],0x1,0x0,461⟩,
  ⟨[16,14,12,7],0x1,0x0,462⟩,
  ⟨[16,14,12,8],0x1,0x0,463⟩,
  ⟨[16,14,12,9],0x1,0x0,464⟩,
  ⟨[16,14,12,10],0x1,0x0,465⟩]
def gateData117 : Array RowGate := #[
  ⟨[16,14,12,11],0x1,0x0,466⟩,
  ⟨[16,14,13,6],0x1,0x0,468⟩,
  ⟨[16,14,13,7],0x1,0x0,469⟩,
  ⟨[16,14,13,8],0x1,0x0,470⟩,
  ⟨[16,14,13,9],0x1,0x0,471⟩,
  ⟨[16,14,13,10],0x1,0x0,472⟩,
  ⟨[16,14,14,5],0x1,0x0,476⟩,
  ⟨[16,14,14,6],0x1,0x0,477⟩,
  ⟨[16,14,14,7],0x1,0x0,478⟩,
  ⟨[16,14,14,8],0x1,0x0,479⟩,
  ⟨[16,14,14,9],0x1,0x0,480⟩,
  ⟨[16,15,9,8],0x1,0x0,486⟩,
  ⟨[16,15,9,9],0x1,0x0,487⟩,
  ⟨[16,15,10,7],0x1,0x0,488⟩,
  ⟨[16,15,10,8],0x1,0x0,489⟩,
  ⟨[16,15,10,9],0x1,0x0,490⟩]
def gateData118 : Array RowGate := #[
  ⟨[16,15,10,10],0x1,0x0,491⟩,
  ⟨[16,15,11,7],0x1,0x0,492⟩,
  ⟨[16,15,11,8],0x1,0x0,493⟩,
  ⟨[16,15,11,9],0x1,0x0,494⟩,
  ⟨[16,15,11,10],0x1,0x0,495⟩,
  ⟨[16,15,11,11],0x1,0x0,496⟩,
  ⟨[16,15,12,6],0x1,0x0,497⟩,
  ⟨[16,15,12,7],0x1,0x0,498⟩,
  ⟨[16,15,12,8],0x1,0x0,499⟩,
  ⟨[16,15,12,9],0x1,0x0,500⟩,
  ⟨[16,15,12,10],0x1,0x0,501⟩,
  ⟨[16,15,13,6],0x1,0x0,504⟩,
  ⟨[16,15,13,7],0x1,0x0,505⟩,
  ⟨[16,15,13,8],0x1,0x0,506⟩,
  ⟨[16,15,13,9],0x1,0x0,507⟩,
  ⟨[16,15,14,5],0x1,0x0,512⟩]
def gateData119 : Array RowGate := #[
  ⟨[16,15,14,6],0x1,0x0,513⟩,
  ⟨[16,15,14,7],0x1,0x0,514⟩,
  ⟨[16,15,14,8],0x1,0x0,515⟩,
  ⟨[16,15,15,6],0x1,0x0,523⟩,
  ⟨[16,15,15,7],0x1,0x0,524⟩,
  ⟨[16,16,9,8],0x1,0x0,536⟩,
  ⟨[16,16,9,9],0x1,0x0,537⟩,
  ⟨[16,16,10,7],0x1,0x0,538⟩,
  ⟨[16,16,10,8],0x1,0x0,539⟩,
  ⟨[16,16,10,9],0x1,0x0,540⟩,
  ⟨[16,16,10,10],0x1,0x0,541⟩,
  ⟨[16,16,11,7],0x1,0x0,542⟩,
  ⟨[16,16,11,8],0x1,0x0,543⟩,
  ⟨[16,16,11,9],0x1,0x0,544⟩,
  ⟨[16,16,11,10],0x1,0x0,545⟩,
  ⟨[16,16,12,6],0x1,0x0,547⟩]
def gateData120 : Array RowGate := #[
  ⟨[16,16,12,7],0x1,0x0,548⟩,
  ⟨[16,16,12,8],0x1,0x0,549⟩,
  ⟨[16,16,12,9],0x1,0x0,550⟩,
  ⟨[16,16,13,6],0x1,0x0,554⟩,
  ⟨[16,16,13,7],0x1,0x0,555⟩,
  ⟨[16,16,13,8],0x1,0x0,556⟩,
  ⟨[16,16,14,6],0x1,0x0,563⟩,
  ⟨[16,16,14,7],0x1,0x0,564⟩,
  ⟨[16,16,15,5],0x1,0x0,572⟩,
  ⟨[16,16,15,6],0x1,0x0,573⟩,
  ⟨[16,16,16,5],0x1,0x0,583⟩,
  ⟨[17,9,9,8],0x1,0x0,362⟩,
  ⟨[17,9,9,9],0x1,0x0,363⟩,
  ⟨[17,10,9,8],0x1,0x0,370⟩,
  ⟨[17,10,9,9],0x1,0x0,371⟩,
  ⟨[17,10,10,7],0x1,0x0,372⟩]
def gateData121 : Array RowGate := #[
  ⟨[17,10,10,8],0x1,0x0,373⟩,
  ⟨[17,10,10,9],0x1,0x0,374⟩,
  ⟨[17,10,10,10],0x1,0x0,375⟩,
  ⟨[17,11,9,8],0x1,0x0,380⟩,
  ⟨[17,11,9,9],0x1,0x0,381⟩,
  ⟨[17,11,10,7],0x1,0x0,382⟩,
  ⟨[17,11,10,8],0x1,0x0,383⟩,
  ⟨[17,11,10,9],0x1,0x0,384⟩,
  ⟨[17,11,10,10],0x1,0x0,385⟩,
  ⟨[17,11,11,7],0x1,0x0,387⟩,
  ⟨[17,11,11,8],0x1,0x0,388⟩,
  ⟨[17,11,11,9],0x1,0x0,389⟩,
  ⟨[17,11,11,10],0x1,0x0,390⟩,
  ⟨[17,11,11,11],0x1,0x0,391⟩,
  ⟨[17,12,9,8],0x1,0x0,399⟩,
  ⟨[17,12,9,9],0x1,0x0,400⟩]
def gateData122 : Array RowGate := #[
  ⟨[17,12,10,7],0x1,0x0,401⟩,
  ⟨[17,12,10,8],0x1,0x0,402⟩,
  ⟨[17,12,10,9],0x1,0x0,403⟩,
  ⟨[17,12,10,10],0x1,0x0,404⟩,
  ⟨[17,12,11,7],0x1,0x0,405⟩,
  ⟨[17,12,11,8],0x1,0x0,406⟩,
  ⟨[17,12,11,9],0x1,0x0,407⟩,
  ⟨[17,12,11,10],0x1,0x0,408⟩,
  ⟨[17,12,11,11],0x1,0x0,409⟩,
  ⟨[17,12,12,6],0x1,0x0,410⟩,
  ⟨[17,12,12,7],0x1,0x0,411⟩,
  ⟨[17,12,12,8],0x1,0x0,412⟩,
  ⟨[17,12,12,9],0x1,0x0,413⟩,
  ⟨[17,12,12,10],0x1,0x0,414⟩,
  ⟨[17,12,12,11],0x1,0x0,415⟩,
  ⟨[17,13,9,8],0x1,0x0,421⟩]
def gateData123 : Array RowGate := #[
  ⟨[17,13,9,9],0x1,0x0,422⟩,
  ⟨[17,13,10,7],0x1,0x0,423⟩,
  ⟨[17,13,10,8],0x1,0x0,424⟩,
  ⟨[17,13,10,9],0x1,0x0,425⟩,
  ⟨[17,13,10,10],0x1,0x0,426⟩,
  ⟨[17,13,11,7],0x1,0x0,428⟩,
  ⟨[17,13,11,8],0x1,0x0,429⟩,
  ⟨[17,13,11,9],0x1,0x0,430⟩,
  ⟨[17,13,11,10],0x1,0x0,431⟩,
  ⟨[17,13,11,11],0x1,0x0,432⟩,
  ⟨[17,13,12,6],0x1,0x0,433⟩,
  ⟨[17,13,12,7],0x1,0x0,434⟩,
  ⟨[17,13,12,8],0x1,0x0,435⟩,
  ⟨[17,13,12,9],0x1,0x0,436⟩,
  ⟨[17,13,12,10],0x1,0x0,437⟩,
  ⟨[17,13,13,6],0x1,0x0,440⟩]
def gateData124 : Array RowGate := #[
  ⟨[17,13,13,7],0x1,0x0,441⟩,
  ⟨[17,13,13,8],0x1,0x0,442⟩,
  ⟨[17,13,13,9],0x1,0x0,443⟩,
  ⟨[17,14,9,8],0x1,0x0,450⟩,
  ⟨[17,14,9,9],0x1,0x0,451⟩,
  ⟨[17,14,10,7],0x1,0x0,452⟩,
  ⟨[17,14,10,8],0x1,0x0,453⟩,
  ⟨[17,14,10,9],0x1,0x0,454⟩,
  ⟨[17,14,10,10],0x1,0x0,455⟩,
  ⟨[17,14,11,7],0x1,0x0,456⟩,
  ⟨[17,14,11,8],0x1,0x0,457⟩,
  ⟨[17,14,11,9],0x1,0x0,458⟩,
  ⟨[17,14,11,10],0x1,0x0,459⟩,
  ⟨[17,14,12,6],0x1,0x0,461⟩,
  ⟨[17,14,12,7],0x1,0x0,462⟩,
  ⟨[17,14,12,8],0x1,0x0,463⟩]
def gateData125 : Array RowGate := #[
  ⟨[17,14,12,9],0x1,0x0,464⟩,
  ⟨[17,14,13,6],0x1,0x0,468⟩,
  ⟨[17,14,13,7],0x1,0x0,469⟩,
  ⟨[17,14,13,8],0x1,0x0,470⟩,
  ⟨[17,14,14,5],0x1,0x0,476⟩,
  ⟨[17,14,14,6],0x1,0x0,477⟩,
  ⟨[17,14,14,7],0x1,0x0,478⟩,
  ⟨[17,15,9,8],0x1,0x0,486⟩,
  ⟨[17,15,9,9],0x1,0x0,487⟩,
  ⟨[17,15,10,7],0x1,0x0,488⟩,
  ⟨[17,15,10,8],0x1,0x0,489⟩,
  ⟨[17,15,10,9],0x1,0x0,490⟩,
  ⟨[17,15,10,10],0x1,0x0,491⟩,
  ⟨[17,15,11,7],0x1,0x0,492⟩,
  ⟨[17,15,11,8],0x1,0x0,493⟩,
  ⟨[17,15,11,9],0x1,0x0,494⟩]
def gateData126 : Array RowGate := #[
  ⟨[17,15,12,6],0x1,0x0,497⟩,
  ⟨[17,15,12,7],0x1,0x0,498⟩,
  ⟨[17,15,12,8],0x1,0x0,499⟩,
  ⟨[17,15,13,6],0x1,0x0,504⟩,
  ⟨[17,15,13,7],0x1,0x0,505⟩,
  ⟨[17,15,14,5],0x1,0x0,512⟩,
  ⟨[17,15,14,6],0x1,0x0,513⟩,
  ⟨[17,16,9,8],0x1,0x0,536⟩,
  ⟨[17,16,9,9],0x1,0x0,537⟩,
  ⟨[17,16,10,7],0x1,0x0,538⟩,
  ⟨[17,16,10,8],0x1,0x0,539⟩,
  ⟨[17,16,10,9],0x1,0x0,540⟩,
  ⟨[17,16,11,7],0x1,0x0,542⟩,
  ⟨[17,16,11,8],0x1,0x0,543⟩,
  ⟨[17,16,12,6],0x1,0x0,547⟩,
  ⟨[17,16,12,7],0x1,0x0,548⟩]
def gateData127 : Array RowGate := #[
  ⟨[17,16,13,6],0x1,0x0,554⟩,
  ⟨[17,17,9,8],0x1,0x0,597⟩,
  ⟨[17,17,9,9],0x1,0x0,598⟩,
  ⟨[17,17,10,7],0x1,0x0,599⟩,
  ⟨[17,17,10,8],0x1,0x0,600⟩,
  ⟨[17,17,11,7],0x1,0x0,603⟩,
  ⟨[17,17,12,6],0x1,0x0,608⟩,
  ⟨[18,9,9,8],0x1,0x0,362⟩,
  ⟨[18,9,9,9],0x1,0x0,363⟩,
  ⟨[18,10,9,8],0x1,0x0,370⟩,
  ⟨[18,10,9,9],0x1,0x0,371⟩,
  ⟨[18,10,10,7],0x1,0x0,372⟩,
  ⟨[18,10,10,8],0x1,0x0,373⟩,
  ⟨[18,10,10,9],0x1,0x0,374⟩,
  ⟨[18,10,10,10],0x1,0x0,375⟩,
  ⟨[18,11,9,8],0x1,0x0,380⟩]
def gateData128 : Array RowGate := #[
  ⟨[18,11,9,9],0x1,0x0,381⟩,
  ⟨[18,11,10,7],0x1,0x0,382⟩,
  ⟨[18,11,10,8],0x1,0x0,383⟩,
  ⟨[18,11,10,9],0x1,0x0,384⟩,
  ⟨[18,11,10,10],0x1,0x0,385⟩,
  ⟨[18,11,11,7],0x1,0x0,387⟩,
  ⟨[18,11,11,8],0x1,0x0,388⟩,
  ⟨[18,11,11,9],0x1,0x0,389⟩,
  ⟨[18,11,11,10],0x1,0x0,390⟩,
  ⟨[18,11,11,11],0x1,0x0,391⟩,
  ⟨[18,12,9,8],0x1,0x0,399⟩,
  ⟨[18,12,9,9],0x1,0x0,400⟩,
  ⟨[18,12,10,7],0x1,0x0,401⟩,
  ⟨[18,12,10,8],0x1,0x0,402⟩,
  ⟨[18,12,10,9],0x1,0x0,403⟩,
  ⟨[18,12,10,10],0x1,0x0,404⟩]
def gateData129 : Array RowGate := #[
  ⟨[18,12,11,7],0x1,0x0,405⟩,
  ⟨[18,12,11,8],0x1,0x0,406⟩,
  ⟨[18,12,11,9],0x1,0x0,407⟩,
  ⟨[18,12,11,10],0x1,0x0,408⟩,
  ⟨[18,12,12,6],0x1,0x0,410⟩,
  ⟨[18,12,12,7],0x1,0x0,411⟩,
  ⟨[18,12,12,8],0x1,0x0,412⟩,
  ⟨[18,12,12,9],0x1,0x0,413⟩,
  ⟨[18,13,9,8],0x1,0x0,421⟩,
  ⟨[18,13,9,9],0x1,0x0,422⟩,
  ⟨[18,13,10,7],0x1,0x0,423⟩,
  ⟨[18,13,10,8],0x1,0x0,424⟩,
  ⟨[18,13,10,9],0x1,0x0,425⟩,
  ⟨[18,13,10,10],0x1,0x0,426⟩,
  ⟨[18,13,11,7],0x1,0x0,428⟩,
  ⟨[18,13,11,8],0x1,0x0,429⟩]
def gateData130 : Array RowGate := #[
  ⟨[18,13,11,9],0x1,0x0,430⟩,
  ⟨[18,13,12,6],0x1,0x0,433⟩,
  ⟨[18,13,12,7],0x1,0x0,434⟩,
  ⟨[18,13,12,8],0x1,0x0,435⟩,
  ⟨[18,13,13,6],0x1,0x0,440⟩,
  ⟨[18,13,13,7],0x1,0x0,441⟩,
  ⟨[18,14,9,8],0x1,0x0,450⟩,
  ⟨[18,14,9,9],0x1,0x0,451⟩,
  ⟨[18,14,10,7],0x1,0x0,452⟩,
  ⟨[18,14,10,8],0x1,0x0,453⟩,
  ⟨[18,14,10,9],0x1,0x0,454⟩,
  ⟨[18,14,11,7],0x1,0x0,456⟩,
  ⟨[18,14,11,8],0x1,0x0,457⟩,
  ⟨[18,14,12,6],0x1,0x0,461⟩,
  ⟨[18,14,12,7],0x1,0x0,462⟩,
  ⟨[18,14,13,6],0x1,0x0,468⟩]
def gateData131 : Array RowGate := #[
  ⟨[18,14,14,5],0x1,0x0,476⟩,
  ⟨[18,15,9,8],0x1,0x0,486⟩,
  ⟨[18,15,9,9],0x1,0x0,487⟩,
  ⟨[18,15,10,7],0x1,0x0,488⟩,
  ⟨[18,15,10,8],0x1,0x0,489⟩,
  ⟨[18,15,11,7],0x1,0x0,492⟩,
  ⟨[18,15,12,6],0x1,0x0,497⟩,
  ⟨[18,16,9,8],0x1,0x0,536⟩,
  ⟨[18,16,10,7],0x1,0x0,538⟩,
  ⟨[18,17,17,17],0x1,0x0,668⟩,
  ⟨[18,18,17,16],0x1,0x0,739⟩,
  ⟨[18,18,18,15],0x1,0x0,751⟩,
  ⟨[19,9,9,8],0x1,0x0,362⟩,
  ⟨[19,9,9,9],0x1,0x0,363⟩,
  ⟨[19,10,9,8],0x1,0x0,370⟩,
  ⟨[19,10,9,9],0x1,0x0,371⟩]
def gateData132 : Array RowGate := #[
  ⟨[19,10,10,7],0x1,0x0,372⟩,
  ⟨[19,10,10,8],0x1,0x0,373⟩,
  ⟨[19,10,10,9],0x1,0x0,374⟩,
  ⟨[19,10,10,10],0x1,0x0,375⟩,
  ⟨[19,11,9,8],0x1,0x0,380⟩,
  ⟨[19,11,9,9],0x1,0x0,381⟩,
  ⟨[19,11,10,7],0x1,0x0,382⟩,
  ⟨[19,11,10,8],0x1,0x0,383⟩,
  ⟨[19,11,10,9],0x1,0x0,384⟩,
  ⟨[19,11,10,10],0x1,0x0,385⟩,
  ⟨[19,11,11,7],0x1,0x0,387⟩,
  ⟨[19,11,11,8],0x1,0x0,388⟩,
  ⟨[19,11,11,9],0x1,0x0,389⟩,
  ⟨[19,12,9,8],0x1,0x0,399⟩,
  ⟨[19,12,9,9],0x1,0x0,400⟩,
  ⟨[19,12,10,7],0x1,0x0,401⟩]
def gateData133 : Array RowGate := #[
  ⟨[19,12,10,8],0x1,0x0,402⟩,
  ⟨[19,12,10,9],0x1,0x0,403⟩,
  ⟨[19,12,11,7],0x1,0x0,405⟩,
  ⟨[19,12,11,8],0x1,0x0,406⟩,
  ⟨[19,12,12,6],0x1,0x0,410⟩,
  ⟨[19,12,12,7],0x1,0x0,411⟩,
  ⟨[19,13,9,8],0x1,0x0,421⟩,
  ⟨[19,13,9,9],0x1,0x0,422⟩,
  ⟨[19,13,10,7],0x1,0x0,423⟩,
  ⟨[19,13,10,8],0x1,0x0,424⟩,
  ⟨[19,13,11,7],0x1,0x0,428⟩,
  ⟨[19,13,12,6],0x1,0x0,433⟩,
  ⟨[19,14,9,8],0x1,0x0,450⟩,
  ⟨[19,14,10,7],0x1,0x0,452⟩,
  ⟨[19,17,17,16],0x1,0x0,667⟩,
  ⟨[19,18,16,16],0x1,0x0,727⟩]
def gateData134 : Array RowGate := #[
  ⟨[19,18,17,15],0x1,0x0,738⟩,
  ⟨[19,18,18,14],0x1,0x0,750⟩,
  ⟨[19,19,16,15],0x1,0x0,809⟩,
  ⟨[19,19,17,14],0x1,0x0,819⟩,
  ⟨[19,19,18,13],0x1,0x0,829⟩,
  ⟨[19,19,19,12],0x1,0x0,838⟩,
  ⟨[20,9,9,8],0x1,0x0,362⟩,
  ⟨[20,9,9,9],0x1,0x0,363⟩,
  ⟨[20,10,9,8],0x1,0x0,370⟩,
  ⟨[20,10,9,9],0x1,0x0,371⟩,
  ⟨[20,10,10,7],0x1,0x0,372⟩,
  ⟨[20,10,10,8],0x1,0x0,373⟩,
  ⟨[20,10,10,9],0x1,0x0,374⟩,
  ⟨[20,11,9,8],0x1,0x0,380⟩,
  ⟨[20,11,9,9],0x1,0x0,381⟩,
  ⟨[20,11,10,7],0x1,0x0,382⟩]
def gateData135 : Array RowGate := #[
  ⟨[20,11,10,8],0x1,0x0,383⟩,
  ⟨[20,11,11,7],0x1,0x0,387⟩,
  ⟨[20,12,9,8],0x1,0x0,399⟩,
  ⟨[20,12,10,7],0x1,0x0,401⟩,
  ⟨[20,17,16,16],0x1,0x0,655⟩,
  ⟨[20,17,17,15],0x1,0x0,666⟩,
  ⟨[20,18,16,15],0x1,0x0,726⟩,
  ⟨[20,18,17,14],0x1,0x0,737⟩,
  ⟨[20,18,18,13],0x1,0x0,749⟩,
  ⟨[20,19,15,15],0x1,0x0,798⟩,
  ⟨[20,19,16,14],0x1,0x0,808⟩,
  ⟨[20,19,17,13],0x1,0x0,818⟩,
  ⟨[20,19,18,12],0x1,0x0,828⟩,
  ⟨[20,19,19,11],0x1,0x0,837⟩,
  ⟨[20,20,15,14],0x1,0x0,884⟩,
  ⟨[20,20,16,13],0x1,0x0,893⟩]
def gateData136 : Array RowGate := #[
  ⟨[20,20,17,12],0x1,0x0,901⟩,
  ⟨[20,20,18,11],0x1,0x0,909⟩,
  ⟨[20,20,19,10],0x1,0x0,916⟩,
  ⟨[20,20,20,9],0x1,0x0,922⟩,
  ⟨[21,9,9,8],0x1,0x0,362⟩,
  ⟨[21,9,9,9],0x1,0x0,363⟩,
  ⟨[21,10,9,8],0x1,0x0,370⟩,
  ⟨[21,10,10,7],0x1,0x0,372⟩,
  ⟨[21,16,16,16],0x1,0x0,594⟩,
  ⟨[21,17,16,15],0x1,0x0,654⟩,
  ⟨[21,17,17,14],0x1,0x0,665⟩,
  ⟨[21,18,15,15],0x1,0x0,715⟩,
  ⟨[21,18,16,14],0x1,0x0,725⟩,
  ⟨[21,18,17,13],0x1,0x0,736⟩,
  ⟨[21,18,18,12],0x1,0x0,748⟩,
  ⟨[21,19,15,14],0x1,0x0,797⟩]
def gateData137 : Array RowGate := #[
  ⟨[21,19,16,13],0x1,0x0,807⟩,
  ⟨[21,19,17,12],0x1,0x0,817⟩,
  ⟨[21,19,18,11],0x1,0x0,827⟩,
  ⟨[21,19,19,10],0x1,0x0,836⟩,
  ⟨[21,20,14,14],0x1,0x0,874⟩,
  ⟨[21,20,15,13],0x1,0x0,883⟩,
  ⟨[21,20,16,12],0x1,0x0,892⟩,
  ⟨[21,20,17,11],0x1,0x0,900⟩,
  ⟨[21,20,18,10],0x1,0x0,908⟩,
  ⟨[21,20,19,9],0x1,0x0,915⟩,
  ⟨[21,20,20,8],0x1,0x0,921⟩,
  ⟨[21,21,14,13],0x1,0x0,957⟩,
  ⟨[21,21,15,12],0x1,0x0,965⟩,
  ⟨[21,21,16,11],0x1,0x0,972⟩,
  ⟨[21,21,17,10],0x1,0x0,978⟩,
  ⟨[21,21,18,9],0x1,0x0,984⟩]
def gateData138 : Array RowGate := #[
  ⟨[21,21,19,8],0x1,0x0,989⟩,
  ⟨[21,21,20,7],0x1,0x0,993⟩,
  ⟨[21,21,21,6],0x1,0x0,996⟩,
  ⟨[22,16,16,15],0x1,0x0,593⟩,
  ⟨[22,17,15,15],0x1,0x0,643⟩,
  ⟨[22,17,16,14],0x1,0x0,653⟩,
  ⟨[22,17,17,13],0x1,0x0,664⟩,
  ⟨[22,18,15,14],0x1,0x0,714⟩,
  ⟨[22,18,16,13],0x1,0x0,724⟩,
  ⟨[22,18,17,12],0x1,0x0,735⟩,
  ⟨[22,18,18,11],0x1,0x0,747⟩,
  ⟨[22,19,14,14],0x1,0x0,787⟩,
  ⟨[22,19,15,13],0x1,0x0,796⟩,
  ⟨[22,19,16,12],0x1,0x0,806⟩,
  ⟨[22,19,17,11],0x1,0x0,816⟩,
  ⟨[22,19,18,10],0x1,0x0,826⟩]
def gateData139 : Array RowGate := #[
  ⟨[22,19,19,9],0x1,0x0,835⟩,
  ⟨[22,20,14,13],0x1,0x0,873⟩,
  ⟨[22,20,15,12],0x1,0x0,882⟩,
  ⟨[22,20,16,11],0x1,0x0,891⟩,
  ⟨[22,20,17,10],0x1,0x0,899⟩,
  ⟨[22,20,18,9],0x1,0x0,907⟩,
  ⟨[22,20,19,8],0x1,0x0,914⟩,
  ⟨[22,20,20,7],0x1,0x0,920⟩,
  ⟨[22,21,13,13],0x1,0x0,948⟩,
  ⟨[22,21,14,12],0x1,0x0,956⟩,
  ⟨[22,21,15,11],0x1,0x0,964⟩,
  ⟨[22,21,16,10],0x1,0x0,971⟩,
  ⟨[22,21,17,9],0x1,0x0,977⟩,
  ⟨[22,21,18,8],0x1,0x0,983⟩,
  ⟨[22,21,19,7],0x1,0x0,988⟩,
  ⟨[22,21,20,6],0x1,0x0,992⟩]
def gateData140 : Array RowGate := #[
  ⟨[22,21,21,5],0x1,0x0,995⟩,
  ⟨[22,22,13,12],0x1,0x0,1021⟩,
  ⟨[22,22,14,11],0x1,0x0,1028⟩,
  ⟨[22,22,15,10],0x1,0x0,1034⟩,
  ⟨[22,22,16,9],0x1,0x0,1039⟩,
  ⟨[22,22,17,8],0x1,0x0,1043⟩,
  ⟨[22,22,18,7],0x1,0x0,1047⟩,
  ⟨[22,22,19,6],0x1,0x0,1050⟩,
  ⟨[22,22,20,5],0x1,0x0,1052⟩,
  ⟨[22,22,21,4],0x1,0x0,1053⟩,
  ⟨[23,16,15,15],0x1,0x0,582⟩,
  ⟨[23,16,16,14],0x1,0x0,592⟩,
  ⟨[23,17,15,14],0x1,0x0,642⟩,
  ⟨[23,17,16,13],0x1,0x0,652⟩,
  ⟨[23,17,17,12],0x1,0x0,663⟩,
  ⟨[23,18,14,14],0x1,0x0,704⟩]
def gateData141 : Array RowGate := #[
  ⟨[23,18,15,13],0x1,0x0,713⟩,
  ⟨[23,18,16,12],0x1,0x0,723⟩,
  ⟨[23,18,17,11],0x1,0x0,734⟩,
  ⟨[23,18,18,10],0x1,0x0,746⟩,
  ⟨[23,19,14,13],0x1,0x0,786⟩,
  ⟨[23,19,15,12],0x1,0x0,795⟩,
  ⟨[23,19,16,11],0x1,0x0,805⟩,
  ⟨[23,19,17,10],0x1,0x0,815⟩,
  ⟨[23,19,18,9],0x1,0x0,825⟩,
  ⟨[23,19,19,8],0x1,0x0,834⟩,
  ⟨[23,20,13,13],0x1,0x0,864⟩,
  ⟨[23,20,14,12],0x1,0x0,872⟩,
  ⟨[23,20,15,11],0x1,0x0,881⟩,
  ⟨[23,20,16,10],0x1,0x0,890⟩,
  ⟨[23,20,17,9],0x1,0x0,898⟩,
  ⟨[23,20,18,8],0x1,0x0,906⟩]
def gateData142 : Array RowGate := #[
  ⟨[23,20,19,7],0x1,0x0,913⟩,
  ⟨[23,20,20,6],0x1,0x0,919⟩,
  ⟨[23,21,13,12],0x1,0x0,947⟩,
  ⟨[23,21,14,11],0x1,0x0,955⟩,
  ⟨[23,21,15,10],0x1,0x0,963⟩,
  ⟨[23,21,16,9],0x1,0x0,970⟩,
  ⟨[23,21,17,8],0x1,0x0,976⟩,
  ⟨[23,21,18,7],0x1,0x0,982⟩,
  ⟨[23,21,19,6],0x1,0x0,987⟩,
  ⟨[23,21,20,5],0x1,0x0,991⟩,
  ⟨[23,21,21,4],0x1,0x0,994⟩,
  ⟨[23,22,12,12],0x1,0x0,1014⟩,
  ⟨[23,22,13,11],0x1,0x0,1020⟩,
  ⟨[23,22,14,10],0x1,0x0,1027⟩,
  ⟨[23,22,15,9],0x1,0x0,1033⟩,
  ⟨[23,22,16,8],0x1,0x0,1038⟩]
def gateData143 : Array RowGate := #[
  ⟨[23,22,17,7],0x1,0x0,1042⟩,
  ⟨[23,22,18,6],0x1,0x0,1046⟩,
  ⟨[23,22,19,5],0x1,0x0,1049⟩,
  ⟨[23,22,20,4],0x1,0x0,1051⟩,
  ⟨[23,23,12,11],0x1,0x0,1070⟩,
  ⟨[23,23,13,10],0x1,0x0,1075⟩,
  ⟨[23,23,14,9],0x1,0x0,1080⟩,
  ⟨[23,23,15,8],0x1,0x0,1084⟩,
  ⟨[23,23,16,7],0x1,0x0,1087⟩,
  ⟨[23,23,17,6],0x1,0x0,1089⟩,
  ⟨[23,23,18,5],0x1,0x0,1091⟩,
  ⟨[23,23,19,4],0x1,0x0,1092⟩,
  ⟨[24,15,15,15],0x1,0x0,532⟩,
  ⟨[24,16,15,14],0x1,0x0,581⟩,
  ⟨[24,16,16,13],0x1,0x0,591⟩,
  ⟨[24,17,14,14],0x1,0x0,632⟩]
def gateData144 : Array RowGate := #[
  ⟨[24,17,15,13],0x1,0x0,641⟩,
  ⟨[24,17,16,12],0x1,0x0,651⟩,
  ⟨[24,17,17,11],0x1,0x0,662⟩,
  ⟨[24,18,14,13],0x1,0x0,703⟩,
  ⟨[24,18,15,12],0x1,0x0,712⟩,
  ⟨[24,18,16,11],0x1,0x0,722⟩,
  ⟨[24,18,17,10],0x1,0x0,733⟩,
  ⟨[24,18,18,9],0x1,0x0,745⟩,
  ⟨[24,19,13,13],0x1,0x0,777⟩,
  ⟨[24,19,14,12],0x1,0x0,785⟩,
  ⟨[24,19,15,11],0x1,0x0,794⟩,
  ⟨[24,19,16,10],0x1,0x0,804⟩,
  ⟨[24,19,17,9],0x1,0x0,814⟩,
  ⟨[24,19,18,8],0x1,0x0,824⟩,
  ⟨[24,19,19,7],0x1,0x0,833⟩,
  ⟨[24,20,13,12],0x1,0x0,863⟩]
def gateData145 : Array RowGate := #[
  ⟨[24,20,14,11],0x1,0x0,871⟩,
  ⟨[24,20,15,10],0x1,0x0,880⟩,
  ⟨[24,20,16,9],0x1,0x0,889⟩,
  ⟨[24,20,17,8],0x1,0x0,897⟩,
  ⟨[24,20,18,7],0x1,0x0,905⟩,
  ⟨[24,20,19,6],0x1,0x0,912⟩,
  ⟨[24,20,20,5],0x1,0x0,918⟩,
  ⟨[24,21,12,12],0x1,0x0,940⟩,
  ⟨[24,21,13,11],0x1,0x0,946⟩,
  ⟨[24,21,14,10],0x1,0x0,954⟩,
  ⟨[24,21,15,9],0x1,0x0,962⟩,
  ⟨[24,21,16,8],0x1,0x0,969⟩,
  ⟨[24,21,17,7],0x1,0x0,975⟩,
  ⟨[24,21,18,6],0x1,0x0,981⟩,
  ⟨[24,21,19,5],0x1,0x0,986⟩,
  ⟨[24,21,20,4],0x1,0x0,990⟩]
def gateData146 : Array RowGate := #[
  ⟨[24,22,12,11],0x1,0x0,1013⟩,
  ⟨[24,22,13,10],0x1,0x0,1019⟩,
  ⟨[24,22,14,9],0x1,0x0,1026⟩,
  ⟨[24,22,15,8],0x1,0x0,1032⟩,
  ⟨[24,22,16,7],0x1,0x0,1037⟩,
  ⟨[24,22,17,6],0x1,0x0,1041⟩,
  ⟨[24,22,18,5],0x1,0x0,1045⟩,
  ⟨[24,22,19,4],0x1,0x0,1048⟩,
  ⟨[24,23,11,11],0x1,0x0,1064⟩,
  ⟨[24,23,12,10],0x1,0x0,1069⟩,
  ⟨[24,23,13,9],0x1,0x0,1074⟩,
  ⟨[24,23,14,8],0x1,0x0,1079⟩,
  ⟨[24,23,15,7],0x1,0x0,1083⟩,
  ⟨[24,23,16,6],0x1,0x0,1086⟩,
  ⟨[24,23,17,5],0x1,0x0,1088⟩,
  ⟨[24,23,18,4],0x1,0x0,1090⟩]
def gateData147 : Array RowGate := #[
  ⟨[24,24,11,10],0x1,0x0,1103⟩,
  ⟨[24,24,12,9],0x1,0x0,1107⟩,
  ⟨[24,24,13,8],0x1,0x0,1110⟩,
  ⟨[24,24,14,7],0x1,0x0,1113⟩,
  ⟨[24,24,15,6],0x1,0x0,1115⟩,
  ⟨[24,24,16,5],0x1,0x0,1116⟩,
  ⟨[25,15,15,14],0x1,0x0,531⟩,
  ⟨[25,16,14,14],0x1,0x0,571⟩,
  ⟨[25,16,15,13],0x1,0x0,580⟩,
  ⟨[25,16,16,12],0x1,0x0,590⟩,
  ⟨[25,17,14,13],0x1,0x0,631⟩,
  ⟨[25,17,15,12],0x1,0x0,640⟩,
  ⟨[25,17,16,11],0x1,0x0,650⟩,
  ⟨[25,17,17,10],0x1,0x0,661⟩,
  ⟨[25,18,13,13],0x1,0x0,694⟩,
  ⟨[25,18,14,12],0x1,0x0,702⟩]
def gateData148 : Array RowGate := #[
  ⟨[25,18,15,11],0x1,0x0,711⟩,
  ⟨[25,18,16,10],0x1,0x0,721⟩,
  ⟨[25,18,17,9],0x1,0x0,732⟩,
  ⟨[25,18,18,8],0x1,0x0,744⟩,
  ⟨[25,19,13,12],0x1,0x0,776⟩,
  ⟨[25,19,14,11],0x1,0x0,784⟩,
  ⟨[25,19,15,10],0x1,0x0,793⟩,
  ⟨[25,19,16,9],0x1,0x0,803⟩,
  ⟨[25,19,17,8],0x1,0x0,813⟩,
  ⟨[25,19,18,7],0x1,0x0,823⟩,
  ⟨[25,19,19,6],0x1,0x0,832⟩,
  ⟨[25,20,12,12],0x1,0x0,856⟩,
  ⟨[25,20,13,11],0x1,0x0,862⟩,
  ⟨[25,20,14,10],0x1,0x0,870⟩,
  ⟨[25,20,15,9],0x1,0x0,879⟩,
  ⟨[25,20,16,8],0x1,0x0,888⟩]
def gateData149 : Array RowGate := #[
  ⟨[25,20,17,7],0x1,0x0,896⟩,
  ⟨[25,20,18,6],0x1,0x0,904⟩,
  ⟨[25,20,19,5],0x1,0x0,911⟩,
  ⟨[25,20,20,4],0x1,0x0,917⟩,
  ⟨[25,21,12,11],0x1,0x0,939⟩,
  ⟨[25,21,13,10],0x1,0x0,945⟩,
  ⟨[25,21,14,9],0x1,0x0,953⟩,
  ⟨[25,21,15,8],0x1,0x0,961⟩,
  ⟨[25,21,16,7],0x1,0x0,968⟩,
  ⟨[25,21,17,6],0x1,0x0,974⟩,
  ⟨[25,21,18,5],0x1,0x0,980⟩,
  ⟨[25,21,19,4],0x1,0x0,985⟩,
  ⟨[25,22,11,11],0x1,0x0,1007⟩,
  ⟨[25,22,12,10],0x1,0x0,1012⟩,
  ⟨[25,22,13,9],0x1,0x0,1018⟩,
  ⟨[25,22,14,8],0x1,0x0,1025⟩]
def gateData150 : Array RowGate := #[
  ⟨[25,22,15,7],0x1,0x0,1031⟩,
  ⟨[25,22,16,6],0x1,0x0,1036⟩,
  ⟨[25,22,17,5],0x1,0x0,1040⟩,
  ⟨[25,22,18,4],0x1,0x0,1044⟩,
  ⟨[25,23,11,10],0x1,0x0,1063⟩,
  ⟨[25,23,12,9],0x1,0x0,1068⟩,
  ⟨[25,23,13,8],0x1,0x0,1073⟩,
  ⟨[25,23,14,7],0x1,0x0,1078⟩,
  ⟨[25,23,15,6],0x1,0x0,1082⟩,
  ⟨[25,23,16,5],0x1,0x0,1085⟩,
  ⟨[25,24,10,10],0x1,0x0,1099⟩,
  ⟨[25,24,11,9],0x1,0x0,1102⟩,
  ⟨[25,24,12,8],0x1,0x0,1106⟩,
  ⟨[25,24,13,7],0x1,0x0,1109⟩,
  ⟨[25,24,14,6],0x1,0x0,1112⟩,
  ⟨[25,24,15,5],0x1,0x0,1114⟩]
def gateData151 : Array RowGate := #[
  ⟨[25,25,10,9],0x1,0x0,1123⟩,
  ⟨[25,25,11,8],0x1,0x0,1125⟩,
  ⟨[25,25,12,7],0x1,0x0,1127⟩,
  ⟨[25,25,13,6],0x1,0x0,1128⟩,
  ⟨[25,25,14,5],0x1,0x0,1129⟩,
  ⟨[26,15,14,14],0x1,0x0,521⟩,
  ⟨[26,15,15,13],0x1,0x0,530⟩,
  ⟨[26,16,14,13],0x1,0x0,570⟩,
  ⟨[26,16,15,12],0x1,0x0,579⟩,
  ⟨[26,16,16,11],0x1,0x0,589⟩,
  ⟨[26,17,13,13],0x1,0x0,622⟩,
  ⟨[26,17,14,12],0x1,0x0,630⟩,
  ⟨[26,17,15,11],0x1,0x0,639⟩,
  ⟨[26,17,16,10],0x1,0x0,649⟩,
  ⟨[26,17,17,9],0x1,0x0,660⟩,
  ⟨[26,18,13,12],0x1,0x0,693⟩]
def gateData152 : Array RowGate := #[
  ⟨[26,18,14,11],0x1,0x0,701⟩,
  ⟨[26,18,15,10],0x1,0x0,710⟩,
  ⟨[26,18,16,9],0x1,0x0,720⟩,
  ⟨[26,18,17,8],0x1,0x0,731⟩,
  ⟨[26,18,18,7],0x1,0x0,743⟩,
  ⟨[26,19,12,12],0x1,0x0,769⟩,
  ⟨[26,19,13,11],0x1,0x0,775⟩,
  ⟨[26,19,14,10],0x1,0x0,783⟩,
  ⟨[26,19,15,9],0x1,0x0,792⟩,
  ⟨[26,19,16,8],0x1,0x0,802⟩,
  ⟨[26,19,17,7],0x1,0x0,812⟩,
  ⟨[26,19,18,6],0x1,0x0,822⟩,
  ⟨[26,19,19,5],0x1,0x0,831⟩,
  ⟨[26,20,12,11],0x1,0x0,855⟩,
  ⟨[26,20,13,10],0x1,0x0,861⟩,
  ⟨[26,20,14,9],0x1,0x0,869⟩]
def gateData153 : Array RowGate := #[
  ⟨[26,20,15,8],0x1,0x0,878⟩,
  ⟨[26,20,16,7],0x1,0x0,887⟩,
  ⟨[26,20,17,6],0x1,0x0,895⟩,
  ⟨[26,20,18,5],0x1,0x0,903⟩,
  ⟨[26,20,19,4],0x1,0x0,910⟩,
  ⟨[26,21,11,11],0x1,0x0,933⟩,
  ⟨[26,21,12,10],0x1,0x0,938⟩,
  ⟨[26,21,13,9],0x1,0x0,944⟩,
  ⟨[26,21,14,8],0x1,0x0,952⟩,
  ⟨[26,21,15,7],0x1,0x0,960⟩,
  ⟨[26,21,16,6],0x1,0x0,967⟩,
  ⟨[26,21,17,5],0x1,0x0,973⟩,
  ⟨[26,21,18,4],0x1,0x0,979⟩,
  ⟨[26,22,11,10],0x1,0x0,1006⟩,
  ⟨[26,22,12,9],0x1,0x0,1011⟩,
  ⟨[26,22,13,8],0x1,0x0,1017⟩]
def gateData154 : Array RowGate := #[
  ⟨[26,22,14,7],0x1,0x0,1024⟩,
  ⟨[26,22,15,6],0x1,0x0,1030⟩,
  ⟨[26,22,16,5],0x1,0x0,1035⟩,
  ⟨[26,23,10,10],0x1,0x0,1059⟩,
  ⟨[26,23,11,9],0x1,0x0,1062⟩,
  ⟨[26,23,12,8],0x1,0x0,1067⟩,
  ⟨[26,23,13,7],0x1,0x0,1072⟩,
  ⟨[26,23,14,6],0x1,0x0,1077⟩,
  ⟨[26,23,15,5],0x1,0x0,1081⟩,
  ⟨[26,24,10,9],0x1,0x0,1098⟩,
  ⟨[26,24,11,8],0x1,0x0,1101⟩,
  ⟨[26,24,12,7],0x1,0x0,1105⟩,
  ⟨[26,24,13,6],0x1,0x0,1108⟩,
  ⟨[26,24,14,5],0x1,0x0,1111⟩,
  ⟨[26,25,9,9],0x1,0x0,1120⟩,
  ⟨[26,25,10,8],0x1,0x0,1122⟩]
def gateData155 : Array RowGate := #[
  ⟨[26,25,11,7],0x1,0x0,1124⟩,
  ⟨[26,25,12,6],0x1,0x0,1126⟩,
  ⟨[26,26,9,8],0x1,0x0,1134⟩,
  ⟨[26,26,10,7],0x1,0x0,1135⟩,
  ⟨[27,14,14,14],0x1,0x0,485⟩,
  ⟨[27,15,14,13],0x1,0x0,520⟩,
  ⟨[27,15,15,12],0x1,0x0,529⟩,
  ⟨[27,16,13,13],0x1,0x0,561⟩,
  ⟨[27,16,14,12],0x1,0x0,569⟩,
  ⟨[27,16,15,11],0x1,0x0,578⟩,
  ⟨[27,16,16,10],0x1,0x0,588⟩,
  ⟨[27,17,13,12],0x1,0x0,621⟩,
  ⟨[27,17,14,11],0x1,0x0,629⟩,
  ⟨[27,17,15,10],0x1,0x0,638⟩,
  ⟨[27,17,16,9],0x1,0x0,648⟩,
  ⟨[27,17,17,8],0x1,0x0,659⟩]
def gateData156 : Array RowGate := #[
  ⟨[27,18,12,12],0x1,0x0,686⟩,
  ⟨[27,18,13,11],0x1,0x0,692⟩,
  ⟨[27,18,14,10],0x1,0x0,700⟩,
  ⟨[27,18,15,9],0x1,0x0,709⟩,
  ⟨[27,18,16,8],0x1,0x0,719⟩,
  ⟨[27,18,17,7],0x1,0x0,730⟩,
  ⟨[27,18,18,6],0x1,0x0,742⟩,
  ⟨[27,19,12,11],0x1,0x0,768⟩,
  ⟨[27,19,13,10],0x1,0x0,774⟩,
  ⟨[27,19,14,9],0x1,0x0,782⟩,
  ⟨[27,19,15,8],0x1,0x0,791⟩,
  ⟨[27,19,16,7],0x1,0x0,801⟩,
  ⟨[27,19,17,6],0x1,0x0,811⟩,
  ⟨[27,19,18,5],0x1,0x0,821⟩,
  ⟨[27,19,19,4],0x1,0x0,830⟩,
  ⟨[27,20,11,11],0x1,0x0,849⟩]
def gateData157 : Array RowGate := #[
  ⟨[27,20,12,10],0x1,0x0,854⟩,
  ⟨[27,20,13,9],0x1,0x0,860⟩,
  ⟨[27,20,14,8],0x1,0x0,868⟩,
  ⟨[27,20,15,7],0x1,0x0,877⟩,
  ⟨[27,20,16,6],0x1,0x0,886⟩,
  ⟨[27,20,17,5],0x1,0x0,894⟩,
  ⟨[27,20,18,4],0x1,0x0,902⟩,
  ⟨[27,21,11,10],0x1,0x0,932⟩,
  ⟨[27,21,12,9],0x1,0x0,937⟩,
  ⟨[27,21,13,8],0x1,0x0,943⟩,
  ⟨[27,21,14,7],0x1,0x0,951⟩,
  ⟨[27,21,15,6],0x1,0x0,959⟩,
  ⟨[27,21,16,5],0x1,0x0,966⟩,
  ⟨[27,22,10,10],0x1,0x0,1002⟩,
  ⟨[27,22,11,9],0x1,0x0,1005⟩,
  ⟨[27,22,12,8],0x1,0x0,1010⟩]
def gateData158 : Array RowGate := #[
  ⟨[27,22,13,7],0x1,0x0,1016⟩,
  ⟨[27,22,14,6],0x1,0x0,1023⟩,
  ⟨[27,22,15,5],0x1,0x0,1029⟩,
  ⟨[27,23,10,9],0x1,0x0,1058⟩,
  ⟨[27,23,11,8],0x1,0x0,1061⟩,
  ⟨[27,23,12,7],0x1,0x0,1066⟩,
  ⟨[27,23,13,6],0x1,0x0,1071⟩,
  ⟨[27,23,14,5],0x1,0x0,1076⟩,
  ⟨[27,24,9,9],0x1,0x0,1095⟩,
  ⟨[27,24,10,8],0x1,0x0,1097⟩,
  ⟨[27,24,11,7],0x1,0x0,1100⟩,
  ⟨[27,24,12,6],0x1,0x0,1104⟩,
  ⟨[27,25,9,8],0x1,0x0,1119⟩,
  ⟨[27,25,10,7],0x1,0x0,1121⟩,
  ⟨[28,14,14,13],0x1,0x0,484⟩,
  ⟨[28,15,13,13],0x1,0x0,511⟩]
def gateData159 : Array RowGate := #[
  ⟨[28,15,14,12],0x1,0x0,519⟩,
  ⟨[28,15,15,11],0x1,0x0,528⟩,
  ⟨[28,16,13,12],0x1,0x0,560⟩,
  ⟨[28,16,14,11],0x1,0x0,568⟩,
  ⟨[28,16,15,10],0x1,0x0,577⟩,
  ⟨[28,16,16,9],0x1,0x0,587⟩,
  ⟨[28,17,12,12],0x1,0x0,614⟩,
  ⟨[28,17,13,11],0x1,0x0,620⟩,
  ⟨[28,17,14,10],0x1,0x0,628⟩,
  ⟨[28,17,15,9],0x1,0x0,637⟩,
  ⟨[28,17,16,8],0x1,0x0,647⟩,
  ⟨[28,17,17,7],0x1,0x0,658⟩,
  ⟨[28,18,12,11],0x1,0x0,685⟩,
  ⟨[28,18,13,10],0x1,0x0,691⟩,
  ⟨[28,18,14,9],0x1,0x0,699⟩,
  ⟨[28,18,15,8],0x1,0x0,708⟩]
def gateData160 : Array RowGate := #[
  ⟨[28,18,16,7],0x1,0x0,718⟩,
  ⟨[28,18,17,6],0x1,0x0,729⟩,
  ⟨[28,18,18,5],0x1,0x0,741⟩,
  ⟨[28,19,11,11],0x1,0x0,762⟩,
  ⟨[28,19,12,10],0x1,0x0,767⟩,
  ⟨[28,19,13,9],0x1,0x0,773⟩,
  ⟨[28,19,14,8],0x1,0x0,781⟩,
  ⟨[28,19,15,7],0x1,0x0,790⟩,
  ⟨[28,19,16,6],0x1,0x0,800⟩,
  ⟨[28,19,17,5],0x1,0x0,810⟩,
  ⟨[28,19,18,4],0x1,0x0,820⟩,
  ⟨[28,20,11,10],0x1,0x0,848⟩,
  ⟨[28,20,12,9],0x1,0x0,853⟩,
  ⟨[28,20,13,8],0x1,0x0,859⟩,
  ⟨[28,20,14,7],0x1,0x0,867⟩,
  ⟨[28,20,15,6],0x1,0x0,876⟩]
def gateData161 : Array RowGate := #[
  ⟨[28,20,16,5],0x1,0x0,885⟩,
  ⟨[28,21,10,10],0x1,0x0,928⟩,
  ⟨[28,21,11,9],0x1,0x0,931⟩,
  ⟨[28,21,12,8],0x1,0x0,936⟩,
  ⟨[28,21,13,7],0x1,0x0,942⟩,
  ⟨[28,21,14,6],0x1,0x0,950⟩,
  ⟨[28,21,15,5],0x1,0x0,958⟩,
  ⟨[28,22,10,9],0x1,0x0,1001⟩,
  ⟨[28,22,11,8],0x1,0x0,1004⟩,
  ⟨[28,22,12,7],0x1,0x0,1009⟩,
  ⟨[28,22,13,6],0x1,0x0,1015⟩,
  ⟨[28,22,14,5],0x1,0x0,1022⟩,
  ⟨[28,23,9,9],0x1,0x0,1055⟩,
  ⟨[28,23,10,8],0x1,0x0,1057⟩,
  ⟨[28,23,11,7],0x1,0x0,1060⟩,
  ⟨[28,23,12,6],0x1,0x0,1065⟩]
def gateData162 : Array RowGate := #[
  ⟨[28,24,9,8],0x1,0x0,1094⟩,
  ⟨[28,24,10,7],0x1,0x0,1096⟩,
  ⟨[29,14,13,13],0x1,0x0,475⟩,
  ⟨[29,14,14,12],0x1,0x0,483⟩,
  ⟨[29,15,13,12],0x1,0x0,510⟩,
  ⟨[29,15,14,11],0x1,0x0,518⟩,
  ⟨[29,15,15,10],0x1,0x0,527⟩,
  ⟨[29,16,12,12],0x1,0x0,553⟩,
  ⟨[29,16,13,11],0x1,0x0,559⟩,
  ⟨[29,16,14,10],0x1,0x0,567⟩,
  ⟨[29,16,15,9],0x1,0x0,576⟩,
  ⟨[29,16,16,8],0x1,0x0,586⟩,
  ⟨[29,17,12,11],0x1,0x0,613⟩,
  ⟨[29,17,13,10],0x1,0x0,619⟩,
  ⟨[29,17,14,9],0x1,0x0,627⟩,
  ⟨[29,17,15,8],0x1,0x0,636⟩]
def gateData163 : Array RowGate := #[
  ⟨[29,17,16,7],0x1,0x0,646⟩,
  ⟨[29,17,17,6],0x1,0x0,657⟩,
  ⟨[29,18,11,11],0x1,0x0,679⟩,
  ⟨[29,18,12,10],0x1,0x0,684⟩,
  ⟨[29,18,13,9],0x1,0x0,690⟩,
  ⟨[29,18,14,8],0x1,0x0,698⟩,
  ⟨[29,18,15,7],0x1,0x0,707⟩,
  ⟨[29,18,16,6],0x1,0x0,717⟩,
  ⟨[29,18,17,5],0x1,0x0,728⟩,
  ⟨[29,18,18,4],0x1,0x0,740⟩,
  ⟨[29,19,11,10],0x1,0x0,761⟩,
  ⟨[29,19,12,9],0x1,0x0,766⟩,
  ⟨[29,19,13,8],0x1,0x0,772⟩,
  ⟨[29,19,14,7],0x1,0x0,780⟩,
  ⟨[29,19,15,6],0x1,0x0,789⟩,
  ⟨[29,19,16,5],0x1,0x0,799⟩]
def gateData164 : Array RowGate := #[
  ⟨[29,20,10,10],0x1,0x0,844⟩,
  ⟨[29,20,11,9],0x1,0x0,847⟩,
  ⟨[29,20,12,8],0x1,0x0,852⟩,
  ⟨[29,20,13,7],0x1,0x0,858⟩,
  ⟨[29,20,14,6],0x1,0x0,866⟩,
  ⟨[29,20,15,5],0x1,0x0,875⟩,
  ⟨[29,21,10,9],0x1,0x0,927⟩,
  ⟨[29,21,11,8],0x1,0x0,930⟩,
  ⟨[29,21,12,7],0x1,0x0,935⟩,
  ⟨[29,21,13,6],0x1,0x0,941⟩,
  ⟨[29,21,14,5],0x1,0x0,949⟩,
  ⟨[29,22,9,9],0x1,0x0,998⟩,
  ⟨[29,22,10,8],0x1,0x0,1000⟩,
  ⟨[29,22,11,7],0x1,0x0,1003⟩,
  ⟨[29,22,12,6],0x1,0x0,1008⟩,
  ⟨[29,23,9,8],0x1,0x0,1054⟩]
def gateData165 : Array RowGate := #[
  ⟨[29,23,10,7],0x1,0x0,1056⟩,
  ⟨[30,13,13,13],0x1,0x0,447⟩,
  ⟨[30,14,13,12],0x1,0x0,474⟩,
  ⟨[30,14,14,11],0x1,0x0,482⟩,
  ⟨[30,15,12,12],0x1,0x0,503⟩,
  ⟨[30,15,13,11],0x1,0x0,509⟩,
  ⟨[30,15,14,10],0x1,0x0,517⟩,
  ⟨[30,15,15,9],0x1,0x0,526⟩,
  ⟨[30,16,12,11],0x1,0x0,552⟩,
  ⟨[30,16,13,10],0x1,0x0,558⟩,
  ⟨[30,16,14,9],0x1,0x0,566⟩,
  ⟨[30,16,15,8],0x1,0x0,575⟩,
  ⟨[30,16,16,7],0x1,0x0,585⟩,
  ⟨[30,17,11,11],0x1,0x0,607⟩,
  ⟨[30,17,12,10],0x1,0x0,612⟩,
  ⟨[30,17,13,9],0x1,0x0,618⟩]
def gateData166 : Array RowGate := #[
  ⟨[30,17,14,8],0x1,0x0,626⟩,
  ⟨[30,17,15,7],0x1,0x0,635⟩,
  ⟨[30,17,16,6],0x1,0x0,645⟩,
  ⟨[30,17,17,5],0x1,0x0,656⟩,
  ⟨[30,18,11,10],0x1,0x0,678⟩,
  ⟨[30,18,12,9],0x1,0x0,683⟩,
  ⟨[30,18,13,8],0x1,0x0,689⟩,
  ⟨[30,18,14,7],0x1,0x0,697⟩,
  ⟨[30,18,15,6],0x1,0x0,706⟩,
  ⟨[30,18,16,5],0x1,0x0,716⟩,
  ⟨[30,19,10,10],0x1,0x0,757⟩,
  ⟨[30,19,11,9],0x1,0x0,760⟩,
  ⟨[30,19,12,8],0x1,0x0,765⟩,
  ⟨[30,19,13,7],0x1,0x0,771⟩,
  ⟨[30,19,14,6],0x1,0x0,779⟩,
  ⟨[30,19,15,5],0x1,0x0,788⟩]
def gateData167 : Array RowGate := #[
  ⟨[30,20,10,9],0x1,0x0,843⟩,
  ⟨[30,20,11,8],0x1,0x0,846⟩,
  ⟨[30,20,12,7],0x1,0x0,851⟩,
  ⟨[30,20,13,6],0x1,0x0,857⟩,
  ⟨[30,20,14,5],0x1,0x0,865⟩,
  ⟨[30,21,9,9],0x1,0x0,924⟩,
  ⟨[30,21,10,8],0x1,0x0,926⟩,
  ⟨[30,21,11,7],0x1,0x0,929⟩,
  ⟨[30,21,12,6],0x1,0x0,934⟩,
  ⟨[30,22,9,8],0x1,0x0,997⟩,
  ⟨[30,22,10,7],0x1,0x0,999⟩,
  ⟨[31,13,13,12],0x1,0x0,446⟩,
  ⟨[31,14,12,12],0x1,0x0,467⟩,
  ⟨[31,14,13,11],0x1,0x0,473⟩,
  ⟨[31,14,14,10],0x1,0x0,481⟩,
  ⟨[31,15,12,11],0x1,0x0,502⟩]
def gateData168 : Array RowGate := #[
  ⟨[31,15,13,10],0x1,0x0,508⟩,
  ⟨[31,15,14,9],0x1,0x0,516⟩,
  ⟨[31,15,15,8],0x1,0x0,525⟩,
  ⟨[31,16,11,11],0x1,0x0,546⟩,
  ⟨[31,16,12,10],0x1,0x0,551⟩,
  ⟨[31,16,13,9],0x1,0x0,557⟩,
  ⟨[31,16,14,8],0x1,0x0,565⟩,
  ⟨[31,16,15,7],0x1,0x0,574⟩,
  ⟨[31,16,16,6],0x1,0x0,584⟩,
  ⟨[31,17,11,10],0x1,0x0,606⟩,
  ⟨[31,17,12,9],0x1,0x0,611⟩,
  ⟨[31,17,13,8],0x1,0x0,617⟩,
  ⟨[31,17,14,7],0x1,0x0,625⟩,
  ⟨[31,17,15,6],0x1,0x0,634⟩,
  ⟨[31,17,16,5],0x1,0x0,644⟩,
  ⟨[31,18,10,10],0x1,0x0,674⟩]
def gateData169 : Array RowGate := #[
  ⟨[31,18,11,9],0x1,0x0,677⟩,
  ⟨[31,18,12,8],0x1,0x0,682⟩,
  ⟨[31,18,13,7],0x1,0x0,688⟩,
  ⟨[31,18,14,6],0x1,0x0,696⟩,
  ⟨[31,18,15,5],0x1,0x0,705⟩,
  ⟨[31,19,10,9],0x1,0x0,756⟩,
  ⟨[31,19,11,8],0x1,0x0,759⟩,
  ⟨[31,19,12,7],0x1,0x0,764⟩,
  ⟨[31,19,13,6],0x1,0x0,770⟩,
  ⟨[31,19,14,5],0x1,0x0,778⟩,
  ⟨[31,20,9,9],0x1,0x0,840⟩,
  ⟨[31,20,10,8],0x1,0x0,842⟩,
  ⟨[31,20,11,7],0x1,0x0,845⟩,
  ⟨[31,20,12,6],0x1,0x0,850⟩,
  ⟨[31,21,9,8],0x1,0x0,923⟩,
  ⟨[31,21,10,7],0x1,0x0,925⟩]
def gateData170 : Array RowGate := #[
  ⟨[32,13,12,12],0x1,0x0,439⟩,
  ⟨[32,13,13,11],0x1,0x0,445⟩,
  ⟨[32,14,12,11],0x1,0x0,466⟩,
  ⟨[32,14,13,10],0x1,0x0,472⟩,
  ⟨[32,14,14,9],0x1,0x0,480⟩,
  ⟨[32,15,11,11],0x1,0x0,496⟩,
  ⟨[32,15,12,10],0x1,0x0,501⟩,
  ⟨[32,15,13,9],0x1,0x0,507⟩,
  ⟨[32,15,14,8],0x1,0x0,515⟩,
  ⟨[32,15,15,7],0x1,0x0,524⟩,
  ⟨[32,16,11,10],0x1,0x0,545⟩,
  ⟨[32,16,12,9],0x1,0x0,550⟩,
  ⟨[32,16,13,8],0x1,0x0,556⟩,
  ⟨[32,16,14,7],0x1,0x0,564⟩,
  ⟨[32,16,15,6],0x1,0x0,573⟩,
  ⟨[32,16,16,5],0x1,0x0,583⟩]
def gateData171 : Array RowGate := #[
  ⟨[32,17,10,10],0x1,0x0,602⟩,
  ⟨[32,17,11,9],0x1,0x0,605⟩,
  ⟨[32,17,12,8],0x1,0x0,610⟩,
  ⟨[32,17,13,7],0x1,0x0,616⟩,
  ⟨[32,17,14,6],0x1,0x0,624⟩,
  ⟨[32,17,15,5],0x1,0x0,633⟩,
  ⟨[32,18,10,9],0x1,0x0,673⟩,
  ⟨[32,18,11,8],0x1,0x0,676⟩,
  ⟨[32,18,12,7],0x1,0x0,681⟩,
  ⟨[32,18,13,6],0x1,0x0,687⟩,
  ⟨[32,18,14,5],0x1,0x0,695⟩,
  ⟨[32,19,9,9],0x1,0x0,753⟩,
  ⟨[32,19,10,8],0x1,0x0,755⟩,
  ⟨[32,19,11,7],0x1,0x0,758⟩,
  ⟨[32,19,12,6],0x1,0x0,763⟩,
  ⟨[32,20,9,8],0x1,0x0,839⟩]
def gateData172 : Array RowGate := #[
  ⟨[32,20,10,7],0x1,0x0,841⟩,
  ⟨[33,12,12,12],0x1,0x0,416⟩,
  ⟨[33,13,12,11],0x1,0x0,438⟩,
  ⟨[33,13,13,10],0x1,0x0,444⟩,
  ⟨[33,14,11,11],0x1,0x0,460⟩,
  ⟨[33,14,12,10],0x1,0x0,465⟩,
  ⟨[33,14,13,9],0x1,0x0,471⟩,
  ⟨[33,14,14,8],0x1,0x0,479⟩,
  ⟨[33,15,11,10],0x1,0x0,495⟩,
  ⟨[33,15,12,9],0x1,0x0,500⟩,
  ⟨[33,15,13,8],0x1,0x0,506⟩,
  ⟨[33,15,14,7],0x1,0x0,514⟩,
  ⟨[33,15,15,6],0x1,0x0,523⟩,
  ⟨[33,16,10,10],0x1,0x0,541⟩,
  ⟨[33,16,11,9],0x1,0x0,544⟩,
  ⟨[33,16,12,8],0x1,0x0,549⟩]
def gateData173 : Array RowGate := #[
  ⟨[33,16,13,7],0x1,0x0,555⟩,
  ⟨[33,16,14,6],0x1,0x0,563⟩,
  ⟨[33,16,15,5],0x1,0x0,572⟩,
  ⟨[33,17,10,9],0x1,0x0,601⟩,
  ⟨[33,17,11,8],0x1,0x0,604⟩,
  ⟨[33,17,12,7],0x1,0x0,609⟩,
  ⟨[33,17,13,6],0x1,0x0,615⟩,
  ⟨[33,17,14,5],0x1,0x0,623⟩,
  ⟨[33,18,9,9],0x1,0x0,670⟩,
  ⟨[33,18,10,8],0x1,0x0,672⟩,
  ⟨[33,18,11,7],0x1,0x0,675⟩,
  ⟨[33,18,12,6],0x1,0x0,680⟩,
  ⟨[33,19,9,8],0x1,0x0,752⟩,
  ⟨[33,19,10,7],0x1,0x0,754⟩,
  ⟨[34,12,12,11],0x1,0x0,415⟩,
  ⟨[34,13,11,11],0x1,0x0,432⟩]
def gateData174 : Array RowGate := #[
  ⟨[34,13,12,10],0x1,0x0,437⟩,
  ⟨[34,13,13,9],0x1,0x0,443⟩,
  ⟨[34,14,11,10],0x1,0x0,459⟩,
  ⟨[34,14,12,9],0x1,0x0,464⟩,
  ⟨[34,14,13,8],0x1,0x0,470⟩,
  ⟨[34,14,14,7],0x1,0x0,478⟩,
  ⟨[34,15,10,10],0x1,0x0,491⟩,
  ⟨[34,15,11,9],0x1,0x0,494⟩,
  ⟨[34,15,12,8],0x1,0x0,499⟩,
  ⟨[34,15,13,7],0x1,0x0,505⟩,
  ⟨[34,15,14,6],0x1,0x0,513⟩,
  ⟨[34,15,15,5],0x1,0x0,522⟩,
  ⟨[34,16,10,9],0x1,0x0,540⟩,
  ⟨[34,16,11,8],0x1,0x0,543⟩,
  ⟨[34,16,12,7],0x1,0x0,548⟩,
  ⟨[34,16,13,6],0x1,0x0,554⟩]
def gateData175 : Array RowGate := #[
  ⟨[34,16,14,5],0x1,0x0,562⟩,
  ⟨[34,17,9,9],0x1,0x0,598⟩,
  ⟨[34,17,10,8],0x1,0x0,600⟩,
  ⟨[34,17,11,7],0x1,0x0,603⟩,
  ⟨[34,17,12,6],0x1,0x0,608⟩,
  ⟨[34,18,9,8],0x1,0x0,669⟩,
  ⟨[34,18,10,7],0x1,0x0,671⟩,
  ⟨[35,12,11,11],0x1,0x0,409⟩,
  ⟨[35,12,12,10],0x1,0x0,414⟩,
  ⟨[35,13,11,10],0x1,0x0,431⟩,
  ⟨[35,13,12,9],0x1,0x0,436⟩,
  ⟨[35,13,13,8],0x1,0x0,442⟩,
  ⟨[35,14,10,10],0x1,0x0,455⟩,
  ⟨[35,14,11,9],0x1,0x0,458⟩,
  ⟨[35,14,12,8],0x1,0x0,463⟩,
  ⟨[35,14,13,7],0x1,0x0,469⟩]
def gateData176 : Array RowGate := #[
  ⟨[35,14,14,6],0x1,0x0,477⟩,
  ⟨[35,15,10,9],0x1,0x0,490⟩,
  ⟨[35,15,11,8],0x1,0x0,493⟩,
  ⟨[35,15,12,7],0x1,0x0,498⟩,
  ⟨[35,15,13,6],0x1,0x0,504⟩,
  ⟨[35,15,14,5],0x1,0x0,512⟩,
  ⟨[35,16,9,9],0x1,0x0,537⟩,
  ⟨[35,16,10,8],0x1,0x0,539⟩,
  ⟨[35,16,11,7],0x1,0x0,542⟩,
  ⟨[35,16,12,6],0x1,0x0,547⟩,
  ⟨[35,17,9,8],0x1,0x0,597⟩,
  ⟨[35,17,10,7],0x1,0x0,599⟩,
  ⟨[36,11,11,11],0x1,0x0,391⟩,
  ⟨[36,12,11,10],0x1,0x0,408⟩,
  ⟨[36,12,12,9],0x1,0x0,413⟩,
  ⟨[36,13,10,10],0x1,0x0,426⟩]
def gateData177 : Array RowGate := #[
  ⟨[36,13,11,9],0x1,0x0,430⟩,
  ⟨[36,13,12,8],0x1,0x0,435⟩,
  ⟨[36,13,13,7],0x1,0x0,441⟩,
  ⟨[36,14,10,9],0x1,0x0,454⟩,
  ⟨[36,14,11,8],0x1,0x0,457⟩,
  ⟨[36,14,12,7],0x1,0x0,462⟩,
  ⟨[36,14,13,6],0x1,0x0,468⟩,
  ⟨[36,14,14,5],0x1,0x0,476⟩,
  ⟨[36,15,9,9],0x1,0x0,487⟩,
  ⟨[36,15,10,8],0x1,0x0,489⟩,
  ⟨[36,15,11,7],0x1,0x0,492⟩,
  ⟨[36,15,12,6],0x1,0x0,497⟩,
  ⟨[36,16,9,8],0x1,0x0,536⟩,
  ⟨[36,16,10,7],0x1,0x0,538⟩,
  ⟨[37,11,11,10],0x1,0x0,390⟩,
  ⟨[37,12,10,10],0x1,0x0,404⟩]
def gateData178 : Array RowGate := #[
  ⟨[37,12,11,9],0x1,0x0,407⟩,
  ⟨[37,12,12,8],0x1,0x0,412⟩,
  ⟨[37,13,10,9],0x1,0x0,425⟩,
  ⟨[37,13,11,8],0x1,0x0,429⟩,
  ⟨[37,13,12,7],0x1,0x0,434⟩,
  ⟨[37,13,13,6],0x1,0x0,440⟩,
  ⟨[37,14,9,9],0x1,0x0,451⟩,
  ⟨[37,14,10,8],0x1,0x0,453⟩,
  ⟨[37,14,11,7],0x1,0x0,456⟩,
  ⟨[37,14,12,6],0x1,0x0,461⟩,
  ⟨[37,15,9,8],0x1,0x0,486⟩,
  ⟨[37,15,10,7],0x1,0x0,488⟩,
  ⟨[38,11,10,10],0x1,0x0,385⟩,
  ⟨[38,11,11,9],0x1,0x0,389⟩,
  ⟨[38,12,10,9],0x1,0x0,403⟩,
  ⟨[38,12,11,8],0x1,0x0,406⟩]
def gateData179 : Array RowGate := #[
  ⟨[38,12,12,7],0x1,0x0,411⟩,
  ⟨[38,13,9,9],0x1,0x0,422⟩,
  ⟨[38,13,10,8],0x1,0x0,424⟩,
  ⟨[38,13,11,7],0x1,0x0,428⟩,
  ⟨[38,13,12,6],0x1,0x0,433⟩,
  ⟨[38,14,9,8],0x1,0x0,450⟩,
  ⟨[38,14,10,7],0x1,0x0,452⟩,
  ⟨[39,10,10,10],0x1,0x0,375⟩,
  ⟨[39,11,10,9],0x1,0x0,384⟩,
  ⟨[39,11,11,8],0x1,0x0,388⟩,
  ⟨[39,12,9,9],0x1,0x0,400⟩,
  ⟨[39,12,10,8],0x1,0x0,402⟩,
  ⟨[39,12,11,7],0x1,0x0,405⟩,
  ⟨[39,12,12,6],0x1,0x0,410⟩,
  ⟨[39,13,9,8],0x1,0x0,421⟩,
  ⟨[39,13,10,7],0x1,0x0,423⟩]
def gateData180 : Array RowGate := #[
  ⟨[40,10,10,9],0x1,0x0,374⟩,
  ⟨[40,11,9,9],0x1,0x0,381⟩,
  ⟨[40,11,10,8],0x1,0x0,383⟩,
  ⟨[40,11,11,7],0x1,0x0,387⟩,
  ⟨[40,12,9,8],0x1,0x0,399⟩,
  ⟨[40,12,10,7],0x1,0x0,401⟩,
  ⟨[41,10,9,9],0x1,0x0,371⟩,
  ⟨[41,10,10,8],0x1,0x0,373⟩,
  ⟨[41,11,9,8],0x1,0x0,380⟩,
  ⟨[41,11,10,7],0x1,0x0,382⟩,
  ⟨[42,9,9,9],0x1,0x0,363⟩,
  ⟨[42,10,9,8],0x1,0x0,370⟩,
  ⟨[42,10,10,7],0x1,0x0,372⟩,
  ⟨[43,9,9,8],0x1,0x0,362⟩,
  ⟨[5,14,16,16,18],0x1,0x0,1661⟩,
  ⟨[5,14,16,17,17],0x1,0x0,1662⟩]
def gateData181 : Array RowGate := #[
  ⟨[5,15,15,15,19],0x1,0x0,1792⟩,
  ⟨[5,15,15,16,18],0x1,0x0,1793⟩,
  ⟨[5,15,15,17,17],0x1,0x0,1794⟩,
  ⟨[9,9,9,9,8],0x1,0x0,1407⟩,
  ⟨[9,9,9,9,9],0x2,0x200,1408⟩,
  ⟨[9,9,9,10,14],0x2,0x300,1409⟩,
  ⟨[9,9,9,10,15],0x2,0x300,1410⟩,
  ⟨[9,9,9,11,14],0x2,0x300,1411⟩,
  ⟨[9,9,9,12,12],0x2,0x300,1412⟩,
  ⟨[9,9,9,12,13],0x2,0x300,1413⟩,
  ⟨[9,9,9,13,11],0x2,0x300,1414⟩,
  ⟨[9,9,10,10,14],0x2,0x300,1415⟩,
  ⟨[9,9,10,12,12],0x2,0x300,1416⟩,
  ⟨[9,9,13,10,11],0x2,0x300,1417⟩,
  ⟨[9,10,13,13,16],0x1,0x0,1429⟩,
  ⟨[9,10,13,14,15],0x1,0x0,1430⟩]
def gateData182 : Array RowGate := #[
  ⟨[10,9,9,9,8],0x1,0x0,1407⟩,
  ⟨[10,9,9,9,9],0x2,0x200,1408⟩,
  ⟨[10,10,9,9,8],0x2,0x300,1418⟩,
  ⟨[10,10,9,9,9],0x2,0x300,1419⟩,
  ⟨[10,10,10,9,8],0x1,0x0,1420⟩,
  ⟨[10,10,10,9,9],0x1,0x0,1421⟩,
  ⟨[10,10,10,10,7],0x1,0x0,1422⟩,
  ⟨[10,10,10,10,8],0x1,0x0,1423⟩,
  ⟨[10,10,10,10,9],0x2,0x200,1424⟩,
  ⟨[10,10,10,10,10],0x1,0x0,1425⟩,
  ⟨[10,10,10,10,11],0x2,0x300,1426⟩,
  ⟨[10,10,10,10,12],0x2,0x300,1427⟩,
  ⟨[10,10,11,10,11],0x2,0x300,1428⟩,
  ⟨[10,10,13,13,16],0x1,0x0,1429⟩,
  ⟨[10,10,13,14,15],0x1,0x0,1430⟩,
  ⟨[10,11,11,11,19],0x1,0x0,1450⟩]
def gateData183 : Array RowGate := #[
  ⟨[10,11,11,12,18],0x1,0x0,1451⟩,
  ⟨[10,11,11,13,17],0x1,0x0,1453⟩,
  ⟨[10,11,11,14,16],0x1,0x0,1455⟩,
  ⟨[10,11,11,15,15],0x1,0x0,1456⟩,
  ⟨[10,11,12,13,16],0x1,0x0,1458⟩,
  ⟨[10,11,12,14,15],0x1,0x0,1459⟩,
  ⟨[10,13,13,13,13],0x1,0x0,1562⟩,
  ⟨[11,9,9,9,8],0x2,0x200,1407⟩,
  ⟨[11,9,9,9,9],0x2,0x200,1408⟩,
  ⟨[11,10,9,9,8],0x2,0x300,1418⟩,
  ⟨[11,10,9,9,9],0x1,0x0,1419⟩,
  ⟨[11,10,10,9,8],0x1,0x0,1420⟩,
  ⟨[11,10,10,9,9],0x1,0x0,1421⟩,
  ⟨[11,10,10,10,7],0x1,0x0,1422⟩,
  ⟨[11,10,10,10,8],0x1,0x0,1423⟩,
  ⟨[11,10,10,10,9],0x1,0x0,1424⟩]
def gateData184 : Array RowGate := #[
  ⟨[11,10,10,10,10],0x1,0x0,1425⟩,
  ⟨[11,11,9,9,8],0x1,0x0,1431⟩,
  ⟨[11,11,9,9,9],0x1,0x0,1432⟩,
  ⟨[11,11,10,9,8],0x1,0x0,1433⟩,
  ⟨[11,11,10,9,9],0x1,0x0,1434⟩,
  ⟨[11,11,10,10,7],0x1,0x0,1435⟩,
  ⟨[11,11,10,10,8],0x1,0x0,1436⟩,
  ⟨[11,11,10,10,9],0x1,0x0,1437⟩,
  ⟨[11,11,10,10,10],0x1,0x0,1438⟩,
  ⟨[11,11,11,9,8],0x1,0x0,1439⟩,
  ⟨[11,11,11,9,9],0x1,0x0,1440⟩,
  ⟨[11,11,11,10,8],0x1,0x0,1442⟩,
  ⟨[11,11,11,10,9],0x1,0x0,1443⟩,
  ⟨[11,11,11,10,10],0x1,0x0,1444⟩,
  ⟨[11,11,11,11,7],0x1,0x0,1445⟩,
  ⟨[11,11,11,11,8],0x1,0x0,1446⟩]
def gateData185 : Array RowGate := #[
  ⟨[11,11,11,11,9],0x1,0x0,1447⟩,
  ⟨[11,11,11,11,10],0x1,0x0,1448⟩,
  ⟨[11,11,11,11,11],0x1,0x0,1449⟩,
  ⟨[11,11,11,13,16],0x1,0x0,1452⟩,
  ⟨[11,11,11,14,15],0x1,0x0,1454⟩,
  ⟨[11,11,12,12,12],0x1,0x0,1457⟩,
  ⟨[11,12,12,12,15],0x1,0x0,1497⟩,
  ⟨[11,12,12,13,14],0x1,0x0,1498⟩,
  ⟨[11,12,13,13,13],0x1,0x0,1499⟩,
  ⟨[12,9,9,9,8],0x1,0x0,1407⟩,
  ⟨[12,9,9,9,9],0x1,0x0,1408⟩,
  ⟨[12,10,9,9,8],0x1,0x0,1418⟩,
  ⟨[12,10,9,9,9],0x1,0x0,1419⟩,
  ⟨[12,10,10,9,8],0x1,0x0,1420⟩,
  ⟨[12,10,10,9,9],0x1,0x0,1421⟩,
  ⟨[12,10,10,10,7],0x1,0x0,1422⟩]
def gateData186 : Array RowGate := #[
  ⟨[12,10,10,10,8],0x1,0x0,1423⟩,
  ⟨[12,10,10,10,9],0x1,0x0,1424⟩,
  ⟨[12,10,10,10,10],0x1,0x0,1425⟩,
  ⟨[12,11,9,9,8],0x1,0x0,1431⟩,
  ⟨[12,11,9,9,9],0x1,0x0,1432⟩,
  ⟨[12,11,10,9,8],0x1,0x0,1433⟩,
  ⟨[12,11,10,9,9],0x1,0x0,1434⟩,
  ⟨[12,11,10,10,7],0x1,0x0,1435⟩,
  ⟨[12,11,10,10,8],0x1,0x0,1436⟩,
  ⟨[12,11,10,10,9],0x1,0x0,1437⟩,
  ⟨[12,11,10,10,10],0x1,0x0,1438⟩,
  ⟨[12,11,11,9,8],0x1,0x0,1439⟩,
  ⟨[12,11,11,9,9],0x1,0x0,1440⟩,
  ⟨[12,11,11,10,8],0x1,0x0,1442⟩,
  ⟨[12,11,11,10,9],0x1,0x0,1443⟩,
  ⟨[12,11,11,10,10],0x1,0x0,1444⟩]
def gateData187 : Array RowGate := #[
  ⟨[12,11,11,11,7],0x1,0x0,1445⟩,
  ⟨[12,11,11,11,8],0x1,0x0,1446⟩,
  ⟨[12,11,11,11,9],0x1,0x0,1447⟩,
  ⟨[12,11,11,11,10],0x1,0x0,1448⟩,
  ⟨[12,11,11,11,11],0x1,0x0,1449⟩,
  ⟨[12,12,9,9,8],0x1,0x0,1460⟩,
  ⟨[12,12,9,9,9],0x1,0x0,1461⟩,
  ⟨[12,12,10,9,8],0x1,0x0,1462⟩,
  ⟨[12,12,10,9,9],0x1,0x0,1463⟩,
  ⟨[12,12,10,10,7],0x1,0x0,1464⟩,
  ⟨[12,12,10,10,8],0x1,0x0,1465⟩,
  ⟨[12,12,10,10,9],0x1,0x0,1466⟩,
  ⟨[12,12,10,10,10],0x1,0x0,1467⟩,
  ⟨[12,12,11,9,8],0x1,0x0,1468⟩,
  ⟨[12,12,11,9,9],0x1,0x0,1469⟩,
  ⟨[12,12,11,10,7],0x1,0x0,1470⟩]
def gateData188 : Array RowGate := #[
  ⟨[12,12,11,10,8],0x1,0x0,1471⟩,
  ⟨[12,12,11,10,9],0x1,0x0,1472⟩,
  ⟨[12,12,11,10,10],0x1,0x0,1473⟩,
  ⟨[12,12,11,11,7],0x1,0x0,1474⟩,
  ⟨[12,12,11,11,8],0x1,0x0,1475⟩,
  ⟨[12,12,11,11,9],0x1,0x0,1476⟩,
  ⟨[12,12,11,11,10],0x1,0x0,1477⟩,
  ⟨[12,12,12,9,8],0x1,0x0,1479⟩,
  ⟨[12,12,12,9,9],0x1,0x0,1480⟩,
  ⟨[12,12,12,10,7],0x1,0x0,1481⟩,
  ⟨[12,12,12,10,8],0x1,0x0,1482⟩,
  ⟨[12,12,12,10,9],0x1,0x0,1483⟩,
  ⟨[12,12,12,10,10],0x1,0x0,1484⟩,
  ⟨[12,12,12,11,8],0x1,0x0,1486⟩,
  ⟨[12,12,12,11,9],0x1,0x0,1487⟩,
  ⟨[12,12,12,11,10],0x1,0x0,1488⟩]
def gateData189 : Array RowGate := #[
  ⟨[12,12,12,12,7],0x1,0x0,1491⟩,
  ⟨[12,12,12,12,8],0x1,0x0,1492⟩,
  ⟨[12,12,12,12,12],0x1,0x0,1496⟩,
  ⟨[12,12,12,12,15],0x1,0x0,1497⟩,
  ⟨[12,12,12,13,14],0x1,0x0,1498⟩,
  ⟨[12,12,13,13,13],0x1,0x0,1499⟩,
  ⟨[13,9,9,9,8],0x1,0x0,1407⟩,
  ⟨[13,9,9,9,9],0x1,0x0,1408⟩,
  ⟨[13,10,9,9,8],0x1,0x0,1418⟩,
  ⟨[13,10,9,9,9],0x1,0x0,1419⟩,
  ⟨[13,10,10,9,8],0x1,0x0,1420⟩,
  ⟨[13,10,10,9,9],0x1,0x0,1421⟩,
  ⟨[13,10,10,10,7],0x1,0x0,1422⟩,
  ⟨[13,10,10,10,8],0x1,0x0,1423⟩,
  ⟨[13,10,10,10,9],0x1,0x0,1424⟩,
  ⟨[13,10,10,10,10],0x1,0x0,1425⟩]
def gateData190 : Array RowGate := #[
  ⟨[13,11,9,9,8],0x1,0x0,1431⟩,
  ⟨[13,11,9,9,9],0x1,0x0,1432⟩,
  ⟨[13,11,10,9,8],0x1,0x0,1433⟩,
  ⟨[13,11,10,9,9],0x1,0x0,1434⟩,
  ⟨[13,11,10,10,7],0x1,0x0,1435⟩,
  ⟨[13,11,10,10,8],0x1,0x0,1436⟩,
  ⟨[13,11,10,10,9],0x1,0x0,1437⟩,
  ⟨[13,11,10,10,10],0x1,0x0,1438⟩,
  ⟨[13,11,11,9,8],0x1,0x0,1439⟩,
  ⟨[13,11,11,9,9],0x1,0x0,1440⟩,
  ⟨[13,11,11,10,8],0x1,0x0,1442⟩,
  ⟨[13,11,11,10,9],0x1,0x0,1443⟩,
  ⟨[13,11,11,10,10],0x1,0x0,1444⟩,
  ⟨[13,11,11,11,8],0x1,0x0,1446⟩,
  ⟨[13,11,11,11,9],0x1,0x0,1447⟩,
  ⟨[13,11,11,11,10],0x1,0x0,1448⟩]
def gateData191 : Array RowGate := #[
  ⟨[13,12,9,9,8],0x1,0x0,1460⟩,
  ⟨[13,12,9,9,9],0x1,0x0,1461⟩,
  ⟨[13,12,10,9,8],0x1,0x0,1462⟩,
  ⟨[13,12,10,9,9],0x1,0x0,1463⟩,
  ⟨[13,12,10,10,7],0x1,0x0,1464⟩,
  ⟨[13,12,10,10,8],0x1,0x0,1465⟩,
  ⟨[13,12,10,10,9],0x1,0x0,1466⟩,
  ⟨[13,12,10,10,10],0x1,0x0,1467⟩,
  ⟨[13,12,11,9,8],0x1,0x0,1468⟩,
  ⟨[13,12,11,9,9],0x1,0x0,1469⟩,
  ⟨[13,12,11,10,8],0x1,0x0,1471⟩,
  ⟨[13,12,11,10,9],0x1,0x0,1472⟩,
  ⟨[13,12,11,10,10],0x1,0x0,1473⟩,
  ⟨[13,12,11,11,7],0x1,0x0,1474⟩,
  ⟨[13,12,11,11,8],0x1,0x0,1475⟩,
  ⟨[13,12,11,11,9],0x1,0x0,1476⟩]
def gateData192 : Array RowGate := #[
  ⟨[13,12,12,9,8],0x1,0x0,1479⟩,
  ⟨[13,12,12,9,9],0x1,0x0,1480⟩,
  ⟨[13,12,12,10,7],0x1,0x0,1481⟩,
  ⟨[13,12,12,10,8],0x1,0x0,1482⟩,
  ⟨[13,12,12,10,9],0x1,0x0,1483⟩,
  ⟨[13,12,12,11,8],0x1,0x0,1486⟩,
  ⟨[13,12,12,12,7],0x1,0x0,1491⟩,
  ⟨[13,13,9,9,8],0x1,0x0,1500⟩,
  ⟨[13,13,9,9,9],0x1,0x0,1501⟩,
  ⟨[13,13,10,9,9],0x1,0x0,1503⟩,
  ⟨[13,13,10,10,8],0x1,0x0,1505⟩,
  ⟨[13,13,10,10,9],0x1,0x0,1506⟩,
  ⟨[13,13,10,10,10],0x1,0x0,1507⟩,
  ⟨[13,13,11,9,8],0x1,0x0,1508⟩,
  ⟨[13,13,11,9,9],0x1,0x0,1509⟩,
  ⟨[13,13,11,10,7],0x1,0x0,1510⟩]
def gateData193 : Array RowGate := #[
  ⟨[13,13,11,10,8],0x1,0x0,1511⟩,
  ⟨[13,13,11,10,9],0x1,0x0,1512⟩,
  ⟨[13,13,11,11,7],0x1,0x0,1514⟩,
  ⟨[13,13,11,11,8],0x1,0x0,1515⟩,
  ⟨[13,13,12,9,8],0x1,0x0,1519⟩,
  ⟨[13,13,12,9,9],0x1,0x0,1520⟩,
  ⟨[13,13,12,10,7],0x1,0x0,1521⟩,
  ⟨[13,13,12,10,8],0x1,0x0,1522⟩,
  ⟨[13,13,13,9,8],0x1,0x0,1537⟩,
  ⟨[14,9,9,9,8],0x1,0x0,1407⟩,
  ⟨[14,9,9,9,9],0x1,0x0,1408⟩,
  ⟨[14,10,9,9,8],0x1,0x0,1418⟩,
  ⟨[14,10,9,9,9],0x1,0x0,1419⟩,
  ⟨[14,10,10,9,8],0x1,0x0,1420⟩,
  ⟨[14,10,10,9,9],0x1,0x0,1421⟩,
  ⟨[14,10,10,10,7],0x1,0x0,1422⟩]
def gateData194 : Array RowGate := #[
  ⟨[14,10,10,10,8],0x1,0x0,1423⟩,
  ⟨[14,10,10,10,9],0x1,0x0,1424⟩,
  ⟨[14,10,10,10,10],0x1,0x0,1425⟩,
  ⟨[14,11,9,9,8],0x1,0x0,1431⟩,
  ⟨[14,11,9,9,9],0x1,0x0,1432⟩,
  ⟨[14,11,10,9,8],0x1,0x0,1433⟩,
  ⟨[14,11,10,9,9],0x1,0x0,1434⟩,
  ⟨[14,11,10,10,7],0x1,0x0,1435⟩,
  ⟨[14,11,10,10,8],0x1,0x0,1436⟩,
  ⟨[14,11,10,10,9],0x1,0x0,1437⟩,
  ⟨[14,11,10,10,10],0x1,0x0,1438⟩,
  ⟨[14,11,11,9,8],0x1,0x0,1439⟩,
  ⟨[14,11,11,9,9],0x1,0x0,1440⟩,
  ⟨[14,11,11,10,8],0x1,0x0,1442⟩,
  ⟨[14,11,11,10,9],0x1,0x0,1443⟩,
  ⟨[14,11,11,11,8],0x1,0x0,1446⟩]
def gateData195 : Array RowGate := #[
  ⟨[14,12,9,9,8],0x1,0x0,1460⟩,
  ⟨[14,12,9,9,9],0x1,0x0,1461⟩,
  ⟨[14,12,10,9,8],0x1,0x0,1462⟩,
  ⟨[14,12,10,9,9],0x1,0x0,1463⟩,
  ⟨[14,12,10,10,7],0x1,0x0,1464⟩,
  ⟨[14,12,10,10,8],0x1,0x0,1465⟩,
  ⟨[14,12,10,10,9],0x1,0x0,1466⟩,
  ⟨[14,12,11,9,8],0x1,0x0,1468⟩,
  ⟨[14,12,11,9,9],0x1,0x0,1469⟩,
  ⟨[14,12,11,10,8],0x1,0x0,1471⟩,
  ⟨[14,12,11,11,7],0x1,0x0,1474⟩,
  ⟨[14,12,12,9,8],0x1,0x0,1479⟩,
  ⟨[14,12,12,10,7],0x1,0x0,1481⟩,
  ⟨[14,13,9,9,8],0x1,0x0,1500⟩,
  ⟨[14,13,9,9,9],0x1,0x0,1501⟩,
  ⟨[14,13,10,9,9],0x1,0x0,1503⟩]
def gateData196 : Array RowGate := #[
  ⟨[14,13,10,10,8],0x1,0x0,1505⟩,
  ⟨[14,13,11,9,8],0x1,0x0,1508⟩,
  ⟨[14,13,11,10,7],0x1,0x0,1510⟩,
  ⟨[14,14,9,9,8],0x1,0x0,1563⟩,
  ⟨[14,14,9,9,9],0x1,0x0,1564⟩,
  ⟨[14,14,10,9,8],0x1,0x0,1565⟩,
  ⟨[14,14,10,10,7],0x1,0x0,1567⟩,
  ⟨[14,14,14,14,13],0x1,0x0,1660⟩,
  ⟨[15,9,9,9,8],0x1,0x0,1407⟩,
  ⟨[15,9,9,9,9],0x1,0x0,1408⟩,
  ⟨[15,10,9,9,8],0x1,0x0,1418⟩,
  ⟨[15,10,9,9,9],0x1,0x0,1419⟩,
  ⟨[15,10,10,9,8],0x1,0x0,1420⟩,
  ⟨[15,10,10,9,9],0x1,0x0,1421⟩,
  ⟨[15,10,10,10,7],0x1,0x0,1422⟩,
  ⟨[15,10,10,10,8],0x1,0x0,1423⟩]
def gateData197 : Array RowGate := #[
  ⟨[15,10,10,10,9],0x1,0x0,1424⟩,
  ⟨[15,11,9,9,8],0x1,0x0,1431⟩,
  ⟨[15,11,9,9,9],0x1,0x0,1432⟩,
  ⟨[15,11,10,9,8],0x1,0x0,1433⟩,
  ⟨[15,11,10,9,9],0x1,0x0,1434⟩,
  ⟨[15,11,10,10,7],0x1,0x0,1435⟩,
  ⟨[15,11,10,10,8],0x1,0x0,1436⟩,
  ⟨[15,11,11,9,8],0x1,0x0,1439⟩,
  ⟨[15,12,9,9,8],0x1,0x0,1460⟩,
  ⟨[15,12,9,9,9],0x1,0x0,1461⟩,
  ⟨[15,12,10,9,8],0x1,0x0,1462⟩,
  ⟨[15,12,10,10,7],0x1,0x0,1464⟩,
  ⟨[15,13,9,9,8],0x1,0x0,1500⟩,
  ⟨[15,14,14,13,13],0x1,0x0,1651⟩,
  ⟨[15,14,14,14,12],0x1,0x0,1659⟩,
  ⟨[15,15,13,13,13],0x1,0x0,1725⟩]
def gateData198 : Array RowGate := #[
  ⟨[15,15,14,13,12],0x1,0x0,1750⟩,
  ⟨[15,15,14,14,11],0x1,0x0,1757⟩,
  ⟨[15,15,15,12,12],0x1,0x0,1775⟩,
  ⟨[15,15,15,13,11],0x1,0x0,1781⟩,
  ⟨[15,15,15,14,10],0x1,0x0,1787⟩,
  ⟨[15,15,15,15,9],0x1,0x0,1791⟩,
  ⟨[16,9,9,9,8],0x1,0x0,1407⟩,
  ⟨[16,9,9,9,9],0x2,0x200,1408⟩,
  ⟨[16,10,9,9,8],0x1,0x0,1418⟩,
  ⟨[16,10,9,9,9],0x1,0x0,1419⟩,
  ⟨[16,10,10,9,8],0x1,0x0,1420⟩,
  ⟨[16,10,10,10,7],0x1,0x0,1422⟩,
  ⟨[16,11,9,9,8],0x1,0x0,1431⟩,
  ⟨[16,14,13,13,13],0x1,0x0,1625⟩,
  ⟨[16,14,14,13,12],0x1,0x0,1650⟩,
  ⟨[16,14,14,14,11],0x1,0x0,1658⟩]
def gateData199 : Array RowGate := #[
  ⟨[16,15,13,13,12],0x1,0x0,1724⟩,
  ⟨[16,15,14,12,12],0x1,0x0,1743⟩,
  ⟨[16,15,14,13,11],0x1,0x0,1749⟩,
  ⟨[16,15,14,14,10],0x1,0x0,1756⟩,
  ⟨[16,15,15,12,11],0x1,0x0,1774⟩,
  ⟨[16,15,15,13,10],0x1,0x0,1780⟩,
  ⟨[16,15,15,14,9],0x1,0x0,1786⟩,
  ⟨[16,15,15,15,8],0x1,0x0,1790⟩,
  ⟨[16,16,13,12,12],0x1,0x0,1849⟩,
  ⟨[16,16,13,13,11],0x1,0x0,1855⟩,
  ⟨[16,16,14,12,11],0x1,0x0,1872⟩,
  ⟨[16,16,14,13,10],0x1,0x0,1877⟩,
  ⟨[16,16,14,14,9],0x1,0x0,1882⟩,
  ⟨[16,16,15,11,11],0x1,0x0,1893⟩,
  ⟨[16,16,15,12,10],0x1,0x0,1898⟩,
  ⟨[16,16,15,13,9],0x1,0x0,1902⟩]
def gateData200 : Array RowGate := #[
  ⟨[16,16,15,14,8],0x1,0x0,1906⟩,
  ⟨[16,16,15,15,7],0x1,0x0,1908⟩,
  ⟨[16,16,16,11,10],0x1,0x0,1918⟩,
  ⟨[16,16,16,12,9],0x1,0x0,1922⟩,
  ⟨[16,16,16,13,8],0x1,0x0,1925⟩,
  ⟨[16,16,16,14,7],0x1,0x0,1927⟩,
  ⟨[16,16,16,15,6],0x1,0x0,1929⟩,
  ⟨[16,16,16,16,5],0x1,0x0,1930⟩,
  ⟨[17,9,9,9,8],0x1,0x0,1407⟩,
  ⟨[17,13,13,13,13],0x1,0x0,1562⟩,
  ⟨[17,14,13,13,12],0x1,0x0,1624⟩,
  ⟨[17,14,14,12,12],0x1,0x0,1643⟩,
  ⟨[17,14,14,13,11],0x1,0x0,1649⟩,
  ⟨[17,14,14,14,10],0x1,0x0,1657⟩,
  ⟨[17,15,13,12,12],0x1,0x0,1717⟩,
  ⟨[17,15,13,13,11],0x1,0x0,1723⟩]
def gateData201 : Array RowGate := #[
  ⟨[17,15,14,12,11],0x1,0x0,1742⟩,
  ⟨[17,15,14,13,10],0x1,0x0,1748⟩,
  ⟨[17,15,14,14,9],0x1,0x0,1755⟩,
  ⟨[17,15,15,11,11],0x1,0x0,1768⟩,
  ⟨[17,15,15,12,10],0x1,0x0,1773⟩,
  ⟨[17,15,15,13,9],0x1,0x0,1779⟩,
  ⟨[17,15,15,14,8],0x1,0x0,1785⟩,
  ⟨[17,15,15,15,7],0x1,0x0,1789⟩,
  ⟨[17,16,12,12,12],0x1,0x0,1831⟩,
  ⟨[17,16,13,12,11],0x1,0x0,1848⟩,
  ⟨[17,16,13,13,10],0x1,0x0,1854⟩,
  ⟨[17,16,14,11,11],0x1,0x0,1866⟩,
  ⟨[17,16,14,12,10],0x1,0x0,1871⟩,
  ⟨[17,16,14,13,9],0x1,0x0,1876⟩,
  ⟨[17,16,14,14,8],0x1,0x0,1881⟩,
  ⟨[17,16,15,11,10],0x1,0x0,1892⟩]
def gateData202 : Array RowGate := #[
  ⟨[17,16,15,12,9],0x1,0x0,1897⟩,
  ⟨[17,16,15,13,8],0x1,0x0,1901⟩,
  ⟨[17,16,15,14,7],0x1,0x0,1905⟩,
  ⟨[17,16,15,15,6],0x1,0x0,1907⟩,
  ⟨[17,16,16,10,10],0x1,0x0,1914⟩,
  ⟨[17,16,16,11,9],0x1,0x0,1917⟩,
  ⟨[17,16,16,12,8],0x1,0x0,1921⟩,
  ⟨[17,16,16,13,7],0x1,0x0,1924⟩,
  ⟨[17,16,16,14,6],0x1,0x0,1926⟩,
  ⟨[17,16,16,15,5],0x1,0x0,1928⟩,
  ⟨[17,17,12,12,11],0x1,0x0,1966⟩,
  ⟨[17,17,13,11,11],0x1,0x0,1977⟩,
  ⟨[17,17,13,12,10],0x1,0x0,1982⟩,
  ⟨[17,17,13,13,9],0x1,0x0,1986⟩,
  ⟨[17,17,14,11,10],0x1,0x0,1996⟩,
  ⟨[17,17,14,12,9],0x1,0x0,2000⟩]
def gateData203 : Array RowGate := #[
  ⟨[17,17,14,13,8],0x1,0x0,2003⟩,
  ⟨[17,17,14,14,7],0x1,0x0,2006⟩,
  ⟨[17,17,15,10,10],0x1,0x0,2012⟩,
  ⟨[17,17,15,11,9],0x1,0x0,2015⟩,
  ⟨[17,17,15,12,8],0x1,0x0,2018⟩,
  ⟨[17,17,15,13,7],0x1,0x0,2020⟩,
  ⟨[17,17,15,14,6],0x1,0x0,2022⟩,
  ⟨[17,17,16,10,9],0x1,0x0,2027⟩,
  ⟨[17,17,16,11,8],0x1,0x0,2029⟩,
  ⟨[17,17,16,12,7],0x1,0x0,2031⟩,
  ⟨[17,17,16,13,6],0x1,0x0,2032⟩,
  ⟨[17,17,17,9,9],0x1,0x0,2034⟩,
  ⟨[17,17,17,10,8],0x1,0x0,2036⟩,
  ⟨[17,17,17,11,7],0x1,0x0,2037⟩,
  ⟨[17,17,17,12,6],0x1,0x0,2038⟩,
  ⟨[18,13,13,13,12],0x1,0x0,1561⟩]
def gateData204 : Array RowGate := #[
  ⟨[18,14,13,12,12],0x1,0x0,1617⟩,
  ⟨[18,14,13,13,11],0x1,0x0,1623⟩,
  ⟨[18,14,14,12,11],0x1,0x0,1642⟩,
  ⟨[18,14,14,13,10],0x1,0x0,1648⟩,
  ⟨[18,14,14,14,9],0x1,0x0,1656⟩,
  ⟨[18,15,12,12,12],0x1,0x0,1699⟩,
  ⟨[18,15,13,12,11],0x1,0x0,1716⟩,
  ⟨[18,15,13,13,10],0x1,0x0,1722⟩,
  ⟨[18,15,14,11,11],0x1,0x0,1736⟩,
  ⟨[18,15,14,12,10],0x1,0x0,1741⟩,
  ⟨[18,15,14,13,9],0x1,0x0,1747⟩,
  ⟨[18,15,14,14,8],0x1,0x0,1754⟩,
  ⟨[18,15,15,11,10],0x1,0x0,1767⟩,
  ⟨[18,15,15,12,9],0x1,0x0,1772⟩,
  ⟨[18,15,15,13,8],0x1,0x0,1778⟩,
  ⟨[18,15,15,14,7],0x1,0x0,1784⟩]
def gateData205 : Array RowGate := #[
  ⟨[18,15,15,15,6],0x1,0x0,1788⟩,
  ⟨[18,16,12,12,11],0x1,0x0,1830⟩,
  ⟨[18,16,13,11,11],0x1,0x0,1842⟩,
  ⟨[18,16,13,12,10],0x1,0x0,1847⟩,
  ⟨[18,16,13,13,9],0x1,0x0,1853⟩,
  ⟨[18,16,14,11,10],0x1,0x0,1865⟩,
  ⟨[18,16,14,12,9],0x1,0x0,1870⟩,
  ⟨[18,16,14,13,8],0x1,0x0,1875⟩,
  ⟨[18,16,14,14,7],0x1,0x0,1880⟩,
  ⟨[18,16,15,10,10],0x1,0x0,1888⟩,
  ⟨[18,16,15,11,9],0x1,0x0,1891⟩,
  ⟨[18,16,15,12,8],0x1,0x0,1896⟩,
  ⟨[18,16,15,13,7],0x1,0x0,1900⟩,
  ⟨[18,16,15,14,6],0x1,0x0,1904⟩,
  ⟨[18,16,16,10,9],0x1,0x0,1913⟩,
  ⟨[18,16,16,11,8],0x1,0x0,1916⟩]
def gateData206 : Array RowGate := #[
  ⟨[18,16,16,12,7],0x1,0x0,1920⟩,
  ⟨[18,16,16,13,6],0x1,0x0,1923⟩,
  ⟨[18,17,12,11,11],0x1,0x0,1960⟩,
  ⟨[18,17,12,12,10],0x1,0x0,1965⟩,
  ⟨[18,17,13,11,10],0x1,0x0,1976⟩,
  ⟨[18,17,13,12,9],0x1,0x0,1981⟩,
  ⟨[18,17,13,13,8],0x1,0x0,1985⟩,
  ⟨[18,17,14,10,10],0x1,0x0,1992⟩,
  ⟨[18,17,14,11,9],0x1,0x0,1995⟩,
  ⟨[18,17,14,12,8],0x1,0x0,1999⟩,
  ⟨[18,17,14,13,7],0x1,0x0,2002⟩,
  ⟨[18,17,14,14,6],0x1,0x0,2005⟩,
  ⟨[18,17,15,10,9],0x1,0x0,2011⟩,
  ⟨[18,17,15,11,8],0x1,0x0,2014⟩,
  ⟨[18,17,15,12,7],0x1,0x0,2017⟩,
  ⟨[18,17,15,13,6],0x1,0x0,2019⟩]
def gateData207 : Array RowGate := #[
  ⟨[18,17,15,14,5],0x1,0x0,2021⟩,
  ⟨[18,17,16,9,9],0x1,0x0,2024⟩,
  ⟨[18,17,16,10,8],0x1,0x0,2026⟩,
  ⟨[18,17,16,11,7],0x1,0x0,2028⟩,
  ⟨[18,17,16,12,6],0x1,0x0,2030⟩,
  ⟨[18,17,17,9,8],0x1,0x0,2033⟩,
  ⟨[18,17,17,10,7],0x1,0x0,2035⟩,
  ⟨[18,18,11,11,11],0x1,0x0,2057⟩,
  ⟨[18,18,12,11,10],0x1,0x0,2067⟩,
  ⟨[18,18,12,12,9],0x1,0x0,2071⟩,
  ⟨[18,18,13,10,10],0x1,0x0,2077⟩,
  ⟨[18,18,13,11,9],0x1,0x0,2080⟩,
  ⟨[18,18,13,12,8],0x1,0x0,2083⟩,
  ⟨[18,18,13,13,7],0x1,0x0,2085⟩,
  ⟨[18,18,14,10,9],0x1,0x0,2090⟩,
  ⟨[18,18,14,11,8],0x1,0x0,2092⟩]
def gateData208 : Array RowGate := #[
  ⟨[18,18,14,12,7],0x1,0x0,2094⟩,
  ⟨[18,18,14,13,6],0x1,0x0,2095⟩,
  ⟨[18,18,14,14,5],0x1,0x0,2096⟩,
  ⟨[18,18,15,9,9],0x1,0x0,2098⟩,
  ⟨[18,18,15,10,8],0x1,0x0,2100⟩,
  ⟨[18,18,15,11,7],0x1,0x0,2101⟩,
  ⟨[18,18,15,12,6],0x1,0x0,2102⟩,
  ⟨[18,18,16,9,8],0x1,0x0,2103⟩,
  ⟨[18,18,16,10,7],0x1,0x0,2104⟩,
  ⟨[19,13,13,12,12],0x1,0x0,1554⟩,
  ⟨[19,13,13,13,11],0x1,0x0,1560⟩,
  ⟨[19,14,12,12,12],0x1,0x0,1599⟩,
  ⟨[19,14,13,12,11],0x1,0x0,1616⟩,
  ⟨[19,14,13,13,10],0x1,0x0,1622⟩,
  ⟨[19,14,14,11,11],0x1,0x0,1636⟩,
  ⟨[19,14,14,12,10],0x1,0x0,1641⟩]
def gateData209 : Array RowGate := #[
  ⟨[19,14,14,13,9],0x1,0x0,1647⟩,
  ⟨[19,14,14,14,8],0x1,0x0,1655⟩,
  ⟨[19,15,12,12,11],0x1,0x0,1698⟩,
  ⟨[19,15,13,11,11],0x1,0x0,1710⟩,
  ⟨[19,15,13,12,10],0x1,0x0,1715⟩,
  ⟨[19,15,13,13,9],0x1,0x0,1721⟩,
  ⟨[19,15,14,11,10],0x1,0x0,1735⟩,
  ⟨[19,15,14,12,9],0x1,0x0,1740⟩,
  ⟨[19,15,14,13,8],0x1,0x0,1746⟩,
  ⟨[19,15,14,14,7],0x1,0x0,1753⟩,
  ⟨[19,15,15,10,10],0x1,0x0,1763⟩,
  ⟨[19,15,15,11,9],0x1,0x0,1766⟩,
  ⟨[19,15,15,12,8],0x1,0x0,1771⟩,
  ⟨[19,15,15,13,7],0x1,0x0,1777⟩,
  ⟨[19,15,15,14,6],0x1,0x0,1783⟩,
  ⟨[19,16,12,11,11],0x1,0x0,1824⟩]
def gateData210 : Array RowGate := #[
  ⟨[19,16,12,12,10],0x1,0x0,1829⟩,
  ⟨[19,16,13,11,10],0x1,0x0,1841⟩,
  ⟨[19,16,13,12,9],0x1,0x0,1846⟩,
  ⟨[19,16,13,13,8],0x1,0x0,1852⟩,
  ⟨[19,16,14,10,10],0x1,0x0,1861⟩,
  ⟨[19,16,14,11,9],0x1,0x0,1864⟩,
  ⟨[19,16,14,12,8],0x1,0x0,1869⟩,
  ⟨[19,16,14,13,7],0x1,0x0,1874⟩,
  ⟨[19,16,14,14,6],0x1,0x0,1879⟩,
  ⟨[19,16,15,10,9],0x1,0x0,1887⟩,
  ⟨[19,16,15,11,8],0x1,0x0,1890⟩,
  ⟨[19,16,15,12,7],0x1,0x0,1895⟩,
  ⟨[19,16,15,13,6],0x1,0x0,1899⟩,
  ⟨[19,16,15,14,5],0x1,0x0,1903⟩,
  ⟨[19,16,16,9,9],0x1,0x0,1910⟩,
  ⟨[19,16,16,10,8],0x1,0x0,1912⟩]
def gateData211 : Array RowGate := #[
  ⟨[19,16,16,11,7],0x1,0x0,1915⟩,
  ⟨[19,16,16,12,6],0x1,0x0,1919⟩,
  ⟨[19,17,11,11,11],0x1,0x0,1949⟩,
  ⟨[19,17,12,11,10],0x1,0x0,1959⟩,
  ⟨[19,17,12,12,9],0x1,0x0,1964⟩,
  ⟨[19,17,13,10,10],0x1,0x0,1972⟩,
  ⟨[19,17,13,11,9],0x1,0x0,1975⟩,
  ⟨[19,17,13,12,8],0x1,0x0,1980⟩,
  ⟨[19,17,13,13,7],0x1,0x0,1984⟩,
  ⟨[19,17,14,10,9],0x1,0x0,1991⟩,
  ⟨[19,17,14,11,8],0x1,0x0,1994⟩,
  ⟨[19,17,14,12,7],0x1,0x0,1998⟩,
  ⟨[19,17,14,13,6],0x1,0x0,2001⟩,
  ⟨[19,17,14,14,5],0x1,0x0,2004⟩,
  ⟨[19,17,15,9,9],0x1,0x0,2008⟩,
  ⟨[19,17,15,10,8],0x1,0x0,2010⟩]
def gateData212 : Array RowGate := #[
  ⟨[19,17,15,11,7],0x1,0x0,2013⟩,
  ⟨[19,17,15,12,6],0x1,0x0,2016⟩,
  ⟨[19,17,16,9,8],0x1,0x0,2023⟩,
  ⟨[19,17,16,10,7],0x1,0x0,2025⟩,
  ⟨[19,18,11,11,10],0x1,0x0,2056⟩,
  ⟨[19,18,12,10,10],0x1,0x0,2063⟩,
  ⟨[19,18,12,11,9],0x1,0x0,2066⟩,
  ⟨[19,18,12,12,8],0x1,0x0,2070⟩,
  ⟨[19,18,13,10,9],0x1,0x0,2076⟩,
  ⟨[19,18,13,11,8],0x1,0x0,2079⟩,
  ⟨[19,18,13,12,7],0x1,0x0,2082⟩,
  ⟨[19,18,13,13,6],0x1,0x0,2084⟩,
  ⟨[19,18,14,9,9],0x1,0x0,2087⟩,
  ⟨[19,18,14,10,8],0x1,0x0,2089⟩,
  ⟨[19,18,14,11,7],0x1,0x0,2091⟩,
  ⟨[19,18,14,12,6],0x1,0x0,2093⟩]
def gateData213 : Array RowGate := #[
  ⟨[19,18,15,9,8],0x1,0x0,2097⟩,
  ⟨[19,18,15,10,7],0x1,0x0,2099⟩,
  ⟨[19,19,11,10,10],0x1,0x0,2121⟩,
  ⟨[19,19,11,11,9],0x1,0x0,2124⟩,
  ⟨[19,19,12,10,9],0x1,0x0,2129⟩,
  ⟨[19,19,12,11,8],0x1,0x0,2131⟩,
  ⟨[19,19,12,12,7],0x1,0x0,2133⟩,
  ⟨[19,19,13,9,9],0x1,0x0,2135⟩,
  ⟨[19,19,13,10,8],0x1,0x0,2137⟩,
  ⟨[19,19,13,11,7],0x1,0x0,2138⟩,
  ⟨[19,19,13,12,6],0x1,0x0,2139⟩,
  ⟨[19,19,14,9,8],0x1,0x0,2140⟩,
  ⟨[19,19,14,10,7],0x1,0x0,2141⟩,
  ⟨[20,13,12,12,12],0x1,0x0,1536⟩,
  ⟨[20,13,13,12,11],0x1,0x0,1553⟩,
  ⟨[20,13,13,13,10],0x1,0x0,1559⟩]
def gateData214 : Array RowGate := #[
  ⟨[20,14,12,12,11],0x1,0x0,1598⟩,
  ⟨[20,14,13,11,11],0x1,0x0,1610⟩,
  ⟨[20,14,13,12,10],0x1,0x0,1615⟩,
  ⟨[20,14,13,13,9],0x1,0x0,1621⟩,
  ⟨[20,14,14,11,10],0x1,0x0,1635⟩,
  ⟨[20,14,14,12,9],0x1,0x0,1640⟩,
  ⟨[20,14,14,13,8],0x1,0x0,1646⟩,
  ⟨[20,14,14,14,7],0x1,0x0,1654⟩,
  ⟨[20,15,12,11,11],0x1,0x0,1692⟩,
  ⟨[20,15,12,12,10],0x1,0x0,1697⟩,
  ⟨[20,15,13,11,10],0x1,0x0,1709⟩,
  ⟨[20,15,13,12,9],0x1,0x0,1714⟩,
  ⟨[20,15,13,13,8],0x1,0x0,1720⟩,
  ⟨[20,15,14,10,10],0x1,0x0,1731⟩,
  ⟨[20,15,14,11,9],0x1,0x0,1734⟩,
  ⟨[20,15,14,12,8],0x1,0x0,1739⟩]
def gateData215 : Array RowGate := #[
  ⟨[20,15,14,13,7],0x1,0x0,1745⟩,
  ⟨[20,15,14,14,6],0x1,0x0,1752⟩,
  ⟨[20,15,15,10,9],0x1,0x0,1762⟩,
  ⟨[20,15,15,11,8],0x1,0x0,1765⟩,
  ⟨[20,15,15,12,7],0x1,0x0,1770⟩,
  ⟨[20,15,15,13,6],0x1,0x0,1776⟩,
  ⟨[20,15,15,14,5],0x1,0x0,1782⟩,
  ⟨[20,16,11,11,11],0x1,0x0,1813⟩,
  ⟨[20,16,12,11,10],0x1,0x0,1823⟩,
  ⟨[20,16,12,12,9],0x1,0x0,1828⟩,
  ⟨[20,16,13,10,10],0x1,0x0,1837⟩,
  ⟨[20,16,13,11,9],0x1,0x0,1840⟩,
  ⟨[20,16,13,12,8],0x1,0x0,1845⟩,
  ⟨[20,16,13,13,7],0x1,0x0,1851⟩,
  ⟨[20,16,14,10,9],0x1,0x0,1860⟩,
  ⟨[20,16,14,11,8],0x1,0x0,1863⟩]
def gateData216 : Array RowGate := #[
  ⟨[20,16,14,12,7],0x1,0x0,1868⟩,
  ⟨[20,16,14,13,6],0x1,0x0,1873⟩,
  ⟨[20,16,14,14,5],0x1,0x0,1878⟩,
  ⟨[20,16,15,9,9],0x1,0x0,1884⟩,
  ⟨[20,16,15,10,8],0x1,0x0,1886⟩,
  ⟨[20,16,15,11,7],0x1,0x0,1889⟩,
  ⟨[20,16,15,12,6],0x1,0x0,1894⟩,
  ⟨[20,16,16,9,8],0x1,0x0,1909⟩,
  ⟨[20,16,16,10,7],0x1,0x0,1911⟩,
  ⟨[20,17,11,11,10],0x1,0x0,1948⟩,
  ⟨[20,17,12,10,10],0x1,0x0,1955⟩,
  ⟨[20,17,12,11,9],0x1,0x0,1958⟩,
  ⟨[20,17,12,12,8],0x1,0x0,1963⟩,
  ⟨[20,17,13,10,9],0x1,0x0,1971⟩,
  ⟨[20,17,13,11,8],0x1,0x0,1974⟩,
  ⟨[20,17,13,12,7],0x1,0x0,1979⟩]
def gateData217 : Array RowGate := #[
  ⟨[20,17,13,13,6],0x1,0x0,1983⟩,
  ⟨[20,17,14,9,9],0x1,0x0,1988⟩,
  ⟨[20,17,14,10,8],0x1,0x0,1990⟩,
  ⟨[20,17,14,11,7],0x1,0x0,1993⟩,
  ⟨[20,17,14,12,6],0x1,0x0,1997⟩,
  ⟨[20,17,15,9,8],0x1,0x0,2007⟩,
  ⟨[20,17,15,10,7],0x1,0x0,2009⟩,
  ⟨[20,18,11,10,10],0x1,0x0,2052⟩,
  ⟨[20,18,11,11,9],0x1,0x0,2055⟩,
  ⟨[20,18,12,10,9],0x1,0x0,2062⟩,
  ⟨[20,18,12,11,8],0x1,0x0,2065⟩,
  ⟨[20,18,12,12,7],0x1,0x0,2069⟩,
  ⟨[20,18,13,9,9],0x1,0x0,2073⟩,
  ⟨[20,18,13,10,8],0x1,0x0,2075⟩,
  ⟨[20,18,13,11,7],0x1,0x0,2078⟩,
  ⟨[20,18,13,12,6],0x1,0x0,2081⟩]
def gateData218 : Array RowGate := #[
  ⟨[20,18,14,9,8],0x1,0x0,2086⟩,
  ⟨[20,18,14,10,7],0x1,0x0,2088⟩,
  ⟨[20,19,10,10,10],0x1,0x0,2115⟩,
  ⟨[20,19,11,10,9],0x1,0x0,2120⟩,
  ⟨[20,19,11,11,8],0x1,0x0,2123⟩,
  ⟨[20,19,12,9,9],0x1,0x0,2126⟩,
  ⟨[20,19,12,10,8],0x1,0x0,2128⟩,
  ⟨[20,19,12,11,7],0x1,0x0,2130⟩,
  ⟨[20,19,12,12,6],0x1,0x0,2132⟩,
  ⟨[20,19,13,9,8],0x1,0x0,2134⟩,
  ⟨[20,19,13,10,7],0x1,0x0,2136⟩,
  ⟨[20,20,10,10,9],0x1,0x0,2156⟩,
  ⟨[20,20,11,9,9],0x1,0x0,2158⟩,
  ⟨[20,20,11,10,8],0x1,0x0,2160⟩,
  ⟨[20,20,11,11,7],0x1,0x0,2161⟩,
  ⟨[20,20,12,9,8],0x1,0x0,2162⟩]
def gateData219 : Array RowGate := #[
  ⟨[20,20,12,10,7],0x1,0x0,2163⟩,
  ⟨[21,12,12,12,12],0x1,0x0,1496⟩,
  ⟨[21,13,12,12,11],0x1,0x0,1535⟩,
  ⟨[21,13,13,11,11],0x1,0x0,1547⟩,
  ⟨[21,13,13,12,10],0x1,0x0,1552⟩,
  ⟨[21,13,13,13,9],0x1,0x0,1558⟩,
  ⟨[21,14,12,11,11],0x1,0x0,1592⟩,
  ⟨[21,14,12,12,10],0x1,0x0,1597⟩,
  ⟨[21,14,13,11,10],0x1,0x0,1609⟩,
  ⟨[21,14,13,12,9],0x1,0x0,1614⟩,
  ⟨[21,14,13,13,8],0x1,0x0,1620⟩,
  ⟨[21,14,14,10,10],0x1,0x0,1631⟩,
  ⟨[21,14,14,11,9],0x1,0x0,1634⟩,
  ⟨[21,14,14,12,8],0x1,0x0,1639⟩,
  ⟨[21,14,14,13,7],0x1,0x0,1645⟩,
  ⟨[21,14,14,14,6],0x1,0x0,1653⟩]
def gateData220 : Array RowGate := #[
  ⟨[21,15,11,11,11],0x1,0x0,1681⟩,
  ⟨[21,15,12,11,10],0x1,0x0,1691⟩,
  ⟨[21,15,12,12,9],0x1,0x0,1696⟩,
  ⟨[21,15,13,10,10],0x1,0x0,1705⟩,
  ⟨[21,15,13,11,9],0x1,0x0,1708⟩,
  ⟨[21,15,13,12,8],0x1,0x0,1713⟩,
  ⟨[21,15,13,13,7],0x1,0x0,1719⟩,
  ⟨[21,15,14,10,9],0x1,0x0,1730⟩,
  ⟨[21,15,14,11,8],0x1,0x0,1733⟩,
  ⟨[21,15,14,12,7],0x1,0x0,1738⟩,
  ⟨[21,15,14,13,6],0x1,0x0,1744⟩,
  ⟨[21,15,14,14,5],0x1,0x0,1751⟩,
  ⟨[21,15,15,9,9],0x1,0x0,1759⟩,
  ⟨[21,15,15,10,8],0x1,0x0,1761⟩,
  ⟨[21,15,15,11,7],0x1,0x0,1764⟩,
  ⟨[21,15,15,12,6],0x1,0x0,1769⟩]
def gateData221 : Array RowGate := #[
  ⟨[21,16,11,11,10],0x1,0x0,1812⟩,
  ⟨[21,16,12,10,10],0x1,0x0,1819⟩,
  ⟨[21,16,12,11,9],0x1,0x0,1822⟩,
  ⟨[21,16,12,12,8],0x1,0x0,1827⟩,
  ⟨[21,16,13,10,9],0x1,0x0,1836⟩,
  ⟨[21,16,13,11,8],0x1,0x0,1839⟩,
  ⟨[21,16,13,12,7],0x1,0x0,1844⟩,
  ⟨[21,16,13,13,6],0x1,0x0,1850⟩,
  ⟨[21,16,14,9,9],0x1,0x0,1857⟩,
  ⟨[21,16,14,10,8],0x1,0x0,1859⟩,
  ⟨[21,16,14,11,7],0x1,0x0,1862⟩,
  ⟨[21,16,14,12,6],0x1,0x0,1867⟩,
  ⟨[21,16,15,9,8],0x1,0x0,1883⟩,
  ⟨[21,16,15,10,7],0x1,0x0,1885⟩,
  ⟨[21,17,11,10,10],0x1,0x0,1944⟩,
  ⟨[21,17,11,11,9],0x1,0x0,1947⟩]
def gateData222 : Array RowGate := #[
  ⟨[21,17,12,10,9],0x1,0x0,1954⟩,
  ⟨[21,17,12,11,8],0x1,0x0,1957⟩,
  ⟨[21,17,12,12,7],0x1,0x0,1962⟩,
  ⟨[21,17,13,9,9],0x1,0x0,1968⟩,
  ⟨[21,17,13,10,8],0x1,0x0,1970⟩,
  ⟨[21,17,13,11,7],0x1,0x0,1973⟩,
  ⟨[21,17,13,12,6],0x1,0x0,1978⟩,
  ⟨[21,17,14,9,8],0x1,0x0,1987⟩,
  ⟨[21,17,14,10,7],0x1,0x0,1989⟩,
  ⟨[21,18,10,10,10],0x1,0x0,2046⟩,
  ⟨[21,18,11,10,9],0x1,0x0,2051⟩,
  ⟨[21,18,11,11,8],0x1,0x0,2054⟩,
  ⟨[21,18,12,9,9],0x1,0x0,2059⟩,
  ⟨[21,18,12,10,8],0x1,0x0,2061⟩,
  ⟨[21,18,12,11,7],0x1,0x0,2064⟩,
  ⟨[21,18,12,12,6],0x1,0x0,2068⟩]
def gateData223 : Array RowGate := #[
  ⟨[21,18,13,9,8],0x1,0x0,2072⟩,
  ⟨[21,18,13,10,7],0x1,0x0,2074⟩,
  ⟨[21,19,10,10,9],0x1,0x0,2114⟩,
  ⟨[21,19,11,9,9],0x1,0x0,2117⟩,
  ⟨[21,19,11,10,8],0x1,0x0,2119⟩,
  ⟨[21,19,11,11,7],0x1,0x0,2122⟩,
  ⟨[21,19,12,9,8],0x1,0x0,2125⟩,
  ⟨[21,19,12,10,7],0x1,0x0,2127⟩,
  ⟨[21,20,10,9,9],0x1,0x0,2153⟩,
  ⟨[21,20,10,10,8],0x1,0x0,2155⟩,
  ⟨[21,20,11,9,8],0x1,0x0,2157⟩,
  ⟨[21,20,11,10,7],0x1,0x0,2159⟩,
  ⟨[21,21,9,9,9],0x1,0x0,2181⟩,
  ⟨[21,21,10,9,8],0x1,0x0,2182⟩,
  ⟨[21,21,10,10,7],0x1,0x0,2183⟩,
  ⟨[22,12,12,12,11],0x1,0x0,1495⟩]
def gateData224 : Array RowGate := #[
  ⟨[22,13,12,11,11],0x1,0x0,1529⟩,
  ⟨[22,13,12,12,10],0x1,0x0,1534⟩,
  ⟨[22,13,13,11,10],0x1,0x0,1546⟩,
  ⟨[22,13,13,12,9],0x1,0x0,1551⟩,
  ⟨[22,13,13,13,8],0x1,0x0,1557⟩,
  ⟨[22,14,11,11,11],0x1,0x0,1581⟩,
  ⟨[22,14,12,11,10],0x1,0x0,1591⟩,
  ⟨[22,14,12,12,9],0x1,0x0,1596⟩,
  ⟨[22,14,13,10,10],0x1,0x0,1605⟩,
  ⟨[22,14,13,11,9],0x1,0x0,1608⟩,
  ⟨[22,14,13,12,8],0x1,0x0,1613⟩,
  ⟨[22,14,13,13,7],0x1,0x0,1619⟩,
  ⟨[22,14,14,10,9],0x1,0x0,1630⟩,
  ⟨[22,14,14,11,8],0x1,0x0,1633⟩,
  ⟨[22,14,14,12,7],0x1,0x0,1638⟩,
  ⟨[22,14,14,13,6],0x1,0x0,1644⟩]
def gateData225 : Array RowGate := #[
  ⟨[22,14,14,14,5],0x1,0x0,1652⟩,
  ⟨[22,15,11,11,10],0x1,0x0,1680⟩,
  ⟨[22,15,12,10,10],0x1,0x0,1687⟩,
  ⟨[22,15,12,11,9],0x1,0x0,1690⟩,
  ⟨[22,15,12,12,8],0x1,0x0,1695⟩,
  ⟨[22,15,13,10,9],0x1,0x0,1704⟩,
  ⟨[22,15,13,11,8],0x1,0x0,1707⟩,
  ⟨[22,15,13,12,7],0x1,0x0,1712⟩,
  ⟨[22,15,13,13,6],0x1,0x0,1718⟩,
  ⟨[22,15,14,9,9],0x1,0x0,1727⟩,
  ⟨[22,15,14,10,8],0x1,0x0,1729⟩,
  ⟨[22,15,14,11,7],0x1,0x0,1732⟩,
  ⟨[22,15,14,12,6],0x1,0x0,1737⟩,
  ⟨[22,15,15,9,8],0x1,0x0,1758⟩,
  ⟨[22,15,15,10,7],0x1,0x0,1760⟩,
  ⟨[22,16,11,10,10],0x1,0x0,1808⟩]
def gateData226 : Array RowGate := #[
  ⟨[22,16,11,11,9],0x1,0x0,1811⟩,
  ⟨[22,16,12,10,9],0x1,0x0,1818⟩,
  ⟨[22,16,12,11,8],0x1,0x0,1821⟩,
  ⟨[22,16,12,12,7],0x1,0x0,1826⟩,
  ⟨[22,16,13,9,9],0x1,0x0,1833⟩,
  ⟨[22,16,13,10,8],0x1,0x0,1835⟩,
  ⟨[22,16,13,11,7],0x1,0x0,1838⟩,
  ⟨[22,16,13,12,6],0x1,0x0,1843⟩,
  ⟨[22,16,14,9,8],0x1,0x0,1856⟩,
  ⟨[22,16,14,10,7],0x1,0x0,1858⟩,
  ⟨[22,17,10,10,10],0x1,0x0,1938⟩,
  ⟨[22,17,11,10,9],0x1,0x0,1943⟩,
  ⟨[22,17,11,11,8],0x1,0x0,1946⟩,
  ⟨[22,17,12,9,9],0x1,0x0,1951⟩,
  ⟨[22,17,12,10,8],0x1,0x0,1953⟩,
  ⟨[22,17,12,11,7],0x1,0x0,1956⟩]
def gateData227 : Array RowGate := #[
  ⟨[22,17,12,12,6],0x1,0x0,1961⟩,
  ⟨[22,17,13,9,8],0x1,0x0,1967⟩,
  ⟨[22,17,13,10,7],0x1,0x0,1969⟩,
  ⟨[22,18,10,10,9],0x1,0x0,2045⟩,
  ⟨[22,18,11,9,9],0x1,0x0,2048⟩,
  ⟨[22,18,11,10,8],0x1,0x0,2050⟩,
  ⟨[22,18,11,11,7],0x1,0x0,2053⟩,
  ⟨[22,18,12,9,8],0x1,0x0,2058⟩,
  ⟨[22,18,12,10,7],0x1,0x0,2060⟩,
  ⟨[22,19,10,9,9],0x1,0x0,2111⟩,
  ⟨[22,19,10,10,8],0x1,0x0,2113⟩,
  ⟨[22,19,11,9,8],0x1,0x0,2116⟩,
  ⟨[22,19,11,10,7],0x1,0x0,2118⟩,
  ⟨[22,20,9,9,9],0x1,0x0,2151⟩,
  ⟨[22,20,10,9,8],0x1,0x0,2152⟩,
  ⟨[22,20,10,10,7],0x1,0x0,2154⟩]
def gateData228 : Array RowGate := #[
  ⟨[22,21,9,9,8],0x1,0x0,2180⟩,
  ⟨[23,12,12,11,11],0x1,0x0,1489⟩,
  ⟨[23,12,12,12,10],0x1,0x0,1494⟩,
  ⟨[23,13,11,11,11],0x1,0x0,1518⟩,
  ⟨[23,13,12,11,10],0x1,0x0,1528⟩,
  ⟨[23,13,12,12,9],0x1,0x0,1533⟩,
  ⟨[23,13,13,10,10],0x1,0x0,1542⟩,
  ⟨[23,13,13,11,9],0x1,0x0,1545⟩,
  ⟨[23,13,13,12,8],0x1,0x0,1550⟩,
  ⟨[23,13,13,13,7],0x1,0x0,1556⟩,
  ⟨[23,14,11,11,10],0x1,0x0,1580⟩,
  ⟨[23,14,12,10,10],0x1,0x0,1587⟩,
  ⟨[23,14,12,11,9],0x1,0x0,1590⟩,
  ⟨[23,14,12,12,8],0x1,0x0,1595⟩,
  ⟨[23,14,13,10,9],0x1,0x0,1604⟩,
  ⟨[23,14,13,11,8],0x1,0x0,1607⟩]
def gateData229 : Array RowGate := #[
  ⟨[23,14,13,12,7],0x1,0x0,1612⟩,
  ⟨[23,14,13,13,6],0x1,0x0,1618⟩,
  ⟨[23,14,14,9,9],0x1,0x0,1627⟩,
  ⟨[23,14,14,10,8],0x1,0x0,1629⟩,
  ⟨[23,14,14,11,7],0x1,0x0,1632⟩,
  ⟨[23,14,14,12,6],0x1,0x0,1637⟩,
  ⟨[23,15,11,10,10],0x1,0x0,1676⟩,
  ⟨[23,15,11,11,9],0x1,0x0,1679⟩,
  ⟨[23,15,12,10,9],0x1,0x0,1686⟩,
  ⟨[23,15,12,11,8],0x1,0x0,1689⟩,
  ⟨[23,15,12,12,7],0x1,0x0,1694⟩,
  ⟨[23,15,13,9,9],0x1,0x0,1701⟩,
  ⟨[23,15,13,10,8],0x1,0x0,1703⟩,
  ⟨[23,15,13,11,7],0x1,0x0,1706⟩,
  ⟨[23,15,13,12,6],0x1,0x0,1711⟩,
  ⟨[23,15,14,9,8],0x1,0x0,1726⟩]
def gateData230 : Array RowGate := #[
  ⟨[23,15,14,10,7],0x1,0x0,1728⟩,
  ⟨[23,16,10,10,10],0x1,0x0,1802⟩,
  ⟨[23,16,11,10,9],0x1,0x0,1807⟩,
  ⟨[23,16,11,11,8],0x1,0x0,1810⟩,
  ⟨[23,16,12,9,9],0x1,0x0,1815⟩,
  ⟨[23,16,12,10,8],0x1,0x0,1817⟩,
  ⟨[23,16,12,11,7],0x1,0x0,1820⟩,
  ⟨[23,16,12,12,6],0x1,0x0,1825⟩,
  ⟨[23,16,13,9,8],0x1,0x0,1832⟩,
  ⟨[23,16,13,10,7],0x1,0x0,1834⟩,
  ⟨[23,17,10,10,9],0x1,0x0,1937⟩,
  ⟨[23,17,11,9,9],0x1,0x0,1940⟩,
  ⟨[23,17,11,10,8],0x1,0x0,1942⟩,
  ⟨[23,17,11,11,7],0x1,0x0,1945⟩,
  ⟨[23,17,12,9,8],0x1,0x0,1950⟩,
  ⟨[23,17,12,10,7],0x1,0x0,1952⟩]
def gateData231 : Array RowGate := #[
  ⟨[23,18,10,9,9],0x1,0x0,2042⟩,
  ⟨[23,18,10,10,8],0x1,0x0,2044⟩,
  ⟨[23,18,11,9,8],0x1,0x0,2047⟩,
  ⟨[23,18,11,10,7],0x1,0x0,2049⟩,
  ⟨[23,19,9,9,9],0x1,0x0,2109⟩,
  ⟨[23,19,10,9,8],0x1,0x0,2110⟩,
  ⟨[23,19,10,10,7],0x1,0x0,2112⟩,
  ⟨[23,20,9,9,8],0x1,0x0,2150⟩,
  ⟨[24,12,11,11,11],0x1,0x0,1478⟩,
  ⟨[24,12,12,11,10],0x1,0x0,1488⟩,
  ⟨[24,12,12,12,9],0x1,0x0,1493⟩,
  ⟨[24,13,11,11,10],0x1,0x0,1517⟩,
  ⟨[24,13,12,10,10],0x1,0x0,1524⟩,
  ⟨[24,13,12,11,9],0x1,0x0,1527⟩,
  ⟨[24,13,12,12,8],0x1,0x0,1532⟩,
  ⟨[24,13,13,10,9],0x1,0x0,1541⟩]
def gateData232 : Array RowGate := #[
  ⟨[24,13,13,11,8],0x1,0x0,1544⟩,
  ⟨[24,13,13,12,7],0x1,0x0,1549⟩,
  ⟨[24,13,13,13,6],0x1,0x0,1555⟩,
  ⟨[24,14,11,10,10],0x1,0x0,1576⟩,
  ⟨[24,14,11,11,9],0x1,0x0,1579⟩,
  ⟨[24,14,12,10,9],0x1,0x0,1586⟩,
  ⟨[24,14,12,11,8],0x1,0x0,1589⟩,
  ⟨[24,14,12,12,7],0x1,0x0,1594⟩,
  ⟨[24,14,13,9,9],0x1,0x0,1601⟩,
  ⟨[24,14,13,10,8],0x1,0x0,1603⟩,
  ⟨[24,14,13,11,7],0x1,0x0,1606⟩,
  ⟨[24,14,13,12,6],0x1,0x0,1611⟩,
  ⟨[24,14,14,9,8],0x1,0x0,1626⟩,
  ⟨[24,14,14,10,7],0x1,0x0,1628⟩,
  ⟨[24,15,10,10,10],0x1,0x0,1670⟩,
  ⟨[24,15,11,10,9],0x1,0x0,1675⟩]
def gateData233 : Array RowGate := #[
  ⟨[24,15,11,11,8],0x1,0x0,1678⟩,
  ⟨[24,15,12,9,9],0x1,0x0,1683⟩,
  ⟨[24,15,12,10,8],0x1,0x0,1685⟩,
  ⟨[24,15,12,11,7],0x1,0x0,1688⟩,
  ⟨[24,15,12,12,6],0x1,0x0,1693⟩,
  ⟨[24,15,13,9,8],0x1,0x0,1700⟩,
  ⟨[24,15,13,10,7],0x1,0x0,1702⟩,
  ⟨[24,16,10,10,9],0x1,0x0,1801⟩,
  ⟨[24,16,11,9,9],0x1,0x0,1804⟩,
  ⟨[24,16,11,10,8],0x1,0x0,1806⟩,
  ⟨[24,16,11,11,7],0x1,0x0,1809⟩,
  ⟨[24,16,12,9,8],0x1,0x0,1814⟩,
  ⟨[24,16,12,10,7],0x1,0x0,1816⟩,
  ⟨[24,17,10,9,9],0x1,0x0,1934⟩,
  ⟨[24,17,10,10,8],0x1,0x0,1936⟩,
  ⟨[24,17,11,9,8],0x1,0x0,1939⟩]
def gateData234 : Array RowGate := #[
  ⟨[24,17,11,10,7],0x1,0x0,1941⟩,
  ⟨[24,18,9,9,9],0x1,0x0,2040⟩,
  ⟨[24,18,10,9,8],0x1,0x0,2041⟩,
  ⟨[24,18,10,10,7],0x1,0x0,2043⟩,
  ⟨[24,19,9,9,8],0x1,0x0,2108⟩,
  ⟨[25,11,11,11,11],0x1,0x0,1449⟩,
  ⟨[25,12,11,11,10],0x1,0x0,1477⟩,
  ⟨[25,12,12,10,10],0x1,0x0,1484⟩,
  ⟨[25,12,12,11,9],0x1,0x0,1487⟩,
  ⟨[25,12,12,12,8],0x1,0x0,1492⟩,
  ⟨[25,13,11,10,10],0x1,0x0,1513⟩,
  ⟨[25,13,11,11,9],0x1,0x0,1516⟩,
  ⟨[25,13,12,10,9],0x1,0x0,1523⟩,
  ⟨[25,13,12,11,8],0x1,0x0,1526⟩,
  ⟨[25,13,12,12,7],0x1,0x0,1531⟩,
  ⟨[25,13,13,9,9],0x1,0x0,1538⟩]
def gateData235 : Array RowGate := #[
  ⟨[25,13,13,10,8],0x1,0x0,1540⟩,
  ⟨[25,13,13,11,7],0x1,0x0,1543⟩,
  ⟨[25,13,13,12,6],0x1,0x0,1548⟩,
  ⟨[25,14,10,10,10],0x1,0x0,1570⟩,
  ⟨[25,14,11,10,9],0x1,0x0,1575⟩,
  ⟨[25,14,11,11,8],0x1,0x0,1578⟩,
  ⟨[25,14,12,9,9],0x1,0x0,1583⟩,
  ⟨[25,14,12,10,8],0x1,0x0,1585⟩,
  ⟨[25,14,12,11,7],0x1,0x0,1588⟩,
  ⟨[25,14,12,12,6],0x1,0x0,1593⟩,
  ⟨[25,14,13,9,8],0x1,0x0,1600⟩,
  ⟨[25,14,13,10,7],0x1,0x0,1602⟩,
  ⟨[25,15,10,10,9],0x1,0x0,1669⟩,
  ⟨[25,15,11,9,9],0x1,0x0,1672⟩,
  ⟨[25,15,11,10,8],0x1,0x0,1674⟩,
  ⟨[25,15,11,11,7],0x1,0x0,1677⟩]
def gateData236 : Array RowGate := #[
  ⟨[25,15,12,9,8],0x1,0x0,1682⟩,
  ⟨[25,15,12,10,7],0x1,0x0,1684⟩,
  ⟨[25,16,10,9,9],0x1,0x0,1798⟩,
  ⟨[25,16,10,10,8],0x1,0x0,1800⟩,
  ⟨[25,16,11,9,8],0x1,0x0,1803⟩,
  ⟨[25,16,11,10,7],0x1,0x0,1805⟩,
  ⟨[25,17,9,9,9],0x1,0x0,1932⟩,
  ⟨[25,17,10,9,8],0x1,0x0,1933⟩,
  ⟨[25,17,10,10,7],0x1,0x0,1935⟩,
  ⟨[25,18,9,9,8],0x1,0x0,2039⟩,
  ⟨[26,11,11,11,10],0x1,0x0,1448⟩,
  ⟨[26,12,11,10,10],0x1,0x0,1473⟩,
  ⟨[26,12,11,11,9],0x1,0x0,1476⟩,
  ⟨[26,12,12,10,9],0x1,0x0,1483⟩,
  ⟨[26,12,12,11,8],0x1,0x0,1486⟩,
  ⟨[26,12,12,12,7],0x1,0x0,1491⟩]
def gateData237 : Array RowGate := #[
  ⟨[26,13,10,10,10],0x1,0x0,1507⟩,
  ⟨[26,13,11,10,9],0x1,0x0,1512⟩,
  ⟨[26,13,11,11,8],0x1,0x0,1515⟩,
  ⟨[26,13,12,9,9],0x1,0x0,1520⟩,
  ⟨[26,13,12,10,8],0x1,0x0,1522⟩,
  ⟨[26,13,12,11,7],0x1,0x0,1525⟩,
  ⟨[26,13,12,12,6],0x1,0x0,1530⟩,
  ⟨[26,13,13,9,8],0x1,0x0,1537⟩,
  ⟨[26,13,13,10,7],0x1,0x0,1539⟩,
  ⟨[26,14,10,10,9],0x1,0x0,1569⟩,
  ⟨[26,14,11,9,9],0x1,0x0,1572⟩,
  ⟨[26,14,11,10,8],0x1,0x0,1574⟩,
  ⟨[26,14,11,11,7],0x1,0x0,1577⟩,
  ⟨[26,14,12,9,8],0x1,0x0,1582⟩,
  ⟨[26,14,12,10,7],0x1,0x0,1584⟩,
  ⟨[26,15,10,9,9],0x1,0x0,1666⟩]
def gateData238 : Array RowGate := #[
  ⟨[26,15,10,10,8],0x1,0x0,1668⟩,
  ⟨[26,15,11,9,8],0x1,0x0,1671⟩,
  ⟨[26,15,11,10,7],0x1,0x0,1673⟩,
  ⟨[26,16,9,9,9],0x1,0x0,1796⟩,
  ⟨[26,16,10,9,8],0x1,0x0,1797⟩,
  ⟨[26,16,10,10,7],0x1,0x0,1799⟩,
  ⟨[26,17,9,9,8],0x1,0x0,1931⟩,
  ⟨[27,11,11,10,10],0x1,0x0,1444⟩,
  ⟨[27,11,11,11,9],0x1,0x0,1447⟩,
  ⟨[27,12,10,10,10],0x1,0x0,1467⟩,
  ⟨[27,12,11,10,9],0x1,0x0,1472⟩,
  ⟨[27,12,11,11,8],0x1,0x0,1475⟩,
  ⟨[27,12,12,9,9],0x1,0x0,1480⟩,
  ⟨[27,12,12,10,8],0x1,0x0,1482⟩,
  ⟨[27,12,12,11,7],0x1,0x0,1485⟩,
  ⟨[27,12,12,12,6],0x1,0x0,1490⟩]
def gateData239 : Array RowGate := #[
  ⟨[27,13,10,10,9],0x1,0x0,1506⟩,
  ⟨[27,13,11,9,9],0x1,0x0,1509⟩,
  ⟨[27,13,11,10,8],0x1,0x0,1511⟩,
  ⟨[27,13,11,11,7],0x1,0x0,1514⟩,
  ⟨[27,13,12,9,8],0x1,0x0,1519⟩,
  ⟨[27,13,12,10,7],0x1,0x0,1521⟩,
  ⟨[27,14,10,9,9],0x1,0x0,1566⟩,
  ⟨[27,14,10,10,8],0x1,0x0,1568⟩,
  ⟨[27,14,11,9,8],0x1,0x0,1571⟩,
  ⟨[27,14,11,10,7],0x1,0x0,1573⟩,
  ⟨[27,15,9,9,9],0x1,0x0,1664⟩,
  ⟨[27,15,10,9,8],0x1,0x0,1665⟩,
  ⟨[27,15,10,10,7],0x1,0x0,1667⟩,
  ⟨[27,16,9,9,8],0x1,0x0,1795⟩,
  ⟨[28,11,10,10,10],0x1,0x0,1438⟩,
  ⟨[28,11,11,10,9],0x1,0x0,1443⟩]
def gateData240 : Array RowGate := #[
  ⟨[28,11,11,11,8],0x1,0x0,1446⟩,
  ⟨[28,12,10,10,9],0x1,0x0,1466⟩,
  ⟨[28,12,11,9,9],0x1,0x0,1469⟩,
  ⟨[28,12,11,10,8],0x1,0x0,1471⟩,
  ⟨[28,12,11,11,7],0x1,0x0,1474⟩,
  ⟨[28,12,12,9,8],0x1,0x0,1479⟩,
  ⟨[28,12,12,10,7],0x1,0x0,1481⟩,
  ⟨[28,13,10,9,9],0x1,0x0,1503⟩,
  ⟨[28,13,10,10,8],0x1,0x0,1505⟩,
  ⟨[28,13,11,9,8],0x1,0x0,1508⟩,
  ⟨[28,13,11,10,7],0x1,0x0,1510⟩,
  ⟨[28,14,9,9,9],0x1,0x0,1564⟩,
  ⟨[28,14,10,9,8],0x1,0x0,1565⟩,
  ⟨[28,14,10,10,7],0x1,0x0,1567⟩,
  ⟨[28,15,9,9,8],0x1,0x0,1663⟩,
  ⟨[29,10,10,10,10],0x1,0x0,1425⟩]
def gateData241 : Array RowGate := #[
  ⟨[29,11,10,10,9],0x1,0x0,1437⟩,
  ⟨[29,11,11,9,9],0x1,0x0,1440⟩,
  ⟨[29,11,11,10,8],0x1,0x0,1442⟩,
  ⟨[29,11,11,11,7],0x1,0x0,1445⟩,
  ⟨[29,12,10,9,9],0x1,0x0,1463⟩,
  ⟨[29,12,10,10,8],0x1,0x0,1465⟩,
  ⟨[29,12,11,9,8],0x1,0x0,1468⟩,
  ⟨[29,12,11,10,7],0x1,0x0,1470⟩,
  ⟨[29,13,9,9,9],0x1,0x0,1501⟩,
  ⟨[29,13,10,9,8],0x1,0x0,1502⟩,
  ⟨[29,13,10,10,7],0x1,0x0,1504⟩,
  ⟨[29,14,9,9,8],0x1,0x0,1563⟩,
  ⟨[30,10,10,10,9],0x1,0x0,1424⟩,
  ⟨[30,11,10,9,9],0x1,0x0,1434⟩,
  ⟨[30,11,10,10,8],0x1,0x0,1436⟩,
  ⟨[30,11,11,9,8],0x1,0x0,1439⟩]
def gateData242 : Array RowGate := #[
  ⟨[30,11,11,10,7],0x1,0x0,1441⟩,
  ⟨[30,12,9,9,9],0x1,0x0,1461⟩,
  ⟨[30,12,10,9,8],0x1,0x0,1462⟩,
  ⟨[30,12,10,10,7],0x1,0x0,1464⟩,
  ⟨[30,13,9,9,8],0x1,0x0,1500⟩,
  ⟨[31,10,10,9,9],0x1,0x0,1421⟩,
  ⟨[31,10,10,10,8],0x1,0x0,1423⟩,
  ⟨[31,11,9,9,9],0x1,0x0,1432⟩,
  ⟨[31,11,10,9,8],0x1,0x0,1433⟩,
  ⟨[31,11,10,10,7],0x1,0x0,1435⟩,
  ⟨[31,12,9,9,8],0x1,0x0,1460⟩,
  ⟨[32,10,9,9,9],0x1,0x0,1419⟩,
  ⟨[32,10,10,9,8],0x1,0x0,1420⟩,
  ⟨[32,10,10,10,7],0x1,0x0,1422⟩,
  ⟨[32,11,9,9,8],0x1,0x0,1431⟩,
  ⟨[33,9,9,9,9],0x1,0x0,1408⟩]
def gateData243 : Array RowGate := #[
  ⟨[33,10,9,9,8],0x1,0x0,1418⟩,
  ⟨[34,9,9,9,8],0x1,0x0,1407⟩,
  ⟨[6,12,12,12,12,15],0x1,0x0,3027⟩,
  ⟨[6,12,12,12,13,14],0x1,0x0,3028⟩,
  ⟨[6,12,12,13,13,13],0x1,0x0,3029⟩,
  ⟨[7,10,10,13,13,16],0x1,0x0,2925⟩,
  ⟨[7,10,10,13,14,15],0x1,0x0,2926⟩,
  ⟨[7,10,11,11,11,19],0x1,0x0,2927⟩,
  ⟨[7,10,11,11,12,18],0x1,0x0,2928⟩,
  ⟨[7,10,11,11,13,17],0x1,0x0,2929⟩,
  ⟨[7,10,11,11,14,16],0x1,0x0,2930⟩,
  ⟨[7,10,11,11,15,15],0x1,0x0,2931⟩,
  ⟨[7,10,11,12,13,16],0x1,0x0,2932⟩,
  ⟨[7,10,11,12,14,15],0x1,0x0,2933⟩,
  ⟨[7,10,13,13,13,13],0x1,0x0,2934⟩,
  ⟨[7,11,11,11,13,16],0x1,0x0,2963⟩]
def gateData244 : Array RowGate := #[
  ⟨[7,11,11,11,14,15],0x1,0x0,2964⟩,
  ⟨[7,11,12,12,12,15],0x1,0x0,2966⟩,
  ⟨[7,11,12,12,13,14],0x1,0x0,2967⟩,
  ⟨[7,11,12,13,13,13],0x1,0x0,2968⟩,
  ⟨[8,9,10,13,13,16],0x1,0x0,2910⟩,
  ⟨[8,9,10,13,14,15],0x1,0x0,2911⟩,
  ⟨[9,9,9,9,9,9],0x1,0x0,2900⟩,
  ⟨[9,9,9,9,10,14],0x1,0x0,2901⟩,
  ⟨[9,9,9,9,10,15],0x1,0x0,2902⟩,
  ⟨[9,9,9,9,11,14],0x1,0x0,2903⟩,
  ⟨[9,9,9,9,12,12],0x1,0x0,2904⟩,
  ⟨[9,9,9,9,12,13],0x1,0x0,2905⟩,
  ⟨[9,9,9,9,13,11],0x1,0x0,2906⟩,
  ⟨[9,9,9,10,10,14],0x1,0x0,2907⟩,
  ⟨[9,9,9,10,12,12],0x1,0x0,2908⟩,
  ⟨[9,9,9,13,10,11],0x1,0x0,2909⟩]
def gateData245 : Array RowGate := #[
  ⟨[9,10,10,10,10,11],0x1,0x0,2922⟩,
  ⟨[9,10,10,10,10,12],0x1,0x0,2923⟩,
  ⟨[9,10,10,11,10,11],0x1,0x0,2924⟩,
  ⟨[9,12,12,12,12,12],0x1,0x0,3026⟩,
  ⟨[9,16,9,9,9,9],0x1,0x0,3175⟩,
  ⟨[10,10,9,9,9,9],0x1,0x0,2913⟩,
  ⟨[10,10,10,9,9,8],0x1,0x0,2914⟩,
  ⟨[10,10,10,9,9,9],0x1,0x0,2915⟩,
  ⟨[10,10,10,10,10,9],0x1,0x0,2920⟩,
  ⟨[10,10,10,10,10,11],0x1,0x0,2922⟩,
  ⟨[10,10,10,10,10,12],0x1,0x0,2923⟩,
  ⟨[10,10,10,11,10,11],0x1,0x0,2924⟩,
  ⟨[11,10,9,9,9,9],0x1,0x0,2913⟩,
  ⟨[11,10,10,9,9,8],0x1,0x0,2914⟩,
  ⟨[11,10,10,9,9,9],0x1,0x0,2915⟩,
  ⟨[11,11,9,9,9,8],0x1,0x0,2935⟩]
def gateData246 : Array RowGate := #[
  ⟨[11,11,9,9,9,9],0x1,0x0,2936⟩,
  ⟨[11,11,10,9,9,8],0x1,0x0,2937⟩,
  ⟨[11,11,11,12,12,12],0x1,0x0,2965⟩,
  ⟨[12,12,12,12,11,10],0x1,0x0,3023⟩,
  ⟨[13,12,11,11,11,11],0x1,0x0,2996⟩,
  ⟨[13,12,12,11,11,10],0x1,0x0,3014⟩,
  ⟨[13,12,12,12,10,10],0x1,0x0,3020⟩,
  ⟨[13,12,12,12,11,9],0x1,0x0,3022⟩,
  ⟨[13,12,12,12,12,8],0x1,0x0,3025⟩,
  ⟨[13,13,11,11,11,10],0x1,0x0,3055⟩,
  ⟨[13,13,12,11,10,10],0x1,0x0,3068⟩,
  ⟨[13,13,12,11,11,9],0x1,0x0,3071⟩,
  ⟨[13,13,12,12,10,9],0x1,0x0,3076⟩,
  ⟨[13,13,12,12,11,8],0x1,0x0,3077⟩,
  ⟨[13,13,12,12,12,7],0x1,0x0,3078⟩,
  ⟨[13,13,13,10,10,10],0x1,0x0,3084⟩]
def gateData247 : Array RowGate := #[
  ⟨[13,13,13,11,10,9],0x1,0x0,3089⟩,
  ⟨[13,13,13,11,11,8],0x1,0x0,3091⟩,
  ⟨[13,13,13,12,9,9],0x1,0x0,3093⟩,
  ⟨[13,13,13,12,10,8],0x1,0x0,3095⟩,
  ⟨[13,13,13,13,9,8],0x1,0x0,3096⟩,
  ⟨[14,11,11,11,11,11],0x1,0x0,2962⟩,
  ⟨[14,12,11,11,11,10],0x1,0x0,2995⟩,
  ⟨[14,12,12,11,10,10],0x1,0x0,3010⟩,
  ⟨[14,12,12,11,11,9],0x1,0x0,3013⟩,
  ⟨[14,12,12,12,10,9],0x1,0x0,3019⟩,
  ⟨[14,12,12,12,11,8],0x1,0x0,3021⟩,
  ⟨[14,12,12,12,12,7],0x1,0x0,3024⟩,
  ⟨[14,13,11,11,10,10],0x1,0x0,3052⟩,
  ⟨[14,13,11,11,11,9],0x1,0x0,3054⟩,
  ⟨[14,13,12,10,10,10],0x1,0x0,3063⟩,
  ⟨[14,13,12,11,10,9],0x1,0x0,3067⟩]
def gateData248 : Array RowGate := #[
  ⟨[14,13,12,11,11,8],0x1,0x0,3070⟩,
  ⟨[14,13,12,12,9,9],0x1,0x0,3073⟩,
  ⟨[14,13,12,12,10,8],0x1,0x0,3075⟩,
  ⟨[14,13,13,10,10,9],0x1,0x0,3083⟩,
  ⟨[14,13,13,11,9,9],0x1,0x0,3086⟩,
  ⟨[14,13,13,11,10,8],0x1,0x0,3088⟩,
  ⟨[14,13,13,11,11,7],0x1,0x0,3090⟩,
  ⟨[14,13,13,12,9,8],0x1,0x0,3092⟩,
  ⟨[14,13,13,12,10,7],0x1,0x0,3094⟩,
  ⟨[14,14,11,10,10,10],0x1,0x0,3114⟩,
  ⟨[14,14,11,11,10,9],0x1,0x0,3118⟩,
  ⟨[14,14,11,11,11,8],0x1,0x0,3119⟩,
  ⟨[14,14,12,10,10,9],0x1,0x0,3126⟩,
  ⟨[14,14,12,11,9,9],0x1,0x0,3128⟩,
  ⟨[14,14,12,11,10,8],0x1,0x0,3129⟩,
  ⟨[14,14,12,11,11,7],0x1,0x0,3130⟩]
def gateData249 : Array RowGate := #[
  ⟨[14,14,12,12,9,8],0x1,0x0,3131⟩,
  ⟨[14,14,12,12,10,7],0x1,0x0,3132⟩,
  ⟨[14,14,13,10,9,9],0x1,0x0,3135⟩,
  ⟨[14,14,13,10,10,8],0x1,0x0,3136⟩,
  ⟨[14,14,13,11,9,8],0x1,0x0,3137⟩,
  ⟨[14,14,13,11,10,7],0x1,0x0,3138⟩,
  ⟨[14,14,14,9,9,9],0x1,0x0,3140⟩,
  ⟨[14,14,14,10,9,8],0x1,0x0,3141⟩,
  ⟨[14,14,14,10,10,7],0x1,0x0,3142⟩,
  ⟨[15,11,11,11,11,10],0x1,0x0,2961⟩,
  ⟨[15,12,11,11,10,10],0x1,0x0,2991⟩,
  ⟨[15,12,11,11,11,9],0x1,0x0,2994⟩,
  ⟨[15,12,12,10,10,10],0x1,0x0,3004⟩,
  ⟨[15,12,12,11,10,9],0x1,0x0,3009⟩,
  ⟨[15,12,12,11,11,8],0x1,0x0,3012⟩,
  ⟨[15,12,12,12,9,9],0x1,0x0,3016⟩]
def gateData250 : Array RowGate := #[
  ⟨[15,12,12,12,10,8],0x1,0x0,3018⟩,
  ⟨[15,13,11,10,10,10],0x1,0x0,3047⟩,
  ⟨[15,13,11,11,10,9],0x1,0x0,3051⟩,
  ⟨[15,13,11,11,11,8],0x1,0x0,3053⟩,
  ⟨[15,13,12,10,10,9],0x1,0x0,3062⟩,
  ⟨[15,13,12,11,9,9],0x1,0x0,3065⟩,
  ⟨[15,13,12,11,10,8],0x1,0x0,3066⟩,
  ⟨[15,13,12,11,11,7],0x1,0x0,3069⟩,
  ⟨[15,13,12,12,9,8],0x1,0x0,3072⟩,
  ⟨[15,13,12,12,10,7],0x1,0x0,3074⟩,
  ⟨[15,13,13,10,9,9],0x1,0x0,3081⟩,
  ⟨[15,13,13,10,10,8],0x1,0x0,3082⟩,
  ⟨[15,13,13,11,9,8],0x1,0x0,3085⟩,
  ⟨[15,13,13,11,10,7],0x1,0x0,3087⟩,
  ⟨[15,14,10,10,10,10],0x1,0x0,3106⟩,
  ⟨[15,14,11,10,10,9],0x1,0x0,3113⟩]
def gateData251 : Array RowGate := #[
  ⟨[15,14,11,11,9,9],0x1,0x0,3116⟩,
  ⟨[15,14,11,11,10,8],0x1,0x0,3117⟩,
  ⟨[15,14,12,10,9,9],0x1,0x0,3123⟩,
  ⟨[15,14,12,10,10,8],0x1,0x0,3125⟩,
  ⟨[15,14,12,11,9,8],0x1,0x0,3127⟩,
  ⟨[15,14,13,9,9,9],0x1,0x0,3134⟩,
  ⟨[15,14,14,9,9,8],0x1,0x0,3139⟩,
  ⟨[15,15,10,10,10,9],0x1,0x0,3152⟩,
  ⟨[15,15,11,10,9,9],0x1,0x0,3156⟩,
  ⟨[15,15,11,10,10,8],0x1,0x0,3158⟩,
  ⟨[15,15,11,11,9,8],0x1,0x0,3159⟩,
  ⟨[15,15,12,9,9,9],0x1,0x0,3161⟩,
  ⟨[15,15,12,10,9,8],0x1,0x0,3162⟩,
  ⟨[15,15,12,10,10,7],0x1,0x0,3163⟩,
  ⟨[15,15,13,9,9,8],0x1,0x0,3164⟩,
  ⟨[16,11,11,11,10,10],0x1,0x0,2957⟩]
def gateData252 : Array RowGate := #[
  ⟨[16,11,11,11,11,9],0x1,0x0,2960⟩,
  ⟨[16,12,11,10,10,10],0x1,0x0,2986⟩,
  ⟨[16,12,11,11,10,9],0x1,0x0,2990⟩,
  ⟨[16,12,11,11,11,8],0x1,0x0,2993⟩,
  ⟨[16,12,12,10,10,9],0x1,0x0,3003⟩,
  ⟨[16,12,12,11,9,9],0x1,0x0,3006⟩,
  ⟨[16,12,12,11,10,8],0x1,0x0,3008⟩,
  ⟨[16,12,12,11,11,7],0x1,0x0,3011⟩,
  ⟨[16,12,12,12,9,8],0x1,0x0,3015⟩,
  ⟨[16,12,12,12,10,7],0x1,0x0,3017⟩,
  ⟨[16,13,10,10,10,10],0x1,0x0,3039⟩,
  ⟨[16,13,11,10,10,9],0x1,0x0,3046⟩,
  ⟨[16,13,11,11,9,9],0x1,0x0,3049⟩,
  ⟨[16,13,11,11,10,8],0x1,0x0,3050⟩,
  ⟨[16,13,12,10,9,9],0x1,0x0,3059⟩,
  ⟨[16,13,12,10,10,8],0x1,0x0,3061⟩]
def gateData253 : Array RowGate := #[
  ⟨[16,13,12,11,9,8],0x1,0x0,3064⟩,
  ⟨[16,13,13,9,9,9],0x1,0x0,3080⟩,
  ⟨[16,14,10,10,10,9],0x1,0x0,3105⟩,
  ⟨[16,14,11,10,9,9],0x1,0x0,3110⟩,
  ⟨[16,14,11,10,10,8],0x1,0x0,3112⟩,
  ⟨[16,14,11,11,9,8],0x1,0x0,3115⟩,
  ⟨[16,14,12,9,9,9],0x1,0x0,3121⟩,
  ⟨[16,14,12,10,9,8],0x1,0x0,3122⟩,
  ⟨[16,14,12,10,10,7],0x1,0x0,3124⟩,
  ⟨[16,14,13,9,9,8],0x1,0x0,3133⟩,
  ⟨[16,15,10,10,9,9],0x1,0x0,3149⟩,
  ⟨[16,15,10,10,10,8],0x1,0x0,3151⟩,
  ⟨[16,15,11,9,9,9],0x1,0x0,3154⟩,
  ⟨[16,15,11,10,9,8],0x1,0x0,3155⟩,
  ⟨[16,15,11,10,10,7],0x1,0x0,3157⟩,
  ⟨[16,15,12,9,9,8],0x1,0x0,3160⟩]
def gateData254 : Array RowGate := #[
  ⟨[16,16,10,9,9,9],0x1,0x0,3177⟩,
  ⟨[16,16,10,10,9,8],0x1,0x0,3178⟩,
  ⟨[16,16,10,10,10,7],0x1,0x0,3179⟩,
  ⟨[16,16,11,9,9,8],0x1,0x0,3180⟩,
  ⟨[17,11,11,10,10,10],0x1,0x0,2952⟩,
  ⟨[17,11,11,11,10,9],0x1,0x0,2956⟩,
  ⟨[17,11,11,11,11,8],0x1,0x0,2959⟩,
  ⟨[17,12,10,10,10,10],0x1,0x0,2978⟩,
  ⟨[17,12,11,10,10,9],0x1,0x0,2985⟩,
  ⟨[17,12,11,11,9,9],0x1,0x0,2988⟩,
  ⟨[17,12,11,11,10,8],0x1,0x0,2989⟩,
  ⟨[17,12,11,11,11,7],0x1,0x0,2992⟩,
  ⟨[17,12,12,10,9,9],0x1,0x0,3000⟩,
  ⟨[17,12,12,10,10,8],0x1,0x0,3002⟩,
  ⟨[17,12,12,11,9,8],0x1,0x0,3005⟩,
  ⟨[17,12,12,11,10,7],0x1,0x0,3007⟩]
def gateData255 : Array RowGate := #[
  ⟨[17,13,10,10,10,9],0x1,0x0,3038⟩,
  ⟨[17,13,11,10,9,9],0x1,0x0,3043⟩,
  ⟨[17,13,11,10,10,8],0x1,0x0,3045⟩,
  ⟨[17,13,11,11,9,8],0x1,0x0,3048⟩,
  ⟨[17,13,12,9,9,9],0x1,0x0,3057⟩,
  ⟨[17,13,12,10,9,8],0x1,0x0,3058⟩,
  ⟨[17,13,12,10,10,7],0x1,0x0,3060⟩,
  ⟨[17,13,13,9,9,8],0x1,0x0,3079⟩,
  ⟨[17,14,10,10,9,9],0x1,0x0,3102⟩,
  ⟨[17,14,10,10,10,8],0x1,0x0,3104⟩,
  ⟨[17,14,11,9,9,9],0x1,0x0,3108⟩,
  ⟨[17,14,11,10,9,8],0x1,0x0,3109⟩,
  ⟨[17,14,11,10,10,7],0x1,0x0,3111⟩,
  ⟨[17,14,12,9,9,8],0x1,0x0,3120⟩,
  ⟨[17,15,10,9,9,9],0x1,0x0,3147⟩,
  ⟨[17,15,10,10,9,8],0x1,0x0,3148⟩]
def gateData256 : Array RowGate := #[
  ⟨[17,15,10,10,10,7],0x1,0x0,3150⟩,
  ⟨[17,15,11,9,9,8],0x1,0x0,3153⟩,
  ⟨[17,16,9,9,9,9],0x1,0x0,3175⟩,
  ⟨[17,16,10,9,9,8],0x1,0x0,3176⟩,
  ⟨[17,17,9,9,9,8],0x1,0x0,3208⟩,
  ⟨[18,11,10,10,10,10],0x1,0x0,2944⟩,
  ⟨[18,11,11,10,10,9],0x1,0x0,2951⟩,
  ⟨[18,11,11,11,9,9],0x1,0x0,2954⟩,
  ⟨[18,11,11,11,10,8],0x1,0x0,2955⟩,
  ⟨[18,11,11,11,11,7],0x1,0x0,2958⟩,
  ⟨[18,12,10,10,10,9],0x1,0x0,2977⟩,
  ⟨[18,12,11,10,9,9],0x1,0x0,2982⟩,
  ⟨[18,12,11,10,10,8],0x1,0x0,2984⟩,
  ⟨[18,12,11,11,9,8],0x1,0x0,2987⟩,
  ⟨[18,12,12,9,9,9],0x1,0x0,2998⟩,
  ⟨[18,12,12,10,9,8],0x1,0x0,2999⟩]
def gateData257 : Array RowGate := #[
  ⟨[18,12,12,10,10,7],0x1,0x0,3001⟩,
  ⟨[18,13,10,10,9,9],0x1,0x0,3035⟩,
  ⟨[18,13,10,10,10,8],0x1,0x0,3037⟩,
  ⟨[18,13,11,9,9,9],0x1,0x0,3041⟩,
  ⟨[18,13,11,10,9,8],0x1,0x0,3042⟩,
  ⟨[18,13,11,10,10,7],0x1,0x0,3044⟩,
  ⟨[18,13,12,9,9,8],0x1,0x0,3056⟩,
  ⟨[18,14,10,9,9,9],0x1,0x0,3100⟩,
  ⟨[18,14,10,10,9,8],0x1,0x0,3101⟩,
  ⟨[18,14,10,10,10,7],0x1,0x0,3103⟩,
  ⟨[18,14,11,9,9,8],0x1,0x0,3107⟩,
  ⟨[18,15,9,9,9,9],0x1,0x0,3145⟩,
  ⟨[18,15,10,9,9,8],0x1,0x0,3146⟩,
  ⟨[18,16,9,9,9,8],0x1,0x0,3174⟩,
  ⟨[19,10,10,10,10,10],0x1,0x0,2921⟩,
  ⟨[19,11,10,10,10,9],0x1,0x0,2943⟩]
def gateData258 : Array RowGate := #[
  ⟨[19,11,11,10,9,9],0x1,0x0,2948⟩,
  ⟨[19,11,11,10,10,8],0x1,0x0,2950⟩,
  ⟨[19,11,11,11,9,8],0x1,0x0,2953⟩,
  ⟨[19,12,10,10,9,9],0x1,0x0,2974⟩,
  ⟨[19,12,10,10,10,8],0x1,0x0,2976⟩,
  ⟨[19,12,11,9,9,9],0x1,0x0,2980⟩,
  ⟨[19,12,11,10,9,8],0x1,0x0,2981⟩,
  ⟨[19,12,11,10,10,7],0x1,0x0,2983⟩,
  ⟨[19,12,12,9,9,8],0x1,0x0,2997⟩,
  ⟨[19,13,10,9,9,9],0x1,0x0,3033⟩,
  ⟨[19,13,10,10,9,8],0x1,0x0,3034⟩,
  ⟨[19,13,10,10,10,7],0x1,0x0,3036⟩,
  ⟨[19,13,11,9,9,8],0x1,0x0,3040⟩,
  ⟨[19,14,9,9,9,9],0x1,0x0,3098⟩,
  ⟨[19,14,10,9,9,8],0x1,0x0,3099⟩,
  ⟨[19,15,9,9,9,8],0x1,0x0,3144⟩]
def gateData259 : Array RowGate := #[
  ⟨[20,10,10,10,10,9],0x1,0x0,2920⟩,
  ⟨[20,11,10,10,9,9],0x1,0x0,2940⟩,
  ⟨[20,11,10,10,10,8],0x1,0x0,2942⟩,
  ⟨[20,11,11,9,9,9],0x1,0x0,2946⟩,
  ⟨[20,11,11,10,9,8],0x1,0x0,2947⟩,
  ⟨[20,11,11,10,10,7],0x1,0x0,2949⟩,
  ⟨[20,12,10,9,9,9],0x1,0x0,2972⟩,
  ⟨[20,12,10,10,9,8],0x1,0x0,2973⟩,
  ⟨[20,12,10,10,10,7],0x1,0x0,2975⟩,
  ⟨[20,12,11,9,9,8],0x1,0x0,2979⟩,
  ⟨[20,13,9,9,9,9],0x1,0x0,3031⟩,
  ⟨[20,13,10,9,9,8],0x1,0x0,3032⟩,
  ⟨[20,14,9,9,9,8],0x1,0x0,3097⟩,
  ⟨[21,10,10,10,9,9],0x1,0x0,2917⟩,
  ⟨[21,10,10,10,10,8],0x1,0x0,2919⟩,
  ⟨[21,11,10,9,9,9],0x1,0x0,2938⟩]
def gateData260 : Array RowGate := #[
  ⟨[21,11,10,10,9,8],0x1,0x0,2939⟩,
  ⟨[21,11,10,10,10,7],0x1,0x0,2941⟩,
  ⟨[21,11,11,9,9,8],0x1,0x0,2945⟩,
  ⟨[21,12,9,9,9,9],0x1,0x0,2970⟩,
  ⟨[21,12,10,9,9,8],0x1,0x0,2971⟩,
  ⟨[21,13,9,9,9,8],0x1,0x0,3030⟩,
  ⟨[22,10,10,9,9,9],0x1,0x0,2915⟩,
  ⟨[22,10,10,10,9,8],0x1,0x0,2916⟩,
  ⟨[22,10,10,10,10,7],0x1,0x0,2918⟩,
  ⟨[22,11,9,9,9,9],0x1,0x0,2936⟩,
  ⟨[22,11,10,9,9,8],0x1,0x0,2937⟩,
  ⟨[22,12,9,9,9,8],0x1,0x0,2969⟩,
  ⟨[23,10,9,9,9,9],0x1,0x0,2913⟩,
  ⟨[23,10,10,9,9,8],0x1,0x0,2914⟩,
  ⟨[23,11,9,9,9,8],0x1,0x0,2935⟩,
  ⟨[24,9,9,9,9,9],0x1,0x0,2900⟩]
def gateData261 : Array RowGate := #[
  ⟨[24,10,9,9,9,8],0x1,0x0,2912⟩,
  ⟨[25,9,9,9,9,8],0x1,0x0,2899⟩,
  ⟨[7,10,10,10,10,10,12],0x1,0x0,3930⟩,
  ⟨[7,10,10,10,11,10,11],0x1,0x0,3931⟩,
  ⟨[8,9,9,9,9,10,15],0x1,0x0,3912⟩,
  ⟨[8,9,9,9,9,11,14],0x1,0x0,3913⟩,
  ⟨[8,9,9,9,9,12,13],0x1,0x0,3915⟩,
  ⟨[8,9,9,9,10,10,14],0x1,0x0,3917⟩,
  ⟨[8,9,9,9,10,12,12],0x1,0x0,3918⟩,
  ⟨[8,9,9,9,13,10,11],0x1,0x0,3919⟩,
  ⟨[8,9,10,10,10,10,12],0x1,0x0,3921⟩,
  ⟨[8,9,10,10,11,10,11],0x1,0x0,3922⟩,
  ⟨[8,9,16,9,9,9,9],0x1,0x0,3924⟩,
  ⟨[8,10,10,10,10,10,11],0x1,0x0,3929⟩,
  ⟨[9,9,9,9,9,10,14],0x1,0x0,3911⟩,
  ⟨[9,9,9,9,9,12,12],0x1,0x0,3914⟩]
def gateData262 : Array RowGate := #[
  ⟨[9,9,9,9,9,13,11],0x1,0x0,3916⟩,
  ⟨[9,9,10,10,10,10,11],0x1,0x0,3920⟩,
  ⟨[10,10,10,10,10,10,9],0x1,0x0,3928⟩,
  ⟨[11,11,10,10,9,9,9],0x1,0x0,3934⟩,
  ⟨[11,11,11,9,9,9,9],0x1,0x0,3936⟩,
  ⟨[11,11,11,10,9,9,8],0x1,0x0,3937⟩,
  ⟨[12,10,10,10,9,9,9],0x1,0x0,3927⟩,
  ⟨[12,11,10,9,9,9,9],0x1,0x0,3932⟩,
  ⟨[12,11,10,10,9,9,8],0x1,0x0,3933⟩,
  ⟨[12,11,11,9,9,9,8],0x1,0x0,3935⟩,
  ⟨[13,10,10,9,9,9,9],0x1,0x0,3925⟩,
  ⟨[13,10,10,10,9,9,8],0x1,0x0,3926⟩,
  ⟨[15,9,9,9,9,9,9],0x1,0x0,3910⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168,gateData169,gateData170,gateData171,gateData172,gateData173,gateData174,gateData175,gateData176,gateData177,gateData178,gateData179,gateData180,gateData181,gateData182,gateData183,gateData184,gateData185,gateData186,gateData187,gateData188,gateData189,gateData190,gateData191,gateData192,gateData193,gateData194,gateData195,gateData196,gateData197,gateData198,gateData199,gateData200,gateData201,gateData202,gateData203,gateData204,gateData205,gateData206,gateData207,gateData208,gateData209,gateData210,gateData211,gateData212,gateData213,gateData214,gateData215,gateData216,gateData217,gateData218,gateData219,gateData220,gateData221,gateData222,gateData223,gateData224,gateData225,gateData226,gateData227,gateData228,gateData229,gateData230,gateData231,gateData232,gateData233,gateData234,gateData235,gateData236,gateData237,gateData238,gateData239,gateData240,gateData241,gateData242,gateData243,gateData244,gateData245,gateData246,gateData247,gateData248,gateData249,gateData250,gateData251,gateData252,gateData253,gateData254,gateData255,gateData256,gateData257,gateData258,gateData259,gateData260,gateData261,gateData262]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 4205
def origins : ℕ → List ℕ
  | 2 => [361]
  | 3 => [1349,1338,1327,1315,1303,1290,1277,1263,1249,1234,1219,360]
  | 4 => [2617,2570,2518,2460,2403,2351,1383,2510,2452,2395,2343,2299,1375,2387,2335,2291,1367,2282,2249,1358,1348,1337,1326,1314,1302,1289,1276,1262,1248,1233,1218,359]
  | 5 => [3600,3531,3458,3389,3330,2839,3446,3373,3312,2821,2894,2895,2800,2775,2746,2713,2676,2634,2587,2535,2477,2420,1400,2896,2897,2898,2795,3241,2770,2741,2708,2671,2629,2582,2530,2472,2415,1395,3207,2735,2702,2665,2623,2576,2524,2466,2409,2357,1389,2659,2616,2569,2517,2459,2402,2350,1382,2562,2509,2451,2394,2342,2298,1374,2444,2386,2334,2290,1366,2326,2281,2248,1357,2240,1347,1336,1325,1313,1301,1288,1275,1261,1247,1232,1217,1203,358]
  | 6 => [3890,3891,3823,3892,3798,3769,3732,3687,3632,3567,3496,2877,3762,3723,3678,3623,3558,3487,3418,2868,3669,3612,3547,3476,3407,2857,3535,3462,3393,3334,2843,3377,3316,2825,3262,2804,2779,2750,2717,2680,2638,2591,2539,2481,1404,3714,3665,3608,3543,3472,3403,2853,3599,3530,3457,3388,3329,2838,3445,3372,3311,2820,3297,3258,2799,2774,2745,2712,2675,2633,2586,2534,2476,2419,1399,3519,3441,3368,3307,2816,3358,3293,3254,2794,3240,2769,2740,2707,2670,2628,2581,2529,2471,2414,1394,3280,3235,2764,3206,2734,2701,2664,2622,2575,2523,2465,2408,2356,1388,2696,2658,2615,2568,2516,2458,2401,2349,1381,2609,2561,2508,2450,2393,2341,2297,1373,2502,2443,2385,2333,2289,1365,2378,2325,2280,2247,1356,2273,2239,1346,2210,1335,1324,1312,1300,1287,1274,1260,1246,1231,1216,1202,357]
  | 7 => [4178,4179,4168,4161,4152,4139,4121,4096,4066,3885,4149,4135,4117,4092,4062,3881,4112,4086,4056,4029,3875,3893,3894,3866,3992,3853,3836,3813,3784,3747,3702,3647,3582,2892,3895,3896,3897,3898,3899,3872,4079,3900,3901,3863,4013,3989,3850,3833,3810,3781,3744,3699,3644,3579,2889,4041,4009,3985,3846,3976,3829,3806,3777,3740,3695,3640,3575,3504,2885,3902,3800,3771,3734,3689,3634,3569,3498,2879,3725,3680,3625,3560,3489,3420,2870,3614,3549,3478,3409,2859,3464,3395,3336,2845,3318,2827,2806,2781,2752,2719,2682,2640,2593,2541,2483,1406,4105,4075,3903,3904,3859,4039,4007,3983,3844,3974,3827,3804,3775,3738,3693,3638,3573,3502,2883,3905,3906,3822,3907,3797,3768,3731,3686,3631,3566,3495,2876,3761,3722,3677,3622,3557,3486,3417,2867,3668,3611,3546,3475,3406,2856,3534,3461,3392,3333,2842,3376,3315,2824,3261,2803,2778,2749,2716,2679,2637,2590,2538,2480,1403,3963,3950,3791,3758,3719,3674,3619,3554,3483,3414,2864,3713,3664,3607,3542,3471,3402,2852,3598,3529,3456,3387,3328,2837,3444,3371,3310,2819,3296,3257,2798,2773,2744,2711,2674,2632,2585,2533,2475,2418,1398,3657,3595,3526,3453,3384,3325,2834,3518,3440,3367,3306,2815,3357,3292,3253,2793,3239,2768,2739,2706,2669,2627,2580,2528,2470,2413,1393,3431,3353,3288,3249,2789,3279,3234,2763,3205,2733,2700,2663,2621,2574,2522,2464,2407,2355,1387,3223,3201,2729,2695,2657,2614,2567,2515,2457,2400,2348,1380,2652,2608,2560,2507,2449,2392,2340,2296,1372,2555,2501,2442,2384,2332,2288,1364,2436,2377,2324,2279,2246,1355,2318,2272,2238,1345,2231,2209,1334,1323,1311,1299,1286,1273,1259,1245,1230,1215,1201,1189,356]
  | 8 => [4188,4180,4181,4182,4177,4183,4185,4184,4176,4201,4174,4171,4165,4156,4143,4125,4100,3889,4203,4200,4173,4197,4170,4164,4155,4142,4124,4099,3888,4162,4153,4140,4122,4097,4067,3886,4136,4118,4093,4063,3882,4087,4057,4030,3876,4022,3867,3854,3837,3814,3785,3748,3703,3648,2893,4186,4187,4167,4160,4151,4138,4120,4095,4065,3884,4148,4134,4116,4091,4061,3880,4111,4085,4055,4028,3874,3908,3909,3865,3991,3852,3835,3812,3783,3746,3701,3646,3581,2891,4130,4109,4083,4053,4026,3871,4078,4048,4020,3862,4012,3988,3849,3832,3809,3780,3743,3698,3643,3578,2888,4040,4008,3984,3845,3975,3828,3805,3776,3739,3694,3639,3574,3503,2884,3956,3799,3770,3733,3688,3633,3568,3497,2878,3724,3679,3624,3559,3488,3419,2869,3613,3548,3477,3408,2858,3463,3394,3335,2844,3317,2826,2805,2780,2751,2718,2681,2639,2592,2540,2482,1405,4189,4158,4146,4132,4114,4089,4059,3878,4129,4108,4082,4052,4025,3870,4077,4047,4019,3861,4011,3987,3848,3831,3808,3779,3742,3697,3642,3577,2887,4104,4074,4045,4017,3858,4038,4006,3982,3843,3973,3826,3803,3774,3737,3692,3637,3572,3501,2882,4000,3970,3821,3955,3796,3767,3730,3685,3630,3565,3494,2875,3760,3721,3676,3621,3556,3485,3416,2866,3667,3610,3545,3474,3405,2855,3533,3460,3391,3332,2841,3375,3314,2823,3260,2802,2777,2748,2715,2678,2636,2589,2537,2479,1402,4070,4035,4003,3979,3840,3998,3968,3819,3953,3794,3765,3728,3683,3628,3563,3492,2873,3962,3949,3790,3757,3718,3673,3618,3553,3482,3413,2863,3712,3663,3606,3541,3470,3401,2851,3597,3528,3455,3386,3327,2836,3443,3370,3309,2818,3295,3256,2797,2772,2743,2710,2673,2631,2584,2532,2474,2417,1397,3944,3753,3710,3661,3604,3539,3468,3399,2849,3656,3594,3525,3452,3383,3324,2833,3517,3439,3366,3305,2814,3356,3291,3252,2792,3238,2767,2738,2705,2668,2626,2579,2527,2469,2412,1392,3588,3514,3436,3363,3302,2811,3430,3352,3287,3248,2788,3278,3233,2762,3204,2732,2699,2662,2620,2573,2521,2463,2406,2354,1386,3345,3275,3230,2759,3222,3200,2728,2694,2656,2613,2566,2514,2456,2399,2347,1379,3191,2690,2651,2607,2559,2506,2448,2391,2339,2295,1371,2603,2554,2500,2441,2383,2331,2287,1363,2495,2435,2376,2323,2278,2245,1354,2371,2317,2271,2237,1344,2265,2230,2208,1333,2202,1322,1310,1298,1285,1272,1258,1244,1229,1214,1200,1188,355]
  | 9 => [4204,4190,4192,4191,4175,4202,4199,4172,4196,4169,4163,4154,4141,4123,4098,3887,4198,4195,4166,4159,4150,4137,4119,4094,4064,3883,4147,4133,4115,4090,4060,3879,4110,4084,4054,4027,3873,4049,4021,3864,3990,3851,3834,3811,3782,3745,3700,3645,3580,2890,4193,4157,4145,4131,4113,4088,4058,3877,4128,4107,4081,4051,4024,3869,4076,4046,4018,3860,4010,3986,3847,3830,3807,3778,3741,3696,3641,3576,2886,4103,4073,4044,4016,3857,4037,4005,3981,3842,3972,3825,3802,3773,3736,3691,3636,3571,3500,2881,3999,3969,3820,3954,3795,3766,3729,3684,3629,3564,3493,2874,3759,3720,3675,3620,3555,3484,3415,2865,3666,3609,3544,3473,3404,2854,3532,3459,3390,3331,2840,3374,3313,2822,3259,2801,2776,2747,2714,2677,2635,2588,2536,2478,1401,4194,4144,4127,4106,4080,4050,4023,3868,4102,4072,4043,4015,3856,4036,4004,3980,3841,3971,3824,3801,3772,3735,3690,3635,3570,3499,2880,4069,4034,4002,3978,3839,3997,3967,3818,3952,3793,3764,3727,3682,3627,3562,3491,2872,3961,3948,3789,3756,3717,3672,3617,3552,3481,3412,2862,3711,3662,3605,3540,3469,3400,2850,3596,3527,3454,3385,3326,2835,3442,3369,3308,2817,3294,3255,2796,2771,2742,2709,2672,2630,2583,2531,2473,2416,1396,4032,3995,3965,3816,3960,3947,3788,3755,3716,3671,3616,3551,3480,3411,2861,3943,3752,3709,3660,3603,3538,3467,3398,2848,3655,3593,3524,3451,3382,3323,2832,3516,3438,3365,3304,2813,3355,3290,3251,2791,3237,2766,2737,2704,2667,2625,2578,2526,2468,2411,1391,3923,3706,3653,3591,3522,3449,3380,3321,2830,3587,3513,3435,3362,3301,2810,3429,3351,3286,3247,2787,3277,3232,2761,3203,2731,2698,2661,2619,2572,2520,2462,2405,2353,1385,3509,3427,3349,3284,3245,2785,3344,3274,3229,2758,3221,3199,2727,2693,2655,2612,2565,2513,2455,2398,2346,1378,3268,3218,3196,2724,3190,2689,2650,2606,2558,2505,2447,2390,2338,2294,1370,3173,2647,2602,2553,2499,2440,2382,2330,2286,1362,2549,2494,2434,2375,2322,2277,2244,1353,2430,2370,2316,2270,2236,1343,2311,2264,2229,2207,1332,2224,2201,1321,2179,1309,1297,1284,1271,1257,1243,1228,1213,1199,1187,1176,354]
  | 10 => [4126,4101,4071,4042,4014,3855,4068,4033,4001,3977,3838,3996,3966,3817,3951,3792,3763,3726,3681,3626,3561,3490,2871,4031,3994,3964,3815,3959,3946,3787,3754,3715,3670,3615,3550,3479,3410,2860,3942,3751,3708,3659,3602,3537,3466,3397,2847,3654,3592,3523,3450,3381,3322,2831,3515,3437,3364,3303,2812,3354,3289,3250,2790,3236,2765,2736,2703,2666,2624,2577,2525,2467,2410,1390,3993,3958,3945,3786,3941,3750,3707,3658,3601,3536,3465,3396,2846,3939,3705,3652,3590,3521,3448,3379,3320,2829,3586,3512,3434,3361,3300,2809,3428,3350,3285,3246,2786,3276,3231,2760,3202,2730,2697,2660,2618,2571,2519,2461,2404,2352,1384,3650,3585,3511,3433,3360,3299,2808,3508,3426,3348,3283,3244,2784,3343,3273,3228,2757,3220,3198,2726,2692,2654,2611,2564,2512,2454,2397,2345,1377,3423,3341,3271,3226,2755,3267,3217,3195,2723,3189,2688,2649,2605,2557,2504,2446,2389,2337,2293,1369,3213,3187,2686,3172,2646,2601,2552,2498,2439,2381,2329,2285,1361,2598,2548,2493,2433,2374,2321,2276,2243,1352,2490,2429,2369,2315,2269,2235,1342,2365,2310,2263,2228,2206,1331,2259,2223,2200,1320,2195,2178,1308,1296,1283,1270,1256,1242,1227,1212,1198,1186,1175,353]
  | 11 => [3957,3940,3749,3938,3704,3651,3589,3520,3447,3378,3319,2828,3649,3584,3510,3432,3359,3298,2807,3507,3425,3347,3282,3243,2783,3342,3272,3227,2756,3219,3197,2725,2691,2653,2610,2563,2511,2453,2396,2344,1376,3583,3506,3424,3346,3281,3242,2782,3422,3340,3270,3225,2754,3266,3216,3194,2722,3188,2687,2648,2604,2556,2503,2445,2388,2336,2292,1368,3338,3265,3215,3193,2721,3212,3186,2685,3171,2645,2600,2551,2497,2438,2380,2328,2284,1360,3183,3169,2643,2597,2547,2492,2432,2373,2320,2275,2242,1351,2545,2489,2428,2368,2314,2268,2234,1341,2425,2364,2309,2262,2227,2205,1330,2306,2258,2222,2199,1319,2218,2194,2177,1307,2173,1295,1282,1269,1255,1241,1226,1211,1197,1185,1174,1165,352]
  | 12 => [3505,3421,3339,3269,3224,2753,3337,3264,3214,3192,2720,3211,3185,2684,3170,2644,2599,2550,2496,2437,2379,2327,2283,1359,3263,3210,3184,2683,3182,3168,2642,2596,2546,2491,2431,2372,2319,2274,2241,1350,3166,2595,2544,2488,2427,2367,2313,2267,2233,1340,2486,2424,2363,2308,2261,2226,2204,1329,2361,2305,2257,2221,2198,1318,2254,2217,2193,2176,1306,2190,2172,1294,2149,1281,1268,1254,1240,1225,1210,1196,1184,1173,1164,351]
  | 13 => [3209,3181,3167,2641,3165,2594,2543,2487,2426,2366,2312,2266,2232,1339,3143,2542,2485,2423,2362,2307,2260,2225,2203,1328,2422,2360,2304,2256,2220,2197,1317,2302,2253,2216,2192,2175,1305,2214,2189,2171,1293,2168,2148,1280,1267,1253,1239,1224,1209,1195,1183,1172,1163,1155,350]
  | 14 => [2484,2421,2359,2303,2255,2219,2196,1316,2358,2301,2252,2215,2191,2174,1304,2251,2213,2188,2170,1292,2186,2167,2147,1279,2145,1266,1252,1238,1223,1208,1194,1182,1171,1162,1154,349]
  | 15 => [2300,2250,2212,2187,2169,1291,2211,2185,2166,2146,1278,2165,2144,1265,2107,1251,1237,1222,1207,1193,1181,1170,1161,1153,1147,348]
  | 16 => [2184,2164,2143,1264,2142,2106,1250,1236,1221,1206,1192,1180,1169,1160,1152,1146,347]
  | 17 => [2105,1235,1220,1205,1191,1179,1168,1159,1151,1145,1140,346]
  | 18 => [1204,1190,1178,1167,1158,1150,1144,1139,345]
  | 19 => [1177,1166,1157,1149,1143,1138,1133,344]
  | 20 => [1156,1148,1142,1137,1132,343]
  | 21 => [1141,1136,1131,1118,342]
  | 22 => [1130,1117,341]
  | 23 => [1093,340]
  | 24 => [339]
  | 25 => [338]
  | 26 => [337]
  | 27 => [336]
  | 28 => [335]
  | 29 => [334]
  | 30 => [333]
  | 31 => [332]
  | 32 => [331]
  | 33 => [330]
  | 34 => [329]
  | 35 => []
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
  | 69 => [34]
  | _ => []


end ToroidalSide69Irreducible
end

section
namespace ToroidalSide69Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide69Irreducible
end

section
namespace ToroidalSide69Irreducible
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
end ToroidalSide69Irreducible
end

section
namespace ToroidalSide69Irreducible
private theorem gateBlocks_0_16 (b : ℕ) (low : 0 ≤ b) (high : b < 16) : gateBlock b=true := by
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

private theorem gateBlocks_16_32 (b : ℕ) (low : 16 ≤ b) (high : b < 32) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_0_32 (b : ℕ) (low : 0 ≤ b) (high : b < 32) : gateBlock b=true := by
  by_cases bound : b < 16
  · exact gateBlocks_0_16 b low bound
  · exact gateBlocks_16_32 b (by omega) high

private theorem gateBlocks_32_48 (b : ℕ) (low : 32 ≤ b) (high : b < 48) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_48_56 (b : ℕ) (low : 48 ≤ b) (high : b < 56) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock48
  · exact gateBlock49
  · exact gateBlock50
  · exact gateBlock51
  · exact gateBlock52
  · exact gateBlock53
  · exact gateBlock54
  · exact gateBlock55

private theorem gateBlocks_56_65 (b : ℕ) (low : 56 ≤ b) (high : b < 65) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock56
  · exact gateBlock57
  · exact gateBlock58
  · exact gateBlock59
  · exact gateBlock60
  · exact gateBlock61
  · exact gateBlock62
  · exact gateBlock63
  · exact gateBlock64

private theorem gateBlocks_48_65 (b : ℕ) (low : 48 ≤ b) (high : b < 65) : gateBlock b=true := by
  by_cases bound : b < 56
  · exact gateBlocks_48_56 b low bound
  · exact gateBlocks_56_65 b (by omega) high

private theorem gateBlocks_32_65 (b : ℕ) (low : 32 ≤ b) (high : b < 65) : gateBlock b=true := by
  by_cases bound : b < 48
  · exact gateBlocks_32_48 b low bound
  · exact gateBlocks_48_65 b (by omega) high

private theorem gateBlocks_0_65 (b : ℕ) (low : 0 ≤ b) (high : b < 65) : gateBlock b=true := by
  by_cases bound : b < 32
  · exact gateBlocks_0_32 b low bound
  · exact gateBlocks_32_65 b (by omega) high

private theorem gateBlocks_65_81 (b : ℕ) (low : 65 ≤ b) (high : b < 81) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_81_89 (b : ℕ) (low : 81 ≤ b) (high : b < 89) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock81
  · exact gateBlock82
  · exact gateBlock83
  · exact gateBlock84
  · exact gateBlock85
  · exact gateBlock86
  · exact gateBlock87
  · exact gateBlock88

private theorem gateBlocks_89_98 (b : ℕ) (low : 89 ≤ b) (high : b < 98) : gateBlock b=true := by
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

private theorem gateBlocks_81_98 (b : ℕ) (low : 81 ≤ b) (high : b < 98) : gateBlock b=true := by
  by_cases bound : b < 89
  · exact gateBlocks_81_89 b low bound
  · exact gateBlocks_89_98 b (by omega) high

private theorem gateBlocks_65_98 (b : ℕ) (low : 65 ≤ b) (high : b < 98) : gateBlock b=true := by
  by_cases bound : b < 81
  · exact gateBlocks_65_81 b low bound
  · exact gateBlocks_81_98 b (by omega) high

private theorem gateBlocks_98_114 (b : ℕ) (low : 98 ≤ b) (high : b < 114) : gateBlock b=true := by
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
  · exact gateBlock110
  · exact gateBlock111
  · exact gateBlock112
  · exact gateBlock113

private theorem gateBlocks_114_122 (b : ℕ) (low : 114 ≤ b) (high : b < 122) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock114
  · exact gateBlock115
  · exact gateBlock116
  · exact gateBlock117
  · exact gateBlock118
  · exact gateBlock119
  · exact gateBlock120
  · exact gateBlock121

private theorem gateBlocks_122_131 (b : ℕ) (low : 122 ≤ b) (high : b < 131) : gateBlock b=true := by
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

private theorem gateBlocks_114_131 (b : ℕ) (low : 114 ≤ b) (high : b < 131) : gateBlock b=true := by
  by_cases bound : b < 122
  · exact gateBlocks_114_122 b low bound
  · exact gateBlocks_122_131 b (by omega) high

private theorem gateBlocks_98_131 (b : ℕ) (low : 98 ≤ b) (high : b < 131) : gateBlock b=true := by
  by_cases bound : b < 114
  · exact gateBlocks_98_114 b low bound
  · exact gateBlocks_114_131 b (by omega) high

private theorem gateBlocks_65_131 (b : ℕ) (low : 65 ≤ b) (high : b < 131) : gateBlock b=true := by
  by_cases bound : b < 98
  · exact gateBlocks_65_98 b low bound
  · exact gateBlocks_98_131 b (by omega) high

private theorem gateBlocks_0_131 (b : ℕ) (low : 0 ≤ b) (high : b < 131) : gateBlock b=true := by
  by_cases bound : b < 65
  · exact gateBlocks_0_65 b low bound
  · exact gateBlocks_65_131 b (by omega) high

private theorem gateBlocks_131_147 (b : ℕ) (low : 131 ≤ b) (high : b < 147) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_147_155 (b : ℕ) (low : 147 ≤ b) (high : b < 155) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock147
  · exact gateBlock148
  · exact gateBlock149
  · exact gateBlock150
  · exact gateBlock151
  · exact gateBlock152
  · exact gateBlock153
  · exact gateBlock154

private theorem gateBlocks_155_164 (b : ℕ) (low : 155 ≤ b) (high : b < 164) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock155
  · exact gateBlock156
  · exact gateBlock157
  · exact gateBlock158
  · exact gateBlock159
  · exact gateBlock160
  · exact gateBlock161
  · exact gateBlock162
  · exact gateBlock163

private theorem gateBlocks_147_164 (b : ℕ) (low : 147 ≤ b) (high : b < 164) : gateBlock b=true := by
  by_cases bound : b < 155
  · exact gateBlocks_147_155 b low bound
  · exact gateBlocks_155_164 b (by omega) high

private theorem gateBlocks_131_164 (b : ℕ) (low : 131 ≤ b) (high : b < 164) : gateBlock b=true := by
  by_cases bound : b < 147
  · exact gateBlocks_131_147 b low bound
  · exact gateBlocks_147_164 b (by omega) high

private theorem gateBlocks_164_180 (b : ℕ) (low : 164 ≤ b) (high : b < 180) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_180_188 (b : ℕ) (low : 180 ≤ b) (high : b < 188) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock180
  · exact gateBlock181
  · exact gateBlock182
  · exact gateBlock183
  · exact gateBlock184
  · exact gateBlock185
  · exact gateBlock186
  · exact gateBlock187

private theorem gateBlocks_188_197 (b : ℕ) (low : 188 ≤ b) (high : b < 197) : gateBlock b=true := by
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

private theorem gateBlocks_180_197 (b : ℕ) (low : 180 ≤ b) (high : b < 197) : gateBlock b=true := by
  by_cases bound : b < 188
  · exact gateBlocks_180_188 b low bound
  · exact gateBlocks_188_197 b (by omega) high

private theorem gateBlocks_164_197 (b : ℕ) (low : 164 ≤ b) (high : b < 197) : gateBlock b=true := by
  by_cases bound : b < 180
  · exact gateBlocks_164_180 b low bound
  · exact gateBlocks_180_197 b (by omega) high

private theorem gateBlocks_131_197 (b : ℕ) (low : 131 ≤ b) (high : b < 197) : gateBlock b=true := by
  by_cases bound : b < 164
  · exact gateBlocks_131_164 b low bound
  · exact gateBlocks_164_197 b (by omega) high

private theorem gateBlocks_197_213 (b : ℕ) (low : 197 ≤ b) (high : b < 213) : gateBlock b=true := by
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
  · exact gateBlock209
  · exact gateBlock210
  · exact gateBlock211
  · exact gateBlock212

private theorem gateBlocks_213_221 (b : ℕ) (low : 213 ≤ b) (high : b < 221) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock213
  · exact gateBlock214
  · exact gateBlock215
  · exact gateBlock216
  · exact gateBlock217
  · exact gateBlock218
  · exact gateBlock219
  · exact gateBlock220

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

private theorem gateBlocks_213_230 (b : ℕ) (low : 213 ≤ b) (high : b < 230) : gateBlock b=true := by
  by_cases bound : b < 221
  · exact gateBlocks_213_221 b low bound
  · exact gateBlocks_221_230 b (by omega) high

private theorem gateBlocks_197_230 (b : ℕ) (low : 197 ≤ b) (high : b < 230) : gateBlock b=true := by
  by_cases bound : b < 213
  · exact gateBlocks_197_213 b low bound
  · exact gateBlocks_213_230 b (by omega) high

private theorem gateBlocks_230_246 (b : ℕ) (low : 230 ≤ b) (high : b < 246) : gateBlock b=true := by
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
  · exact gateBlock239
  · exact gateBlock240
  · exact gateBlock241
  · exact gateBlock242
  · exact gateBlock243
  · exact gateBlock244
  · exact gateBlock245

private theorem gateBlocks_246_254 (b : ℕ) (low : 246 ≤ b) (high : b < 254) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock246
  · exact gateBlock247
  · exact gateBlock248
  · exact gateBlock249
  · exact gateBlock250
  · exact gateBlock251
  · exact gateBlock252
  · exact gateBlock253

private theorem gateBlocks_254_263 (b : ℕ) (low : 254 ≤ b) (high : b < 263) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock254
  · exact gateBlock255
  · exact gateBlock256
  · exact gateBlock257
  · exact gateBlock258
  · exact gateBlock259
  · exact gateBlock260
  · exact gateBlock261
  · exact gateBlock262

private theorem gateBlocks_246_263 (b : ℕ) (low : 246 ≤ b) (high : b < 263) : gateBlock b=true := by
  by_cases bound : b < 254
  · exact gateBlocks_246_254 b low bound
  · exact gateBlocks_254_263 b (by omega) high

private theorem gateBlocks_230_263 (b : ℕ) (low : 230 ≤ b) (high : b < 263) : gateBlock b=true := by
  by_cases bound : b < 246
  · exact gateBlocks_230_246 b low bound
  · exact gateBlocks_246_263 b (by omega) high

private theorem gateBlocks_197_263 (b : ℕ) (low : 197 ≤ b) (high : b < 263) : gateBlock b=true := by
  by_cases bound : b < 230
  · exact gateBlocks_197_230 b low bound
  · exact gateBlocks_230_263 b (by omega) high

private theorem gateBlocks_131_263 (b : ℕ) (low : 131 ≤ b) (high : b < 263) : gateBlock b=true := by
  by_cases bound : b < 197
  · exact gateBlocks_131_197 b low bound
  · exact gateBlocks_197_263 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 263) : gateBlock b=true := by
  by_cases bound : b < 131
  · exact gateBlocks_0_131 b low bound
  · exact gateBlocks_131_263 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 4205:=hi
  have group:=gateBlocks (i/16) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide69Irreducible
end

section
namespace ToroidalSide69Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 69 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 34 2 0 69

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 69 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 69 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=69) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 69 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 34 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide69Irreducible
end

section
namespace ToroidalSide69Irreducible
open ToroidalSide69Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=69 ∧ 0 < width (gateData id).cap 0)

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
  (enum 33 b b (69-b)).map (b::·)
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

private theorem byFirst_53_61 (b : ℕ) (low : 53 ≤ b) (high : b < 61) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first53
  · exact first54
  · exact first55
  · exact first56
  · exact first57
  · exact first58
  · exact first59
  · exact first60

private theorem byFirst_61_70 (b : ℕ) (low : 61 ≤ b) (high : b < 70) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first61
  · exact first62
  · exact first63
  · exact first64
  · exact first65
  · exact first66
  · exact first67
  · exact first68
  · exact first69

private theorem byFirst_53_70 (b : ℕ) (low : 53 ≤ b) (high : b < 70) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 61
  · exact byFirst_53_61 b low bound
  · exact byFirst_61_70 b (by omega) high

private theorem byFirst_36_70 (b : ℕ) (low : 36 ≤ b) (high : b < 70) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 53
  · exact byFirst_36_53 b low bound
  · exact byFirst_53_70 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 70) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 36
  · exact byFirst_2_36 b low bound
  · exact byFirst_36_70 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [69,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=69 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide69Irreducible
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
namespace ToroidalSide69Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 69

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

end ToroidalSide69Strong
end

section
namespace ToroidalSide69Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 69 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [69,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[69,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [69,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide69Strong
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
namespace ToroidalSide69Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide69Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→69 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 69 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [69,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=69)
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
  change c.sum=69 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 69 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=69)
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

end ToroidalSide69Irreducible
end

section
namespace ToroidalSide69Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide69Strong
theorem shape69 (A : K→Finset K) (mass : (∑i,(A i).card)=69)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide69Irreducible
end
end ToroidalR8Vertical69

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical69.ToroidalSide69Irreducible.shape69
