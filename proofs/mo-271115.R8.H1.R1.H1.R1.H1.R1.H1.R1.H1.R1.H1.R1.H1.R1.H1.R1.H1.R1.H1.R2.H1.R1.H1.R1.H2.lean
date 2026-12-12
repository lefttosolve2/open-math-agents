import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 65 by 65 board to meet the bounds for rows of size two to four.
Only the final column may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical65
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
namespace ToroidalSide65Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (65*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 65+15 ∧ 3*(3*t+4*q) ≤ 65+8 ∧ 3*p+2*(3*t+4*q) ≤ 65+1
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

end ToroidalSide65Strong
end

section
namespace ToroidalSide65Irreducible
open ToroidalSide65Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t < 9 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=65-r-2*p-3*t
  [65-(y+p+t),y,p,t,0]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=65-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 65 ∧ (t=0 ∨ bound < 65*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound < 65*(b*first+c*j)))
/-- All permitted last moves are bounded by the greatest affordable number of
single hits. Hits on triple rows now create rows of size four. -/
def finalMove (a p t : ℕ) (prices : ℕ×ℕ×ℕ) : Bool :=
  let y:=65-a-2*p-3*t
  let (b,c,d):=prices
  let limit:=a*(b*y+c*p+d*t)/65
  decide (0 < b) &&
    (List.range (min t a+1)).all (fun k =>
      (List.range (min p (a-k)+1)).all (fun g =>
        let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
        decide (limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k)))

def stepOK (rest : List ℕ) (a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  if rest=[] then finalMove a p t prices else smallMove (a+rest.sum) a p t prices nextCap

private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 4 a [x,y,p,t,0] [e,f,g,k,0] [0,b,c,d,0] =
      ((65*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(65*(e:ℤ)-a*x)+(b:ℤ)*(65*f-a*y)+(c:ℤ)*(65*g-a*p)+(d:ℤ)*(65*k-a*t)+0*(65*0-a*0)=_
  push_cast
  ring

private theorem final_bound (a p t e f g k b c d : ℕ)
    (check : finalMove a p t (b,c,d)=true)
    (mass : e+(f+(g+(k+0)))=a) (hy : f ≤ 65-a-2*p-3*t) (hp : g ≤ p) (ht : k ≤ t)
    (sc : 65*(b*f+c*g+d*k) ≤ a*(b*(65-a-2*p-3*t)+c*p+d*t)) :
    permitted (p-g+f) (t-k+g) k := by
  let y:=65-a-2*p-3*t
  let limit:=a*(b*y+c*p+d*t)/65
  let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
  obtain ⟨bpos,all⟩:=Bool.and_eq_true_iff.mp check
  have hb : 0 < b := of_decide_eq_true bpos
  have ik : k∈List.range (min t a+1) := List.mem_range.mpr (by omega)
  have ig : g∈List.range (min p (a-k)+1) := List.mem_range.mpr (by omega)
  have rule : limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k ik) g ig)
  have cost : b*f+c*g+d*k ≤ limit := by
    change 65*(b*f+c*g+d*k) ≤ a*(b*y+c*p+d*t) at sc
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
  let y:=65-(a+rest.sum)-2*p-3*t
  let x:=65-(y+p+t)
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
  have sc : 65*(b*f+c*g+d*k) ≤ bound := by
    have z : ((65*(b*f+c*g+d*k):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  have input : a+rest.sum+2*p+3*t ≤ 65 ∧ (t=0 ∨ bound < 65*d) := of_decide_eq_true ok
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound < 65*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
end ToroidalSide65Irreducible
end

section
namespace ToroidalSide65Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,1,9),(1,1,10),(1,3,0),(1,1,8),(1,1,11),(1,1,7),(1,1,2),(1,1,12),(1,1,13),(1,1,6),(1,2,7),(1,1,14),(1,2,9),(1,3,7),(1,4,0),(1,3,8),(1,2,8),(1,2,6),(1,1,15),(1,2,10),(1,1,16),(2,3,0),(1,2,11),(2,3,20),(3,4,21),(2,3,18),(1,1,5),(2,3,22),(2,3,16),(3,4,24),(2,3,17),(2,3,15),(1,3,5),(1,5,0),(1,2,12),(2,3,24),(1,1,19),(2,3,21),(1,1,20),(3,4,0),(1,4,12),(453,519,1),(85,108,95),(56,86,55),(97,296,87),(26,69,26),(1,2,2),(923,1086,667),(386,410,460),(258,350,224),(170,297,169),(605,1775,549),(668,1805,528),(59,219,88),(604,822,418),(580,682,715),(863,2322,997),(993,2458,990),(660,1490,584),(401,1375,653),(119,142,103),(153,218,179),(80,255,138),(55,171,68),(124,155,129),(109,300,149),(252,760,356),(172,479,229),(233,1269,466),(168,521,429),(94,230,148),(486,1347,881),(153,366,158),(52,246,93),(95,486,179),(709,884,737),(54,358,302),(258,1052,526),(218,971,327),(48,190,247),(110,487,218),(85,276,171),(139,520,175),(17,1,211),(1,2,3),(56,192,96),(28,88,68),(78,260,130),(37,108,37),(5,1,37),(2,24,21)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x0,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0xf,0x4081020408102040810204081,0⟩,
  ⟨[4],0xc51c92cd3d1,0xc18100000000000000000000000000010204081000000000000000000000000408102040810000000000000000000010204081020408100000000000000000408102040810204081000000000000010204081020408102040810000000000408102040810204081020408100000010204081020408102040810204081,0⟩,
  ⟨[5],0x218828c390494,0x2f5d0000000000000000000000002e5bb566c01000000000000000000000060c183060c081000000000000000000081020408102040810000000000000002040810204081020408100000000000081020408102040810204081000000002040810204081020408102040810000081020408102040810204081020408102040810204081020408102040810204081,0⟩,
  ⟨[6],0x114728c390493,0x570000000000000000000000000056ab5298a000000000000000000000000c183060c081000000000000000000081020418314040810000000000000002040810204081020408100000000000081020408102040810204081000000002040810204081020408102040810000081020408102040810204081020408100040810204081020408102040810204081,0⟩,
  ⟨[7],0x10724b34f453,0xa54680a000000000000000000000000c183060c08100000000000000000004f060c18306040810000000000000000040810204081020408100000000000001020408102040810204081000000000040810204081020408102040810000001020408102040810204081020408100040810204081020408102040810204081,0⟩,
  ⟨[8],0xc620b34f453,0x13a68a000000000000000000000000264b9524501000000000000000000000060c1830604081000000000000000004083060c183020408100000000000001020408102040810204081000000000040810204081020408102040810000001020408102040810204081020408100040810204081020408102040810204081,0⟩,
  ⟨[9],0x851ca30e412,0x240a00000000000000000000000000478d1450a000000000000000000000000c1830628081000000000000000002203060c1830204081000000000000000204081020c5010204081000000000000810204081020408102040810000000020408102040810204081020408100000810204081020408102040810204081,0⟩,
  ⟨[10],0x441c930e411,0xa0000000000000000000000000000870850a000000000000000000000000c1830628081000000000000000000041060c1830204081000000000000000300183060c1810204081000000000000810204081020408102040810000000020408102040810204081020408100000010204081020408102040810204081,0⟩,
  ⟨[11],0x31882cd3d1,0xfc50a0000000000000000000000001f3d7828081000000000000000000000060c18314040810000000000000000edd03060c1810204081000000000000010204083062808102040810000000000408102040810204081020408100000010204081020408102040810204081,0⟩,
  ⟨[12],0x314828d34f,0xe450a00000000000000000000000000386e280810000000000000000000006c0c1831404081000000000000000001a83060c18102040810000000000000168cc183060c08102040810000000000000102040811404081020408100000000004081020408102040810204081,0⟩,
  ⟨[13],0x214724b34e,0x190a00000000000000000000000000316028081000000000000000000000000c183140408100000000000000000002f060c18102040810000000000000000b8183060c081020408100000000000001020c1831404081020408100000000000081020408102040810204081,0⟩,
  ⟨[14],0x8418828c,0x810000000000000000000000000000140408100000000000000000000000001810204081000000000000000000000060c08102040810000000000000000001830604081020408100000000000000020418102040810204081,0⟩,
  ⟨[15],0x418828c,0x140408100000000000000000000000001810204081000000000000000000000060c08102040810000000000000000001830604081020408100000000000000060c18102040810204081,0⟩,
  ⟨[16],0x418828c,0x140408100000000000000000000000001810204081000000000000000000000060c081020408100000000000000000018306040810204081000000000000005a0c18102040810204081,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x9,0x102040810204081,0⟩,
  ⟨[18],0x9,0x102040810204081,0⟩,
  ⟨[19],0x9,0x102040810204081,0⟩,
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
  ⟨[32],0x1,0x1,0⟩]
def gateData2 : Array RowGate := #[
  ⟨[65],0x1,0x1,0⟩,
  ⟨[9,8],0x21482cd,0x160b000000000000000000000000001d081028500000000000000000000046403870e1c38400000000000000003468d1224489122438700000000000000000000000000000000000,7⟩,
  ⟨[9,9],0x110728d,0x800000000000000000000000000003a1020500000000000000000000000504870e1c38700000000000000000068d1a24489122448700000000000000000000000000000000000,8⟩,
  ⟨[10,7],0xc72ce,0x2040b00000000000000000000000742040810285000000000000000070489121c3870e1c20400000000000000000000000000000000000,6⟩,
  ⟨[10,8],0xc72ce,0x684080000000000000000000000088b84081020500000000000000007118912243870e1c38400000000001580000000000000000000000,7⟩,
  ⟨[10,9],0x8628c,0x40800000000000000000000000008040810204000000000000000000e1412244870e1c38700000000000000000000000000000000000,8⟩,
  ⟨[10,10],0x8624c,0xd080000000000000000000000000807081020400000000000000000001428244890e1c38700000000000000000000000000000000000,9⟩,
  ⟨[11,6],0xc72ce,0x3078f000000000000000000000006c2850a204080000000000000000851170e1c204081020500000000000000000000000000000000000,5⟩,
  ⟨[11,7],0x8628e,0x60f0000000000000000000000000d850a14408000000000000000001090201c384081020400000000000000000000000000000000000,6⟩,
  ⟨[11,8],0x8624c,0x60c0000000000000000000000000d850a14288000000000000000000010201c387081020400000000000000000000000000000000000,7⟩,
  ⟨[11,9],0x4524b,0xc00000000000000000000000000040a14285000000000000000000020201c3870e1020400000000000000000000000000000000000,8⟩,
  ⟨[11,10],0x4524a,0xc0000000000000000000000000017081428500000000000000000002020403870e1c20400000000000000000000000000000000000,9⟩,
  ⟨[11,11],0x418a,0x81028500000000000000000000000003870e1c38400000000000000000000000000000000000,10⟩,
  ⟨[12,6],0x8520c,0xc180000000000000000000000000008162c58c0000000000000000000002e102050a1428500000000000000000000000000000000000,5⟩,
  ⟨[12,7],0x4520c,0x180000000000000000000000000008102c58b0000000000000000000002e102040a1428500000000000000000000000000000000000,6⟩,
  ⟨[12,8],0x451cb,0x16000000000000000000000000001f102058b0000000000000000000000010204081428500000000000000000000000000000000000,7⟩]
def gateData3 : Array RowGate := #[
  ⟨[12,9],0x41cb,0x3e2040b000000000000000000000001c204081028500000000000000000000000000000000000,8⟩,
  ⟨[12,10],0x418a,0xa204080000000000000000000000000384081020500000000000000000000000000000000000,9⟩,
  ⟨[12,11],0x318a,0x144080000000000000000000000000387081020400000000000000000010000000000000000,10⟩,
  ⟨[12,12],0x3189,0x1428800000000000000000000000003870e1020400000000000000000000000000000000000,11⟩,
  ⟨[13,5],0x4420c,0x2a0000000000000000000000000000183c78f0000000000000000000005214288102040b00000000000000000000000000000000000,4⟩,
  ⟨[13,6],0x4420c,0x280000000000000000000000000000183078f0000000000000000000003414285102040800000000000000000000000000000000000,5⟩,
  ⟨[13,7],0x31cb,0x3060f00000000000000000000000142850a2040800000000000000000000000000000000000,6⟩,
  ⟨[13,8],0x31cb,0x3060c00000000000000000000000102850a1440800000000000000000000000000000000000,7⟩,
  ⟨[13,9],0x318a,0x2c60c00000000000000000000000002050a1428800000000000000000000000000000000000,8⟩,
  ⟨[13,10],0x318a,0x9c58c00000000000000000000000002040a1428500000000000000000000000000000000000,9⟩,
  ⟨[13,11],0x218a,0x58b0000000000000000000000000b840814285000000000000000000c8000000000000000,10⟩,
  ⟨[13,12],0x2148,0x130b0000000000000000000000000004081028500000000000000000000000000000000000,11⟩,
  ⟨[13,13],0x148,0x4081020500000000000000000000000000000000000,12⟩,
  ⟨[14,5],0x21cc,0xb180000000000000000000000020408102c58b00000000000000000000000000000000000,4⟩,
  ⟨[14,6],0x21cc,0xb160000000000000000000000014408102058b00000000000000000000000000000000000,5⟩,
  ⟨[14,7],0x118b,0x160000000000000000000000000288102040b00000000000000000000000000000000000,6⟩]
def gateData4 : Array RowGate := #[
  ⟨[14,8],0x218a,0x7960000000000000000000000000285102040800000000000000000000000000000000000,7⟩,
  ⟨[14,9],0x118b,0xf00000000000000000000000002850a20408000000000000000000c8000000000000000,8⟩,
  ⟨[14,10],0x7,0x0,9⟩,
  ⟨[14,11],0x7,0x0,10⟩,
  ⟨[14,12],0x6,0x0,11⟩,
  ⟨[14,13],0x6,0x0,12⟩,
  ⟨[14,14],0x6,0x0,13⟩,
  ⟨[15,5],0x1cd,0x2058b163060c00000000000000006400000000000000000,4⟩,
  ⟨[15,6],0x8,0x0,5⟩,
  ⟨[15,7],0x8,0x0,6⟩,
  ⟨[15,8],0x7,0x0,7⟩,
  ⟨[15,9],0x7,0x0,8⟩,
  ⟨[15,10],0x7,0x0,9⟩,
  ⟨[15,11],0x6,0x0,10⟩,
  ⟨[15,12],0x6,0x0,11⟩,
  ⟨[15,13],0x6,0x0,12⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,14],0x5,0x0,13⟩,
  ⟨[15,15],0x5,0x0,14⟩,
  ⟨[16,5],0x8,0x0,4⟩,
  ⟨[16,6],0x8,0x0,5⟩,
  ⟨[16,7],0x7,0x0,6⟩,
  ⟨[16,8],0x7,0x0,7⟩,
  ⟨[16,9],0x7,0x0,8⟩,
  ⟨[16,10],0x6,0x0,9⟩,
  ⟨[16,11],0x6,0x0,10⟩,
  ⟨[16,12],0x6,0x0,11⟩,
  ⟨[16,13],0x5,0x0,12⟩,
  ⟨[16,14],0x5,0x0,13⟩,
  ⟨[16,15],0x5,0x0,14⟩,
  ⟨[16,16],0x5,0x0,15⟩,
  ⟨[17,4],0x8,0x0,3⟩,
  ⟨[17,5],0x8,0x0,4⟩]
def gateData6 : Array RowGate := #[
  ⟨[17,6],0x7,0x0,5⟩,
  ⟨[17,7],0x7,0x0,6⟩,
  ⟨[17,8],0x7,0x0,7⟩,
  ⟨[17,9],0x6,0x0,8⟩,
  ⟨[17,10],0x6,0x0,9⟩,
  ⟨[17,11],0x6,0x0,10⟩,
  ⟨[17,12],0x5,0x0,11⟩,
  ⟨[17,13],0x5,0x0,12⟩,
  ⟨[17,14],0x5,0x0,13⟩,
  ⟨[17,15],0x1,0x0,14⟩,
  ⟨[17,16],0x1,0x0,15⟩,
  ⟨[17,17],0x1,0x0,16⟩,
  ⟨[18,4],0x8,0x0,3⟩,
  ⟨[18,5],0x7,0x0,4⟩,
  ⟨[18,6],0x7,0x0,5⟩,
  ⟨[18,7],0x7,0x0,6⟩]
def gateData7 : Array RowGate := #[
  ⟨[18,8],0x6,0x0,7⟩,
  ⟨[18,9],0x6,0x0,8⟩,
  ⟨[18,10],0x6,0x0,9⟩,
  ⟨[18,11],0x5,0x0,10⟩,
  ⟨[18,12],0x1,0x0,11⟩,
  ⟨[18,13],0x1,0x0,12⟩,
  ⟨[18,14],0x1,0x0,13⟩,
  ⟨[18,15],0x1,0x0,14⟩,
  ⟨[18,16],0x1,0x0,15⟩,
  ⟨[18,17],0x1,0x0,16⟩,
  ⟨[18,18],0x1,0x0,17⟩,
  ⟨[19,4],0x7,0x0,3⟩,
  ⟨[19,5],0x7,0x0,4⟩,
  ⟨[19,6],0x7,0x0,5⟩,
  ⟨[19,7],0x6,0x0,6⟩,
  ⟨[19,8],0x6,0x0,7⟩]
def gateData8 : Array RowGate := #[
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
  ⟨[20,4],0x7,0x0,3⟩,
  ⟨[20,5],0x7,0x0,4⟩,
  ⟨[20,6],0x1,0x0,5⟩,
  ⟨[20,7],0x1,0x0,6⟩,
  ⟨[20,8],0x1,0x0,7⟩]
def gateData9 : Array RowGate := #[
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
  ⟨[21,4],0x1,0x0,3⟩,
  ⟨[21,5],0x1,0x0,4⟩,
  ⟨[21,6],0x1,0x0,5⟩,
  ⟨[21,7],0x1,0x0,6⟩]
def gateData10 : Array RowGate := #[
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
  ⟨[21,20],0x1,0x0,19⟩,
  ⟨[21,21],0x1,0x0,20⟩,
  ⟨[22,3],0x1,0x0,2⟩,
  ⟨[22,4],0x1,0x0,3⟩]
def gateData11 : Array RowGate := #[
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
  ⟨[22,18],0x1,0x0,17⟩,
  ⟨[22,19],0x1,0x0,18⟩,
  ⟨[22,20],0x1,0x0,19⟩]
def gateData12 : Array RowGate := #[
  ⟨[22,21],0x1,0x0,20⟩,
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
  ⟨[23,17],0x1,0x0,16⟩]
def gateData13 : Array RowGate := #[
  ⟨[23,18],0x1,0x0,17⟩,
  ⟨[23,19],0x1,0x0,18⟩,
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
  ⟨[24,16],0x1,0x0,15⟩]
def gateData14 : Array RowGate := #[
  ⟨[24,17],0x1,0x0,16⟩,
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
  ⟨[25,15],0x1,0x0,14⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩]
def gateData15 : Array RowGate := #[
  ⟨[26,5],0x1,0x0,4⟩,
  ⟨[26,6],0x1,0x0,5⟩,
  ⟨[26,7],0x1,0x0,6⟩,
  ⟨[26,8],0x1,0x0,7⟩,
  ⟨[26,9],0x1,0x0,8⟩,
  ⟨[26,10],0x1,0x0,9⟩,
  ⟨[26,11],0x1,0x0,10⟩,
  ⟨[26,12],0x1,0x0,11⟩,
  ⟨[26,13],0x1,0x0,12⟩,
  ⟨[27,3],0x1,0x0,2⟩,
  ⟨[27,4],0x1,0x0,3⟩,
  ⟨[27,5],0x1,0x0,4⟩,
  ⟨[27,6],0x1,0x0,5⟩,
  ⟨[27,7],0x1,0x0,6⟩,
  ⟨[27,8],0x1,0x0,7⟩,
  ⟨[27,9],0x1,0x0,8⟩]
def gateData16 : Array RowGate := #[
  ⟨[27,10],0x1,0x0,9⟩,
  ⟨[27,11],0x1,0x0,10⟩,
  ⟨[28,3],0x1,0x0,2⟩,
  ⟨[28,4],0x1,0x0,3⟩,
  ⟨[28,5],0x1,0x0,4⟩,
  ⟨[28,6],0x1,0x0,5⟩,
  ⟨[28,7],0x1,0x0,6⟩,
  ⟨[28,8],0x1,0x0,7⟩,
  ⟨[28,9],0x1,0x0,8⟩,
  ⟨[29,3],0x1,0x0,2⟩,
  ⟨[29,4],0x1,0x0,3⟩,
  ⟨[29,5],0x1,0x0,4⟩,
  ⟨[29,6],0x1,0x0,5⟩,
  ⟨[29,7],0x1,0x0,6⟩,
  ⟨[30,3],0x1,0x0,2⟩,
  ⟨[30,4],0x1,0x0,3⟩]
def gateData17 : Array RowGate := #[
  ⟨[30,5],0x1,0x0,4⟩,
  ⟨[31,3],0x1,0x0,2⟩,
  ⟨[33,32],0x1,0x0,31⟩,
  ⟨[34,31],0x1,0x0,30⟩,
  ⟨[35,30],0x1,0x0,29⟩,
  ⟨[36,29],0x1,0x0,28⟩,
  ⟨[37,28],0x1,0x0,27⟩,
  ⟨[38,27],0x1,0x0,26⟩,
  ⟨[39,26],0x1,0x0,25⟩,
  ⟨[40,25],0x1,0x0,24⟩,
  ⟨[41,24],0x1,0x0,23⟩,
  ⟨[42,23],0x1,0x0,22⟩,
  ⟨[43,22],0x1,0x0,21⟩,
  ⟨[44,21],0x1,0x0,20⟩,
  ⟨[45,20],0x1,0x0,19⟩,
  ⟨[46,19],0x1,0x0,18⟩]
def gateData18 : Array RowGate := #[
  ⟨[47,18],0x1,0x0,17⟩,
  ⟨[48,17],0x1,0x0,16⟩,
  ⟨[49,16],0x1,0x0,15⟩,
  ⟨[50,15],0x1,0x0,14⟩,
  ⟨[51,14],0x1,0x0,13⟩,
  ⟨[52,13],0x1,0x0,12⟩,
  ⟨[53,12],0x1,0x0,11⟩,
  ⟨[54,11],0x1,0x0,10⟩,
  ⟨[55,10],0x1,0x0,9⟩,
  ⟨[56,9],0x1,0x0,8⟩,
  ⟨[57,8],0x1,0x0,7⟩,
  ⟨[58,7],0x1,0x0,6⟩,
  ⟨[59,6],0x1,0x0,5⟩,
  ⟨[60,5],0x1,0x0,4⟩,
  ⟨[61,4],0x1,0x0,3⟩,
  ⟨[62,3],0x1,0x0,2⟩]
def gateData19 : Array RowGate := #[
  ⟨[63,2],0x1,0x0,1⟩,
  ⟨[9,9,8],0x2188,0x7090000000000000000000000000a952a3468d00000000000000000000004080000000000,33⟩,
  ⟨[9,9,9],0x1148,0x900000000000000000000000000152a3468d00000000000000000000004081000000000,34⟩,
  ⟨[10,9,8],0x1108,0x700000000000000000000000000001c2448900000000000000000000004081000000000,33⟩,
  ⟨[10,9,9],0x1107,0x900000000000000000000000000001c3448900000000000000000000000081020000000,34⟩,
  ⟨[10,10,7],0x108,0x223848900000000000000000000004081020000000,35⟩,
  ⟨[10,10,8],0x1107,0x90000000000000000000000000000223848900000000000000000000000081020000000,36⟩,
  ⟨[10,10,9],0x107,0x224468900000000000000000000000081020400000,37⟩,
  ⟨[10,10,10],0xc7,0x5468d00000000000000000000000081020000000,38⟩,
  ⟨[11,9,8],0x1107,0x700000000000000000000000000001c2448900000000000000000000000081000000000,33⟩,
  ⟨[11,9,9],0x107,0x1c3848900000000000000000000000081020000000,34⟩,
  ⟨[11,10,7],0x107,0x263848900000000000000000000000181020000000,35⟩,
  ⟨[11,10,8],0x107,0x263848900000000000000000000000181020000000,36⟩,
  ⟨[11,10,9],0xc7,0x4448900000000000000000000000081020400000,37⟩,
  ⟨[11,10,10],0xc6,0x4448900000000000000000000000001020400000,38⟩,
  ⟨[11,11,6],0x107,0x263848900000000000000000000000181020000000,39⟩]
def gateData20 : Array RowGate := #[
  ⟨[11,11,7],0xc7,0x4c48900000000000000000000000183020400000,40⟩,
  ⟨[11,11,8],0xc7,0x4448900000000000000000000000081020400000,41⟩,
  ⟨[11,11,9],0xc6,0x4470900000000000000000000000001020400000,42⟩,
  ⟨[11,11,10],0xc5,0x4468900000000000000000000000000020400000,43⟩,
  ⟨[11,11,11],0x4,0x400000,44⟩,
  ⟨[12,9,8],0x107,0x285038700000000000000000000000081000000000,33⟩,
  ⟨[12,9,9],0x5,0x20000000,34⟩,
  ⟨[12,10,7],0xc7,0x4c38700000000000000000000000181020400000,35⟩,
  ⟨[12,10,8],0x5,0x20000000,36⟩,
  ⟨[12,10,9],0x5,0x20400000,37⟩,
  ⟨[12,10,10],0x5,0x20400000,38⟩,
  ⟨[12,11,6],0xc7,0x4c38700000000000000000000000181020400000,39⟩,
  ⟨[12,11,7],0x5,0x20400000,40⟩,
  ⟨[12,11,8],0x5,0x20400000,41⟩,
  ⟨[12,11,9],0x5,0x60400000,42⟩,
  ⟨[12,11,10],0x4,0x400000,43⟩]
def gateData21 : Array RowGate := #[
  ⟨[12,11,11],0x4,0x400000,44⟩,
  ⟨[12,12,6],0x5,0x20400000,45⟩,
  ⟨[12,12,7],0x5,0x60400000,46⟩,
  ⟨[12,12,8],0x5,0x60400000,47⟩,
  ⟨[12,12,9],0x4,0x400000,48⟩,
  ⟨[12,12,10],0x4,0x400000,49⟩,
  ⟨[12,12,11],0x4,0x408000,50⟩,
  ⟨[12,12,12],0x4,0x400000,51⟩,
  ⟨[13,9,8],0x5,0x20000000,33⟩,
  ⟨[13,9,9],0x5,0x20000000,34⟩,
  ⟨[13,10,7],0x5,0x20400000,35⟩,
  ⟨[13,10,8],0x5,0x20400000,36⟩,
  ⟨[13,10,9],0x5,0x20400000,37⟩,
  ⟨[13,10,10],0x4,0x400000,38⟩,
  ⟨[13,11,6],0x5,0x20400000,39⟩,
  ⟨[13,11,7],0x5,0x20400000,40⟩]
def gateData22 : Array RowGate := #[
  ⟨[13,11,8],0x5,0x20400000,41⟩,
  ⟨[13,11,9],0x4,0x400000,42⟩,
  ⟨[13,11,10],0x4,0x400000,43⟩,
  ⟨[13,11,11],0x4,0xc00000,44⟩,
  ⟨[13,12,6],0x5,0x20400000,45⟩,
  ⟨[13,12,7],0x5,0x60400000,46⟩,
  ⟨[13,12,8],0x4,0x400000,47⟩,
  ⟨[13,12,9],0x4,0xc00000,48⟩,
  ⟨[13,12,10],0x4,0xc00000,49⟩,
  ⟨[13,12,11],0x4,0x408000,50⟩,
  ⟨[13,12,12],0x4,0x408000,51⟩,
  ⟨[13,13,5],0x5,0x60408000,52⟩,
  ⟨[13,13,6],0x5,0x60408000,53⟩,
  ⟨[13,13,7],0x4,0xc08000,54⟩,
  ⟨[13,13,8],0x4,0xc08000,55⟩,
  ⟨[13,13,9],0x4,0xc08000,56⟩]
def gateData23 : Array RowGate := #[
  ⟨[13,13,10],0x4,0x408000,57⟩,
  ⟨[13,13,11],0x4,0xc08000,58⟩,
  ⟨[13,13,12],0x3,0x8000,59⟩,
  ⟨[13,13,13],0x3,0x18000,60⟩,
  ⟨[14,9,8],0x5,0x20000000,33⟩,
  ⟨[14,9,9],0x5,0x20000000,34⟩,
  ⟨[14,10,7],0x5,0x20400000,35⟩,
  ⟨[14,10,8],0x5,0x20400000,36⟩,
  ⟨[14,10,9],0x4,0x400000,37⟩,
  ⟨[14,10,10],0x4,0x400000,38⟩,
  ⟨[14,11,6],0x5,0x20400000,39⟩,
  ⟨[14,11,7],0x5,0x60400000,40⟩,
  ⟨[14,11,8],0x4,0x400000,41⟩,
  ⟨[14,11,9],0x4,0x400000,42⟩,
  ⟨[14,11,10],0x4,0x400000,43⟩,
  ⟨[14,11,11],0x4,0xc00000,44⟩]
def gateData24 : Array RowGate := #[
  ⟨[14,12,6],0x5,0x60400000,45⟩,
  ⟨[14,12,7],0x4,0x400000,46⟩,
  ⟨[14,12,8],0x4,0x400000,47⟩,
  ⟨[14,12,9],0x4,0xc08000,48⟩,
  ⟨[14,12,10],0x4,0xc00000,49⟩,
  ⟨[14,12,11],0x4,0xc08000,50⟩,
  ⟨[14,12,12],0x1,0x0,51⟩,
  ⟨[14,13,5],0x5,0x60c08000,52⟩,
  ⟨[14,13,6],0x4,0x408000,53⟩,
  ⟨[14,13,7],0x4,0xc08000,54⟩,
  ⟨[14,13,8],0x4,0xc08000,55⟩,
  ⟨[14,13,9],0x4,0xc08000,56⟩,
  ⟨[14,13,10],0x4,0xc08000,57⟩,
  ⟨[14,13,11],0x1,0x0,58⟩,
  ⟨[14,13,12],0x1,0x0,59⟩,
  ⟨[14,13,13],0x1,0x0,60⟩]
def gateData25 : Array RowGate := #[
  ⟨[14,14,5],0x4,0x2418000,61⟩,
  ⟨[14,14,6],0x4,0x2418000,62⟩,
  ⟨[14,14,7],0x4,0x2418000,63⟩,
  ⟨[14,14,8],0x4,0xc18000,64⟩,
  ⟨[14,14,9],0x4,0x2418000,65⟩,
  ⟨[14,14,10],0x1,0x0,66⟩,
  ⟨[14,14,11],0x1,0x0,67⟩,
  ⟨[14,14,12],0x1,0x0,68⟩,
  ⟨[14,14,13],0x1,0x0,69⟩,
  ⟨[14,14,14],0x1,0x0,70⟩,
  ⟨[15,9,8],0x5,0x20000000,33⟩,
  ⟨[15,9,9],0x4,0x0,34⟩,
  ⟨[15,10,7],0x5,0x20400000,35⟩,
  ⟨[15,10,8],0x4,0x400000,36⟩,
  ⟨[15,10,9],0x4,0x400000,37⟩,
  ⟨[15,10,10],0x4,0x400000,38⟩]
def gateData26 : Array RowGate := #[
  ⟨[15,11,6],0x5,0x20400000,39⟩,
  ⟨[15,11,7],0x4,0x400000,40⟩,
  ⟨[15,11,8],0x4,0x400000,41⟩,
  ⟨[15,11,9],0x4,0x400000,42⟩,
  ⟨[15,11,10],0x1,0x0,43⟩,
  ⟨[15,11,11],0x1,0x0,44⟩,
  ⟨[15,12,6],0x4,0x400000,45⟩,
  ⟨[15,12,7],0x4,0xc00000,46⟩,
  ⟨[15,12,8],0x4,0x400000,47⟩,
  ⟨[15,12,9],0x1,0x0,48⟩,
  ⟨[15,12,10],0x1,0x0,49⟩,
  ⟨[15,12,11],0x1,0x0,50⟩,
  ⟨[15,12,12],0x1,0x0,51⟩,
  ⟨[15,13,5],0x4,0xc08000,52⟩,
  ⟨[15,13,6],0x4,0xc08000,53⟩,
  ⟨[15,13,7],0x4,0xc08000,54⟩]
def gateData27 : Array RowGate := #[
  ⟨[15,13,8],0x1,0x0,55⟩,
  ⟨[15,13,9],0x1,0x0,56⟩,
  ⟨[15,13,10],0x1,0x0,57⟩,
  ⟨[15,13,11],0x1,0x0,58⟩,
  ⟨[15,13,12],0x1,0x0,59⟩,
  ⟨[15,13,13],0x1,0x0,60⟩,
  ⟨[15,14,5],0x4,0x2418000,61⟩,
  ⟨[15,14,6],0x4,0x2418000,62⟩,
  ⟨[15,14,7],0x1,0x0,63⟩,
  ⟨[15,14,8],0x1,0x0,64⟩,
  ⟨[15,14,9],0x1,0x0,65⟩,
  ⟨[15,14,10],0x1,0x0,66⟩,
  ⟨[15,14,11],0x1,0x0,67⟩,
  ⟨[15,14,12],0x1,0x0,68⟩,
  ⟨[15,14,13],0x1,0x0,69⟩,
  ⟨[15,14,14],0x1,0x0,70⟩]
def gateData28 : Array RowGate := #[
  ⟨[15,15,5],0x4,0x4a48000,71⟩,
  ⟨[15,15,6],0x1,0x0,72⟩,
  ⟨[15,15,7],0x1,0x0,73⟩,
  ⟨[15,15,8],0x1,0x0,74⟩,
  ⟨[15,15,9],0x1,0x0,75⟩,
  ⟨[15,15,10],0x1,0x0,76⟩,
  ⟨[15,15,11],0x1,0x0,77⟩,
  ⟨[15,15,12],0x1,0x0,78⟩,
  ⟨[15,15,13],0x1,0x0,79⟩,
  ⟨[15,15,14],0x1,0x0,80⟩,
  ⟨[15,15,15],0x1,0x0,81⟩,
  ⟨[16,9,8],0x4,0x0,33⟩,
  ⟨[16,9,9],0x1,0x0,34⟩,
  ⟨[16,10,7],0x4,0x400000,35⟩,
  ⟨[16,10,8],0x1,0x0,36⟩,
  ⟨[16,10,9],0x1,0x0,37⟩]
def gateData29 : Array RowGate := #[
  ⟨[16,10,10],0x1,0x0,38⟩,
  ⟨[16,11,6],0x4,0x400000,39⟩,
  ⟨[16,11,7],0x1,0x0,40⟩,
  ⟨[16,11,8],0x1,0x0,41⟩,
  ⟨[16,11,9],0x1,0x0,42⟩,
  ⟨[16,11,10],0x1,0x0,43⟩,
  ⟨[16,11,11],0x1,0x0,44⟩,
  ⟨[16,12,6],0x1,0x0,45⟩,
  ⟨[16,12,7],0x1,0x0,46⟩,
  ⟨[16,12,8],0x1,0x0,47⟩,
  ⟨[16,12,9],0x1,0x0,48⟩,
  ⟨[16,12,10],0x1,0x0,49⟩,
  ⟨[16,12,11],0x1,0x0,50⟩,
  ⟨[16,12,12],0x1,0x0,51⟩,
  ⟨[16,13,5],0x1,0x0,52⟩,
  ⟨[16,13,6],0x1,0x0,53⟩]
def gateData30 : Array RowGate := #[
  ⟨[16,13,7],0x1,0x0,54⟩,
  ⟨[16,13,8],0x1,0x0,55⟩,
  ⟨[16,13,9],0x1,0x0,56⟩,
  ⟨[16,13,10],0x1,0x0,57⟩,
  ⟨[16,13,11],0x1,0x0,58⟩,
  ⟨[16,13,12],0x1,0x0,59⟩,
  ⟨[16,13,13],0x1,0x0,60⟩,
  ⟨[16,14,5],0x1,0x0,61⟩,
  ⟨[16,14,6],0x1,0x0,62⟩,
  ⟨[16,14,7],0x1,0x0,63⟩,
  ⟨[16,14,8],0x1,0x0,64⟩,
  ⟨[16,14,9],0x1,0x0,65⟩,
  ⟨[16,14,10],0x1,0x0,66⟩,
  ⟨[16,14,11],0x1,0x0,67⟩,
  ⟨[16,14,12],0x1,0x0,68⟩,
  ⟨[16,14,13],0x1,0x0,69⟩]
def gateData31 : Array RowGate := #[
  ⟨[16,14,14],0x1,0x0,70⟩,
  ⟨[16,15,5],0x1,0x0,71⟩,
  ⟨[16,15,6],0x1,0x0,72⟩,
  ⟨[16,15,7],0x1,0x0,73⟩,
  ⟨[16,15,8],0x1,0x0,74⟩,
  ⟨[16,15,9],0x1,0x0,75⟩,
  ⟨[16,15,10],0x1,0x0,76⟩,
  ⟨[16,15,11],0x1,0x0,77⟩,
  ⟨[16,15,12],0x1,0x0,78⟩,
  ⟨[16,15,13],0x1,0x0,79⟩,
  ⟨[16,15,14],0x1,0x0,80⟩,
  ⟨[16,15,15],0x1,0x0,81⟩,
  ⟨[16,16,5],0x1,0x0,82⟩,
  ⟨[16,16,6],0x1,0x0,83⟩,
  ⟨[16,16,7],0x1,0x0,84⟩,
  ⟨[16,16,8],0x1,0x0,85⟩]
def gateData32 : Array RowGate := #[
  ⟨[16,16,9],0x1,0x0,86⟩,
  ⟨[16,16,10],0x1,0x0,87⟩,
  ⟨[16,16,11],0x1,0x0,88⟩,
  ⟨[16,16,12],0x1,0x0,89⟩,
  ⟨[16,16,13],0x1,0x0,90⟩,
  ⟨[16,16,14],0x1,0x0,91⟩,
  ⟨[16,16,15],0x1,0x0,92⟩,
  ⟨[16,16,16],0x1,0x0,93⟩,
  ⟨[17,9,8],0x1,0x0,33⟩,
  ⟨[17,9,9],0x1,0x0,34⟩,
  ⟨[17,10,7],0x1,0x0,35⟩,
  ⟨[17,10,8],0x1,0x0,36⟩,
  ⟨[17,10,9],0x1,0x0,37⟩,
  ⟨[17,10,10],0x1,0x0,38⟩,
  ⟨[17,11,6],0x1,0x0,39⟩,
  ⟨[17,11,7],0x1,0x0,40⟩]
def gateData33 : Array RowGate := #[
  ⟨[17,11,8],0x1,0x0,41⟩,
  ⟨[17,11,9],0x1,0x0,42⟩,
  ⟨[17,11,10],0x1,0x0,43⟩,
  ⟨[17,11,11],0x1,0x0,44⟩,
  ⟨[17,12,6],0x1,0x0,45⟩,
  ⟨[17,12,7],0x1,0x0,46⟩,
  ⟨[17,12,8],0x1,0x0,47⟩,
  ⟨[17,12,9],0x1,0x0,48⟩,
  ⟨[17,12,10],0x1,0x0,49⟩,
  ⟨[17,12,11],0x1,0x0,50⟩,
  ⟨[17,12,12],0x1,0x0,51⟩,
  ⟨[17,13,5],0x1,0x0,52⟩,
  ⟨[17,13,6],0x1,0x0,53⟩,
  ⟨[17,13,7],0x1,0x0,54⟩,
  ⟨[17,13,8],0x1,0x0,55⟩,
  ⟨[17,13,9],0x1,0x0,56⟩]
def gateData34 : Array RowGate := #[
  ⟨[17,13,10],0x1,0x0,57⟩,
  ⟨[17,13,11],0x1,0x0,58⟩,
  ⟨[17,13,12],0x1,0x0,59⟩,
  ⟨[17,13,13],0x1,0x0,60⟩,
  ⟨[17,14,5],0x1,0x0,61⟩,
  ⟨[17,14,6],0x1,0x0,62⟩,
  ⟨[17,14,7],0x1,0x0,63⟩,
  ⟨[17,14,8],0x1,0x0,64⟩,
  ⟨[17,14,9],0x1,0x0,65⟩,
  ⟨[17,14,10],0x1,0x0,66⟩,
  ⟨[17,14,11],0x1,0x0,67⟩,
  ⟨[17,14,12],0x1,0x0,68⟩,
  ⟨[17,14,13],0x1,0x0,69⟩,
  ⟨[17,14,14],0x1,0x0,70⟩,
  ⟨[17,15,5],0x1,0x0,71⟩,
  ⟨[17,15,6],0x1,0x0,72⟩]
def gateData35 : Array RowGate := #[
  ⟨[17,15,7],0x1,0x0,73⟩,
  ⟨[17,15,8],0x1,0x0,74⟩,
  ⟨[17,15,9],0x1,0x0,75⟩,
  ⟨[17,15,10],0x1,0x0,76⟩,
  ⟨[17,15,11],0x1,0x0,77⟩,
  ⟨[17,15,12],0x1,0x0,78⟩,
  ⟨[17,15,13],0x1,0x0,79⟩,
  ⟨[17,15,14],0x1,0x0,80⟩,
  ⟨[17,15,15],0x1,0x0,81⟩,
  ⟨[17,16,5],0x1,0x0,82⟩,
  ⟨[17,16,6],0x1,0x0,83⟩,
  ⟨[17,16,7],0x1,0x0,84⟩,
  ⟨[17,16,8],0x1,0x0,85⟩,
  ⟨[17,16,9],0x1,0x0,86⟩,
  ⟨[17,16,10],0x1,0x0,87⟩,
  ⟨[17,16,11],0x1,0x0,88⟩]
def gateData36 : Array RowGate := #[
  ⟨[17,16,12],0x1,0x0,89⟩,
  ⟨[17,16,13],0x1,0x0,90⟩,
  ⟨[17,16,14],0x1,0x0,91⟩,
  ⟨[17,16,15],0x1,0x0,92⟩,
  ⟨[17,17,4],0x1,0x0,94⟩,
  ⟨[17,17,5],0x1,0x0,95⟩,
  ⟨[17,17,6],0x1,0x0,96⟩,
  ⟨[17,17,7],0x1,0x0,97⟩,
  ⟨[17,17,8],0x1,0x0,98⟩,
  ⟨[17,17,9],0x1,0x0,99⟩,
  ⟨[17,17,10],0x1,0x0,100⟩,
  ⟨[17,17,11],0x1,0x0,101⟩,
  ⟨[17,17,12],0x1,0x0,102⟩,
  ⟨[17,17,13],0x1,0x0,103⟩,
  ⟨[17,17,14],0x1,0x0,104⟩,
  ⟨[18,9,8],0x1,0x0,33⟩]
def gateData37 : Array RowGate := #[
  ⟨[18,9,9],0x1,0x0,34⟩,
  ⟨[18,10,7],0x1,0x0,35⟩,
  ⟨[18,10,8],0x1,0x0,36⟩,
  ⟨[18,10,9],0x1,0x0,37⟩,
  ⟨[18,10,10],0x1,0x0,38⟩,
  ⟨[18,11,6],0x1,0x0,39⟩,
  ⟨[18,11,7],0x1,0x0,40⟩,
  ⟨[18,11,8],0x1,0x0,41⟩,
  ⟨[18,11,9],0x1,0x0,42⟩,
  ⟨[18,11,10],0x1,0x0,43⟩,
  ⟨[18,11,11],0x1,0x0,44⟩,
  ⟨[18,12,6],0x1,0x0,45⟩,
  ⟨[18,12,7],0x1,0x0,46⟩,
  ⟨[18,12,8],0x1,0x0,47⟩,
  ⟨[18,12,9],0x1,0x0,48⟩,
  ⟨[18,12,10],0x1,0x0,49⟩]
def gateData38 : Array RowGate := #[
  ⟨[18,12,11],0x1,0x0,50⟩,
  ⟨[18,12,12],0x1,0x0,51⟩,
  ⟨[18,13,5],0x1,0x0,52⟩,
  ⟨[18,13,6],0x1,0x0,53⟩,
  ⟨[18,13,7],0x1,0x0,54⟩,
  ⟨[18,13,8],0x1,0x0,55⟩,
  ⟨[18,13,9],0x1,0x0,56⟩,
  ⟨[18,13,10],0x1,0x0,57⟩,
  ⟨[18,13,11],0x1,0x0,58⟩,
  ⟨[18,13,12],0x1,0x0,59⟩,
  ⟨[18,13,13],0x1,0x0,60⟩,
  ⟨[18,14,5],0x1,0x0,61⟩,
  ⟨[18,14,6],0x1,0x0,62⟩,
  ⟨[18,14,7],0x1,0x0,63⟩,
  ⟨[18,14,8],0x1,0x0,64⟩,
  ⟨[18,14,9],0x1,0x0,65⟩]
def gateData39 : Array RowGate := #[
  ⟨[18,14,10],0x1,0x0,66⟩,
  ⟨[18,14,11],0x1,0x0,67⟩,
  ⟨[18,14,12],0x1,0x0,68⟩,
  ⟨[18,14,13],0x1,0x0,69⟩,
  ⟨[18,14,14],0x1,0x0,70⟩,
  ⟨[18,15,5],0x1,0x0,71⟩,
  ⟨[18,15,6],0x1,0x0,72⟩,
  ⟨[18,15,7],0x1,0x0,73⟩,
  ⟨[18,15,8],0x1,0x0,74⟩,
  ⟨[18,15,9],0x1,0x0,75⟩,
  ⟨[18,15,10],0x1,0x0,76⟩,
  ⟨[18,15,11],0x1,0x0,77⟩,
  ⟨[18,15,12],0x1,0x0,78⟩,
  ⟨[18,15,13],0x1,0x0,79⟩,
  ⟨[18,15,14],0x1,0x0,80⟩,
  ⟨[18,16,5],0x1,0x0,82⟩]
def gateData40 : Array RowGate := #[
  ⟨[18,16,6],0x1,0x0,83⟩,
  ⟨[18,16,7],0x1,0x0,84⟩,
  ⟨[18,16,8],0x1,0x0,85⟩,
  ⟨[18,16,9],0x1,0x0,86⟩,
  ⟨[18,16,10],0x1,0x0,87⟩,
  ⟨[18,16,11],0x1,0x0,88⟩,
  ⟨[18,16,12],0x1,0x0,89⟩,
  ⟨[18,16,13],0x1,0x0,90⟩,
  ⟨[18,17,4],0x1,0x0,94⟩,
  ⟨[18,17,5],0x1,0x0,95⟩,
  ⟨[18,17,6],0x1,0x0,96⟩,
  ⟨[18,17,7],0x1,0x0,97⟩,
  ⟨[18,17,8],0x1,0x0,98⟩,
  ⟨[18,17,9],0x1,0x0,99⟩,
  ⟨[18,17,10],0x1,0x0,100⟩,
  ⟨[18,17,11],0x1,0x0,101⟩]
def gateData41 : Array RowGate := #[
  ⟨[18,17,12],0x1,0x0,102⟩,
  ⟨[18,18,4],0x1,0x0,108⟩,
  ⟨[18,18,5],0x1,0x0,109⟩,
  ⟨[18,18,6],0x1,0x0,110⟩,
  ⟨[18,18,7],0x1,0x0,111⟩,
  ⟨[18,18,8],0x1,0x0,112⟩,
  ⟨[18,18,9],0x1,0x0,113⟩,
  ⟨[18,18,10],0x1,0x0,114⟩,
  ⟨[18,18,11],0x1,0x0,115⟩,
  ⟨[19,9,8],0x1,0x0,33⟩,
  ⟨[19,9,9],0x1,0x0,34⟩,
  ⟨[19,10,7],0x1,0x0,35⟩,
  ⟨[19,10,8],0x1,0x0,36⟩,
  ⟨[19,10,9],0x1,0x0,37⟩,
  ⟨[19,10,10],0x1,0x0,38⟩,
  ⟨[19,11,6],0x1,0x0,39⟩]
def gateData42 : Array RowGate := #[
  ⟨[19,11,7],0x1,0x0,40⟩,
  ⟨[19,11,8],0x1,0x0,41⟩,
  ⟨[19,11,9],0x1,0x0,42⟩,
  ⟨[19,11,10],0x1,0x0,43⟩,
  ⟨[19,11,11],0x1,0x0,44⟩,
  ⟨[19,12,6],0x1,0x0,45⟩,
  ⟨[19,12,7],0x1,0x0,46⟩,
  ⟨[19,12,8],0x1,0x0,47⟩,
  ⟨[19,12,9],0x1,0x0,48⟩,
  ⟨[19,12,10],0x1,0x0,49⟩,
  ⟨[19,12,11],0x1,0x0,50⟩,
  ⟨[19,12,12],0x1,0x0,51⟩,
  ⟨[19,13,5],0x1,0x0,52⟩,
  ⟨[19,13,6],0x1,0x0,53⟩,
  ⟨[19,13,7],0x1,0x0,54⟩,
  ⟨[19,13,8],0x1,0x0,55⟩]
def gateData43 : Array RowGate := #[
  ⟨[19,13,9],0x1,0x0,56⟩,
  ⟨[19,13,10],0x1,0x0,57⟩,
  ⟨[19,13,11],0x1,0x0,58⟩,
  ⟨[19,13,12],0x1,0x0,59⟩,
  ⟨[19,13,13],0x1,0x0,60⟩,
  ⟨[19,14,5],0x1,0x0,61⟩,
  ⟨[19,14,6],0x1,0x0,62⟩,
  ⟨[19,14,7],0x1,0x0,63⟩,
  ⟨[19,14,8],0x1,0x0,64⟩,
  ⟨[19,14,9],0x1,0x0,65⟩,
  ⟨[19,14,10],0x1,0x0,66⟩,
  ⟨[19,14,11],0x1,0x0,67⟩,
  ⟨[19,14,12],0x1,0x0,68⟩,
  ⟨[19,14,13],0x1,0x0,69⟩,
  ⟨[19,15,5],0x1,0x0,71⟩,
  ⟨[19,15,6],0x1,0x0,72⟩]
def gateData44 : Array RowGate := #[
  ⟨[19,15,7],0x1,0x0,73⟩,
  ⟨[19,15,8],0x1,0x0,74⟩,
  ⟨[19,15,9],0x1,0x0,75⟩,
  ⟨[19,15,10],0x1,0x0,76⟩,
  ⟨[19,15,11],0x1,0x0,77⟩,
  ⟨[19,15,12],0x1,0x0,78⟩,
  ⟨[19,16,5],0x1,0x0,82⟩,
  ⟨[19,16,6],0x1,0x0,83⟩,
  ⟨[19,16,7],0x1,0x0,84⟩,
  ⟨[19,16,8],0x1,0x0,85⟩,
  ⟨[19,16,9],0x1,0x0,86⟩,
  ⟨[19,16,10],0x1,0x0,87⟩,
  ⟨[19,16,11],0x1,0x0,88⟩,
  ⟨[19,17,4],0x1,0x0,94⟩,
  ⟨[19,17,5],0x1,0x0,95⟩,
  ⟨[19,17,6],0x1,0x0,96⟩]
def gateData45 : Array RowGate := #[
  ⟨[19,17,7],0x1,0x0,97⟩,
  ⟨[19,17,8],0x1,0x0,98⟩,
  ⟨[19,17,9],0x1,0x0,99⟩,
  ⟨[19,17,10],0x1,0x0,100⟩,
  ⟨[19,18,4],0x1,0x0,108⟩,
  ⟨[19,18,5],0x1,0x0,109⟩,
  ⟨[19,18,6],0x1,0x0,110⟩,
  ⟨[19,18,7],0x1,0x0,111⟩,
  ⟨[19,18,8],0x1,0x0,112⟩,
  ⟨[19,18,9],0x1,0x0,113⟩,
  ⟨[19,19,4],0x1,0x0,123⟩,
  ⟨[19,19,5],0x1,0x0,124⟩,
  ⟨[19,19,6],0x1,0x0,125⟩,
  ⟨[19,19,7],0x1,0x0,126⟩,
  ⟨[19,19,8],0x1,0x0,127⟩,
  ⟨[20,9,8],0x1,0x0,33⟩]
def gateData46 : Array RowGate := #[
  ⟨[20,9,9],0x1,0x0,34⟩,
  ⟨[20,10,7],0x1,0x0,35⟩,
  ⟨[20,10,8],0x1,0x0,36⟩,
  ⟨[20,10,9],0x1,0x0,37⟩,
  ⟨[20,10,10],0x1,0x0,38⟩,
  ⟨[20,11,6],0x1,0x0,39⟩,
  ⟨[20,11,7],0x1,0x0,40⟩,
  ⟨[20,11,8],0x1,0x0,41⟩,
  ⟨[20,11,9],0x1,0x0,42⟩,
  ⟨[20,11,10],0x1,0x0,43⟩,
  ⟨[20,11,11],0x1,0x0,44⟩,
  ⟨[20,12,6],0x1,0x0,45⟩,
  ⟨[20,12,7],0x1,0x0,46⟩,
  ⟨[20,12,8],0x1,0x0,47⟩,
  ⟨[20,12,9],0x1,0x0,48⟩,
  ⟨[20,12,10],0x1,0x0,49⟩]
def gateData47 : Array RowGate := #[
  ⟨[20,12,11],0x1,0x0,50⟩,
  ⟨[20,12,12],0x1,0x0,51⟩,
  ⟨[20,13,5],0x1,0x0,52⟩,
  ⟨[20,13,6],0x1,0x0,53⟩,
  ⟨[20,13,7],0x1,0x0,54⟩,
  ⟨[20,13,8],0x1,0x0,55⟩,
  ⟨[20,13,9],0x1,0x0,56⟩,
  ⟨[20,13,10],0x1,0x0,57⟩,
  ⟨[20,13,11],0x1,0x0,58⟩,
  ⟨[20,13,12],0x1,0x0,59⟩,
  ⟨[20,14,5],0x1,0x0,61⟩,
  ⟨[20,14,6],0x1,0x0,62⟩,
  ⟨[20,14,7],0x1,0x0,63⟩,
  ⟨[20,14,8],0x1,0x0,64⟩,
  ⟨[20,14,9],0x1,0x0,65⟩,
  ⟨[20,14,10],0x1,0x0,66⟩]
def gateData48 : Array RowGate := #[
  ⟨[20,14,11],0x1,0x0,67⟩,
  ⟨[20,15,5],0x1,0x0,71⟩,
  ⟨[20,15,6],0x1,0x0,72⟩,
  ⟨[20,15,7],0x1,0x0,73⟩,
  ⟨[20,15,8],0x1,0x0,74⟩,
  ⟨[20,15,9],0x1,0x0,75⟩,
  ⟨[20,15,10],0x1,0x0,76⟩,
  ⟨[20,16,5],0x1,0x0,82⟩,
  ⟨[20,16,6],0x1,0x0,83⟩,
  ⟨[20,16,7],0x1,0x0,84⟩,
  ⟨[20,16,8],0x1,0x0,85⟩,
  ⟨[20,16,9],0x1,0x0,86⟩,
  ⟨[20,17,4],0x1,0x0,94⟩,
  ⟨[20,17,5],0x1,0x0,95⟩,
  ⟨[20,17,6],0x1,0x0,96⟩,
  ⟨[20,17,7],0x1,0x0,97⟩]
def gateData49 : Array RowGate := #[
  ⟨[20,17,8],0x1,0x0,98⟩,
  ⟨[20,18,4],0x1,0x0,108⟩,
  ⟨[20,18,5],0x1,0x0,109⟩,
  ⟨[20,18,6],0x1,0x0,110⟩,
  ⟨[20,18,7],0x1,0x0,111⟩,
  ⟨[20,19,4],0x1,0x0,123⟩,
  ⟨[20,19,5],0x1,0x0,124⟩,
  ⟨[20,19,6],0x1,0x0,125⟩,
  ⟨[20,20,4],0x1,0x0,139⟩,
  ⟨[20,20,5],0x1,0x0,140⟩,
  ⟨[21,9,8],0x1,0x0,33⟩,
  ⟨[21,9,9],0x1,0x0,34⟩,
  ⟨[21,10,7],0x1,0x0,35⟩,
  ⟨[21,10,8],0x1,0x0,36⟩,
  ⟨[21,10,9],0x1,0x0,37⟩,
  ⟨[21,10,10],0x1,0x0,38⟩]
def gateData50 : Array RowGate := #[
  ⟨[21,11,6],0x1,0x0,39⟩,
  ⟨[21,11,7],0x1,0x0,40⟩,
  ⟨[21,11,8],0x1,0x0,41⟩,
  ⟨[21,11,9],0x1,0x0,42⟩,
  ⟨[21,11,10],0x1,0x0,43⟩,
  ⟨[21,11,11],0x1,0x0,44⟩,
  ⟨[21,12,6],0x1,0x0,45⟩,
  ⟨[21,12,7],0x1,0x0,46⟩,
  ⟨[21,12,8],0x1,0x0,47⟩,
  ⟨[21,12,9],0x1,0x0,48⟩,
  ⟨[21,12,10],0x1,0x0,49⟩,
  ⟨[21,12,11],0x1,0x0,50⟩,
  ⟨[21,13,5],0x1,0x0,52⟩,
  ⟨[21,13,6],0x1,0x0,53⟩,
  ⟨[21,13,7],0x1,0x0,54⟩,
  ⟨[21,13,8],0x1,0x0,55⟩]
def gateData51 : Array RowGate := #[
  ⟨[21,13,9],0x1,0x0,56⟩,
  ⟨[21,13,10],0x1,0x0,57⟩,
  ⟨[21,14,5],0x1,0x0,61⟩,
  ⟨[21,14,6],0x1,0x0,62⟩,
  ⟨[21,14,7],0x1,0x0,63⟩,
  ⟨[21,14,8],0x1,0x0,64⟩,
  ⟨[21,14,9],0x1,0x0,65⟩,
  ⟨[21,15,5],0x1,0x0,71⟩,
  ⟨[21,15,6],0x1,0x0,72⟩,
  ⟨[21,15,7],0x1,0x0,73⟩,
  ⟨[21,15,8],0x1,0x0,74⟩,
  ⟨[21,16,5],0x1,0x0,82⟩,
  ⟨[21,16,6],0x1,0x0,83⟩,
  ⟨[21,16,7],0x1,0x0,84⟩,
  ⟨[21,17,4],0x1,0x0,94⟩,
  ⟨[21,17,5],0x1,0x0,95⟩]
def gateData52 : Array RowGate := #[
  ⟨[21,17,6],0x1,0x0,96⟩,
  ⟨[21,18,4],0x1,0x0,108⟩,
  ⟨[21,18,5],0x1,0x0,109⟩,
  ⟨[21,19,4],0x1,0x0,123⟩,
  ⟨[22,9,8],0x1,0x0,33⟩,
  ⟨[22,9,9],0x1,0x0,34⟩,
  ⟨[22,10,7],0x1,0x0,35⟩,
  ⟨[22,10,8],0x1,0x0,36⟩,
  ⟨[22,10,9],0x1,0x0,37⟩,
  ⟨[22,10,10],0x1,0x0,38⟩,
  ⟨[22,11,6],0x1,0x0,39⟩,
  ⟨[22,11,7],0x1,0x0,40⟩,
  ⟨[22,11,8],0x1,0x0,41⟩,
  ⟨[22,11,9],0x1,0x0,42⟩,
  ⟨[22,11,10],0x1,0x0,43⟩,
  ⟨[22,12,6],0x1,0x0,45⟩]
def gateData53 : Array RowGate := #[
  ⟨[22,12,7],0x1,0x0,46⟩,
  ⟨[22,12,8],0x1,0x0,47⟩,
  ⟨[22,12,9],0x1,0x0,48⟩,
  ⟨[22,13,5],0x1,0x0,52⟩,
  ⟨[22,13,6],0x1,0x0,53⟩,
  ⟨[22,13,7],0x1,0x0,54⟩,
  ⟨[22,13,8],0x1,0x0,55⟩,
  ⟨[22,14,5],0x1,0x0,61⟩,
  ⟨[22,14,6],0x1,0x0,62⟩,
  ⟨[22,14,7],0x1,0x0,63⟩,
  ⟨[22,15,5],0x1,0x0,71⟩,
  ⟨[22,15,6],0x1,0x0,72⟩,
  ⟨[22,16,5],0x1,0x0,82⟩,
  ⟨[22,17,4],0x1,0x0,94⟩,
  ⟨[22,22,21],0x1,0x0,192⟩,
  ⟨[23,9,8],0x1,0x0,33⟩]
def gateData54 : Array RowGate := #[
  ⟨[23,9,9],0x1,0x0,34⟩,
  ⟨[23,10,7],0x1,0x0,35⟩,
  ⟨[23,10,8],0x1,0x0,36⟩,
  ⟨[23,10,9],0x1,0x0,37⟩,
  ⟨[23,11,6],0x1,0x0,39⟩,
  ⟨[23,11,7],0x1,0x0,40⟩,
  ⟨[23,11,8],0x1,0x0,41⟩,
  ⟨[23,12,6],0x1,0x0,45⟩,
  ⟨[23,12,7],0x1,0x0,46⟩,
  ⟨[23,13,5],0x1,0x0,52⟩,
  ⟨[23,13,6],0x1,0x0,53⟩,
  ⟨[23,14,5],0x1,0x0,61⟩,
  ⟨[23,21,21],0x1,0x0,173⟩,
  ⟨[23,22,20],0x1,0x0,191⟩,
  ⟨[23,23,19],0x1,0x0,209⟩,
  ⟨[24,9,8],0x1,0x0,33⟩]
def gateData55 : Array RowGate := #[
  ⟨[24,10,7],0x1,0x0,35⟩,
  ⟨[24,11,6],0x1,0x0,39⟩,
  ⟨[24,21,20],0x1,0x0,172⟩,
  ⟨[24,22,19],0x1,0x0,190⟩,
  ⟨[24,23,18],0x1,0x0,208⟩,
  ⟨[24,24,17],0x1,0x0,224⟩,
  ⟨[25,20,20],0x1,0x0,155⟩,
  ⟨[25,21,19],0x1,0x0,171⟩,
  ⟨[25,22,18],0x1,0x0,189⟩,
  ⟨[25,23,17],0x1,0x0,207⟩,
  ⟨[25,24,16],0x1,0x0,223⟩,
  ⟨[25,25,15],0x1,0x0,237⟩,
  ⟨[26,20,19],0x1,0x0,154⟩,
  ⟨[26,21,18],0x1,0x0,170⟩,
  ⟨[26,22,17],0x1,0x0,188⟩,
  ⟨[26,23,16],0x1,0x0,206⟩]
def gateData56 : Array RowGate := #[
  ⟨[26,24,15],0x1,0x0,222⟩,
  ⟨[26,25,14],0x1,0x0,236⟩,
  ⟨[26,26,13],0x1,0x0,248⟩,
  ⟨[27,19,19],0x1,0x0,138⟩,
  ⟨[27,20,18],0x1,0x0,153⟩,
  ⟨[27,21,17],0x1,0x0,169⟩,
  ⟨[27,22,16],0x1,0x0,187⟩,
  ⟨[27,23,15],0x1,0x0,205⟩,
  ⟨[27,24,14],0x1,0x0,221⟩,
  ⟨[27,25,13],0x1,0x0,235⟩,
  ⟨[27,26,12],0x1,0x0,247⟩,
  ⟨[27,27,11],0x1,0x0,257⟩,
  ⟨[28,19,18],0x1,0x0,137⟩,
  ⟨[28,20,17],0x1,0x0,152⟩,
  ⟨[28,21,16],0x1,0x0,168⟩,
  ⟨[28,22,15],0x1,0x0,186⟩]
def gateData57 : Array RowGate := #[
  ⟨[28,23,14],0x1,0x0,204⟩,
  ⟨[28,24,13],0x1,0x0,220⟩,
  ⟨[28,25,12],0x1,0x0,234⟩,
  ⟨[28,26,11],0x1,0x0,246⟩,
  ⟨[28,27,10],0x1,0x0,256⟩,
  ⟨[28,28,9],0x1,0x0,264⟩,
  ⟨[29,18,18],0x1,0x0,122⟩,
  ⟨[29,19,17],0x1,0x0,136⟩,
  ⟨[29,20,16],0x1,0x0,151⟩,
  ⟨[29,21,15],0x1,0x0,167⟩,
  ⟨[29,22,14],0x1,0x0,185⟩,
  ⟨[29,23,13],0x1,0x0,203⟩,
  ⟨[29,24,12],0x1,0x0,219⟩,
  ⟨[29,25,11],0x1,0x0,233⟩,
  ⟨[29,26,10],0x1,0x0,245⟩,
  ⟨[29,27,9],0x1,0x0,255⟩]
def gateData58 : Array RowGate := #[
  ⟨[29,28,8],0x1,0x0,263⟩,
  ⟨[29,29,7],0x1,0x0,269⟩,
  ⟨[30,18,17],0x1,0x0,121⟩,
  ⟨[30,19,16],0x1,0x0,135⟩,
  ⟨[30,20,15],0x1,0x0,150⟩,
  ⟨[30,21,14],0x1,0x0,166⟩,
  ⟨[30,22,13],0x1,0x0,184⟩,
  ⟨[30,23,12],0x1,0x0,202⟩,
  ⟨[30,24,11],0x1,0x0,218⟩,
  ⟨[30,25,10],0x1,0x0,232⟩,
  ⟨[30,26,9],0x1,0x0,244⟩,
  ⟨[30,27,8],0x1,0x0,254⟩,
  ⟨[30,28,7],0x1,0x0,262⟩,
  ⟨[30,29,6],0x1,0x0,268⟩,
  ⟨[30,30,5],0x1,0x0,272⟩,
  ⟨[31,17,17],0x1,0x0,107⟩]
def gateData59 : Array RowGate := #[
  ⟨[31,18,16],0x1,0x0,120⟩,
  ⟨[31,19,15],0x1,0x0,134⟩,
  ⟨[31,20,14],0x1,0x0,149⟩,
  ⟨[31,21,13],0x1,0x0,165⟩,
  ⟨[31,22,12],0x1,0x0,183⟩,
  ⟨[31,23,11],0x1,0x0,201⟩,
  ⟨[31,24,10],0x1,0x0,217⟩,
  ⟨[31,25,9],0x1,0x0,231⟩,
  ⟨[31,26,8],0x1,0x0,243⟩,
  ⟨[31,27,7],0x1,0x0,253⟩,
  ⟨[31,28,6],0x1,0x0,261⟩,
  ⟨[31,29,5],0x1,0x0,267⟩,
  ⟨[31,30,4],0x1,0x0,271⟩,
  ⟨[31,31,3],0x1,0x0,273⟩,
  ⟨[32,17,16],0x1,0x0,106⟩,
  ⟨[32,18,15],0x1,0x0,119⟩]
def gateData60 : Array RowGate := #[
  ⟨[32,19,14],0x1,0x0,133⟩,
  ⟨[32,20,13],0x1,0x0,148⟩,
  ⟨[32,21,12],0x1,0x0,164⟩,
  ⟨[32,22,11],0x1,0x0,182⟩,
  ⟨[32,23,10],0x1,0x0,200⟩,
  ⟨[32,24,9],0x1,0x0,216⟩,
  ⟨[32,25,8],0x1,0x0,230⟩,
  ⟨[32,26,7],0x1,0x0,242⟩,
  ⟨[32,27,6],0x1,0x0,252⟩,
  ⟨[32,28,5],0x1,0x0,260⟩,
  ⟨[32,29,4],0x1,0x0,266⟩,
  ⟨[32,30,3],0x1,0x0,270⟩,
  ⟨[33,16,16],0x1,0x0,93⟩,
  ⟨[33,17,15],0x1,0x0,105⟩,
  ⟨[33,18,14],0x1,0x0,118⟩,
  ⟨[33,19,13],0x1,0x0,132⟩]
def gateData61 : Array RowGate := #[
  ⟨[33,20,12],0x1,0x0,147⟩,
  ⟨[33,21,11],0x1,0x0,163⟩,
  ⟨[33,22,10],0x1,0x0,181⟩,
  ⟨[33,23,9],0x1,0x0,199⟩,
  ⟨[33,24,8],0x1,0x0,215⟩,
  ⟨[33,25,7],0x1,0x0,229⟩,
  ⟨[33,26,6],0x1,0x0,241⟩,
  ⟨[33,27,5],0x1,0x0,251⟩,
  ⟨[33,28,4],0x1,0x0,259⟩,
  ⟨[33,29,3],0x1,0x0,265⟩,
  ⟨[34,16,15],0x1,0x0,92⟩,
  ⟨[34,17,14],0x1,0x0,104⟩,
  ⟨[34,18,13],0x1,0x0,117⟩,
  ⟨[34,19,12],0x1,0x0,131⟩,
  ⟨[34,20,11],0x1,0x0,146⟩,
  ⟨[34,21,10],0x1,0x0,162⟩]
def gateData62 : Array RowGate := #[
  ⟨[34,22,9],0x1,0x0,180⟩,
  ⟨[34,23,8],0x1,0x0,198⟩,
  ⟨[34,24,7],0x1,0x0,214⟩,
  ⟨[34,25,6],0x1,0x0,228⟩,
  ⟨[34,26,5],0x1,0x0,240⟩,
  ⟨[34,27,4],0x1,0x0,250⟩,
  ⟨[34,28,3],0x1,0x0,258⟩,
  ⟨[35,15,15],0x1,0x0,81⟩,
  ⟨[35,16,14],0x1,0x0,91⟩,
  ⟨[35,17,13],0x1,0x0,103⟩,
  ⟨[35,18,12],0x1,0x0,116⟩,
  ⟨[35,19,11],0x1,0x0,130⟩,
  ⟨[35,20,10],0x1,0x0,145⟩,
  ⟨[35,21,9],0x1,0x0,161⟩,
  ⟨[35,22,8],0x1,0x0,179⟩,
  ⟨[35,23,7],0x1,0x0,197⟩]
def gateData63 : Array RowGate := #[
  ⟨[35,24,6],0x1,0x0,213⟩,
  ⟨[35,25,5],0x1,0x0,227⟩,
  ⟨[35,26,4],0x1,0x0,239⟩,
  ⟨[35,27,3],0x1,0x0,249⟩,
  ⟨[36,15,14],0x1,0x0,80⟩,
  ⟨[36,16,13],0x1,0x0,90⟩,
  ⟨[36,17,12],0x1,0x0,102⟩,
  ⟨[36,18,11],0x1,0x0,115⟩,
  ⟨[36,19,10],0x1,0x0,129⟩,
  ⟨[36,20,9],0x1,0x0,144⟩,
  ⟨[36,21,8],0x1,0x0,160⟩,
  ⟨[36,22,7],0x1,0x0,178⟩,
  ⟨[36,23,6],0x1,0x0,196⟩,
  ⟨[36,24,5],0x1,0x0,212⟩,
  ⟨[36,25,4],0x1,0x0,226⟩,
  ⟨[36,26,3],0x1,0x0,238⟩]
def gateData64 : Array RowGate := #[
  ⟨[37,14,14],0x1,0x0,70⟩,
  ⟨[37,15,13],0x1,0x0,79⟩,
  ⟨[37,16,12],0x1,0x0,89⟩,
  ⟨[37,17,11],0x1,0x0,101⟩,
  ⟨[37,18,10],0x1,0x0,114⟩,
  ⟨[37,19,9],0x1,0x0,128⟩,
  ⟨[37,20,8],0x1,0x0,143⟩,
  ⟨[37,21,7],0x1,0x0,159⟩,
  ⟨[37,22,6],0x1,0x0,177⟩,
  ⟨[37,23,5],0x1,0x0,195⟩,
  ⟨[37,24,4],0x1,0x0,211⟩,
  ⟨[37,25,3],0x1,0x0,225⟩,
  ⟨[38,14,13],0x1,0x0,69⟩,
  ⟨[38,15,12],0x1,0x0,78⟩,
  ⟨[38,16,11],0x1,0x0,88⟩,
  ⟨[38,17,10],0x1,0x0,100⟩]
def gateData65 : Array RowGate := #[
  ⟨[38,18,9],0x1,0x0,113⟩,
  ⟨[38,19,8],0x1,0x0,127⟩,
  ⟨[38,20,7],0x1,0x0,142⟩,
  ⟨[38,21,6],0x1,0x0,158⟩,
  ⟨[38,22,5],0x1,0x0,176⟩,
  ⟨[38,23,4],0x1,0x0,194⟩,
  ⟨[38,24,3],0x1,0x0,210⟩,
  ⟨[39,13,13],0x1,0x0,60⟩,
  ⟨[39,14,12],0x1,0x0,68⟩,
  ⟨[39,15,11],0x1,0x0,77⟩,
  ⟨[39,16,10],0x1,0x0,87⟩,
  ⟨[39,17,9],0x1,0x0,99⟩,
  ⟨[39,18,8],0x1,0x0,112⟩,
  ⟨[39,19,7],0x1,0x0,126⟩,
  ⟨[39,20,6],0x1,0x0,141⟩,
  ⟨[39,21,5],0x1,0x0,157⟩]
def gateData66 : Array RowGate := #[
  ⟨[39,22,4],0x1,0x0,175⟩,
  ⟨[39,23,3],0x1,0x0,193⟩,
  ⟨[40,13,12],0x1,0x0,59⟩,
  ⟨[40,14,11],0x1,0x0,67⟩,
  ⟨[40,15,10],0x1,0x0,76⟩,
  ⟨[40,16,9],0x1,0x0,86⟩,
  ⟨[40,17,8],0x1,0x0,98⟩,
  ⟨[40,18,7],0x1,0x0,111⟩,
  ⟨[40,19,6],0x1,0x0,125⟩,
  ⟨[40,20,5],0x1,0x0,140⟩,
  ⟨[40,21,4],0x1,0x0,156⟩,
  ⟨[40,22,3],0x1,0x0,174⟩,
  ⟨[41,12,12],0x1,0x0,51⟩,
  ⟨[41,13,11],0x1,0x0,58⟩,
  ⟨[41,14,10],0x1,0x0,66⟩,
  ⟨[41,15,9],0x1,0x0,75⟩]
def gateData67 : Array RowGate := #[
  ⟨[41,16,8],0x1,0x0,85⟩,
  ⟨[41,17,7],0x1,0x0,97⟩,
  ⟨[41,18,6],0x1,0x0,110⟩,
  ⟨[41,19,5],0x1,0x0,124⟩,
  ⟨[41,20,4],0x1,0x0,139⟩,
  ⟨[42,12,11],0x1,0x0,50⟩,
  ⟨[42,13,10],0x1,0x0,57⟩,
  ⟨[42,14,9],0x1,0x0,65⟩,
  ⟨[42,15,8],0x1,0x0,74⟩,
  ⟨[42,16,7],0x1,0x0,84⟩,
  ⟨[42,17,6],0x1,0x0,96⟩,
  ⟨[42,18,5],0x1,0x0,109⟩,
  ⟨[42,19,4],0x1,0x0,123⟩,
  ⟨[43,11,11],0x1,0x0,44⟩,
  ⟨[43,12,10],0x1,0x0,49⟩,
  ⟨[43,13,9],0x1,0x0,56⟩]
def gateData68 : Array RowGate := #[
  ⟨[43,14,8],0x1,0x0,64⟩,
  ⟨[43,15,7],0x1,0x0,73⟩,
  ⟨[43,16,6],0x1,0x0,83⟩,
  ⟨[43,17,5],0x1,0x0,95⟩,
  ⟨[43,18,4],0x1,0x0,108⟩,
  ⟨[44,11,10],0x1,0x0,43⟩,
  ⟨[44,12,9],0x1,0x0,48⟩,
  ⟨[44,13,8],0x1,0x0,55⟩,
  ⟨[44,14,7],0x1,0x0,63⟩,
  ⟨[44,15,6],0x1,0x0,72⟩,
  ⟨[44,16,5],0x1,0x0,82⟩,
  ⟨[44,17,4],0x1,0x0,94⟩,
  ⟨[45,10,10],0x1,0x0,38⟩,
  ⟨[45,11,9],0x1,0x0,42⟩,
  ⟨[45,12,8],0x1,0x0,47⟩,
  ⟨[45,13,7],0x1,0x0,54⟩]
def gateData69 : Array RowGate := #[
  ⟨[45,14,6],0x1,0x0,62⟩,
  ⟨[45,15,5],0x1,0x0,71⟩,
  ⟨[46,10,9],0x1,0x0,37⟩,
  ⟨[46,11,8],0x1,0x0,41⟩,
  ⟨[46,12,7],0x1,0x0,46⟩,
  ⟨[46,13,6],0x1,0x0,53⟩,
  ⟨[46,14,5],0x1,0x0,61⟩,
  ⟨[47,9,9],0x1,0x0,34⟩,
  ⟨[47,10,8],0x1,0x0,36⟩,
  ⟨[47,11,7],0x1,0x0,40⟩,
  ⟨[47,12,6],0x1,0x0,45⟩,
  ⟨[47,13,5],0x1,0x0,52⟩,
  ⟨[48,9,8],0x1,0x0,33⟩,
  ⟨[48,10,7],0x1,0x0,35⟩,
  ⟨[48,11,6],0x1,0x0,39⟩,
  ⟨[9,9,9,8],0x84,0x121e00000000000000000000000000000400000,305⟩]
def gateData70 : Array RowGate := #[
  ⟨[9,9,9,9],0x44,0x1e00000000000000000000000000000c08000,306⟩,
  ⟨[10,9,9,8],0x4,0x408000,305⟩,
  ⟨[10,9,9,9],0x4,0xc08000,306⟩,
  ⟨[10,10,9,8],0x4,0xc08000,307⟩,
  ⟨[10,10,9,9],0x3,0x8000,308⟩,
  ⟨[10,10,10,7],0x4,0xc18000,309⟩,
  ⟨[10,10,10,8],0x3,0x8000,310⟩,
  ⟨[10,10,10,9],0x3,0x18000,311⟩,
  ⟨[10,10,10,10],0x3,0x8000,312⟩,
  ⟨[11,9,9,8],0x4,0x408000,305⟩,
  ⟨[11,9,9,9],0x3,0x8000,306⟩,
  ⟨[11,10,9,8],0x3,0x8000,307⟩,
  ⟨[11,10,9,9],0x3,0x8000,308⟩,
  ⟨[11,10,10,7],0x3,0x18000,309⟩,
  ⟨[11,10,10,8],0x3,0x8000,310⟩,
  ⟨[11,10,10,9],0x3,0x18000,311⟩]
def gateData71 : Array RowGate := #[
  ⟨[11,10,10,10],0x3,0x18000,312⟩,
  ⟨[11,11,9,8],0x3,0x8000,313⟩,
  ⟨[11,11,9,9],0x3,0x18000,314⟩,
  ⟨[11,11,10,7],0x3,0x18000,315⟩,
  ⟨[11,11,10,8],0x3,0x18000,316⟩,
  ⟨[11,11,10,9],0x3,0x18000,317⟩,
  ⟨[11,11,10,10],0x3,0x8000,318⟩,
  ⟨[11,11,11,6],0x3,0x18000,319⟩,
  ⟨[11,11,11,7],0x3,0x18100,320⟩,
  ⟨[11,11,11,8],0x3,0x18000,321⟩,
  ⟨[11,11,11,9],0x3,0x8000,322⟩,
  ⟨[11,11,11,10],0x2,0x0,323⟩,
  ⟨[11,11,11,11],0x1,0x0,324⟩,
  ⟨[12,9,9,8],0x3,0x8000,305⟩,
  ⟨[12,9,9,9],0x3,0x8000,306⟩,
  ⟨[12,10,9,8],0x3,0x8000,307⟩]
def gateData72 : Array RowGate := #[
  ⟨[12,10,9,9],0x3,0x8000,308⟩,
  ⟨[12,10,10,7],0x3,0x18000,309⟩,
  ⟨[12,10,10,8],0x3,0x8000,310⟩,
  ⟨[12,10,10,9],0x3,0x18000,311⟩,
  ⟨[12,10,10,10],0x1,0x0,312⟩,
  ⟨[12,11,9,8],0x3,0x8000,313⟩,
  ⟨[12,11,9,9],0x3,0x18000,314⟩,
  ⟨[12,11,10,7],0x3,0x18000,315⟩,
  ⟨[12,11,10,8],0x3,0x18000,316⟩,
  ⟨[12,11,10,9],0x1,0x0,317⟩,
  ⟨[12,11,10,10],0x1,0x0,318⟩,
  ⟨[12,11,11,6],0x3,0x18000,319⟩,
  ⟨[12,11,11,7],0x3,0x18100,320⟩,
  ⟨[12,11,11,8],0x1,0x0,321⟩,
  ⟨[12,11,11,9],0x1,0x0,322⟩,
  ⟨[12,11,11,10],0x1,0x0,323⟩]
def gateData73 : Array RowGate := #[
  ⟨[12,11,11,11],0x1,0x0,324⟩,
  ⟨[12,12,9,8],0x3,0x18000,325⟩,
  ⟨[12,12,9,9],0x1,0x0,326⟩,
  ⟨[12,12,10,7],0x3,0x18100,327⟩,
  ⟨[12,12,10,8],0x1,0x0,328⟩,
  ⟨[12,12,10,9],0x1,0x0,329⟩,
  ⟨[12,12,10,10],0x1,0x0,330⟩,
  ⟨[12,12,11,6],0x3,0x18100,331⟩,
  ⟨[12,12,11,7],0x1,0x0,332⟩,
  ⟨[12,12,11,8],0x1,0x0,333⟩,
  ⟨[12,12,11,9],0x1,0x0,334⟩,
  ⟨[12,12,11,10],0x1,0x0,335⟩,
  ⟨[12,12,11,11],0x1,0x0,336⟩,
  ⟨[12,12,12,6],0x1,0x0,337⟩,
  ⟨[12,12,12,7],0x1,0x0,338⟩,
  ⟨[12,12,12,8],0x1,0x0,339⟩]
def gateData74 : Array RowGate := #[
  ⟨[12,12,12,9],0x1,0x0,340⟩,
  ⟨[12,12,12,10],0x1,0x0,341⟩,
  ⟨[12,12,12,11],0x1,0x0,342⟩,
  ⟨[12,12,12,12],0x1,0x0,343⟩,
  ⟨[13,9,9,8],0x3,0x8000,305⟩,
  ⟨[13,9,9,9],0x1,0x0,306⟩,
  ⟨[13,10,9,8],0x1,0x0,307⟩,
  ⟨[13,10,9,9],0x1,0x0,308⟩,
  ⟨[13,10,10,7],0x1,0x0,309⟩,
  ⟨[13,10,10,8],0x1,0x0,310⟩,
  ⟨[13,10,10,9],0x1,0x0,311⟩,
  ⟨[13,10,10,10],0x1,0x0,312⟩,
  ⟨[13,11,9,8],0x1,0x0,313⟩,
  ⟨[13,11,9,9],0x1,0x0,314⟩,
  ⟨[13,11,10,7],0x1,0x0,315⟩,
  ⟨[13,11,10,8],0x1,0x0,316⟩]
def gateData75 : Array RowGate := #[
  ⟨[13,11,10,9],0x1,0x0,317⟩,
  ⟨[13,11,10,10],0x1,0x0,318⟩,
  ⟨[13,11,11,6],0x1,0x0,319⟩,
  ⟨[13,11,11,7],0x1,0x0,320⟩,
  ⟨[13,11,11,8],0x1,0x0,321⟩,
  ⟨[13,11,11,9],0x1,0x0,322⟩,
  ⟨[13,11,11,10],0x1,0x0,323⟩,
  ⟨[13,11,11,11],0x1,0x0,324⟩,
  ⟨[13,12,9,8],0x1,0x0,325⟩,
  ⟨[13,12,9,9],0x1,0x0,326⟩,
  ⟨[13,12,10,7],0x1,0x0,327⟩,
  ⟨[13,12,10,8],0x1,0x0,328⟩,
  ⟨[13,12,10,9],0x1,0x0,329⟩,
  ⟨[13,12,10,10],0x1,0x0,330⟩,
  ⟨[13,12,11,6],0x1,0x0,331⟩,
  ⟨[13,12,11,7],0x1,0x0,332⟩]
def gateData76 : Array RowGate := #[
  ⟨[13,12,11,8],0x1,0x0,333⟩,
  ⟨[13,12,11,9],0x1,0x0,334⟩,
  ⟨[13,12,11,10],0x1,0x0,335⟩,
  ⟨[13,12,11,11],0x1,0x0,336⟩,
  ⟨[13,12,12,6],0x1,0x0,337⟩,
  ⟨[13,12,12,7],0x1,0x0,338⟩,
  ⟨[13,12,12,8],0x1,0x0,339⟩,
  ⟨[13,12,12,9],0x1,0x0,340⟩,
  ⟨[13,12,12,10],0x1,0x0,341⟩,
  ⟨[13,12,12,11],0x1,0x0,342⟩,
  ⟨[13,12,12,12],0x1,0x0,343⟩,
  ⟨[13,13,9,8],0x1,0x0,344⟩,
  ⟨[13,13,9,9],0x1,0x0,345⟩,
  ⟨[13,13,10,7],0x1,0x0,346⟩,
  ⟨[13,13,10,8],0x1,0x0,347⟩,
  ⟨[13,13,10,9],0x1,0x0,348⟩]
def gateData77 : Array RowGate := #[
  ⟨[13,13,10,10],0x1,0x0,349⟩,
  ⟨[13,13,11,6],0x1,0x0,350⟩,
  ⟨[13,13,11,7],0x1,0x0,351⟩,
  ⟨[13,13,11,8],0x1,0x0,352⟩,
  ⟨[13,13,11,9],0x1,0x0,353⟩,
  ⟨[13,13,11,10],0x1,0x0,354⟩,
  ⟨[13,13,11,11],0x1,0x0,355⟩,
  ⟨[13,13,12,6],0x1,0x0,356⟩,
  ⟨[13,13,12,7],0x1,0x0,357⟩,
  ⟨[13,13,12,8],0x1,0x0,358⟩,
  ⟨[13,13,12,9],0x1,0x0,359⟩,
  ⟨[13,13,12,10],0x1,0x0,360⟩,
  ⟨[13,13,12,11],0x1,0x0,361⟩,
  ⟨[13,13,12,12],0x1,0x0,362⟩,
  ⟨[13,13,13,5],0x1,0x0,363⟩,
  ⟨[13,13,13,6],0x1,0x0,364⟩]
def gateData78 : Array RowGate := #[
  ⟨[13,13,13,7],0x1,0x0,365⟩,
  ⟨[13,13,13,8],0x1,0x0,366⟩,
  ⟨[13,13,13,9],0x1,0x0,367⟩,
  ⟨[13,13,13,10],0x1,0x0,368⟩,
  ⟨[13,13,13,11],0x1,0x0,369⟩,
  ⟨[13,13,13,12],0x1,0x0,370⟩,
  ⟨[13,13,13,13],0x1,0x0,371⟩,
  ⟨[14,9,9,8],0x1,0x0,305⟩,
  ⟨[14,9,9,9],0x1,0x0,306⟩,
  ⟨[14,10,9,8],0x1,0x0,307⟩,
  ⟨[14,10,9,9],0x1,0x0,308⟩,
  ⟨[14,10,10,7],0x1,0x0,309⟩,
  ⟨[14,10,10,8],0x1,0x0,310⟩,
  ⟨[14,10,10,9],0x1,0x0,311⟩,
  ⟨[14,10,10,10],0x1,0x0,312⟩,
  ⟨[14,11,9,8],0x1,0x0,313⟩]
def gateData79 : Array RowGate := #[
  ⟨[14,11,9,9],0x1,0x0,314⟩,
  ⟨[14,11,10,7],0x1,0x0,315⟩,
  ⟨[14,11,10,8],0x1,0x0,316⟩,
  ⟨[14,11,10,9],0x1,0x0,317⟩,
  ⟨[14,11,10,10],0x1,0x0,318⟩,
  ⟨[14,11,11,6],0x1,0x0,319⟩,
  ⟨[14,11,11,7],0x1,0x0,320⟩,
  ⟨[14,11,11,8],0x1,0x0,321⟩,
  ⟨[14,11,11,9],0x1,0x0,322⟩,
  ⟨[14,11,11,10],0x1,0x0,323⟩,
  ⟨[14,11,11,11],0x1,0x0,324⟩,
  ⟨[14,12,9,8],0x1,0x0,325⟩,
  ⟨[14,12,9,9],0x1,0x0,326⟩,
  ⟨[14,12,10,7],0x1,0x0,327⟩,
  ⟨[14,12,10,8],0x1,0x0,328⟩,
  ⟨[14,12,10,9],0x1,0x0,329⟩]
def gateData80 : Array RowGate := #[
  ⟨[14,12,10,10],0x1,0x0,330⟩,
  ⟨[14,12,11,6],0x1,0x0,331⟩,
  ⟨[14,12,11,7],0x1,0x0,332⟩,
  ⟨[14,12,11,8],0x1,0x0,333⟩,
  ⟨[14,12,11,9],0x1,0x0,334⟩,
  ⟨[14,12,11,10],0x1,0x0,335⟩,
  ⟨[14,12,11,11],0x1,0x0,336⟩,
  ⟨[14,12,12,6],0x1,0x0,337⟩,
  ⟨[14,12,12,7],0x1,0x0,338⟩,
  ⟨[14,12,12,8],0x1,0x0,339⟩,
  ⟨[14,12,12,9],0x1,0x0,340⟩,
  ⟨[14,12,12,10],0x1,0x0,341⟩,
  ⟨[14,12,12,11],0x1,0x0,342⟩,
  ⟨[14,12,12,12],0x1,0x0,343⟩,
  ⟨[14,13,9,8],0x1,0x0,344⟩,
  ⟨[14,13,9,9],0x1,0x0,345⟩]
def gateData81 : Array RowGate := #[
  ⟨[14,13,10,7],0x1,0x0,346⟩,
  ⟨[14,13,10,8],0x1,0x0,347⟩,
  ⟨[14,13,10,9],0x1,0x0,348⟩,
  ⟨[14,13,10,10],0x1,0x0,349⟩,
  ⟨[14,13,11,6],0x1,0x0,350⟩,
  ⟨[14,13,11,7],0x1,0x0,351⟩,
  ⟨[14,13,11,8],0x1,0x0,352⟩,
  ⟨[14,13,11,9],0x1,0x0,353⟩,
  ⟨[14,13,11,10],0x1,0x0,354⟩,
  ⟨[14,13,11,11],0x1,0x0,355⟩,
  ⟨[14,13,12,6],0x1,0x0,356⟩,
  ⟨[14,13,12,7],0x1,0x0,357⟩,
  ⟨[14,13,12,8],0x1,0x0,358⟩,
  ⟨[14,13,12,9],0x1,0x0,359⟩,
  ⟨[14,13,12,10],0x1,0x0,360⟩,
  ⟨[14,13,12,11],0x1,0x0,361⟩]
def gateData82 : Array RowGate := #[
  ⟨[14,13,12,12],0x1,0x0,362⟩,
  ⟨[14,13,13,5],0x1,0x0,363⟩,
  ⟨[14,13,13,6],0x1,0x0,364⟩,
  ⟨[14,13,13,7],0x1,0x0,365⟩,
  ⟨[14,13,13,8],0x1,0x0,366⟩,
  ⟨[14,13,13,9],0x1,0x0,367⟩,
  ⟨[14,13,13,10],0x1,0x0,368⟩,
  ⟨[14,13,13,11],0x1,0x0,369⟩,
  ⟨[14,14,9,8],0x1,0x0,372⟩,
  ⟨[14,14,9,9],0x1,0x0,373⟩,
  ⟨[14,14,10,7],0x1,0x0,374⟩,
  ⟨[14,14,10,8],0x1,0x0,375⟩,
  ⟨[14,14,10,9],0x1,0x0,376⟩,
  ⟨[14,14,10,10],0x1,0x0,377⟩,
  ⟨[14,14,11,6],0x1,0x0,378⟩,
  ⟨[14,14,11,7],0x1,0x0,379⟩]
def gateData83 : Array RowGate := #[
  ⟨[14,14,11,8],0x1,0x0,380⟩,
  ⟨[14,14,11,9],0x1,0x0,381⟩,
  ⟨[14,14,11,10],0x1,0x0,382⟩,
  ⟨[14,14,11,11],0x1,0x0,383⟩,
  ⟨[14,14,12,6],0x1,0x0,384⟩,
  ⟨[14,14,12,7],0x1,0x0,385⟩,
  ⟨[14,14,12,8],0x1,0x0,386⟩,
  ⟨[14,14,12,9],0x1,0x0,387⟩,
  ⟨[14,14,12,10],0x1,0x0,388⟩,
  ⟨[14,14,12,11],0x1,0x0,389⟩,
  ⟨[14,14,13,5],0x1,0x0,391⟩,
  ⟨[14,14,13,6],0x1,0x0,392⟩,
  ⟨[14,14,13,7],0x1,0x0,393⟩,
  ⟨[14,14,13,8],0x1,0x0,394⟩,
  ⟨[14,14,13,9],0x1,0x0,395⟩,
  ⟨[14,14,13,10],0x1,0x0,396⟩]
def gateData84 : Array RowGate := #[
  ⟨[14,14,14,5],0x1,0x0,400⟩,
  ⟨[14,14,14,6],0x1,0x0,401⟩,
  ⟨[14,14,14,7],0x1,0x0,402⟩,
  ⟨[14,14,14,8],0x1,0x0,403⟩,
  ⟨[14,14,14,9],0x1,0x0,404⟩,
  ⟨[15,9,9,8],0x1,0x0,305⟩,
  ⟨[15,9,9,9],0x1,0x0,306⟩,
  ⟨[15,10,9,8],0x1,0x0,307⟩,
  ⟨[15,10,9,9],0x1,0x0,308⟩,
  ⟨[15,10,10,7],0x1,0x0,309⟩,
  ⟨[15,10,10,8],0x1,0x0,310⟩,
  ⟨[15,10,10,9],0x1,0x0,311⟩,
  ⟨[15,10,10,10],0x1,0x0,312⟩,
  ⟨[15,11,9,8],0x1,0x0,313⟩,
  ⟨[15,11,9,9],0x1,0x0,314⟩,
  ⟨[15,11,10,7],0x1,0x0,315⟩]
def gateData85 : Array RowGate := #[
  ⟨[15,11,10,8],0x1,0x0,316⟩,
  ⟨[15,11,10,9],0x1,0x0,317⟩,
  ⟨[15,11,10,10],0x1,0x0,318⟩,
  ⟨[15,11,11,6],0x1,0x0,319⟩,
  ⟨[15,11,11,7],0x1,0x0,320⟩,
  ⟨[15,11,11,8],0x1,0x0,321⟩,
  ⟨[15,11,11,9],0x1,0x0,322⟩,
  ⟨[15,11,11,10],0x1,0x0,323⟩,
  ⟨[15,11,11,11],0x1,0x0,324⟩,
  ⟨[15,12,9,8],0x1,0x0,325⟩,
  ⟨[15,12,9,9],0x1,0x0,326⟩,
  ⟨[15,12,10,7],0x1,0x0,327⟩,
  ⟨[15,12,10,8],0x1,0x0,328⟩,
  ⟨[15,12,10,9],0x1,0x0,329⟩,
  ⟨[15,12,10,10],0x1,0x0,330⟩,
  ⟨[15,12,11,6],0x1,0x0,331⟩]
def gateData86 : Array RowGate := #[
  ⟨[15,12,11,7],0x1,0x0,332⟩,
  ⟨[15,12,11,8],0x1,0x0,333⟩,
  ⟨[15,12,11,9],0x1,0x0,334⟩,
  ⟨[15,12,11,10],0x1,0x0,335⟩,
  ⟨[15,12,11,11],0x1,0x0,336⟩,
  ⟨[15,12,12,6],0x1,0x0,337⟩,
  ⟨[15,12,12,7],0x1,0x0,338⟩,
  ⟨[15,12,12,8],0x1,0x0,339⟩,
  ⟨[15,12,12,9],0x1,0x0,340⟩,
  ⟨[15,12,12,10],0x1,0x0,341⟩,
  ⟨[15,12,12,11],0x1,0x0,342⟩,
  ⟨[15,13,9,8],0x1,0x0,344⟩,
  ⟨[15,13,9,9],0x1,0x0,345⟩,
  ⟨[15,13,10,7],0x1,0x0,346⟩,
  ⟨[15,13,10,8],0x1,0x0,347⟩,
  ⟨[15,13,10,9],0x1,0x0,348⟩]
def gateData87 : Array RowGate := #[
  ⟨[15,13,10,10],0x1,0x0,349⟩,
  ⟨[15,13,11,6],0x1,0x0,350⟩,
  ⟨[15,13,11,7],0x1,0x0,351⟩,
  ⟨[15,13,11,8],0x1,0x0,352⟩,
  ⟨[15,13,11,9],0x1,0x0,353⟩,
  ⟨[15,13,11,10],0x1,0x0,354⟩,
  ⟨[15,13,11,11],0x1,0x0,355⟩,
  ⟨[15,13,12,6],0x1,0x0,356⟩,
  ⟨[15,13,12,7],0x1,0x0,357⟩,
  ⟨[15,13,12,8],0x1,0x0,358⟩,
  ⟨[15,13,12,9],0x1,0x0,359⟩,
  ⟨[15,13,12,10],0x1,0x0,360⟩,
  ⟨[15,13,13,5],0x1,0x0,363⟩,
  ⟨[15,13,13,6],0x1,0x0,364⟩,
  ⟨[15,13,13,7],0x1,0x0,365⟩,
  ⟨[15,13,13,8],0x1,0x0,366⟩]
def gateData88 : Array RowGate := #[
  ⟨[15,13,13,9],0x1,0x0,367⟩,
  ⟨[15,14,9,8],0x1,0x0,372⟩,
  ⟨[15,14,9,9],0x1,0x0,373⟩,
  ⟨[15,14,10,7],0x1,0x0,374⟩,
  ⟨[15,14,10,8],0x1,0x0,375⟩,
  ⟨[15,14,10,9],0x1,0x0,376⟩,
  ⟨[15,14,10,10],0x1,0x0,377⟩,
  ⟨[15,14,11,6],0x1,0x0,378⟩,
  ⟨[15,14,11,7],0x1,0x0,379⟩,
  ⟨[15,14,11,8],0x1,0x0,380⟩,
  ⟨[15,14,11,9],0x1,0x0,381⟩,
  ⟨[15,14,11,10],0x1,0x0,382⟩,
  ⟨[15,14,12,6],0x1,0x0,384⟩,
  ⟨[15,14,12,7],0x1,0x0,385⟩,
  ⟨[15,14,12,8],0x1,0x0,386⟩,
  ⟨[15,14,12,9],0x1,0x0,387⟩]
def gateData89 : Array RowGate := #[
  ⟨[15,14,13,5],0x1,0x0,391⟩,
  ⟨[15,14,13,6],0x1,0x0,392⟩,
  ⟨[15,14,13,7],0x1,0x0,393⟩,
  ⟨[15,14,13,8],0x1,0x0,394⟩,
  ⟨[15,14,14,5],0x1,0x0,400⟩,
  ⟨[15,14,14,6],0x1,0x0,401⟩,
  ⟨[15,14,14,7],0x1,0x0,402⟩,
  ⟨[15,15,9,8],0x1,0x0,410⟩,
  ⟨[15,15,9,9],0x1,0x0,411⟩,
  ⟨[15,15,10,7],0x1,0x0,412⟩,
  ⟨[15,15,10,8],0x1,0x0,413⟩,
  ⟨[15,15,10,9],0x1,0x0,414⟩,
  ⟨[15,15,10,10],0x1,0x0,415⟩,
  ⟨[15,15,11,6],0x1,0x0,416⟩,
  ⟨[15,15,11,7],0x1,0x0,417⟩,
  ⟨[15,15,11,8],0x1,0x0,418⟩]
def gateData90 : Array RowGate := #[
  ⟨[15,15,11,9],0x1,0x0,419⟩,
  ⟨[15,15,12,6],0x1,0x0,422⟩,
  ⟨[15,15,12,7],0x1,0x0,423⟩,
  ⟨[15,15,12,8],0x1,0x0,424⟩,
  ⟨[15,15,13,5],0x1,0x0,429⟩,
  ⟨[15,15,13,6],0x1,0x0,430⟩,
  ⟨[15,15,13,7],0x1,0x0,431⟩,
  ⟨[15,15,14,5],0x1,0x0,438⟩,
  ⟨[15,15,14,6],0x1,0x0,439⟩,
  ⟨[15,15,15,5],0x1,0x0,448⟩,
  ⟨[16,9,9,8],0x1,0x0,305⟩,
  ⟨[16,9,9,9],0x1,0x0,306⟩,
  ⟨[16,10,9,8],0x1,0x0,307⟩,
  ⟨[16,10,9,9],0x1,0x0,308⟩,
  ⟨[16,10,10,7],0x1,0x0,309⟩,
  ⟨[16,10,10,8],0x1,0x0,310⟩]
def gateData91 : Array RowGate := #[
  ⟨[16,10,10,9],0x1,0x0,311⟩,
  ⟨[16,10,10,10],0x1,0x0,312⟩,
  ⟨[16,11,9,8],0x1,0x0,313⟩,
  ⟨[16,11,9,9],0x1,0x0,314⟩,
  ⟨[16,11,10,7],0x1,0x0,315⟩,
  ⟨[16,11,10,8],0x1,0x0,316⟩,
  ⟨[16,11,10,9],0x1,0x0,317⟩,
  ⟨[16,11,10,10],0x1,0x0,318⟩,
  ⟨[16,11,11,6],0x1,0x0,319⟩,
  ⟨[16,11,11,7],0x1,0x0,320⟩,
  ⟨[16,11,11,8],0x1,0x0,321⟩,
  ⟨[16,11,11,9],0x1,0x0,322⟩,
  ⟨[16,11,11,10],0x1,0x0,323⟩,
  ⟨[16,11,11,11],0x1,0x0,324⟩,
  ⟨[16,12,9,8],0x1,0x0,325⟩,
  ⟨[16,12,9,9],0x1,0x0,326⟩]
def gateData92 : Array RowGate := #[
  ⟨[16,12,10,7],0x1,0x0,327⟩,
  ⟨[16,12,10,8],0x1,0x0,328⟩,
  ⟨[16,12,10,9],0x1,0x0,329⟩,
  ⟨[16,12,10,10],0x1,0x0,330⟩,
  ⟨[16,12,11,6],0x1,0x0,331⟩,
  ⟨[16,12,11,7],0x1,0x0,332⟩,
  ⟨[16,12,11,8],0x1,0x0,333⟩,
  ⟨[16,12,11,9],0x1,0x0,334⟩,
  ⟨[16,12,11,10],0x1,0x0,335⟩,
  ⟨[16,12,12,6],0x1,0x0,337⟩,
  ⟨[16,12,12,7],0x1,0x0,338⟩,
  ⟨[16,12,12,8],0x1,0x0,339⟩,
  ⟨[16,12,12,9],0x1,0x0,340⟩,
  ⟨[16,13,9,8],0x1,0x0,344⟩,
  ⟨[16,13,9,9],0x1,0x0,345⟩,
  ⟨[16,13,10,7],0x1,0x0,346⟩]
def gateData93 : Array RowGate := #[
  ⟨[16,13,10,8],0x1,0x0,347⟩,
  ⟨[16,13,10,9],0x1,0x0,348⟩,
  ⟨[16,13,10,10],0x1,0x0,349⟩,
  ⟨[16,13,11,6],0x1,0x0,350⟩,
  ⟨[16,13,11,7],0x1,0x0,351⟩,
  ⟨[16,13,11,8],0x1,0x0,352⟩,
  ⟨[16,13,11,9],0x1,0x0,353⟩,
  ⟨[16,13,12,6],0x1,0x0,356⟩,
  ⟨[16,13,12,7],0x1,0x0,357⟩,
  ⟨[16,13,12,8],0x1,0x0,358⟩,
  ⟨[16,13,13,5],0x1,0x0,363⟩,
  ⟨[16,13,13,6],0x1,0x0,364⟩,
  ⟨[16,13,13,7],0x1,0x0,365⟩,
  ⟨[16,14,9,8],0x1,0x0,372⟩,
  ⟨[16,14,9,9],0x1,0x0,373⟩,
  ⟨[16,14,10,7],0x1,0x0,374⟩]
def gateData94 : Array RowGate := #[
  ⟨[16,14,10,8],0x1,0x0,375⟩,
  ⟨[16,14,10,9],0x1,0x0,376⟩,
  ⟨[16,14,11,6],0x1,0x0,378⟩,
  ⟨[16,14,11,7],0x1,0x0,379⟩,
  ⟨[16,14,11,8],0x1,0x0,380⟩,
  ⟨[16,14,12,6],0x1,0x0,384⟩,
  ⟨[16,14,12,7],0x1,0x0,385⟩,
  ⟨[16,14,13,5],0x1,0x0,391⟩,
  ⟨[16,14,13,6],0x1,0x0,392⟩,
  ⟨[16,14,14,5],0x1,0x0,400⟩,
  ⟨[16,15,9,8],0x1,0x0,410⟩,
  ⟨[16,15,9,9],0x1,0x0,411⟩,
  ⟨[16,15,10,7],0x1,0x0,412⟩,
  ⟨[16,15,10,8],0x1,0x0,413⟩,
  ⟨[16,15,11,6],0x1,0x0,416⟩,
  ⟨[16,15,11,7],0x1,0x0,417⟩]
def gateData95 : Array RowGate := #[
  ⟨[16,15,12,6],0x1,0x0,422⟩,
  ⟨[16,15,13,5],0x1,0x0,429⟩,
  ⟨[16,16,9,8],0x1,0x0,459⟩,
  ⟨[16,16,10,7],0x1,0x0,461⟩,
  ⟨[16,16,11,6],0x1,0x0,465⟩,
  ⟨[17,9,9,8],0x1,0x0,305⟩,
  ⟨[17,9,9,9],0x1,0x0,306⟩,
  ⟨[17,10,9,8],0x1,0x0,307⟩,
  ⟨[17,10,9,9],0x1,0x0,308⟩,
  ⟨[17,10,10,7],0x1,0x0,309⟩,
  ⟨[17,10,10,8],0x1,0x0,310⟩,
  ⟨[17,10,10,9],0x1,0x0,311⟩,
  ⟨[17,10,10,10],0x1,0x0,312⟩,
  ⟨[17,11,9,8],0x1,0x0,313⟩,
  ⟨[17,11,9,9],0x1,0x0,314⟩,
  ⟨[17,11,10,7],0x1,0x0,315⟩]
def gateData96 : Array RowGate := #[
  ⟨[17,11,10,8],0x1,0x0,316⟩,
  ⟨[17,11,10,9],0x1,0x0,317⟩,
  ⟨[17,11,10,10],0x1,0x0,318⟩,
  ⟨[17,11,11,6],0x1,0x0,319⟩,
  ⟨[17,11,11,7],0x1,0x0,320⟩,
  ⟨[17,11,11,8],0x1,0x0,321⟩,
  ⟨[17,11,11,9],0x1,0x0,322⟩,
  ⟨[17,12,9,8],0x1,0x0,325⟩,
  ⟨[17,12,9,9],0x1,0x0,326⟩,
  ⟨[17,12,10,7],0x1,0x0,327⟩,
  ⟨[17,12,10,8],0x1,0x0,328⟩,
  ⟨[17,12,10,9],0x1,0x0,329⟩,
  ⟨[17,12,11,6],0x1,0x0,331⟩,
  ⟨[17,12,11,7],0x1,0x0,332⟩,
  ⟨[17,12,11,8],0x1,0x0,333⟩,
  ⟨[17,12,12,6],0x1,0x0,337⟩]
def gateData97 : Array RowGate := #[
  ⟨[17,12,12,7],0x1,0x0,338⟩,
  ⟨[17,13,9,8],0x1,0x0,344⟩,
  ⟨[17,13,9,9],0x1,0x0,345⟩,
  ⟨[17,13,10,7],0x1,0x0,346⟩,
  ⟨[17,13,10,8],0x1,0x0,347⟩,
  ⟨[17,13,11,6],0x1,0x0,350⟩,
  ⟨[17,13,11,7],0x1,0x0,351⟩,
  ⟨[17,13,12,6],0x1,0x0,356⟩,
  ⟨[17,13,13,5],0x1,0x0,363⟩,
  ⟨[17,14,9,8],0x1,0x0,372⟩,
  ⟨[17,14,10,7],0x1,0x0,374⟩,
  ⟨[17,14,11,6],0x1,0x0,378⟩,
  ⟨[17,16,16,16],0x1,0x0,519⟩,
  ⟨[17,17,16,15],0x1,0x0,579⟩,
  ⟨[17,17,17,14],0x1,0x0,590⟩,
  ⟨[18,9,9,8],0x1,0x0,305⟩]
def gateData98 : Array RowGate := #[
  ⟨[18,9,9,9],0x1,0x0,306⟩,
  ⟨[18,10,9,8],0x1,0x0,307⟩,
  ⟨[18,10,9,9],0x1,0x0,308⟩,
  ⟨[18,10,10,7],0x1,0x0,309⟩,
  ⟨[18,10,10,8],0x1,0x0,310⟩,
  ⟨[18,10,10,9],0x1,0x0,311⟩,
  ⟨[18,11,9,8],0x1,0x0,313⟩,
  ⟨[18,11,9,9],0x1,0x0,314⟩,
  ⟨[18,11,10,7],0x1,0x0,315⟩,
  ⟨[18,11,10,8],0x1,0x0,316⟩,
  ⟨[18,11,11,6],0x1,0x0,319⟩,
  ⟨[18,11,11,7],0x1,0x0,320⟩,
  ⟨[18,12,9,8],0x1,0x0,325⟩,
  ⟨[18,12,10,7],0x1,0x0,327⟩,
  ⟨[18,12,11,6],0x1,0x0,331⟩,
  ⟨[18,16,16,15],0x1,0x0,518⟩]
def gateData99 : Array RowGate := #[
  ⟨[18,17,15,15],0x1,0x0,568⟩,
  ⟨[18,17,16,14],0x1,0x0,578⟩,
  ⟨[18,17,17,13],0x1,0x0,589⟩,
  ⟨[18,18,15,14],0x1,0x0,638⟩,
  ⟨[18,18,16,13],0x1,0x0,647⟩,
  ⟨[18,18,17,12],0x1,0x0,656⟩,
  ⟨[18,18,18,11],0x1,0x0,664⟩,
  ⟨[19,9,9,8],0x1,0x0,305⟩,
  ⟨[19,9,9,9],0x1,0x0,306⟩,
  ⟨[19,10,9,8],0x1,0x0,307⟩,
  ⟨[19,10,10,7],0x1,0x0,309⟩,
  ⟨[19,16,15,15],0x1,0x0,507⟩,
  ⟨[19,16,16,14],0x1,0x0,517⟩,
  ⟨[19,17,15,14],0x1,0x0,567⟩,
  ⟨[19,17,16,13],0x1,0x0,577⟩,
  ⟨[19,17,17,12],0x1,0x0,588⟩]
def gateData100 : Array RowGate := #[
  ⟨[19,18,14,14],0x1,0x0,628⟩,
  ⟨[19,18,15,13],0x1,0x0,637⟩,
  ⟨[19,18,16,12],0x1,0x0,646⟩,
  ⟨[19,18,17,11],0x1,0x0,655⟩,
  ⟨[19,18,18,10],0x1,0x0,663⟩,
  ⟨[19,19,14,13],0x1,0x0,701⟩,
  ⟨[19,19,15,12],0x1,0x0,709⟩,
  ⟨[19,19,16,11],0x1,0x0,716⟩,
  ⟨[19,19,17,10],0x1,0x0,723⟩,
  ⟨[19,19,18,9],0x1,0x0,729⟩,
  ⟨[19,19,19,8],0x1,0x0,734⟩,
  ⟨[20,15,15,15],0x1,0x0,458⟩,
  ⟨[20,16,15,14],0x1,0x0,506⟩,
  ⟨[20,16,16,13],0x1,0x0,516⟩,
  ⟨[20,17,14,14],0x1,0x0,557⟩,
  ⟨[20,17,15,13],0x1,0x0,566⟩]
def gateData101 : Array RowGate := #[
  ⟨[20,17,16,12],0x1,0x0,576⟩,
  ⟨[20,17,17,11],0x1,0x0,587⟩,
  ⟨[20,18,14,13],0x1,0x0,627⟩,
  ⟨[20,18,15,12],0x1,0x0,636⟩,
  ⟨[20,18,16,11],0x1,0x0,645⟩,
  ⟨[20,18,17,10],0x1,0x0,654⟩,
  ⟨[20,18,18,9],0x1,0x0,662⟩,
  ⟨[20,19,13,13],0x1,0x0,692⟩,
  ⟨[20,19,14,12],0x1,0x0,700⟩,
  ⟨[20,19,15,11],0x1,0x0,708⟩,
  ⟨[20,19,16,10],0x1,0x0,715⟩,
  ⟨[20,19,17,9],0x1,0x0,722⟩,
  ⟨[20,19,18,8],0x1,0x0,728⟩,
  ⟨[20,19,19,7],0x1,0x0,733⟩,
  ⟨[20,20,13,12],0x1,0x0,761⟩,
  ⟨[20,20,14,11],0x1,0x0,768⟩]
def gateData102 : Array RowGate := #[
  ⟨[20,20,15,10],0x1,0x0,774⟩,
  ⟨[20,20,16,9],0x1,0x0,779⟩,
  ⟨[20,20,17,8],0x1,0x0,784⟩,
  ⟨[20,20,18,7],0x1,0x0,788⟩,
  ⟨[20,20,19,6],0x1,0x0,791⟩,
  ⟨[20,20,20,5],0x1,0x0,793⟩,
  ⟨[21,15,15,14],0x1,0x0,457⟩,
  ⟨[21,16,14,14],0x1,0x0,496⟩,
  ⟨[21,16,15,13],0x1,0x0,505⟩,
  ⟨[21,16,16,12],0x1,0x0,515⟩,
  ⟨[21,17,14,13],0x1,0x0,556⟩,
  ⟨[21,17,15,12],0x1,0x0,565⟩,
  ⟨[21,17,16,11],0x1,0x0,575⟩,
  ⟨[21,17,17,10],0x1,0x0,586⟩,
  ⟨[21,18,13,13],0x1,0x0,618⟩,
  ⟨[21,18,14,12],0x1,0x0,626⟩]
def gateData103 : Array RowGate := #[
  ⟨[21,18,15,11],0x1,0x0,635⟩,
  ⟨[21,18,16,10],0x1,0x0,644⟩,
  ⟨[21,18,17,9],0x1,0x0,653⟩,
  ⟨[21,18,18,8],0x1,0x0,661⟩,
  ⟨[21,19,13,12],0x1,0x0,691⟩,
  ⟨[21,19,14,11],0x1,0x0,699⟩,
  ⟨[21,19,15,10],0x1,0x0,707⟩,
  ⟨[21,19,16,9],0x1,0x0,714⟩,
  ⟨[21,19,17,8],0x1,0x0,721⟩,
  ⟨[21,19,18,7],0x1,0x0,727⟩,
  ⟨[21,19,19,6],0x1,0x0,732⟩,
  ⟨[21,20,12,12],0x1,0x0,753⟩,
  ⟨[21,20,13,11],0x1,0x0,760⟩,
  ⟨[21,20,14,10],0x1,0x0,767⟩,
  ⟨[21,20,15,9],0x1,0x0,773⟩,
  ⟨[21,20,16,8],0x1,0x0,778⟩]
def gateData104 : Array RowGate := #[
  ⟨[21,20,17,7],0x1,0x0,783⟩,
  ⟨[21,20,18,6],0x1,0x0,787⟩,
  ⟨[21,20,19,5],0x1,0x0,790⟩,
  ⟨[21,20,20,4],0x1,0x0,792⟩,
  ⟨[21,21,12,11],0x1,0x0,811⟩,
  ⟨[21,21,13,10],0x1,0x0,817⟩,
  ⟨[21,21,14,9],0x1,0x0,822⟩,
  ⟨[21,21,15,8],0x1,0x0,826⟩,
  ⟨[21,21,16,7],0x1,0x0,829⟩,
  ⟨[21,21,17,6],0x1,0x0,832⟩,
  ⟨[21,21,18,5],0x1,0x0,834⟩,
  ⟨[21,21,19,4],0x1,0x0,835⟩,
  ⟨[22,15,14,14],0x1,0x0,447⟩,
  ⟨[22,15,15,13],0x1,0x0,456⟩,
  ⟨[22,16,14,13],0x1,0x0,495⟩,
  ⟨[22,16,15,12],0x1,0x0,504⟩]
def gateData105 : Array RowGate := #[
  ⟨[22,16,16,11],0x1,0x0,514⟩,
  ⟨[22,17,13,13],0x1,0x0,547⟩,
  ⟨[22,17,14,12],0x1,0x0,555⟩,
  ⟨[22,17,15,11],0x1,0x0,564⟩,
  ⟨[22,17,16,10],0x1,0x0,574⟩,
  ⟨[22,17,17,9],0x1,0x0,585⟩,
  ⟨[22,18,13,12],0x1,0x0,617⟩,
  ⟨[22,18,14,11],0x1,0x0,625⟩,
  ⟨[22,18,15,10],0x1,0x0,634⟩,
  ⟨[22,18,16,9],0x1,0x0,643⟩,
  ⟨[22,18,17,8],0x1,0x0,652⟩,
  ⟨[22,18,18,7],0x1,0x0,660⟩,
  ⟨[22,19,12,12],0x1,0x0,683⟩,
  ⟨[22,19,13,11],0x1,0x0,690⟩,
  ⟨[22,19,14,10],0x1,0x0,698⟩,
  ⟨[22,19,15,9],0x1,0x0,706⟩]
def gateData106 : Array RowGate := #[
  ⟨[22,19,16,8],0x1,0x0,713⟩,
  ⟨[22,19,17,7],0x1,0x0,720⟩,
  ⟨[22,19,18,6],0x1,0x0,726⟩,
  ⟨[22,19,19,5],0x1,0x0,731⟩,
  ⟨[22,20,12,11],0x1,0x0,752⟩,
  ⟨[22,20,13,10],0x1,0x0,759⟩,
  ⟨[22,20,14,9],0x1,0x0,766⟩,
  ⟨[22,20,15,8],0x1,0x0,772⟩,
  ⟨[22,20,16,7],0x1,0x0,777⟩,
  ⟨[22,20,17,6],0x1,0x0,782⟩,
  ⟨[22,20,18,5],0x1,0x0,786⟩,
  ⟨[22,20,19,4],0x1,0x0,789⟩,
  ⟨[22,21,11,11],0x1,0x0,805⟩,
  ⟨[22,21,12,10],0x1,0x0,810⟩,
  ⟨[22,21,13,9],0x1,0x0,816⟩,
  ⟨[22,21,14,8],0x1,0x0,821⟩]
def gateData107 : Array RowGate := #[
  ⟨[22,21,15,7],0x1,0x0,825⟩,
  ⟨[22,21,16,6],0x1,0x0,828⟩,
  ⟨[22,21,17,5],0x1,0x0,831⟩,
  ⟨[22,21,18,4],0x1,0x0,833⟩,
  ⟨[22,22,11,10],0x1,0x0,846⟩,
  ⟨[22,22,12,9],0x1,0x0,850⟩,
  ⟨[22,22,13,8],0x1,0x0,854⟩,
  ⟨[22,22,14,7],0x1,0x0,857⟩,
  ⟨[22,22,15,6],0x1,0x0,859⟩,
  ⟨[22,22,16,5],0x1,0x0,860⟩,
  ⟨[22,22,17,4],0x1,0x0,861⟩,
  ⟨[23,14,14,14],0x1,0x0,409⟩,
  ⟨[23,15,14,13],0x1,0x0,446⟩,
  ⟨[23,15,15,12],0x1,0x0,455⟩,
  ⟨[23,16,13,13],0x1,0x0,486⟩,
  ⟨[23,16,14,12],0x1,0x0,494⟩]
def gateData108 : Array RowGate := #[
  ⟨[23,16,15,11],0x1,0x0,503⟩,
  ⟨[23,16,16,10],0x1,0x0,513⟩,
  ⟨[23,17,13,12],0x1,0x0,546⟩,
  ⟨[23,17,14,11],0x1,0x0,554⟩,
  ⟨[23,17,15,10],0x1,0x0,563⟩,
  ⟨[23,17,16,9],0x1,0x0,573⟩,
  ⟨[23,17,17,8],0x1,0x0,584⟩,
  ⟨[23,18,12,12],0x1,0x0,609⟩,
  ⟨[23,18,13,11],0x1,0x0,616⟩,
  ⟨[23,18,14,10],0x1,0x0,624⟩,
  ⟨[23,18,15,9],0x1,0x0,633⟩,
  ⟨[23,18,16,8],0x1,0x0,642⟩,
  ⟨[23,18,17,7],0x1,0x0,651⟩,
  ⟨[23,18,18,6],0x1,0x0,659⟩,
  ⟨[23,19,12,11],0x1,0x0,682⟩,
  ⟨[23,19,13,10],0x1,0x0,689⟩]
def gateData109 : Array RowGate := #[
  ⟨[23,19,14,9],0x1,0x0,697⟩,
  ⟨[23,19,15,8],0x1,0x0,705⟩,
  ⟨[23,19,16,7],0x1,0x0,712⟩,
  ⟨[23,19,17,6],0x1,0x0,719⟩,
  ⟨[23,19,18,5],0x1,0x0,725⟩,
  ⟨[23,19,19,4],0x1,0x0,730⟩,
  ⟨[23,20,11,11],0x1,0x0,746⟩,
  ⟨[23,20,12,10],0x1,0x0,751⟩,
  ⟨[23,20,13,9],0x1,0x0,758⟩,
  ⟨[23,20,14,8],0x1,0x0,765⟩,
  ⟨[23,20,15,7],0x1,0x0,771⟩,
  ⟨[23,20,16,6],0x1,0x0,776⟩,
  ⟨[23,20,17,5],0x1,0x0,781⟩,
  ⟨[23,20,18,4],0x1,0x0,785⟩,
  ⟨[23,21,11,10],0x1,0x0,804⟩,
  ⟨[23,21,12,9],0x1,0x0,809⟩]
def gateData110 : Array RowGate := #[
  ⟨[23,21,13,8],0x1,0x0,815⟩,
  ⟨[23,21,14,7],0x1,0x0,820⟩,
  ⟨[23,21,15,6],0x1,0x0,824⟩,
  ⟨[23,21,16,5],0x1,0x0,827⟩,
  ⟨[23,21,17,4],0x1,0x0,830⟩,
  ⟨[23,22,10,10],0x1,0x0,841⟩,
  ⟨[23,22,11,9],0x1,0x0,845⟩,
  ⟨[23,22,12,8],0x1,0x0,849⟩,
  ⟨[23,22,13,7],0x1,0x0,853⟩,
  ⟨[23,22,14,6],0x1,0x0,856⟩,
  ⟨[23,22,15,5],0x1,0x0,858⟩,
  ⟨[23,23,10,9],0x1,0x0,867⟩,
  ⟨[23,23,11,8],0x1,0x0,870⟩,
  ⟨[23,23,12,7],0x1,0x0,872⟩,
  ⟨[23,23,13,6],0x1,0x0,874⟩,
  ⟨[23,23,14,5],0x1,0x0,875⟩]
def gateData111 : Array RowGate := #[
  ⟨[24,14,14,13],0x1,0x0,408⟩,
  ⟨[24,15,13,13],0x1,0x0,437⟩,
  ⟨[24,15,14,12],0x1,0x0,445⟩,
  ⟨[24,15,15,11],0x1,0x0,454⟩,
  ⟨[24,16,13,12],0x1,0x0,485⟩,
  ⟨[24,16,14,11],0x1,0x0,493⟩,
  ⟨[24,16,15,10],0x1,0x0,502⟩,
  ⟨[24,16,16,9],0x1,0x0,512⟩,
  ⟨[24,17,12,12],0x1,0x0,538⟩,
  ⟨[24,17,13,11],0x1,0x0,545⟩,
  ⟨[24,17,14,10],0x1,0x0,553⟩,
  ⟨[24,17,15,9],0x1,0x0,562⟩,
  ⟨[24,17,16,8],0x1,0x0,572⟩,
  ⟨[24,17,17,7],0x1,0x0,583⟩,
  ⟨[24,18,12,11],0x1,0x0,608⟩,
  ⟨[24,18,13,10],0x1,0x0,615⟩]
def gateData112 : Array RowGate := #[
  ⟨[24,18,14,9],0x1,0x0,623⟩,
  ⟨[24,18,15,8],0x1,0x0,632⟩,
  ⟨[24,18,16,7],0x1,0x0,641⟩,
  ⟨[24,18,17,6],0x1,0x0,650⟩,
  ⟨[24,18,18,5],0x1,0x0,658⟩,
  ⟨[24,19,11,11],0x1,0x0,676⟩,
  ⟨[24,19,12,10],0x1,0x0,681⟩,
  ⟨[24,19,13,9],0x1,0x0,688⟩,
  ⟨[24,19,14,8],0x1,0x0,696⟩,
  ⟨[24,19,15,7],0x1,0x0,704⟩,
  ⟨[24,19,16,6],0x1,0x0,711⟩,
  ⟨[24,19,17,5],0x1,0x0,718⟩,
  ⟨[24,19,18,4],0x1,0x0,724⟩,
  ⟨[24,20,11,10],0x1,0x0,745⟩,
  ⟨[24,20,12,9],0x1,0x0,750⟩,
  ⟨[24,20,13,8],0x1,0x0,757⟩]
def gateData113 : Array RowGate := #[
  ⟨[24,20,14,7],0x1,0x0,764⟩,
  ⟨[24,20,15,6],0x1,0x0,770⟩,
  ⟨[24,20,16,5],0x1,0x0,775⟩,
  ⟨[24,20,17,4],0x1,0x0,780⟩,
  ⟨[24,21,10,10],0x1,0x0,799⟩,
  ⟨[24,21,11,9],0x1,0x0,803⟩,
  ⟨[24,21,12,8],0x1,0x0,808⟩,
  ⟨[24,21,13,7],0x1,0x0,814⟩,
  ⟨[24,21,14,6],0x1,0x0,819⟩,
  ⟨[24,21,15,5],0x1,0x0,823⟩,
  ⟨[24,22,10,9],0x1,0x0,840⟩,
  ⟨[24,22,11,8],0x1,0x0,844⟩,
  ⟨[24,22,12,7],0x1,0x0,848⟩,
  ⟨[24,22,13,6],0x1,0x0,852⟩,
  ⟨[24,22,14,5],0x1,0x0,855⟩,
  ⟨[24,23,9,9],0x1,0x0,864⟩]
def gateData114 : Array RowGate := #[
  ⟨[24,23,10,8],0x1,0x0,866⟩,
  ⟨[24,23,11,7],0x1,0x0,869⟩,
  ⟨[24,23,12,6],0x1,0x0,871⟩,
  ⟨[24,23,13,5],0x1,0x0,873⟩,
  ⟨[24,24,9,8],0x1,0x0,879⟩,
  ⟨[24,24,10,7],0x1,0x0,880⟩,
  ⟨[24,24,11,6],0x1,0x0,881⟩,
  ⟨[25,14,13,13],0x1,0x0,399⟩,
  ⟨[25,14,14,12],0x1,0x0,407⟩,
  ⟨[25,15,13,12],0x1,0x0,436⟩,
  ⟨[25,15,14,11],0x1,0x0,444⟩,
  ⟨[25,15,15,10],0x1,0x0,453⟩,
  ⟨[25,16,12,12],0x1,0x0,477⟩,
  ⟨[25,16,13,11],0x1,0x0,484⟩,
  ⟨[25,16,14,10],0x1,0x0,492⟩,
  ⟨[25,16,15,9],0x1,0x0,501⟩]
def gateData115 : Array RowGate := #[
  ⟨[25,16,16,8],0x1,0x0,511⟩,
  ⟨[25,17,12,11],0x1,0x0,537⟩,
  ⟨[25,17,13,10],0x1,0x0,544⟩,
  ⟨[25,17,14,9],0x1,0x0,552⟩,
  ⟨[25,17,15,8],0x1,0x0,561⟩,
  ⟨[25,17,16,7],0x1,0x0,571⟩,
  ⟨[25,17,17,6],0x1,0x0,582⟩,
  ⟨[25,18,11,11],0x1,0x0,602⟩,
  ⟨[25,18,12,10],0x1,0x0,607⟩,
  ⟨[25,18,13,9],0x1,0x0,614⟩,
  ⟨[25,18,14,8],0x1,0x0,622⟩,
  ⟨[25,18,15,7],0x1,0x0,631⟩,
  ⟨[25,18,16,6],0x1,0x0,640⟩,
  ⟨[25,18,17,5],0x1,0x0,649⟩,
  ⟨[25,18,18,4],0x1,0x0,657⟩,
  ⟨[25,19,11,10],0x1,0x0,675⟩]
def gateData116 : Array RowGate := #[
  ⟨[25,19,12,9],0x1,0x0,680⟩,
  ⟨[25,19,13,8],0x1,0x0,687⟩,
  ⟨[25,19,14,7],0x1,0x0,695⟩,
  ⟨[25,19,15,6],0x1,0x0,703⟩,
  ⟨[25,19,16,5],0x1,0x0,710⟩,
  ⟨[25,19,17,4],0x1,0x0,717⟩,
  ⟨[25,20,10,10],0x1,0x0,740⟩,
  ⟨[25,20,11,9],0x1,0x0,744⟩,
  ⟨[25,20,12,8],0x1,0x0,749⟩,
  ⟨[25,20,13,7],0x1,0x0,756⟩,
  ⟨[25,20,14,6],0x1,0x0,763⟩,
  ⟨[25,20,15,5],0x1,0x0,769⟩,
  ⟨[25,21,10,9],0x1,0x0,798⟩,
  ⟨[25,21,11,8],0x1,0x0,802⟩,
  ⟨[25,21,12,7],0x1,0x0,807⟩,
  ⟨[25,21,13,6],0x1,0x0,813⟩]
def gateData117 : Array RowGate := #[
  ⟨[25,21,14,5],0x1,0x0,818⟩,
  ⟨[25,22,9,9],0x1,0x0,837⟩,
  ⟨[25,22,10,8],0x1,0x0,839⟩,
  ⟨[25,22,11,7],0x1,0x0,843⟩,
  ⟨[25,22,12,6],0x1,0x0,847⟩,
  ⟨[25,22,13,5],0x1,0x0,851⟩,
  ⟨[25,23,9,8],0x1,0x0,863⟩,
  ⟨[25,23,10,7],0x1,0x0,865⟩,
  ⟨[25,23,11,6],0x1,0x0,868⟩,
  ⟨[26,13,13,13],0x1,0x0,371⟩,
  ⟨[26,14,13,12],0x1,0x0,398⟩,
  ⟨[26,14,14,11],0x1,0x0,406⟩,
  ⟨[26,15,12,12],0x1,0x0,428⟩,
  ⟨[26,15,13,11],0x1,0x0,435⟩,
  ⟨[26,15,14,10],0x1,0x0,443⟩,
  ⟨[26,15,15,9],0x1,0x0,452⟩]
def gateData118 : Array RowGate := #[
  ⟨[26,16,12,11],0x1,0x0,476⟩,
  ⟨[26,16,13,10],0x1,0x0,483⟩,
  ⟨[26,16,14,9],0x1,0x0,491⟩,
  ⟨[26,16,15,8],0x1,0x0,500⟩,
  ⟨[26,16,16,7],0x1,0x0,510⟩,
  ⟨[26,17,11,11],0x1,0x0,531⟩,
  ⟨[26,17,12,10],0x1,0x0,536⟩,
  ⟨[26,17,13,9],0x1,0x0,543⟩,
  ⟨[26,17,14,8],0x1,0x0,551⟩,
  ⟨[26,17,15,7],0x1,0x0,560⟩,
  ⟨[26,17,16,6],0x1,0x0,570⟩,
  ⟨[26,17,17,5],0x1,0x0,581⟩,
  ⟨[26,18,11,10],0x1,0x0,601⟩,
  ⟨[26,18,12,9],0x1,0x0,606⟩,
  ⟨[26,18,13,8],0x1,0x0,613⟩,
  ⟨[26,18,14,7],0x1,0x0,621⟩]
def gateData119 : Array RowGate := #[
  ⟨[26,18,15,6],0x1,0x0,630⟩,
  ⟨[26,18,16,5],0x1,0x0,639⟩,
  ⟨[26,18,17,4],0x1,0x0,648⟩,
  ⟨[26,19,10,10],0x1,0x0,670⟩,
  ⟨[26,19,11,9],0x1,0x0,674⟩,
  ⟨[26,19,12,8],0x1,0x0,679⟩,
  ⟨[26,19,13,7],0x1,0x0,686⟩,
  ⟨[26,19,14,6],0x1,0x0,694⟩,
  ⟨[26,19,15,5],0x1,0x0,702⟩,
  ⟨[26,20,10,9],0x1,0x0,739⟩,
  ⟨[26,20,11,8],0x1,0x0,743⟩,
  ⟨[26,20,12,7],0x1,0x0,748⟩,
  ⟨[26,20,13,6],0x1,0x0,755⟩,
  ⟨[26,20,14,5],0x1,0x0,762⟩,
  ⟨[26,21,9,9],0x1,0x0,795⟩,
  ⟨[26,21,10,8],0x1,0x0,797⟩]
def gateData120 : Array RowGate := #[
  ⟨[26,21,11,7],0x1,0x0,801⟩,
  ⟨[26,21,12,6],0x1,0x0,806⟩,
  ⟨[26,21,13,5],0x1,0x0,812⟩,
  ⟨[26,22,9,8],0x1,0x0,836⟩,
  ⟨[26,22,10,7],0x1,0x0,838⟩,
  ⟨[26,22,11,6],0x1,0x0,842⟩,
  ⟨[27,13,13,12],0x1,0x0,370⟩,
  ⟨[27,14,12,12],0x1,0x0,390⟩,
  ⟨[27,14,13,11],0x1,0x0,397⟩,
  ⟨[27,14,14,10],0x1,0x0,405⟩,
  ⟨[27,15,12,11],0x1,0x0,427⟩,
  ⟨[27,15,13,10],0x1,0x0,434⟩,
  ⟨[27,15,14,9],0x1,0x0,442⟩,
  ⟨[27,15,15,8],0x1,0x0,451⟩,
  ⟨[27,16,11,11],0x1,0x0,470⟩,
  ⟨[27,16,12,10],0x1,0x0,475⟩]
def gateData121 : Array RowGate := #[
  ⟨[27,16,13,9],0x1,0x0,482⟩,
  ⟨[27,16,14,8],0x1,0x0,490⟩,
  ⟨[27,16,15,7],0x1,0x0,499⟩,
  ⟨[27,16,16,6],0x1,0x0,509⟩,
  ⟨[27,17,11,10],0x1,0x0,530⟩,
  ⟨[27,17,12,9],0x1,0x0,535⟩,
  ⟨[27,17,13,8],0x1,0x0,542⟩,
  ⟨[27,17,14,7],0x1,0x0,550⟩,
  ⟨[27,17,15,6],0x1,0x0,559⟩,
  ⟨[27,17,16,5],0x1,0x0,569⟩,
  ⟨[27,17,17,4],0x1,0x0,580⟩,
  ⟨[27,18,10,10],0x1,0x0,596⟩,
  ⟨[27,18,11,9],0x1,0x0,600⟩,
  ⟨[27,18,12,8],0x1,0x0,605⟩,
  ⟨[27,18,13,7],0x1,0x0,612⟩,
  ⟨[27,18,14,6],0x1,0x0,620⟩]
def gateData122 : Array RowGate := #[
  ⟨[27,18,15,5],0x1,0x0,629⟩,
  ⟨[27,19,10,9],0x1,0x0,669⟩,
  ⟨[27,19,11,8],0x1,0x0,673⟩,
  ⟨[27,19,12,7],0x1,0x0,678⟩,
  ⟨[27,19,13,6],0x1,0x0,685⟩,
  ⟨[27,19,14,5],0x1,0x0,693⟩,
  ⟨[27,20,9,9],0x1,0x0,736⟩,
  ⟨[27,20,10,8],0x1,0x0,738⟩,
  ⟨[27,20,11,7],0x1,0x0,742⟩,
  ⟨[27,20,12,6],0x1,0x0,747⟩,
  ⟨[27,20,13,5],0x1,0x0,754⟩,
  ⟨[27,21,9,8],0x1,0x0,794⟩,
  ⟨[27,21,10,7],0x1,0x0,796⟩,
  ⟨[27,21,11,6],0x1,0x0,800⟩,
  ⟨[28,13,12,12],0x1,0x0,362⟩,
  ⟨[28,13,13,11],0x1,0x0,369⟩]
def gateData123 : Array RowGate := #[
  ⟨[28,14,12,11],0x1,0x0,389⟩,
  ⟨[28,14,13,10],0x1,0x0,396⟩,
  ⟨[28,14,14,9],0x1,0x0,404⟩,
  ⟨[28,15,11,11],0x1,0x0,421⟩,
  ⟨[28,15,12,10],0x1,0x0,426⟩,
  ⟨[28,15,13,9],0x1,0x0,433⟩,
  ⟨[28,15,14,8],0x1,0x0,441⟩,
  ⟨[28,15,15,7],0x1,0x0,450⟩,
  ⟨[28,16,11,10],0x1,0x0,469⟩,
  ⟨[28,16,12,9],0x1,0x0,474⟩,
  ⟨[28,16,13,8],0x1,0x0,481⟩,
  ⟨[28,16,14,7],0x1,0x0,489⟩,
  ⟨[28,16,15,6],0x1,0x0,498⟩,
  ⟨[28,16,16,5],0x1,0x0,508⟩,
  ⟨[28,17,10,10],0x1,0x0,525⟩,
  ⟨[28,17,11,9],0x1,0x0,529⟩]
def gateData124 : Array RowGate := #[
  ⟨[28,17,12,8],0x1,0x0,534⟩,
  ⟨[28,17,13,7],0x1,0x0,541⟩,
  ⟨[28,17,14,6],0x1,0x0,549⟩,
  ⟨[28,17,15,5],0x1,0x0,558⟩,
  ⟨[28,18,10,9],0x1,0x0,595⟩,
  ⟨[28,18,11,8],0x1,0x0,599⟩,
  ⟨[28,18,12,7],0x1,0x0,604⟩,
  ⟨[28,18,13,6],0x1,0x0,611⟩,
  ⟨[28,18,14,5],0x1,0x0,619⟩,
  ⟨[28,19,9,9],0x1,0x0,666⟩,
  ⟨[28,19,10,8],0x1,0x0,668⟩,
  ⟨[28,19,11,7],0x1,0x0,672⟩,
  ⟨[28,19,12,6],0x1,0x0,677⟩,
  ⟨[28,19,13,5],0x1,0x0,684⟩,
  ⟨[28,20,9,8],0x1,0x0,735⟩,
  ⟨[28,20,10,7],0x1,0x0,737⟩]
def gateData125 : Array RowGate := #[
  ⟨[28,20,11,6],0x1,0x0,741⟩,
  ⟨[29,12,12,12],0x1,0x0,343⟩,
  ⟨[29,13,12,11],0x1,0x0,361⟩,
  ⟨[29,13,13,10],0x1,0x0,368⟩,
  ⟨[29,14,11,11],0x1,0x0,383⟩,
  ⟨[29,14,12,10],0x1,0x0,388⟩,
  ⟨[29,14,13,9],0x1,0x0,395⟩,
  ⟨[29,14,14,8],0x1,0x0,403⟩,
  ⟨[29,15,11,10],0x1,0x0,420⟩,
  ⟨[29,15,12,9],0x1,0x0,425⟩,
  ⟨[29,15,13,8],0x1,0x0,432⟩,
  ⟨[29,15,14,7],0x1,0x0,440⟩,
  ⟨[29,15,15,6],0x1,0x0,449⟩,
  ⟨[29,16,10,10],0x1,0x0,464⟩,
  ⟨[29,16,11,9],0x1,0x0,468⟩,
  ⟨[29,16,12,8],0x1,0x0,473⟩]
def gateData126 : Array RowGate := #[
  ⟨[29,16,13,7],0x1,0x0,480⟩,
  ⟨[29,16,14,6],0x1,0x0,488⟩,
  ⟨[29,16,15,5],0x1,0x0,497⟩,
  ⟨[29,17,10,9],0x1,0x0,524⟩,
  ⟨[29,17,11,8],0x1,0x0,528⟩,
  ⟨[29,17,12,7],0x1,0x0,533⟩,
  ⟨[29,17,13,6],0x1,0x0,540⟩,
  ⟨[29,17,14,5],0x1,0x0,548⟩,
  ⟨[29,18,9,9],0x1,0x0,592⟩,
  ⟨[29,18,10,8],0x1,0x0,594⟩,
  ⟨[29,18,11,7],0x1,0x0,598⟩,
  ⟨[29,18,12,6],0x1,0x0,603⟩,
  ⟨[29,18,13,5],0x1,0x0,610⟩,
  ⟨[29,19,9,8],0x1,0x0,665⟩,
  ⟨[29,19,10,7],0x1,0x0,667⟩,
  ⟨[29,19,11,6],0x1,0x0,671⟩]
def gateData127 : Array RowGate := #[
  ⟨[30,12,12,11],0x1,0x0,342⟩,
  ⟨[30,13,11,11],0x1,0x0,355⟩,
  ⟨[30,13,12,10],0x1,0x0,360⟩,
  ⟨[30,13,13,9],0x1,0x0,367⟩,
  ⟨[30,14,11,10],0x1,0x0,382⟩,
  ⟨[30,14,12,9],0x1,0x0,387⟩,
  ⟨[30,14,13,8],0x1,0x0,394⟩,
  ⟨[30,14,14,7],0x1,0x0,402⟩,
  ⟨[30,15,10,10],0x1,0x0,415⟩,
  ⟨[30,15,11,9],0x1,0x0,419⟩,
  ⟨[30,15,12,8],0x1,0x0,424⟩,
  ⟨[30,15,13,7],0x1,0x0,431⟩,
  ⟨[30,15,14,6],0x1,0x0,439⟩,
  ⟨[30,15,15,5],0x1,0x0,448⟩,
  ⟨[30,16,10,9],0x1,0x0,463⟩,
  ⟨[30,16,11,8],0x1,0x0,467⟩]
def gateData128 : Array RowGate := #[
  ⟨[30,16,12,7],0x1,0x0,472⟩,
  ⟨[30,16,13,6],0x1,0x0,479⟩,
  ⟨[30,16,14,5],0x1,0x0,487⟩,
  ⟨[30,17,9,9],0x1,0x0,521⟩,
  ⟨[30,17,10,8],0x1,0x0,523⟩,
  ⟨[30,17,11,7],0x1,0x0,527⟩,
  ⟨[30,17,12,6],0x1,0x0,532⟩,
  ⟨[30,17,13,5],0x1,0x0,539⟩,
  ⟨[30,18,9,8],0x1,0x0,591⟩,
  ⟨[30,18,10,7],0x1,0x0,593⟩,
  ⟨[30,18,11,6],0x1,0x0,597⟩,
  ⟨[31,12,11,11],0x1,0x0,336⟩,
  ⟨[31,12,12,10],0x1,0x0,341⟩,
  ⟨[31,13,11,10],0x1,0x0,354⟩,
  ⟨[31,13,12,9],0x1,0x0,359⟩,
  ⟨[31,13,13,8],0x1,0x0,366⟩]
def gateData129 : Array RowGate := #[
  ⟨[31,14,10,10],0x1,0x0,377⟩,
  ⟨[31,14,11,9],0x1,0x0,381⟩,
  ⟨[31,14,12,8],0x1,0x0,386⟩,
  ⟨[31,14,13,7],0x1,0x0,393⟩,
  ⟨[31,14,14,6],0x1,0x0,401⟩,
  ⟨[31,15,10,9],0x1,0x0,414⟩,
  ⟨[31,15,11,8],0x1,0x0,418⟩,
  ⟨[31,15,12,7],0x1,0x0,423⟩,
  ⟨[31,15,13,6],0x1,0x0,430⟩,
  ⟨[31,15,14,5],0x1,0x0,438⟩,
  ⟨[31,16,9,9],0x1,0x0,460⟩,
  ⟨[31,16,10,8],0x1,0x0,462⟩,
  ⟨[31,16,11,7],0x1,0x0,466⟩,
  ⟨[31,16,12,6],0x1,0x0,471⟩,
  ⟨[31,16,13,5],0x1,0x0,478⟩,
  ⟨[31,17,9,8],0x1,0x0,520⟩]
def gateData130 : Array RowGate := #[
  ⟨[31,17,10,7],0x1,0x0,522⟩,
  ⟨[31,17,11,6],0x1,0x0,526⟩,
  ⟨[32,11,11,11],0x1,0x0,324⟩,
  ⟨[32,12,11,10],0x1,0x0,335⟩,
  ⟨[32,12,12,9],0x1,0x0,340⟩,
  ⟨[32,13,10,10],0x1,0x0,349⟩,
  ⟨[32,13,11,9],0x1,0x0,353⟩,
  ⟨[32,13,12,8],0x1,0x0,358⟩,
  ⟨[32,13,13,7],0x1,0x0,365⟩,
  ⟨[32,14,10,9],0x1,0x0,376⟩,
  ⟨[32,14,11,8],0x1,0x0,380⟩,
  ⟨[32,14,12,7],0x1,0x0,385⟩,
  ⟨[32,14,13,6],0x1,0x0,392⟩,
  ⟨[32,14,14,5],0x1,0x0,400⟩,
  ⟨[32,15,9,9],0x1,0x0,411⟩,
  ⟨[32,15,10,8],0x1,0x0,413⟩]
def gateData131 : Array RowGate := #[
  ⟨[32,15,11,7],0x1,0x0,417⟩,
  ⟨[32,15,12,6],0x1,0x0,422⟩,
  ⟨[32,15,13,5],0x1,0x0,429⟩,
  ⟨[32,16,9,8],0x1,0x0,459⟩,
  ⟨[32,16,10,7],0x1,0x0,461⟩,
  ⟨[32,16,11,6],0x1,0x0,465⟩,
  ⟨[33,11,11,10],0x1,0x0,323⟩,
  ⟨[33,12,10,10],0x1,0x0,330⟩,
  ⟨[33,12,11,9],0x1,0x0,334⟩,
  ⟨[33,12,12,8],0x1,0x0,339⟩,
  ⟨[33,13,10,9],0x1,0x0,348⟩,
  ⟨[33,13,11,8],0x1,0x0,352⟩,
  ⟨[33,13,12,7],0x1,0x0,357⟩,
  ⟨[33,13,13,6],0x1,0x0,364⟩,
  ⟨[33,14,9,9],0x1,0x0,373⟩,
  ⟨[33,14,10,8],0x1,0x0,375⟩]
def gateData132 : Array RowGate := #[
  ⟨[33,14,11,7],0x1,0x0,379⟩,
  ⟨[33,14,12,6],0x1,0x0,384⟩,
  ⟨[33,14,13,5],0x1,0x0,391⟩,
  ⟨[33,15,9,8],0x1,0x0,410⟩,
  ⟨[33,15,10,7],0x1,0x0,412⟩,
  ⟨[33,15,11,6],0x1,0x0,416⟩,
  ⟨[34,11,10,10],0x1,0x0,318⟩,
  ⟨[34,11,11,9],0x1,0x0,322⟩,
  ⟨[34,12,10,9],0x1,0x0,329⟩,
  ⟨[34,12,11,8],0x1,0x0,333⟩,
  ⟨[34,12,12,7],0x1,0x0,338⟩,
  ⟨[34,13,9,9],0x1,0x0,345⟩,
  ⟨[34,13,10,8],0x1,0x0,347⟩,
  ⟨[34,13,11,7],0x1,0x0,351⟩,
  ⟨[34,13,12,6],0x1,0x0,356⟩,
  ⟨[34,13,13,5],0x1,0x0,363⟩]
def gateData133 : Array RowGate := #[
  ⟨[34,14,9,8],0x1,0x0,372⟩,
  ⟨[34,14,10,7],0x1,0x0,374⟩,
  ⟨[34,14,11,6],0x1,0x0,378⟩,
  ⟨[35,10,10,10],0x1,0x0,312⟩,
  ⟨[35,11,10,9],0x1,0x0,317⟩,
  ⟨[35,11,11,8],0x1,0x0,321⟩,
  ⟨[35,12,9,9],0x1,0x0,326⟩,
  ⟨[35,12,10,8],0x1,0x0,328⟩,
  ⟨[35,12,11,7],0x1,0x0,332⟩,
  ⟨[35,12,12,6],0x1,0x0,337⟩,
  ⟨[35,13,9,8],0x1,0x0,344⟩,
  ⟨[35,13,10,7],0x1,0x0,346⟩,
  ⟨[35,13,11,6],0x1,0x0,350⟩,
  ⟨[36,10,10,9],0x1,0x0,311⟩,
  ⟨[36,11,9,9],0x1,0x0,314⟩,
  ⟨[36,11,10,8],0x1,0x0,316⟩]
def gateData134 : Array RowGate := #[
  ⟨[36,11,11,7],0x1,0x0,320⟩,
  ⟨[36,12,9,8],0x1,0x0,325⟩,
  ⟨[36,12,10,7],0x1,0x0,327⟩,
  ⟨[36,12,11,6],0x1,0x0,331⟩,
  ⟨[37,10,9,9],0x1,0x0,308⟩,
  ⟨[37,10,10,8],0x1,0x0,310⟩,
  ⟨[37,11,9,8],0x1,0x0,313⟩,
  ⟨[37,11,10,7],0x1,0x0,315⟩,
  ⟨[37,11,11,6],0x1,0x0,319⟩,
  ⟨[38,9,9,9],0x1,0x0,306⟩,
  ⟨[38,10,9,8],0x1,0x0,307⟩,
  ⟨[38,10,10,7],0x1,0x0,309⟩,
  ⟨[39,9,9,8],0x1,0x0,305⟩,
  ⟨[9,9,9,9,8],0x2,0x0,1119⟩,
  ⟨[9,9,9,9,9],0x2,0x100,1120⟩,
  ⟨[10,9,9,9,8],0x2,0x0,1119⟩]
def gateData135 : Array RowGate := #[
  ⟨[10,9,9,9,9],0x1,0x0,1120⟩,
  ⟨[10,10,9,9,8],0x1,0x0,1121⟩,
  ⟨[10,10,9,9,9],0x1,0x0,1122⟩,
  ⟨[10,10,10,9,8],0x1,0x0,1123⟩,
  ⟨[10,10,10,9,9],0x1,0x0,1124⟩,
  ⟨[10,10,10,10,7],0x1,0x0,1125⟩,
  ⟨[10,10,10,10,8],0x1,0x0,1126⟩,
  ⟨[10,10,10,10,9],0x1,0x0,1127⟩,
  ⟨[10,10,10,10,10],0x1,0x0,1128⟩,
  ⟨[11,9,9,9,8],0x1,0x0,1119⟩,
  ⟨[11,9,9,9,9],0x1,0x0,1120⟩,
  ⟨[11,10,9,9,8],0x1,0x0,1121⟩,
  ⟨[11,10,9,9,9],0x1,0x0,1122⟩,
  ⟨[11,10,10,9,8],0x1,0x0,1123⟩,
  ⟨[11,10,10,9,9],0x1,0x0,1124⟩,
  ⟨[11,10,10,10,7],0x1,0x0,1125⟩]
def gateData136 : Array RowGate := #[
  ⟨[11,10,10,10,8],0x1,0x0,1126⟩,
  ⟨[11,10,10,10,9],0x1,0x0,1127⟩,
  ⟨[11,10,10,10,10],0x1,0x0,1128⟩,
  ⟨[11,11,9,9,8],0x1,0x0,1129⟩,
  ⟨[11,11,9,9,9],0x1,0x0,1130⟩,
  ⟨[11,11,10,9,8],0x1,0x0,1131⟩,
  ⟨[11,11,10,9,9],0x1,0x0,1132⟩,
  ⟨[11,11,10,10,7],0x1,0x0,1133⟩,
  ⟨[11,11,10,10,8],0x1,0x0,1134⟩,
  ⟨[11,11,10,10,9],0x1,0x0,1135⟩,
  ⟨[11,11,10,10,10],0x1,0x0,1136⟩,
  ⟨[11,11,11,9,8],0x1,0x0,1137⟩,
  ⟨[11,11,11,9,9],0x1,0x0,1138⟩,
  ⟨[11,11,11,10,7],0x1,0x0,1139⟩,
  ⟨[11,11,11,10,8],0x1,0x0,1140⟩,
  ⟨[11,11,11,10,9],0x1,0x0,1141⟩]
def gateData137 : Array RowGate := #[
  ⟨[11,11,11,10,10],0x1,0x0,1142⟩,
  ⟨[11,11,11,11,6],0x1,0x0,1143⟩,
  ⟨[11,11,11,11,7],0x1,0x0,1144⟩,
  ⟨[11,11,11,11,8],0x1,0x0,1145⟩,
  ⟨[11,11,11,11,9],0x1,0x0,1146⟩,
  ⟨[11,11,11,11,10],0x1,0x0,1147⟩,
  ⟨[12,9,9,9,8],0x1,0x0,1119⟩,
  ⟨[12,9,9,9,9],0x1,0x0,1120⟩,
  ⟨[12,10,9,9,8],0x1,0x0,1121⟩,
  ⟨[12,10,9,9,9],0x1,0x0,1122⟩,
  ⟨[12,10,10,9,8],0x1,0x0,1123⟩,
  ⟨[12,10,10,9,9],0x1,0x0,1124⟩,
  ⟨[12,10,10,10,7],0x1,0x0,1125⟩,
  ⟨[12,10,10,10,8],0x1,0x0,1126⟩,
  ⟨[12,10,10,10,9],0x1,0x0,1127⟩,
  ⟨[12,10,10,10,10],0x1,0x0,1128⟩]
def gateData138 : Array RowGate := #[
  ⟨[12,11,9,9,8],0x1,0x0,1129⟩,
  ⟨[12,11,9,9,9],0x1,0x0,1130⟩,
  ⟨[12,11,10,9,8],0x1,0x0,1131⟩,
  ⟨[12,11,10,9,9],0x1,0x0,1132⟩,
  ⟨[12,11,10,10,7],0x1,0x0,1133⟩,
  ⟨[12,11,10,10,8],0x1,0x0,1134⟩,
  ⟨[12,11,10,10,9],0x1,0x0,1135⟩,
  ⟨[12,11,10,10,10],0x1,0x0,1136⟩,
  ⟨[12,11,11,9,8],0x1,0x0,1137⟩,
  ⟨[12,11,11,9,9],0x1,0x0,1138⟩,
  ⟨[12,11,11,10,7],0x1,0x0,1139⟩,
  ⟨[12,11,11,10,8],0x1,0x0,1140⟩,
  ⟨[12,11,11,10,9],0x1,0x0,1141⟩,
  ⟨[12,11,11,11,6],0x1,0x0,1143⟩,
  ⟨[12,11,11,11,7],0x1,0x0,1144⟩,
  ⟨[12,11,11,11,8],0x1,0x0,1145⟩]
def gateData139 : Array RowGate := #[
  ⟨[12,12,9,9,8],0x1,0x0,1149⟩,
  ⟨[12,12,9,9,9],0x1,0x0,1150⟩,
  ⟨[12,12,10,9,8],0x1,0x0,1151⟩,
  ⟨[12,12,10,9,9],0x1,0x0,1152⟩,
  ⟨[12,12,10,10,7],0x1,0x0,1153⟩,
  ⟨[12,12,10,10,8],0x1,0x0,1154⟩,
  ⟨[12,12,10,10,9],0x1,0x0,1155⟩,
  ⟨[12,12,11,9,8],0x1,0x0,1157⟩,
  ⟨[12,12,11,9,9],0x1,0x0,1158⟩,
  ⟨[12,12,11,10,7],0x1,0x0,1159⟩,
  ⟨[12,12,11,10,8],0x1,0x0,1160⟩,
  ⟨[12,12,11,11,6],0x1,0x0,1163⟩,
  ⟨[12,12,11,11,7],0x1,0x0,1164⟩,
  ⟨[12,12,12,9,8],0x1,0x0,1169⟩,
  ⟨[12,12,12,10,7],0x1,0x0,1171⟩,
  ⟨[12,12,12,11,6],0x1,0x0,1175⟩]
def gateData140 : Array RowGate := #[
  ⟨[13,9,9,9,8],0x1,0x0,1119⟩,
  ⟨[13,9,9,9,9],0x1,0x0,1120⟩,
  ⟨[13,10,9,9,8],0x1,0x0,1121⟩,
  ⟨[13,10,9,9,9],0x1,0x0,1122⟩,
  ⟨[13,10,10,9,8],0x1,0x0,1123⟩,
  ⟨[13,10,10,9,9],0x1,0x0,1124⟩,
  ⟨[13,10,10,10,7],0x1,0x0,1125⟩,
  ⟨[13,10,10,10,8],0x1,0x0,1126⟩,
  ⟨[13,10,10,10,9],0x1,0x0,1127⟩,
  ⟨[13,11,9,9,8],0x1,0x0,1129⟩,
  ⟨[13,11,9,9,9],0x1,0x0,1130⟩,
  ⟨[13,11,10,9,8],0x1,0x0,1131⟩,
  ⟨[13,11,10,9,9],0x1,0x0,1132⟩,
  ⟨[13,11,10,10,7],0x1,0x0,1133⟩,
  ⟨[13,11,10,10,8],0x1,0x0,1134⟩,
  ⟨[13,11,11,9,8],0x1,0x0,1137⟩]
def gateData141 : Array RowGate := #[
  ⟨[13,11,11,10,7],0x1,0x0,1139⟩,
  ⟨[13,11,11,11,6],0x1,0x0,1143⟩,
  ⟨[13,12,9,9,8],0x1,0x0,1149⟩,
  ⟨[13,12,9,9,9],0x1,0x0,1150⟩,
  ⟨[13,12,10,9,8],0x1,0x0,1151⟩,
  ⟨[13,12,10,10,7],0x1,0x0,1153⟩,
  ⟨[13,13,9,9,8],0x1,0x0,1188⟩,
  ⟨[13,13,13,13,13],0x1,0x0,1254⟩,
  ⟨[14,9,9,9,8],0x1,0x0,1119⟩,
  ⟨[14,9,9,9,9],0x1,0x0,1120⟩,
  ⟨[14,10,9,9,8],0x1,0x0,1121⟩,
  ⟨[14,10,9,9,9],0x1,0x0,1122⟩,
  ⟨[14,10,10,9,8],0x1,0x0,1123⟩,
  ⟨[14,10,10,10,7],0x1,0x0,1125⟩,
  ⟨[14,11,9,9,8],0x1,0x0,1129⟩,
  ⟨[14,13,13,13,12],0x1,0x0,1253⟩]
def gateData142 : Array RowGate := #[
  ⟨[14,14,13,12,12],0x1,0x0,1312⟩,
  ⟨[14,14,13,13,11],0x1,0x0,1319⟩,
  ⟨[14,14,14,12,11],0x1,0x0,1337⟩,
  ⟨[14,14,14,13,10],0x1,0x0,1343⟩,
  ⟨[14,14,14,14,9],0x1,0x0,1348⟩,
  ⟨[15,9,9,9,8],0x1,0x0,1119⟩,
  ⟨[15,13,13,12,12],0x1,0x0,1245⟩,
  ⟨[15,13,13,13,11],0x1,0x0,1252⟩,
  ⟨[15,14,12,12,12],0x1,0x0,1293⟩,
  ⟨[15,14,13,12,11],0x1,0x0,1311⟩,
  ⟨[15,14,13,13,10],0x1,0x0,1318⟩,
  ⟨[15,14,14,11,11],0x1,0x0,1331⟩,
  ⟨[15,14,14,12,10],0x1,0x0,1336⟩,
  ⟨[15,14,14,13,9],0x1,0x0,1342⟩,
  ⟨[15,14,14,14,8],0x1,0x0,1347⟩,
  ⟨[15,15,12,12,11],0x1,0x0,1386⟩]
def gateData143 : Array RowGate := #[
  ⟨[15,15,13,11,11],0x1,0x0,1398⟩,
  ⟨[15,15,13,12,10],0x1,0x0,1403⟩,
  ⟨[15,15,13,13,9],0x1,0x0,1408⟩,
  ⟨[15,15,14,11,10],0x1,0x0,1419⟩,
  ⟨[15,15,14,12,9],0x1,0x0,1423⟩,
  ⟨[15,15,14,13,8],0x1,0x0,1427⟩,
  ⟨[15,15,14,14,7],0x1,0x0,1430⟩,
  ⟨[15,15,15,10,10],0x1,0x0,1436⟩,
  ⟨[15,15,15,11,9],0x1,0x0,1440⟩,
  ⟨[15,15,15,12,8],0x1,0x0,1443⟩,
  ⟨[15,15,15,13,7],0x1,0x0,1446⟩,
  ⟨[15,15,15,14,6],0x1,0x0,1448⟩,
  ⟨[15,15,15,15,5],0x1,0x0,1449⟩,
  ⟨[16,13,12,12,12],0x1,0x0,1226⟩,
  ⟨[16,13,13,12,11],0x1,0x0,1244⟩,
  ⟨[16,13,13,13,10],0x1,0x0,1251⟩]
def gateData144 : Array RowGate := #[
  ⟨[16,14,12,12,11],0x1,0x0,1292⟩,
  ⟨[16,14,13,11,11],0x1,0x0,1305⟩,
  ⟨[16,14,13,12,10],0x1,0x0,1310⟩,
  ⟨[16,14,13,13,9],0x1,0x0,1317⟩,
  ⟨[16,14,14,11,10],0x1,0x0,1330⟩,
  ⟨[16,14,14,12,9],0x1,0x0,1335⟩,
  ⟨[16,14,14,13,8],0x1,0x0,1341⟩,
  ⟨[16,14,14,14,7],0x1,0x0,1346⟩,
  ⟨[16,15,12,11,11],0x1,0x0,1380⟩,
  ⟨[16,15,12,12,10],0x1,0x0,1385⟩,
  ⟨[16,15,13,11,10],0x1,0x0,1397⟩,
  ⟨[16,15,13,12,9],0x1,0x0,1402⟩,
  ⟨[16,15,13,13,8],0x1,0x0,1407⟩,
  ⟨[16,15,14,10,10],0x1,0x0,1414⟩,
  ⟨[16,15,14,11,9],0x1,0x0,1418⟩,
  ⟨[16,15,14,12,8],0x1,0x0,1422⟩]
def gateData145 : Array RowGate := #[
  ⟨[16,15,14,13,7],0x1,0x0,1426⟩,
  ⟨[16,15,14,14,6],0x1,0x0,1429⟩,
  ⟨[16,15,15,10,9],0x1,0x0,1435⟩,
  ⟨[16,15,15,11,8],0x1,0x0,1439⟩,
  ⟨[16,15,15,12,7],0x1,0x0,1442⟩,
  ⟨[16,15,15,13,6],0x1,0x0,1445⟩,
  ⟨[16,15,15,14,5],0x1,0x0,1447⟩,
  ⟨[16,16,11,11,11],0x1,0x0,1469⟩,
  ⟨[16,16,12,11,10],0x1,0x0,1480⟩,
  ⟨[16,16,12,12,9],0x1,0x0,1484⟩,
  ⟨[16,16,13,10,10],0x1,0x0,1490⟩,
  ⟨[16,16,13,11,9],0x1,0x0,1494⟩,
  ⟨[16,16,13,12,8],0x1,0x0,1497⟩,
  ⟨[16,16,13,13,7],0x1,0x0,1500⟩,
  ⟨[16,16,14,10,9],0x1,0x0,1505⟩,
  ⟨[16,16,14,11,8],0x1,0x0,1508⟩]
def gateData146 : Array RowGate := #[
  ⟨[16,16,14,12,7],0x1,0x0,1510⟩,
  ⟨[16,16,14,13,6],0x1,0x0,1512⟩,
  ⟨[16,16,14,14,5],0x1,0x0,1513⟩,
  ⟨[16,16,15,9,9],0x1,0x0,1515⟩,
  ⟨[16,16,15,10,8],0x1,0x0,1517⟩,
  ⟨[16,16,15,11,7],0x1,0x0,1519⟩,
  ⟨[16,16,15,12,6],0x1,0x0,1520⟩,
  ⟨[16,16,15,13,5],0x1,0x0,1521⟩,
  ⟨[16,16,16,9,8],0x1,0x0,1522⟩,
  ⟨[16,16,16,10,7],0x1,0x0,1523⟩,
  ⟨[16,16,16,11,6],0x1,0x0,1524⟩,
  ⟨[17,12,12,12,12],0x1,0x0,1187⟩,
  ⟨[17,13,12,12,11],0x1,0x0,1225⟩,
  ⟨[17,13,13,11,11],0x1,0x0,1238⟩,
  ⟨[17,13,13,12,10],0x1,0x0,1243⟩,
  ⟨[17,13,13,13,9],0x1,0x0,1250⟩]
def gateData147 : Array RowGate := #[
  ⟨[17,14,12,11,11],0x1,0x0,1286⟩,
  ⟨[17,14,12,12,10],0x1,0x0,1291⟩,
  ⟨[17,14,13,11,10],0x1,0x0,1304⟩,
  ⟨[17,14,13,12,9],0x1,0x0,1309⟩,
  ⟨[17,14,13,13,8],0x1,0x0,1316⟩,
  ⟨[17,14,14,10,10],0x1,0x0,1325⟩,
  ⟨[17,14,14,11,9],0x1,0x0,1329⟩,
  ⟨[17,14,14,12,8],0x1,0x0,1334⟩,
  ⟨[17,14,14,13,7],0x1,0x0,1340⟩,
  ⟨[17,14,14,14,6],0x1,0x0,1345⟩,
  ⟨[17,15,11,11,11],0x1,0x0,1368⟩,
  ⟨[17,15,12,11,10],0x1,0x0,1379⟩,
  ⟨[17,15,12,12,9],0x1,0x0,1384⟩,
  ⟨[17,15,13,10,10],0x1,0x0,1392⟩,
  ⟨[17,15,13,11,9],0x1,0x0,1396⟩,
  ⟨[17,15,13,12,8],0x1,0x0,1401⟩]
def gateData148 : Array RowGate := #[
  ⟨[17,15,13,13,7],0x1,0x0,1406⟩,
  ⟨[17,15,14,10,9],0x1,0x0,1413⟩,
  ⟨[17,15,14,11,8],0x1,0x0,1417⟩,
  ⟨[17,15,14,12,7],0x1,0x0,1421⟩,
  ⟨[17,15,14,13,6],0x1,0x0,1425⟩,
  ⟨[17,15,14,14,5],0x1,0x0,1428⟩,
  ⟨[17,15,15,9,9],0x1,0x0,1432⟩,
  ⟨[17,15,15,10,8],0x1,0x0,1434⟩,
  ⟨[17,15,15,11,7],0x1,0x0,1438⟩,
  ⟨[17,15,15,12,6],0x1,0x0,1441⟩,
  ⟨[17,15,15,13,5],0x1,0x0,1444⟩,
  ⟨[17,16,11,11,10],0x1,0x0,1468⟩,
  ⟨[17,16,12,10,10],0x1,0x0,1475⟩,
  ⟨[17,16,12,11,9],0x1,0x0,1479⟩,
  ⟨[17,16,12,12,8],0x1,0x0,1483⟩,
  ⟨[17,16,13,10,9],0x1,0x0,1489⟩]
def gateData149 : Array RowGate := #[
  ⟨[17,16,13,11,8],0x1,0x0,1493⟩,
  ⟨[17,16,13,12,7],0x1,0x0,1496⟩,
  ⟨[17,16,13,13,6],0x1,0x0,1499⟩,
  ⟨[17,16,14,9,9],0x1,0x0,1502⟩,
  ⟨[17,16,14,10,8],0x1,0x0,1504⟩,
  ⟨[17,16,14,11,7],0x1,0x0,1507⟩,
  ⟨[17,16,14,12,6],0x1,0x0,1509⟩,
  ⟨[17,16,14,13,5],0x1,0x0,1511⟩,
  ⟨[17,16,15,9,8],0x1,0x0,1514⟩,
  ⟨[17,16,15,10,7],0x1,0x0,1516⟩,
  ⟨[17,16,15,11,6],0x1,0x0,1518⟩,
  ⟨[17,17,11,10,10],0x1,0x0,1538⟩,
  ⟨[17,17,11,11,9],0x1,0x0,1542⟩,
  ⟨[17,17,12,10,9],0x1,0x0,1547⟩,
  ⟨[17,17,12,11,8],0x1,0x0,1550⟩,
  ⟨[17,17,12,12,7],0x1,0x0,1552⟩]
def gateData150 : Array RowGate := #[
  ⟨[17,17,13,9,9],0x1,0x0,1554⟩,
  ⟨[17,17,13,10,8],0x1,0x0,1556⟩,
  ⟨[17,17,13,11,7],0x1,0x0,1558⟩,
  ⟨[17,17,13,12,6],0x1,0x0,1559⟩,
  ⟨[17,17,13,13,5],0x1,0x0,1560⟩,
  ⟨[17,17,14,9,8],0x1,0x0,1561⟩,
  ⟨[17,17,14,10,7],0x1,0x0,1562⟩,
  ⟨[17,17,14,11,6],0x1,0x0,1563⟩,
  ⟨[18,12,12,12,11],0x1,0x0,1186⟩,
  ⟨[18,13,12,11,11],0x1,0x0,1219⟩,
  ⟨[18,13,12,12,10],0x1,0x0,1224⟩,
  ⟨[18,13,13,11,10],0x1,0x0,1237⟩,
  ⟨[18,13,13,12,9],0x1,0x0,1242⟩,
  ⟨[18,13,13,13,8],0x1,0x0,1249⟩,
  ⟨[18,14,11,11,11],0x1,0x0,1274⟩,
  ⟨[18,14,12,11,10],0x1,0x0,1285⟩]
def gateData151 : Array RowGate := #[
  ⟨[18,14,12,12,9],0x1,0x0,1290⟩,
  ⟨[18,14,13,10,10],0x1,0x0,1299⟩,
  ⟨[18,14,13,11,9],0x1,0x0,1303⟩,
  ⟨[18,14,13,12,8],0x1,0x0,1308⟩,
  ⟨[18,14,13,13,7],0x1,0x0,1315⟩,
  ⟨[18,14,14,10,9],0x1,0x0,1324⟩,
  ⟨[18,14,14,11,8],0x1,0x0,1328⟩,
  ⟨[18,14,14,12,7],0x1,0x0,1333⟩,
  ⟨[18,14,14,13,6],0x1,0x0,1339⟩,
  ⟨[18,14,14,14,5],0x1,0x0,1344⟩,
  ⟨[18,15,11,11,10],0x1,0x0,1367⟩,
  ⟨[18,15,12,10,10],0x1,0x0,1374⟩,
  ⟨[18,15,12,11,9],0x1,0x0,1378⟩,
  ⟨[18,15,12,12,8],0x1,0x0,1383⟩,
  ⟨[18,15,13,10,9],0x1,0x0,1391⟩,
  ⟨[18,15,13,11,8],0x1,0x0,1395⟩]
def gateData152 : Array RowGate := #[
  ⟨[18,15,13,12,7],0x1,0x0,1400⟩,
  ⟨[18,15,13,13,6],0x1,0x0,1405⟩,
  ⟨[18,15,14,9,9],0x1,0x0,1410⟩,
  ⟨[18,15,14,10,8],0x1,0x0,1412⟩,
  ⟨[18,15,14,11,7],0x1,0x0,1416⟩,
  ⟨[18,15,14,12,6],0x1,0x0,1420⟩,
  ⟨[18,15,14,13,5],0x1,0x0,1424⟩,
  ⟨[18,15,15,9,8],0x1,0x0,1431⟩,
  ⟨[18,15,15,10,7],0x1,0x0,1433⟩,
  ⟨[18,15,15,11,6],0x1,0x0,1437⟩,
  ⟨[18,16,11,10,10],0x1,0x0,1463⟩,
  ⟨[18,16,11,11,9],0x1,0x0,1467⟩,
  ⟨[18,16,12,10,9],0x1,0x0,1474⟩,
  ⟨[18,16,12,11,8],0x1,0x0,1478⟩,
  ⟨[18,16,12,12,7],0x1,0x0,1482⟩,
  ⟨[18,16,13,9,9],0x1,0x0,1486⟩]
def gateData153 : Array RowGate := #[
  ⟨[18,16,13,10,8],0x1,0x0,1488⟩,
  ⟨[18,16,13,11,7],0x1,0x0,1492⟩,
  ⟨[18,16,13,12,6],0x1,0x0,1495⟩,
  ⟨[18,16,13,13,5],0x1,0x0,1498⟩,
  ⟨[18,16,14,9,8],0x1,0x0,1501⟩,
  ⟨[18,16,14,10,7],0x1,0x0,1503⟩,
  ⟨[18,16,14,11,6],0x1,0x0,1506⟩,
  ⟨[18,17,10,10,10],0x1,0x0,1532⟩,
  ⟨[18,17,11,10,9],0x1,0x0,1537⟩,
  ⟨[18,17,11,11,8],0x1,0x0,1541⟩,
  ⟨[18,17,12,9,9],0x1,0x0,1544⟩,
  ⟨[18,17,12,10,8],0x1,0x0,1546⟩,
  ⟨[18,17,12,11,7],0x1,0x0,1549⟩,
  ⟨[18,17,12,12,6],0x1,0x0,1551⟩,
  ⟨[18,17,13,9,8],0x1,0x0,1553⟩,
  ⟨[18,17,13,10,7],0x1,0x0,1555⟩]
def gateData154 : Array RowGate := #[
  ⟨[18,17,13,11,6],0x1,0x0,1557⟩,
  ⟨[18,18,10,10,9],0x1,0x0,1573⟩,
  ⟨[18,18,11,9,9],0x1,0x0,1575⟩,
  ⟨[18,18,11,10,8],0x1,0x0,1577⟩,
  ⟨[18,18,11,11,7],0x1,0x0,1579⟩,
  ⟨[18,18,12,9,8],0x1,0x0,1580⟩,
  ⟨[18,18,12,10,7],0x1,0x0,1581⟩,
  ⟨[18,18,12,11,6],0x1,0x0,1582⟩,
  ⟨[19,12,12,11,11],0x1,0x0,1180⟩,
  ⟨[19,12,12,12,10],0x1,0x0,1185⟩,
  ⟨[19,13,11,11,11],0x1,0x0,1207⟩,
  ⟨[19,13,12,11,10],0x1,0x0,1218⟩,
  ⟨[19,13,12,12,9],0x1,0x0,1223⟩,
  ⟨[19,13,13,10,10],0x1,0x0,1232⟩,
  ⟨[19,13,13,11,9],0x1,0x0,1236⟩,
  ⟨[19,13,13,12,8],0x1,0x0,1241⟩]
def gateData155 : Array RowGate := #[
  ⟨[19,13,13,13,7],0x1,0x0,1248⟩,
  ⟨[19,14,11,11,10],0x1,0x0,1273⟩,
  ⟨[19,14,12,10,10],0x1,0x0,1280⟩,
  ⟨[19,14,12,11,9],0x1,0x0,1284⟩,
  ⟨[19,14,12,12,8],0x1,0x0,1289⟩,
  ⟨[19,14,13,10,9],0x1,0x0,1298⟩,
  ⟨[19,14,13,11,8],0x1,0x0,1302⟩,
  ⟨[19,14,13,12,7],0x1,0x0,1307⟩,
  ⟨[19,14,13,13,6],0x1,0x0,1314⟩,
  ⟨[19,14,14,9,9],0x1,0x0,1321⟩,
  ⟨[19,14,14,10,8],0x1,0x0,1323⟩,
  ⟨[19,14,14,11,7],0x1,0x0,1327⟩,
  ⟨[19,14,14,12,6],0x1,0x0,1332⟩,
  ⟨[19,14,14,13,5],0x1,0x0,1338⟩,
  ⟨[19,15,11,10,10],0x1,0x0,1362⟩,
  ⟨[19,15,11,11,9],0x1,0x0,1366⟩]
def gateData156 : Array RowGate := #[
  ⟨[19,15,12,10,9],0x1,0x0,1373⟩,
  ⟨[19,15,12,11,8],0x1,0x0,1377⟩,
  ⟨[19,15,12,12,7],0x1,0x0,1382⟩,
  ⟨[19,15,13,9,9],0x1,0x0,1388⟩,
  ⟨[19,15,13,10,8],0x1,0x0,1390⟩,
  ⟨[19,15,13,11,7],0x1,0x0,1394⟩,
  ⟨[19,15,13,12,6],0x1,0x0,1399⟩,
  ⟨[19,15,13,13,5],0x1,0x0,1404⟩,
  ⟨[19,15,14,9,8],0x1,0x0,1409⟩,
  ⟨[19,15,14,10,7],0x1,0x0,1411⟩,
  ⟨[19,15,14,11,6],0x1,0x0,1415⟩,
  ⟨[19,16,10,10,10],0x1,0x0,1457⟩,
  ⟨[19,16,11,10,9],0x1,0x0,1462⟩,
  ⟨[19,16,11,11,8],0x1,0x0,1466⟩,
  ⟨[19,16,12,9,9],0x1,0x0,1471⟩,
  ⟨[19,16,12,10,8],0x1,0x0,1473⟩]
def gateData157 : Array RowGate := #[
  ⟨[19,16,12,11,7],0x1,0x0,1477⟩,
  ⟨[19,16,12,12,6],0x1,0x0,1481⟩,
  ⟨[19,16,13,9,8],0x1,0x0,1485⟩,
  ⟨[19,16,13,10,7],0x1,0x0,1487⟩,
  ⟨[19,16,13,11,6],0x1,0x0,1491⟩,
  ⟨[19,17,10,10,9],0x1,0x0,1531⟩,
  ⟨[19,17,11,9,9],0x1,0x0,1534⟩,
  ⟨[19,17,11,10,8],0x1,0x0,1536⟩,
  ⟨[19,17,11,11,7],0x1,0x0,1540⟩,
  ⟨[19,17,12,9,8],0x1,0x0,1543⟩,
  ⟨[19,17,12,10,7],0x1,0x0,1545⟩,
  ⟨[19,17,12,11,6],0x1,0x0,1548⟩,
  ⟨[19,18,10,9,9],0x1,0x0,1570⟩,
  ⟨[19,18,10,10,8],0x1,0x0,1572⟩,
  ⟨[19,18,11,9,8],0x1,0x0,1574⟩,
  ⟨[19,18,11,10,7],0x1,0x0,1576⟩]
def gateData158 : Array RowGate := #[
  ⟨[19,18,11,11,6],0x1,0x0,1578⟩,
  ⟨[19,19,9,9,9],0x1,0x0,1592⟩,
  ⟨[19,19,10,9,8],0x1,0x0,1593⟩,
  ⟨[19,19,10,10,7],0x1,0x0,1594⟩,
  ⟨[20,12,11,11,11],0x1,0x0,1168⟩,
  ⟨[20,12,12,11,10],0x1,0x0,1179⟩,
  ⟨[20,12,12,12,9],0x1,0x0,1184⟩,
  ⟨[20,13,11,11,10],0x1,0x0,1206⟩,
  ⟨[20,13,12,10,10],0x1,0x0,1213⟩,
  ⟨[20,13,12,11,9],0x1,0x0,1217⟩,
  ⟨[20,13,12,12,8],0x1,0x0,1222⟩,
  ⟨[20,13,13,10,9],0x1,0x0,1231⟩,
  ⟨[20,13,13,11,8],0x1,0x0,1235⟩,
  ⟨[20,13,13,12,7],0x1,0x0,1240⟩,
  ⟨[20,13,13,13,6],0x1,0x0,1247⟩,
  ⟨[20,14,11,10,10],0x1,0x0,1268⟩]
def gateData159 : Array RowGate := #[
  ⟨[20,14,11,11,9],0x1,0x0,1272⟩,
  ⟨[20,14,12,10,9],0x1,0x0,1279⟩,
  ⟨[20,14,12,11,8],0x1,0x0,1283⟩,
  ⟨[20,14,12,12,7],0x1,0x0,1288⟩,
  ⟨[20,14,13,9,9],0x1,0x0,1295⟩,
  ⟨[20,14,13,10,8],0x1,0x0,1297⟩,
  ⟨[20,14,13,11,7],0x1,0x0,1301⟩,
  ⟨[20,14,13,12,6],0x1,0x0,1306⟩,
  ⟨[20,14,13,13,5],0x1,0x0,1313⟩,
  ⟨[20,14,14,9,8],0x1,0x0,1320⟩,
  ⟨[20,14,14,10,7],0x1,0x0,1322⟩,
  ⟨[20,14,14,11,6],0x1,0x0,1326⟩,
  ⟨[20,15,10,10,10],0x1,0x0,1356⟩,
  ⟨[20,15,11,10,9],0x1,0x0,1361⟩,
  ⟨[20,15,11,11,8],0x1,0x0,1365⟩,
  ⟨[20,15,12,9,9],0x1,0x0,1370⟩]
def gateData160 : Array RowGate := #[
  ⟨[20,15,12,10,8],0x1,0x0,1372⟩,
  ⟨[20,15,12,11,7],0x1,0x0,1376⟩,
  ⟨[20,15,12,12,6],0x1,0x0,1381⟩,
  ⟨[20,15,13,9,8],0x1,0x0,1387⟩,
  ⟨[20,15,13,10,7],0x1,0x0,1389⟩,
  ⟨[20,15,13,11,6],0x1,0x0,1393⟩,
  ⟨[20,16,10,10,9],0x1,0x0,1456⟩,
  ⟨[20,16,11,9,9],0x1,0x0,1459⟩,
  ⟨[20,16,11,10,8],0x1,0x0,1461⟩,
  ⟨[20,16,11,11,7],0x1,0x0,1465⟩,
  ⟨[20,16,12,9,8],0x1,0x0,1470⟩,
  ⟨[20,16,12,10,7],0x1,0x0,1472⟩,
  ⟨[20,16,12,11,6],0x1,0x0,1476⟩,
  ⟨[20,17,10,9,9],0x1,0x0,1528⟩,
  ⟨[20,17,10,10,8],0x1,0x0,1530⟩,
  ⟨[20,17,11,9,8],0x1,0x0,1533⟩]
def gateData161 : Array RowGate := #[
  ⟨[20,17,11,10,7],0x1,0x0,1535⟩,
  ⟨[20,17,11,11,6],0x1,0x0,1539⟩,
  ⟨[20,18,9,9,9],0x1,0x0,1568⟩,
  ⟨[20,18,10,9,8],0x1,0x0,1569⟩,
  ⟨[20,18,10,10,7],0x1,0x0,1571⟩,
  ⟨[20,19,9,9,8],0x1,0x0,1591⟩,
  ⟨[21,11,11,11,11],0x1,0x0,1148⟩,
  ⟨[21,12,11,11,10],0x1,0x0,1167⟩,
  ⟨[21,12,12,10,10],0x1,0x0,1174⟩,
  ⟨[21,12,12,11,9],0x1,0x0,1178⟩,
  ⟨[21,12,12,12,8],0x1,0x0,1183⟩,
  ⟨[21,13,11,10,10],0x1,0x0,1201⟩,
  ⟨[21,13,11,11,9],0x1,0x0,1205⟩,
  ⟨[21,13,12,10,9],0x1,0x0,1212⟩,
  ⟨[21,13,12,11,8],0x1,0x0,1216⟩,
  ⟨[21,13,12,12,7],0x1,0x0,1221⟩]
def gateData162 : Array RowGate := #[
  ⟨[21,13,13,9,9],0x1,0x0,1228⟩,
  ⟨[21,13,13,10,8],0x1,0x0,1230⟩,
  ⟨[21,13,13,11,7],0x1,0x0,1234⟩,
  ⟨[21,13,13,12,6],0x1,0x0,1239⟩,
  ⟨[21,13,13,13,5],0x1,0x0,1246⟩,
  ⟨[21,14,10,10,10],0x1,0x0,1262⟩,
  ⟨[21,14,11,10,9],0x1,0x0,1267⟩,
  ⟨[21,14,11,11,8],0x1,0x0,1271⟩,
  ⟨[21,14,12,9,9],0x1,0x0,1276⟩,
  ⟨[21,14,12,10,8],0x1,0x0,1278⟩,
  ⟨[21,14,12,11,7],0x1,0x0,1282⟩,
  ⟨[21,14,12,12,6],0x1,0x0,1287⟩,
  ⟨[21,14,13,9,8],0x1,0x0,1294⟩,
  ⟨[21,14,13,10,7],0x1,0x0,1296⟩,
  ⟨[21,14,13,11,6],0x1,0x0,1300⟩,
  ⟨[21,15,10,10,9],0x1,0x0,1355⟩]
def gateData163 : Array RowGate := #[
  ⟨[21,15,11,9,9],0x1,0x0,1358⟩,
  ⟨[21,15,11,10,8],0x1,0x0,1360⟩,
  ⟨[21,15,11,11,7],0x1,0x0,1364⟩,
  ⟨[21,15,12,9,8],0x1,0x0,1369⟩,
  ⟨[21,15,12,10,7],0x1,0x0,1371⟩,
  ⟨[21,15,12,11,6],0x1,0x0,1375⟩,
  ⟨[21,16,10,9,9],0x1,0x0,1453⟩,
  ⟨[21,16,10,10,8],0x1,0x0,1455⟩,
  ⟨[21,16,11,9,8],0x1,0x0,1458⟩,
  ⟨[21,16,11,10,7],0x1,0x0,1460⟩,
  ⟨[21,16,11,11,6],0x1,0x0,1464⟩,
  ⟨[21,17,9,9,9],0x1,0x0,1526⟩,
  ⟨[21,17,10,9,8],0x1,0x0,1527⟩,
  ⟨[21,17,10,10,7],0x1,0x0,1529⟩,
  ⟨[21,18,9,9,8],0x1,0x0,1567⟩,
  ⟨[22,11,11,11,10],0x1,0x0,1147⟩]
def gateData164 : Array RowGate := #[
  ⟨[22,12,11,10,10],0x1,0x0,1162⟩,
  ⟨[22,12,11,11,9],0x1,0x0,1166⟩,
  ⟨[22,12,12,10,9],0x1,0x0,1173⟩,
  ⟨[22,12,12,11,8],0x1,0x0,1177⟩,
  ⟨[22,12,12,12,7],0x1,0x0,1182⟩,
  ⟨[22,13,10,10,10],0x1,0x0,1195⟩,
  ⟨[22,13,11,10,9],0x1,0x0,1200⟩,
  ⟨[22,13,11,11,8],0x1,0x0,1204⟩,
  ⟨[22,13,12,9,9],0x1,0x0,1209⟩,
  ⟨[22,13,12,10,8],0x1,0x0,1211⟩,
  ⟨[22,13,12,11,7],0x1,0x0,1215⟩,
  ⟨[22,13,12,12,6],0x1,0x0,1220⟩,
  ⟨[22,13,13,9,8],0x1,0x0,1227⟩,
  ⟨[22,13,13,10,7],0x1,0x0,1229⟩,
  ⟨[22,13,13,11,6],0x1,0x0,1233⟩,
  ⟨[22,14,10,10,9],0x1,0x0,1261⟩]
def gateData165 : Array RowGate := #[
  ⟨[22,14,11,9,9],0x1,0x0,1264⟩,
  ⟨[22,14,11,10,8],0x1,0x0,1266⟩,
  ⟨[22,14,11,11,7],0x1,0x0,1270⟩,
  ⟨[22,14,12,9,8],0x1,0x0,1275⟩,
  ⟨[22,14,12,10,7],0x1,0x0,1277⟩,
  ⟨[22,14,12,11,6],0x1,0x0,1281⟩,
  ⟨[22,15,10,9,9],0x1,0x0,1352⟩,
  ⟨[22,15,10,10,8],0x1,0x0,1354⟩,
  ⟨[22,15,11,9,8],0x1,0x0,1357⟩,
  ⟨[22,15,11,10,7],0x1,0x0,1359⟩,
  ⟨[22,15,11,11,6],0x1,0x0,1363⟩,
  ⟨[22,16,9,9,9],0x1,0x0,1451⟩,
  ⟨[22,16,10,9,8],0x1,0x0,1452⟩,
  ⟨[22,16,10,10,7],0x1,0x0,1454⟩,
  ⟨[22,17,9,9,8],0x1,0x0,1525⟩,
  ⟨[23,11,11,10,10],0x1,0x0,1142⟩]
def gateData166 : Array RowGate := #[
  ⟨[23,11,11,11,9],0x1,0x0,1146⟩,
  ⟨[23,12,10,10,10],0x1,0x0,1156⟩,
  ⟨[23,12,11,10,9],0x1,0x0,1161⟩,
  ⟨[23,12,11,11,8],0x1,0x0,1165⟩,
  ⟨[23,12,12,9,9],0x1,0x0,1170⟩,
  ⟨[23,12,12,10,8],0x1,0x0,1172⟩,
  ⟨[23,12,12,11,7],0x1,0x0,1176⟩,
  ⟨[23,12,12,12,6],0x1,0x0,1181⟩,
  ⟨[23,13,10,10,9],0x1,0x0,1194⟩,
  ⟨[23,13,11,9,9],0x1,0x0,1197⟩,
  ⟨[23,13,11,10,8],0x1,0x0,1199⟩,
  ⟨[23,13,11,11,7],0x1,0x0,1203⟩,
  ⟨[23,13,12,9,8],0x1,0x0,1208⟩,
  ⟨[23,13,12,10,7],0x1,0x0,1210⟩,
  ⟨[23,13,12,11,6],0x1,0x0,1214⟩,
  ⟨[23,14,10,9,9],0x1,0x0,1258⟩]
def gateData167 : Array RowGate := #[
  ⟨[23,14,10,10,8],0x1,0x0,1260⟩,
  ⟨[23,14,11,9,8],0x1,0x0,1263⟩,
  ⟨[23,14,11,10,7],0x1,0x0,1265⟩,
  ⟨[23,14,11,11,6],0x1,0x0,1269⟩,
  ⟨[23,15,9,9,9],0x1,0x0,1350⟩,
  ⟨[23,15,10,9,8],0x1,0x0,1351⟩,
  ⟨[23,15,10,10,7],0x1,0x0,1353⟩,
  ⟨[23,16,9,9,8],0x1,0x0,1450⟩,
  ⟨[24,11,10,10,10],0x1,0x0,1136⟩,
  ⟨[24,11,11,10,9],0x1,0x0,1141⟩,
  ⟨[24,11,11,11,8],0x1,0x0,1145⟩,
  ⟨[24,12,10,10,9],0x1,0x0,1155⟩,
  ⟨[24,12,11,9,9],0x1,0x0,1158⟩,
  ⟨[24,12,11,10,8],0x1,0x0,1160⟩,
  ⟨[24,12,11,11,7],0x1,0x0,1164⟩,
  ⟨[24,12,12,9,8],0x1,0x0,1169⟩]
def gateData168 : Array RowGate := #[
  ⟨[24,12,12,10,7],0x1,0x0,1171⟩,
  ⟨[24,12,12,11,6],0x1,0x0,1175⟩,
  ⟨[24,13,10,9,9],0x1,0x0,1191⟩,
  ⟨[24,13,10,10,8],0x1,0x0,1193⟩,
  ⟨[24,13,11,9,8],0x1,0x0,1196⟩,
  ⟨[24,13,11,10,7],0x1,0x0,1198⟩,
  ⟨[24,13,11,11,6],0x1,0x0,1202⟩,
  ⟨[24,14,9,9,9],0x1,0x0,1256⟩,
  ⟨[24,14,10,9,8],0x1,0x0,1257⟩,
  ⟨[24,14,10,10,7],0x1,0x0,1259⟩,
  ⟨[24,15,9,9,8],0x1,0x0,1349⟩,
  ⟨[25,10,10,10,10],0x1,0x0,1128⟩,
  ⟨[25,11,10,10,9],0x1,0x0,1135⟩,
  ⟨[25,11,11,9,9],0x1,0x0,1138⟩,
  ⟨[25,11,11,10,8],0x1,0x0,1140⟩,
  ⟨[25,11,11,11,7],0x1,0x0,1144⟩]
def gateData169 : Array RowGate := #[
  ⟨[25,12,10,9,9],0x1,0x0,1152⟩,
  ⟨[25,12,10,10,8],0x1,0x0,1154⟩,
  ⟨[25,12,11,9,8],0x1,0x0,1157⟩,
  ⟨[25,12,11,10,7],0x1,0x0,1159⟩,
  ⟨[25,12,11,11,6],0x1,0x0,1163⟩,
  ⟨[25,13,9,9,9],0x1,0x0,1189⟩,
  ⟨[25,13,10,9,8],0x1,0x0,1190⟩,
  ⟨[25,13,10,10,7],0x1,0x0,1192⟩,
  ⟨[25,14,9,9,8],0x1,0x0,1255⟩,
  ⟨[26,10,10,10,9],0x1,0x0,1127⟩,
  ⟨[26,11,10,9,9],0x1,0x0,1132⟩,
  ⟨[26,11,10,10,8],0x1,0x0,1134⟩,
  ⟨[26,11,11,9,8],0x1,0x0,1137⟩,
  ⟨[26,11,11,10,7],0x1,0x0,1139⟩,
  ⟨[26,11,11,11,6],0x1,0x0,1143⟩,
  ⟨[26,12,9,9,9],0x1,0x0,1150⟩]
def gateData170 : Array RowGate := #[
  ⟨[26,12,10,9,8],0x1,0x0,1151⟩,
  ⟨[26,12,10,10,7],0x1,0x0,1153⟩,
  ⟨[26,13,9,9,8],0x1,0x0,1188⟩,
  ⟨[27,10,10,9,9],0x1,0x0,1124⟩,
  ⟨[27,10,10,10,8],0x1,0x0,1126⟩,
  ⟨[27,11,9,9,9],0x1,0x0,1130⟩,
  ⟨[27,11,10,9,8],0x1,0x0,1131⟩,
  ⟨[27,11,10,10,7],0x1,0x0,1133⟩,
  ⟨[27,12,9,9,8],0x1,0x0,1149⟩,
  ⟨[28,10,9,9,9],0x1,0x0,1122⟩,
  ⟨[28,10,10,9,8],0x1,0x0,1123⟩,
  ⟨[28,10,10,10,7],0x1,0x0,1125⟩,
  ⟨[28,11,9,9,8],0x1,0x0,1129⟩,
  ⟨[29,9,9,9,9],0x1,0x0,1120⟩,
  ⟨[29,10,9,9,8],0x1,0x0,1121⟩,
  ⟨[30,9,9,9,8],0x1,0x0,1119⟩]
def gateData171 : Array RowGate := #[
  ⟨[9,9,9,9,9,8],0x1,0x0,2157⟩,
  ⟨[9,9,9,9,9,9],0x1,0x0,2158⟩,
  ⟨[10,9,9,9,9,8],0x1,0x0,2157⟩,
  ⟨[10,9,9,9,9,9],0x1,0x0,2158⟩,
  ⟨[10,10,9,9,9,8],0x1,0x0,2159⟩,
  ⟨[11,11,11,11,11,10],0x1,0x0,2197⟩,
  ⟨[12,11,11,11,10,10],0x1,0x0,2192⟩,
  ⟨[12,11,11,11,11,9],0x1,0x0,2196⟩,
  ⟨[12,12,11,10,10,10],0x1,0x0,2215⟩,
  ⟨[12,12,11,11,10,9],0x1,0x0,2220⟩,
  ⟨[12,12,11,11,11,8],0x1,0x0,2223⟩,
  ⟨[12,12,12,10,10,9],0x1,0x0,2230⟩,
  ⟨[12,12,12,11,9,9],0x1,0x0,2232⟩,
  ⟨[12,12,12,11,10,8],0x1,0x0,2234⟩,
  ⟨[12,12,12,11,11,7],0x1,0x0,2236⟩,
  ⟨[12,12,12,12,9,8],0x1,0x0,2237⟩]
def gateData172 : Array RowGate := #[
  ⟨[12,12,12,12,10,7],0x1,0x0,2238⟩,
  ⟨[12,12,12,12,11,6],0x1,0x0,2239⟩,
  ⟨[13,11,11,10,10,10],0x1,0x0,2186⟩,
  ⟨[13,11,11,11,10,9],0x1,0x0,2191⟩,
  ⟨[13,11,11,11,11,8],0x1,0x0,2195⟩,
  ⟨[13,12,10,10,10,10],0x1,0x0,2207⟩,
  ⟨[13,12,11,10,10,9],0x1,0x0,2214⟩,
  ⟨[13,12,11,11,9,9],0x1,0x0,2217⟩,
  ⟨[13,12,11,11,10,8],0x1,0x0,2219⟩,
  ⟨[13,12,11,11,11,7],0x1,0x0,2222⟩,
  ⟨[13,12,12,10,9,9],0x1,0x0,2227⟩,
  ⟨[13,12,12,10,10,8],0x1,0x0,2229⟩,
  ⟨[13,12,12,11,9,8],0x1,0x0,2231⟩,
  ⟨[13,12,12,11,10,7],0x1,0x0,2233⟩,
  ⟨[13,12,12,11,11,6],0x1,0x0,2235⟩,
  ⟨[13,13,10,10,10,9],0x1,0x0,2248⟩]
def gateData173 : Array RowGate := #[
  ⟨[13,13,11,10,9,9],0x1,0x0,2252⟩,
  ⟨[13,13,11,10,10,8],0x1,0x0,2254⟩,
  ⟨[13,13,11,11,9,8],0x1,0x0,2255⟩,
  ⟨[13,13,11,11,10,7],0x1,0x0,2256⟩,
  ⟨[13,13,11,11,11,6],0x1,0x0,2257⟩,
  ⟨[13,13,12,9,9,9],0x1,0x0,2259⟩,
  ⟨[13,13,12,10,9,8],0x1,0x0,2260⟩,
  ⟨[13,13,12,10,10,7],0x1,0x0,2261⟩,
  ⟨[13,13,13,9,9,8],0x1,0x0,2262⟩,
  ⟨[14,11,10,10,10,10],0x1,0x0,2178⟩,
  ⟨[14,11,11,10,10,9],0x1,0x0,2185⟩,
  ⟨[14,11,11,11,9,9],0x1,0x0,2188⟩,
  ⟨[14,11,11,11,10,8],0x1,0x0,2190⟩,
  ⟨[14,11,11,11,11,7],0x1,0x0,2194⟩,
  ⟨[14,12,10,10,10,9],0x1,0x0,2206⟩,
  ⟨[14,12,11,10,9,9],0x1,0x0,2211⟩]
def gateData174 : Array RowGate := #[
  ⟨[14,12,11,10,10,8],0x1,0x0,2213⟩,
  ⟨[14,12,11,11,9,8],0x1,0x0,2216⟩,
  ⟨[14,12,11,11,10,7],0x1,0x0,2218⟩,
  ⟨[14,12,11,11,11,6],0x1,0x0,2221⟩,
  ⟨[14,12,12,9,9,9],0x1,0x0,2225⟩,
  ⟨[14,12,12,10,9,8],0x1,0x0,2226⟩,
  ⟨[14,12,12,10,10,7],0x1,0x0,2228⟩,
  ⟨[14,13,10,10,9,9],0x1,0x0,2245⟩,
  ⟨[14,13,10,10,10,8],0x1,0x0,2247⟩,
  ⟨[14,13,11,9,9,9],0x1,0x0,2250⟩,
  ⟨[14,13,11,10,9,8],0x1,0x0,2251⟩,
  ⟨[14,13,11,10,10,7],0x1,0x0,2253⟩,
  ⟨[14,13,12,9,9,8],0x1,0x0,2258⟩,
  ⟨[14,14,10,9,9,9],0x1,0x0,2267⟩,
  ⟨[14,14,10,10,9,8],0x1,0x0,2268⟩,
  ⟨[14,14,10,10,10,7],0x1,0x0,2269⟩]
def gateData175 : Array RowGate := #[
  ⟨[14,14,11,9,9,8],0x1,0x0,2270⟩,
  ⟨[15,10,10,10,10,10],0x1,0x0,2168⟩,
  ⟨[15,11,10,10,10,9],0x1,0x0,2177⟩,
  ⟨[15,11,11,10,9,9],0x1,0x0,2182⟩,
  ⟨[15,11,11,10,10,8],0x1,0x0,2184⟩,
  ⟨[15,11,11,11,9,8],0x1,0x0,2187⟩,
  ⟨[15,11,11,11,10,7],0x1,0x0,2189⟩,
  ⟨[15,11,11,11,11,6],0x1,0x0,2193⟩,
  ⟨[15,12,10,10,9,9],0x1,0x0,2203⟩,
  ⟨[15,12,10,10,10,8],0x1,0x0,2205⟩,
  ⟨[15,12,11,9,9,9],0x1,0x0,2209⟩,
  ⟨[15,12,11,10,9,8],0x1,0x0,2210⟩,
  ⟨[15,12,11,10,10,7],0x1,0x0,2212⟩,
  ⟨[15,12,12,9,9,8],0x1,0x0,2224⟩,
  ⟨[15,13,10,9,9,9],0x1,0x0,2243⟩,
  ⟨[15,13,10,10,9,8],0x1,0x0,2244⟩]
def gateData176 : Array RowGate := #[
  ⟨[15,13,10,10,10,7],0x1,0x0,2246⟩,
  ⟨[15,13,11,9,9,8],0x1,0x0,2249⟩,
  ⟨[15,14,9,9,9,9],0x1,0x0,2265⟩,
  ⟨[15,14,10,9,9,8],0x1,0x0,2266⟩,
  ⟨[15,15,9,9,9,8],0x1,0x0,2277⟩,
  ⟨[16,10,10,10,10,9],0x1,0x0,2167⟩,
  ⟨[16,11,10,10,9,9],0x1,0x0,2174⟩,
  ⟨[16,11,10,10,10,8],0x1,0x0,2176⟩,
  ⟨[16,11,11,9,9,9],0x1,0x0,2180⟩,
  ⟨[16,11,11,10,9,8],0x1,0x0,2181⟩,
  ⟨[16,11,11,10,10,7],0x1,0x0,2183⟩,
  ⟨[16,12,10,9,9,9],0x1,0x0,2201⟩,
  ⟨[16,12,10,10,9,8],0x1,0x0,2202⟩,
  ⟨[16,12,10,10,10,7],0x1,0x0,2204⟩,
  ⟨[16,12,11,9,9,8],0x1,0x0,2208⟩,
  ⟨[16,13,9,9,9,9],0x1,0x0,2241⟩]
def gateData177 : Array RowGate := #[
  ⟨[16,13,10,9,9,8],0x1,0x0,2242⟩,
  ⟨[16,14,9,9,9,8],0x1,0x0,2264⟩,
  ⟨[17,10,10,10,9,9],0x1,0x0,2164⟩,
  ⟨[17,10,10,10,10,8],0x1,0x0,2166⟩,
  ⟨[17,11,10,9,9,9],0x1,0x0,2172⟩,
  ⟨[17,11,10,10,9,8],0x1,0x0,2173⟩,
  ⟨[17,11,10,10,10,7],0x1,0x0,2175⟩,
  ⟨[17,11,11,9,9,8],0x1,0x0,2179⟩,
  ⟨[17,12,9,9,9,9],0x1,0x0,2199⟩,
  ⟨[17,12,10,9,9,8],0x1,0x0,2200⟩,
  ⟨[17,13,9,9,9,8],0x1,0x0,2240⟩,
  ⟨[18,10,10,9,9,9],0x1,0x0,2162⟩,
  ⟨[18,10,10,10,9,8],0x1,0x0,2163⟩,
  ⟨[18,10,10,10,10,7],0x1,0x0,2165⟩,
  ⟨[18,11,9,9,9,9],0x1,0x0,2170⟩,
  ⟨[18,11,10,9,9,8],0x1,0x0,2171⟩]
def gateData178 : Array RowGate := #[
  ⟨[18,12,9,9,9,8],0x1,0x0,2198⟩,
  ⟨[19,10,9,9,9,9],0x1,0x0,2160⟩,
  ⟨[19,10,10,9,9,8],0x1,0x0,2161⟩,
  ⟨[19,11,9,9,9,8],0x1,0x0,2169⟩,
  ⟨[20,9,9,9,9,9],0x1,0x0,2158⟩,
  ⟨[20,10,9,9,9,8],0x1,0x0,2159⟩,
  ⟨[21,9,9,9,9,8],0x1,0x0,2157⟩,
  ⟨[10,10,9,9,9,9,9],0x1,0x0,2739⟩,
  ⟨[10,10,10,9,9,9,8],0x1,0x0,2740⟩,
  ⟨[11,9,9,9,9,9,9],0x1,0x0,2737⟩,
  ⟨[11,10,9,9,9,9,8],0x1,0x0,2738⟩,
  ⟨[12,9,9,9,9,9,8],0x1,0x0,2736⟩]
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
  | _ => default
def gateCount : ℕ := 2860
def rootIDs : List ℕ := [304,1067,1057,1046,1035,1023,1011,998,985,971,957,303,1946,1906,1861,1811,1764,1722,1099,1854,1804,1757,1715,1092,1749,1707,1675,1084,1667,1076,1066,1056,1045,1034,1022,1010,997,984,970,956,302,2596,2552,2503,2451,2404,2127,2493,2438,2391,2114,2378,2343,2098,2078,2055,2028,1997,1962,1922,1877,1827,1115,2425,2373,2338,2093,2326,2073,2050,2023,1992,1957,1917,1872,1822,1775,1110,2300,2045,2018,1987,1952,1912,1867,1817,1770,1105,1981,1945,1905,1860,1810,1763,1721,1098,1899,1853,1803,1756,1714,1091,1796,1748,1706,1674,1083,1699,1666,1075,1637,1065,1055,1044,1033,1021,1009,996,983,969,955,942,301,2807,2787,2772,2718,2766,2708,2694,2675,2650,2618,2577,2528,2152,2753,2689,2670,2645,2613,2572,2523,2471,2147,2638,2606,2565,2516,2464,2140,2555,2506,2454,2407,2130,2441,2394,2117,2346,2101,2081,2058,2031,2000,1965,1925,1880,1830,1118,2663,2635,2603,2562,2513,2461,2137,2595,2551,2502,2450,2403,2126,2492,2437,2390,2113,2377,2342,2097,2077,2054,2027,1996,1961,1921,1876,1826,1114,2542,2488,2433,2386,2109,2424,2372,2337,2092,2325,2072,2049,2022,1991,1956,1916,1871,1821,1774,1109,2361,2321,2068,2299,2044,2017,1986,1951,1911,1866,1816,1769,1104,2012,1980,1944,1904,1859,1809,1762,1720,1097,1939,1898,1852,1802,1755,1713,1090,1846,1795,1747,1705,1673,1082,1741,1698,1665,1074,1658,1636,1064,1054,1043,1032,1020,1008,995,982,968,954,941,300,2845,2838,2829,2816,2799,2731,2826,2812,2795,2727,2790,2775,2721,2711,2697,2678,2653,2621,2580,2531,2155,2806,2786,2771,2717,2765,2707,2693,2674,2649,2617,2576,2527,2151,2752,2688,2669,2644,2612,2571,2522,2470,2146,2637,2605,2564,2515,2463,2139,2554,2505,2453,2406,2129,2440,2393,2116,2345,2100,2080,2057,2030,1999,1964,1924,1879,1829,1117,2781,2761,2703,2750,2686,2667,2642,2610,2569,2520,2468,2144,2662,2634,2602,2561,2512,2460,2136,2594,2550,2501,2449,2402,2125,2491,2436,2389,2112,2376,2341,2096,2076,2053,2026,1995,1960,1920,1875,1825,1113,2628,2591,2547,2498,2446,2399,2122,2541,2487,2432,2385,2108,2423,2371,2336,2091,2324,2071,2048,2021,1990,1955,1915,1870,1820,1773,1108,2480,2420,2368,2333,2088,2360,2320,2067,2298,2043,2016,1985,1950,1910,1865,1815,1768,1103,2311,2294,2039,2011,1979,1943,1903,1858,1808,1761,1719,1096,1975,1938,1897,1851,1801,1754,1712,1089,1892,1845,1794,1746,1704,1672,1081,1789,1740,1697,1664,1073,1691,1657,1635,1063,1629,1053,1042,1031,1019,1007,994,981,967,953,940,929,299,2859,2858,2854,2856,2853,2851,2848,2842,2833,2820,2735,2850,2847,2841,2832,2819,2734,2839,2830,2817,2800,2732,2813,2796,2728,2776,2722,2712,2698,2679,2654,2622,2581,2156,2844,2837,2828,2815,2798,2730,2825,2811,2794,2726,2789,2774,2720,2710,2696,2677,2652,2620,2579,2530,2154,2805,2785,2770,2716,2764,2706,2692,2673,2648,2616,2575,2526,2150,2751,2687,2668,2643,2611,2570,2521,2469,2145,2636,2604,2563,2514,2462,2138,2553,2504,2452,2405,2128,2439,2392,2115,2344,2099,2079,2056,2029,1998,1963,1923,1878,1828,1116,2835,2823,2809,2792,2724,2804,2784,2769,2715,2763,2705,2691,2672,2647,2615,2574,2525,2149,2780,2760,2702,2749,2685,2666,2641,2609,2568,2519,2467,2143,2661,2633,2601,2560,2511,2459,2135,2593,2549,2500,2448,2401,2124,2490,2435,2388,2111,2375,2340,2095,2075,2052,2025,1994,1959,1919,1874,1824,1112,2756,2746,2682,2659,2631,2599,2558,2509,2457,2133,2627,2590,2546,2497,2445,2398,2121,2540,2486,2431,2384,2107,2422,2370,2335,2090,2323,2070,2047,2020,1989,1954,1914,1869,1819,1772,1107,2586,2538,2484,2429,2382,2105,2479,2419,2367,2332,2087,2359,2319,2066,2297,2042,2015,1984,1949,1909,1864,1814,1767,1102,2413,2356,2316,2063,2310,2293,2038,2010,1978,1942,1902,1857,1807,1760,1718,1095,2286,2007,1974,1937,1896,1850,1800,1753,1711,1088,1933,1891,1844,1793,1745,1703,1671,1080,1840,1788,1739,1696,1663,1072,1734,1690,1656,1634,1062,1651,1628,1052,1610,1041,1030,1018,1006,993,980,966,952,939,928,298,2857,2855,2852,2849,2846,2840,2831,2818,2733,2843,2836,2827,2814,2797,2729,2824,2810,2793,2725,2788,2773,2719,2709,2695,2676,2651,2619,2578,2529,2153,2834,2822,2808,2791,2723,2803,2783,2768,2714,2762,2704,2690,2671,2646,2614,2573,2524,2148,2779,2759,2701,2748,2684,2665,2640,2608,2567,2518,2466,2142,2660,2632,2600,2559,2510,2458,2134,2592,2548,2499,2447,2400,2123,2489,2434,2387,2110,2374,2339,2094,2074,2051,2024,1993,1958,1918,1873,1823,1111,2821,2802,2782,2767,2713,2778,2758,2700,2747,2683,2664,2639,2607,2566,2517,2465,2141,2755,2745,2681,2658,2630,2598,2557,2508,2456,2132,2626,2589,2545,2496,2444,2397,2120,2539,2485,2430,2383,2106,2421,2369,2334,2089,2322,2069,2046,2019,1988,1953,1913,1868,1818,1771,1106,2743,2656,2625,2588,2544,2495,2443,2396,2119,2585,2537,2483,2428,2381,2104,2478,2418,2366,2331,2086,2358,2318,2065,2296,2041,2014,1983,1948,1908,1863,1813,1766,1101,2534,2476,2416,2364,2329,2084,2412,2355,2315,2062,2309,2292,2037,2009,1977,1941,1901,1856,1806,1759,1717,1094,2351,2307,2290,2035,2285,2006,1973,1936,1895,1849,1799,1752,1710,1087,2276,1970,1932,1890,1843,1792,1744,1702,1670,1079,1887,1839,1787,1738,1695,1662,1071,1783,1733,1689,1655,1633,1061,1685,1650,1627,1051,1622,1609,1040,1029,1017,1005,992,979,965,951,938,927,917,297,2801,2777,2757,2699,2754,2744,2680,2657,2629,2597,2556,2507,2455,2131,2742,2655,2624,2587,2543,2494,2442,2395,2118,2584,2536,2482,2427,2380,2103,2477,2417,2365,2330,2085,2357,2317,2064,2295,2040,2013,1982,1947,1907,1862,1812,1765,1100,2741,2623,2583,2535,2481,2426,2379,2102,2533,2475,2415,2363,2328,2083,2411,2354,2314,2061,2308,2291,2036,2008,1976,1940,1900,1855,1805,1758,1716,1093,2473,2410,2353,2313,2060,2350,2306,2289,2034,2284,2005,1972,1935,1894,1848,1798,1751,1709,1086,2303,2282,2003,2275,1969,1931,1889,1842,1791,1743,1701,1669,1078,1929,1886,1838,1786,1737,1694,1661,1070,1835,1782,1732,1688,1654,1632,1060,1729,1684,1649,1626,1050,1645,1621,1608,1039,1604,1028,1016,1004,991,978,964,950,937,926,916,296,2582,2532,2474,2414,2362,2327,2082,2472,2409,2352,2312,2059,2349,2305,2288,2033,2283,2004,1971,1934,1893,1847,1797,1750,1708,1085,2408,2348,2304,2287,2032,2302,2281,2002,2274,1968,1930,1888,1841,1790,1742,1700,1668,1077,2279,2273,1967,1928,1885,1837,1785,1736,1693,1660,1069,1883,1834,1781,1731,1687,1653,1631,1059,1779,1728,1683,1648,1625,1049,1680,1644,1620,1607,1038,1617,1603,1027,1590,1015,1003,990,977,963,949,936,925,915,907,295,2347,2301,2280,2001,2278,2272,1966,1927,1884,1836,1784,1735,1692,1659,1068,2271,1926,1882,1833,1780,1730,1686,1652,1630,1058,1832,1778,1727,1682,1647,1624,1048,1725,1679,1643,1619,1606,1037,1641,1616,1602,1026,1599,1589,1014,1002,989,976,962,948,935,924,914,906,294,2263,1881,1831,1777,1726,1681,1646,1623,1047,1776,1724,1678,1642,1618,1605,1036,1677,1640,1615,1601,1025,1613,1598,1588,1013,1586,1001,988,975,961,947,934,923,913,905,898,293,1723,1676,1639,1614,1600,1024,1638,1612,1597,1587,1012,1596,1585,1000,1566,987,974,960,946,933,922,912,904,897,292,1611,1595,1584,999,1583,1565,986,973,959,945,932,921,911,903,896,891,291,1564,972,958,944,931,920,910,902,895,890,290,943,930,919,909,901,894,889,885,289,918,908,900,893,888,884,288,899,892,887,883,878,287,886,882,877,286,876,862,285,284,283,282,281,280,279,278,277,276,275,274,32]

end ToroidalSide65Irreducible
end

section
namespace ToroidalSide65Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide65Irreducible
end

section
namespace ToroidalSide65Irreducible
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
end ToroidalSide65Irreducible
end

section
namespace ToroidalSide65Irreducible
set_option maxRecDepth 16000 in
theorem gateBlocks (b:ℕ) (h:b < 179) : gateBlock b=true := by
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
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 2860:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide65Irreducible
end

section
namespace ToroidalSide65Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 65 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 32 2 0 65

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 65 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 65 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=65) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 65 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 32 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide65Irreducible
end

section
namespace ToroidalSide65Irreducible
open ToroidalSide65Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=65 ∧ 0 < width (gateData id).cap 0)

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
    ∃w,w.Perm s ∧ Wins w [65,0,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=65 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide65Irreducible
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
namespace ToroidalSide65Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 65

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

end ToroidalSide65Strong
end

section
namespace ToroidalSide65Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 65 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [65,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[65,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [65,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide65Strong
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
namespace ToroidalSide65Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide65Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→65 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 65 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [65,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=65)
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
  change c.sum=65 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 65 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=65)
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

end ToroidalSide65Irreducible
end

section
namespace ToroidalSide65Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide65Strong
theorem shape65 (A : K→Finset K) (mass : (∑i,(A i).card)=65)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide65Irreducible
end
end ToroidalR8Vertical65

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical65.ToroidalSide65Irreducible.shape65
