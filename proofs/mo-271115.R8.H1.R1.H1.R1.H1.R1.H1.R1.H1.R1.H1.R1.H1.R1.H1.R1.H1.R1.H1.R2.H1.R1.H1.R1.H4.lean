import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 68 by 68 board to meet the bounds for rows of size two to four.
Only the final column may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical68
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
namespace ToroidalSide68Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (68*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 68+15 ∧ 3*(3*t+4*q) ≤ 68+8 ∧ 3*p+2*(3*t+4*q) ≤ 68+1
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

end ToroidalSide68Strong
end

section
namespace ToroidalSide68Irreducible
open ToroidalSide68Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t < 9 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=68-r-2*p-3*t
  [68-(y+p+t),y,p,t,0]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=68-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 68 ∧ (t=0 ∨ bound < 68*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound < 68*(b*first+c*j)))
/-- All permitted last moves are bounded by the greatest affordable number of
single hits. Hits on triple rows now create rows of size four. -/
def finalMove (a p t : ℕ) (prices : ℕ×ℕ×ℕ) : Bool :=
  let y:=68-a-2*p-3*t
  let (b,c,d):=prices
  let limit:=a*(b*y+c*p+d*t)/68
  decide (0 < b) &&
    (List.range (min t a+1)).all (fun k =>
      (List.range (min p (a-k)+1)).all (fun g =>
        let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
        decide (limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k)))

def stepOK (rest : List ℕ) (a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  if rest=[] then finalMove a p t prices else smallMove (a+rest.sum) a p t prices nextCap

private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 4 a [x,y,p,t,0] [e,f,g,k,0] [0,b,c,d,0] =
      ((68*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(68*(e:ℤ)-a*x)+(b:ℤ)*(68*f-a*y)+(c:ℤ)*(68*g-a*p)+(d:ℤ)*(68*k-a*t)+0*(68*0-a*0)=_
  push_cast
  ring

private theorem final_bound (a p t e f g k b c d : ℕ)
    (check : finalMove a p t (b,c,d)=true)
    (mass : e+(f+(g+(k+0)))=a) (hy : f ≤ 68-a-2*p-3*t) (hp : g ≤ p) (ht : k ≤ t)
    (sc : 68*(b*f+c*g+d*k) ≤ a*(b*(68-a-2*p-3*t)+c*p+d*t)) :
    permitted (p-g+f) (t-k+g) k := by
  let y:=68-a-2*p-3*t
  let limit:=a*(b*y+c*p+d*t)/68
  let u:=min (a-k-g) (min y ((limit-(c*g+d*k))/b))
  obtain ⟨bpos,all⟩:=Bool.and_eq_true_iff.mp check
  have hb : 0 < b := of_decide_eq_true bpos
  have ik : k∈List.range (min t a+1) := List.mem_range.mpr (by omega)
  have ig : g∈List.range (min p (a-k)+1) := List.mem_range.mpr (by omega)
  have rule : limit < c*g+d*k ∨ permitted (p-g+u) (t-k+g) k :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k ik) g ig)
  have cost : b*f+c*g+d*k ≤ limit := by
    change 68*(b*f+c*g+d*k) ≤ a*(b*y+c*p+d*t) at sc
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
  let y:=68-(a+rest.sum)-2*p-3*t
  let x:=68-(y+p+t)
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
  have sc : 68*(b*f+c*g+d*k) ≤ bound := by
    have z : ((68*(b*f+c*g+d*k):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  have input : a+rest.sum+2*p+3*t ≤ 68 ∧ (t=0 ∨ bound < 68*d) := of_decide_eq_true ok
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound < 68*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
        stepOK tail a p t (prices ((row.coeff >>> (7*(p+21*t)))%128)) child.cap))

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
      apply move_wins a tail p t ((prices (((get i).coeff >>> (7*(p+21*t)))%128)).1)
        ((prices (((get i).coeff >>> (7*(p+21*t)))%128)).2.1)
        ((prices (((get i).coeff >>> (7*(p+21*t)))%128)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide68Irreducible
end

section
namespace ToroidalSide68Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,3,0),(1,1,8),(1,1,9),(1,1,10),(1,1,11),(1,1,7),(1,1,12),(1,1,2),(1,1,13),(1,3,8),(1,2,7),(1,1,6),(1,2,8),(1,1,14),(1,1,15),(1,2,10),(1,4,0),(1,2,11),(1,2,9),(1,3,7),(1,1,5),(1,2,6),(1,2,2),(1,2,3),(2,5,0),(1,1,16),(2,3,22),(2,3,0),(1,2,12),(1,1,18),(2,3,18),(2,3,16),(1,1,17),(2,3,19),(1,3,5),(1,5,0),(1,3,9),(2,3,24),(1,2,13),(476,544,0),(2,3,20),(3,4,0),(2,3,17),(2,3,14),(3,4,21),(2,3,15),(1,3,6),(1,2,5),(136,612,0),(204,544,0),(2,3,26),(3,4,36),(3,4,33),(12696,21160,124477),(3,4,24),(1,7,16),(20184,23548,135141),(13924,17405,82837),(1,5,13),(12,16,1),(28,44,20),(51,68,34),(14,22,16),(41,75,41),(397,1320,253),(1534,1824,1015),(1223,1733,885),(1437,3692,1368),(408,1360,680),(125,142,87),(117,122,110),(23,33,23),(49,77,47),(372,943,340),(288,643,237),(20,61,30),(1287,1569,846),(695,795,695),(125,375,179),(225,1275,425),(431,436,393),(122,162,99),(441,748,407),(132,442,221),(127,334,188),(54,226,130),(22,106,36),(410,457,340),(109,163,108),(23,61,28),(184,517,298),(205,517,244),(504,2125,850),(99,417,146),(104,436,151),(573,699,565),(135,235,150),(148,760,304),(324,1003,425),(493,1580,632),(80,1,260),(38,51,38),(234,725,290),(219,695,278),(231,649,245),(246,626,280),(19,176,88),(86,506,253),(76,418,209),(12,65,22)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x0,0x0,0⟩,
  ⟨[2],0x1,0x1,0⟩,
  ⟨[3],0x10,0x204081020408102040810204081,0⟩,
  ⟨[4],0x210620a30e412,0x388b0000000000000000000000000000000c1810200000000000000000000000000020408102040000000000000000000000010204081020408000000000000000000008102040810204081000000000000000004081020408102040810200000000000002040810204081020408102040000000001020408102040810204081020408000000810204081020408102040810204081,0⟩,
  ⟨[5],0x31c92cd3d14d5,0x1c379b0000000000000000000000000183060c18b020000000000000000000000c183060c18102040000000000000000002040810204081020408000000000000001020408102040810204081000000000000810204081020408102040810200000000408102040810204081020408102040000204081020408102040810204081020408102040810204081020408102040810204081,0⟩,
  ⟨[6],0x21892cd3d14d5,0x371b000000000000000000000000006dd9af50b02000000000000000000001a4183060c18b0204000000000000000000204081060c181020408000000000000001020408102040810204081000000000000810204081020408102040810200000000408102040810204081020408102040000204081020408102040810204081020408102040810204081020408102040810204081,0⟩,
  ⟨[7],0x114828c390494,0x680000000000000000000000000000cf9b29a0200000000000000000000003203060c18b020400000000000000000018c183060c181020408000000000000000020408102040810204081000000000000010204081020408102040810200000000008102040810204081020408102040000004081020408102040810204081020408002040810204081020408102040810204081,0⟩,
  ⟨[8],0x10724c390494,0x18b09b1600000000000000000000000003060c1830204000000000000000000000183060c18b0204080000000000000000204183060c1810204081000000000000010204081020408102040810200000000008102040810204081020408102040000004081020408102040810204081020408002040810204081020408102040810204081,0⟩,
  ⟨[9],0xc624b34f453,0x301b1600000000000000000000000000bf7ae9a162c000000000000000000002e03060c18b020408000000000000000016c183060c18b0204081000000000000000204081020c18102040810200000000000102040810204081020408102040000000081020408102040810204081020408000040810204081020408102040810204081,0⟩,
  ⟨[10],0xc520a34f453,0x2d5916000000000000000000000000000162b9a162c000000000000000000000056060c1830204080000000000000000002a83060c18b0204081000000000000000350183060c18102040810200000000000102040810204081020408102040000000081020408102040810204081020408000040810204081020408102040810204081,0⟩,
  ⟨[11],0x841c930e412,0x531600000000000000000000000000000291b162c000000000000000000000000060c1831604080000000000000000000003060c18b0204081000000000000000146803060c18b0204081020000000000000204081060c181020408102040000000001020408102040810204081020408000000810204081020408102040810204081,0⟩,
  ⟨[12],0x441892ce390,0x1600000000000000000000000000000279b162c000000000000000000000000013a69a160408000000000000000000004c060c1830204081000000000000000002583060c18b020408102000000000000032a483060c18b020408102040000000000000408102040010204081020408000000000204081020408102040810204081,0⟩,
  ⟨[13],0x314728c3d1,0x48162c000000000000000000000000000239a1604080000000000000000000000000c1830204081000000000000000000046060c18b0204081020000000000000002283060c18b0204081020400000000000204080060c1810204081020408000000010204081020408102040810204081,0⟩,
  ⟨[14],0x10620a30e,0x44160408000000000000000000000000001830204081000000000000000000000000c1830204081020000000000000000000060c18b0204081020400000000000000003060c1810204081020408000000000000081020c18102040810204081,0⟩,
  ⟨[15],0xc51c92cd,0x16040800000000000000000000000000003020408100000000000000000000000001830204081020000000000000000000000c18b0204081020400000000000000000060c1810204081020408000000000000003060c18102040810204081,0⟩,
  ⟨[16],0x418828c,0x2040810000000000000000000000000003020408102000000000000000000000001830204081020400000000000000000000c1810204081020408000000000000000060c18102040810204081,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0xc520a30d,0x1604080000000000000000000000000001a0204081000000000000000000000010c1830204081020000000000000000000840c1830204081020400000000000000041800c181020408102040800000000000003f060c18102040810204081,0⟩,
  ⟨[18],0xa,0x18102040810204081,0⟩,
  ⟨[19],0x9,0x102040810204081,0⟩,
  ⟨[20],0x9,0x102040810204081,0⟩,
  ⟨[21],0x9,0x102040810204081,0⟩,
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
  ⟨[34],0x1,0x1,0⟩,
  ⟨[68],0x1,0x1,0⟩,
  ⟨[9,8],0x3149350,0xf8408000000000000000000000000000026183070e000000000000000000000c4b160a142850a1800000000000001e8f1e3c48912244890a1428000000000000000000000000000000000000,7⟩,
  ⟨[9,9],0x21482ce,0x408000000000000000000000000000044183060e000000000000000000000008100a142850a14000000000000000001e3c7891224489121428000000000000000000000000000000000000,8⟩,
  ⟨[10,7],0x210830f,0x8910000000000000000000000000000002040814000000000000000000000011130c183060e1c0000000000000003c12244850a142850a1830000000000000000000000000000000000000,6⟩,
  ⟨[10,8],0x210830e,0x1d910000000000000000000000000000005440810000000000000000000000017130c183060c1c0000000000000003062244890a142850a1430000000000000000000000000000000000000,7⟩,
  ⟨[10,9],0xc72ce,0x40810000000000000000000000000160a183060c1800000000000000000604048912142850a1428000000000000000000000000000000000000,8⟩,
  ⟨[10,10],0xc72ce,0x38810000000000000000000000000160a143060c18000000000000000005e4048912242850a1428000000000001680000000000000000000000,9⟩,
  ⟨[10,11],0x8628c,0x710000000000000000000000000002c142860c180000000000000000000bc80912244850a1428000000000000000000000000000000000000,10⟩,
  ⟨[11,7],0xc72cf,0x60c180000000000000000000000002c0e1c38810200000000000000000074b89850a183060c1838000000000000000000000000000000000000,6⟩,
  ⟨[11,8],0xc72ce,0x150c18000000000000000000000000392a1c3871020000000000000000004658b160a143060c1830000000000000000000000000000000000000,7⟩,
  ⟨[11,9],0x8628e,0xa18000000000000000000000000004a1c3870e2000000000000000000008cb160a142860c1830000000000000000000000000000000000000,8⟩,
  ⟨[11,10],0x8628c,0x20140000000000000000000000000026183870e1c00000000000000000008c4960a142850c1830000000000000000000000000000000000000,9⟩,
  ⟨[11,11],0x4524c,0x1400000000000000000000000000004c3070e1c0000000000000000000011890a142850a1830000000000000000000000000000000000000,10⟩,
  ⟨[12,6],0xc628e,0x91d3a00000000000000000000000000102050a1430000000000000000000094a860c1c3870e1c40000000000000000000000000000000000000,5⟩]
def gateData3 : Array RowGate := #[
  ⟨[12,7],0x8628e,0x123a00000000000000000000000000702040a14280000000000000000000889930c183870e1c38000000000000000000000000000000000000,6⟩,
  ⟨[12,8],0x8628e,0x1224000000000000000000000000003c2040814280000000000000000000889930c183070e1c38000000000001680000000000000000000000,7⟩,
  ⟨[12,9],0x4520c,0x2400000000000000000000000000007840810280000000000000000000000130c183060e1c38000000000000000000000000000000000000,8⟩,
  ⟨[12,10],0x4520c,0x2200000000000000000000000000005440810200000000000000000000000130a183060c1c380000000000000003e0000000000000000000,9⟩,
  ⟨[12,11],0x41cb,0x38810200000000000000000000000000a143060c1838000000000000000000800000000000000000,10⟩,
  ⟨[12,12],0x418a,0xa87102000000000000000000000000000142860c1830000000000000000000000000000000000000,11⟩,
  ⟨[13,6],0x8524d,0x214200000000000000000000000000003060c2244000000000000000000000a950e1c388102040000000000000000000000000000000000000,5⟩,
  ⟨[13,7],0x4524d,0x4200000000000000000000000000002860c18440000000000000000000016150e1c387102040000000000000000000000000000000000000,6⟩,
  ⟨[13,8],0x4520c,0x420000000000000000000000000000dc50c18300000000000000000000000150c1c3870e2040000000000000000000000000000000000000,7⟩,
  ⟨[13,9],0x420c,0x50a18300000000000000000000000250c183870e1c40000000000000000000000000000000000000,8⟩,
  ⟨[13,10],0x41cb,0x148a14300000000000000000000000000c183070e1c38000000000000000000000000000000000000,9⟩,
  ⟨[13,11],0x318a,0x20142800000000000000000000000000183060e1c38000000000000000000000000000000000000,10⟩,
  ⟨[13,12],0x3189,0x8142800000000000000000000000000183060c1c38000000000000000000000000000000000000,11⟩,
  ⟨[13,13],0x218a,0x1028000000000000000000000000004c3060c18380000000000000000000f8000000000000000,12⟩,
  ⟨[14,5],0x324e,0x122474000000000000000000000f20102040a142850000000000000000000000000000000000000,4⟩,
  ⟨[14,6],0x424e,0x8922448000000000000000000000f201020408142850000000000001580000000000000000000000,5⟩]
def gateData4 : Array RowGate := #[
  ⟨[14,7],0x320d,0x11244800000000000000000000001e0e2040810285000000000000002b000000000000000000000,6⟩,
  ⟨[14,8],0x31cb,0x1122480000000000000000000000000e1c408102050000000000000000000000000000000000000,7⟩,
  ⟨[14,9],0x31cb,0xc22440000000000000000000000002a1c388102040000000000000000007c00000000000000000,8⟩,
  ⟨[14,10],0x318a,0x361844000000000000000000000000001c387102040000000000000000000000000000000000000,9⟩,
  ⟨[14,11],0x218a,0x183000000000000000000000000000543870e2040000000000000000000010000000000000000,10⟩,
  ⟨[14,12],0x2148,0x543000000000000000000000000000003870e1c40000000000000000000000000000000000000,11⟩,
  ⟨[14,13],0x7,0x0,12⟩,
  ⟨[14,14],0x6,0x0,13⟩,
  ⟨[15,5],0x220e,0x4890000000000000000000000029142850a1830600000000000000003e0000000000000000000,4⟩,
  ⟨[15,6],0x21cc,0x3a90000000000000000000000000102850a143060000000000000000000800000000000000000,5⟩,
  ⟨[15,7],0x18c,0x2050a142860000000000000000000010000000000000000,6⟩,
  ⟨[15,8],0x18b,0x2040a142850000000000000000000000200000000000000,7⟩,
  ⟨[15,9],0x8,0x0,8⟩,
  ⟨[15,10],0x7,0x0,9⟩,
  ⟨[15,11],0x7,0x0,10⟩,
  ⟨[15,12],0x7,0x0,11⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,13],0x6,0x0,12⟩,
  ⟨[15,14],0x6,0x0,13⟩,
  ⟨[15,15],0x6,0x0,14⟩,
  ⟨[16,5],0x9,0x0,4⟩,
  ⟨[16,6],0x8,0x0,5⟩,
  ⟨[16,7],0x8,0x0,6⟩,
  ⟨[16,8],0x8,0x0,7⟩,
  ⟨[16,9],0x7,0x0,8⟩,
  ⟨[16,10],0x7,0x0,9⟩,
  ⟨[16,11],0x7,0x0,10⟩,
  ⟨[16,12],0x6,0x0,11⟩,
  ⟨[16,13],0x6,0x0,12⟩,
  ⟨[16,14],0x6,0x0,13⟩,
  ⟨[16,15],0x6,0x0,14⟩,
  ⟨[16,16],0x5,0x0,15⟩,
  ⟨[16,17],0xc6,0xe1c38000000000000000000000000000000000000,16⟩]
def gateData6 : Array RowGate := #[
  ⟨[17,4],0x9,0x0,3⟩,
  ⟨[17,5],0x8,0x0,4⟩,
  ⟨[17,6],0x8,0x0,5⟩,
  ⟨[17,7],0x8,0x0,6⟩,
  ⟨[17,8],0x7,0x0,7⟩,
  ⟨[17,9],0x7,0x0,8⟩,
  ⟨[17,10],0x7,0x0,9⟩,
  ⟨[17,11],0x6,0x0,10⟩,
  ⟨[17,12],0x6,0x0,11⟩,
  ⟨[17,13],0x6,0x0,12⟩,
  ⟨[17,14],0x6,0x0,13⟩,
  ⟨[17,15],0x5,0x0,14⟩,
  ⟨[17,16],0x5,0x0,15⟩,
  ⟨[17,17],0x5,0x0,16⟩,
  ⟨[18,4],0x8,0x0,3⟩,
  ⟨[18,5],0x8,0x0,4⟩]
def gateData7 : Array RowGate := #[
  ⟨[18,6],0x8,0x0,5⟩,
  ⟨[18,7],0x7,0x0,6⟩,
  ⟨[18,8],0x7,0x0,7⟩,
  ⟨[18,9],0x7,0x0,8⟩,
  ⟨[18,10],0x6,0x0,9⟩,
  ⟨[18,11],0x6,0x0,10⟩,
  ⟨[18,12],0x6,0x0,11⟩,
  ⟨[18,13],0x6,0x0,12⟩,
  ⟨[18,14],0x5,0x0,13⟩,
  ⟨[18,15],0x1,0x0,14⟩,
  ⟨[18,16],0x1,0x0,15⟩,
  ⟨[18,17],0x1,0x0,16⟩,
  ⟨[18,18],0x1,0x0,17⟩,
  ⟨[19,4],0x8,0x0,3⟩,
  ⟨[19,5],0x8,0x0,4⟩,
  ⟨[19,6],0x7,0x0,5⟩]
def gateData8 : Array RowGate := #[
  ⟨[19,7],0x7,0x0,6⟩,
  ⟨[19,8],0x7,0x0,7⟩,
  ⟨[19,9],0x6,0x0,8⟩,
  ⟨[19,10],0x6,0x0,9⟩,
  ⟨[19,11],0x6,0x0,10⟩,
  ⟨[19,12],0x1,0x0,11⟩,
  ⟨[19,13],0x1,0x0,12⟩,
  ⟨[19,14],0x1,0x0,13⟩,
  ⟨[19,15],0x1,0x0,14⟩,
  ⟨[19,16],0x1,0x0,15⟩,
  ⟨[19,17],0x1,0x0,16⟩,
  ⟨[19,18],0x1,0x0,17⟩,
  ⟨[19,19],0x1,0x0,18⟩,
  ⟨[20,4],0x8,0x0,3⟩,
  ⟨[20,5],0x7,0x0,4⟩,
  ⟨[20,6],0x7,0x0,5⟩]
def gateData9 : Array RowGate := #[
  ⟨[20,7],0x7,0x0,6⟩,
  ⟨[20,8],0x6,0x0,7⟩,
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
  ⟨[21,4],0x7,0x0,3⟩,
  ⟨[21,5],0x7,0x0,4⟩]
def gateData10 : Array RowGate := #[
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
  ⟨[21,20],0x1,0x0,19⟩,
  ⟨[21,21],0x1,0x0,20⟩]
def gateData11 : Array RowGate := #[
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
  ⟨[22,18],0x1,0x0,17⟩,
  ⟨[22,19],0x1,0x0,18⟩]
def gateData12 : Array RowGate := #[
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
  ⟨[23,11],0x1,0x0,10⟩,
  ⟨[23,12],0x1,0x0,11⟩,
  ⟨[23,13],0x1,0x0,12⟩,
  ⟨[23,14],0x1,0x0,13⟩,
  ⟨[23,15],0x1,0x0,14⟩]
def gateData13 : Array RowGate := #[
  ⟨[23,16],0x1,0x0,15⟩,
  ⟨[23,17],0x1,0x0,16⟩,
  ⟨[23,18],0x1,0x0,17⟩,
  ⟨[23,19],0x1,0x0,18⟩,
  ⟨[23,20],0x1,0x0,19⟩,
  ⟨[23,21],0x1,0x0,20⟩,
  ⟨[23,22],0x1,0x0,21⟩,
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩,
  ⟨[24,5],0x1,0x0,4⟩,
  ⟨[24,6],0x1,0x0,5⟩,
  ⟨[24,7],0x1,0x0,6⟩,
  ⟨[24,8],0x1,0x0,7⟩,
  ⟨[24,9],0x1,0x0,8⟩,
  ⟨[24,10],0x1,0x0,9⟩,
  ⟨[24,11],0x1,0x0,10⟩]
def gateData14 : Array RowGate := #[
  ⟨[24,12],0x1,0x0,11⟩,
  ⟨[24,13],0x1,0x0,12⟩,
  ⟨[24,14],0x1,0x0,13⟩,
  ⟨[24,15],0x1,0x0,14⟩,
  ⟨[24,16],0x1,0x0,15⟩,
  ⟨[24,17],0x1,0x0,16⟩,
  ⟨[24,18],0x1,0x0,17⟩,
  ⟨[24,19],0x1,0x0,18⟩,
  ⟨[24,20],0x1,0x0,19⟩,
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
  ⟨[25,17],0x1,0x0,16⟩,
  ⟨[25,18],0x1,0x0,17⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩,
  ⟨[26,5],0x1,0x0,4⟩,
  ⟨[26,6],0x1,0x0,5⟩,
  ⟨[26,7],0x1,0x0,6⟩,
  ⟨[26,8],0x1,0x0,7⟩,
  ⟨[26,9],0x1,0x0,8⟩]
def gateData16 : Array RowGate := #[
  ⟨[26,10],0x1,0x0,9⟩,
  ⟨[26,11],0x1,0x0,10⟩,
  ⟨[26,12],0x1,0x0,11⟩,
  ⟨[26,13],0x1,0x0,12⟩,
  ⟨[26,14],0x1,0x0,13⟩,
  ⟨[26,15],0x1,0x0,14⟩,
  ⟨[26,16],0x1,0x0,15⟩,
  ⟨[27,3],0x1,0x0,2⟩,
  ⟨[27,4],0x1,0x0,3⟩,
  ⟨[27,5],0x1,0x0,4⟩,
  ⟨[27,6],0x1,0x0,5⟩,
  ⟨[27,7],0x1,0x0,6⟩,
  ⟨[27,8],0x1,0x0,7⟩,
  ⟨[27,9],0x1,0x0,8⟩,
  ⟨[27,10],0x1,0x0,9⟩,
  ⟨[27,11],0x1,0x0,10⟩]
def gateData17 : Array RowGate := #[
  ⟨[27,12],0x1,0x0,11⟩,
  ⟨[27,13],0x1,0x0,12⟩,
  ⟨[27,14],0x1,0x0,13⟩,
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
  ⟨[29,3],0x1,0x0,2⟩,
  ⟨[29,4],0x1,0x0,3⟩,
  ⟨[29,5],0x1,0x0,4⟩]
def gateData18 : Array RowGate := #[
  ⟨[29,6],0x1,0x0,5⟩,
  ⟨[29,7],0x1,0x0,6⟩,
  ⟨[29,8],0x1,0x0,7⟩,
  ⟨[29,9],0x1,0x0,8⟩,
  ⟨[29,10],0x1,0x0,9⟩,
  ⟨[30,3],0x1,0x0,2⟩,
  ⟨[30,4],0x1,0x0,3⟩,
  ⟨[30,5],0x1,0x0,4⟩,
  ⟨[30,6],0x1,0x0,5⟩,
  ⟨[30,7],0x1,0x0,6⟩,
  ⟨[30,8],0x1,0x0,7⟩,
  ⟨[31,3],0x1,0x0,2⟩,
  ⟨[31,4],0x1,0x0,3⟩,
  ⟨[31,5],0x1,0x0,4⟩,
  ⟨[31,6],0x1,0x0,5⟩,
  ⟨[32,3],0x1,0x0,2⟩]
def gateData19 : Array RowGate := #[
  ⟨[32,4],0x1,0x0,3⟩,
  ⟨[34,34],0x1,0x0,33⟩,
  ⟨[35,33],0x1,0x0,32⟩,
  ⟨[36,32],0x1,0x0,31⟩,
  ⟨[37,31],0x1,0x0,30⟩,
  ⟨[38,30],0x1,0x0,29⟩,
  ⟨[39,29],0x1,0x0,28⟩,
  ⟨[40,28],0x1,0x0,27⟩,
  ⟨[41,27],0x1,0x0,26⟩,
  ⟨[42,26],0x1,0x0,25⟩,
  ⟨[43,25],0x1,0x0,24⟩,
  ⟨[44,24],0x1,0x0,23⟩,
  ⟨[45,23],0x1,0x0,22⟩,
  ⟨[46,22],0x1,0x0,21⟩,
  ⟨[47,21],0x1,0x0,20⟩,
  ⟨[48,20],0x1,0x0,19⟩]
def gateData20 : Array RowGate := #[
  ⟨[49,19],0x1,0x0,18⟩,
  ⟨[50,18],0x1,0x0,17⟩,
  ⟨[51,17],0x1,0x0,16⟩,
  ⟨[52,16],0x1,0x0,15⟩,
  ⟨[53,15],0x1,0x0,14⟩,
  ⟨[54,14],0x1,0x0,13⟩,
  ⟨[55,13],0x1,0x0,12⟩,
  ⟨[56,12],0x1,0x0,11⟩,
  ⟨[57,11],0x1,0x0,10⟩,
  ⟨[58,10],0x1,0x0,9⟩,
  ⟨[59,9],0x1,0x0,8⟩,
  ⟨[60,8],0x1,0x0,7⟩,
  ⟨[61,7],0x1,0x0,6⟩,
  ⟨[62,6],0x1,0x0,5⟩,
  ⟨[63,5],0x1,0x0,4⟩,
  ⟨[64,4],0x1,0x0,3⟩]
def gateData21 : Array RowGate := #[
  ⟨[65,3],0x1,0x0,2⟩,
  ⟨[66,2],0x1,0x0,1⟩,
  ⟨[9,9,8],0x31ca,0x171c240000000000000000000000002e64c8f1e3c78000000000000000000010204000000000000,35⟩,
  ⟨[9,9,9],0x2189,0x1c240000000000000000000000000064c991e3c78000000000000000000000204080000000000,36⟩,
  ⟨[10,9,8],0x218a,0x1a14000000000000000000000000003470e1224480000000000000000000e0404081000000000,35⟩,
  ⟨[10,9,9],0x1149,0x14000000000000000000000000000070e122448000000000000000000000204081000000000,36⟩,
  ⟨[10,10,7],0x1149,0x14000000000000000000000000000068e1c2448000000000000000000001c08081000000000,37⟩,
  ⟨[10,10,8],0x1149,0x14000000000000000000000000000068e1c2448000000000000000000000204081000000000,38⟩,
  ⟨[10,10,9],0x1108,0x2400000000000000000000000000000171c2448000000000000000000000004081020000000,39⟩,
  ⟨[10,10,10],0x1107,0x2400000000000000000000000000000171c3c48000000000000000000000000081020000000,40⟩,
  ⟨[10,10,11],0x107,0x17323c78000000000000000000000000081020400000,41⟩,
  ⟨[11,9,8],0x1149,0x180000000000000000000000000000690122428000000000000000000000404081000000000,35⟩,
  ⟨[11,9,9],0x1107,0x14000000000000000000000000000000e122448000000000000000000000000081000000000,36⟩,
  ⟨[11,10,7],0x148,0x68d202428000000000000000000000008081000000000,37⟩,
  ⟨[11,10,8],0x1107,0x14000000000000000000000000000000e1c2448000000000000000000000000081000000000,38⟩,
  ⟨[11,10,9],0x107,0xd1c2448000000000000000000000000101020000000,39⟩]
def gateData22 : Array RowGate := #[
  ⟨[11,10,10],0x107,0xd1c2448000000000000000000000000081020000000,40⟩,
  ⟨[11,11,7],0x108,0xd1c2448000000000000000000000008101020000000,42⟩,
  ⟨[11,11,8],0x107,0xd1c2448000000000000000000000000101020000000,43⟩,
  ⟨[11,11,9],0xc7,0x2e2448000000000000000000000000081020400000,44⟩,
  ⟨[11,11,10],0x107,0x172e2448000000000000000000000000081020400000,45⟩,
  ⟨[11,11,11],0xc6,0x2e3c48000000000000000000000000001020400000,46⟩,
  ⟨[12,9,8],0x108,0x10201428000000000000000000000004081000000000,35⟩,
  ⟨[12,9,9],0x107,0x10201428000000000000000000000000081020000000,36⟩,
  ⟨[12,10,7],0x108,0x2820142800000000000000000000006a081020000000,37⟩,
  ⟨[12,10,8],0x107,0x28201428000000000000000000000000081020000000,38⟩,
  ⟨[12,10,9],0x107,0xd1a1428000000000000000000000000101020400000,39⟩,
  ⟨[12,10,10],0x107,0xd1a2428000000000000000000000000101020000000,40⟩,
  ⟨[12,11,7],0xc7,0x1a1428000000000000000000000000101020400000,42⟩,
  ⟨[12,11,8],0x107,0xd1a1428000000000000000000000000101020400000,43⟩,
  ⟨[12,11,9],0xc7,0x1a2428000000000000000000000000102020400000,44⟩,
  ⟨[12,11,10],0x5,0x20400000,45⟩]
def gateData23 : Array RowGate := #[
  ⟨[12,11,11],0x5,0x40400000,46⟩,
  ⟨[12,12,6],0xc7,0x1a4028000000000000000000000000101020400000,47⟩,
  ⟨[12,12,7],0xc7,0x1a4028000000000000000000000000102020400000,48⟩,
  ⟨[12,12,8],0xc7,0x1a2428000000000000000000000000102020400000,49⟩,
  ⟨[12,12,9],0x5,0x40400000,50⟩,
  ⟨[12,12,10],0x5,0x40400000,51⟩,
  ⟨[12,12,11],0x5,0x20400000,52⟩,
  ⟨[12,12,12],0x4,0x400000,53⟩,
  ⟨[13,9,8],0x6,0x1000000000,35⟩,
  ⟨[13,9,9],0x6,0x1020000000,36⟩,
  ⟨[13,10,7],0x6,0x1020000000,37⟩,
  ⟨[13,10,8],0x6,0x1020000000,38⟩,
  ⟨[13,10,9],0x5,0x20400000,39⟩,
  ⟨[13,10,10],0x5,0x20400000,40⟩,
  ⟨[13,11,7],0x6,0x2020400000,42⟩,
  ⟨[13,11,8],0x5,0x20400000,43⟩]
def gateData24 : Array RowGate := #[
  ⟨[13,11,9],0x5,0x20400000,44⟩,
  ⟨[13,11,10],0x5,0x20400000,45⟩,
  ⟨[13,11,11],0x5,0x40400000,46⟩,
  ⟨[13,12,6],0x6,0x2020400000,47⟩,
  ⟨[13,12,7],0x5,0x20400000,48⟩,
  ⟨[13,12,8],0x5,0x20400000,49⟩,
  ⟨[13,12,9],0x5,0x40400000,50⟩,
  ⟨[13,12,10],0x5,0x40400000,51⟩,
  ⟨[13,12,11],0x4,0x800000,52⟩,
  ⟨[13,12,12],0x4,0x400000,53⟩,
  ⟨[13,13,6],0x5,0x20400000,54⟩,
  ⟨[13,13,7],0x5,0x40400000,55⟩,
  ⟨[13,13,8],0x5,0x40400000,56⟩,
  ⟨[13,13,9],0x5,0x40800000,57⟩,
  ⟨[13,13,10],0x4,0x800000,58⟩,
  ⟨[13,13,11],0x4,0x408000,59⟩]
def gateData25 : Array RowGate := #[
  ⟨[13,13,12],0x4,0x408000,60⟩,
  ⟨[13,13,13],0x4,0x808000,61⟩,
  ⟨[14,9,8],0x6,0x1000000000,35⟩,
  ⟨[14,9,9],0x5,0x20000000,36⟩,
  ⟨[14,10,7],0x6,0x1020400000,37⟩,
  ⟨[14,10,8],0x5,0x20000000,38⟩,
  ⟨[14,10,9],0x5,0x20400000,39⟩,
  ⟨[14,10,10],0x5,0x20400000,40⟩,
  ⟨[14,11,7],0x5,0x20400000,42⟩,
  ⟨[14,11,8],0x5,0x20400000,43⟩,
  ⟨[14,11,9],0x5,0x40400000,44⟩,
  ⟨[14,11,10],0x5,0x20400000,45⟩,
  ⟨[14,11,11],0x4,0x400000,46⟩,
  ⟨[14,12,6],0x5,0x20400000,47⟩,
  ⟨[14,12,7],0x5,0x40400000,48⟩,
  ⟨[14,12,8],0x5,0x40400000,49⟩]
def gateData26 : Array RowGate := #[
  ⟨[14,12,9],0x5,0x40400000,50⟩,
  ⟨[14,12,10],0x4,0x400000,51⟩,
  ⟨[14,12,11],0x4,0x800000,52⟩,
  ⟨[14,12,12],0x4,0x800000,53⟩,
  ⟨[14,13,6],0x5,0x40400000,54⟩,
  ⟨[14,13,7],0x5,0x40800000,55⟩,
  ⟨[14,13,8],0x5,0x40400000,56⟩,
  ⟨[14,13,9],0x4,0x808000,57⟩,
  ⟨[14,13,10],0x4,0x800000,58⟩,
  ⟨[14,13,11],0x4,0x808000,59⟩,
  ⟨[14,13,12],0x4,0x408000,60⟩,
  ⟨[14,13,13],0x3,0x8000,61⟩,
  ⟨[14,14,5],0x5,0x140810000,62⟩,
  ⟨[14,14,6],0x5,0x40808000,63⟩,
  ⟨[14,14,7],0x5,0x140808000,64⟩,
  ⟨[14,14,8],0x4,0x808000,65⟩]
def gateData27 : Array RowGate := #[
  ⟨[14,14,9],0x4,0x808000,66⟩,
  ⟨[14,14,10],0x4,0x808000,67⟩,
  ⟨[14,14,11],0x4,0x808000,68⟩,
  ⟨[14,14,12],0x3,0x8000,69⟩,
  ⟨[14,14,13],0x1,0x0,70⟩,
  ⟨[14,14,14],0x1,0x0,71⟩,
  ⟨[15,9,8],0x5,0x20000000,35⟩,
  ⟨[15,9,9],0x5,0x20000000,36⟩,
  ⟨[15,10,7],0x5,0x20400000,37⟩,
  ⟨[15,10,8],0x5,0x20400000,38⟩,
  ⟨[15,10,9],0x5,0x20400000,39⟩,
  ⟨[15,10,10],0x5,0x20400000,40⟩,
  ⟨[15,11,7],0x5,0x20400000,42⟩,
  ⟨[15,11,8],0x5,0x20400000,43⟩,
  ⟨[15,11,9],0x5,0x40400000,44⟩,
  ⟨[15,11,10],0x4,0x400000,45⟩]
def gateData28 : Array RowGate := #[
  ⟨[15,11,11],0x4,0x400000,46⟩,
  ⟨[15,12,6],0x5,0x20400000,47⟩,
  ⟨[15,12,7],0x5,0x40400000,48⟩,
  ⟨[15,12,8],0x5,0x40400000,49⟩,
  ⟨[15,12,9],0x4,0x800000,50⟩,
  ⟨[15,12,10],0x4,0x400000,51⟩,
  ⟨[15,12,11],0x4,0x808000,52⟩,
  ⟨[15,12,12],0x1,0x0,53⟩,
  ⟨[15,13,6],0x5,0x40408000,54⟩,
  ⟨[15,13,7],0x5,0x40800000,55⟩,
  ⟨[15,13,8],0x4,0x800000,56⟩,
  ⟨[15,13,9],0x4,0x808000,57⟩,
  ⟨[15,13,10],0x4,0x808000,58⟩,
  ⟨[15,13,11],0x1,0x0,59⟩,
  ⟨[15,13,12],0x1,0x0,60⟩,
  ⟨[15,13,13],0x1,0x0,61⟩]
def gateData29 : Array RowGate := #[
  ⟨[15,14,5],0x5,0x342810000,62⟩,
  ⟨[15,14,6],0x5,0x140808000,63⟩,
  ⟨[15,14,7],0x4,0x810000,64⟩,
  ⟨[15,14,8],0x4,0x808000,65⟩,
  ⟨[15,14,9],0x4,0x808000,66⟩,
  ⟨[15,14,10],0x1,0x0,67⟩,
  ⟨[15,14,11],0x1,0x0,68⟩,
  ⟨[15,14,12],0x1,0x0,69⟩,
  ⟨[15,14,13],0x1,0x0,70⟩,
  ⟨[15,14,14],0x1,0x0,71⟩,
  ⟨[15,15,5],0x5,0x272810000,72⟩,
  ⟨[15,15,6],0x4,0x2810000,73⟩,
  ⟨[15,15,7],0x4,0x4e50000,74⟩,
  ⟨[15,15,8],0x4,0x2850000,75⟩,
  ⟨[15,15,9],0x1,0x0,76⟩,
  ⟨[15,15,10],0x1,0x0,77⟩]
def gateData30 : Array RowGate := #[
  ⟨[15,15,11],0x1,0x0,78⟩,
  ⟨[15,15,12],0x1,0x0,79⟩,
  ⟨[15,15,13],0x1,0x0,80⟩,
  ⟨[15,15,14],0x1,0x0,81⟩,
  ⟨[15,15,15],0x1,0x0,82⟩,
  ⟨[16,9,8],0x5,0x20000000,35⟩,
  ⟨[16,9,9],0x5,0x20000000,36⟩,
  ⟨[16,10,7],0x5,0x20400000,37⟩,
  ⟨[16,10,8],0x5,0x20400000,38⟩,
  ⟨[16,10,9],0x5,0x20400000,39⟩,
  ⟨[16,10,10],0x4,0x400000,40⟩,
  ⟨[16,11,7],0x5,0x40400000,42⟩,
  ⟨[16,11,8],0x5,0x20400000,43⟩,
  ⟨[16,11,9],0x4,0x400000,44⟩,
  ⟨[16,11,10],0x1,0x0,45⟩,
  ⟨[16,11,11],0x1,0x0,46⟩]
def gateData31 : Array RowGate := #[
  ⟨[16,12,6],0x5,0x40400000,47⟩,
  ⟨[16,12,7],0x5,0x40400000,48⟩,
  ⟨[16,12,8],0x4,0x400000,49⟩,
  ⟨[16,12,9],0x1,0x0,50⟩,
  ⟨[16,12,10],0x1,0x0,51⟩,
  ⟨[16,12,11],0x1,0x0,52⟩,
  ⟨[16,12,12],0x1,0x0,53⟩,
  ⟨[16,13,6],0x5,0x40408000,54⟩,
  ⟨[16,13,7],0x4,0x808000,55⟩,
  ⟨[16,13,8],0x1,0x0,56⟩,
  ⟨[16,13,9],0x1,0x0,57⟩,
  ⟨[16,13,10],0x1,0x0,58⟩,
  ⟨[16,13,11],0x1,0x0,59⟩,
  ⟨[16,13,12],0x1,0x0,60⟩,
  ⟨[16,13,13],0x1,0x0,61⟩,
  ⟨[16,14,5],0x1,0x0,62⟩]
def gateData32 : Array RowGate := #[
  ⟨[16,14,6],0x4,0x808000,63⟩,
  ⟨[16,14,7],0x1,0x0,64⟩,
  ⟨[16,14,8],0x1,0x0,65⟩,
  ⟨[16,14,9],0x1,0x0,66⟩,
  ⟨[16,14,10],0x1,0x0,67⟩,
  ⟨[16,14,11],0x1,0x0,68⟩,
  ⟨[16,14,12],0x1,0x0,69⟩,
  ⟨[16,14,13],0x1,0x0,70⟩,
  ⟨[16,14,14],0x1,0x0,71⟩,
  ⟨[16,15,5],0x4,0x2850000,72⟩,
  ⟨[16,15,6],0x1,0x0,73⟩,
  ⟨[16,15,7],0x1,0x0,74⟩,
  ⟨[16,15,8],0x1,0x0,75⟩,
  ⟨[16,15,9],0x1,0x0,76⟩,
  ⟨[16,15,10],0x1,0x0,77⟩,
  ⟨[16,15,11],0x1,0x0,78⟩]
def gateData33 : Array RowGate := #[
  ⟨[16,15,12],0x1,0x0,79⟩,
  ⟨[16,15,13],0x1,0x0,80⟩,
  ⟨[16,15,14],0x1,0x0,81⟩,
  ⟨[16,15,15],0x1,0x0,82⟩,
  ⟨[16,16,5],0x1,0x0,83⟩,
  ⟨[16,16,6],0x1,0x0,84⟩,
  ⟨[16,16,7],0x1,0x0,85⟩,
  ⟨[16,16,8],0x1,0x0,86⟩,
  ⟨[16,16,9],0x1,0x0,87⟩,
  ⟨[16,16,10],0x1,0x0,88⟩,
  ⟨[16,16,11],0x1,0x0,89⟩,
  ⟨[16,16,12],0x1,0x0,90⟩,
  ⟨[16,16,13],0x1,0x0,91⟩,
  ⟨[16,16,14],0x1,0x0,92⟩,
  ⟨[16,16,15],0x1,0x0,93⟩,
  ⟨[16,16,16],0x1,0x0,94⟩]
def gateData34 : Array RowGate := #[
  ⟨[16,16,17],0x2,0x100,95⟩,
  ⟨[17,9,8],0x5,0x20000000,35⟩,
  ⟨[17,9,9],0x1,0x0,36⟩,
  ⟨[17,10,7],0x5,0x20400000,37⟩,
  ⟨[17,10,8],0x1,0x0,38⟩,
  ⟨[17,10,9],0x1,0x0,39⟩,
  ⟨[17,10,10],0x1,0x0,40⟩,
  ⟨[17,11,7],0x1,0x0,42⟩,
  ⟨[17,11,8],0x1,0x0,43⟩,
  ⟨[17,11,9],0x1,0x0,44⟩,
  ⟨[17,11,10],0x1,0x0,45⟩,
  ⟨[17,11,11],0x1,0x0,46⟩,
  ⟨[17,12,6],0x1,0x0,47⟩,
  ⟨[17,12,7],0x1,0x0,48⟩,
  ⟨[17,12,8],0x1,0x0,49⟩,
  ⟨[17,12,9],0x1,0x0,50⟩]
def gateData35 : Array RowGate := #[
  ⟨[17,12,10],0x1,0x0,51⟩,
  ⟨[17,12,11],0x1,0x0,52⟩,
  ⟨[17,12,12],0x1,0x0,53⟩,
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
def gateData36 : Array RowGate := #[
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
  ⟨[17,15,14],0x1,0x0,81⟩,
  ⟨[17,15,15],0x1,0x0,82⟩]
def gateData37 : Array RowGate := #[
  ⟨[17,16,5],0x1,0x0,83⟩,
  ⟨[17,16,6],0x1,0x0,84⟩,
  ⟨[17,16,7],0x1,0x0,85⟩,
  ⟨[17,16,8],0x1,0x0,86⟩,
  ⟨[17,16,9],0x1,0x0,87⟩,
  ⟨[17,16,10],0x1,0x0,88⟩,
  ⟨[17,16,11],0x1,0x0,89⟩,
  ⟨[17,16,12],0x1,0x0,90⟩,
  ⟨[17,16,13],0x1,0x0,91⟩,
  ⟨[17,16,14],0x1,0x0,92⟩,
  ⟨[17,16,15],0x1,0x0,93⟩,
  ⟨[17,16,16],0x1,0x0,94⟩,
  ⟨[17,17,4],0x1,0x0,96⟩,
  ⟨[17,17,5],0x1,0x0,97⟩,
  ⟨[17,17,6],0x1,0x0,98⟩,
  ⟨[17,17,7],0x1,0x0,99⟩]
def gateData38 : Array RowGate := #[
  ⟨[17,17,8],0x1,0x0,100⟩,
  ⟨[17,17,9],0x1,0x0,101⟩,
  ⟨[17,17,10],0x1,0x0,102⟩,
  ⟨[17,17,11],0x1,0x0,103⟩,
  ⟨[17,17,12],0x1,0x0,104⟩,
  ⟨[17,17,13],0x1,0x0,105⟩,
  ⟨[17,17,14],0x1,0x0,106⟩,
  ⟨[17,17,15],0x1,0x0,107⟩,
  ⟨[17,17,16],0x1,0x0,108⟩,
  ⟨[17,17,17],0x1,0x0,109⟩,
  ⟨[18,9,8],0x1,0x0,35⟩,
  ⟨[18,9,9],0x1,0x0,36⟩,
  ⟨[18,10,7],0x1,0x0,37⟩,
  ⟨[18,10,8],0x1,0x0,38⟩,
  ⟨[18,10,9],0x1,0x0,39⟩,
  ⟨[18,10,10],0x1,0x0,40⟩]
def gateData39 : Array RowGate := #[
  ⟨[18,11,7],0x1,0x0,42⟩,
  ⟨[18,11,8],0x1,0x0,43⟩,
  ⟨[18,11,9],0x1,0x0,44⟩,
  ⟨[18,11,10],0x1,0x0,45⟩,
  ⟨[18,11,11],0x1,0x0,46⟩,
  ⟨[18,12,6],0x1,0x0,47⟩,
  ⟨[18,12,7],0x1,0x0,48⟩,
  ⟨[18,12,8],0x1,0x0,49⟩,
  ⟨[18,12,9],0x1,0x0,50⟩,
  ⟨[18,12,10],0x1,0x0,51⟩,
  ⟨[18,12,11],0x1,0x0,52⟩,
  ⟨[18,12,12],0x1,0x0,53⟩,
  ⟨[18,13,6],0x1,0x0,54⟩,
  ⟨[18,13,7],0x1,0x0,55⟩,
  ⟨[18,13,8],0x1,0x0,56⟩,
  ⟨[18,13,9],0x1,0x0,57⟩]
def gateData40 : Array RowGate := #[
  ⟨[18,13,10],0x1,0x0,58⟩,
  ⟨[18,13,11],0x1,0x0,59⟩,
  ⟨[18,13,12],0x1,0x0,60⟩,
  ⟨[18,13,13],0x1,0x0,61⟩,
  ⟨[18,14,5],0x1,0x0,62⟩,
  ⟨[18,14,6],0x1,0x0,63⟩,
  ⟨[18,14,7],0x1,0x0,64⟩,
  ⟨[18,14,8],0x1,0x0,65⟩,
  ⟨[18,14,9],0x1,0x0,66⟩,
  ⟨[18,14,10],0x1,0x0,67⟩,
  ⟨[18,14,11],0x1,0x0,68⟩,
  ⟨[18,14,12],0x1,0x0,69⟩,
  ⟨[18,14,13],0x1,0x0,70⟩,
  ⟨[18,14,14],0x1,0x0,71⟩,
  ⟨[18,15,5],0x1,0x0,72⟩,
  ⟨[18,15,6],0x1,0x0,73⟩]
def gateData41 : Array RowGate := #[
  ⟨[18,15,7],0x1,0x0,74⟩,
  ⟨[18,15,8],0x1,0x0,75⟩,
  ⟨[18,15,9],0x1,0x0,76⟩,
  ⟨[18,15,10],0x1,0x0,77⟩,
  ⟨[18,15,11],0x1,0x0,78⟩,
  ⟨[18,15,12],0x1,0x0,79⟩,
  ⟨[18,15,13],0x1,0x0,80⟩,
  ⟨[18,15,14],0x1,0x0,81⟩,
  ⟨[18,15,15],0x1,0x0,82⟩,
  ⟨[18,16,5],0x1,0x0,83⟩,
  ⟨[18,16,6],0x1,0x0,84⟩,
  ⟨[18,16,7],0x1,0x0,85⟩,
  ⟨[18,16,8],0x1,0x0,86⟩,
  ⟨[18,16,9],0x1,0x0,87⟩,
  ⟨[18,16,10],0x1,0x0,88⟩,
  ⟨[18,16,11],0x1,0x0,89⟩]
def gateData42 : Array RowGate := #[
  ⟨[18,16,12],0x1,0x0,90⟩,
  ⟨[18,16,13],0x1,0x0,91⟩,
  ⟨[18,16,14],0x1,0x0,92⟩,
  ⟨[18,16,15],0x1,0x0,93⟩,
  ⟨[18,16,16],0x1,0x0,94⟩,
  ⟨[18,17,4],0x1,0x0,96⟩,
  ⟨[18,17,5],0x1,0x0,97⟩,
  ⟨[18,17,6],0x1,0x0,98⟩,
  ⟨[18,17,7],0x1,0x0,99⟩,
  ⟨[18,17,8],0x1,0x0,100⟩,
  ⟨[18,17,9],0x1,0x0,101⟩,
  ⟨[18,17,10],0x1,0x0,102⟩,
  ⟨[18,17,11],0x1,0x0,103⟩,
  ⟨[18,17,12],0x1,0x0,104⟩,
  ⟨[18,17,13],0x1,0x0,105⟩,
  ⟨[18,17,14],0x1,0x0,106⟩]
def gateData43 : Array RowGate := #[
  ⟨[18,17,15],0x1,0x0,107⟩,
  ⟨[18,18,4],0x1,0x0,110⟩,
  ⟨[18,18,5],0x1,0x0,111⟩,
  ⟨[18,18,6],0x1,0x0,112⟩,
  ⟨[18,18,7],0x1,0x0,113⟩,
  ⟨[18,18,8],0x1,0x0,114⟩,
  ⟨[18,18,9],0x1,0x0,115⟩,
  ⟨[18,18,10],0x1,0x0,116⟩,
  ⟨[18,18,11],0x1,0x0,117⟩,
  ⟨[18,18,12],0x1,0x0,118⟩,
  ⟨[18,18,13],0x1,0x0,119⟩,
  ⟨[18,18,14],0x1,0x0,120⟩,
  ⟨[19,9,8],0x1,0x0,35⟩,
  ⟨[19,9,9],0x1,0x0,36⟩,
  ⟨[19,10,7],0x1,0x0,37⟩,
  ⟨[19,10,8],0x1,0x0,38⟩]
def gateData44 : Array RowGate := #[
  ⟨[19,10,9],0x1,0x0,39⟩,
  ⟨[19,10,10],0x1,0x0,40⟩,
  ⟨[19,11,7],0x1,0x0,42⟩,
  ⟨[19,11,8],0x1,0x0,43⟩,
  ⟨[19,11,9],0x1,0x0,44⟩,
  ⟨[19,11,10],0x1,0x0,45⟩,
  ⟨[19,11,11],0x1,0x0,46⟩,
  ⟨[19,12,6],0x1,0x0,47⟩,
  ⟨[19,12,7],0x1,0x0,48⟩,
  ⟨[19,12,8],0x1,0x0,49⟩,
  ⟨[19,12,9],0x1,0x0,50⟩,
  ⟨[19,12,10],0x1,0x0,51⟩,
  ⟨[19,12,11],0x1,0x0,52⟩,
  ⟨[19,12,12],0x1,0x0,53⟩,
  ⟨[19,13,6],0x1,0x0,54⟩,
  ⟨[19,13,7],0x1,0x0,55⟩]
def gateData45 : Array RowGate := #[
  ⟨[19,13,8],0x1,0x0,56⟩,
  ⟨[19,13,9],0x1,0x0,57⟩,
  ⟨[19,13,10],0x1,0x0,58⟩,
  ⟨[19,13,11],0x1,0x0,59⟩,
  ⟨[19,13,12],0x1,0x0,60⟩,
  ⟨[19,13,13],0x1,0x0,61⟩,
  ⟨[19,14,5],0x1,0x0,62⟩,
  ⟨[19,14,6],0x1,0x0,63⟩,
  ⟨[19,14,7],0x1,0x0,64⟩,
  ⟨[19,14,8],0x1,0x0,65⟩,
  ⟨[19,14,9],0x1,0x0,66⟩,
  ⟨[19,14,10],0x1,0x0,67⟩,
  ⟨[19,14,11],0x1,0x0,68⟩,
  ⟨[19,14,12],0x1,0x0,69⟩,
  ⟨[19,14,13],0x1,0x0,70⟩,
  ⟨[19,14,14],0x1,0x0,71⟩]
def gateData46 : Array RowGate := #[
  ⟨[19,15,5],0x1,0x0,72⟩,
  ⟨[19,15,6],0x1,0x0,73⟩,
  ⟨[19,15,7],0x1,0x0,74⟩,
  ⟨[19,15,8],0x1,0x0,75⟩,
  ⟨[19,15,9],0x1,0x0,76⟩,
  ⟨[19,15,10],0x1,0x0,77⟩,
  ⟨[19,15,11],0x1,0x0,78⟩,
  ⟨[19,15,12],0x1,0x0,79⟩,
  ⟨[19,15,13],0x1,0x0,80⟩,
  ⟨[19,15,14],0x1,0x0,81⟩,
  ⟨[19,15,15],0x1,0x0,82⟩,
  ⟨[19,16,5],0x1,0x0,83⟩,
  ⟨[19,16,6],0x1,0x0,84⟩,
  ⟨[19,16,7],0x1,0x0,85⟩,
  ⟨[19,16,8],0x1,0x0,86⟩,
  ⟨[19,16,9],0x1,0x0,87⟩]
def gateData47 : Array RowGate := #[
  ⟨[19,16,10],0x1,0x0,88⟩,
  ⟨[19,16,11],0x1,0x0,89⟩,
  ⟨[19,16,12],0x1,0x0,90⟩,
  ⟨[19,16,13],0x1,0x0,91⟩,
  ⟨[19,16,14],0x1,0x0,92⟩,
  ⟨[19,17,4],0x1,0x0,96⟩,
  ⟨[19,17,5],0x1,0x0,97⟩,
  ⟨[19,17,6],0x1,0x0,98⟩,
  ⟨[19,17,7],0x1,0x0,99⟩,
  ⟨[19,17,8],0x1,0x0,100⟩,
  ⟨[19,17,9],0x1,0x0,101⟩,
  ⟨[19,17,10],0x1,0x0,102⟩,
  ⟨[19,17,11],0x1,0x0,103⟩,
  ⟨[19,17,12],0x1,0x0,104⟩,
  ⟨[19,17,13],0x1,0x0,105⟩,
  ⟨[19,18,4],0x1,0x0,110⟩]
def gateData48 : Array RowGate := #[
  ⟨[19,18,5],0x1,0x0,111⟩,
  ⟨[19,18,6],0x1,0x0,112⟩,
  ⟨[19,18,7],0x1,0x0,113⟩,
  ⟨[19,18,8],0x1,0x0,114⟩,
  ⟨[19,18,9],0x1,0x0,115⟩,
  ⟨[19,18,10],0x1,0x0,116⟩,
  ⟨[19,18,11],0x1,0x0,117⟩,
  ⟨[19,18,12],0x1,0x0,118⟩,
  ⟨[19,19,4],0x1,0x0,125⟩,
  ⟨[19,19,5],0x1,0x0,126⟩,
  ⟨[19,19,6],0x1,0x0,127⟩,
  ⟨[19,19,7],0x1,0x0,128⟩,
  ⟨[19,19,8],0x1,0x0,129⟩,
  ⟨[19,19,9],0x1,0x0,130⟩,
  ⟨[19,19,10],0x1,0x0,131⟩,
  ⟨[19,19,11],0x1,0x0,132⟩]
def gateData49 : Array RowGate := #[
  ⟨[20,9,8],0x1,0x0,35⟩,
  ⟨[20,9,9],0x1,0x0,36⟩,
  ⟨[20,10,7],0x1,0x0,37⟩,
  ⟨[20,10,8],0x1,0x0,38⟩,
  ⟨[20,10,9],0x1,0x0,39⟩,
  ⟨[20,10,10],0x1,0x0,40⟩,
  ⟨[20,11,7],0x1,0x0,42⟩,
  ⟨[20,11,8],0x1,0x0,43⟩,
  ⟨[20,11,9],0x1,0x0,44⟩,
  ⟨[20,11,10],0x1,0x0,45⟩,
  ⟨[20,11,11],0x1,0x0,46⟩,
  ⟨[20,12,6],0x1,0x0,47⟩,
  ⟨[20,12,7],0x1,0x0,48⟩,
  ⟨[20,12,8],0x1,0x0,49⟩,
  ⟨[20,12,9],0x1,0x0,50⟩,
  ⟨[20,12,10],0x1,0x0,51⟩]
def gateData50 : Array RowGate := #[
  ⟨[20,12,11],0x1,0x0,52⟩,
  ⟨[20,12,12],0x1,0x0,53⟩,
  ⟨[20,13,6],0x1,0x0,54⟩,
  ⟨[20,13,7],0x1,0x0,55⟩,
  ⟨[20,13,8],0x1,0x0,56⟩,
  ⟨[20,13,9],0x1,0x0,57⟩,
  ⟨[20,13,10],0x1,0x0,58⟩,
  ⟨[20,13,11],0x1,0x0,59⟩,
  ⟨[20,13,12],0x1,0x0,60⟩,
  ⟨[20,13,13],0x1,0x0,61⟩,
  ⟨[20,14,5],0x1,0x0,62⟩,
  ⟨[20,14,6],0x1,0x0,63⟩,
  ⟨[20,14,7],0x1,0x0,64⟩,
  ⟨[20,14,8],0x1,0x0,65⟩,
  ⟨[20,14,9],0x1,0x0,66⟩,
  ⟨[20,14,10],0x1,0x0,67⟩]
def gateData51 : Array RowGate := #[
  ⟨[20,14,11],0x1,0x0,68⟩,
  ⟨[20,14,12],0x1,0x0,69⟩,
  ⟨[20,14,13],0x1,0x0,70⟩,
  ⟨[20,14,14],0x1,0x0,71⟩,
  ⟨[20,15,5],0x1,0x0,72⟩,
  ⟨[20,15,6],0x1,0x0,73⟩,
  ⟨[20,15,7],0x1,0x0,74⟩,
  ⟨[20,15,8],0x1,0x0,75⟩,
  ⟨[20,15,9],0x1,0x0,76⟩,
  ⟨[20,15,10],0x1,0x0,77⟩,
  ⟨[20,15,11],0x1,0x0,78⟩,
  ⟨[20,15,12],0x1,0x0,79⟩,
  ⟨[20,15,13],0x1,0x0,80⟩,
  ⟨[20,16,5],0x1,0x0,83⟩,
  ⟨[20,16,6],0x1,0x0,84⟩,
  ⟨[20,16,7],0x1,0x0,85⟩]
def gateData52 : Array RowGate := #[
  ⟨[20,16,8],0x1,0x0,86⟩,
  ⟨[20,16,9],0x1,0x0,87⟩,
  ⟨[20,16,10],0x1,0x0,88⟩,
  ⟨[20,16,11],0x1,0x0,89⟩,
  ⟨[20,16,12],0x1,0x0,90⟩,
  ⟨[20,17,4],0x1,0x0,96⟩,
  ⟨[20,17,5],0x1,0x0,97⟩,
  ⟨[20,17,6],0x1,0x0,98⟩,
  ⟨[20,17,7],0x1,0x0,99⟩,
  ⟨[20,17,8],0x1,0x0,100⟩,
  ⟨[20,17,9],0x1,0x0,101⟩,
  ⟨[20,17,10],0x1,0x0,102⟩,
  ⟨[20,17,11],0x1,0x0,103⟩,
  ⟨[20,18,4],0x1,0x0,110⟩,
  ⟨[20,18,5],0x1,0x0,111⟩,
  ⟨[20,18,6],0x1,0x0,112⟩]
def gateData53 : Array RowGate := #[
  ⟨[20,18,7],0x1,0x0,113⟩,
  ⟨[20,18,8],0x1,0x0,114⟩,
  ⟨[20,18,9],0x1,0x0,115⟩,
  ⟨[20,18,10],0x1,0x0,116⟩,
  ⟨[20,19,4],0x1,0x0,125⟩,
  ⟨[20,19,5],0x1,0x0,126⟩,
  ⟨[20,19,6],0x1,0x0,127⟩,
  ⟨[20,19,7],0x1,0x0,128⟩,
  ⟨[20,19,8],0x1,0x0,129⟩,
  ⟨[20,19,9],0x1,0x0,130⟩,
  ⟨[20,20,4],0x1,0x0,141⟩,
  ⟨[20,20,5],0x1,0x0,142⟩,
  ⟨[20,20,6],0x1,0x0,143⟩,
  ⟨[20,20,7],0x1,0x0,144⟩,
  ⟨[20,20,8],0x1,0x0,145⟩,
  ⟨[21,9,8],0x1,0x0,35⟩]
def gateData54 : Array RowGate := #[
  ⟨[21,9,9],0x1,0x0,36⟩,
  ⟨[21,10,7],0x1,0x0,37⟩,
  ⟨[21,10,8],0x1,0x0,38⟩,
  ⟨[21,10,9],0x1,0x0,39⟩,
  ⟨[21,10,10],0x1,0x0,40⟩,
  ⟨[21,11,7],0x1,0x0,42⟩,
  ⟨[21,11,8],0x1,0x0,43⟩,
  ⟨[21,11,9],0x1,0x0,44⟩,
  ⟨[21,11,10],0x1,0x0,45⟩,
  ⟨[21,11,11],0x1,0x0,46⟩,
  ⟨[21,12,6],0x1,0x0,47⟩,
  ⟨[21,12,7],0x1,0x0,48⟩,
  ⟨[21,12,8],0x1,0x0,49⟩,
  ⟨[21,12,9],0x1,0x0,50⟩,
  ⟨[21,12,10],0x1,0x0,51⟩,
  ⟨[21,12,11],0x1,0x0,52⟩]
def gateData55 : Array RowGate := #[
  ⟨[21,12,12],0x1,0x0,53⟩,
  ⟨[21,13,6],0x1,0x0,54⟩,
  ⟨[21,13,7],0x1,0x0,55⟩,
  ⟨[21,13,8],0x1,0x0,56⟩,
  ⟨[21,13,9],0x1,0x0,57⟩,
  ⟨[21,13,10],0x1,0x0,58⟩,
  ⟨[21,13,11],0x1,0x0,59⟩,
  ⟨[21,13,12],0x1,0x0,60⟩,
  ⟨[21,13,13],0x1,0x0,61⟩,
  ⟨[21,14,5],0x1,0x0,62⟩,
  ⟨[21,14,6],0x1,0x0,63⟩,
  ⟨[21,14,7],0x1,0x0,64⟩,
  ⟨[21,14,8],0x1,0x0,65⟩,
  ⟨[21,14,9],0x1,0x0,66⟩,
  ⟨[21,14,10],0x1,0x0,67⟩,
  ⟨[21,14,11],0x1,0x0,68⟩]
def gateData56 : Array RowGate := #[
  ⟨[21,14,12],0x1,0x0,69⟩,
  ⟨[21,15,5],0x1,0x0,72⟩,
  ⟨[21,15,6],0x1,0x0,73⟩,
  ⟨[21,15,7],0x1,0x0,74⟩,
  ⟨[21,15,8],0x1,0x0,75⟩,
  ⟨[21,15,9],0x1,0x0,76⟩,
  ⟨[21,15,10],0x1,0x0,77⟩,
  ⟨[21,15,11],0x1,0x0,78⟩,
  ⟨[21,16,5],0x1,0x0,83⟩,
  ⟨[21,16,6],0x1,0x0,84⟩,
  ⟨[21,16,7],0x1,0x0,85⟩,
  ⟨[21,16,8],0x1,0x0,86⟩,
  ⟨[21,16,9],0x1,0x0,87⟩,
  ⟨[21,16,10],0x1,0x0,88⟩,
  ⟨[21,17,4],0x1,0x0,96⟩,
  ⟨[21,17,5],0x1,0x0,97⟩]
def gateData57 : Array RowGate := #[
  ⟨[21,17,6],0x1,0x0,98⟩,
  ⟨[21,17,7],0x1,0x0,99⟩,
  ⟨[21,17,8],0x1,0x0,100⟩,
  ⟨[21,17,9],0x1,0x0,101⟩,
  ⟨[21,18,4],0x1,0x0,110⟩,
  ⟨[21,18,5],0x1,0x0,111⟩,
  ⟨[21,18,6],0x1,0x0,112⟩,
  ⟨[21,18,7],0x1,0x0,113⟩,
  ⟨[21,18,8],0x1,0x0,114⟩,
  ⟨[21,19,4],0x1,0x0,125⟩,
  ⟨[21,19,5],0x1,0x0,126⟩,
  ⟨[21,19,6],0x1,0x0,127⟩,
  ⟨[21,19,7],0x1,0x0,128⟩,
  ⟨[21,20,4],0x1,0x0,141⟩,
  ⟨[21,20,5],0x1,0x0,142⟩,
  ⟨[21,20,6],0x1,0x0,143⟩]
def gateData58 : Array RowGate := #[
  ⟨[21,21,4],0x1,0x0,158⟩,
  ⟨[21,21,5],0x1,0x0,159⟩,
  ⟨[22,9,8],0x1,0x0,35⟩,
  ⟨[22,9,9],0x1,0x0,36⟩,
  ⟨[22,10,7],0x1,0x0,37⟩,
  ⟨[22,10,8],0x1,0x0,38⟩,
  ⟨[22,10,9],0x1,0x0,39⟩,
  ⟨[22,10,10],0x1,0x0,40⟩,
  ⟨[22,11,7],0x1,0x0,42⟩,
  ⟨[22,11,8],0x1,0x0,43⟩,
  ⟨[22,11,9],0x1,0x0,44⟩,
  ⟨[22,11,10],0x1,0x0,45⟩,
  ⟨[22,11,11],0x1,0x0,46⟩,
  ⟨[22,12,6],0x1,0x0,47⟩,
  ⟨[22,12,7],0x1,0x0,48⟩,
  ⟨[22,12,8],0x1,0x0,49⟩]
def gateData59 : Array RowGate := #[
  ⟨[22,12,9],0x1,0x0,50⟩,
  ⟨[22,12,10],0x1,0x0,51⟩,
  ⟨[22,12,11],0x1,0x0,52⟩,
  ⟨[22,12,12],0x1,0x0,53⟩,
  ⟨[22,13,6],0x1,0x0,54⟩,
  ⟨[22,13,7],0x1,0x0,55⟩,
  ⟨[22,13,8],0x1,0x0,56⟩,
  ⟨[22,13,9],0x1,0x0,57⟩,
  ⟨[22,13,10],0x1,0x0,58⟩,
  ⟨[22,13,11],0x1,0x0,59⟩,
  ⟨[22,14,5],0x1,0x0,62⟩,
  ⟨[22,14,6],0x1,0x0,63⟩,
  ⟨[22,14,7],0x1,0x0,64⟩,
  ⟨[22,14,8],0x1,0x0,65⟩,
  ⟨[22,14,9],0x1,0x0,66⟩,
  ⟨[22,14,10],0x1,0x0,67⟩]
def gateData60 : Array RowGate := #[
  ⟨[22,15,5],0x1,0x0,72⟩,
  ⟨[22,15,6],0x1,0x0,73⟩,
  ⟨[22,15,7],0x1,0x0,74⟩,
  ⟨[22,15,8],0x1,0x0,75⟩,
  ⟨[22,15,9],0x1,0x0,76⟩,
  ⟨[22,16,5],0x1,0x0,83⟩,
  ⟨[22,16,6],0x1,0x0,84⟩,
  ⟨[22,16,7],0x1,0x0,85⟩,
  ⟨[22,16,8],0x1,0x0,86⟩,
  ⟨[22,17,4],0x1,0x0,96⟩,
  ⟨[22,17,5],0x1,0x0,97⟩,
  ⟨[22,17,6],0x1,0x0,98⟩,
  ⟨[22,17,7],0x1,0x0,99⟩,
  ⟨[22,18,4],0x1,0x0,110⟩,
  ⟨[22,18,5],0x1,0x0,111⟩,
  ⟨[22,18,6],0x1,0x0,112⟩]
def gateData61 : Array RowGate := #[
  ⟨[22,19,4],0x1,0x0,125⟩,
  ⟨[22,19,5],0x1,0x0,126⟩,
  ⟨[22,20,4],0x1,0x0,141⟩,
  ⟨[23,9,8],0x1,0x0,35⟩,
  ⟨[23,9,9],0x1,0x0,36⟩,
  ⟨[23,10,7],0x1,0x0,37⟩,
  ⟨[23,10,8],0x1,0x0,38⟩,
  ⟨[23,10,9],0x1,0x0,39⟩,
  ⟨[23,10,10],0x1,0x0,40⟩,
  ⟨[23,11,7],0x1,0x0,42⟩,
  ⟨[23,11,8],0x1,0x0,43⟩,
  ⟨[23,11,9],0x1,0x0,44⟩,
  ⟨[23,11,10],0x1,0x0,45⟩,
  ⟨[23,11,11],0x1,0x0,46⟩,
  ⟨[23,12,6],0x1,0x0,47⟩,
  ⟨[23,12,7],0x1,0x0,48⟩]
def gateData62 : Array RowGate := #[
  ⟨[23,12,8],0x1,0x0,49⟩,
  ⟨[23,12,9],0x1,0x0,50⟩,
  ⟨[23,12,10],0x1,0x0,51⟩,
  ⟨[23,13,6],0x1,0x0,54⟩,
  ⟨[23,13,7],0x1,0x0,55⟩,
  ⟨[23,13,8],0x1,0x0,56⟩,
  ⟨[23,13,9],0x1,0x0,57⟩,
  ⟨[23,14,5],0x1,0x0,62⟩,
  ⟨[23,14,6],0x1,0x0,63⟩,
  ⟨[23,14,7],0x1,0x0,64⟩,
  ⟨[23,14,8],0x1,0x0,65⟩,
  ⟨[23,15,5],0x1,0x0,72⟩,
  ⟨[23,15,6],0x1,0x0,73⟩,
  ⟨[23,15,7],0x1,0x0,74⟩,
  ⟨[23,16,5],0x1,0x0,83⟩,
  ⟨[23,16,6],0x1,0x0,84⟩]
def gateData63 : Array RowGate := #[
  ⟨[23,17,4],0x1,0x0,96⟩,
  ⟨[23,17,5],0x1,0x0,97⟩,
  ⟨[23,18,4],0x1,0x0,110⟩,
  ⟨[23,23,22],0x1,0x0,214⟩,
  ⟨[24,9,8],0x1,0x0,35⟩,
  ⟨[24,9,9],0x1,0x0,36⟩,
  ⟨[24,10,7],0x1,0x0,37⟩,
  ⟨[24,10,8],0x1,0x0,38⟩,
  ⟨[24,10,9],0x1,0x0,39⟩,
  ⟨[24,10,10],0x1,0x0,40⟩,
  ⟨[24,11,7],0x1,0x0,42⟩,
  ⟨[24,11,8],0x1,0x0,43⟩,
  ⟨[24,11,9],0x1,0x0,44⟩,
  ⟨[24,12,6],0x1,0x0,47⟩,
  ⟨[24,12,7],0x1,0x0,48⟩,
  ⟨[24,12,8],0x1,0x0,49⟩]
def gateData64 : Array RowGate := #[
  ⟨[24,13,6],0x1,0x0,54⟩,
  ⟨[24,13,7],0x1,0x0,55⟩,
  ⟨[24,14,5],0x1,0x0,62⟩,
  ⟨[24,14,6],0x1,0x0,63⟩,
  ⟨[24,15,5],0x1,0x0,72⟩,
  ⟨[24,22,22],0x1,0x0,194⟩,
  ⟨[24,23,21],0x1,0x0,213⟩,
  ⟨[24,24,20],0x1,0x0,232⟩,
  ⟨[25,9,8],0x1,0x0,35⟩,
  ⟨[25,9,9],0x1,0x0,36⟩,
  ⟨[25,10,7],0x1,0x0,37⟩,
  ⟨[25,10,8],0x1,0x0,38⟩,
  ⟨[25,11,7],0x1,0x0,42⟩,
  ⟨[25,12,6],0x1,0x0,47⟩,
  ⟨[25,22,21],0x1,0x0,193⟩,
  ⟨[25,23,20],0x1,0x0,212⟩]
def gateData65 : Array RowGate := #[
  ⟨[25,24,19],0x1,0x0,231⟩,
  ⟨[25,25,18],0x1,0x0,248⟩,
  ⟨[26,21,21],0x1,0x0,175⟩,
  ⟨[26,22,20],0x1,0x0,192⟩,
  ⟨[26,23,19],0x1,0x0,211⟩,
  ⟨[26,24,18],0x1,0x0,230⟩,
  ⟨[26,25,17],0x1,0x0,247⟩,
  ⟨[26,26,16],0x1,0x0,262⟩,
  ⟨[27,21,20],0x1,0x0,174⟩,
  ⟨[27,22,19],0x1,0x0,191⟩,
  ⟨[27,23,18],0x1,0x0,210⟩,
  ⟨[27,24,17],0x1,0x0,229⟩,
  ⟨[27,25,16],0x1,0x0,246⟩,
  ⟨[27,26,15],0x1,0x0,261⟩,
  ⟨[27,27,14],0x1,0x0,274⟩,
  ⟨[28,20,20],0x1,0x0,157⟩]
def gateData66 : Array RowGate := #[
  ⟨[28,21,19],0x1,0x0,173⟩,
  ⟨[28,22,18],0x1,0x0,190⟩,
  ⟨[28,23,17],0x1,0x0,209⟩,
  ⟨[28,24,16],0x1,0x0,228⟩,
  ⟨[28,25,15],0x1,0x0,245⟩,
  ⟨[28,26,14],0x1,0x0,260⟩,
  ⟨[28,27,13],0x1,0x0,273⟩,
  ⟨[28,28,12],0x1,0x0,284⟩,
  ⟨[29,20,19],0x1,0x0,156⟩,
  ⟨[29,21,18],0x1,0x0,172⟩,
  ⟨[29,22,17],0x1,0x0,189⟩,
  ⟨[29,23,16],0x1,0x0,208⟩,
  ⟨[29,24,15],0x1,0x0,227⟩,
  ⟨[29,25,14],0x1,0x0,244⟩,
  ⟨[29,26,13],0x1,0x0,259⟩,
  ⟨[29,27,12],0x1,0x0,272⟩]
def gateData67 : Array RowGate := #[
  ⟨[29,28,11],0x1,0x0,283⟩,
  ⟨[29,29,10],0x1,0x0,292⟩,
  ⟨[30,19,19],0x1,0x0,140⟩,
  ⟨[30,20,18],0x1,0x0,155⟩,
  ⟨[30,21,17],0x1,0x0,171⟩,
  ⟨[30,22,16],0x1,0x0,188⟩,
  ⟨[30,23,15],0x1,0x0,207⟩,
  ⟨[30,24,14],0x1,0x0,226⟩,
  ⟨[30,25,13],0x1,0x0,243⟩,
  ⟨[30,26,12],0x1,0x0,258⟩,
  ⟨[30,27,11],0x1,0x0,271⟩,
  ⟨[30,28,10],0x1,0x0,282⟩,
  ⟨[30,29,9],0x1,0x0,291⟩,
  ⟨[30,30,8],0x1,0x0,298⟩,
  ⟨[31,19,18],0x1,0x0,139⟩,
  ⟨[31,20,17],0x1,0x0,154⟩]
def gateData68 : Array RowGate := #[
  ⟨[31,21,16],0x1,0x0,170⟩,
  ⟨[31,22,15],0x1,0x0,187⟩,
  ⟨[31,23,14],0x1,0x0,206⟩,
  ⟨[31,24,13],0x1,0x0,225⟩,
  ⟨[31,25,12],0x1,0x0,242⟩,
  ⟨[31,26,11],0x1,0x0,257⟩,
  ⟨[31,27,10],0x1,0x0,270⟩,
  ⟨[31,28,9],0x1,0x0,281⟩,
  ⟨[31,29,8],0x1,0x0,290⟩,
  ⟨[31,30,7],0x1,0x0,297⟩,
  ⟨[31,31,6],0x1,0x0,302⟩,
  ⟨[32,18,18],0x1,0x0,124⟩,
  ⟨[32,19,17],0x1,0x0,138⟩,
  ⟨[32,20,16],0x1,0x0,153⟩,
  ⟨[32,21,15],0x1,0x0,169⟩,
  ⟨[32,22,14],0x1,0x0,186⟩]
def gateData69 : Array RowGate := #[
  ⟨[32,23,13],0x1,0x0,205⟩,
  ⟨[32,24,12],0x1,0x0,224⟩,
  ⟨[32,25,11],0x1,0x0,241⟩,
  ⟨[32,26,10],0x1,0x0,256⟩,
  ⟨[32,27,9],0x1,0x0,269⟩,
  ⟨[32,28,8],0x1,0x0,280⟩,
  ⟨[32,29,7],0x1,0x0,289⟩,
  ⟨[32,30,6],0x1,0x0,296⟩,
  ⟨[32,31,5],0x1,0x0,301⟩,
  ⟨[32,32,4],0x1,0x0,304⟩,
  ⟨[33,18,17],0x1,0x0,123⟩,
  ⟨[33,19,16],0x1,0x0,137⟩,
  ⟨[33,20,15],0x1,0x0,152⟩,
  ⟨[33,21,14],0x1,0x0,168⟩,
  ⟨[33,22,13],0x1,0x0,185⟩,
  ⟨[33,23,12],0x1,0x0,204⟩]
def gateData70 : Array RowGate := #[
  ⟨[33,24,11],0x1,0x0,223⟩,
  ⟨[33,25,10],0x1,0x0,240⟩,
  ⟨[33,26,9],0x1,0x0,255⟩,
  ⟨[33,27,8],0x1,0x0,268⟩,
  ⟨[33,28,7],0x1,0x0,279⟩,
  ⟨[33,29,6],0x1,0x0,288⟩,
  ⟨[33,30,5],0x1,0x0,295⟩,
  ⟨[33,31,4],0x1,0x0,300⟩,
  ⟨[33,32,3],0x1,0x0,303⟩,
  ⟨[34,17,17],0x1,0x0,109⟩,
  ⟨[34,18,16],0x1,0x0,122⟩,
  ⟨[34,19,15],0x1,0x0,136⟩,
  ⟨[34,20,14],0x1,0x0,151⟩,
  ⟨[34,21,13],0x1,0x0,167⟩,
  ⟨[34,22,12],0x1,0x0,184⟩,
  ⟨[34,23,11],0x1,0x0,203⟩]
def gateData71 : Array RowGate := #[
  ⟨[34,24,10],0x1,0x0,222⟩,
  ⟨[34,25,9],0x1,0x0,239⟩,
  ⟨[34,26,8],0x1,0x0,254⟩,
  ⟨[34,27,7],0x1,0x0,267⟩,
  ⟨[34,28,6],0x1,0x0,278⟩,
  ⟨[34,29,5],0x1,0x0,287⟩,
  ⟨[34,30,4],0x1,0x0,294⟩,
  ⟨[34,31,3],0x1,0x0,299⟩,
  ⟨[35,17,16],0x1,0x0,108⟩,
  ⟨[35,18,15],0x1,0x0,121⟩,
  ⟨[35,19,14],0x1,0x0,135⟩,
  ⟨[35,20,13],0x1,0x0,150⟩,
  ⟨[35,21,12],0x1,0x0,166⟩,
  ⟨[35,22,11],0x1,0x0,183⟩,
  ⟨[35,23,10],0x1,0x0,202⟩,
  ⟨[35,24,9],0x1,0x0,221⟩]
def gateData72 : Array RowGate := #[
  ⟨[35,25,8],0x1,0x0,238⟩,
  ⟨[35,26,7],0x1,0x0,253⟩,
  ⟨[35,27,6],0x1,0x0,266⟩,
  ⟨[35,28,5],0x1,0x0,277⟩,
  ⟨[35,29,4],0x1,0x0,286⟩,
  ⟨[35,30,3],0x1,0x0,293⟩,
  ⟨[36,16,16],0x1,0x0,94⟩,
  ⟨[36,17,15],0x1,0x0,107⟩,
  ⟨[36,18,14],0x1,0x0,120⟩,
  ⟨[36,19,13],0x1,0x0,134⟩,
  ⟨[36,20,12],0x1,0x0,149⟩,
  ⟨[36,21,11],0x1,0x0,165⟩,
  ⟨[36,22,10],0x1,0x0,182⟩,
  ⟨[36,23,9],0x1,0x0,201⟩,
  ⟨[36,24,8],0x1,0x0,220⟩,
  ⟨[36,25,7],0x1,0x0,237⟩]
def gateData73 : Array RowGate := #[
  ⟨[36,26,6],0x1,0x0,252⟩,
  ⟨[36,27,5],0x1,0x0,265⟩,
  ⟨[36,28,4],0x1,0x0,276⟩,
  ⟨[36,29,3],0x1,0x0,285⟩,
  ⟨[37,16,15],0x1,0x0,93⟩,
  ⟨[37,17,14],0x1,0x0,106⟩,
  ⟨[37,18,13],0x1,0x0,119⟩,
  ⟨[37,19,12],0x1,0x0,133⟩,
  ⟨[37,20,11],0x1,0x0,148⟩,
  ⟨[37,21,10],0x1,0x0,164⟩,
  ⟨[37,22,9],0x1,0x0,181⟩,
  ⟨[37,23,8],0x1,0x0,200⟩,
  ⟨[37,24,7],0x1,0x0,219⟩,
  ⟨[37,25,6],0x1,0x0,236⟩,
  ⟨[37,26,5],0x1,0x0,251⟩,
  ⟨[37,27,4],0x1,0x0,264⟩]
def gateData74 : Array RowGate := #[
  ⟨[37,28,3],0x1,0x0,275⟩,
  ⟨[38,15,15],0x1,0x0,82⟩,
  ⟨[38,16,14],0x1,0x0,92⟩,
  ⟨[38,17,13],0x1,0x0,105⟩,
  ⟨[38,18,12],0x1,0x0,118⟩,
  ⟨[38,19,11],0x1,0x0,132⟩,
  ⟨[38,20,10],0x1,0x0,147⟩,
  ⟨[38,21,9],0x1,0x0,163⟩,
  ⟨[38,22,8],0x1,0x0,180⟩,
  ⟨[38,23,7],0x1,0x0,199⟩,
  ⟨[38,24,6],0x1,0x0,218⟩,
  ⟨[38,25,5],0x1,0x0,235⟩,
  ⟨[38,26,4],0x1,0x0,250⟩,
  ⟨[38,27,3],0x1,0x0,263⟩,
  ⟨[39,15,14],0x1,0x0,81⟩,
  ⟨[39,16,13],0x1,0x0,91⟩]
def gateData75 : Array RowGate := #[
  ⟨[39,17,12],0x1,0x0,104⟩,
  ⟨[39,18,11],0x1,0x0,117⟩,
  ⟨[39,19,10],0x1,0x0,131⟩,
  ⟨[39,20,9],0x1,0x0,146⟩,
  ⟨[39,21,8],0x1,0x0,162⟩,
  ⟨[39,22,7],0x1,0x0,179⟩,
  ⟨[39,23,6],0x1,0x0,198⟩,
  ⟨[39,24,5],0x1,0x0,217⟩,
  ⟨[39,25,4],0x1,0x0,234⟩,
  ⟨[39,26,3],0x1,0x0,249⟩,
  ⟨[40,14,14],0x1,0x0,71⟩,
  ⟨[40,15,13],0x1,0x0,80⟩,
  ⟨[40,16,12],0x1,0x0,90⟩,
  ⟨[40,17,11],0x1,0x0,103⟩,
  ⟨[40,18,10],0x1,0x0,116⟩,
  ⟨[40,19,9],0x1,0x0,130⟩]
def gateData76 : Array RowGate := #[
  ⟨[40,20,8],0x1,0x0,145⟩,
  ⟨[40,21,7],0x1,0x0,161⟩,
  ⟨[40,22,6],0x1,0x0,178⟩,
  ⟨[40,23,5],0x1,0x0,197⟩,
  ⟨[40,24,4],0x1,0x0,216⟩,
  ⟨[40,25,3],0x1,0x0,233⟩,
  ⟨[41,14,13],0x1,0x0,70⟩,
  ⟨[41,15,12],0x1,0x0,79⟩,
  ⟨[41,16,11],0x1,0x0,89⟩,
  ⟨[41,17,10],0x1,0x0,102⟩,
  ⟨[41,18,9],0x1,0x0,115⟩,
  ⟨[41,19,8],0x1,0x0,129⟩,
  ⟨[41,20,7],0x1,0x0,144⟩,
  ⟨[41,21,6],0x1,0x0,160⟩,
  ⟨[41,22,5],0x1,0x0,177⟩,
  ⟨[41,23,4],0x1,0x0,196⟩]
def gateData77 : Array RowGate := #[
  ⟨[41,24,3],0x1,0x0,215⟩,
  ⟨[42,13,13],0x1,0x0,61⟩,
  ⟨[42,14,12],0x1,0x0,69⟩,
  ⟨[42,15,11],0x1,0x0,78⟩,
  ⟨[42,16,10],0x1,0x0,88⟩,
  ⟨[42,17,9],0x1,0x0,101⟩,
  ⟨[42,18,8],0x1,0x0,114⟩,
  ⟨[42,19,7],0x1,0x0,128⟩,
  ⟨[42,20,6],0x1,0x0,143⟩,
  ⟨[42,21,5],0x1,0x0,159⟩,
  ⟨[42,22,4],0x1,0x0,176⟩,
  ⟨[42,23,3],0x1,0x0,195⟩,
  ⟨[43,13,12],0x1,0x0,60⟩,
  ⟨[43,14,11],0x1,0x0,68⟩,
  ⟨[43,15,10],0x1,0x0,77⟩,
  ⟨[43,16,9],0x1,0x0,87⟩]
def gateData78 : Array RowGate := #[
  ⟨[43,17,8],0x1,0x0,100⟩,
  ⟨[43,18,7],0x1,0x0,113⟩,
  ⟨[43,19,6],0x1,0x0,127⟩,
  ⟨[43,20,5],0x1,0x0,142⟩,
  ⟨[43,21,4],0x1,0x0,158⟩,
  ⟨[44,12,12],0x1,0x0,53⟩,
  ⟨[44,13,11],0x1,0x0,59⟩,
  ⟨[44,14,10],0x1,0x0,67⟩,
  ⟨[44,15,9],0x1,0x0,76⟩,
  ⟨[44,16,8],0x1,0x0,86⟩,
  ⟨[44,17,7],0x1,0x0,99⟩,
  ⟨[44,18,6],0x1,0x0,112⟩,
  ⟨[44,19,5],0x1,0x0,126⟩,
  ⟨[44,20,4],0x1,0x0,141⟩,
  ⟨[45,12,11],0x1,0x0,52⟩,
  ⟨[45,13,10],0x1,0x0,58⟩]
def gateData79 : Array RowGate := #[
  ⟨[45,14,9],0x1,0x0,66⟩,
  ⟨[45,15,8],0x1,0x0,75⟩,
  ⟨[45,16,7],0x1,0x0,85⟩,
  ⟨[45,17,6],0x1,0x0,98⟩,
  ⟨[45,18,5],0x1,0x0,111⟩,
  ⟨[45,19,4],0x1,0x0,125⟩,
  ⟨[46,11,11],0x1,0x0,46⟩,
  ⟨[46,12,10],0x1,0x0,51⟩,
  ⟨[46,13,9],0x1,0x0,57⟩,
  ⟨[46,14,8],0x1,0x0,65⟩,
  ⟨[46,15,7],0x1,0x0,74⟩,
  ⟨[46,16,6],0x1,0x0,84⟩,
  ⟨[46,17,5],0x1,0x0,97⟩,
  ⟨[46,18,4],0x1,0x0,110⟩,
  ⟨[47,11,10],0x1,0x0,45⟩,
  ⟨[47,12,9],0x1,0x0,50⟩]
def gateData80 : Array RowGate := #[
  ⟨[47,13,8],0x1,0x0,56⟩,
  ⟨[47,14,7],0x1,0x0,64⟩,
  ⟨[47,15,6],0x1,0x0,73⟩,
  ⟨[47,16,5],0x1,0x0,83⟩,
  ⟨[47,17,4],0x1,0x0,96⟩,
  ⟨[48,10,10],0x1,0x0,40⟩,
  ⟨[48,11,9],0x1,0x0,44⟩,
  ⟨[48,12,8],0x1,0x0,49⟩,
  ⟨[48,13,7],0x1,0x0,55⟩,
  ⟨[48,14,6],0x1,0x0,63⟩,
  ⟨[48,15,5],0x1,0x0,72⟩,
  ⟨[49,10,9],0x1,0x0,39⟩,
  ⟨[49,11,8],0x1,0x0,43⟩,
  ⟨[49,12,7],0x1,0x0,48⟩,
  ⟨[49,13,6],0x1,0x0,54⟩,
  ⟨[49,14,5],0x1,0x0,62⟩]
def gateData81 : Array RowGate := #[
  ⟨[50,9,9],0x1,0x0,36⟩,
  ⟨[50,10,8],0x1,0x0,38⟩,
  ⟨[50,11,7],0x1,0x0,42⟩,
  ⟨[50,12,6],0x1,0x0,47⟩,
  ⟨[51,9,8],0x1,0x0,35⟩,
  ⟨[51,10,7],0x1,0x0,37⟩,
  ⟨[9,9,9,8],0xc6,0x4cccc000000000000000000000000000e020400000,338⟩,
  ⟨[9,9,9,9],0x85,0x98c0000000000000000000000000000040400000,339⟩,
  ⟨[10,9,9,8],0x85,0xc878000000000000000000000000000020400000,338⟩,
  ⟨[10,9,9,9],0x45,0xc00000000000000000000000000001c0408000,339⟩,
  ⟨[10,10,9,8],0x45,0xc0000000000000000000000000000040408000,340⟩,
  ⟨[10,10,9,9],0x44,0xc0000000000000000000000000000000808000,341⟩,
  ⟨[10,10,10,7],0x4,0x808000,342⟩,
  ⟨[10,10,10,8],0x44,0xc0000000000000000000000000000000808000,343⟩,
  ⟨[10,10,10,9],0x4,0x808000,344⟩,
  ⟨[10,10,10,10],0x3,0x8000,345⟩]
def gateData82 : Array RowGate := #[
  ⟨[10,10,10,11],0x4,0x408000,346⟩,
  ⟨[11,9,9,8],0x4,0x400000,338⟩,
  ⟨[11,9,9,9],0x4,0x408000,339⟩,
  ⟨[11,10,9,8],0x4,0x408000,340⟩,
  ⟨[11,10,9,9],0x4,0x808000,341⟩,
  ⟨[11,10,10,7],0x4,0x808000,342⟩,
  ⟨[11,10,10,8],0x4,0x808000,343⟩,
  ⟨[11,10,10,9],0x3,0x8000,344⟩,
  ⟨[11,10,10,10],0x3,0x8000,345⟩,
  ⟨[11,11,9,8],0x4,0x808000,347⟩,
  ⟨[11,11,9,9],0x3,0x8000,348⟩,
  ⟨[11,11,10,7],0x4,0x3810000,349⟩,
  ⟨[11,11,10,8],0x3,0x8000,350⟩,
  ⟨[11,11,10,9],0x3,0x10000,351⟩,
  ⟨[11,11,10,10],0x3,0x10000,352⟩,
  ⟨[11,11,11,7],0x3,0x10000,353⟩]
def gateData83 : Array RowGate := #[
  ⟨[11,11,11,8],0x3,0x10000,354⟩,
  ⟨[11,11,11,9],0x3,0x10100,355⟩,
  ⟨[11,11,11,10],0x3,0x10000,356⟩,
  ⟨[11,11,11,11],0x3,0x8000,357⟩,
  ⟨[12,9,9,8],0x4,0x400000,338⟩,
  ⟨[12,9,9,9],0x4,0x808000,339⟩,
  ⟨[12,10,9,8],0x4,0x808000,340⟩,
  ⟨[12,10,9,9],0x3,0x8000,341⟩,
  ⟨[12,10,10,7],0x4,0x810000,342⟩,
  ⟨[12,10,10,8],0x3,0x8000,343⟩,
  ⟨[12,10,10,9],0x3,0x8000,344⟩,
  ⟨[12,10,10,10],0x3,0x8000,345⟩,
  ⟨[12,11,9,8],0x3,0x8000,347⟩,
  ⟨[12,11,9,9],0x3,0x8000,348⟩,
  ⟨[12,11,10,7],0x3,0x10000,349⟩,
  ⟨[12,11,10,8],0x3,0x8000,350⟩]
def gateData84 : Array RowGate := #[
  ⟨[12,11,10,9],0x3,0x10000,351⟩,
  ⟨[12,11,10,10],0x3,0x10000,352⟩,
  ⟨[12,11,11,7],0x3,0x10000,353⟩,
  ⟨[12,11,11,8],0x3,0x10000,354⟩,
  ⟨[12,11,11,9],0x3,0x10100,355⟩,
  ⟨[12,11,11,10],0x3,0x10000,356⟩,
  ⟨[12,11,11,11],0x1,0x0,357⟩,
  ⟨[12,12,9,8],0x3,0x10000,358⟩,
  ⟨[12,12,9,9],0x3,0x10000,359⟩,
  ⟨[12,12,10,7],0x3,0x10000,360⟩,
  ⟨[12,12,10,8],0x3,0x10000,361⟩,
  ⟨[12,12,10,9],0x3,0x10000,362⟩,
  ⟨[12,12,10,10],0x3,0x10000,363⟩,
  ⟨[12,12,11,7],0x3,0x10100,364⟩,
  ⟨[12,12,11,8],0x3,0x10000,365⟩,
  ⟨[12,12,11,9],0x3,0x10100,366⟩]
def gateData85 : Array RowGate := #[
  ⟨[12,12,11,10],0x1,0x0,367⟩,
  ⟨[12,12,11,11],0x1,0x0,368⟩,
  ⟨[12,12,12,6],0x3,0x10100,369⟩,
  ⟨[12,12,12,7],0x3,0x10100,370⟩,
  ⟨[12,12,12,8],0x3,0x10100,371⟩,
  ⟨[12,12,12,9],0x1,0x0,372⟩,
  ⟨[12,12,12,10],0x1,0x0,373⟩,
  ⟨[12,12,12,11],0x1,0x0,374⟩,
  ⟨[12,12,12,12],0x1,0x0,375⟩,
  ⟨[13,9,9,8],0x4,0x408000,338⟩,
  ⟨[13,9,9,9],0x3,0x8000,339⟩,
  ⟨[13,10,9,8],0x3,0x8000,340⟩,
  ⟨[13,10,9,9],0x3,0x10000,341⟩,
  ⟨[13,10,10,7],0x3,0x10000,342⟩,
  ⟨[13,10,10,8],0x3,0x10000,343⟩,
  ⟨[13,10,10,9],0x3,0x8000,344⟩]
def gateData86 : Array RowGate := #[
  ⟨[13,10,10,10],0x1,0x0,345⟩,
  ⟨[13,11,9,8],0x3,0x10000,347⟩,
  ⟨[13,11,9,9],0x3,0x8000,348⟩,
  ⟨[13,11,10,7],0x3,0x10000,349⟩,
  ⟨[13,11,10,8],0x3,0x8000,350⟩,
  ⟨[13,11,10,9],0x1,0x0,351⟩,
  ⟨[13,11,10,10],0x1,0x0,352⟩,
  ⟨[13,11,11,7],0x3,0x10000,353⟩,
  ⟨[13,11,11,8],0x1,0x0,354⟩,
  ⟨[13,11,11,9],0x1,0x0,355⟩,
  ⟨[13,11,11,10],0x1,0x0,356⟩,
  ⟨[13,11,11,11],0x1,0x0,357⟩,
  ⟨[13,12,9,8],0x3,0x10000,358⟩,
  ⟨[13,12,9,9],0x1,0x0,359⟩,
  ⟨[13,12,10,7],0x3,0x10000,360⟩,
  ⟨[13,12,10,8],0x1,0x0,361⟩]
def gateData87 : Array RowGate := #[
  ⟨[13,12,10,9],0x1,0x0,362⟩,
  ⟨[13,12,10,10],0x1,0x0,363⟩,
  ⟨[13,12,11,7],0x1,0x0,364⟩,
  ⟨[13,12,11,8],0x1,0x0,365⟩,
  ⟨[13,12,11,9],0x1,0x0,366⟩,
  ⟨[13,12,11,10],0x1,0x0,367⟩,
  ⟨[13,12,11,11],0x1,0x0,368⟩,
  ⟨[13,12,12,6],0x1,0x0,369⟩,
  ⟨[13,12,12,7],0x1,0x0,370⟩,
  ⟨[13,12,12,8],0x1,0x0,371⟩,
  ⟨[13,12,12,9],0x1,0x0,372⟩,
  ⟨[13,12,12,10],0x1,0x0,373⟩,
  ⟨[13,12,12,11],0x1,0x0,374⟩,
  ⟨[13,12,12,12],0x1,0x0,375⟩,
  ⟨[13,13,9,8],0x1,0x0,376⟩,
  ⟨[13,13,9,9],0x1,0x0,377⟩]
def gateData88 : Array RowGate := #[
  ⟨[13,13,10,7],0x1,0x0,378⟩,
  ⟨[13,13,10,8],0x1,0x0,379⟩,
  ⟨[13,13,10,9],0x1,0x0,380⟩,
  ⟨[13,13,10,10],0x1,0x0,381⟩,
  ⟨[13,13,11,7],0x1,0x0,382⟩,
  ⟨[13,13,11,8],0x1,0x0,383⟩,
  ⟨[13,13,11,9],0x1,0x0,384⟩,
  ⟨[13,13,11,10],0x1,0x0,385⟩,
  ⟨[13,13,11,11],0x1,0x0,386⟩,
  ⟨[13,13,12,6],0x1,0x0,387⟩,
  ⟨[13,13,12,7],0x1,0x0,388⟩,
  ⟨[13,13,12,8],0x1,0x0,389⟩,
  ⟨[13,13,12,9],0x1,0x0,390⟩,
  ⟨[13,13,12,10],0x1,0x0,391⟩,
  ⟨[13,13,12,11],0x1,0x0,392⟩,
  ⟨[13,13,12,12],0x1,0x0,393⟩]
def gateData89 : Array RowGate := #[
  ⟨[13,13,13,6],0x1,0x0,394⟩,
  ⟨[13,13,13,7],0x1,0x0,395⟩,
  ⟨[13,13,13,8],0x1,0x0,396⟩,
  ⟨[13,13,13,9],0x1,0x0,397⟩,
  ⟨[13,13,13,10],0x1,0x0,398⟩,
  ⟨[13,13,13,11],0x1,0x0,399⟩,
  ⟨[13,13,13,12],0x1,0x0,400⟩,
  ⟨[13,13,13,13],0x1,0x0,401⟩,
  ⟨[14,9,9,8],0x3,0x8000,338⟩,
  ⟨[14,9,9,9],0x1,0x0,339⟩,
  ⟨[14,10,9,8],0x1,0x0,340⟩,
  ⟨[14,10,9,9],0x1,0x0,341⟩,
  ⟨[14,10,10,7],0x1,0x0,342⟩,
  ⟨[14,10,10,8],0x1,0x0,343⟩,
  ⟨[14,10,10,9],0x1,0x0,344⟩,
  ⟨[14,10,10,10],0x1,0x0,345⟩]
def gateData90 : Array RowGate := #[
  ⟨[14,11,9,8],0x1,0x0,347⟩,
  ⟨[14,11,9,9],0x1,0x0,348⟩,
  ⟨[14,11,10,7],0x1,0x0,349⟩,
  ⟨[14,11,10,8],0x1,0x0,350⟩,
  ⟨[14,11,10,9],0x1,0x0,351⟩,
  ⟨[14,11,10,10],0x1,0x0,352⟩,
  ⟨[14,11,11,7],0x1,0x0,353⟩,
  ⟨[14,11,11,8],0x1,0x0,354⟩,
  ⟨[14,11,11,9],0x1,0x0,355⟩,
  ⟨[14,11,11,10],0x1,0x0,356⟩,
  ⟨[14,11,11,11],0x1,0x0,357⟩,
  ⟨[14,12,9,8],0x1,0x0,358⟩,
  ⟨[14,12,9,9],0x1,0x0,359⟩,
  ⟨[14,12,10,7],0x1,0x0,360⟩,
  ⟨[14,12,10,8],0x1,0x0,361⟩,
  ⟨[14,12,10,9],0x1,0x0,362⟩]
def gateData91 : Array RowGate := #[
  ⟨[14,12,10,10],0x1,0x0,363⟩,
  ⟨[14,12,11,7],0x1,0x0,364⟩,
  ⟨[14,12,11,8],0x1,0x0,365⟩,
  ⟨[14,12,11,9],0x1,0x0,366⟩,
  ⟨[14,12,11,10],0x1,0x0,367⟩,
  ⟨[14,12,11,11],0x1,0x0,368⟩,
  ⟨[14,12,12,6],0x1,0x0,369⟩,
  ⟨[14,12,12,7],0x1,0x0,370⟩,
  ⟨[14,12,12,8],0x1,0x0,371⟩,
  ⟨[14,12,12,9],0x1,0x0,372⟩,
  ⟨[14,12,12,10],0x1,0x0,373⟩,
  ⟨[14,12,12,11],0x1,0x0,374⟩,
  ⟨[14,12,12,12],0x1,0x0,375⟩,
  ⟨[14,13,9,8],0x1,0x0,376⟩,
  ⟨[14,13,9,9],0x1,0x0,377⟩,
  ⟨[14,13,10,7],0x1,0x0,378⟩]
def gateData92 : Array RowGate := #[
  ⟨[14,13,10,8],0x1,0x0,379⟩,
  ⟨[14,13,10,9],0x1,0x0,380⟩,
  ⟨[14,13,10,10],0x1,0x0,381⟩,
  ⟨[14,13,11,7],0x1,0x0,382⟩,
  ⟨[14,13,11,8],0x1,0x0,383⟩,
  ⟨[14,13,11,9],0x1,0x0,384⟩,
  ⟨[14,13,11,10],0x1,0x0,385⟩,
  ⟨[14,13,11,11],0x1,0x0,386⟩,
  ⟨[14,13,12,6],0x1,0x0,387⟩,
  ⟨[14,13,12,7],0x1,0x0,388⟩,
  ⟨[14,13,12,8],0x1,0x0,389⟩,
  ⟨[14,13,12,9],0x1,0x0,390⟩,
  ⟨[14,13,12,10],0x1,0x0,391⟩,
  ⟨[14,13,12,11],0x1,0x0,392⟩,
  ⟨[14,13,12,12],0x1,0x0,393⟩,
  ⟨[14,13,13,6],0x1,0x0,394⟩]
def gateData93 : Array RowGate := #[
  ⟨[14,13,13,7],0x1,0x0,395⟩,
  ⟨[14,13,13,8],0x1,0x0,396⟩,
  ⟨[14,13,13,9],0x1,0x0,397⟩,
  ⟨[14,13,13,10],0x1,0x0,398⟩,
  ⟨[14,13,13,11],0x1,0x0,399⟩,
  ⟨[14,13,13,12],0x1,0x0,400⟩,
  ⟨[14,13,13,13],0x1,0x0,401⟩,
  ⟨[14,14,9,8],0x1,0x0,402⟩,
  ⟨[14,14,9,9],0x1,0x0,403⟩,
  ⟨[14,14,10,7],0x1,0x0,404⟩,
  ⟨[14,14,10,8],0x1,0x0,405⟩,
  ⟨[14,14,10,9],0x1,0x0,406⟩,
  ⟨[14,14,10,10],0x1,0x0,407⟩,
  ⟨[14,14,11,7],0x1,0x0,408⟩,
  ⟨[14,14,11,8],0x1,0x0,409⟩,
  ⟨[14,14,11,9],0x1,0x0,410⟩]
def gateData94 : Array RowGate := #[
  ⟨[14,14,11,10],0x1,0x0,411⟩,
  ⟨[14,14,11,11],0x1,0x0,412⟩,
  ⟨[14,14,12,6],0x1,0x0,413⟩,
  ⟨[14,14,12,7],0x1,0x0,414⟩,
  ⟨[14,14,12,8],0x1,0x0,415⟩,
  ⟨[14,14,12,9],0x1,0x0,416⟩,
  ⟨[14,14,12,10],0x1,0x0,417⟩,
  ⟨[14,14,12,11],0x1,0x0,418⟩,
  ⟨[14,14,12,12],0x1,0x0,419⟩,
  ⟨[14,14,13,6],0x1,0x0,420⟩,
  ⟨[14,14,13,7],0x1,0x0,421⟩,
  ⟨[14,14,13,8],0x1,0x0,422⟩,
  ⟨[14,14,13,9],0x1,0x0,423⟩,
  ⟨[14,14,13,10],0x1,0x0,424⟩,
  ⟨[14,14,13,11],0x1,0x0,425⟩,
  ⟨[14,14,13,12],0x1,0x0,426⟩]
def gateData95 : Array RowGate := #[
  ⟨[14,14,13,13],0x1,0x0,427⟩,
  ⟨[14,14,14,5],0x1,0x0,428⟩,
  ⟨[14,14,14,6],0x1,0x0,429⟩,
  ⟨[14,14,14,7],0x1,0x0,430⟩,
  ⟨[14,14,14,8],0x1,0x0,431⟩,
  ⟨[14,14,14,9],0x1,0x0,432⟩,
  ⟨[14,14,14,10],0x1,0x0,433⟩,
  ⟨[14,14,14,11],0x1,0x0,434⟩,
  ⟨[14,14,14,12],0x1,0x0,435⟩,
  ⟨[14,16,16,17],0x1,0x0,544⟩,
  ⟨[15,9,9,8],0x1,0x0,338⟩,
  ⟨[15,9,9,9],0x1,0x0,339⟩,
  ⟨[15,10,9,8],0x1,0x0,340⟩,
  ⟨[15,10,9,9],0x1,0x0,341⟩,
  ⟨[15,10,10,7],0x1,0x0,342⟩,
  ⟨[15,10,10,8],0x1,0x0,343⟩]
def gateData96 : Array RowGate := #[
  ⟨[15,10,10,9],0x1,0x0,344⟩,
  ⟨[15,10,10,10],0x1,0x0,345⟩,
  ⟨[15,11,9,8],0x1,0x0,347⟩,
  ⟨[15,11,9,9],0x1,0x0,348⟩,
  ⟨[15,11,10,7],0x1,0x0,349⟩,
  ⟨[15,11,10,8],0x1,0x0,350⟩,
  ⟨[15,11,10,9],0x1,0x0,351⟩,
  ⟨[15,11,10,10],0x1,0x0,352⟩,
  ⟨[15,11,11,7],0x1,0x0,353⟩,
  ⟨[15,11,11,8],0x1,0x0,354⟩,
  ⟨[15,11,11,9],0x1,0x0,355⟩,
  ⟨[15,11,11,10],0x1,0x0,356⟩,
  ⟨[15,11,11,11],0x1,0x0,357⟩,
  ⟨[15,12,9,8],0x1,0x0,358⟩,
  ⟨[15,12,9,9],0x1,0x0,359⟩,
  ⟨[15,12,10,7],0x1,0x0,360⟩]
def gateData97 : Array RowGate := #[
  ⟨[15,12,10,8],0x1,0x0,361⟩,
  ⟨[15,12,10,9],0x1,0x0,362⟩,
  ⟨[15,12,10,10],0x1,0x0,363⟩,
  ⟨[15,12,11,7],0x1,0x0,364⟩,
  ⟨[15,12,11,8],0x1,0x0,365⟩,
  ⟨[15,12,11,9],0x1,0x0,366⟩,
  ⟨[15,12,11,10],0x1,0x0,367⟩,
  ⟨[15,12,11,11],0x1,0x0,368⟩,
  ⟨[15,12,12,6],0x1,0x0,369⟩,
  ⟨[15,12,12,7],0x1,0x0,370⟩,
  ⟨[15,12,12,8],0x1,0x0,371⟩,
  ⟨[15,12,12,9],0x1,0x0,372⟩,
  ⟨[15,12,12,10],0x1,0x0,373⟩,
  ⟨[15,12,12,11],0x1,0x0,374⟩,
  ⟨[15,12,12,12],0x1,0x0,375⟩,
  ⟨[15,13,9,8],0x1,0x0,376⟩]
def gateData98 : Array RowGate := #[
  ⟨[15,13,9,9],0x1,0x0,377⟩,
  ⟨[15,13,10,7],0x1,0x0,378⟩,
  ⟨[15,13,10,8],0x1,0x0,379⟩,
  ⟨[15,13,10,9],0x1,0x0,380⟩,
  ⟨[15,13,10,10],0x1,0x0,381⟩,
  ⟨[15,13,11,7],0x1,0x0,382⟩,
  ⟨[15,13,11,8],0x1,0x0,383⟩,
  ⟨[15,13,11,9],0x1,0x0,384⟩,
  ⟨[15,13,11,10],0x1,0x0,385⟩,
  ⟨[15,13,11,11],0x1,0x0,386⟩,
  ⟨[15,13,12,6],0x1,0x0,387⟩,
  ⟨[15,13,12,7],0x1,0x0,388⟩,
  ⟨[15,13,12,8],0x1,0x0,389⟩,
  ⟨[15,13,12,9],0x1,0x0,390⟩,
  ⟨[15,13,12,10],0x1,0x0,391⟩,
  ⟨[15,13,12,11],0x1,0x0,392⟩]
def gateData99 : Array RowGate := #[
  ⟨[15,13,12,12],0x1,0x0,393⟩,
  ⟨[15,13,13,6],0x1,0x0,394⟩,
  ⟨[15,13,13,7],0x1,0x0,395⟩,
  ⟨[15,13,13,8],0x1,0x0,396⟩,
  ⟨[15,13,13,9],0x1,0x0,397⟩,
  ⟨[15,13,13,10],0x1,0x0,398⟩,
  ⟨[15,13,13,11],0x1,0x0,399⟩,
  ⟨[15,13,13,12],0x1,0x0,400⟩,
  ⟨[15,14,9,8],0x1,0x0,402⟩,
  ⟨[15,14,9,9],0x1,0x0,403⟩,
  ⟨[15,14,10,7],0x1,0x0,404⟩,
  ⟨[15,14,10,8],0x1,0x0,405⟩,
  ⟨[15,14,10,9],0x1,0x0,406⟩,
  ⟨[15,14,10,10],0x1,0x0,407⟩,
  ⟨[15,14,11,7],0x1,0x0,408⟩,
  ⟨[15,14,11,8],0x1,0x0,409⟩]
def gateData100 : Array RowGate := #[
  ⟨[15,14,11,9],0x1,0x0,410⟩,
  ⟨[15,14,11,10],0x1,0x0,411⟩,
  ⟨[15,14,11,11],0x1,0x0,412⟩,
  ⟨[15,14,12,6],0x1,0x0,413⟩,
  ⟨[15,14,12,7],0x1,0x0,414⟩,
  ⟨[15,14,12,8],0x1,0x0,415⟩,
  ⟨[15,14,12,9],0x1,0x0,416⟩,
  ⟨[15,14,12,10],0x1,0x0,417⟩,
  ⟨[15,14,12,11],0x1,0x0,418⟩,
  ⟨[15,14,12,12],0x1,0x0,419⟩,
  ⟨[15,14,13,6],0x1,0x0,420⟩,
  ⟨[15,14,13,7],0x1,0x0,421⟩,
  ⟨[15,14,13,8],0x1,0x0,422⟩,
  ⟨[15,14,13,9],0x1,0x0,423⟩,
  ⟨[15,14,13,10],0x1,0x0,424⟩,
  ⟨[15,14,13,11],0x1,0x0,425⟩]
def gateData101 : Array RowGate := #[
  ⟨[15,14,14,5],0x1,0x0,428⟩,
  ⟨[15,14,14,6],0x1,0x0,429⟩,
  ⟨[15,14,14,7],0x1,0x0,430⟩,
  ⟨[15,14,14,8],0x1,0x0,431⟩,
  ⟨[15,14,14,9],0x1,0x0,432⟩,
  ⟨[15,14,14,10],0x1,0x0,433⟩,
  ⟨[15,15,9,8],0x1,0x0,438⟩,
  ⟨[15,15,9,9],0x1,0x0,439⟩,
  ⟨[15,15,10,7],0x1,0x0,440⟩,
  ⟨[15,15,10,8],0x1,0x0,441⟩,
  ⟨[15,15,10,9],0x1,0x0,442⟩,
  ⟨[15,15,10,10],0x1,0x0,443⟩,
  ⟨[15,15,11,7],0x1,0x0,444⟩,
  ⟨[15,15,11,8],0x1,0x0,445⟩,
  ⟨[15,15,11,9],0x1,0x0,446⟩,
  ⟨[15,15,11,10],0x1,0x0,447⟩]
def gateData102 : Array RowGate := #[
  ⟨[15,15,11,11],0x1,0x0,448⟩,
  ⟨[15,15,12,6],0x1,0x0,449⟩,
  ⟨[15,15,12,7],0x1,0x0,450⟩,
  ⟨[15,15,12,8],0x1,0x0,451⟩,
  ⟨[15,15,12,9],0x1,0x0,452⟩,
  ⟨[15,15,12,10],0x1,0x0,453⟩,
  ⟨[15,15,12,11],0x1,0x0,454⟩,
  ⟨[15,15,13,6],0x1,0x0,456⟩,
  ⟨[15,15,13,7],0x1,0x0,457⟩,
  ⟨[15,15,13,8],0x1,0x0,458⟩,
  ⟨[15,15,13,9],0x1,0x0,459⟩,
  ⟨[15,15,13,10],0x1,0x0,460⟩,
  ⟨[15,15,14,5],0x1,0x0,464⟩,
  ⟨[15,15,14,6],0x1,0x0,465⟩,
  ⟨[15,15,14,7],0x1,0x0,466⟩,
  ⟨[15,15,14,8],0x1,0x0,467⟩]
def gateData103 : Array RowGate := #[
  ⟨[15,15,14,9],0x1,0x0,468⟩,
  ⟨[15,15,15,5],0x1,0x0,474⟩,
  ⟨[15,15,15,6],0x1,0x0,475⟩,
  ⟨[15,15,15,7],0x1,0x0,476⟩,
  ⟨[15,15,15,8],0x1,0x0,477⟩,
  ⟨[16,9,9,8],0x1,0x0,338⟩,
  ⟨[16,9,9,9],0x1,0x0,339⟩,
  ⟨[16,10,9,8],0x1,0x0,340⟩,
  ⟨[16,10,9,9],0x1,0x0,341⟩,
  ⟨[16,10,10,7],0x1,0x0,342⟩,
  ⟨[16,10,10,8],0x1,0x0,343⟩,
  ⟨[16,10,10,9],0x1,0x0,344⟩,
  ⟨[16,10,10,10],0x1,0x0,345⟩,
  ⟨[16,11,9,8],0x1,0x0,347⟩,
  ⟨[16,11,9,9],0x1,0x0,348⟩,
  ⟨[16,11,10,7],0x1,0x0,349⟩]
def gateData104 : Array RowGate := #[
  ⟨[16,11,10,8],0x1,0x0,350⟩,
  ⟨[16,11,10,9],0x1,0x0,351⟩,
  ⟨[16,11,10,10],0x1,0x0,352⟩,
  ⟨[16,11,11,7],0x1,0x0,353⟩,
  ⟨[16,11,11,8],0x1,0x0,354⟩,
  ⟨[16,11,11,9],0x1,0x0,355⟩,
  ⟨[16,11,11,10],0x1,0x0,356⟩,
  ⟨[16,11,11,11],0x1,0x0,357⟩,
  ⟨[16,12,9,8],0x1,0x0,358⟩,
  ⟨[16,12,9,9],0x1,0x0,359⟩,
  ⟨[16,12,10,7],0x1,0x0,360⟩,
  ⟨[16,12,10,8],0x1,0x0,361⟩,
  ⟨[16,12,10,9],0x1,0x0,362⟩,
  ⟨[16,12,10,10],0x1,0x0,363⟩,
  ⟨[16,12,11,7],0x1,0x0,364⟩,
  ⟨[16,12,11,8],0x1,0x0,365⟩]
def gateData105 : Array RowGate := #[
  ⟨[16,12,11,9],0x1,0x0,366⟩,
  ⟨[16,12,11,10],0x1,0x0,367⟩,
  ⟨[16,12,11,11],0x1,0x0,368⟩,
  ⟨[16,12,12,6],0x1,0x0,369⟩,
  ⟨[16,12,12,7],0x1,0x0,370⟩,
  ⟨[16,12,12,8],0x1,0x0,371⟩,
  ⟨[16,12,12,9],0x1,0x0,372⟩,
  ⟨[16,12,12,10],0x1,0x0,373⟩,
  ⟨[16,12,12,11],0x1,0x0,374⟩,
  ⟨[16,12,12,12],0x1,0x0,375⟩,
  ⟨[16,13,9,8],0x1,0x0,376⟩,
  ⟨[16,13,9,9],0x1,0x0,377⟩,
  ⟨[16,13,10,7],0x1,0x0,378⟩,
  ⟨[16,13,10,8],0x1,0x0,379⟩,
  ⟨[16,13,10,9],0x1,0x0,380⟩,
  ⟨[16,13,10,10],0x1,0x0,381⟩]
def gateData106 : Array RowGate := #[
  ⟨[16,13,11,7],0x1,0x0,382⟩,
  ⟨[16,13,11,8],0x1,0x0,383⟩,
  ⟨[16,13,11,9],0x1,0x0,384⟩,
  ⟨[16,13,11,10],0x1,0x0,385⟩,
  ⟨[16,13,11,11],0x1,0x0,386⟩,
  ⟨[16,13,12,6],0x1,0x0,387⟩,
  ⟨[16,13,12,7],0x1,0x0,388⟩,
  ⟨[16,13,12,8],0x1,0x0,389⟩,
  ⟨[16,13,12,9],0x1,0x0,390⟩,
  ⟨[16,13,12,10],0x1,0x0,391⟩,
  ⟨[16,13,12,11],0x1,0x0,392⟩,
  ⟨[16,13,13,6],0x1,0x0,394⟩,
  ⟨[16,13,13,7],0x1,0x0,395⟩,
  ⟨[16,13,13,8],0x1,0x0,396⟩,
  ⟨[16,13,13,9],0x1,0x0,397⟩,
  ⟨[16,13,13,10],0x1,0x0,398⟩]
def gateData107 : Array RowGate := #[
  ⟨[16,14,9,8],0x1,0x0,402⟩,
  ⟨[16,14,9,9],0x1,0x0,403⟩,
  ⟨[16,14,10,7],0x1,0x0,404⟩,
  ⟨[16,14,10,8],0x1,0x0,405⟩,
  ⟨[16,14,10,9],0x1,0x0,406⟩,
  ⟨[16,14,10,10],0x1,0x0,407⟩,
  ⟨[16,14,11,7],0x1,0x0,408⟩,
  ⟨[16,14,11,8],0x1,0x0,409⟩,
  ⟨[16,14,11,9],0x1,0x0,410⟩,
  ⟨[16,14,11,10],0x1,0x0,411⟩,
  ⟨[16,14,11,11],0x1,0x0,412⟩,
  ⟨[16,14,12,6],0x1,0x0,413⟩,
  ⟨[16,14,12,7],0x1,0x0,414⟩,
  ⟨[16,14,12,8],0x1,0x0,415⟩,
  ⟨[16,14,12,9],0x1,0x0,416⟩,
  ⟨[16,14,12,10],0x1,0x0,417⟩]
def gateData108 : Array RowGate := #[
  ⟨[16,14,13,6],0x1,0x0,420⟩,
  ⟨[16,14,13,7],0x1,0x0,421⟩,
  ⟨[16,14,13,8],0x1,0x0,422⟩,
  ⟨[16,14,13,9],0x1,0x0,423⟩,
  ⟨[16,14,14,5],0x1,0x0,428⟩,
  ⟨[16,14,14,6],0x1,0x0,429⟩,
  ⟨[16,14,14,7],0x1,0x0,430⟩,
  ⟨[16,14,14,8],0x1,0x0,431⟩,
  ⟨[16,15,9,8],0x1,0x0,438⟩,
  ⟨[16,15,9,9],0x1,0x0,439⟩,
  ⟨[16,15,10,7],0x1,0x0,440⟩,
  ⟨[16,15,10,8],0x1,0x0,441⟩,
  ⟨[16,15,10,9],0x1,0x0,442⟩,
  ⟨[16,15,10,10],0x1,0x0,443⟩,
  ⟨[16,15,11,7],0x1,0x0,444⟩,
  ⟨[16,15,11,8],0x1,0x0,445⟩]
def gateData109 : Array RowGate := #[
  ⟨[16,15,11,9],0x1,0x0,446⟩,
  ⟨[16,15,11,10],0x1,0x0,447⟩,
  ⟨[16,15,12,6],0x1,0x0,449⟩,
  ⟨[16,15,12,7],0x1,0x0,450⟩,
  ⟨[16,15,12,8],0x1,0x0,451⟩,
  ⟨[16,15,12,9],0x1,0x0,452⟩,
  ⟨[16,15,13,6],0x1,0x0,456⟩,
  ⟨[16,15,13,7],0x1,0x0,457⟩,
  ⟨[16,15,13,8],0x1,0x0,458⟩,
  ⟨[16,15,14,5],0x1,0x0,464⟩,
  ⟨[16,15,14,6],0x1,0x0,465⟩,
  ⟨[16,15,14,7],0x1,0x0,466⟩,
  ⟨[16,15,15,5],0x1,0x0,474⟩,
  ⟨[16,15,15,6],0x1,0x0,475⟩,
  ⟨[16,16,9,8],0x1,0x0,485⟩,
  ⟨[16,16,9,9],0x1,0x0,486⟩]
def gateData110 : Array RowGate := #[
  ⟨[16,16,10,7],0x1,0x0,487⟩,
  ⟨[16,16,10,8],0x1,0x0,488⟩,
  ⟨[16,16,10,9],0x1,0x0,489⟩,
  ⟨[16,16,10,10],0x1,0x0,490⟩,
  ⟨[16,16,11,7],0x1,0x0,491⟩,
  ⟨[16,16,11,8],0x1,0x0,492⟩,
  ⟨[16,16,11,9],0x1,0x0,493⟩,
  ⟨[16,16,12,6],0x1,0x0,496⟩,
  ⟨[16,16,12,7],0x1,0x0,497⟩,
  ⟨[16,16,12,8],0x1,0x0,498⟩,
  ⟨[16,16,13,6],0x1,0x0,503⟩,
  ⟨[16,16,13,7],0x1,0x0,504⟩,
  ⟨[16,16,14,6],0x1,0x0,512⟩,
  ⟨[16,16,15,5],0x1,0x0,521⟩,
  ⟨[17,9,9,8],0x1,0x0,338⟩,
  ⟨[17,9,9,9],0x1,0x0,339⟩]
def gateData111 : Array RowGate := #[
  ⟨[17,10,9,8],0x1,0x0,340⟩,
  ⟨[17,10,9,9],0x1,0x0,341⟩,
  ⟨[17,10,10,7],0x1,0x0,342⟩,
  ⟨[17,10,10,8],0x1,0x0,343⟩,
  ⟨[17,10,10,9],0x1,0x0,344⟩,
  ⟨[17,10,10,10],0x1,0x0,345⟩,
  ⟨[17,11,9,8],0x1,0x0,347⟩,
  ⟨[17,11,9,9],0x1,0x0,348⟩,
  ⟨[17,11,10,7],0x1,0x0,349⟩,
  ⟨[17,11,10,8],0x1,0x0,350⟩,
  ⟨[17,11,10,9],0x1,0x0,351⟩,
  ⟨[17,11,10,10],0x1,0x0,352⟩,
  ⟨[17,11,11,7],0x1,0x0,353⟩,
  ⟨[17,11,11,8],0x1,0x0,354⟩,
  ⟨[17,11,11,9],0x1,0x0,355⟩,
  ⟨[17,11,11,10],0x1,0x0,356⟩]
def gateData112 : Array RowGate := #[
  ⟨[17,11,11,11],0x1,0x0,357⟩,
  ⟨[17,12,9,8],0x1,0x0,358⟩,
  ⟨[17,12,9,9],0x1,0x0,359⟩,
  ⟨[17,12,10,7],0x1,0x0,360⟩,
  ⟨[17,12,10,8],0x1,0x0,361⟩,
  ⟨[17,12,10,9],0x1,0x0,362⟩,
  ⟨[17,12,10,10],0x1,0x0,363⟩,
  ⟨[17,12,11,7],0x1,0x0,364⟩,
  ⟨[17,12,11,8],0x1,0x0,365⟩,
  ⟨[17,12,11,9],0x1,0x0,366⟩,
  ⟨[17,12,11,10],0x1,0x0,367⟩,
  ⟨[17,12,11,11],0x1,0x0,368⟩,
  ⟨[17,12,12,6],0x1,0x0,369⟩,
  ⟨[17,12,12,7],0x1,0x0,370⟩,
  ⟨[17,12,12,8],0x1,0x0,371⟩,
  ⟨[17,12,12,9],0x1,0x0,372⟩]
def gateData113 : Array RowGate := #[
  ⟨[17,12,12,10],0x1,0x0,373⟩,
  ⟨[17,13,9,8],0x1,0x0,376⟩,
  ⟨[17,13,9,9],0x1,0x0,377⟩,
  ⟨[17,13,10,7],0x1,0x0,378⟩,
  ⟨[17,13,10,8],0x1,0x0,379⟩,
  ⟨[17,13,10,9],0x1,0x0,380⟩,
  ⟨[17,13,10,10],0x1,0x0,381⟩,
  ⟨[17,13,11,7],0x1,0x0,382⟩,
  ⟨[17,13,11,8],0x1,0x0,383⟩,
  ⟨[17,13,11,9],0x1,0x0,384⟩,
  ⟨[17,13,11,10],0x1,0x0,385⟩,
  ⟨[17,13,12,6],0x1,0x0,387⟩,
  ⟨[17,13,12,7],0x1,0x0,388⟩,
  ⟨[17,13,12,8],0x1,0x0,389⟩,
  ⟨[17,13,12,9],0x1,0x0,390⟩,
  ⟨[17,13,13,6],0x1,0x0,394⟩]
def gateData114 : Array RowGate := #[
  ⟨[17,13,13,7],0x1,0x0,395⟩,
  ⟨[17,13,13,8],0x1,0x0,396⟩,
  ⟨[17,14,9,8],0x1,0x0,402⟩,
  ⟨[17,14,9,9],0x1,0x0,403⟩,
  ⟨[17,14,10,7],0x1,0x0,404⟩,
  ⟨[17,14,10,8],0x1,0x0,405⟩,
  ⟨[17,14,10,9],0x1,0x0,406⟩,
  ⟨[17,14,10,10],0x1,0x0,407⟩,
  ⟨[17,14,11,7],0x1,0x0,408⟩,
  ⟨[17,14,11,8],0x1,0x0,409⟩,
  ⟨[17,14,11,9],0x1,0x0,410⟩,
  ⟨[17,14,12,6],0x1,0x0,413⟩,
  ⟨[17,14,12,7],0x1,0x0,414⟩,
  ⟨[17,14,12,8],0x1,0x0,415⟩,
  ⟨[17,14,13,6],0x1,0x0,420⟩,
  ⟨[17,14,13,7],0x1,0x0,421⟩]
def gateData115 : Array RowGate := #[
  ⟨[17,14,14,5],0x1,0x0,428⟩,
  ⟨[17,14,14,6],0x1,0x0,429⟩,
  ⟨[17,15,9,8],0x1,0x0,438⟩,
  ⟨[17,15,9,9],0x1,0x0,439⟩,
  ⟨[17,15,10,7],0x1,0x0,440⟩,
  ⟨[17,15,10,8],0x1,0x0,441⟩,
  ⟨[17,15,10,9],0x1,0x0,442⟩,
  ⟨[17,15,11,7],0x1,0x0,444⟩,
  ⟨[17,15,11,8],0x1,0x0,445⟩,
  ⟨[17,15,12,6],0x1,0x0,449⟩,
  ⟨[17,15,12,7],0x1,0x0,450⟩,
  ⟨[17,15,13,6],0x1,0x0,456⟩,
  ⟨[17,15,14,5],0x1,0x0,464⟩,
  ⟨[17,16,9,8],0x1,0x0,485⟩,
  ⟨[17,16,9,9],0x1,0x0,486⟩,
  ⟨[17,16,10,7],0x1,0x0,487⟩]
def gateData116 : Array RowGate := #[
  ⟨[17,16,10,8],0x1,0x0,488⟩,
  ⟨[17,16,11,7],0x1,0x0,491⟩,
  ⟨[17,16,12,6],0x1,0x0,496⟩,
  ⟨[17,17,9,8],0x1,0x0,545⟩,
  ⟨[17,17,10,7],0x1,0x0,547⟩,
  ⟨[17,17,17,17],0x1,0x0,617⟩,
  ⟨[18,9,9,8],0x1,0x0,338⟩,
  ⟨[18,9,9,9],0x1,0x0,339⟩,
  ⟨[18,10,9,8],0x1,0x0,340⟩,
  ⟨[18,10,9,9],0x1,0x0,341⟩,
  ⟨[18,10,10,7],0x1,0x0,342⟩,
  ⟨[18,10,10,8],0x1,0x0,343⟩,
  ⟨[18,10,10,9],0x1,0x0,344⟩,
  ⟨[18,10,10,10],0x1,0x0,345⟩,
  ⟨[18,11,9,8],0x1,0x0,347⟩,
  ⟨[18,11,9,9],0x1,0x0,348⟩]
def gateData117 : Array RowGate := #[
  ⟨[18,11,10,7],0x1,0x0,349⟩,
  ⟨[18,11,10,8],0x1,0x0,350⟩,
  ⟨[18,11,10,9],0x1,0x0,351⟩,
  ⟨[18,11,10,10],0x1,0x0,352⟩,
  ⟨[18,11,11,7],0x1,0x0,353⟩,
  ⟨[18,11,11,8],0x1,0x0,354⟩,
  ⟨[18,11,11,9],0x1,0x0,355⟩,
  ⟨[18,11,11,10],0x1,0x0,356⟩,
  ⟨[18,12,9,8],0x1,0x0,358⟩,
  ⟨[18,12,9,9],0x1,0x0,359⟩,
  ⟨[18,12,10,7],0x1,0x0,360⟩,
  ⟨[18,12,10,8],0x1,0x0,361⟩,
  ⟨[18,12,10,9],0x1,0x0,362⟩,
  ⟨[18,12,10,10],0x1,0x0,363⟩,
  ⟨[18,12,11,7],0x1,0x0,364⟩,
  ⟨[18,12,11,8],0x1,0x0,365⟩]
def gateData118 : Array RowGate := #[
  ⟨[18,12,11,9],0x1,0x0,366⟩,
  ⟨[18,12,12,6],0x1,0x0,369⟩,
  ⟨[18,12,12,7],0x1,0x0,370⟩,
  ⟨[18,12,12,8],0x1,0x0,371⟩,
  ⟨[18,13,9,8],0x1,0x0,376⟩,
  ⟨[18,13,9,9],0x1,0x0,377⟩,
  ⟨[18,13,10,7],0x1,0x0,378⟩,
  ⟨[18,13,10,8],0x1,0x0,379⟩,
  ⟨[18,13,10,9],0x1,0x0,380⟩,
  ⟨[18,13,11,7],0x1,0x0,382⟩,
  ⟨[18,13,11,8],0x1,0x0,383⟩,
  ⟨[18,13,12,6],0x1,0x0,387⟩,
  ⟨[18,13,12,7],0x1,0x0,388⟩,
  ⟨[18,13,13,6],0x1,0x0,394⟩,
  ⟨[18,14,9,8],0x1,0x0,402⟩,
  ⟨[18,14,9,9],0x1,0x0,403⟩]
def gateData119 : Array RowGate := #[
  ⟨[18,14,10,7],0x1,0x0,404⟩,
  ⟨[18,14,10,8],0x1,0x0,405⟩,
  ⟨[18,14,11,7],0x1,0x0,408⟩,
  ⟨[18,14,12,6],0x1,0x0,413⟩,
  ⟨[18,15,9,8],0x1,0x0,438⟩,
  ⟨[18,15,10,7],0x1,0x0,440⟩,
  ⟨[18,17,17,16],0x1,0x0,616⟩,
  ⟨[18,18,16,16],0x1,0x0,676⟩,
  ⟨[18,18,17,15],0x1,0x0,688⟩,
  ⟨[18,18,18,14],0x1,0x0,699⟩,
  ⟨[19,9,9,8],0x1,0x0,338⟩,
  ⟨[19,9,9,9],0x1,0x0,339⟩,
  ⟨[19,10,9,8],0x1,0x0,340⟩,
  ⟨[19,10,9,9],0x1,0x0,341⟩,
  ⟨[19,10,10,7],0x1,0x0,342⟩,
  ⟨[19,10,10,8],0x1,0x0,343⟩]
def gateData120 : Array RowGate := #[
  ⟨[19,10,10,9],0x1,0x0,344⟩,
  ⟨[19,10,10,10],0x1,0x0,345⟩,
  ⟨[19,11,9,8],0x1,0x0,347⟩,
  ⟨[19,11,9,9],0x1,0x0,348⟩,
  ⟨[19,11,10,7],0x1,0x0,349⟩,
  ⟨[19,11,10,8],0x1,0x0,350⟩,
  ⟨[19,11,10,9],0x1,0x0,351⟩,
  ⟨[19,11,11,7],0x1,0x0,353⟩,
  ⟨[19,11,11,8],0x1,0x0,354⟩,
  ⟨[19,12,9,8],0x1,0x0,358⟩,
  ⟨[19,12,9,9],0x1,0x0,359⟩,
  ⟨[19,12,10,7],0x1,0x0,360⟩,
  ⟨[19,12,10,8],0x1,0x0,361⟩,
  ⟨[19,12,11,7],0x1,0x0,364⟩,
  ⟨[19,12,12,6],0x1,0x0,369⟩,
  ⟨[19,13,9,8],0x1,0x0,376⟩]
def gateData121 : Array RowGate := #[
  ⟨[19,13,10,7],0x1,0x0,378⟩,
  ⟨[19,17,16,16],0x1,0x0,603⟩,
  ⟨[19,17,17,15],0x1,0x0,615⟩,
  ⟨[19,18,16,15],0x1,0x0,675⟩,
  ⟨[19,18,17,14],0x1,0x0,687⟩,
  ⟨[19,18,18,13],0x1,0x0,698⟩,
  ⟨[19,19,15,15],0x1,0x0,746⟩,
  ⟨[19,19,16,14],0x1,0x0,756⟩,
  ⟨[19,19,17,13],0x1,0x0,766⟩,
  ⟨[19,19,18,12],0x1,0x0,775⟩,
  ⟨[19,19,19,11],0x1,0x0,783⟩,
  ⟨[20,9,9,8],0x1,0x0,338⟩,
  ⟨[20,9,9,9],0x1,0x0,339⟩,
  ⟨[20,10,9,8],0x1,0x0,340⟩,
  ⟨[20,10,9,9],0x1,0x0,341⟩,
  ⟨[20,10,10,7],0x1,0x0,342⟩]
def gateData122 : Array RowGate := #[
  ⟨[20,10,10,8],0x1,0x0,343⟩,
  ⟨[20,11,9,8],0x1,0x0,347⟩,
  ⟨[20,11,10,7],0x1,0x0,349⟩,
  ⟨[20,16,16,16],0x1,0x0,543⟩,
  ⟨[20,17,16,15],0x1,0x0,602⟩,
  ⟨[20,17,17,14],0x1,0x0,614⟩,
  ⟨[20,18,15,15],0x1,0x0,664⟩,
  ⟨[20,18,16,14],0x1,0x0,674⟩,
  ⟨[20,18,17,13],0x1,0x0,686⟩,
  ⟨[20,18,18,12],0x1,0x0,697⟩,
  ⟨[20,19,15,14],0x1,0x0,745⟩,
  ⟨[20,19,16,13],0x1,0x0,755⟩,
  ⟨[20,19,17,12],0x1,0x0,765⟩,
  ⟨[20,19,18,11],0x1,0x0,774⟩,
  ⟨[20,19,19,10],0x1,0x0,782⟩,
  ⟨[20,20,14,14],0x1,0x0,819⟩]
def gateData123 : Array RowGate := #[
  ⟨[20,20,15,13],0x1,0x0,828⟩,
  ⟨[20,20,16,12],0x1,0x0,836⟩,
  ⟨[20,20,17,11],0x1,0x0,844⟩,
  ⟨[20,20,18,10],0x1,0x0,851⟩,
  ⟨[20,20,19,9],0x1,0x0,857⟩,
  ⟨[20,20,20,8],0x1,0x0,862⟩,
  ⟨[21,9,9,8],0x1,0x0,338⟩,
  ⟨[21,16,16,15],0x1,0x0,542⟩,
  ⟨[21,17,15,15],0x1,0x0,591⟩,
  ⟨[21,17,16,14],0x1,0x0,601⟩,
  ⟨[21,17,17,13],0x1,0x0,613⟩,
  ⟨[21,18,15,14],0x1,0x0,663⟩,
  ⟨[21,18,16,13],0x1,0x0,673⟩,
  ⟨[21,18,17,12],0x1,0x0,685⟩,
  ⟨[21,18,18,11],0x1,0x0,696⟩,
  ⟨[21,19,14,14],0x1,0x0,735⟩]
def gateData124 : Array RowGate := #[
  ⟨[21,19,15,13],0x1,0x0,744⟩,
  ⟨[21,19,16,12],0x1,0x0,754⟩,
  ⟨[21,19,17,11],0x1,0x0,764⟩,
  ⟨[21,19,18,10],0x1,0x0,773⟩,
  ⟨[21,19,19,9],0x1,0x0,781⟩,
  ⟨[21,20,14,13],0x1,0x0,818⟩,
  ⟨[21,20,15,12],0x1,0x0,827⟩,
  ⟨[21,20,16,11],0x1,0x0,835⟩,
  ⟨[21,20,17,10],0x1,0x0,843⟩,
  ⟨[21,20,18,9],0x1,0x0,850⟩,
  ⟨[21,20,19,8],0x1,0x0,856⟩,
  ⟨[21,20,20,7],0x1,0x0,861⟩,
  ⟨[21,21,13,13],0x1,0x0,888⟩,
  ⟨[21,21,14,12],0x1,0x0,896⟩,
  ⟨[21,21,15,11],0x1,0x0,903⟩,
  ⟨[21,21,16,10],0x1,0x0,909⟩]
def gateData125 : Array RowGate := #[
  ⟨[21,21,17,9],0x1,0x0,915⟩,
  ⟨[21,21,18,8],0x1,0x0,920⟩,
  ⟨[21,21,19,7],0x1,0x0,924⟩,
  ⟨[21,21,20,6],0x1,0x0,927⟩,
  ⟨[21,21,21,5],0x1,0x0,929⟩,
  ⟨[22,16,15,15],0x1,0x0,531⟩,
  ⟨[22,16,16,14],0x1,0x0,541⟩,
  ⟨[22,17,15,14],0x1,0x0,590⟩,
  ⟨[22,17,16,13],0x1,0x0,600⟩,
  ⟨[22,17,17,12],0x1,0x0,612⟩,
  ⟨[22,18,14,14],0x1,0x0,653⟩,
  ⟨[22,18,15,13],0x1,0x0,662⟩,
  ⟨[22,18,16,12],0x1,0x0,672⟩,
  ⟨[22,18,17,11],0x1,0x0,684⟩,
  ⟨[22,18,18,10],0x1,0x0,695⟩,
  ⟨[22,19,14,13],0x1,0x0,734⟩]
def gateData126 : Array RowGate := #[
  ⟨[22,19,15,12],0x1,0x0,743⟩,
  ⟨[22,19,16,11],0x1,0x0,753⟩,
  ⟨[22,19,17,10],0x1,0x0,763⟩,
  ⟨[22,19,18,9],0x1,0x0,772⟩,
  ⟨[22,19,19,8],0x1,0x0,780⟩,
  ⟨[22,20,13,13],0x1,0x0,809⟩,
  ⟨[22,20,14,12],0x1,0x0,817⟩,
  ⟨[22,20,15,11],0x1,0x0,826⟩,
  ⟨[22,20,16,10],0x1,0x0,834⟩,
  ⟨[22,20,17,9],0x1,0x0,842⟩,
  ⟨[22,20,18,8],0x1,0x0,849⟩,
  ⟨[22,20,19,7],0x1,0x0,855⟩,
  ⟨[22,20,20,6],0x1,0x0,860⟩,
  ⟨[22,21,13,12],0x1,0x0,887⟩,
  ⟨[22,21,14,11],0x1,0x0,895⟩,
  ⟨[22,21,15,10],0x1,0x0,902⟩]
def gateData127 : Array RowGate := #[
  ⟨[22,21,16,9],0x1,0x0,908⟩,
  ⟨[22,21,17,8],0x1,0x0,914⟩,
  ⟨[22,21,18,7],0x1,0x0,919⟩,
  ⟨[22,21,19,6],0x1,0x0,923⟩,
  ⟨[22,21,20,5],0x1,0x0,926⟩,
  ⟨[22,21,21,4],0x1,0x0,928⟩,
  ⟨[22,22,12,12],0x1,0x0,947⟩,
  ⟨[22,22,13,11],0x1,0x0,953⟩,
  ⟨[22,22,14,10],0x1,0x0,959⟩,
  ⟨[22,22,15,9],0x1,0x0,964⟩,
  ⟨[22,22,16,8],0x1,0x0,968⟩,
  ⟨[22,22,17,7],0x1,0x0,972⟩,
  ⟨[22,22,18,6],0x1,0x0,975⟩,
  ⟨[22,22,19,5],0x1,0x0,977⟩,
  ⟨[22,22,20,4],0x1,0x0,978⟩,
  ⟨[23,15,15,15],0x1,0x0,484⟩]
def gateData128 : Array RowGate := #[
  ⟨[23,16,15,14],0x1,0x0,530⟩,
  ⟨[23,16,16,13],0x1,0x0,540⟩,
  ⟨[23,17,14,14],0x1,0x0,580⟩,
  ⟨[23,17,15,13],0x1,0x0,589⟩,
  ⟨[23,17,16,12],0x1,0x0,599⟩,
  ⟨[23,17,17,11],0x1,0x0,611⟩,
  ⟨[23,18,14,13],0x1,0x0,652⟩,
  ⟨[23,18,15,12],0x1,0x0,661⟩,
  ⟨[23,18,16,11],0x1,0x0,671⟩,
  ⟨[23,18,17,10],0x1,0x0,683⟩,
  ⟨[23,18,18,9],0x1,0x0,694⟩,
  ⟨[23,19,13,13],0x1,0x0,725⟩,
  ⟨[23,19,14,12],0x1,0x0,733⟩,
  ⟨[23,19,15,11],0x1,0x0,742⟩,
  ⟨[23,19,16,10],0x1,0x0,752⟩,
  ⟨[23,19,17,9],0x1,0x0,762⟩]
def gateData129 : Array RowGate := #[
  ⟨[23,19,18,8],0x1,0x0,771⟩,
  ⟨[23,19,19,7],0x1,0x0,779⟩,
  ⟨[23,20,13,12],0x1,0x0,808⟩,
  ⟨[23,20,14,11],0x1,0x0,816⟩,
  ⟨[23,20,15,10],0x1,0x0,825⟩,
  ⟨[23,20,16,9],0x1,0x0,833⟩,
  ⟨[23,20,17,8],0x1,0x0,841⟩,
  ⟨[23,20,18,7],0x1,0x0,848⟩,
  ⟨[23,20,19,6],0x1,0x0,854⟩,
  ⟨[23,20,20,5],0x1,0x0,859⟩,
  ⟨[23,21,12,12],0x1,0x0,880⟩,
  ⟨[23,21,13,11],0x1,0x0,886⟩,
  ⟨[23,21,14,10],0x1,0x0,894⟩,
  ⟨[23,21,15,9],0x1,0x0,901⟩,
  ⟨[23,21,16,8],0x1,0x0,907⟩,
  ⟨[23,21,17,7],0x1,0x0,913⟩]
def gateData130 : Array RowGate := #[
  ⟨[23,21,18,6],0x1,0x0,918⟩,
  ⟨[23,21,19,5],0x1,0x0,922⟩,
  ⟨[23,21,20,4],0x1,0x0,925⟩,
  ⟨[23,22,12,11],0x1,0x0,946⟩,
  ⟨[23,22,13,10],0x1,0x0,952⟩,
  ⟨[23,22,14,9],0x1,0x0,958⟩,
  ⟨[23,22,15,8],0x1,0x0,963⟩,
  ⟨[23,22,16,7],0x1,0x0,967⟩,
  ⟨[23,22,17,6],0x1,0x0,971⟩,
  ⟨[23,22,18,5],0x1,0x0,974⟩,
  ⟨[23,22,19,4],0x1,0x0,976⟩,
  ⟨[23,23,11,11],0x1,0x0,989⟩,
  ⟨[23,23,12,10],0x1,0x0,994⟩,
  ⟨[23,23,13,9],0x1,0x0,998⟩,
  ⟨[23,23,14,8],0x1,0x0,1002⟩,
  ⟨[23,23,15,7],0x1,0x0,1005⟩]
def gateData131 : Array RowGate := #[
  ⟨[23,23,16,6],0x1,0x0,1007⟩,
  ⟨[23,23,17,5],0x1,0x0,1009⟩,
  ⟨[23,23,18,4],0x1,0x0,1010⟩,
  ⟨[24,15,15,14],0x1,0x0,483⟩,
  ⟨[24,16,14,14],0x1,0x0,520⟩,
  ⟨[24,16,15,13],0x1,0x0,529⟩,
  ⟨[24,16,16,12],0x1,0x0,539⟩,
  ⟨[24,17,14,13],0x1,0x0,579⟩,
  ⟨[24,17,15,12],0x1,0x0,588⟩,
  ⟨[24,17,16,11],0x1,0x0,598⟩,
  ⟨[24,17,17,10],0x1,0x0,610⟩,
  ⟨[24,18,13,13],0x1,0x0,643⟩,
  ⟨[24,18,14,12],0x1,0x0,651⟩,
  ⟨[24,18,15,11],0x1,0x0,660⟩,
  ⟨[24,18,16,10],0x1,0x0,670⟩,
  ⟨[24,18,17,9],0x1,0x0,682⟩]
def gateData132 : Array RowGate := #[
  ⟨[24,18,18,8],0x1,0x0,693⟩,
  ⟨[24,19,13,12],0x1,0x0,724⟩,
  ⟨[24,19,14,11],0x1,0x0,732⟩,
  ⟨[24,19,15,10],0x1,0x0,741⟩,
  ⟨[24,19,16,9],0x1,0x0,751⟩,
  ⟨[24,19,17,8],0x1,0x0,761⟩,
  ⟨[24,19,18,7],0x1,0x0,770⟩,
  ⟨[24,19,19,6],0x1,0x0,778⟩,
  ⟨[24,20,12,12],0x1,0x0,801⟩,
  ⟨[24,20,13,11],0x1,0x0,807⟩,
  ⟨[24,20,14,10],0x1,0x0,815⟩,
  ⟨[24,20,15,9],0x1,0x0,824⟩,
  ⟨[24,20,16,8],0x1,0x0,832⟩,
  ⟨[24,20,17,7],0x1,0x0,840⟩,
  ⟨[24,20,18,6],0x1,0x0,847⟩,
  ⟨[24,20,19,5],0x1,0x0,853⟩]
def gateData133 : Array RowGate := #[
  ⟨[24,20,20,4],0x1,0x0,858⟩,
  ⟨[24,21,12,11],0x1,0x0,879⟩,
  ⟨[24,21,13,10],0x1,0x0,885⟩,
  ⟨[24,21,14,9],0x1,0x0,893⟩,
  ⟨[24,21,15,8],0x1,0x0,900⟩,
  ⟨[24,21,16,7],0x1,0x0,906⟩,
  ⟨[24,21,17,6],0x1,0x0,912⟩,
  ⟨[24,21,18,5],0x1,0x0,917⟩,
  ⟨[24,21,19,4],0x1,0x0,921⟩,
  ⟨[24,22,11,11],0x1,0x0,940⟩,
  ⟨[24,22,12,10],0x1,0x0,945⟩,
  ⟨[24,22,13,9],0x1,0x0,951⟩,
  ⟨[24,22,14,8],0x1,0x0,957⟩,
  ⟨[24,22,15,7],0x1,0x0,962⟩,
  ⟨[24,22,16,6],0x1,0x0,966⟩,
  ⟨[24,22,17,5],0x1,0x0,970⟩]
def gateData134 : Array RowGate := #[
  ⟨[24,22,18,4],0x1,0x0,973⟩,
  ⟨[24,23,11,10],0x1,0x0,988⟩,
  ⟨[24,23,12,9],0x1,0x0,993⟩,
  ⟨[24,23,13,8],0x1,0x0,997⟩,
  ⟨[24,23,14,7],0x1,0x0,1001⟩,
  ⟨[24,23,15,6],0x1,0x0,1004⟩,
  ⟨[24,23,16,5],0x1,0x0,1006⟩,
  ⟨[24,23,17,4],0x1,0x0,1008⟩,
  ⟨[24,24,10,10],0x1,0x0,1017⟩,
  ⟨[24,24,11,9],0x1,0x0,1020⟩,
  ⟨[24,24,12,8],0x1,0x0,1023⟩,
  ⟨[24,24,13,7],0x1,0x0,1025⟩,
  ⟨[24,24,14,6],0x1,0x0,1027⟩,
  ⟨[24,24,15,5],0x1,0x0,1028⟩,
  ⟨[25,15,14,14],0x1,0x0,473⟩,
  ⟨[25,15,15,13],0x1,0x0,482⟩]
def gateData135 : Array RowGate := #[
  ⟨[25,16,14,13],0x1,0x0,519⟩,
  ⟨[25,16,15,12],0x1,0x0,528⟩,
  ⟨[25,16,16,11],0x1,0x0,538⟩,
  ⟨[25,17,13,13],0x1,0x0,570⟩,
  ⟨[25,17,14,12],0x1,0x0,578⟩,
  ⟨[25,17,15,11],0x1,0x0,587⟩,
  ⟨[25,17,16,10],0x1,0x0,597⟩,
  ⟨[25,17,17,9],0x1,0x0,609⟩,
  ⟨[25,18,13,12],0x1,0x0,642⟩,
  ⟨[25,18,14,11],0x1,0x0,650⟩,
  ⟨[25,18,15,10],0x1,0x0,659⟩,
  ⟨[25,18,16,9],0x1,0x0,669⟩,
  ⟨[25,18,17,8],0x1,0x0,681⟩,
  ⟨[25,18,18,7],0x1,0x0,692⟩,
  ⟨[25,19,12,12],0x1,0x0,717⟩,
  ⟨[25,19,13,11],0x1,0x0,723⟩]
def gateData136 : Array RowGate := #[
  ⟨[25,19,14,10],0x1,0x0,731⟩,
  ⟨[25,19,15,9],0x1,0x0,740⟩,
  ⟨[25,19,16,8],0x1,0x0,750⟩,
  ⟨[25,19,17,7],0x1,0x0,760⟩,
  ⟨[25,19,18,6],0x1,0x0,769⟩,
  ⟨[25,19,19,5],0x1,0x0,777⟩,
  ⟨[25,20,12,11],0x1,0x0,800⟩,
  ⟨[25,20,13,10],0x1,0x0,806⟩,
  ⟨[25,20,14,9],0x1,0x0,814⟩,
  ⟨[25,20,15,8],0x1,0x0,823⟩,
  ⟨[25,20,16,7],0x1,0x0,831⟩,
  ⟨[25,20,17,6],0x1,0x0,839⟩,
  ⟨[25,20,18,5],0x1,0x0,846⟩,
  ⟨[25,20,19,4],0x1,0x0,852⟩,
  ⟨[25,21,11,11],0x1,0x0,873⟩,
  ⟨[25,21,12,10],0x1,0x0,878⟩]
def gateData137 : Array RowGate := #[
  ⟨[25,21,13,9],0x1,0x0,884⟩,
  ⟨[25,21,14,8],0x1,0x0,892⟩,
  ⟨[25,21,15,7],0x1,0x0,899⟩,
  ⟨[25,21,16,6],0x1,0x0,905⟩,
  ⟨[25,21,17,5],0x1,0x0,911⟩,
  ⟨[25,21,18,4],0x1,0x0,916⟩,
  ⟨[25,22,11,10],0x1,0x0,939⟩,
  ⟨[25,22,12,9],0x1,0x0,944⟩,
  ⟨[25,22,13,8],0x1,0x0,950⟩,
  ⟨[25,22,14,7],0x1,0x0,956⟩,
  ⟨[25,22,15,6],0x1,0x0,961⟩,
  ⟨[25,22,16,5],0x1,0x0,965⟩,
  ⟨[25,22,17,4],0x1,0x0,969⟩,
  ⟨[25,23,10,10],0x1,0x0,984⟩,
  ⟨[25,23,11,9],0x1,0x0,987⟩,
  ⟨[25,23,12,8],0x1,0x0,992⟩]
def gateData138 : Array RowGate := #[
  ⟨[25,23,13,7],0x1,0x0,996⟩,
  ⟨[25,23,14,6],0x1,0x0,1000⟩,
  ⟨[25,23,15,5],0x1,0x0,1003⟩,
  ⟨[25,24,10,9],0x1,0x0,1016⟩,
  ⟨[25,24,11,8],0x1,0x0,1019⟩,
  ⟨[25,24,12,7],0x1,0x0,1022⟩,
  ⟨[25,24,13,6],0x1,0x0,1024⟩,
  ⟨[25,24,14,5],0x1,0x0,1026⟩,
  ⟨[25,25,9,9],0x1,0x0,1033⟩,
  ⟨[25,25,10,8],0x1,0x0,1035⟩,
  ⟨[25,25,11,7],0x1,0x0,1036⟩,
  ⟨[25,25,12,6],0x1,0x0,1037⟩,
  ⟨[26,14,14,14],0x1,0x0,437⟩,
  ⟨[26,15,14,13],0x1,0x0,472⟩,
  ⟨[26,15,15,12],0x1,0x0,481⟩,
  ⟨[26,16,13,13],0x1,0x0,510⟩]
def gateData139 : Array RowGate := #[
  ⟨[26,16,14,12],0x1,0x0,518⟩,
  ⟨[26,16,15,11],0x1,0x0,527⟩,
  ⟨[26,16,16,10],0x1,0x0,537⟩,
  ⟨[26,17,13,12],0x1,0x0,569⟩,
  ⟨[26,17,14,11],0x1,0x0,577⟩,
  ⟨[26,17,15,10],0x1,0x0,586⟩,
  ⟨[26,17,16,9],0x1,0x0,596⟩,
  ⟨[26,17,17,8],0x1,0x0,608⟩,
  ⟨[26,18,12,12],0x1,0x0,635⟩,
  ⟨[26,18,13,11],0x1,0x0,641⟩,
  ⟨[26,18,14,10],0x1,0x0,649⟩,
  ⟨[26,18,15,9],0x1,0x0,658⟩,
  ⟨[26,18,16,8],0x1,0x0,668⟩,
  ⟨[26,18,17,7],0x1,0x0,680⟩,
  ⟨[26,18,18,6],0x1,0x0,691⟩,
  ⟨[26,19,12,11],0x1,0x0,716⟩]
def gateData140 : Array RowGate := #[
  ⟨[26,19,13,10],0x1,0x0,722⟩,
  ⟨[26,19,14,9],0x1,0x0,730⟩,
  ⟨[26,19,15,8],0x1,0x0,739⟩,
  ⟨[26,19,16,7],0x1,0x0,749⟩,
  ⟨[26,19,17,6],0x1,0x0,759⟩,
  ⟨[26,19,18,5],0x1,0x0,768⟩,
  ⟨[26,19,19,4],0x1,0x0,776⟩,
  ⟨[26,20,11,11],0x1,0x0,794⟩,
  ⟨[26,20,12,10],0x1,0x0,799⟩,
  ⟨[26,20,13,9],0x1,0x0,805⟩,
  ⟨[26,20,14,8],0x1,0x0,813⟩,
  ⟨[26,20,15,7],0x1,0x0,822⟩,
  ⟨[26,20,16,6],0x1,0x0,830⟩,
  ⟨[26,20,17,5],0x1,0x0,838⟩,
  ⟨[26,20,18,4],0x1,0x0,845⟩,
  ⟨[26,21,11,10],0x1,0x0,872⟩]
def gateData141 : Array RowGate := #[
  ⟨[26,21,12,9],0x1,0x0,877⟩,
  ⟨[26,21,13,8],0x1,0x0,883⟩,
  ⟨[26,21,14,7],0x1,0x0,891⟩,
  ⟨[26,21,15,6],0x1,0x0,898⟩,
  ⟨[26,21,16,5],0x1,0x0,904⟩,
  ⟨[26,21,17,4],0x1,0x0,910⟩,
  ⟨[26,22,10,10],0x1,0x0,935⟩,
  ⟨[26,22,11,9],0x1,0x0,938⟩,
  ⟨[26,22,12,8],0x1,0x0,943⟩,
  ⟨[26,22,13,7],0x1,0x0,949⟩,
  ⟨[26,22,14,6],0x1,0x0,955⟩,
  ⟨[26,22,15,5],0x1,0x0,960⟩,
  ⟨[26,23,10,9],0x1,0x0,983⟩,
  ⟨[26,23,11,8],0x1,0x0,986⟩,
  ⟨[26,23,12,7],0x1,0x0,991⟩,
  ⟨[26,23,13,6],0x1,0x0,995⟩]
def gateData142 : Array RowGate := #[
  ⟨[26,23,14,5],0x1,0x0,999⟩,
  ⟨[26,24,9,9],0x1,0x0,1013⟩,
  ⟨[26,24,10,8],0x1,0x0,1015⟩,
  ⟨[26,24,11,7],0x1,0x0,1018⟩,
  ⟨[26,24,12,6],0x1,0x0,1021⟩,
  ⟨[26,25,9,8],0x1,0x0,1032⟩,
  ⟨[26,25,10,7],0x1,0x0,1034⟩,
  ⟨[27,14,14,13],0x1,0x0,436⟩,
  ⟨[27,15,13,13],0x1,0x0,463⟩,
  ⟨[27,15,14,12],0x1,0x0,471⟩,
  ⟨[27,15,15,11],0x1,0x0,480⟩,
  ⟨[27,16,13,12],0x1,0x0,509⟩,
  ⟨[27,16,14,11],0x1,0x0,517⟩,
  ⟨[27,16,15,10],0x1,0x0,526⟩,
  ⟨[27,16,16,9],0x1,0x0,536⟩,
  ⟨[27,17,12,12],0x1,0x0,562⟩]
def gateData143 : Array RowGate := #[
  ⟨[27,17,13,11],0x1,0x0,568⟩,
  ⟨[27,17,14,10],0x1,0x0,576⟩,
  ⟨[27,17,15,9],0x1,0x0,585⟩,
  ⟨[27,17,16,8],0x1,0x0,595⟩,
  ⟨[27,17,17,7],0x1,0x0,607⟩,
  ⟨[27,18,12,11],0x1,0x0,634⟩,
  ⟨[27,18,13,10],0x1,0x0,640⟩,
  ⟨[27,18,14,9],0x1,0x0,648⟩,
  ⟨[27,18,15,8],0x1,0x0,657⟩,
  ⟨[27,18,16,7],0x1,0x0,667⟩,
  ⟨[27,18,17,6],0x1,0x0,679⟩,
  ⟨[27,18,18,5],0x1,0x0,690⟩,
  ⟨[27,19,11,11],0x1,0x0,710⟩,
  ⟨[27,19,12,10],0x1,0x0,715⟩,
  ⟨[27,19,13,9],0x1,0x0,721⟩,
  ⟨[27,19,14,8],0x1,0x0,729⟩]
def gateData144 : Array RowGate := #[
  ⟨[27,19,15,7],0x1,0x0,738⟩,
  ⟨[27,19,16,6],0x1,0x0,748⟩,
  ⟨[27,19,17,5],0x1,0x0,758⟩,
  ⟨[27,19,18,4],0x1,0x0,767⟩,
  ⟨[27,20,11,10],0x1,0x0,793⟩,
  ⟨[27,20,12,9],0x1,0x0,798⟩,
  ⟨[27,20,13,8],0x1,0x0,804⟩,
  ⟨[27,20,14,7],0x1,0x0,812⟩,
  ⟨[27,20,15,6],0x1,0x0,821⟩,
  ⟨[27,20,16,5],0x1,0x0,829⟩,
  ⟨[27,20,17,4],0x1,0x0,837⟩,
  ⟨[27,21,10,10],0x1,0x0,868⟩,
  ⟨[27,21,11,9],0x1,0x0,871⟩,
  ⟨[27,21,12,8],0x1,0x0,876⟩,
  ⟨[27,21,13,7],0x1,0x0,882⟩,
  ⟨[27,21,14,6],0x1,0x0,890⟩]
def gateData145 : Array RowGate := #[
  ⟨[27,21,15,5],0x1,0x0,897⟩,
  ⟨[27,22,10,9],0x1,0x0,934⟩,
  ⟨[27,22,11,8],0x1,0x0,937⟩,
  ⟨[27,22,12,7],0x1,0x0,942⟩,
  ⟨[27,22,13,6],0x1,0x0,948⟩,
  ⟨[27,22,14,5],0x1,0x0,954⟩,
  ⟨[27,23,9,9],0x1,0x0,980⟩,
  ⟨[27,23,10,8],0x1,0x0,982⟩,
  ⟨[27,23,11,7],0x1,0x0,985⟩,
  ⟨[27,23,12,6],0x1,0x0,990⟩,
  ⟨[27,24,9,8],0x1,0x0,1012⟩,
  ⟨[27,24,10,7],0x1,0x0,1014⟩,
  ⟨[28,14,13,13],0x1,0x0,427⟩,
  ⟨[28,14,14,12],0x1,0x0,435⟩,
  ⟨[28,15,13,12],0x1,0x0,462⟩,
  ⟨[28,15,14,11],0x1,0x0,470⟩]
def gateData146 : Array RowGate := #[
  ⟨[28,15,15,10],0x1,0x0,479⟩,
  ⟨[28,16,12,12],0x1,0x0,502⟩,
  ⟨[28,16,13,11],0x1,0x0,508⟩,
  ⟨[28,16,14,10],0x1,0x0,516⟩,
  ⟨[28,16,15,9],0x1,0x0,525⟩,
  ⟨[28,16,16,8],0x1,0x0,535⟩,
  ⟨[28,17,12,11],0x1,0x0,561⟩,
  ⟨[28,17,13,10],0x1,0x0,567⟩,
  ⟨[28,17,14,9],0x1,0x0,575⟩,
  ⟨[28,17,15,8],0x1,0x0,584⟩,
  ⟨[28,17,16,7],0x1,0x0,594⟩,
  ⟨[28,17,17,6],0x1,0x0,606⟩,
  ⟨[28,18,11,11],0x1,0x0,628⟩,
  ⟨[28,18,12,10],0x1,0x0,633⟩,
  ⟨[28,18,13,9],0x1,0x0,639⟩,
  ⟨[28,18,14,8],0x1,0x0,647⟩]
def gateData147 : Array RowGate := #[
  ⟨[28,18,15,7],0x1,0x0,656⟩,
  ⟨[28,18,16,6],0x1,0x0,666⟩,
  ⟨[28,18,17,5],0x1,0x0,678⟩,
  ⟨[28,18,18,4],0x1,0x0,689⟩,
  ⟨[28,19,11,10],0x1,0x0,709⟩,
  ⟨[28,19,12,9],0x1,0x0,714⟩,
  ⟨[28,19,13,8],0x1,0x0,720⟩,
  ⟨[28,19,14,7],0x1,0x0,728⟩,
  ⟨[28,19,15,6],0x1,0x0,737⟩,
  ⟨[28,19,16,5],0x1,0x0,747⟩,
  ⟨[28,19,17,4],0x1,0x0,757⟩,
  ⟨[28,20,10,10],0x1,0x0,789⟩,
  ⟨[28,20,11,9],0x1,0x0,792⟩,
  ⟨[28,20,12,8],0x1,0x0,797⟩,
  ⟨[28,20,13,7],0x1,0x0,803⟩,
  ⟨[28,20,14,6],0x1,0x0,811⟩]
def gateData148 : Array RowGate := #[
  ⟨[28,20,15,5],0x1,0x0,820⟩,
  ⟨[28,21,10,9],0x1,0x0,867⟩,
  ⟨[28,21,11,8],0x1,0x0,870⟩,
  ⟨[28,21,12,7],0x1,0x0,875⟩,
  ⟨[28,21,13,6],0x1,0x0,881⟩,
  ⟨[28,21,14,5],0x1,0x0,889⟩,
  ⟨[28,22,9,9],0x1,0x0,931⟩,
  ⟨[28,22,10,8],0x1,0x0,933⟩,
  ⟨[28,22,11,7],0x1,0x0,936⟩,
  ⟨[28,22,12,6],0x1,0x0,941⟩,
  ⟨[28,23,9,8],0x1,0x0,979⟩,
  ⟨[28,23,10,7],0x1,0x0,981⟩,
  ⟨[29,13,13,13],0x1,0x0,401⟩,
  ⟨[29,14,13,12],0x1,0x0,426⟩,
  ⟨[29,14,14,11],0x1,0x0,434⟩,
  ⟨[29,15,12,12],0x1,0x0,455⟩]
def gateData149 : Array RowGate := #[
  ⟨[29,15,13,11],0x1,0x0,461⟩,
  ⟨[29,15,14,10],0x1,0x0,469⟩,
  ⟨[29,15,15,9],0x1,0x0,478⟩,
  ⟨[29,16,12,11],0x1,0x0,501⟩,
  ⟨[29,16,13,10],0x1,0x0,507⟩,
  ⟨[29,16,14,9],0x1,0x0,515⟩,
  ⟨[29,16,15,8],0x1,0x0,524⟩,
  ⟨[29,16,16,7],0x1,0x0,534⟩,
  ⟨[29,17,11,11],0x1,0x0,555⟩,
  ⟨[29,17,12,10],0x1,0x0,560⟩,
  ⟨[29,17,13,9],0x1,0x0,566⟩,
  ⟨[29,17,14,8],0x1,0x0,574⟩,
  ⟨[29,17,15,7],0x1,0x0,583⟩,
  ⟨[29,17,16,6],0x1,0x0,593⟩,
  ⟨[29,17,17,5],0x1,0x0,605⟩,
  ⟨[29,18,11,10],0x1,0x0,627⟩]
def gateData150 : Array RowGate := #[
  ⟨[29,18,12,9],0x1,0x0,632⟩,
  ⟨[29,18,13,8],0x1,0x0,638⟩,
  ⟨[29,18,14,7],0x1,0x0,646⟩,
  ⟨[29,18,15,6],0x1,0x0,655⟩,
  ⟨[29,18,16,5],0x1,0x0,665⟩,
  ⟨[29,18,17,4],0x1,0x0,677⟩,
  ⟨[29,19,10,10],0x1,0x0,705⟩,
  ⟨[29,19,11,9],0x1,0x0,708⟩,
  ⟨[29,19,12,8],0x1,0x0,713⟩,
  ⟨[29,19,13,7],0x1,0x0,719⟩,
  ⟨[29,19,14,6],0x1,0x0,727⟩,
  ⟨[29,19,15,5],0x1,0x0,736⟩,
  ⟨[29,20,10,9],0x1,0x0,788⟩,
  ⟨[29,20,11,8],0x1,0x0,791⟩,
  ⟨[29,20,12,7],0x1,0x0,796⟩,
  ⟨[29,20,13,6],0x1,0x0,802⟩]
def gateData151 : Array RowGate := #[
  ⟨[29,20,14,5],0x1,0x0,810⟩,
  ⟨[29,21,9,9],0x1,0x0,864⟩,
  ⟨[29,21,10,8],0x1,0x0,866⟩,
  ⟨[29,21,11,7],0x1,0x0,869⟩,
  ⟨[29,21,12,6],0x1,0x0,874⟩,
  ⟨[29,22,9,8],0x1,0x0,930⟩,
  ⟨[29,22,10,7],0x1,0x0,932⟩,
  ⟨[30,13,13,12],0x1,0x0,400⟩,
  ⟨[30,14,12,12],0x1,0x0,419⟩,
  ⟨[30,14,13,11],0x1,0x0,425⟩,
  ⟨[30,14,14,10],0x1,0x0,433⟩,
  ⟨[30,15,12,11],0x1,0x0,454⟩,
  ⟨[30,15,13,10],0x1,0x0,460⟩,
  ⟨[30,15,14,9],0x1,0x0,468⟩,
  ⟨[30,15,15,8],0x1,0x0,477⟩,
  ⟨[30,16,11,11],0x1,0x0,495⟩]
def gateData152 : Array RowGate := #[
  ⟨[30,16,12,10],0x1,0x0,500⟩,
  ⟨[30,16,13,9],0x1,0x0,506⟩,
  ⟨[30,16,14,8],0x1,0x0,514⟩,
  ⟨[30,16,15,7],0x1,0x0,523⟩,
  ⟨[30,16,16,6],0x1,0x0,533⟩,
  ⟨[30,17,11,10],0x1,0x0,554⟩,
  ⟨[30,17,12,9],0x1,0x0,559⟩,
  ⟨[30,17,13,8],0x1,0x0,565⟩,
  ⟨[30,17,14,7],0x1,0x0,573⟩,
  ⟨[30,17,15,6],0x1,0x0,582⟩,
  ⟨[30,17,16,5],0x1,0x0,592⟩,
  ⟨[30,17,17,4],0x1,0x0,604⟩,
  ⟨[30,18,10,10],0x1,0x0,623⟩,
  ⟨[30,18,11,9],0x1,0x0,626⟩,
  ⟨[30,18,12,8],0x1,0x0,631⟩,
  ⟨[30,18,13,7],0x1,0x0,637⟩]
def gateData153 : Array RowGate := #[
  ⟨[30,18,14,6],0x1,0x0,645⟩,
  ⟨[30,18,15,5],0x1,0x0,654⟩,
  ⟨[30,19,10,9],0x1,0x0,704⟩,
  ⟨[30,19,11,8],0x1,0x0,707⟩,
  ⟨[30,19,12,7],0x1,0x0,712⟩,
  ⟨[30,19,13,6],0x1,0x0,718⟩,
  ⟨[30,19,14,5],0x1,0x0,726⟩,
  ⟨[30,20,9,9],0x1,0x0,785⟩,
  ⟨[30,20,10,8],0x1,0x0,787⟩,
  ⟨[30,20,11,7],0x1,0x0,790⟩,
  ⟨[30,20,12,6],0x1,0x0,795⟩,
  ⟨[30,21,9,8],0x1,0x0,863⟩,
  ⟨[30,21,10,7],0x1,0x0,865⟩,
  ⟨[31,13,12,12],0x1,0x0,393⟩,
  ⟨[31,13,13,11],0x1,0x0,399⟩,
  ⟨[31,14,12,11],0x1,0x0,418⟩]
def gateData154 : Array RowGate := #[
  ⟨[31,14,13,10],0x1,0x0,424⟩,
  ⟨[31,14,14,9],0x1,0x0,432⟩,
  ⟨[31,15,11,11],0x1,0x0,448⟩,
  ⟨[31,15,12,10],0x1,0x0,453⟩,
  ⟨[31,15,13,9],0x1,0x0,459⟩,
  ⟨[31,15,14,8],0x1,0x0,467⟩,
  ⟨[31,15,15,7],0x1,0x0,476⟩,
  ⟨[31,16,11,10],0x1,0x0,494⟩,
  ⟨[31,16,12,9],0x1,0x0,499⟩,
  ⟨[31,16,13,8],0x1,0x0,505⟩,
  ⟨[31,16,14,7],0x1,0x0,513⟩,
  ⟨[31,16,15,6],0x1,0x0,522⟩,
  ⟨[31,16,16,5],0x1,0x0,532⟩,
  ⟨[31,17,10,10],0x1,0x0,550⟩,
  ⟨[31,17,11,9],0x1,0x0,553⟩,
  ⟨[31,17,12,8],0x1,0x0,558⟩]
def gateData155 : Array RowGate := #[
  ⟨[31,17,13,7],0x1,0x0,564⟩,
  ⟨[31,17,14,6],0x1,0x0,572⟩,
  ⟨[31,17,15,5],0x1,0x0,581⟩,
  ⟨[31,18,10,9],0x1,0x0,622⟩,
  ⟨[31,18,11,8],0x1,0x0,625⟩,
  ⟨[31,18,12,7],0x1,0x0,630⟩,
  ⟨[31,18,13,6],0x1,0x0,636⟩,
  ⟨[31,18,14,5],0x1,0x0,644⟩,
  ⟨[31,19,9,9],0x1,0x0,701⟩,
  ⟨[31,19,10,8],0x1,0x0,703⟩,
  ⟨[31,19,11,7],0x1,0x0,706⟩,
  ⟨[31,19,12,6],0x1,0x0,711⟩,
  ⟨[31,20,9,8],0x1,0x0,784⟩,
  ⟨[31,20,10,7],0x1,0x0,786⟩,
  ⟨[32,12,12,12],0x1,0x0,375⟩,
  ⟨[32,13,12,11],0x1,0x0,392⟩]
def gateData156 : Array RowGate := #[
  ⟨[32,13,13,10],0x1,0x0,398⟩,
  ⟨[32,14,11,11],0x1,0x0,412⟩,
  ⟨[32,14,12,10],0x1,0x0,417⟩,
  ⟨[32,14,13,9],0x1,0x0,423⟩,
  ⟨[32,14,14,8],0x1,0x0,431⟩,
  ⟨[32,15,11,10],0x1,0x0,447⟩,
  ⟨[32,15,12,9],0x1,0x0,452⟩,
  ⟨[32,15,13,8],0x1,0x0,458⟩,
  ⟨[32,15,14,7],0x1,0x0,466⟩,
  ⟨[32,15,15,6],0x1,0x0,475⟩,
  ⟨[32,16,10,10],0x1,0x0,490⟩,
  ⟨[32,16,11,9],0x1,0x0,493⟩,
  ⟨[32,16,12,8],0x1,0x0,498⟩,
  ⟨[32,16,13,7],0x1,0x0,504⟩,
  ⟨[32,16,14,6],0x1,0x0,512⟩,
  ⟨[32,16,15,5],0x1,0x0,521⟩]
def gateData157 : Array RowGate := #[
  ⟨[32,17,10,9],0x1,0x0,549⟩,
  ⟨[32,17,11,8],0x1,0x0,552⟩,
  ⟨[32,17,12,7],0x1,0x0,557⟩,
  ⟨[32,17,13,6],0x1,0x0,563⟩,
  ⟨[32,17,14,5],0x1,0x0,571⟩,
  ⟨[32,18,9,9],0x1,0x0,619⟩,
  ⟨[32,18,10,8],0x1,0x0,621⟩,
  ⟨[32,18,11,7],0x1,0x0,624⟩,
  ⟨[32,18,12,6],0x1,0x0,629⟩,
  ⟨[32,19,9,8],0x1,0x0,700⟩,
  ⟨[32,19,10,7],0x1,0x0,702⟩,
  ⟨[33,12,12,11],0x1,0x0,374⟩,
  ⟨[33,13,11,11],0x1,0x0,386⟩,
  ⟨[33,13,12,10],0x1,0x0,391⟩,
  ⟨[33,13,13,9],0x1,0x0,397⟩,
  ⟨[33,14,11,10],0x1,0x0,411⟩]
def gateData158 : Array RowGate := #[
  ⟨[33,14,12,9],0x1,0x0,416⟩,
  ⟨[33,14,13,8],0x1,0x0,422⟩,
  ⟨[33,14,14,7],0x1,0x0,430⟩,
  ⟨[33,15,10,10],0x1,0x0,443⟩,
  ⟨[33,15,11,9],0x1,0x0,446⟩,
  ⟨[33,15,12,8],0x1,0x0,451⟩,
  ⟨[33,15,13,7],0x1,0x0,457⟩,
  ⟨[33,15,14,6],0x1,0x0,465⟩,
  ⟨[33,15,15,5],0x1,0x0,474⟩,
  ⟨[33,16,10,9],0x1,0x0,489⟩,
  ⟨[33,16,11,8],0x1,0x0,492⟩,
  ⟨[33,16,12,7],0x1,0x0,497⟩,
  ⟨[33,16,13,6],0x1,0x0,503⟩,
  ⟨[33,16,14,5],0x1,0x0,511⟩,
  ⟨[33,17,9,9],0x1,0x0,546⟩,
  ⟨[33,17,10,8],0x1,0x0,548⟩]
def gateData159 : Array RowGate := #[
  ⟨[33,17,11,7],0x1,0x0,551⟩,
  ⟨[33,17,12,6],0x1,0x0,556⟩,
  ⟨[33,18,9,8],0x1,0x0,618⟩,
  ⟨[33,18,10,7],0x1,0x0,620⟩,
  ⟨[34,12,11,11],0x1,0x0,368⟩,
  ⟨[34,12,12,10],0x1,0x0,373⟩,
  ⟨[34,13,11,10],0x1,0x0,385⟩,
  ⟨[34,13,12,9],0x1,0x0,390⟩,
  ⟨[34,13,13,8],0x1,0x0,396⟩,
  ⟨[34,14,10,10],0x1,0x0,407⟩,
  ⟨[34,14,11,9],0x1,0x0,410⟩,
  ⟨[34,14,12,8],0x1,0x0,415⟩,
  ⟨[34,14,13,7],0x1,0x0,421⟩,
  ⟨[34,14,14,6],0x1,0x0,429⟩,
  ⟨[34,15,10,9],0x1,0x0,442⟩,
  ⟨[34,15,11,8],0x1,0x0,445⟩]
def gateData160 : Array RowGate := #[
  ⟨[34,15,12,7],0x1,0x0,450⟩,
  ⟨[34,15,13,6],0x1,0x0,456⟩,
  ⟨[34,15,14,5],0x1,0x0,464⟩,
  ⟨[34,16,9,9],0x1,0x0,486⟩,
  ⟨[34,16,10,8],0x1,0x0,488⟩,
  ⟨[34,16,11,7],0x1,0x0,491⟩,
  ⟨[34,16,12,6],0x1,0x0,496⟩,
  ⟨[34,17,9,8],0x1,0x0,545⟩,
  ⟨[34,17,10,7],0x1,0x0,547⟩,
  ⟨[35,11,11,11],0x1,0x0,357⟩,
  ⟨[35,12,11,10],0x1,0x0,367⟩,
  ⟨[35,12,12,9],0x1,0x0,372⟩,
  ⟨[35,13,10,10],0x1,0x0,381⟩,
  ⟨[35,13,11,9],0x1,0x0,384⟩,
  ⟨[35,13,12,8],0x1,0x0,389⟩,
  ⟨[35,13,13,7],0x1,0x0,395⟩]
def gateData161 : Array RowGate := #[
  ⟨[35,14,10,9],0x1,0x0,406⟩,
  ⟨[35,14,11,8],0x1,0x0,409⟩,
  ⟨[35,14,12,7],0x1,0x0,414⟩,
  ⟨[35,14,13,6],0x1,0x0,420⟩,
  ⟨[35,14,14,5],0x1,0x0,428⟩,
  ⟨[35,15,9,9],0x1,0x0,439⟩,
  ⟨[35,15,10,8],0x1,0x0,441⟩,
  ⟨[35,15,11,7],0x1,0x0,444⟩,
  ⟨[35,15,12,6],0x1,0x0,449⟩,
  ⟨[35,16,9,8],0x1,0x0,485⟩,
  ⟨[35,16,10,7],0x1,0x0,487⟩,
  ⟨[36,11,11,10],0x1,0x0,356⟩,
  ⟨[36,12,10,10],0x1,0x0,363⟩,
  ⟨[36,12,11,9],0x1,0x0,366⟩,
  ⟨[36,12,12,8],0x1,0x0,371⟩,
  ⟨[36,13,10,9],0x1,0x0,380⟩]
def gateData162 : Array RowGate := #[
  ⟨[36,13,11,8],0x1,0x0,383⟩,
  ⟨[36,13,12,7],0x1,0x0,388⟩,
  ⟨[36,13,13,6],0x1,0x0,394⟩,
  ⟨[36,14,9,9],0x1,0x0,403⟩,
  ⟨[36,14,10,8],0x1,0x0,405⟩,
  ⟨[36,14,11,7],0x1,0x0,408⟩,
  ⟨[36,14,12,6],0x1,0x0,413⟩,
  ⟨[36,15,9,8],0x1,0x0,438⟩,
  ⟨[36,15,10,7],0x1,0x0,440⟩,
  ⟨[37,11,10,10],0x1,0x0,352⟩,
  ⟨[37,11,11,9],0x1,0x0,355⟩,
  ⟨[37,12,10,9],0x1,0x0,362⟩,
  ⟨[37,12,11,8],0x1,0x0,365⟩,
  ⟨[37,12,12,7],0x1,0x0,370⟩,
  ⟨[37,13,9,9],0x1,0x0,377⟩,
  ⟨[37,13,10,8],0x1,0x0,379⟩]
def gateData163 : Array RowGate := #[
  ⟨[37,13,11,7],0x1,0x0,382⟩,
  ⟨[37,13,12,6],0x1,0x0,387⟩,
  ⟨[37,14,9,8],0x1,0x0,402⟩,
  ⟨[37,14,10,7],0x1,0x0,404⟩,
  ⟨[38,10,10,10],0x1,0x0,345⟩,
  ⟨[38,11,10,9],0x1,0x0,351⟩,
  ⟨[38,11,11,8],0x1,0x0,354⟩,
  ⟨[38,12,9,9],0x1,0x0,359⟩,
  ⟨[38,12,10,8],0x1,0x0,361⟩,
  ⟨[38,12,11,7],0x1,0x0,364⟩,
  ⟨[38,12,12,6],0x1,0x0,369⟩,
  ⟨[38,13,9,8],0x1,0x0,376⟩,
  ⟨[38,13,10,7],0x1,0x0,378⟩,
  ⟨[39,10,10,9],0x1,0x0,344⟩,
  ⟨[39,11,9,9],0x1,0x0,348⟩,
  ⟨[39,11,10,8],0x1,0x0,350⟩]
def gateData164 : Array RowGate := #[
  ⟨[39,11,11,7],0x1,0x0,353⟩,
  ⟨[39,12,9,8],0x1,0x0,358⟩,
  ⟨[39,12,10,7],0x1,0x0,360⟩,
  ⟨[40,10,9,9],0x1,0x0,341⟩,
  ⟨[40,10,10,8],0x1,0x0,343⟩,
  ⟨[40,11,9,8],0x1,0x0,347⟩,
  ⟨[40,11,10,7],0x1,0x0,349⟩,
  ⟨[41,9,9,9],0x1,0x0,339⟩,
  ⟨[41,10,9,8],0x1,0x0,340⟩,
  ⟨[41,10,10,7],0x1,0x0,342⟩,
  ⟨[42,9,9,8],0x1,0x0,338⟩,
  ⟨[5,14,16,16,17],0x1,0x0,1529⟩,
  ⟨[9,9,9,9,8],0x3,0x8000,1302⟩,
  ⟨[9,9,9,9,9],0x2,0x0,1303⟩,
  ⟨[10,9,9,9,8],0x2,0x0,1302⟩,
  ⟨[10,9,9,9,9],0x2,0x100,1303⟩]
def gateData165 : Array RowGate := #[
  ⟨[10,10,9,9,8],0x2,0x100,1304⟩,
  ⟨[10,10,9,9,9],0x2,0x200,1305⟩,
  ⟨[10,10,10,9,8],0x2,0x200,1306⟩,
  ⟨[10,10,10,9,9],0x2,0x100,1307⟩,
  ⟨[10,10,10,10,7],0x1,0x0,1308⟩,
  ⟨[10,10,10,10,8],0x2,0x100,1309⟩,
  ⟨[10,10,10,10,9],0x1,0x0,1310⟩,
  ⟨[10,10,10,10,10],0x1,0x0,1311⟩,
  ⟨[10,10,10,10,11],0x2,0x200,1312⟩,
  ⟨[11,9,9,9,8],0x2,0x0,1302⟩,
  ⟨[11,9,9,9,9],0x1,0x0,1303⟩,
  ⟨[11,10,9,9,8],0x1,0x0,1304⟩,
  ⟨[11,10,9,9,9],0x1,0x0,1305⟩,
  ⟨[11,10,10,9,8],0x1,0x0,1306⟩,
  ⟨[11,10,10,9,9],0x1,0x0,1307⟩,
  ⟨[11,10,10,10,7],0x1,0x0,1308⟩]
def gateData166 : Array RowGate := #[
  ⟨[11,10,10,10,8],0x1,0x0,1309⟩,
  ⟨[11,10,10,10,9],0x1,0x0,1310⟩,
  ⟨[11,10,10,10,10],0x1,0x0,1311⟩,
  ⟨[11,11,9,9,8],0x1,0x0,1313⟩,
  ⟨[11,11,9,9,9],0x1,0x0,1314⟩,
  ⟨[11,11,10,9,8],0x1,0x0,1315⟩,
  ⟨[11,11,10,9,9],0x1,0x0,1316⟩,
  ⟨[11,11,10,10,7],0x1,0x0,1317⟩,
  ⟨[11,11,10,10,8],0x1,0x0,1318⟩,
  ⟨[11,11,10,10,9],0x1,0x0,1319⟩,
  ⟨[11,11,10,10,10],0x1,0x0,1320⟩,
  ⟨[11,11,11,9,8],0x1,0x0,1321⟩,
  ⟨[11,11,11,9,9],0x1,0x0,1322⟩,
  ⟨[11,11,11,10,7],0x1,0x0,1323⟩,
  ⟨[11,11,11,10,8],0x1,0x0,1324⟩,
  ⟨[11,11,11,10,9],0x1,0x0,1325⟩]
def gateData167 : Array RowGate := #[
  ⟨[11,11,11,10,10],0x1,0x0,1326⟩,
  ⟨[11,11,11,11,7],0x1,0x0,1327⟩,
  ⟨[11,11,11,11,8],0x1,0x0,1328⟩,
  ⟨[11,11,11,11,9],0x1,0x0,1329⟩,
  ⟨[11,11,11,11,10],0x1,0x0,1330⟩,
  ⟨[11,11,11,11,11],0x1,0x0,1331⟩,
  ⟨[12,9,9,9,8],0x1,0x0,1302⟩,
  ⟨[12,9,9,9,9],0x1,0x0,1303⟩,
  ⟨[12,10,9,9,8],0x1,0x0,1304⟩,
  ⟨[12,10,9,9,9],0x1,0x0,1305⟩,
  ⟨[12,10,10,9,8],0x1,0x0,1306⟩,
  ⟨[12,10,10,9,9],0x1,0x0,1307⟩,
  ⟨[12,10,10,10,7],0x1,0x0,1308⟩,
  ⟨[12,10,10,10,8],0x1,0x0,1309⟩,
  ⟨[12,10,10,10,9],0x1,0x0,1310⟩,
  ⟨[12,10,10,10,10],0x1,0x0,1311⟩]
def gateData168 : Array RowGate := #[
  ⟨[12,11,9,9,8],0x1,0x0,1313⟩,
  ⟨[12,11,9,9,9],0x1,0x0,1314⟩,
  ⟨[12,11,10,9,8],0x1,0x0,1315⟩,
  ⟨[12,11,10,9,9],0x1,0x0,1316⟩,
  ⟨[12,11,10,10,7],0x1,0x0,1317⟩,
  ⟨[12,11,10,10,8],0x1,0x0,1318⟩,
  ⟨[12,11,10,10,9],0x1,0x0,1319⟩,
  ⟨[12,11,10,10,10],0x1,0x0,1320⟩,
  ⟨[12,11,11,9,8],0x1,0x0,1321⟩,
  ⟨[12,11,11,9,9],0x1,0x0,1322⟩,
  ⟨[12,11,11,10,7],0x1,0x0,1323⟩,
  ⟨[12,11,11,10,8],0x1,0x0,1324⟩,
  ⟨[12,11,11,10,9],0x1,0x0,1325⟩,
  ⟨[12,11,11,10,10],0x1,0x0,1326⟩,
  ⟨[12,11,11,11,7],0x1,0x0,1327⟩,
  ⟨[12,11,11,11,8],0x1,0x0,1328⟩]
def gateData169 : Array RowGate := #[
  ⟨[12,11,11,11,9],0x1,0x0,1329⟩,
  ⟨[12,11,11,11,10],0x1,0x0,1330⟩,
  ⟨[12,11,11,11,11],0x1,0x0,1331⟩,
  ⟨[12,12,9,9,8],0x1,0x0,1332⟩,
  ⟨[12,12,9,9,9],0x1,0x0,1333⟩,
  ⟨[12,12,10,9,8],0x1,0x0,1334⟩,
  ⟨[12,12,10,9,9],0x1,0x0,1335⟩,
  ⟨[12,12,10,10,7],0x1,0x0,1336⟩,
  ⟨[12,12,10,10,8],0x1,0x0,1337⟩,
  ⟨[12,12,10,10,9],0x1,0x0,1338⟩,
  ⟨[12,12,10,10,10],0x1,0x0,1339⟩,
  ⟨[12,12,11,9,8],0x1,0x0,1340⟩,
  ⟨[12,12,11,9,9],0x1,0x0,1341⟩,
  ⟨[12,12,11,10,7],0x1,0x0,1342⟩,
  ⟨[12,12,11,10,8],0x1,0x0,1343⟩,
  ⟨[12,12,11,10,9],0x1,0x0,1344⟩]
def gateData170 : Array RowGate := #[
  ⟨[12,12,11,10,10],0x1,0x0,1345⟩,
  ⟨[12,12,11,11,7],0x1,0x0,1346⟩,
  ⟨[12,12,11,11,8],0x1,0x0,1347⟩,
  ⟨[12,12,11,11,9],0x1,0x0,1348⟩,
  ⟨[12,12,11,11,10],0x1,0x0,1349⟩,
  ⟨[12,12,12,9,8],0x1,0x0,1351⟩,
  ⟨[12,12,12,9,9],0x1,0x0,1352⟩,
  ⟨[12,12,12,10,7],0x1,0x0,1353⟩,
  ⟨[12,12,12,10,8],0x1,0x0,1354⟩,
  ⟨[12,12,12,10,9],0x1,0x0,1355⟩,
  ⟨[12,12,12,10,10],0x1,0x0,1356⟩,
  ⟨[12,12,12,11,7],0x1,0x0,1357⟩,
  ⟨[12,12,12,11,8],0x1,0x0,1358⟩,
  ⟨[12,12,12,11,9],0x1,0x0,1359⟩,
  ⟨[12,12,12,12,6],0x1,0x0,1362⟩,
  ⟨[12,12,12,12,7],0x1,0x0,1363⟩]
def gateData171 : Array RowGate := #[
  ⟨[12,12,12,12,8],0x1,0x0,1364⟩,
  ⟨[13,9,9,9,8],0x1,0x0,1302⟩,
  ⟨[13,9,9,9,9],0x1,0x0,1303⟩,
  ⟨[13,10,9,9,8],0x1,0x0,1304⟩,
  ⟨[13,10,9,9,9],0x1,0x0,1305⟩,
  ⟨[13,10,10,9,8],0x1,0x0,1306⟩,
  ⟨[13,10,10,9,9],0x1,0x0,1307⟩,
  ⟨[13,10,10,10,7],0x1,0x0,1308⟩,
  ⟨[13,10,10,10,8],0x1,0x0,1309⟩,
  ⟨[13,10,10,10,9],0x1,0x0,1310⟩,
  ⟨[13,10,10,10,10],0x1,0x0,1311⟩,
  ⟨[13,11,9,9,8],0x1,0x0,1313⟩,
  ⟨[13,11,9,9,9],0x1,0x0,1314⟩,
  ⟨[13,11,10,9,8],0x1,0x0,1315⟩,
  ⟨[13,11,10,9,9],0x1,0x0,1316⟩,
  ⟨[13,11,10,10,7],0x1,0x0,1317⟩]
def gateData172 : Array RowGate := #[
  ⟨[13,11,10,10,8],0x1,0x0,1318⟩,
  ⟨[13,11,10,10,9],0x1,0x0,1319⟩,
  ⟨[13,11,10,10,10],0x1,0x0,1320⟩,
  ⟨[13,11,11,9,8],0x1,0x0,1321⟩,
  ⟨[13,11,11,9,9],0x1,0x0,1322⟩,
  ⟨[13,11,11,10,7],0x1,0x0,1323⟩,
  ⟨[13,11,11,10,8],0x1,0x0,1324⟩,
  ⟨[13,11,11,10,9],0x1,0x0,1325⟩,
  ⟨[13,11,11,10,10],0x1,0x0,1326⟩,
  ⟨[13,11,11,11,7],0x1,0x0,1327⟩,
  ⟨[13,11,11,11,8],0x1,0x0,1328⟩,
  ⟨[13,11,11,11,9],0x1,0x0,1329⟩,
  ⟨[13,12,9,9,8],0x1,0x0,1332⟩,
  ⟨[13,12,9,9,9],0x1,0x0,1333⟩,
  ⟨[13,12,10,9,8],0x1,0x0,1334⟩,
  ⟨[13,12,10,9,9],0x1,0x0,1335⟩]
def gateData173 : Array RowGate := #[
  ⟨[13,12,10,10,7],0x1,0x0,1336⟩,
  ⟨[13,12,10,10,8],0x1,0x0,1337⟩,
  ⟨[13,12,10,10,9],0x1,0x0,1338⟩,
  ⟨[13,12,10,10,10],0x1,0x0,1339⟩,
  ⟨[13,12,11,9,8],0x1,0x0,1340⟩,
  ⟨[13,12,11,9,9],0x1,0x0,1341⟩,
  ⟨[13,12,11,10,7],0x1,0x0,1342⟩,
  ⟨[13,12,11,10,8],0x1,0x0,1343⟩,
  ⟨[13,12,11,10,9],0x1,0x0,1344⟩,
  ⟨[13,12,11,11,7],0x1,0x0,1346⟩,
  ⟨[13,12,11,11,8],0x1,0x0,1347⟩,
  ⟨[13,12,12,9,8],0x1,0x0,1351⟩,
  ⟨[13,12,12,9,9],0x1,0x0,1352⟩,
  ⟨[13,12,12,10,7],0x1,0x0,1353⟩,
  ⟨[13,12,12,10,8],0x1,0x0,1354⟩,
  ⟨[13,12,12,11,7],0x1,0x0,1357⟩]
def gateData174 : Array RowGate := #[
  ⟨[13,12,12,12,6],0x1,0x0,1362⟩,
  ⟨[13,13,9,9,8],0x1,0x0,1369⟩,
  ⟨[13,13,9,9,9],0x1,0x0,1370⟩,
  ⟨[13,13,10,9,8],0x1,0x0,1371⟩,
  ⟨[13,13,10,9,9],0x1,0x0,1372⟩,
  ⟨[13,13,10,10,7],0x1,0x0,1373⟩,
  ⟨[13,13,10,10,8],0x1,0x0,1374⟩,
  ⟨[13,13,10,10,9],0x1,0x0,1375⟩,
  ⟨[13,13,11,9,8],0x1,0x0,1377⟩,
  ⟨[13,13,11,9,9],0x1,0x0,1378⟩,
  ⟨[13,13,11,10,7],0x1,0x0,1379⟩,
  ⟨[13,13,11,10,8],0x1,0x0,1380⟩,
  ⟨[13,13,11,11,7],0x1,0x0,1383⟩,
  ⟨[13,13,12,9,8],0x1,0x0,1388⟩,
  ⟨[13,13,12,10,7],0x1,0x0,1390⟩,
  ⟨[14,9,9,9,8],0x1,0x0,1302⟩]
def gateData175 : Array RowGate := #[
  ⟨[14,9,9,9,9],0x1,0x0,1303⟩,
  ⟨[14,10,9,9,8],0x1,0x0,1304⟩,
  ⟨[14,10,9,9,9],0x1,0x0,1305⟩,
  ⟨[14,10,10,9,8],0x1,0x0,1306⟩,
  ⟨[14,10,10,9,9],0x1,0x0,1307⟩,
  ⟨[14,10,10,10,7],0x1,0x0,1308⟩,
  ⟨[14,10,10,10,8],0x1,0x0,1309⟩,
  ⟨[14,10,10,10,9],0x1,0x0,1310⟩,
  ⟨[14,10,10,10,10],0x1,0x0,1311⟩,
  ⟨[14,11,9,9,8],0x1,0x0,1313⟩,
  ⟨[14,11,9,9,9],0x1,0x0,1314⟩,
  ⟨[14,11,10,9,8],0x1,0x0,1315⟩,
  ⟨[14,11,10,9,9],0x1,0x0,1316⟩,
  ⟨[14,11,10,10,7],0x1,0x0,1317⟩,
  ⟨[14,11,10,10,8],0x1,0x0,1318⟩,
  ⟨[14,11,10,10,9],0x1,0x0,1319⟩]
def gateData176 : Array RowGate := #[
  ⟨[14,11,11,9,8],0x1,0x0,1321⟩,
  ⟨[14,11,11,9,9],0x1,0x0,1322⟩,
  ⟨[14,11,11,10,7],0x1,0x0,1323⟩,
  ⟨[14,11,11,10,8],0x1,0x0,1324⟩,
  ⟨[14,11,11,11,7],0x1,0x0,1327⟩,
  ⟨[14,12,9,9,8],0x1,0x0,1332⟩,
  ⟨[14,12,9,9,9],0x1,0x0,1333⟩,
  ⟨[14,12,10,9,8],0x1,0x0,1334⟩,
  ⟨[14,12,10,9,9],0x1,0x0,1335⟩,
  ⟨[14,12,10,10,7],0x1,0x0,1336⟩,
  ⟨[14,12,10,10,8],0x1,0x0,1337⟩,
  ⟨[14,12,11,9,8],0x1,0x0,1340⟩,
  ⟨[14,12,11,10,7],0x1,0x0,1342⟩,
  ⟨[14,13,9,9,8],0x1,0x0,1369⟩,
  ⟨[14,13,9,9,9],0x1,0x0,1370⟩,
  ⟨[14,13,10,9,8],0x1,0x0,1371⟩]
def gateData177 : Array RowGate := #[
  ⟨[14,13,10,10,7],0x1,0x0,1373⟩,
  ⟨[14,14,9,9,8],0x1,0x0,1432⟩,
  ⟨[14,14,14,13,13],0x1,0x0,1520⟩,
  ⟨[14,14,14,14,12],0x1,0x0,1528⟩,
  ⟨[15,9,9,9,8],0x1,0x0,1302⟩,
  ⟨[15,9,9,9,9],0x1,0x0,1303⟩,
  ⟨[15,10,9,9,8],0x1,0x0,1304⟩,
  ⟨[15,10,9,9,9],0x1,0x0,1305⟩,
  ⟨[15,10,10,9,8],0x1,0x0,1306⟩,
  ⟨[15,10,10,9,9],0x1,0x0,1307⟩,
  ⟨[15,10,10,10,7],0x1,0x0,1308⟩,
  ⟨[15,10,10,10,8],0x1,0x0,1309⟩,
  ⟨[15,11,9,9,8],0x1,0x0,1313⟩,
  ⟨[15,11,9,9,9],0x1,0x0,1314⟩,
  ⟨[15,11,10,9,8],0x1,0x0,1315⟩,
  ⟨[15,11,10,10,7],0x1,0x0,1317⟩]
def gateData178 : Array RowGate := #[
  ⟨[15,12,9,9,8],0x1,0x0,1332⟩,
  ⟨[15,14,13,13,13],0x1,0x0,1494⟩,
  ⟨[15,14,14,13,12],0x1,0x0,1519⟩,
  ⟨[15,14,14,14,11],0x1,0x0,1527⟩,
  ⟨[15,15,13,13,12],0x1,0x0,1591⟩,
  ⟨[15,15,14,12,12],0x1,0x0,1609⟩,
  ⟨[15,15,14,13,11],0x1,0x0,1615⟩,
  ⟨[15,15,14,14,10],0x1,0x0,1621⟩,
  ⟨[15,15,15,12,11],0x1,0x0,1638⟩,
  ⟨[15,15,15,13,10],0x1,0x0,1643⟩,
  ⟨[15,15,15,14,9],0x1,0x0,1648⟩,
  ⟨[15,15,15,15,8],0x1,0x0,1652⟩,
  ⟨[16,9,9,9,8],0x1,0x0,1302⟩,
  ⟨[16,9,9,9,9],0x1,0x0,1303⟩,
  ⟨[16,10,9,9,8],0x1,0x0,1304⟩,
  ⟨[16,13,13,13,13],0x1,0x0,1431⟩]
def gateData179 : Array RowGate := #[
  ⟨[16,14,13,13,12],0x1,0x0,1493⟩,
  ⟨[16,14,14,12,12],0x1,0x0,1512⟩,
  ⟨[16,14,14,13,11],0x1,0x0,1518⟩,
  ⟨[16,14,14,14,10],0x1,0x0,1526⟩,
  ⟨[16,15,13,12,12],0x1,0x0,1584⟩,
  ⟨[16,15,13,13,11],0x1,0x0,1590⟩,
  ⟨[16,15,14,12,11],0x1,0x0,1608⟩,
  ⟨[16,15,14,13,10],0x1,0x0,1614⟩,
  ⟨[16,15,14,14,9],0x1,0x0,1620⟩,
  ⟨[16,15,15,11,11],0x1,0x0,1632⟩,
  ⟨[16,15,15,12,10],0x1,0x0,1637⟩,
  ⟨[16,15,15,13,9],0x1,0x0,1642⟩,
  ⟨[16,15,15,14,8],0x1,0x0,1647⟩,
  ⟨[16,15,15,15,7],0x1,0x0,1651⟩,
  ⟨[16,16,12,12,12],0x1,0x0,1689⟩,
  ⟨[16,16,13,12,11],0x1,0x0,1706⟩]
def gateData180 : Array RowGate := #[
  ⟨[16,16,13,13,10],0x1,0x0,1711⟩,
  ⟨[16,16,14,11,11],0x1,0x0,1722⟩,
  ⟨[16,16,14,12,10],0x1,0x0,1727⟩,
  ⟨[16,16,14,13,9],0x1,0x0,1731⟩,
  ⟨[16,16,14,14,8],0x1,0x0,1735⟩,
  ⟨[16,16,15,11,10],0x1,0x0,1745⟩,
  ⟨[16,16,15,12,9],0x1,0x0,1749⟩,
  ⟨[16,16,15,13,8],0x1,0x0,1752⟩,
  ⟨[16,16,15,14,7],0x1,0x0,1755⟩,
  ⟨[16,16,15,15,6],0x1,0x0,1757⟩,
  ⟨[16,16,16,10,10],0x1,0x0,1763⟩,
  ⟨[16,16,16,11,9],0x1,0x0,1766⟩,
  ⟨[16,16,16,12,8],0x1,0x0,1769⟩,
  ⟨[16,16,16,13,7],0x1,0x0,1771⟩,
  ⟨[16,16,16,14,6],0x1,0x0,1772⟩,
  ⟨[16,16,16,15,5],0x1,0x0,1773⟩]
def gateData181 : Array RowGate := #[
  ⟨[17,13,13,13,12],0x1,0x0,1430⟩,
  ⟨[17,14,13,12,12],0x1,0x0,1486⟩,
  ⟨[17,14,13,13,11],0x1,0x0,1492⟩,
  ⟨[17,14,14,12,11],0x1,0x0,1511⟩,
  ⟨[17,14,14,13,10],0x1,0x0,1517⟩,
  ⟨[17,14,14,14,9],0x1,0x0,1525⟩,
  ⟨[17,15,12,12,12],0x1,0x0,1566⟩,
  ⟨[17,15,13,12,11],0x1,0x0,1583⟩,
  ⟨[17,15,13,13,10],0x1,0x0,1589⟩,
  ⟨[17,15,14,11,11],0x1,0x0,1602⟩,
  ⟨[17,15,14,12,10],0x1,0x0,1607⟩,
  ⟨[17,15,14,13,9],0x1,0x0,1613⟩,
  ⟨[17,15,14,14,8],0x1,0x0,1619⟩,
  ⟨[17,15,15,11,10],0x1,0x0,1631⟩,
  ⟨[17,15,15,12,9],0x1,0x0,1636⟩,
  ⟨[17,15,15,13,8],0x1,0x0,1641⟩]
def gateData182 : Array RowGate := #[
  ⟨[17,15,15,14,7],0x1,0x0,1646⟩,
  ⟨[17,15,15,15,6],0x1,0x0,1650⟩,
  ⟨[17,16,12,12,11],0x1,0x0,1688⟩,
  ⟨[17,16,13,11,11],0x1,0x0,1700⟩,
  ⟨[17,16,13,12,10],0x1,0x0,1705⟩,
  ⟨[17,16,13,13,9],0x1,0x0,1710⟩,
  ⟨[17,16,14,11,10],0x1,0x0,1721⟩,
  ⟨[17,16,14,12,9],0x1,0x0,1726⟩,
  ⟨[17,16,14,13,8],0x1,0x0,1730⟩,
  ⟨[17,16,14,14,7],0x1,0x0,1734⟩,
  ⟨[17,16,15,10,10],0x1,0x0,1741⟩,
  ⟨[17,16,15,11,9],0x1,0x0,1744⟩,
  ⟨[17,16,15,12,8],0x1,0x0,1748⟩,
  ⟨[17,16,15,13,7],0x1,0x0,1751⟩,
  ⟨[17,16,15,14,6],0x1,0x0,1754⟩,
  ⟨[17,16,15,15,5],0x1,0x0,1756⟩]
def gateData183 : Array RowGate := #[
  ⟨[17,16,16,10,9],0x1,0x0,1762⟩,
  ⟨[17,16,16,11,8],0x1,0x0,1765⟩,
  ⟨[17,16,16,12,7],0x1,0x0,1768⟩,
  ⟨[17,16,16,13,6],0x1,0x0,1770⟩,
  ⟨[17,17,12,11,11],0x1,0x0,1803⟩,
  ⟨[17,17,12,12,10],0x1,0x0,1808⟩,
  ⟨[17,17,13,11,10],0x1,0x0,1818⟩,
  ⟨[17,17,13,12,9],0x1,0x0,1822⟩,
  ⟨[17,17,13,13,8],0x1,0x0,1825⟩,
  ⟨[17,17,14,10,10],0x1,0x0,1831⟩,
  ⟨[17,17,14,11,9],0x1,0x0,1834⟩,
  ⟨[17,17,14,12,8],0x1,0x0,1837⟩,
  ⟨[17,17,14,13,7],0x1,0x0,1839⟩,
  ⟨[17,17,14,14,6],0x1,0x0,1841⟩,
  ⟨[17,17,15,10,9],0x1,0x0,1846⟩,
  ⟨[17,17,15,11,8],0x1,0x0,1848⟩]
def gateData184 : Array RowGate := #[
  ⟨[17,17,15,12,7],0x1,0x0,1850⟩,
  ⟨[17,17,15,13,6],0x1,0x0,1851⟩,
  ⟨[17,17,15,14,5],0x1,0x0,1852⟩,
  ⟨[17,17,16,9,9],0x1,0x0,1854⟩,
  ⟨[17,17,16,10,8],0x1,0x0,1856⟩,
  ⟨[17,17,16,11,7],0x1,0x0,1857⟩,
  ⟨[17,17,16,12,6],0x1,0x0,1858⟩,
  ⟨[17,17,17,9,8],0x1,0x0,1859⟩,
  ⟨[17,17,17,10,7],0x1,0x0,1860⟩,
  ⟨[18,13,13,12,12],0x1,0x0,1423⟩,
  ⟨[18,13,13,13,11],0x1,0x0,1429⟩,
  ⟨[18,14,12,12,12],0x1,0x0,1468⟩,
  ⟨[18,14,13,12,11],0x1,0x0,1485⟩,
  ⟨[18,14,13,13,10],0x1,0x0,1491⟩,
  ⟨[18,14,14,11,11],0x1,0x0,1505⟩,
  ⟨[18,14,14,12,10],0x1,0x0,1510⟩]
def gateData185 : Array RowGate := #[
  ⟨[18,14,14,13,9],0x1,0x0,1516⟩,
  ⟨[18,14,14,14,8],0x1,0x0,1524⟩,
  ⟨[18,15,12,12,11],0x1,0x0,1565⟩,
  ⟨[18,15,13,11,11],0x1,0x0,1577⟩,
  ⟨[18,15,13,12,10],0x1,0x0,1582⟩,
  ⟨[18,15,13,13,9],0x1,0x0,1588⟩,
  ⟨[18,15,14,11,10],0x1,0x0,1601⟩,
  ⟨[18,15,14,12,9],0x1,0x0,1606⟩,
  ⟨[18,15,14,13,8],0x1,0x0,1612⟩,
  ⟨[18,15,14,14,7],0x1,0x0,1618⟩,
  ⟨[18,15,15,10,10],0x1,0x0,1627⟩,
  ⟨[18,15,15,11,9],0x1,0x0,1630⟩,
  ⟨[18,15,15,12,8],0x1,0x0,1635⟩,
  ⟨[18,15,15,13,7],0x1,0x0,1640⟩,
  ⟨[18,15,15,14,6],0x1,0x0,1645⟩,
  ⟨[18,15,15,15,5],0x1,0x0,1649⟩]
def gateData186 : Array RowGate := #[
  ⟨[18,16,12,11,11],0x1,0x0,1682⟩,
  ⟨[18,16,12,12,10],0x1,0x0,1687⟩,
  ⟨[18,16,13,11,10],0x1,0x0,1699⟩,
  ⟨[18,16,13,12,9],0x1,0x0,1704⟩,
  ⟨[18,16,13,13,8],0x1,0x0,1709⟩,
  ⟨[18,16,14,10,10],0x1,0x0,1717⟩,
  ⟨[18,16,14,11,9],0x1,0x0,1720⟩,
  ⟨[18,16,14,12,8],0x1,0x0,1725⟩,
  ⟨[18,16,14,13,7],0x1,0x0,1729⟩,
  ⟨[18,16,14,14,6],0x1,0x0,1733⟩,
  ⟨[18,16,15,10,9],0x1,0x0,1740⟩,
  ⟨[18,16,15,11,8],0x1,0x0,1743⟩,
  ⟨[18,16,15,12,7],0x1,0x0,1747⟩,
  ⟨[18,16,15,13,6],0x1,0x0,1750⟩,
  ⟨[18,16,15,14,5],0x1,0x0,1753⟩,
  ⟨[18,16,16,9,9],0x1,0x0,1759⟩]
def gateData187 : Array RowGate := #[
  ⟨[18,16,16,10,8],0x1,0x0,1761⟩,
  ⟨[18,16,16,11,7],0x1,0x0,1764⟩,
  ⟨[18,16,16,12,6],0x1,0x0,1767⟩,
  ⟨[18,17,11,11,11],0x1,0x0,1792⟩,
  ⟨[18,17,12,11,10],0x1,0x0,1802⟩,
  ⟨[18,17,12,12,9],0x1,0x0,1807⟩,
  ⟨[18,17,13,10,10],0x1,0x0,1814⟩,
  ⟨[18,17,13,11,9],0x1,0x0,1817⟩,
  ⟨[18,17,13,12,8],0x1,0x0,1821⟩,
  ⟨[18,17,13,13,7],0x1,0x0,1824⟩,
  ⟨[18,17,14,10,9],0x1,0x0,1830⟩,
  ⟨[18,17,14,11,8],0x1,0x0,1833⟩,
  ⟨[18,17,14,12,7],0x1,0x0,1836⟩,
  ⟨[18,17,14,13,6],0x1,0x0,1838⟩,
  ⟨[18,17,14,14,5],0x1,0x0,1840⟩,
  ⟨[18,17,15,9,9],0x1,0x0,1843⟩]
def gateData188 : Array RowGate := #[
  ⟨[18,17,15,10,8],0x1,0x0,1845⟩,
  ⟨[18,17,15,11,7],0x1,0x0,1847⟩,
  ⟨[18,17,15,12,6],0x1,0x0,1849⟩,
  ⟨[18,17,16,9,8],0x1,0x0,1853⟩,
  ⟨[18,17,16,10,7],0x1,0x0,1855⟩,
  ⟨[18,18,11,11,10],0x1,0x0,1879⟩,
  ⟨[18,18,12,10,10],0x1,0x0,1885⟩,
  ⟨[18,18,12,11,9],0x1,0x0,1888⟩,
  ⟨[18,18,12,12,8],0x1,0x0,1891⟩,
  ⟨[18,18,13,10,9],0x1,0x0,1896⟩,
  ⟨[18,18,13,11,8],0x1,0x0,1898⟩,
  ⟨[18,18,13,12,7],0x1,0x0,1900⟩,
  ⟨[18,18,13,13,6],0x1,0x0,1901⟩,
  ⟨[18,18,14,9,9],0x1,0x0,1903⟩,
  ⟨[18,18,14,10,8],0x1,0x0,1905⟩,
  ⟨[18,18,14,11,7],0x1,0x0,1906⟩]
def gateData189 : Array RowGate := #[
  ⟨[18,18,14,12,6],0x1,0x0,1907⟩,
  ⟨[18,18,15,9,8],0x1,0x0,1908⟩,
  ⟨[18,18,15,10,7],0x1,0x0,1909⟩,
  ⟨[19,13,12,12,12],0x1,0x0,1405⟩,
  ⟨[19,13,13,12,11],0x1,0x0,1422⟩,
  ⟨[19,13,13,13,10],0x1,0x0,1428⟩,
  ⟨[19,14,12,12,11],0x1,0x0,1467⟩,
  ⟨[19,14,13,11,11],0x1,0x0,1479⟩,
  ⟨[19,14,13,12,10],0x1,0x0,1484⟩,
  ⟨[19,14,13,13,9],0x1,0x0,1490⟩,
  ⟨[19,14,14,11,10],0x1,0x0,1504⟩,
  ⟨[19,14,14,12,9],0x1,0x0,1509⟩,
  ⟨[19,14,14,13,8],0x1,0x0,1515⟩,
  ⟨[19,14,14,14,7],0x1,0x0,1523⟩,
  ⟨[19,15,12,11,11],0x1,0x0,1559⟩,
  ⟨[19,15,12,12,10],0x1,0x0,1564⟩]
def gateData190 : Array RowGate := #[
  ⟨[19,15,13,11,10],0x1,0x0,1576⟩,
  ⟨[19,15,13,12,9],0x1,0x0,1581⟩,
  ⟨[19,15,13,13,8],0x1,0x0,1587⟩,
  ⟨[19,15,14,10,10],0x1,0x0,1597⟩,
  ⟨[19,15,14,11,9],0x1,0x0,1600⟩,
  ⟨[19,15,14,12,8],0x1,0x0,1605⟩,
  ⟨[19,15,14,13,7],0x1,0x0,1611⟩,
  ⟨[19,15,14,14,6],0x1,0x0,1617⟩,
  ⟨[19,15,15,10,9],0x1,0x0,1626⟩,
  ⟨[19,15,15,11,8],0x1,0x0,1629⟩,
  ⟨[19,15,15,12,7],0x1,0x0,1634⟩,
  ⟨[19,15,15,13,6],0x1,0x0,1639⟩,
  ⟨[19,15,15,14,5],0x1,0x0,1644⟩,
  ⟨[19,16,11,11,11],0x1,0x0,1671⟩,
  ⟨[19,16,12,11,10],0x1,0x0,1681⟩,
  ⟨[19,16,12,12,9],0x1,0x0,1686⟩]
def gateData191 : Array RowGate := #[
  ⟨[19,16,13,10,10],0x1,0x0,1695⟩,
  ⟨[19,16,13,11,9],0x1,0x0,1698⟩,
  ⟨[19,16,13,12,8],0x1,0x0,1703⟩,
  ⟨[19,16,13,13,7],0x1,0x0,1708⟩,
  ⟨[19,16,14,10,9],0x1,0x0,1716⟩,
  ⟨[19,16,14,11,8],0x1,0x0,1719⟩,
  ⟨[19,16,14,12,7],0x1,0x0,1724⟩,
  ⟨[19,16,14,13,6],0x1,0x0,1728⟩,
  ⟨[19,16,14,14,5],0x1,0x0,1732⟩,
  ⟨[19,16,15,9,9],0x1,0x0,1737⟩,
  ⟨[19,16,15,10,8],0x1,0x0,1739⟩,
  ⟨[19,16,15,11,7],0x1,0x0,1742⟩,
  ⟨[19,16,15,12,6],0x1,0x0,1746⟩,
  ⟨[19,16,16,9,8],0x1,0x0,1758⟩,
  ⟨[19,16,16,10,7],0x1,0x0,1760⟩,
  ⟨[19,17,11,11,10],0x1,0x0,1791⟩]
def gateData192 : Array RowGate := #[
  ⟨[19,17,12,10,10],0x1,0x0,1798⟩,
  ⟨[19,17,12,11,9],0x1,0x0,1801⟩,
  ⟨[19,17,12,12,8],0x1,0x0,1806⟩,
  ⟨[19,17,13,10,9],0x1,0x0,1813⟩,
  ⟨[19,17,13,11,8],0x1,0x0,1816⟩,
  ⟨[19,17,13,12,7],0x1,0x0,1820⟩,
  ⟨[19,17,13,13,6],0x1,0x0,1823⟩,
  ⟨[19,17,14,9,9],0x1,0x0,1827⟩,
  ⟨[19,17,14,10,8],0x1,0x0,1829⟩,
  ⟨[19,17,14,11,7],0x1,0x0,1832⟩,
  ⟨[19,17,14,12,6],0x1,0x0,1835⟩,
  ⟨[19,17,15,9,8],0x1,0x0,1842⟩,
  ⟨[19,17,15,10,7],0x1,0x0,1844⟩,
  ⟨[19,18,11,10,10],0x1,0x0,1875⟩,
  ⟨[19,18,11,11,9],0x1,0x0,1878⟩,
  ⟨[19,18,12,10,9],0x1,0x0,1884⟩]
def gateData193 : Array RowGate := #[
  ⟨[19,18,12,11,8],0x1,0x0,1887⟩,
  ⟨[19,18,12,12,7],0x1,0x0,1890⟩,
  ⟨[19,18,13,9,9],0x1,0x0,1893⟩,
  ⟨[19,18,13,10,8],0x1,0x0,1895⟩,
  ⟨[19,18,13,11,7],0x1,0x0,1897⟩,
  ⟨[19,18,13,12,6],0x1,0x0,1899⟩,
  ⟨[19,18,14,9,8],0x1,0x0,1902⟩,
  ⟨[19,18,14,10,7],0x1,0x0,1904⟩,
  ⟨[19,19,10,10,10],0x1,0x0,1921⟩,
  ⟨[19,19,11,10,9],0x1,0x0,1926⟩,
  ⟨[19,19,11,11,8],0x1,0x0,1928⟩,
  ⟨[19,19,12,9,9],0x1,0x0,1930⟩,
  ⟨[19,19,12,10,8],0x1,0x0,1932⟩,
  ⟨[19,19,12,11,7],0x1,0x0,1933⟩,
  ⟨[19,19,12,12,6],0x1,0x0,1934⟩,
  ⟨[19,19,13,9,8],0x1,0x0,1935⟩]
def gateData194 : Array RowGate := #[
  ⟨[19,19,13,10,7],0x1,0x0,1936⟩,
  ⟨[20,12,12,12,12],0x1,0x0,1368⟩,
  ⟨[20,13,12,12,11],0x1,0x0,1404⟩,
  ⟨[20,13,13,11,11],0x1,0x0,1416⟩,
  ⟨[20,13,13,12,10],0x1,0x0,1421⟩,
  ⟨[20,13,13,13,9],0x1,0x0,1427⟩,
  ⟨[20,14,12,11,11],0x1,0x0,1461⟩,
  ⟨[20,14,12,12,10],0x1,0x0,1466⟩,
  ⟨[20,14,13,11,10],0x1,0x0,1478⟩,
  ⟨[20,14,13,12,9],0x1,0x0,1483⟩,
  ⟨[20,14,13,13,8],0x1,0x0,1489⟩,
  ⟨[20,14,14,10,10],0x1,0x0,1500⟩,
  ⟨[20,14,14,11,9],0x1,0x0,1503⟩,
  ⟨[20,14,14,12,8],0x1,0x0,1508⟩,
  ⟨[20,14,14,13,7],0x1,0x0,1514⟩,
  ⟨[20,14,14,14,6],0x1,0x0,1522⟩]
def gateData195 : Array RowGate := #[
  ⟨[20,15,11,11,11],0x1,0x0,1548⟩,
  ⟨[20,15,12,11,10],0x1,0x0,1558⟩,
  ⟨[20,15,12,12,9],0x1,0x0,1563⟩,
  ⟨[20,15,13,10,10],0x1,0x0,1572⟩,
  ⟨[20,15,13,11,9],0x1,0x0,1575⟩,
  ⟨[20,15,13,12,8],0x1,0x0,1580⟩,
  ⟨[20,15,13,13,7],0x1,0x0,1586⟩,
  ⟨[20,15,14,10,9],0x1,0x0,1596⟩,
  ⟨[20,15,14,11,8],0x1,0x0,1599⟩,
  ⟨[20,15,14,12,7],0x1,0x0,1604⟩,
  ⟨[20,15,14,13,6],0x1,0x0,1610⟩,
  ⟨[20,15,14,14,5],0x1,0x0,1616⟩,
  ⟨[20,15,15,9,9],0x1,0x0,1623⟩,
  ⟨[20,15,15,10,8],0x1,0x0,1625⟩,
  ⟨[20,15,15,11,7],0x1,0x0,1628⟩,
  ⟨[20,15,15,12,6],0x1,0x0,1633⟩]
def gateData196 : Array RowGate := #[
  ⟨[20,16,11,11,10],0x1,0x0,1670⟩,
  ⟨[20,16,12,10,10],0x1,0x0,1677⟩,
  ⟨[20,16,12,11,9],0x1,0x0,1680⟩,
  ⟨[20,16,12,12,8],0x1,0x0,1685⟩,
  ⟨[20,16,13,10,9],0x1,0x0,1694⟩,
  ⟨[20,16,13,11,8],0x1,0x0,1697⟩,
  ⟨[20,16,13,12,7],0x1,0x0,1702⟩,
  ⟨[20,16,13,13,6],0x1,0x0,1707⟩,
  ⟨[20,16,14,9,9],0x1,0x0,1713⟩,
  ⟨[20,16,14,10,8],0x1,0x0,1715⟩,
  ⟨[20,16,14,11,7],0x1,0x0,1718⟩,
  ⟨[20,16,14,12,6],0x1,0x0,1723⟩,
  ⟨[20,16,15,9,8],0x1,0x0,1736⟩,
  ⟨[20,16,15,10,7],0x1,0x0,1738⟩,
  ⟨[20,17,11,10,10],0x1,0x0,1787⟩,
  ⟨[20,17,11,11,9],0x1,0x0,1790⟩]
def gateData197 : Array RowGate := #[
  ⟨[20,17,12,10,9],0x1,0x0,1797⟩,
  ⟨[20,17,12,11,8],0x1,0x0,1800⟩,
  ⟨[20,17,12,12,7],0x1,0x0,1805⟩,
  ⟨[20,17,13,9,9],0x1,0x0,1810⟩,
  ⟨[20,17,13,10,8],0x1,0x0,1812⟩,
  ⟨[20,17,13,11,7],0x1,0x0,1815⟩,
  ⟨[20,17,13,12,6],0x1,0x0,1819⟩,
  ⟨[20,17,14,9,8],0x1,0x0,1826⟩,
  ⟨[20,17,14,10,7],0x1,0x0,1828⟩,
  ⟨[20,18,10,10,10],0x1,0x0,1869⟩,
  ⟨[20,18,11,10,9],0x1,0x0,1874⟩,
  ⟨[20,18,11,11,8],0x1,0x0,1877⟩,
  ⟨[20,18,12,9,9],0x1,0x0,1881⟩,
  ⟨[20,18,12,10,8],0x1,0x0,1883⟩,
  ⟨[20,18,12,11,7],0x1,0x0,1886⟩,
  ⟨[20,18,12,12,6],0x1,0x0,1889⟩]
def gateData198 : Array RowGate := #[
  ⟨[20,18,13,9,8],0x1,0x0,1892⟩,
  ⟨[20,18,13,10,7],0x1,0x0,1894⟩,
  ⟨[20,19,10,10,9],0x1,0x0,1920⟩,
  ⟨[20,19,11,9,9],0x1,0x0,1923⟩,
  ⟨[20,19,11,10,8],0x1,0x0,1925⟩,
  ⟨[20,19,11,11,7],0x1,0x0,1927⟩,
  ⟨[20,19,12,9,8],0x1,0x0,1929⟩,
  ⟨[20,19,12,10,7],0x1,0x0,1931⟩,
  ⟨[20,20,10,9,9],0x1,0x0,1950⟩,
  ⟨[20,20,10,10,8],0x1,0x0,1952⟩,
  ⟨[20,20,11,9,8],0x1,0x0,1953⟩,
  ⟨[20,20,11,10,7],0x1,0x0,1954⟩,
  ⟨[21,12,12,12,11],0x1,0x0,1367⟩,
  ⟨[21,13,12,11,11],0x1,0x0,1398⟩,
  ⟨[21,13,12,12,10],0x1,0x0,1403⟩,
  ⟨[21,13,13,11,10],0x1,0x0,1415⟩]
def gateData199 : Array RowGate := #[
  ⟨[21,13,13,12,9],0x1,0x0,1420⟩,
  ⟨[21,13,13,13,8],0x1,0x0,1426⟩,
  ⟨[21,14,11,11,11],0x1,0x0,1450⟩,
  ⟨[21,14,12,11,10],0x1,0x0,1460⟩,
  ⟨[21,14,12,12,9],0x1,0x0,1465⟩,
  ⟨[21,14,13,10,10],0x1,0x0,1474⟩,
  ⟨[21,14,13,11,9],0x1,0x0,1477⟩,
  ⟨[21,14,13,12,8],0x1,0x0,1482⟩,
  ⟨[21,14,13,13,7],0x1,0x0,1488⟩,
  ⟨[21,14,14,10,9],0x1,0x0,1499⟩,
  ⟨[21,14,14,11,8],0x1,0x0,1502⟩,
  ⟨[21,14,14,12,7],0x1,0x0,1507⟩,
  ⟨[21,14,14,13,6],0x1,0x0,1513⟩,
  ⟨[21,14,14,14,5],0x1,0x0,1521⟩,
  ⟨[21,15,11,11,10],0x1,0x0,1547⟩,
  ⟨[21,15,12,10,10],0x1,0x0,1554⟩]
def gateData200 : Array RowGate := #[
  ⟨[21,15,12,11,9],0x1,0x0,1557⟩,
  ⟨[21,15,12,12,8],0x1,0x0,1562⟩,
  ⟨[21,15,13,10,9],0x1,0x0,1571⟩,
  ⟨[21,15,13,11,8],0x1,0x0,1574⟩,
  ⟨[21,15,13,12,7],0x1,0x0,1579⟩,
  ⟨[21,15,13,13,6],0x1,0x0,1585⟩,
  ⟨[21,15,14,9,9],0x1,0x0,1593⟩,
  ⟨[21,15,14,10,8],0x1,0x0,1595⟩,
  ⟨[21,15,14,11,7],0x1,0x0,1598⟩,
  ⟨[21,15,14,12,6],0x1,0x0,1603⟩,
  ⟨[21,15,15,9,8],0x1,0x0,1622⟩,
  ⟨[21,15,15,10,7],0x1,0x0,1624⟩,
  ⟨[21,16,11,10,10],0x1,0x0,1666⟩,
  ⟨[21,16,11,11,9],0x1,0x0,1669⟩,
  ⟨[21,16,12,10,9],0x1,0x0,1676⟩,
  ⟨[21,16,12,11,8],0x1,0x0,1679⟩]
def gateData201 : Array RowGate := #[
  ⟨[21,16,12,12,7],0x1,0x0,1684⟩,
  ⟨[21,16,13,9,9],0x1,0x0,1691⟩,
  ⟨[21,16,13,10,8],0x1,0x0,1693⟩,
  ⟨[21,16,13,11,7],0x1,0x0,1696⟩,
  ⟨[21,16,13,12,6],0x1,0x0,1701⟩,
  ⟨[21,16,14,9,8],0x1,0x0,1712⟩,
  ⟨[21,16,14,10,7],0x1,0x0,1714⟩,
  ⟨[21,17,10,10,10],0x1,0x0,1781⟩,
  ⟨[21,17,11,10,9],0x1,0x0,1786⟩,
  ⟨[21,17,11,11,8],0x1,0x0,1789⟩,
  ⟨[21,17,12,9,9],0x1,0x0,1794⟩,
  ⟨[21,17,12,10,8],0x1,0x0,1796⟩,
  ⟨[21,17,12,11,7],0x1,0x0,1799⟩,
  ⟨[21,17,12,12,6],0x1,0x0,1804⟩,
  ⟨[21,17,13,9,8],0x1,0x0,1809⟩,
  ⟨[21,17,13,10,7],0x1,0x0,1811⟩]
def gateData202 : Array RowGate := #[
  ⟨[21,18,10,10,9],0x1,0x0,1868⟩,
  ⟨[21,18,11,9,9],0x1,0x0,1871⟩,
  ⟨[21,18,11,10,8],0x1,0x0,1873⟩,
  ⟨[21,18,11,11,7],0x1,0x0,1876⟩,
  ⟨[21,18,12,9,8],0x1,0x0,1880⟩,
  ⟨[21,18,12,10,7],0x1,0x0,1882⟩,
  ⟨[21,19,10,9,9],0x1,0x0,1917⟩,
  ⟨[21,19,10,10,8],0x1,0x0,1919⟩,
  ⟨[21,19,11,9,8],0x1,0x0,1922⟩,
  ⟨[21,19,11,10,7],0x1,0x0,1924⟩,
  ⟨[21,20,9,9,9],0x1,0x0,1948⟩,
  ⟨[21,20,10,9,8],0x1,0x0,1949⟩,
  ⟨[21,20,10,10,7],0x1,0x0,1951⟩,
  ⟨[21,21,9,9,8],0x1,0x0,1974⟩,
  ⟨[22,12,12,11,11],0x1,0x0,1361⟩,
  ⟨[22,12,12,12,10],0x1,0x0,1366⟩]
def gateData203 : Array RowGate := #[
  ⟨[22,13,11,11,11],0x1,0x0,1387⟩,
  ⟨[22,13,12,11,10],0x1,0x0,1397⟩,
  ⟨[22,13,12,12,9],0x1,0x0,1402⟩,
  ⟨[22,13,13,10,10],0x1,0x0,1411⟩,
  ⟨[22,13,13,11,9],0x1,0x0,1414⟩,
  ⟨[22,13,13,12,8],0x1,0x0,1419⟩,
  ⟨[22,13,13,13,7],0x1,0x0,1425⟩,
  ⟨[22,14,11,11,10],0x1,0x0,1449⟩,
  ⟨[22,14,12,10,10],0x1,0x0,1456⟩,
  ⟨[22,14,12,11,9],0x1,0x0,1459⟩,
  ⟨[22,14,12,12,8],0x1,0x0,1464⟩,
  ⟨[22,14,13,10,9],0x1,0x0,1473⟩,
  ⟨[22,14,13,11,8],0x1,0x0,1476⟩,
  ⟨[22,14,13,12,7],0x1,0x0,1481⟩,
  ⟨[22,14,13,13,6],0x1,0x0,1487⟩,
  ⟨[22,14,14,9,9],0x1,0x0,1496⟩]
def gateData204 : Array RowGate := #[
  ⟨[22,14,14,10,8],0x1,0x0,1498⟩,
  ⟨[22,14,14,11,7],0x1,0x0,1501⟩,
  ⟨[22,14,14,12,6],0x1,0x0,1506⟩,
  ⟨[22,15,11,10,10],0x1,0x0,1543⟩,
  ⟨[22,15,11,11,9],0x1,0x0,1546⟩,
  ⟨[22,15,12,10,9],0x1,0x0,1553⟩,
  ⟨[22,15,12,11,8],0x1,0x0,1556⟩,
  ⟨[22,15,12,12,7],0x1,0x0,1561⟩,
  ⟨[22,15,13,9,9],0x1,0x0,1568⟩,
  ⟨[22,15,13,10,8],0x1,0x0,1570⟩,
  ⟨[22,15,13,11,7],0x1,0x0,1573⟩,
  ⟨[22,15,13,12,6],0x1,0x0,1578⟩,
  ⟨[22,15,14,9,8],0x1,0x0,1592⟩,
  ⟨[22,15,14,10,7],0x1,0x0,1594⟩,
  ⟨[22,16,10,10,10],0x1,0x0,1660⟩,
  ⟨[22,16,11,10,9],0x1,0x0,1665⟩]
def gateData205 : Array RowGate := #[
  ⟨[22,16,11,11,8],0x1,0x0,1668⟩,
  ⟨[22,16,12,9,9],0x1,0x0,1673⟩,
  ⟨[22,16,12,10,8],0x1,0x0,1675⟩,
  ⟨[22,16,12,11,7],0x1,0x0,1678⟩,
  ⟨[22,16,12,12,6],0x1,0x0,1683⟩,
  ⟨[22,16,13,9,8],0x1,0x0,1690⟩,
  ⟨[22,16,13,10,7],0x1,0x0,1692⟩,
  ⟨[22,17,10,10,9],0x1,0x0,1780⟩,
  ⟨[22,17,11,9,9],0x1,0x0,1783⟩,
  ⟨[22,17,11,10,8],0x1,0x0,1785⟩,
  ⟨[22,17,11,11,7],0x1,0x0,1788⟩,
  ⟨[22,17,12,9,8],0x1,0x0,1793⟩,
  ⟨[22,17,12,10,7],0x1,0x0,1795⟩,
  ⟨[22,18,10,9,9],0x1,0x0,1865⟩,
  ⟨[22,18,10,10,8],0x1,0x0,1867⟩,
  ⟨[22,18,11,9,8],0x1,0x0,1870⟩]
def gateData206 : Array RowGate := #[
  ⟨[22,18,11,10,7],0x1,0x0,1872⟩,
  ⟨[22,19,9,9,9],0x1,0x0,1915⟩,
  ⟨[22,19,10,9,8],0x1,0x0,1916⟩,
  ⟨[22,19,10,10,7],0x1,0x0,1918⟩,
  ⟨[22,20,9,9,8],0x1,0x0,1947⟩,
  ⟨[23,12,11,11,11],0x1,0x0,1350⟩,
  ⟨[23,12,12,11,10],0x1,0x0,1360⟩,
  ⟨[23,12,12,12,9],0x1,0x0,1365⟩,
  ⟨[23,13,11,11,10],0x1,0x0,1386⟩,
  ⟨[23,13,12,10,10],0x1,0x0,1393⟩,
  ⟨[23,13,12,11,9],0x1,0x0,1396⟩,
  ⟨[23,13,12,12,8],0x1,0x0,1401⟩,
  ⟨[23,13,13,10,9],0x1,0x0,1410⟩,
  ⟨[23,13,13,11,8],0x1,0x0,1413⟩,
  ⟨[23,13,13,12,7],0x1,0x0,1418⟩,
  ⟨[23,13,13,13,6],0x1,0x0,1424⟩]
def gateData207 : Array RowGate := #[
  ⟨[23,14,11,10,10],0x1,0x0,1445⟩,
  ⟨[23,14,11,11,9],0x1,0x0,1448⟩,
  ⟨[23,14,12,10,9],0x1,0x0,1455⟩,
  ⟨[23,14,12,11,8],0x1,0x0,1458⟩,
  ⟨[23,14,12,12,7],0x1,0x0,1463⟩,
  ⟨[23,14,13,9,9],0x1,0x0,1470⟩,
  ⟨[23,14,13,10,8],0x1,0x0,1472⟩,
  ⟨[23,14,13,11,7],0x1,0x0,1475⟩,
  ⟨[23,14,13,12,6],0x1,0x0,1480⟩,
  ⟨[23,14,14,9,8],0x1,0x0,1495⟩,
  ⟨[23,14,14,10,7],0x1,0x0,1497⟩,
  ⟨[23,15,10,10,10],0x1,0x0,1537⟩,
  ⟨[23,15,11,10,9],0x1,0x0,1542⟩,
  ⟨[23,15,11,11,8],0x1,0x0,1545⟩,
  ⟨[23,15,12,9,9],0x1,0x0,1550⟩,
  ⟨[23,15,12,10,8],0x1,0x0,1552⟩]
def gateData208 : Array RowGate := #[
  ⟨[23,15,12,11,7],0x1,0x0,1555⟩,
  ⟨[23,15,12,12,6],0x1,0x0,1560⟩,
  ⟨[23,15,13,9,8],0x1,0x0,1567⟩,
  ⟨[23,15,13,10,7],0x1,0x0,1569⟩,
  ⟨[23,16,10,10,9],0x1,0x0,1659⟩,
  ⟨[23,16,11,9,9],0x1,0x0,1662⟩,
  ⟨[23,16,11,10,8],0x1,0x0,1664⟩,
  ⟨[23,16,11,11,7],0x1,0x0,1667⟩,
  ⟨[23,16,12,9,8],0x1,0x0,1672⟩,
  ⟨[23,16,12,10,7],0x1,0x0,1674⟩,
  ⟨[23,17,10,9,9],0x1,0x0,1777⟩,
  ⟨[23,17,10,10,8],0x1,0x0,1779⟩,
  ⟨[23,17,11,9,8],0x1,0x0,1782⟩,
  ⟨[23,17,11,10,7],0x1,0x0,1784⟩,
  ⟨[23,18,9,9,9],0x1,0x0,1863⟩,
  ⟨[23,18,10,9,8],0x1,0x0,1864⟩]
def gateData209 : Array RowGate := #[
  ⟨[23,18,10,10,7],0x1,0x0,1866⟩,
  ⟨[23,19,9,9,8],0x1,0x0,1914⟩,
  ⟨[24,11,11,11,11],0x1,0x0,1331⟩,
  ⟨[24,12,11,11,10],0x1,0x0,1349⟩,
  ⟨[24,12,12,10,10],0x1,0x0,1356⟩,
  ⟨[24,12,12,11,9],0x1,0x0,1359⟩,
  ⟨[24,12,12,12,8],0x1,0x0,1364⟩,
  ⟨[24,13,11,10,10],0x1,0x0,1382⟩,
  ⟨[24,13,11,11,9],0x1,0x0,1385⟩,
  ⟨[24,13,12,10,9],0x1,0x0,1392⟩,
  ⟨[24,13,12,11,8],0x1,0x0,1395⟩,
  ⟨[24,13,12,12,7],0x1,0x0,1400⟩,
  ⟨[24,13,13,9,9],0x1,0x0,1407⟩,
  ⟨[24,13,13,10,8],0x1,0x0,1409⟩,
  ⟨[24,13,13,11,7],0x1,0x0,1412⟩,
  ⟨[24,13,13,12,6],0x1,0x0,1417⟩]
def gateData210 : Array RowGate := #[
  ⟨[24,14,10,10,10],0x1,0x0,1439⟩,
  ⟨[24,14,11,10,9],0x1,0x0,1444⟩,
  ⟨[24,14,11,11,8],0x1,0x0,1447⟩,
  ⟨[24,14,12,9,9],0x1,0x0,1452⟩,
  ⟨[24,14,12,10,8],0x1,0x0,1454⟩,
  ⟨[24,14,12,11,7],0x1,0x0,1457⟩,
  ⟨[24,14,12,12,6],0x1,0x0,1462⟩,
  ⟨[24,14,13,9,8],0x1,0x0,1469⟩,
  ⟨[24,14,13,10,7],0x1,0x0,1471⟩,
  ⟨[24,15,10,10,9],0x1,0x0,1536⟩,
  ⟨[24,15,11,9,9],0x1,0x0,1539⟩,
  ⟨[24,15,11,10,8],0x1,0x0,1541⟩,
  ⟨[24,15,11,11,7],0x1,0x0,1544⟩,
  ⟨[24,15,12,9,8],0x1,0x0,1549⟩,
  ⟨[24,15,12,10,7],0x1,0x0,1551⟩,
  ⟨[24,16,10,9,9],0x1,0x0,1656⟩]
def gateData211 : Array RowGate := #[
  ⟨[24,16,10,10,8],0x1,0x0,1658⟩,
  ⟨[24,16,11,9,8],0x1,0x0,1661⟩,
  ⟨[24,16,11,10,7],0x1,0x0,1663⟩,
  ⟨[24,17,9,9,9],0x1,0x0,1775⟩,
  ⟨[24,17,10,9,8],0x1,0x0,1776⟩,
  ⟨[24,17,10,10,7],0x1,0x0,1778⟩,
  ⟨[24,18,9,9,8],0x1,0x0,1862⟩,
  ⟨[25,11,11,11,10],0x1,0x0,1330⟩,
  ⟨[25,12,11,10,10],0x1,0x0,1345⟩,
  ⟨[25,12,11,11,9],0x1,0x0,1348⟩,
  ⟨[25,12,12,10,9],0x1,0x0,1355⟩,
  ⟨[25,12,12,11,8],0x1,0x0,1358⟩,
  ⟨[25,12,12,12,7],0x1,0x0,1363⟩,
  ⟨[25,13,10,10,10],0x1,0x0,1376⟩,
  ⟨[25,13,11,10,9],0x1,0x0,1381⟩,
  ⟨[25,13,11,11,8],0x1,0x0,1384⟩]
def gateData212 : Array RowGate := #[
  ⟨[25,13,12,9,9],0x1,0x0,1389⟩,
  ⟨[25,13,12,10,8],0x1,0x0,1391⟩,
  ⟨[25,13,12,11,7],0x1,0x0,1394⟩,
  ⟨[25,13,12,12,6],0x1,0x0,1399⟩,
  ⟨[25,13,13,9,8],0x1,0x0,1406⟩,
  ⟨[25,13,13,10,7],0x1,0x0,1408⟩,
  ⟨[25,14,10,10,9],0x1,0x0,1438⟩,
  ⟨[25,14,11,9,9],0x1,0x0,1441⟩,
  ⟨[25,14,11,10,8],0x1,0x0,1443⟩,
  ⟨[25,14,11,11,7],0x1,0x0,1446⟩,
  ⟨[25,14,12,9,8],0x1,0x0,1451⟩,
  ⟨[25,14,12,10,7],0x1,0x0,1453⟩,
  ⟨[25,15,10,9,9],0x1,0x0,1533⟩,
  ⟨[25,15,10,10,8],0x1,0x0,1535⟩,
  ⟨[25,15,11,9,8],0x1,0x0,1538⟩,
  ⟨[25,15,11,10,7],0x1,0x0,1540⟩]
def gateData213 : Array RowGate := #[
  ⟨[25,16,9,9,9],0x1,0x0,1654⟩,
  ⟨[25,16,10,9,8],0x1,0x0,1655⟩,
  ⟨[25,16,10,10,7],0x1,0x0,1657⟩,
  ⟨[25,17,9,9,8],0x1,0x0,1774⟩,
  ⟨[26,11,11,10,10],0x1,0x0,1326⟩,
  ⟨[26,11,11,11,9],0x1,0x0,1329⟩,
  ⟨[26,12,10,10,10],0x1,0x0,1339⟩,
  ⟨[26,12,11,10,9],0x1,0x0,1344⟩,
  ⟨[26,12,11,11,8],0x1,0x0,1347⟩,
  ⟨[26,12,12,9,9],0x1,0x0,1352⟩,
  ⟨[26,12,12,10,8],0x1,0x0,1354⟩,
  ⟨[26,12,12,11,7],0x1,0x0,1357⟩,
  ⟨[26,12,12,12,6],0x1,0x0,1362⟩,
  ⟨[26,13,10,10,9],0x1,0x0,1375⟩,
  ⟨[26,13,11,9,9],0x1,0x0,1378⟩,
  ⟨[26,13,11,10,8],0x1,0x0,1380⟩]
def gateData214 : Array RowGate := #[
  ⟨[26,13,11,11,7],0x1,0x0,1383⟩,
  ⟨[26,13,12,9,8],0x1,0x0,1388⟩,
  ⟨[26,13,12,10,7],0x1,0x0,1390⟩,
  ⟨[26,14,10,9,9],0x1,0x0,1435⟩,
  ⟨[26,14,10,10,8],0x1,0x0,1437⟩,
  ⟨[26,14,11,9,8],0x1,0x0,1440⟩,
  ⟨[26,14,11,10,7],0x1,0x0,1442⟩,
  ⟨[26,15,9,9,9],0x1,0x0,1531⟩,
  ⟨[26,15,10,9,8],0x1,0x0,1532⟩,
  ⟨[26,15,10,10,7],0x1,0x0,1534⟩,
  ⟨[26,16,9,9,8],0x1,0x0,1653⟩,
  ⟨[27,11,10,10,10],0x1,0x0,1320⟩,
  ⟨[27,11,11,10,9],0x1,0x0,1325⟩,
  ⟨[27,11,11,11,8],0x1,0x0,1328⟩,
  ⟨[27,12,10,10,9],0x1,0x0,1338⟩,
  ⟨[27,12,11,9,9],0x1,0x0,1341⟩]
def gateData215 : Array RowGate := #[
  ⟨[27,12,11,10,8],0x1,0x0,1343⟩,
  ⟨[27,12,11,11,7],0x1,0x0,1346⟩,
  ⟨[27,12,12,9,8],0x1,0x0,1351⟩,
  ⟨[27,12,12,10,7],0x1,0x0,1353⟩,
  ⟨[27,13,10,9,9],0x1,0x0,1372⟩,
  ⟨[27,13,10,10,8],0x1,0x0,1374⟩,
  ⟨[27,13,11,9,8],0x1,0x0,1377⟩,
  ⟨[27,13,11,10,7],0x1,0x0,1379⟩,
  ⟨[27,14,9,9,9],0x1,0x0,1433⟩,
  ⟨[27,14,10,9,8],0x1,0x0,1434⟩,
  ⟨[27,14,10,10,7],0x1,0x0,1436⟩,
  ⟨[27,15,9,9,8],0x1,0x0,1530⟩,
  ⟨[28,10,10,10,10],0x1,0x0,1311⟩,
  ⟨[28,11,10,10,9],0x1,0x0,1319⟩,
  ⟨[28,11,11,9,9],0x1,0x0,1322⟩,
  ⟨[28,11,11,10,8],0x1,0x0,1324⟩]
def gateData216 : Array RowGate := #[
  ⟨[28,11,11,11,7],0x1,0x0,1327⟩,
  ⟨[28,12,10,9,9],0x1,0x0,1335⟩,
  ⟨[28,12,10,10,8],0x1,0x0,1337⟩,
  ⟨[28,12,11,9,8],0x1,0x0,1340⟩,
  ⟨[28,12,11,10,7],0x1,0x0,1342⟩,
  ⟨[28,13,9,9,9],0x1,0x0,1370⟩,
  ⟨[28,13,10,9,8],0x1,0x0,1371⟩,
  ⟨[28,13,10,10,7],0x1,0x0,1373⟩,
  ⟨[28,14,9,9,8],0x1,0x0,1432⟩,
  ⟨[29,10,10,10,9],0x1,0x0,1310⟩,
  ⟨[29,11,10,9,9],0x1,0x0,1316⟩,
  ⟨[29,11,10,10,8],0x1,0x0,1318⟩,
  ⟨[29,11,11,9,8],0x1,0x0,1321⟩,
  ⟨[29,11,11,10,7],0x1,0x0,1323⟩,
  ⟨[29,12,9,9,9],0x1,0x0,1333⟩,
  ⟨[29,12,10,9,8],0x1,0x0,1334⟩]
def gateData217 : Array RowGate := #[
  ⟨[29,12,10,10,7],0x1,0x0,1336⟩,
  ⟨[29,13,9,9,8],0x1,0x0,1369⟩,
  ⟨[30,10,10,9,9],0x1,0x0,1307⟩,
  ⟨[30,10,10,10,8],0x1,0x0,1309⟩,
  ⟨[30,11,9,9,9],0x1,0x0,1314⟩,
  ⟨[30,11,10,9,8],0x1,0x0,1315⟩,
  ⟨[30,11,10,10,7],0x1,0x0,1317⟩,
  ⟨[30,12,9,9,8],0x1,0x0,1332⟩,
  ⟨[31,10,9,9,9],0x1,0x0,1305⟩,
  ⟨[31,10,10,9,8],0x1,0x0,1306⟩,
  ⟨[31,10,10,10,7],0x1,0x0,1308⟩,
  ⟨[31,11,9,9,8],0x1,0x0,1313⟩,
  ⟨[32,9,9,9,9],0x1,0x0,1303⟩,
  ⟨[32,10,9,9,8],0x1,0x0,1304⟩,
  ⟨[33,9,9,9,8],0x1,0x0,1302⟩,
  ⟨[9,9,9,9,9,8],0x1,0x0,2636⟩]
def gateData218 : Array RowGate := #[
  ⟨[9,9,9,9,9,9],0x1,0x0,2637⟩,
  ⟨[10,9,9,9,9,8],0x1,0x0,2636⟩,
  ⟨[10,9,9,9,9,9],0x1,0x0,2637⟩,
  ⟨[10,10,9,9,9,8],0x1,0x0,2638⟩,
  ⟨[10,10,9,9,9,9],0x1,0x0,2639⟩,
  ⟨[10,10,10,9,9,8],0x1,0x0,2640⟩,
  ⟨[10,10,10,9,9,9],0x1,0x0,2641⟩,
  ⟨[10,10,10,10,9,8],0x1,0x0,2642⟩,
  ⟨[10,10,10,10,9,9],0x1,0x0,2643⟩,
  ⟨[10,10,10,10,10,8],0x1,0x0,2645⟩,
  ⟨[10,10,10,10,10,11],0x1,0x0,2648⟩,
  ⟨[11,9,9,9,9,8],0x1,0x0,2636⟩,
  ⟨[11,9,9,9,9,9],0x1,0x0,2637⟩,
  ⟨[11,10,9,9,9,8],0x1,0x0,2638⟩,
  ⟨[11,10,9,9,9,9],0x1,0x0,2639⟩,
  ⟨[11,10,10,9,9,8],0x1,0x0,2640⟩]
def gateData219 : Array RowGate := #[
  ⟨[11,11,9,9,9,8],0x1,0x0,2649⟩,
  ⟨[12,9,9,9,9,8],0x1,0x0,2636⟩,
  ⟨[12,12,11,11,11,11],0x1,0x0,2706⟩,
  ⟨[12,12,12,11,11,10],0x1,0x0,2724⟩,
  ⟨[12,12,12,12,10,10],0x1,0x0,2730⟩,
  ⟨[12,12,12,12,11,9],0x1,0x0,2733⟩,
  ⟨[12,12,12,12,12,8],0x1,0x0,2736⟩,
  ⟨[13,11,11,11,11,11],0x1,0x0,2677⟩,
  ⟨[13,12,11,11,11,10],0x1,0x0,2705⟩,
  ⟨[13,12,12,11,10,10],0x1,0x0,2720⟩,
  ⟨[13,12,12,11,11,9],0x1,0x0,2723⟩,
  ⟨[13,12,12,12,10,9],0x1,0x0,2729⟩,
  ⟨[13,12,12,12,11,8],0x1,0x0,2732⟩,
  ⟨[13,12,12,12,12,7],0x1,0x0,2735⟩,
  ⟨[13,13,11,11,10,10],0x1,0x0,2760⟩,
  ⟨[13,13,11,11,11,9],0x1,0x0,2763⟩]
def gateData220 : Array RowGate := #[
  ⟨[13,13,12,10,10,10],0x1,0x0,2771⟩,
  ⟨[13,13,12,11,10,9],0x1,0x0,2776⟩,
  ⟨[13,13,12,11,11,8],0x1,0x0,2778⟩,
  ⟨[13,13,12,12,9,9],0x1,0x0,2780⟩,
  ⟨[13,13,12,12,10,8],0x1,0x0,2782⟩,
  ⟨[13,13,12,12,11,7],0x1,0x0,2783⟩,
  ⟨[13,13,12,12,12,6],0x1,0x0,2784⟩,
  ⟨[13,13,13,10,10,9],0x1,0x0,2791⟩,
  ⟨[13,13,13,11,9,9],0x1,0x0,2793⟩,
  ⟨[13,13,13,11,10,8],0x1,0x0,2795⟩,
  ⟨[13,13,13,11,11,7],0x1,0x0,2796⟩,
  ⟨[13,13,13,12,9,8],0x1,0x0,2797⟩,
  ⟨[13,13,13,12,10,7],0x1,0x0,2798⟩,
  ⟨[14,11,11,11,11,10],0x1,0x0,2676⟩,
  ⟨[14,12,11,11,10,10],0x1,0x0,2701⟩,
  ⟨[14,12,11,11,11,9],0x1,0x0,2704⟩]
def gateData221 : Array RowGate := #[
  ⟨[14,12,12,10,10,10],0x1,0x0,2714⟩,
  ⟨[14,12,12,11,10,9],0x1,0x0,2719⟩,
  ⟨[14,12,12,11,11,8],0x1,0x0,2722⟩,
  ⟨[14,12,12,12,9,9],0x1,0x0,2726⟩,
  ⟨[14,12,12,12,10,8],0x1,0x0,2728⟩,
  ⟨[14,12,12,12,11,7],0x1,0x0,2731⟩,
  ⟨[14,12,12,12,12,6],0x1,0x0,2734⟩,
  ⟨[14,13,11,10,10,10],0x1,0x0,2754⟩,
  ⟨[14,13,11,11,10,9],0x1,0x0,2759⟩,
  ⟨[14,13,11,11,11,8],0x1,0x0,2762⟩,
  ⟨[14,13,12,10,10,9],0x1,0x0,2770⟩,
  ⟨[14,13,12,11,9,9],0x1,0x0,2773⟩,
  ⟨[14,13,12,11,10,8],0x1,0x0,2775⟩,
  ⟨[14,13,12,11,11,7],0x1,0x0,2777⟩,
  ⟨[14,13,12,12,9,8],0x1,0x0,2779⟩,
  ⟨[14,13,12,12,10,7],0x1,0x0,2781⟩]
def gateData222 : Array RowGate := #[
  ⟨[14,13,13,10,9,9],0x1,0x0,2788⟩,
  ⟨[14,13,13,10,10,8],0x1,0x0,2790⟩,
  ⟨[14,13,13,11,9,8],0x1,0x0,2792⟩,
  ⟨[14,13,13,11,10,7],0x1,0x0,2794⟩,
  ⟨[14,14,10,10,10,10],0x1,0x0,2808⟩,
  ⟨[14,14,11,10,10,9],0x1,0x0,2815⟩,
  ⟨[14,14,11,11,9,9],0x1,0x0,2817⟩,
  ⟨[14,14,11,11,10,8],0x1,0x0,2819⟩,
  ⟨[14,14,11,11,11,7],0x1,0x0,2820⟩,
  ⟨[14,14,12,10,9,9],0x1,0x0,2824⟩,
  ⟨[14,14,12,10,10,8],0x1,0x0,2826⟩,
  ⟨[14,14,12,11,9,8],0x1,0x0,2827⟩,
  ⟨[14,14,12,11,10,7],0x1,0x0,2828⟩,
  ⟨[14,14,13,9,9,9],0x1,0x0,2830⟩,
  ⟨[14,14,13,10,9,8],0x1,0x0,2831⟩,
  ⟨[14,14,13,10,10,7],0x1,0x0,2832⟩]
def gateData223 : Array RowGate := #[
  ⟨[14,14,14,9,9,8],0x1,0x0,2833⟩,
  ⟨[15,11,11,11,10,10],0x1,0x0,2672⟩,
  ⟨[15,11,11,11,11,9],0x1,0x0,2675⟩,
  ⟨[15,12,11,10,10,10],0x1,0x0,2695⟩,
  ⟨[15,12,11,11,10,9],0x1,0x0,2700⟩,
  ⟨[15,12,11,11,11,8],0x1,0x0,2703⟩,
  ⟨[15,12,12,10,10,9],0x1,0x0,2713⟩,
  ⟨[15,12,12,11,9,9],0x1,0x0,2716⟩,
  ⟨[15,12,12,11,10,8],0x1,0x0,2718⟩,
  ⟨[15,12,12,11,11,7],0x1,0x0,2721⟩,
  ⟨[15,12,12,12,9,8],0x1,0x0,2725⟩,
  ⟨[15,12,12,12,10,7],0x1,0x0,2727⟩,
  ⟨[15,13,10,10,10,10],0x1,0x0,2746⟩,
  ⟨[15,13,11,10,10,9],0x1,0x0,2753⟩,
  ⟨[15,13,11,11,9,9],0x1,0x0,2756⟩,
  ⟨[15,13,11,11,10,8],0x1,0x0,2758⟩]
def gateData224 : Array RowGate := #[
  ⟨[15,13,11,11,11,7],0x1,0x0,2761⟩,
  ⟨[15,13,12,10,9,9],0x1,0x0,2767⟩,
  ⟨[15,13,12,10,10,8],0x1,0x0,2769⟩,
  ⟨[15,13,12,11,9,8],0x1,0x0,2772⟩,
  ⟨[15,13,12,11,10,7],0x1,0x0,2774⟩,
  ⟨[15,13,13,9,9,9],0x1,0x0,2786⟩,
  ⟨[15,13,13,10,9,8],0x1,0x0,2787⟩,
  ⟨[15,13,13,10,10,7],0x1,0x0,2789⟩,
  ⟨[15,14,10,10,10,9],0x1,0x0,2807⟩,
  ⟨[15,14,11,10,9,9],0x1,0x0,2812⟩,
  ⟨[15,14,11,10,10,8],0x1,0x0,2814⟩,
  ⟨[15,14,11,11,9,8],0x1,0x0,2816⟩,
  ⟨[15,14,11,11,10,7],0x1,0x0,2818⟩,
  ⟨[15,14,12,9,9,9],0x1,0x0,2822⟩,
  ⟨[15,14,12,10,9,8],0x1,0x0,2823⟩,
  ⟨[15,14,12,10,10,7],0x1,0x0,2825⟩]
def gateData225 : Array RowGate := #[
  ⟨[15,14,13,9,9,8],0x1,0x0,2829⟩,
  ⟨[15,15,10,10,9,9],0x1,0x0,2841⟩,
  ⟨[15,15,10,10,10,8],0x1,0x0,2843⟩,
  ⟨[15,15,11,9,9,9],0x1,0x0,2845⟩,
  ⟨[15,15,11,10,9,8],0x1,0x0,2846⟩,
  ⟨[15,15,11,10,10,7],0x1,0x0,2847⟩,
  ⟨[15,15,12,9,9,8],0x1,0x0,2848⟩,
  ⟨[16,11,11,10,10,10],0x1,0x0,2666⟩,
  ⟨[16,11,11,11,10,9],0x1,0x0,2671⟩,
  ⟨[16,11,11,11,11,8],0x1,0x0,2674⟩,
  ⟨[16,12,10,10,10,10],0x1,0x0,2687⟩,
  ⟨[16,12,11,10,10,9],0x1,0x0,2694⟩,
  ⟨[16,12,11,11,9,9],0x1,0x0,2697⟩,
  ⟨[16,12,11,11,10,8],0x1,0x0,2699⟩,
  ⟨[16,12,11,11,11,7],0x1,0x0,2702⟩,
  ⟨[16,12,12,10,9,9],0x1,0x0,2710⟩]
def gateData226 : Array RowGate := #[
  ⟨[16,12,12,10,10,8],0x1,0x0,2712⟩,
  ⟨[16,12,12,11,9,8],0x1,0x0,2715⟩,
  ⟨[16,12,12,11,10,7],0x1,0x0,2717⟩,
  ⟨[16,13,10,10,10,9],0x1,0x0,2745⟩,
  ⟨[16,13,11,10,9,9],0x1,0x0,2750⟩,
  ⟨[16,13,11,10,10,8],0x1,0x0,2752⟩,
  ⟨[16,13,11,11,9,8],0x1,0x0,2755⟩,
  ⟨[16,13,11,11,10,7],0x1,0x0,2757⟩,
  ⟨[16,13,12,9,9,9],0x1,0x0,2765⟩,
  ⟨[16,13,12,10,9,8],0x1,0x0,2766⟩,
  ⟨[16,13,12,10,10,7],0x1,0x0,2768⟩,
  ⟨[16,13,13,9,9,8],0x1,0x0,2785⟩,
  ⟨[16,14,10,10,9,9],0x1,0x0,2804⟩,
  ⟨[16,14,10,10,10,8],0x1,0x0,2806⟩,
  ⟨[16,14,11,9,9,9],0x1,0x0,2810⟩,
  ⟨[16,14,11,10,9,8],0x1,0x0,2811⟩]
def gateData227 : Array RowGate := #[
  ⟨[16,14,11,10,10,7],0x1,0x0,2813⟩,
  ⟨[16,14,12,9,9,8],0x1,0x0,2821⟩,
  ⟨[16,15,10,9,9,9],0x1,0x0,2839⟩,
  ⟨[16,15,10,10,9,8],0x1,0x0,2840⟩,
  ⟨[16,15,10,10,10,7],0x1,0x0,2842⟩,
  ⟨[16,15,11,9,9,8],0x1,0x0,2844⟩,
  ⟨[16,16,9,9,9,9],0x1,0x0,2861⟩,
  ⟨[16,16,10,9,9,8],0x1,0x0,2862⟩,
  ⟨[17,11,10,10,10,10],0x1,0x0,2658⟩,
  ⟨[17,11,11,10,10,9],0x1,0x0,2665⟩,
  ⟨[17,11,11,11,9,9],0x1,0x0,2668⟩,
  ⟨[17,11,11,11,10,8],0x1,0x0,2670⟩,
  ⟨[17,11,11,11,11,7],0x1,0x0,2673⟩,
  ⟨[17,12,10,10,10,9],0x1,0x0,2686⟩,
  ⟨[17,12,11,10,9,9],0x1,0x0,2691⟩,
  ⟨[17,12,11,10,10,8],0x1,0x0,2693⟩]
def gateData228 : Array RowGate := #[
  ⟨[17,12,11,11,9,8],0x1,0x0,2696⟩,
  ⟨[17,12,11,11,10,7],0x1,0x0,2698⟩,
  ⟨[17,12,12,9,9,9],0x1,0x0,2708⟩,
  ⟨[17,12,12,10,9,8],0x1,0x0,2709⟩,
  ⟨[17,12,12,10,10,7],0x1,0x0,2711⟩,
  ⟨[17,13,10,10,9,9],0x1,0x0,2742⟩,
  ⟨[17,13,10,10,10,8],0x1,0x0,2744⟩,
  ⟨[17,13,11,9,9,9],0x1,0x0,2748⟩,
  ⟨[17,13,11,10,9,8],0x1,0x0,2749⟩,
  ⟨[17,13,11,10,10,7],0x1,0x0,2751⟩,
  ⟨[17,13,12,9,9,8],0x1,0x0,2764⟩,
  ⟨[17,14,10,9,9,9],0x1,0x0,2802⟩,
  ⟨[17,14,10,10,9,8],0x1,0x0,2803⟩,
  ⟨[17,14,10,10,10,7],0x1,0x0,2805⟩,
  ⟨[17,14,11,9,9,8],0x1,0x0,2809⟩,
  ⟨[17,15,9,9,9,9],0x1,0x0,2837⟩]
def gateData229 : Array RowGate := #[
  ⟨[17,15,10,9,9,8],0x1,0x0,2838⟩,
  ⟨[17,16,9,9,9,8],0x1,0x0,2860⟩,
  ⟨[18,10,10,10,10,10],0x1,0x0,2647⟩,
  ⟨[18,11,10,10,10,9],0x1,0x0,2657⟩,
  ⟨[18,11,11,10,9,9],0x1,0x0,2662⟩,
  ⟨[18,11,11,10,10,8],0x1,0x0,2664⟩,
  ⟨[18,11,11,11,9,8],0x1,0x0,2667⟩,
  ⟨[18,11,11,11,10,7],0x1,0x0,2669⟩,
  ⟨[18,12,10,10,9,9],0x1,0x0,2683⟩,
  ⟨[18,12,10,10,10,8],0x1,0x0,2685⟩,
  ⟨[18,12,11,9,9,9],0x1,0x0,2689⟩,
  ⟨[18,12,11,10,9,8],0x1,0x0,2690⟩,
  ⟨[18,12,11,10,10,7],0x1,0x0,2692⟩,
  ⟨[18,12,12,9,9,8],0x1,0x0,2707⟩,
  ⟨[18,13,10,9,9,9],0x1,0x0,2740⟩,
  ⟨[18,13,10,10,9,8],0x1,0x0,2741⟩]
def gateData230 : Array RowGate := #[
  ⟨[18,13,10,10,10,7],0x1,0x0,2743⟩,
  ⟨[18,13,11,9,9,8],0x1,0x0,2747⟩,
  ⟨[18,14,9,9,9,9],0x1,0x0,2800⟩,
  ⟨[18,14,10,9,9,8],0x1,0x0,2801⟩,
  ⟨[18,15,9,9,9,8],0x1,0x0,2836⟩,
  ⟨[19,10,10,10,10,9],0x1,0x0,2646⟩,
  ⟨[19,11,10,10,9,9],0x1,0x0,2654⟩,
  ⟨[19,11,10,10,10,8],0x1,0x0,2656⟩,
  ⟨[19,11,11,9,9,9],0x1,0x0,2660⟩,
  ⟨[19,11,11,10,9,8],0x1,0x0,2661⟩,
  ⟨[19,11,11,10,10,7],0x1,0x0,2663⟩,
  ⟨[19,12,10,9,9,9],0x1,0x0,2681⟩,
  ⟨[19,12,10,10,9,8],0x1,0x0,2682⟩,
  ⟨[19,12,10,10,10,7],0x1,0x0,2684⟩,
  ⟨[19,12,11,9,9,8],0x1,0x0,2688⟩,
  ⟨[19,13,9,9,9,9],0x1,0x0,2738⟩]
def gateData231 : Array RowGate := #[
  ⟨[19,13,10,9,9,8],0x1,0x0,2739⟩,
  ⟨[19,14,9,9,9,8],0x1,0x0,2799⟩,
  ⟨[20,10,10,10,9,9],0x1,0x0,2643⟩,
  ⟨[20,10,10,10,10,8],0x1,0x0,2645⟩,
  ⟨[20,11,10,9,9,9],0x1,0x0,2652⟩,
  ⟨[20,11,10,10,9,8],0x1,0x0,2653⟩,
  ⟨[20,11,10,10,10,7],0x1,0x0,2655⟩,
  ⟨[20,11,11,9,9,8],0x1,0x0,2659⟩,
  ⟨[20,12,9,9,9,9],0x1,0x0,2679⟩,
  ⟨[20,12,10,9,9,8],0x1,0x0,2680⟩,
  ⟨[20,13,9,9,9,8],0x1,0x0,2737⟩,
  ⟨[21,10,10,9,9,9],0x1,0x0,2641⟩,
  ⟨[21,10,10,10,9,8],0x1,0x0,2642⟩,
  ⟨[21,10,10,10,10,7],0x1,0x0,2644⟩,
  ⟨[21,11,9,9,9,9],0x1,0x0,2650⟩,
  ⟨[21,11,10,9,9,8],0x1,0x0,2651⟩]
def gateData232 : Array RowGate := #[
  ⟨[21,12,9,9,9,8],0x1,0x0,2678⟩,
  ⟨[22,10,9,9,9,9],0x1,0x0,2639⟩,
  ⟨[22,10,10,9,9,8],0x1,0x0,2640⟩,
  ⟨[22,11,9,9,9,8],0x1,0x0,2649⟩,
  ⟨[23,9,9,9,9,9],0x1,0x0,2637⟩,
  ⟨[23,10,9,9,9,8],0x1,0x0,2638⟩,
  ⟨[24,9,9,9,9,8],0x1,0x0,2636⟩,
  ⟨[7,10,10,10,10,10,11],0x1,0x0,3498⟩,
  ⟨[10,10,10,10,10,9,9],0x1,0x0,3496⟩,
  ⟨[10,10,10,10,10,10,8],0x1,0x0,3497⟩,
  ⟨[11,10,10,10,9,9,9],0x1,0x0,3494⟩,
  ⟨[11,10,10,10,10,9,8],0x1,0x0,3495⟩,
  ⟨[11,11,10,9,9,9,9],0x1,0x0,3502⟩,
  ⟨[11,11,10,10,9,9,8],0x1,0x0,3503⟩,
  ⟨[11,11,11,9,9,9,8],0x1,0x0,3504⟩,
  ⟨[12,10,10,9,9,9,9],0x1,0x0,3492⟩]
def gateData233 : Array RowGate := #[
  ⟨[12,10,10,10,9,9,8],0x1,0x0,3493⟩,
  ⟨[12,11,9,9,9,9,9],0x1,0x0,3500⟩,
  ⟨[12,11,10,9,9,9,8],0x1,0x0,3501⟩,
  ⟨[12,12,9,9,9,9,8],0x1,0x0,3505⟩,
  ⟨[13,10,9,9,9,9,9],0x1,0x0,3490⟩,
  ⟨[13,10,10,9,9,9,8],0x1,0x0,3491⟩,
  ⟨[13,11,9,9,9,9,8],0x1,0x0,3499⟩,
  ⟨[14,9,9,9,9,9,9],0x1,0x0,3488⟩,
  ⟨[14,10,9,9,9,9,8],0x1,0x0,3489⟩,
  ⟨[15,9,9,9,9,9,8],0x1,0x0,3487⟩]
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
  | 197 => gateData197[i%16]?.getD default
  | 198 => gateData198[i%16]?.getD default
  | 199 => gateData199[i%16]?.getD default
  | 200 => gateData200[i%16]?.getD default
  | 201 => gateData201[i%16]?.getD default
  | 202 => gateData202[i%16]?.getD default
  | 203 => gateData203[i%16]?.getD default
  | 204 => gateData204[i%16]?.getD default
  | 205 => gateData205[i%16]?.getD default
  | 206 => gateData206[i%16]?.getD default
  | 207 => gateData207[i%16]?.getD default
  | 208 => gateData208[i%16]?.getD default
  | 209 => gateData209[i%16]?.getD default
  | 210 => gateData210[i%16]?.getD default
  | 211 => gateData211[i%16]?.getD default
  | 212 => gateData212[i%16]?.getD default
  | 213 => gateData213[i%16]?.getD default
  | 214 => gateData214[i%16]?.getD default
  | 215 => gateData215[i%16]?.getD default
  | 216 => gateData216[i%16]?.getD default
  | 217 => gateData217[i%16]?.getD default
  | 218 => gateData218[i%16]?.getD default
  | 219 => gateData219[i%16]?.getD default
  | 220 => gateData220[i%16]?.getD default
  | 221 => gateData221[i%16]?.getD default
  | 222 => gateData222[i%16]?.getD default
  | 223 => gateData223[i%16]?.getD default
  | 224 => gateData224[i%16]?.getD default
  | 225 => gateData225[i%16]?.getD default
  | 226 => gateData226[i%16]?.getD default
  | 227 => gateData227[i%16]?.getD default
  | 228 => gateData228[i%16]?.getD default
  | 229 => gateData229[i%16]?.getD default
  | 230 => gateData230[i%16]?.getD default
  | 231 => gateData231[i%16]?.getD default
  | 232 => gateData232[i%16]?.getD default
  | 233 => gateData233[i%16]?.getD default
  | _ => default
def gateCount : ℕ := 3738
def rootIDs : List ℕ := [337,1243,1232,1221,1209,1197,1184,1171,1157,1143,1128,336,2443,2405,2362,2314,2261,2204,2151,1284,2355,2307,2254,2197,2144,2098,1277,2246,2189,2136,2090,1269,2128,2082,2046,1261,2037,1252,1242,1231,1220,1208,1196,1183,1170,1156,1142,1127,1113,335,3197,3131,3064,3006,2580,3052,2990,2946,2562,2635,2541,2516,2487,2454,2416,2373,2325,2272,2215,1295,2975,2927,2536,2895,2511,2482,2449,2411,2368,2320,2267,2210,2157,1290,2476,2442,2404,2361,2313,2260,2203,2150,1283,2398,2354,2306,2253,2196,2143,2097,1276,2299,2245,2188,2135,2089,1268,2181,2127,2081,2045,1260,2073,2036,1251,2004,1241,1230,1219,1207,1195,1182,1169,1155,1141,1126,1112,334,3542,3526,3420,3395,3366,3329,3284,3229,3167,3102,2618,3359,3320,3275,3220,3158,3093,2609,3266,3209,3147,3082,3024,2598,3135,3068,3010,2584,2994,2950,2566,2545,2520,2491,2458,2420,2377,2329,2276,2219,1299,3311,3262,3205,3143,3078,3020,2594,3196,3130,3063,3005,2579,3051,2989,2945,2561,2931,2540,2515,2486,2453,2415,2372,2324,2271,2214,1294,3119,3047,2985,2941,2557,2974,2926,2535,2894,2510,2481,2448,2410,2367,2319,2266,2209,2156,1289,2913,2889,2505,2475,2441,2403,2360,2312,2259,2202,2149,1282,2436,2397,2353,2305,2252,2195,2142,2096,1275,2347,2298,2244,2187,2134,2088,1267,2238,2180,2126,2080,2044,1259,2119,2072,2035,1250,2028,2003,1240,1229,1218,1206,1194,1181,1168,1154,1140,1125,1111,1098,333,3719,3709,3702,3693,3680,3661,3636,3482,3690,3676,3657,3632,3605,3478,3652,3626,3599,3472,3591,3567,3463,3450,3433,3410,3381,3344,3299,3244,2633,3671,3649,3623,3596,3469,3618,3588,3564,3460,3555,3447,3430,3407,3378,3341,3296,3241,3179,2630,3579,3551,3443,3532,3426,3403,3374,3337,3292,3237,3175,2626,3397,3368,3331,3286,3231,3169,3104,2620,3322,3277,3222,3160,3095,2611,3211,3149,3084,3026,2600,3070,3012,2586,2952,2568,2547,2522,2493,2460,2422,2379,2331,2278,1301,3644,3614,3584,3560,3456,3577,3549,3441,3530,3424,3401,3372,3335,3290,3235,3173,2624,3541,3525,3419,3394,3365,3328,3283,3228,3166,3101,2617,3358,3319,3274,3219,3157,3092,2608,3265,3208,3146,3081,3023,2597,3134,3067,3009,2583,2993,2949,2565,2544,2519,2490,2457,2419,2376,2328,2275,2218,1298,3517,3388,3355,3316,3271,3216,3154,3089,2605,3310,3261,3204,3142,3077,3019,2593,3195,3129,3062,3004,2578,3050,2988,2944,2560,2930,2539,2514,2485,2452,2414,2371,2323,2270,2213,1293,3254,3192,3126,3059,3001,2575,3118,3046,2984,2940,2556,2973,2925,2534,2893,2509,2480,2447,2409,2366,2318,2265,2208,2155,1288,3037,2969,2921,2530,2912,2888,2504,2474,2440,2402,2359,2311,2258,2201,2148,1281,2877,2470,2435,2396,2352,2304,2251,2194,2141,2095,1274,2391,2346,2297,2243,2186,2133,2087,1266,2292,2237,2179,2125,2079,2043,1258,2173,2118,2071,2034,1249,2065,2027,2002,1239,1995,1228,1217,1205,1193,1180,1167,1153,1139,1124,1110,1097,332,3737,3736,3734,3731,3718,3733,3730,3717,3726,3715,3712,3706,3697,3684,3665,3486,3728,3725,3714,3711,3705,3696,3683,3664,3639,3485,3703,3694,3681,3662,3637,3483,3677,3658,3633,3606,3479,3627,3600,3473,3568,3464,3451,3434,3411,3382,3345,3300,3245,2634,3723,3708,3701,3692,3679,3660,3635,3481,3689,3675,3656,3631,3604,3477,3651,3625,3598,3471,3590,3566,3462,3449,3432,3409,3380,3343,3298,3243,2632,3670,3648,3622,3595,3468,3617,3587,3563,3459,3554,3446,3429,3406,3377,3340,3295,3240,3178,2629,3578,3550,3442,3531,3425,3402,3373,3336,3291,3236,3174,2625,3396,3367,3330,3285,3230,3168,3103,2619,3321,3276,3221,3159,3094,2610,3210,3148,3083,3025,2599,3069,3011,2585,2951,2567,2546,2521,2492,2459,2421,2378,2330,2277,1300,3721,3699,3687,3673,3654,3629,3602,3475,3669,3647,3621,3594,3467,3616,3586,3562,3458,3553,3445,3428,3405,3376,3339,3294,3239,3177,2628,3643,3613,3583,3559,3455,3576,3548,3440,3529,3423,3400,3371,3334,3289,3234,3172,2623,3540,3524,3418,3393,3364,3327,3282,3227,3165,3100,2616,3357,3318,3273,3218,3156,3091,2607,3264,3207,3145,3080,3022,2596,3133,3066,3008,2582,2992,2948,2564,2543,2518,2489,2456,2418,2375,2327,2274,2217,1297,3609,3573,3545,3437,3538,3522,3416,3391,3362,3325,3280,3225,3163,3098,2614,3516,3387,3354,3315,3270,3215,3153,3088,2604,3309,3260,3203,3141,3076,3018,2592,3194,3128,3061,3003,2577,3049,2987,2943,2559,2929,2538,2513,2484,2451,2413,2370,2322,2269,2212,1292,3510,3350,3307,3258,3201,3139,3074,3016,2590,3253,3191,3125,3058,3000,2574,3117,3045,2983,2939,2555,2972,2924,2533,2892,2508,2479,2446,2408,2365,2317,2264,2207,2154,1287,3185,3114,3042,2980,2936,2552,3036,2968,2920,2529,2911,2887,2503,2473,2439,2401,2358,2310,2257,2200,2147,1280,2961,2908,2884,2500,2876,2469,2434,2395,2351,2303,2250,2193,2140,2094,1273,2859,2430,2390,2345,2296,2242,2185,2132,2086,1265,2341,2291,2236,2178,2124,2078,2042,1257,2231,2172,2117,2070,2033,1248,2112,2064,2026,2001,1238,2020,1994,1227,1973,1216,1204,1192,1179,1166,1152,1138,1123,1109,1096,1085,331,3735,3732,3729,3716,3727,3724,3713,3710,3704,3695,3682,3663,3638,3484,3722,3707,3700,3691,3678,3659,3634,3480,3688,3674,3655,3630,3603,3476,3650,3624,3597,3470,3589,3565,3461,3448,3431,3408,3379,3342,3297,3242,2631,3720,3698,3686,3672,3653,3628,3601,3474,3668,3646,3620,3593,3466,3615,3585,3561,3457,3552,3444,3427,3404,3375,3338,3293,3238,3176,2627,3642,3612,3582,3558,3454,3575,3547,3439,3528,3422,3399,3370,3333,3288,3233,3171,2622,3539,3523,3417,3392,3363,3326,3281,3226,3164,3099,2615,3356,3317,3272,3217,3155,3090,2606,3263,3206,3144,3079,3021,2595,3132,3065,3007,2581,2991,2947,2563,2542,2517,2488,2455,2417,2374,2326,2273,2216,1296,3685,3667,3645,3619,3592,3465,3641,3611,3581,3557,3453,3574,3546,3438,3527,3421,3398,3369,3332,3287,3232,3170,2621,3608,3572,3544,3436,3537,3521,3415,3390,3361,3324,3279,3224,3162,3097,2613,3515,3386,3353,3314,3269,3214,3152,3087,2603,3308,3259,3202,3140,3075,3017,2591,3193,3127,3060,3002,2576,3048,2986,2942,2558,2928,2537,2512,2483,2450,2412,2369,2321,2268,2211,1291,3570,3535,3519,3413,3514,3385,3352,3313,3268,3213,3151,3086,2602,3509,3349,3306,3257,3200,3138,3073,3015,2589,3252,3190,3124,3057,2999,2573,3116,3044,2982,2938,2554,2971,2923,2532,2891,2507,2478,2445,2407,2364,2316,2263,2206,2153,1286,3303,3250,3188,3122,3055,2997,2571,3184,3113,3041,2979,2935,2551,3035,2967,2919,2528,2910,2886,2502,2472,2438,2400,2357,2309,2256,2199,2146,1279,3109,3033,2965,2917,2526,2960,2907,2883,2499,2875,2468,2433,2394,2350,2302,2249,2192,2139,2093,1272,2901,2872,2465,2858,2429,2389,2344,2295,2241,2184,2131,2085,1264,2386,2340,2290,2235,2177,2123,2077,2041,1256,2286,2230,2171,2116,2069,2032,1247,2167,2111,2063,2025,2000,1237,2058,2019,1993,1226,1988,1972,1215,1203,1191,1178,1165,1151,1137,1122,1108,1095,1084,330,3666,3640,3610,3580,3556,3452,3607,3571,3543,3435,3536,3520,3414,3389,3360,3323,3278,3223,3161,3096,2612,3569,3534,3518,3412,3513,3384,3351,3312,3267,3212,3150,3085,2601,3508,3348,3305,3256,3199,3137,3072,3014,2588,3251,3189,3123,3056,2998,2572,3115,3043,2981,2937,2553,2970,2922,2531,2890,2506,2477,2444,2406,2363,2315,2262,2205,2152,1285,3533,3512,3383,3507,3347,3304,3255,3198,3136,3071,3013,2587,3302,3249,3187,3121,3054,2996,2570,3183,3112,3040,2978,2934,2550,3034,2966,2918,2527,2909,2885,2501,2471,2437,2399,2356,2308,2255,2198,2145,1278,3247,3182,3111,3039,2977,2933,2549,3108,3032,2964,2916,2525,2959,2906,2882,2498,2874,2467,2432,2393,2349,2301,2248,2191,2138,2092,1271,3029,2957,2904,2880,2496,2900,2871,2464,2857,2428,2388,2343,2294,2240,2183,2130,2084,1263,2867,2855,2426,2385,2339,2289,2234,2176,2122,2076,2040,1255,2336,2285,2229,2170,2115,2068,2031,1246,2226,2166,2110,2062,2024,1999,1236,2106,2057,2018,1992,1225,2014,1987,1971,1214,1966,1202,1190,1177,1164,1150,1136,1121,1107,1094,1083,1073,329,3511,3506,3346,3301,3248,3186,3120,3053,2995,2569,3246,3181,3110,3038,2976,2932,2548,3107,3031,2963,2915,2524,2958,2905,2881,2497,2873,2466,2431,2392,2348,2300,2247,2190,2137,2091,1270,3180,3106,3030,2962,2914,2523,3028,2956,2903,2879,2495,2899,2870,2463,2856,2427,2387,2342,2293,2239,2182,2129,2083,1262,2954,2898,2869,2462,2866,2854,2425,2384,2338,2288,2233,2175,2121,2075,2039,1254,2851,2382,2335,2284,2228,2169,2114,2067,2030,1245,2282,2225,2165,2109,2061,2023,1998,1235,2162,2105,2056,2017,1991,1224,2053,2013,1986,1970,1213,1982,1965,1201,1946,1189,1176,1163,1149,1135,1120,1106,1093,1082,1072,328,3105,3027,2955,2902,2878,2494,2953,2897,2868,2461,2865,2853,2424,2383,2337,2287,2232,2174,2120,2074,2038,1253,2896,2864,2852,2423,2850,2381,2334,2283,2227,2168,2113,2066,2029,1244,2835,2333,2281,2224,2164,2108,2060,2022,1997,1234,2222,2161,2104,2055,2016,1990,1223,2102,2052,2012,1985,1969,1212,2009,1981,1964,1200,1961,1945,1188,1175,1162,1148,1134,1119,1105,1092,1081,1071,1063,327,2863,2849,2380,2834,2332,2280,2223,2163,2107,2059,2021,1996,1233,2279,2221,2160,2103,2054,2015,1989,1222,2159,2101,2051,2011,1984,1968,1211,2049,2008,1980,1963,1199,1978,1960,1944,1187,1941,1174,1161,1147,1133,1118,1104,1091,1080,1070,1062,326,2220,2158,2100,2050,2010,1983,1967,1210,2099,2048,2007,1979,1962,1198,2006,1977,1959,1943,1186,1957,1940,1173,1913,1160,1146,1132,1117,1103,1090,1079,1069,1061,1054,325,2047,2005,1976,1958,1942,1185,1975,1956,1939,1172,1938,1912,1159,1145,1131,1116,1102,1089,1078,1068,1060,1053,324,1955,1937,1911,1158,1910,1144,1130,1115,1101,1088,1077,1067,1059,1052,1047,323,1861,1129,1114,1100,1087,1076,1066,1058,1051,1046,322,1099,1086,1075,1065,1057,1050,1045,1041,321,1074,1064,1056,1049,1044,1040,320,1055,1048,1043,1039,1031,319,1042,1038,1030,318,1029,1011,317,316,315,314,313,312,311,310,309,308,307,306,305,34]

end ToroidalSide68Irreducible
end

section
namespace ToroidalSide68Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide68Irreducible
end

section
namespace ToroidalSide68Irreducible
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
end ToroidalSide68Irreducible
end

section
namespace ToroidalSide68Irreducible
set_option maxRecDepth 16000 in
theorem gateBlocks (b:ℕ) (h:b < 234) : gateBlock b=true := by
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
  · exact gateBlock226
  · exact gateBlock227
  · exact gateBlock228
  · exact gateBlock229
  · exact gateBlock230
  · exact gateBlock231
  · exact gateBlock232
  · exact gateBlock233
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 3738:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide68Irreducible
end

section
namespace ToroidalSide68Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 68 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 34 2 0 68

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 68 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 68 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=68) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 68 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 34 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide68Irreducible
end

section
namespace ToroidalSide68Irreducible
open ToroidalSide68Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=68 ∧ 0 < width (gateData id).cap 0)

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
    ∃w,w.Perm s ∧ Wins w [68,0,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=68 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide68Irreducible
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
namespace ToroidalSide68Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 68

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

end ToroidalSide68Strong
end

section
namespace ToroidalSide68Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 68 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [68,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[68,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [68,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide68Strong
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
namespace ToroidalSide68Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide68Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→68 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 68 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [68,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=68)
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
  change c.sum=68 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 68 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=68)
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

end ToroidalSide68Irreducible
end

section
namespace ToroidalSide68Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide68Strong
theorem shape68 (A : K→Finset K) (mass : (∑i,(A i).card)=68)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide68Irreducible
end
end ToroidalR8Vertical68

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H4 :=
  ToroidalR8Vertical68.ToroidalSide68Irreducible.shape68
