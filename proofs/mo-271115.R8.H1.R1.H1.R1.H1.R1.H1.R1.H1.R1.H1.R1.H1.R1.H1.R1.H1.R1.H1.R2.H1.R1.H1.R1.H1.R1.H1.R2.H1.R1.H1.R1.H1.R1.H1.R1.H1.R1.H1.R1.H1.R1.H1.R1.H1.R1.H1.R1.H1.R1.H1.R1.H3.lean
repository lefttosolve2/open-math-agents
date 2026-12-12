import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 96 by 96 board to meet the bounds for rows of size two to four.
Ordinary orders begin with two columns meeting in at most their mean overlap.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
For eight columns of size twelve, alternating overlap counts would force three
integer parity imbalances whose absolute values have pairwise product 48.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical96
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
namespace ToroidalSide96Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (96*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 96+15 ∧ 3*(3*t+4*q) ≤ 96+8 ∧ 3*p+2*(3*t+4*q) ≤ 96+1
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

end ToroidalSide96Strong
end

section
namespace ToroidalSide96Irreducible
open ToroidalSide96Strong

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
  let y:=96-r-2*p-3*t-4*q
  [96-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=96-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 96 ∧ (q=0 ∨ bound < 96*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 96*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 96*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((96*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(96*(e:ℤ)-a*x)+(b:ℤ)*(96*f-a*y)+(c:ℤ)*(96*g-a*p)+(d:ℤ)*(96*k-a*t)+(u:ℤ)*(96*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=96-(a+rest.sum)-2*p-3*t-4*q
  let x:=96-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 96 ∧ (q=0 ∨ bound < 96*u) := of_decide_eq_true ok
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
  have sc : 96*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((96*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 96*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 96*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [96-a,a,0,0,0]) : Wins (a::rest) [96,0,0,0,0] := by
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
  change Wins rest [96-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=96)
    (later : ∀ f : ℕ, f ≤ b*a/96 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [96,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 96-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 96*f ≤ b*a := by
    change score 4 b [96-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((96*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [96-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [96-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [96] [96,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,96,0,0,0] = true)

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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (12*p+((row.coeff >>> (16*(t+12*q)))%65536)))%4096)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (12*p+(((get i).coeff >>> (16*(t+12*q)))%65536)))%4096)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide96Irreducible

end

section
namespace ToroidalSide96Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,2,0),(1,2,1,0),(1,1,0,0),(1,2,3,0),(1,2,2,0),(1,1,1,10),(1,1,1,9),(1,1,1,11),(1,1,1,12),(1,1,1,13),(1,1,1,8),(1,1,1,5),(1,2,0,0),(1,1,1,6),(1,1,1,7),(1,1,1,14),(1,1,1,15),(1,1,1,16),(1,1,1,4),(1,2,1,10),(1,1,1,17),(1,2,1,13),(1,2,1,11),(1,2,1,12),(1,2,1,9),(1,1,6,0),(1,1,1,18),(1,2,1,14),(1,2,3,10),(1,2,1,8),(1,1,2,9),(1,2,3,9),(1,1,1,19),(1,2,2,9),(1,3,2,0),(1,2,2,10),(1,1,2,8),(1,2,1,15),(1,2,1,7),(1,2,2,6),(1,2,2,8),(1,1,2,10),(1,2,2,11),(1,1,1,21),(1,2,3,8),(1,1,1,20),(1,1,2,11),(1,2,3,11),(1,1,2,7),(1,1,2,12),(1,1,1,22),(1,2,1,5),(1,2,6,0),(1,2,2,12),(1,2,3,12),(1,2,1,6),(1,1,2,14),(1,1,2,6),(1,2,2,13),(1,2,1,16),(1,2,3,13),(1,1,2,13),(1,3,2,14),(1,2,2,5),(1,1,1,23),(1,3,2,5),(1,3,2,12),(1,1,5,0),(1,2,2,7),(1,2,3,14),(1,1,2,5),(1,3,2,8),(1,1,1,26),(1,3,2,10),(1,2,1,17),(1,2,3,15),(1,1,1,24),(1,1,1,25),(1,3,2,17),(1,2,3,6),(1,2,2,14),(1,3,2,19),(1,3,2,16),(1,3,2,6),(64,1,256,0),(96,1,384,0),(1,2,2,16),(1,1,1,32),(1,1,1,27),(1,3,2,7),(1,3,0,0),(1,2,3,16),(1,2,2,15),(1,3,2,15),(1,3,2,11),(1,3,3,6),(288,384,1,0),(1,1,2,16),(1,1,1,31),(1,3,2,21),(1,3,2,18),(1,3,3,9),(1,2,1,4),(576,768,1,0),(1,1,2,15),(1,1,1,28),(1,3,2,20),(1,3,3,12),(1,3,3,11),(2,3,0,0),(144,198,1,0),(1,2,3,17),(1,1,0,9),(1,3,2,13),(1,3,2,9),(1,1,7,0),(48,1,192,0),(192,1,768,0),(480,672,1,0),(64,1,288,0),(1,3,3,0),(2,1,12,0),(240,336,1,0),(1,2,1,18),(1,1,1,30),(1,1,1,33),(1,3,3,10),(1,2,5,0),(192,384,960,0),(128,160,1,0),(288,1,1152,0),(12,1,54,0),(192,256,1,0),(224,288,1,0),(72,96,1,0),(192,240,1,0),(1,3,2,23),(1,1,1,43),(1,1,1,42),(1,1,0,7),(1,3,3,8),(1,2,3,5),(1,1,4,0),(2,3,10,0),(160,256,608,0),(68,120,248,0),(96,168,392,0),(32,64,128,0),(74,127,280,0),(24,50,89,0),(202,294,688,0),(72,102,246,0),(166,264,646,0),(18,1,66,0),(120,114,474,0),(156,174,486,0),(91,157,298,0),(228,325,619,0),(96,144,1,0),(154,266,533,0),(225,331,669,0),(52,106,221,0),(128,192,1,0),(70,134,280,0),(288,480,1056,0),(192,384,672,0),(384,576,1,0),(26,38,1,0),(6,13,25,0),(24,40,80,0),(14,20,1,0),(199,220,623,0),(367,438,1372,0),(141,270,564,0),(160,224,1,0),(446,669,1722,0),(418,920,1881,0),(542,754,2439,0),(192,1,864,0),(406,593,1206,0),(433,543,1363,0),(6,1,30,0),(8,12,1,0),(44,66,160,0),(18,30,81,0),(18,1,72,0),(42,54,1,0),(36,48,1,0),(9,18,30,0),(52,1,208,0),(58,96,210,0),(108,104,318,0),(268,386,874,0),(162,242,486,0),(190,207,574,0),(295,449,952,0),(92,140,1,0),(20172,30258,82,180811),(511,683,1361,0),(47061,62665,149732,415416),(2240,70,10920,23661),(12880,16660,70,126491),(20,28,1,0),(2604,3528,84,19657),(1176,84,4116,9997),(432,648,72,3817),(1296,1728,72,11449),(432,72,1728,4033),(18,20,1,0),(24,32,1,0),(864,864,3456,8065),(5476,74,21904,48027),(1,1,2,17),(1,2,2,17),(256,288,1,0),(1,2,1,19),(1,2,2,18),(1,2,3,19),(240,288,1,0),(480,576,960,0),(1,1,1,29),(1,3,2,22),(1,1,1,38),(1,2,3,7),(1,2,4,0),(288,480,0,0),(19,26,63,0),(24,30,1,0),(36,54,126,0),(32,50,101,0),(51,67,153,0),(96,200,488,0),(86,164,336,0),(195,259,779,0),(32,60,132,0),(54,92,189,0),(42,96,248,0),(209,246,836,0),(96,144,384,0),(34,68,134,0),(44,78,1,0),(125,222,530,0),(28,1,126,0),(150,252,509,0),(24,58,106,0),(48,70,1,0),(91,49,419,0),(84,132,384,0),(144,240,1,0),(144,278,596,0),(63,106,276,0),(36,1,126,0),(240,384,1104,0),(214,303,850,0),(162,210,504,0),(146,221,513,0),(330,426,1302,0),(98,164,350,0),(288,432,960,0),(71,100,231,0),(189,323,749,0),(116,214,437,0),(97,193,316,0),(288,432,1056,0),(146,209,565,0),(16,48,80,0),(322,507,1089,0),(96,126,1,0),(46,66,1,0),(199,294,720,0),(62,82,1,0),(360,636,1356,0),(249,366,996,0),(179,227,716,0),(166,332,629,0),(144,144,576,0),(480,768,1824,0),(511,711,1896,0),(275,419,1100,0),(56,146,258,0),(480,672,1920,0),(256,384,1024,0),(306,450,1,0),(321,522,1236,0),(111,139,550,0),(109,193,472,0),(480,864,1632,0),(128,256,512,0),(471,748,1701,0),(209,355,856,0),(227,382,731,0),(179,263,537,0),(402,594,1194,0),(391,572,1024,0),(377,473,1026,0),(26,36,1,0),(17,33,79,0),(2,1,14,0),(11,14,57,0),(16,26,1,0),(32,56,128,0),(22,37,90,0),(55,94,186,0),(33,46,128,0),(14,14,54,0),(30,45,104,0),(28,48,112,0),(15,30,57,0),(25,38,96,0),(24,40,96,0),(298,441,873,0),(488,678,1560,0),(295,442,892,0),(192,288,1,0),(199,378,935,0),(288,480,1152,0),(273,498,912,0),(114,180,360,0),(192,288,480,0),(414,584,1064,0),(20,28,172,0),(63,93,410,0),(66,142,297,0),(70,62,284,0),(216,248,996,0),(62,109,259,0),(80,50,340,0),(55,80,245,0),(119,165,362,0),(70,51,250,0),(204,226,727,0),(164,162,536,0),(128,128,448,0),(92,90,334,0),(120,132,434,0),(194,213,619,0),(80,124,274,0),(217,253,683,0),(149,126,497,0),(181,177,535,0),(68,76,236,0),(199,215,609,0),(67,109,226,0),(85,117,284,0),(35,65,135,0),(160,320,800,0),(48,1,240,0),(565,809,2421,0),(480,648,1872,0),(700,799,2899,0),(909,1183,3828,0),(596,877,2158,0),(209,199,836,0),(587,494,2255,0),(723,915,2844,0),(514,534,2198,0),(576,672,2112,0),(463,463,1574,0),(1129,1245,4008,0),(768,768,2688,0),(859,1254,3685,0),(344,547,1761,0),(762,830,3096,0),(700,1050,2360,0),(683,718,2639,0),(792,1088,2780,0),(213,367,793,0),(1423,1361,4962,0),(1208,1194,4062,0),(1700,1951,5388,0),(586,631,1814,0),(420,630,1914,0),(508,768,2190,0),(524,895,2122,0),(288,432,1152,0),(683,816,2636,0),(332,588,1182,0),(273,330,1092,0),(333,462,1332,0),(156,244,556,0),(1445,1429,4204,0),(586,561,1753,0),(96,160,1,0),(421,767,2055,0),(192,1,960,0),(305,401,1546,0),(734,1101,2829,0),(212,347,1210,0),(288,432,1200,0),(412,562,1765,0),(711,941,2184,0),(988,1200,3914,0),(350,525,1341,0),(288,576,1152,0),(240,480,960,0),(390,741,1438,0),(123,248,416,0),(882,1096,2361,0),(728,898,2184,0),(649,896,2410,0),(858,1324,3321,0),(692,1181,2864,0),(400,502,1364,0),(322,217,1253,0),(322,639,1146,0),(189,309,691,0),(948,1056,3268,0),(1152,1474,3450,0),(608,772,1872,0),(360,360,960,0),(492,898,1882,0),(522,765,1461,0),(576,864,1536,0),(284,484,1,0),(254,258,756,0),(440,448,1298,0),(820,1198,2270,0),(284,444,764,0),(18,30,1,0),(14,30,80,0),(20,34,102,0),(14,30,82,0),(9,26,52,0),(12,1,66,0),(10,16,57,0),(15,24,1,0),(31,56,133,0),(15,12,75,0),(12,20,58,0),(29,50,130,0),(26,43,120,0),(25,49,113,0),(38,41,155,0),(26,38,120,0),(4,1,20,0),(47,60,188,0),(66,91,268,0),(12,14,1,0),(34,45,127,0),(29,28,97,0),(35,40,125,0),(75,88,237,0),(48,56,165,0),(105,117,326,0),(10,19,35,0),(30,27,117,0),(39,60,195,0),(30,54,156,0),(6,1,36,0),(15,24,75,0),(11,19,58,0),(41,70,180,0),(12,1,60,0),(20,22,99,0),(22,31,112,0),(43,70,181,0),(50,60,193,0),(12,18,48,0),(24,37,85,0),(31,29,118,0),(37,44,141,0),(63,68,193,0),(37,62,167,0),(18,30,78,0),(19,24,81,0),(11,22,53,0),(20,38,116,0),(48,56,201,0),(22,33,87,0),(50,72,150,0),(63,74,252,0),(11,15,44,0),(8,16,34,0),(10,20,40,0),(40,40,132,0),(66,73,201,0),(32,52,120,0),(48,68,207,0),(27,42,111,0),(17,31,68,0),(19,38,83,0),(48,50,167,0),(6,18,40,0),(42,42,148,0),(69,76,217,0),(10,14,38,0),(57,94,191,0),(31,49,119,0),(27,44,99,0),(7,17,31,0),(84,120,276,0),(129,153,328,0),(67,90,171,0),(6,16,16,0),(66,99,214,0),(55,64,141,0),(36,42,96,0),(2,3,1,0),(35,58,95,0),(78,120,210,0),(116,225,643,0),(16,1,184,0),(80,108,450,0),(32,55,153,0),(32,64,192,0),(68,120,1,0),(142,213,565,0),(82,128,358,0),(32,1,160,0),(96,146,423,0),(59,66,263,0),(219,374,963,0),(104,145,394,0),(92,126,456,0),(256,320,1040,0),(152,233,650,0),(255,244,903,0),(113,140,436,0),(38,48,154,0),(44,85,174,0),(212,368,770,0),(164,140,576,0),(43,74,174,0),(369,341,1041,0),(331,330,946,0),(314,306,920,0),(148,217,722,0),(98,156,469,0),(204,245,857,0),(44,60,192,0),(86,172,427,0),(185,254,797,0),(250,244,976,0),(59,84,236,0),(22,1,150,0),(320,330,972,0),(164,206,628,0),(64,96,224,0),(196,213,577,0),(374,354,1062,0),(238,298,714,0),(2106,2673,81,19846),(260,369,972,0),(248,402,975,0),(96,166,446,0),(102,161,406,0),(972,81,3645,9316),(115,188,398,0),(94,149,337,0),(340,312,1012,0),(305,406,965,0),(153,205,459,0),(387,472,1136,0),(224,292,472,0),(305,374,813,0),(192,192,512,0),(10854,13608,81,102061),(399,572,1357,0),(226,339,694,0),(31,24,101,0),(105,157,315,0),(330,395,1008,0),(325,392,823,0),(1458,1701,81,13771),(12717,15795,25029,122311),(8667,9558,81,81406),(401,484,1186,0),(46,54,1,0),(289,388,627,0),(288,416,768,0),(10854,15795,81,104896),(304,396,860,0),(216,292,658,0),(6804,8505,81,65206),(13041,18306,23571,127576),(5589,8262,81,54676),(67,121,322,0),(154,175,637,0),(390,466,1599,0),(65,130,312,0),(32,1,144,0),(254,380,1240,0),(252,405,1077,0),(356,414,1445,0),(178,267,665,0),(96,1,432,0),(101,230,474,0),(96,192,432,0),(168,216,600,0),(155,268,670,0),(308,419,1210,0),(219,371,876,0),(240,336,816,0),(316,521,1107,0),(126,159,429,0),(123,171,435,0),(9512,9512,37638,84379),(288,384,768,0),(15662,21730,50348,140057),(288,384,1056,0),(17876,20582,43870,158425),(4920,7462,82,44199),(228,338,968,0),(375,604,1526,0),(142,354,616,0),(199,397,851,0),(171,342,761,0),(374,513,1076,0),(445,623,1440,0),(126,159,413,0),(48,96,192,0),(120,168,1,0),(215,351,694,0),(10086,13448,82,87249),(12300,18368,36900,110209),(96,1,336,0),(15088,20746,82,132021),(1968,82,8938,19517),(19270,20500,52726,171053),(193,293,638,0),(240,384,840,0),(117,216,465,0),(192,192,672,0),(9840,14268,82,86101),(5904,11152,22960,55105),(18450,27470,82,163591),(2542,82,10004,24683),(5904,9840,24846,58549),(1968,3936,7954,19517),(6806,9102,82,60845),(480,624,1152,0),(153,208,357,0),(840,876,1984,0),(298,387,744,0),(144,288,384,0),(16810,20172,82,148093),(6478,7954,23780,62567),(258,384,774,0),(384,528,1152,0),(172,218,508,0),(322,436,858,0),(10086,13448,82,90693),(144,192,1,0),(470,720,1006,0),(636,830,1696,0),(246,369,624,0),(594,810,2052,0),(952,1436,3630,0),(428,850,1604,0),(179,326,752,0),(27556,41334,83,220117),(4482,9711,23157,38845),(672,960,2304,0),(480,672,1680,0),(690,1035,2374,0),(7304,10126,83,58267),(4814,8466,25481,42082),(37018,49302,83,295647),(7968,83,39010,73373),(186,252,1,0),(895,1124,2301,0),(370,460,970,0),(910,1289,2599,0),(192,1,672,0),(28635,22244,114540,254645),(28303,42330,112714,252487),(294,414,820,0),(140,210,419,0),(1152,1536,2688,0),(524,655,1379,0),(41334,55112,83,340965),(15936,17264,48472,138113),(15604,15853,46480,139192),(10707,19505,41417,92795),(48,64,1,0),(212,280,1,0),(607,836,1917,0),(95,154,363,0),(678,972,1818,0),(633,1054,1899,0),(20667,22244,71546,181273),(410,571,1145,0),(408,618,1132,0),(32287,45816,122010,290252),(843,1092,2157,0),(716,978,1946,0),(21414,25813,83,175878),(376,498,1032,0),(627,870,1706,0),(96,1,224,0),(62001,82668,144669,527632),(10873,14193,33532,96032),(306,459,890,0),(262,438,698,0),(26477,26477,91881,231986),(729,1004,1439,0),(1209,1676,2847,0),(432,624,1152,0),(24983,39342,83,213643),(817,939,2424,0),(228,342,696,0),(41749,50298,83,344202),(75779,103335,151558,643085),(15936,13446,43658,142429),(620,862,1416,0),(1310,1834,3438,0),(41334,62001,83,352834),(25398,37848,76194,226591),(27,40,89,0),(75,120,248,0),(16,30,62,0),(11,18,40,0),(16,1,56,0),(2520,3276,84,18649),(1596,2016,6552,12517),(252,84,1344,2185),(14,22,1,0),(56,80,176,0),(24,40,88,0),(1176,1848,84,9073),(588,1428,2520,5041),(29,40,73,0),(2940,4704,9408,23437),(1428,1596,6468,12097),(840,1428,3528,7141),(40,56,1,0),(12,15,44,0),(2940,3528,84,22093),(1680,2268,3612,13021),(29,34,79,0),(43,54,89,0),(159,183,392,0),(48,72,128,0),(12,28,32,0),(10,1,22,0),(1848,2352,84,14113),(2184,2856,4872,16969),(504,648,72,4465),(588,1008,2520,5041),(20,22,1,0),(16,20,40,0),(1344,1848,84,10249),(32,40,1,0),(36,44,108,0),(48,64,144,0),(28,36,84,0),(116,152,308,0),(96,136,264,0),(17,18,51,0),(1260,1764,84,9829),(1176,1764,2352,9325),(648,864,72,5761),(35,54,81,0),(40,69,111,0),(88,132,227,0),(6,1,14,0),(1176,1764,84,9241),(348,426,1,0),(123,195,432,0),(82,125,279,0),(436,793,1126,0),(12750,23800,54825,100981),(27030,27030,93160,207571),(10952,16428,74,87099),(2368,74,13764,20351),(200,320,552,0),(1033,1554,2667,0),(10952,10952,43808,91169),(542,737,1627,0),(384,576,1152,0),(520,773,1087,0),(1440,2016,3360,0),(632,996,1508,0),(3034,5772,17464,26863),(14792,22188,86,97181),(12212,17974,36120,83421),(7396,11094,18490,51171),(1672,3116,9804,13301),(2508,5016,9880,19761),(198,336,1,0),(528,672,1,0),(242,266,1,0),(268,298,1,0),(323,380,344,0),(300,320,1,0),(43,76,165,0),(196,275,712,0),(100,160,1,0),(354,488,650,0),(458,692,1054,0),(265,422,674,0),(97,172,253,0),(132,168,1,0),(88,112,1,0),(278,362,588,0),(422,720,2494,0),(675,1047,3684,0),(371,458,1626,0),(865,1288,4439,0),(615,1057,2848,0),(1014,1506,4386,0),(711,1153,2982,0),(415,727,1776,0),(126,210,570,0),(672,960,1,0),(1022,1269,3836,0),(920,1367,3532,0),(1212,1758,4395,0),(1057,1717,4132,0),(384,640,1536,0),(864,1152,1,0),(372,590,1292,0),(596,1083,2038,0),(384,528,1,0),(960,1248,1,0),(1648,2248,2296,0),(28,44,1,0),(99,151,349,0),(52,89,243,0),(93,170,513,0),(24,47,139,0),(114,138,440,0),(107,173,387,0),(234,356,869,0),(152,223,572,0),(112,160,1,0),(204,270,675,0),(180,256,652,0),(36,40,1,0),(56,72,1,0),(121,210,427,0),(36,64,128,0),(100,122,1,0),(239,273,344,0),(139,152,185,0),(47,59,38,0),(358,450,282,0),(306,416,306,0),(313,424,226,0),(638,896,607,0),(452,704,452,0),(69,132,73,0),(342,729,582,0),(5148,6864,78,72073),(9750,12246,78,132913),(13104,19422,12090,183691),(14118,22932,14118,197497),(632,961,2606,0),(1287,1794,4614,0),(258,423,1197,0),(232,440,1,0),(300,450,1,0),(192,288,768,0),(1561,1971,5524,0),(824,1217,3296,0),(706,944,2536,0),(570,822,1851,0),(6241,12482,24964,80581),(336,480,1,0),(796,1145,3184,0),(717,1196,2819,0),(126,210,516,0),(468,498,1,0),(768,960,1,0),(1011,1316,2441,0),(454,666,1010,0),(1590,2101,3071,0),(1604,2292,3892,0),(1778,3048,3885,0),(1536,2688,3456,0),(56169,81133,79,706419),(44951,72601,42581,569433),(1984,3038,62,31621),(1860,2728,6448,30567),(768,864,1,0),(743,1029,1328,0),(1184,1878,1356,0),(2592,3744,4416,0),(1924,3000,3487,0),(762,1268,1524,0),(56169,81133,79,711791),(604,749,806,0),(740,999,1238,0),(1113,1526,2006,0),(883,1263,1682,0),(31205,43687,79,402901),(56169,74892,79,709105),(89586,128691,34128,1124092),(108309,153655,125926,1357774),(58065,85083,103095,745366),(4712,5580,62,74835),(1485,1698,1044,0),(6636,9164,79,85953),(44082,57354,79,556003),(68256,98592,23779,863550),(39421,58539,36577,498254),(35313,54510,48506,451249),(46057,70942,72838,589578),(24253,37051,40685,310234),(5952,7068,62,94861),(14198,17794,32364,230827),(1649,2242,1167,0),(1052,1307,1007,0),(758,1027,854,0),(1546,2296,1720,0),(3648,5760,4416,0),(294,560,390,0),(48111,60751,79,612409),(25201,34760,79,325007),(68177,103490,47400,893096),(100804,149784,103964,1289281),(112259,191338,112259,1447755),(130192,206032,167480,1654577),(58934,82950,86505,742680),(18723,79,43687,257857),(6944,8060,62,110671),(16988,22692,27838,276149),(858,1038,771,0),(26623,39026,79,358582),(62410,74892,79,786999),(56327,78210,68888,733279),(9243,13035,22199,128929),(42284,49972,46128,674561),(26164,34038,27776,418439),(11656,16988,12152,185505),(7936,62,10168,126481),(14,21,1,0),(27,40,105,0),(27,39,111,0),(19,28,79,0),(51,70,173,0),(1040,1600,3760,12321),(30,40,1,0),(44,66,150,0),(99,145,396,0),(30,49,130,0),(65,108,254,0),(2000,3200,80,23121),(2160,2560,7760,25201),(14,18,1,0),(47,65,110,0),(24,34,94,0),(72,114,238,0),(40,65,148,0),(56,98,196,0),(2400,4000,80,28321),(1200,2240,5360,15041),(1920,2320,6720,23281),(48,66,1,0),(63,88,188,0),(30,42,90,0),(32,44,88,0),(93,145,279,0),(50,83,150,0),(2320,3200,80,26641),(10,12,1,0),(42,48,1,0),(36,55,107,0),(51,64,121,0),(111,150,258,0),(19,25,44,0),(108,150,274,0),(78,120,204,0),(24,45,63,0),(2400,3360,80,27841),(1840,2800,3600,21761),(384,512,64,5569),(48,60,1,0),(30,43,94,0),(74,111,138,0),(115,170,286,0),(126,198,294,0),(640,880,80,7521),(3200,4400,80,37201),(2080,3120,4560,25121),(3600,5600,8400,44081),(400,880,960,5041),(1280,2048,64,18881),(768,896,2560,11457),(47,61,97,0),(58,76,74,0),(45,66,66,0),(44,54,85,0),(43,58,75,0),(126,180,216,0),(56,86,95,0),(2240,3440,80,27281),(2400,3200,80,27841),(1680,3120,4000,21201),(640,1024,64,9537),(60,78,126,0),(77,109,139,0),(2240,3200,80,27201),(3600,4800,80,42481),(2880,4400,4320,35281),(4880,6800,2880,57121),(1536,2304,64,22849),(30,45,93,0),(53,62,65,0),(131,164,121,0),(62,76,45,0),(160,209,201,0),(18,23,26,0),(208,304,249,0),(54,78,69,0),(204,336,282,0),(75,126,130,0),(1200,1600,80,14401),(2320,3120,80,27601),(1360,1920,4000,16881),(4400,6080,1920,51601),(4480,6720,4400,53281),(1680,2640,2000,20161),(1120,80,2400,14081),(1408,1792,64,20737),(448,640,64,6657),(67,79,73,0),(138,165,147,0),(65,79,71,0),(147,196,176,0),(102,150,117,0),(85,138,96,0),(126,226,141,0),(96,198,168,0),(2320,3280,80,28481),(3600,4800,80,42961),(3280,4800,4080,40241),(8640,12080,10240,103601),(4720,7360,5280,56481),(10400,17840,12000,125201),(2080,2080,4400,26081),(2048,2816,64,30721),(1024,1280,2560,15361),(142,168,149,0),(196,246,166,0),(236,310,197,0),(147,282,184,0),(210,462,330,0),(112,286,176,0),(3520,3840,80,41601),(4000,4800,80,47681),(1040,1280,80,12321),(5040,6720,2640,60001),(6800,10080,7600,83041),(6400,9200,11440,78961),(1840,1920,4480,24161),(1680,2640,3680,21601),(2400,80,5200,30801),(1024,1280,64,15361),(3584,4608,3584,52865),(4480,5760,5440,65921),(1472,1856,1536,21313),(1536,2048,2048,22529),(164,208,1,0),(96,128,1,0),(90,132,266,0),(471,670,1558,0),(115,168,396,0),(96,152,380,0),(267,439,898,0),(227,393,927,0),(192,320,768,0),(9315,14904,31104,104086),(6075,7938,19926,68041),(154,162,1,0),(35,51,87,0),(68,91,182,0),(173,239,544,0),(388,614,1336,0),(194,349,663,0),(8991,16848,37098,105301),(3483,6399,14499,41716),(40,44,1,0),(133,172,287,0),(184,266,476,0),(15309,21870,81,165241),(192,212,1,0),(224,256,1,0),(244,292,464,0),(224,288,448,0),(316,390,618,0),(374,557,858,0),(15309,21870,81,168076),(9882,14256,81,107731),(3645,7047,10206,43336),(8748,15309,26244,103681),(96,112,1,0),(109,129,240,0),(403,540,641,0),(121,174,285,0),(255,384,610,0),(17496,24057,81,191566),(3726,5184,81,40501),(30618,48114,76545,351541),(21870,34992,52488,251911),(6318,12636,15309,74521),(3630,5808,66,49171),(1386,1980,6270,19471),(2376,2376,7260,33001),(643,855,848,0),(432,615,689,0),(448,664,762,0),(160,288,384,0),(8019,12636,81,91936),(17496,24057,81,190756),(26001,40095,23085,290386),(22518,35073,48519,257581),(5280,8052,66,71611),(175,196,215,0),(276,373,392,0),(196,286,325,0),(16038,19926,81,174961),(17496,21870,81,188731),(11016,17010,20898,127171),(17496,24057,13122,190756),(14661,20979,17172,160786),(7776,11664,14499,88696),(3696,5412,66,50161),(5940,9504,10560,81511),(308,392,82,0),(452,524,492,0),(214,265,236,0),(694,947,847,0),(253,371,334,0),(540,882,784,0),(87,159,144,0),(19683,26244,81,219916),(16848,20331,81,180631),(16281,23409,19035,183871),(20574,28350,7290,224371),(24624,36936,21141,274591),(32481,53298,40257,368146),(32886,55242,40986,367741),(13068,20328,66,181171),(10956,16434,21186,150481),(11682,19074,24024,162691),(1224,1224,5712,22201),(240,272,256,0),(894,1061,719,0),(945,1392,1002,0),(585,883,692,0),(573,936,705,0),(90,179,133,0),(132,304,192,0),(16848,21627,81,187111),(11259,17091,17172,130816),(20736,28512,1701,226396),(30375,40338,26730,332101),(40743,69498,47223,459271),(59049,100602,78732,661366),(3432,5412,66,48511),(6534,10164,66,91411),(36,54,1,0),(377,521,885,0),(170,236,562,0),(588,930,2102,0),(38,46,1,0),(52,62,1,0),(300,444,624,0),(389,490,1014,0),(586,858,1449,0),(602,919,1758,0),(323,534,982,0),(20664,28044,82,206641),(18942,29110,50840,199179),(6724,6724,20172,73473),(78,90,1,0),(459,598,799,0),(278,344,394,0),(710,978,1489,0),(239,398,543,0),(535,753,1260,0),(224,336,552,0),(321,557,843,0),(6314,8364,82,63141),(34686,50348,53628,353011),(33620,53792,84050,357029),(375,438,636,0),(274,345,408,0),(632,892,1126,0),(486,664,1025,0),(328,574,738,0),(669,1051,1554,0),(486,868,1144,0),(21156,26732,82,210085),(10004,13448,82,99877),(27060,38868,34440,275521),(5494,9676,14186,60271),(27142,44526,65190,292167),(407,530,581,0),(594,990,924,0),(141,196,247,0),(190,380,474,0),(13940,20910,82,146371),(19516,24928,82,192865),(31160,44936,35096,319145),(19106,30340,34850,202049),(35178,58630,74046,378267),(5780,9248,68,72353),(3876,6732,12444,49981),(4624,4624,13872,59977),(876,1047,981,0),(492,556,984,0),(426,649,524,0),(646,999,1033,0),(26896,33620,82,272077),(26896,33620,82,268633),(25502,33948,27470,260023),(33538,48872,29028,342679),(20418,35670,34030,220417),(13872,20808,68,172789),(13260,21216,26520,167077),(13532,23868,34204,175169),(702,4050,4752,12475),(493,593,341,0),(754,844,968,0),(212,309,225,0),(702,1050,768,0),(840,1220,1061,0),(1196,1914,1388,0),(856,1307,1169,0),(30258,36982,82,305369),(9184,10250,82,88971),(28864,37720,24190,293315),(24600,30750,30586,245673),(41820,57892,41164,427057),(14678,23452,17630,153833),(63714,109552,86346,671581),(40344,70602,67240,429353),(8500,11764,68,104721),(10336,17204,23936,133281),(4896,7820,11628,62833),(432,864,2268,7197),(702,54,2268,11369),(724,815,630,0),(888,1068,668,0),(486,576,468,0),(144,203,183,0),(1117,1571,1239,0),(759,1180,928,0),(682,1250,838,0),(30258,40344,82,318571),(30258,36982,82,306517),(11398,13612,82,113079),(18532,27224,20910,196883),(40098,50184,6560,394913),(27716,38868,20746,283557),(13530,21976,18040,144649),(37392,65928,45592,397209),(33620,67568,43378,358751),(7380,15170,13612,80935),(20808,30056,68,260849),(18496,30056,36992,238477),(672,864,1,0),(637,888,1703,0),(175,290,550,0),(817,1296,2451,0),(30046,45152,83,284857),(14525,22991,43575,143508),(672,768,1,0),(1152,1440,2016,0),(668,803,1408,0),(1481,1991,3011,0),(674,890,1766,0),(612,980,1530,0),(48223,68890,83,454260),(39591,57851,69969,374414),(33366,52539,86237,328017),(576,672,1,0),(787,1050,1601,0),(960,1152,1920,0),(591,845,1000,0),(466,635,1098,0),(448,702,1061,0),(41334,55112,83,384125),(51045,78103,87316,492025),(48887,74783,120765,480156),(9450,15820,34930,110111),(812,980,956,0),(1307,1581,1595,0),(1644,2258,3128,0),(1358,1971,2273,0),(1154,1787,2308,0),(714,1286,1501,0),(26145,37101,83,249250),(82668,124002,124002,796303),(31872,48804,62748,310753),(72957,121595,158032,729405),(24500,39200,70,279371),(19600,34300,58800,230231),(672,768,1344,0),(1930,2358,2612,0),(990,1436,1727,0),(1920,3072,3360,0),(27556,34445,83,256803),(48223,55112,83,431601),(43243,61835,50796,415416),(58764,83166,68724,556765),(52290,76941,85158,504973),(36852,64491,66317,363624),(14700,22050,70,166531),(36120,56630,69020,412231),(14350,25620,36890,170171),(513,3249,4275,8893),(998,1468,1516,0),(1670,1948,1852,0),(1773,2705,2300,0),(1933,3017,2409,0),(1200,1938,1955,0),(670,1263,1099,0),(32038,36437,83,287015),(55444,74285,46812,523316),(41334,48223,41334,371177),(116449,165253,135290,1111371),(74036,111054,91964,709983),(101343,168905,138444,986207),(33615,61835,56025,334491),(41334,83,68890,399231),(34300,49000,70,386751),(32760,46620,57960,368551),(62230,105210,124460,726181),(54,73,111,0),(113,164,241,0),(106,147,250,0),(97,154,241,0),(59,106,165,0),(3528,4704,84,29905),(2184,3360,4368,19321),(77,101,130,0),(72,96,192,0),(110,156,256,0),(82,111,164,0),(50,96,124,0),(1764,2352,84,15037),(3864,5544,6972,33685),(1224,2016,4464,12889),(118,154,228,0),(100,140,187,0),(43,86,103,0),(168,252,84,1513),(2688,3612,84,23101),(4200,6552,5460,37549),(5544,8316,11004,49477),(5124,8904,12096,48217),(432,648,72,4393),(1224,2016,3672,12889),(50,72,136,0),(60,72,120,0),(120,156,210,0),(4704,5880,84,40657),(1344,1932,84,12013),(4536,6552,3024,39817),(4284,5880,5208,37045),(3528,5292,5880,31501),(2592,3888,72,26569),(1512,2304,3456,15625),(1656,2808,4392,17713),(43,55,51,0),(139,226,165,0),(33,49,43,0),(65,97,89,0),(1428,2016,84,12769),(7980,9912,7224,68461),(2352,3024,2940,20245),(8904,11508,12684,76777),(5628,8484,7476,49897),(8820,14112,12936,78961),(3192,4116,4788,27721),(1512,2160,72,15409),(1800,2952,3528,19009),(2304,3528,4824,23977),(288,336,1,0),(768,996,1074,0),(240,300,480,0),(1480,2121,3505,0),(699,1156,1663,0),(43350,57800,85,340341),(6800,8840,85,52361),(52445,75055,67490,413271),(25415,40715,60945,213181),(72250,115600,173400,607751),(14450,28900,36125,127161),(15836,28638,61568,153847),(982,1152,1177,0),(898,1106,1544,0),(2076,2992,3757,0),(591,955,1323,0),(50575,65025,85,394571),(36125,43350,85,272086),(53210,74715,55165,417946),(58225,104805,136935,504901),(4536,5103,63,46432),(576,672,1152,0),(269,374,484,0),(1700,2720,2796,0),(357,624,685,0),(36550,38675,85,269281),(87380,113645,104550,690966),(51510,67490,35530,400181),(21675,28900,28900,170171),(13986,19906,74,126985),(15836,28638,41440,154661),(2646,3780,63,27721),(452,519,646,0),(158,204,304,0),(183,267,375,0),(18490,22188,86,125561),(28208,36550,32852,197801),(25886,33282,29584,178881),(32336,43258,63554,233061),(10922,19952,23478,86001),(12,16,1,0),(62,94,66,0),(30,51,36,0),(34,75,28,0),(105,281,69,0),(1152,1632,1,0),(1103,1802,2174,0),(3265,8346,2110,0),(264,428,132,0),(956,1554,567,0),(2211,5189,2078,0),(1858,5542,1321,0),(1420,1752,3388,0),(384,512,1,0),(1019,2581,599,0),(804,2268,836,0),(218,224,576,0),(108,116,1,0),(283,366,109,0),(324,390,366,0),(92,133,17,0),(1588,2079,2225,0),(851,992,1454,0),(1276,1946,719,0),(1456,1982,920,0),(4032,6240,2880,0),(4032,5760,2784,0),(4176,10935,2897,0),(949,2735,2188,0),(65219,106722,77,1104566),(47663,71225,77,781243),(60907,108108,67221,1031416),(94864,195657,47432,1604912),(50127,118811,35574,850004),(72457,158158,113190,1218680),(169,208,212,0),(269,316,91,0),(178,191,133,0),(332,492,196,0),(324,424,148,0),(328,529,225,0),(648,1656,404,0),(331,806,667,0),(4056,7410,78,67159),(8112,11154,78,122149),(4212,5694,78,62479),(13182,21762,14664,206623),(13182,25428,5694,207325),(9282,20982,10920,150697),(17550,38064,11700,276823),(28860,74256,21684,455833),(1,2,3,18),(1716,2106,4992,28783),(1,3,2,24),(2648,3284,1956,0),(1759,2157,1221,0),(1834,1893,1210,0),(3624,4736,1632,0),(4032,4800,2592,0),(2223,3369,1689,0),(3411,5891,2605,0),(1438,4502,2692,0),(68651,99856,79,995164),(49849,62647,79,684931),(68651,87374,79,936072),(24332,38710,12640,351867),(139909,247744,108309,2048076),(212194,549208,162266,3177539),(23226,32232,64938,362611),(37446,79,99856,585549),(13950,62,59086,295206),(1,1,1,39),(171,227,82,0),(147,174,127,0),(97,156,66,0),(66,93,60,0),(145,363,259,0),(31,107,59,0),(29,137,59,0),(7,1,19,0),(2800,4160,80,38241),(3760,4560,80,47681),(2880,3520,80,36161),(3680,4000,80,43841),(4560,6880,2880,60881),(7120,9680,5440,91361),(8320,13440,6400,111361),(10640,19920,9440,145521),(6800,17280,6960,97761),(7520,16480,5600,103041),(4800,14400,5840,69201),(11200,30400,8800,155041),(3840,6080,9680,55201),(2640,800,6240,36881),(320,64,1280,6161),(192,960,832,3921),(192,672,48,5121),(1344,1600,864,0),(1168,1228,508,0),(1328,1778,821,0),(513,607,306,0),(485,756,518,0),(1024,1420,692,0),(110,267,185,0),(756,2457,1293,0),(756,2268,1277,0),(294,1455,582,0),(323,1377,549,0),(24057,30618,81,291196),(17577,18063,81,196831),(11826,17901,7209,147421),(19845,25515,4860,230851),(39852,62451,34749,495316),(25110,34506,25596,298891),(32562,58077,40095,417961),(47304,122472,43092,613981),(45360,115263,32157,582391),(1122,66,3894,19216),(1122,1122,3828,18886),(1122,1122,3762,18556),(1056,66,3696,18241),(1071,3621,4284,25096),(1836,2754,13566,40651),(816,51,4896,19441),(2448,2448,14331,57181),(1,1,1,44),(719,1012,667,0),(334,385,279,0),(1224,1752,720,0),(1220,2040,880,0),(401,871,685,0),(192,528,306,0),(109,375,371,0),(276,1098,542,0),(212,1534,505,0),(56990,68470,47888,613607),(59286,66830,50676,617625),(48298,66420,35834,533821),(52562,66256,33210,557929),(71094,108978,47560,793843),(70602,104222,47068,773753),(114308,279046,114308,1387359),(94136,215168,67240,1106673),(2132,6068,5494,28701),(7548,11696,68,105197),(8840,32436,11084,137159),(9180,68,28152,140491),(3060,9180,9588,47671),(1836,9180,6256,31011),(29240,53516,101456,456555),(1088,68,3400,16745),(4352,8704,13396,66725),(11124,39744,13068,218569),(6102,20088,20088,120303),(2160,54,11016,43905),(540,4320,3078,12153),(2160,2160,10638,42393),(3942,54,20844,83231),(40,200,40,1219),(3120,14880,14880,89125),(520,40,5360,16003),(1560,1560,15720,47083),(1,1,1,34),(2867,3455,1865,0),(1252,1536,832,0),(1182,1705,897,0),(3360,7392,5280,0),(1329,2630,1842,0),(954,4528,1724,0),(1495,5832,2544,0),(480,3456,1152,0),(150562,195631,148985,1520312),(104165,115121,102256,989444),(100928,157866,118192,1072527),(118275,153550,105327,1164242),(187663,301871,172474,1950833),(1,3,3,14),(118773,294318,236633,1401622),(132966,329095,265932,1579657),(44322,148985,88146,527632),(2240,3080,70,27301),(44100,58800,70,526891),(21560,33460,8960,266631),(10220,18760,9450,131041),(15400,83650,66920,273001),(1,3,3,15),(1,3,3,18),(32148,117876,51072,550629),(10032,57,43776,174929),(10032,10032,43035,171965),(912,5016,4503,17837),(29184,88578,159372,558767),(9291,57,41553,166050),(9291,9291,40812,163086),(9548,30360,44,212304),(176,616,44,4109),(8184,30932,30932,185407),(10736,45232,37928,256335),(6248,30360,30360,151659),(4092,44,33220,99568),(4092,4092,32648,97852),(1364,4092,11484,34360),(704,44,6336,18929),(2790,21390,31,106861),(372,31,7688,15341),(1116,1116,22599,45163),(90,18,13122,13118),(425,507,257,0),(154,162,92,0),(130,189,68,0),(33,44,30,0),(217,378,279,0),(208,520,287,0),(100,370,142,0),(146,529,242,0),(160,560,240,0),(33,260,68,0),(20,132,44,0),(16044,21084,10920,145405),(13524,15288,11172,116761),(18900,28476,10668,173713),(10584,14700,7056,94837),(12684,23100,7224,119701),(14868,34020,27468,159517),(840,3108,1680,9577),(3108,14280,6216,34273),(1656,2088,72,17713),(3888,4752,72,40681),(3240,4608,1368,35281),(3456,4752,3456,37225),(2232,3600,2232,25057),(936,2232,936,11089),(5760,20952,15840,78049),(1800,6840,6336,26281),(4104,19440,11664,56953),(2304,9288,7776,30973),(2940,9420,4200,43813),(240,60,960,3649),(480,960,1860,7249),(120,480,540,1969),(480,2040,2400,8329),(180,1080,1080,3601),(300,60,1200,4621),(180,900,780,2941),(1080,4080,6540,19621),(420,60,1680,6553),(288,576,2688,5353),(1488,5184,3408,28345),(1392,4992,3264,27301),(144,480,1344,3097),(576,2832,912,11485),(432,48,2880,8533),(144,432,1008,2917),(432,432,2784,8245),(1056,5232,10272,25621),(48,48,384,1057),(192,384,1392,4081),(180,1008,36,4921),(324,1908,36,9433),(288,1980,288,7825),(72,36,1080,2113),(36,144,576,1105),(72,72,1044,2041),(108,36,2016,3997),(24,24,1392,1381),(24,24,1368,1357),(3834,4824,2309,0),(1384,2373,1695,0),(1048,2682,1359,0),(1392,4228,1812,0),(907,2797,1238,0),(1920,6720,2880,0),(984,3221,1282,0),(419,2119,1178,0),(554,2975,1178,0),(326,1942,652,0),(296225,397375,202300,2421651),(139910,167960,120275,1108911),(230520,380970,141780,1946671),(58310,162265,98940,577831),(62390,265965,112625,613361),(60350,252875,101150,601206),(45510,57720,6660,427351),(34928,44696,30192,328857),(43808,49284,43808,391535),(19092,27010,30192,187221),(27972,46620,27528,278389),(65564,133348,43956,662597),(38480,137270,109816,472121),(72890,220372,187960,866911),(6882,28934,21312,92797),(55278,239834,136530,664225),(51208,215636,131942,634107),(8806,75406,24124,115589),(9916,74,43216,129515),(13104,63,42336,169137),(13104,13104,41643,166365),(13104,6552,40257,160821),(40320,89334,154602,541971),(10332,40698,40698,152461),(189,16569,16569,27721),(12411,63,40257,160832),(12411,12411,39564,158060),(15498,49833,76293,230132),(28917,160020,120015,451144),(11718,63,38178,152527),(14112,85176,74214,223213),(8840,31512,6344,132199),(17472,61828,40976,278620),(16328,58968,34216,265475),(2132,52,11492,34354),(6396,6396,33800,101278),(6396,6396,33228,99562),(6240,22724,62400,125302),(4680,30420,40560,102961),(5824,52,32656,97857),(5824,5824,32084,96141),(5096,33228,61256,123025),(5252,52,30940,92720),(1230,5002,41,24861),(5699,23944,41,119582),(5248,23042,41,115083),(820,4551,4920,18085),(4469,23944,4469,95668),(2460,41,26650,53241),(820,2460,9061,18063),(492,1230,5453,10847),(4674,49077,74005,145674),(287,41,3649,7250),(2009,2009,24846,49644),(2280,17520,30,70005),(570,30,19170,19152),(570,570,18840,18822),(570,570,18510,18492),(240,30,18180,18173),(462,504,368,0),(644,1260,736,0),(257,344,257,0),(134,272,157,0),(960,2688,1152,0),(58,200,191,0),(69,343,187,0),(98,476,212,0),(41,1,266,0),(80582,114810,60974,598561),(37926,63124,50568,302721),(54524,132182,81786,472141),(16684,67424,31476,149721),(34228,143448,62092,314761),(14964,56158,22618,134161),(9632,79378,24854,94601),(1,1,0,8),(34732,42712,34732,285381),(17176,19532,17176,136041),(25156,36632,20748,213181),(8284,15048,8284,74101),(228,3952,3192,5701),(1444,6688,6612,18621),(5396,23712,18544,65741),(3952,25156,13224,46361),(3572,24396,12616,45221),(2812,76,10336,30861),(4484,67944,22648,63461),(13464,15972,66,126061),(9966,13860,7326,96361),(2706,12606,12606,39601),(17226,78672,59004,218791),(15906,76032,57024,212191),(3168,24552,10296,39001),(2706,21516,10758,37621),(2046,66,17556,35051),(3864,56,17136,51271),(3864,3864,16856,50431),(1288,3864,5936,17671),(10640,32088,61936,154871),(12096,49224,65632,184801),(3752,18424,22064,62441),(1792,56,8176,24401),(448,3584,2296,6761),(280,2072,8176,9281),(2744,19264,19264,49561),(3304,56,15456,46251),(2912,32984,30016,60251),(414,1334,46,6491),(782,2530,46,12481),(184,644,46,3061),(138,506,46,2381),(3312,12926,3312,51561),(3082,12466,3082,49731),(2852,12006,2852,47901),(138,46,1196,2321),(828,1656,6946,13821),(414,828,3496,6921),(598,4922,7682,13571),(782,6854,11454,19781),(1426,46,13156,26251),(1426,1426,12926,25791),(966,13846,13202,25761),(598,46,6256,12461),(936,4896,36,19481),(1692,9396,36,37491),(468,36,10656,10631),(468,468,10476,10451),(468,468,10296,10271),(864,10188,30564,29701),(36,36,1296,1281),(144,288,5076,5061),(623,738,514,0),(203,490,204,0),(198,875,350,0),(183,901,326,0),(198,925,359,0),(31,1,163,0),(25,376,188,0),(21315,21315,14094,127108),(36018,44631,21924,227854),(35061,50112,44979,240904),(7047,25317,11484,57160),(8352,28797,12528,67600),(3567,28884,14442,36361),(8352,64380,32190,88219),(6240,9204,6240,47269),(9282,10842,9282,64819),(17472,27222,17472,132445),(30420,66300,53040,260911),(2262,15522,5694,26209),(6396,23712,12948,61543),(7332,41730,16692,68797),(13494,70980,28392,128467),(6162,39390,15756,66457),(1404,78,4368,12943),(1170,15678,6006,14509),(312,5148,1794,4681),(10626,12351,3864,84043),(3381,3864,4761,26704),(10419,15801,4830,87148),(4554,8280,4140,39745),(4485,20286,12075,47404),(4209,20010,12903,47404),(3933,19458,12627,46576),(6624,27876,23046,69193),(4278,25116,12558,45955),(3864,27462,13731,47197),(1725,69,11247,22420),(1311,24702,12351,23392),(1020,60,3780,11188),(1020,1020,3720,11008),(1020,1020,3660,10828),(3360,7740,20400,40888),(1680,6420,10800,22321),(3180,10920,16680,40501),(60,1740,4320,3961),(960,60,3600,10657),(960,960,3540,10477),(1320,3780,13320,20017),(780,4380,4380,10801),(240,1320,1320,3421),(900,60,3420,10126),(1080,7380,13080,19666),(1800,17400,14640,30241),(120,60,9600,9595),(51,357,2856,1261),(2703,8466,2703,33706),(1275,4182,2550,16579),(2397,7854,2397,31276),(1428,51,9384,18685),(1428,1428,9231,18379),(1428,714,8925,17767),(102,1989,1581,2602),(1020,5865,8925,16831),(306,3213,3672,6886),(1275,51,8925,17776),(1275,1275,8772,17470),(969,9996,9996,18055),(204,3723,3723,5815),(102,51,816,1567),(816,17646,8619,16831),(168,672,42,2557),(1722,6720,42,26758),(1596,6468,42,25759),(462,42,7602,7570),(462,462,7476,7444),(462,462,7350,7318),(168,1638,4242,3907),(294,2688,7476,7183),(336,42,7224,7201),(336,336,7098,7075),(420,6972,13944,13735),(210,42,6846,6832),(390,456,294,0),(310,448,251,0),(39,165,66,0),(49,242,89,0),(22,111,34,0),(52,220,82,0),(13,1,56,0),(11,120,55,0),(3,58,29,0),(25080,36872,28072,152505),(6512,7568,7040,36961),(13552,27456,19184,90113),(11616,33880,13552,79993),(2992,17600,9856,24625),(3520,22528,11264,30273),(3168,21824,10912,29569),(88,88,4840,4833),(9840,12800,8480,61361),(16000,28000,22400,110801),(2480,7200,4320,19761),(6080,26000,10400,45921),(5680,25200,10080,44721),(1760,10800,4320,16321),(4880,23600,9440,42321),(1520,15360,5120,13841),(320,4080,1200,3441),(1040,14400,4800,13361),(3240,4176,2016,22321),(5904,6768,4248,39025),(3240,4536,3240,22609),(5256,17280,12960,46585),(4968,16704,12528,45145),(936,5184,2592,8497),(432,2736,1368,4321),(792,4896,2448,8209),(72,72,432,777),(648,8928,4464,8281),(504,8208,3888,7705),(1792,2048,64,13441),(1088,1536,1216,8577),(64,64,256,601),(1344,1344,4032,11929),(1344,1344,3968,11737),(384,576,3968,4441),(4608,12096,16128,43777),(4416,11584,14464,41921),(1408,3904,6144,14209),(576,1728,3456,6337),(64,64,256,609),(640,1280,1984,5793),(640,2432,2816,6497),(1088,4992,4992,11713),(256,1216,1216,2881),(192,1152,1920,2881),(64,64,256,617),(1280,8256,7168,14313),(1536,11712,7808,17985),(1344,11328,7552,17537),(64,64,1792,1777),(64,3840,3840,3777),(336,56,1792,3489),(56,672,392,689),(336,336,1736,3377),(840,3416,5264,9689),(784,3304,5544,9521),(56,952,1064,1401),(672,3024,5096,8849),(616,56,3360,6633),(616,616,3304,6521),(504,3752,3416,6497),(448,3752,3752,6609),(392,3640,3640,6497),(280,56,1624,3169),(224,3696,1736,3249),(168,3416,1792,3249),(240,48,2976,2937),(240,240,2928,2889),(240,240,2880,2841),(576,2928,8784,8209),(528,2832,8496,7969),(480,2544,8016,7537),(96,48,1440,1409),(48,192,768,737),(48,576,1152,1009),(240,2784,5568,5329),(144,48,2688,2665),(96,2832,2832,2737),(416,512,316,0),(700,1137,622,0),(412,1549,572,0),(549,1867,850,0),(554,1855,728,0),(567,2005,701,0),(115,1,393,0),(101,948,474,0),(87,920,460,0),(73,892,446,0),(91848,128427,76540,456660),(70132,165095,70132,396229),(4183,39160,22517,37444),(31328,166252,83126,218051),(14418,96476,48238,115879),(26344,152546,69242,200607),(1691,89,34354,34336),(1068,37825,37291,36758),(445,34710,34354,34266),(101024,108896,82820,512009),(23370,34030,31324,132021),(25502,55350,31652,156703),(91676,183352,109880,549319),(13366,73800,29520,94137),(50594,188600,75440,326607),(23862,108240,43296,168757),(44854,177120,70848,309387),(2624,42230,16892,42477),(43132,146780,58712,292167),(13858,114882,38294,101025),(12136,100204,32390,94137),(10414,107994,35998,97581),(8692,94464,31488,90119),(75000,85725,46650,411076),(46350,105300,78975,314476),(3450,22800,11400,28351),(16200,63150,31575,115501),(15150,64800,32400,114451),(14100,73950,36975,119701),(7575,75,29475,58850),(2175,30150,15075,23626),(5475,65850,32925,60376),(4425,63750,31875,59326),(7616,10608,8432,49029),(12784,64804,53856,108088),(5168,39576,26384,50457),(9996,67660,33932,91869),(12648,85272,56848,129473),(1768,68,26248,26223),(1292,29852,29852,28561),(732,61,3050,5993),(6588,6588,26535,52963),(6588,3294,25681,51255),(5734,18849,29707,50814),(16348,49471,80337,144327),(15494,52277,74542,141338),(4880,16470,30805,46971),(13786,48861,69845,132798),(6161,61,25681,51262),(6161,6161,25254,50408),(5307,30500,26962,50387),(2440,18971,18971,28183),(4453,29646,29646,50387),(2013,17263,14579,26475),(5734,61,24400,48707),(976,15982,6771,11103),(4026,49837,25925,47825),(3172,49715,23668,46544),(2538,54,23490,23444),(2538,2538,23112,23066),(2538,2538,22734,22688),(810,5562,16686,10207),(6102,23328,69984,63883),(2862,12744,38232,32509),(5346,21816,65448,60103),(2160,54,22356,22317),(2160,2160,21978,21939),(324,3348,6696,4915),(3186,22950,45900,42715),(2808,20196,41094,39691),(1782,54,21222,21190),(702,13122,13122,11719),(1026,22572,22572,21547),(56,148,64,0),(19,142,71,0),(17,138,69,0),(5,52,31,0),(13,130,65,0),(1,1,0,4),(7920,7920,3870,31141),(17010,17010,11160,66871),(11520,11520,7470,45001),(16110,16110,10440,62551),(7650,7650,4950,29521),(20340,22410,13320,79741),(1260,10260,4500,9721),(4680,23040,11520,29881),(4320,18990,6480,25021),(450,90,5130,5101),(180,3330,3150,2971),(270,6030,6030,5761),(90,3150,3060,2971),(19152,21336,19152,82741),(13104,20328,13104,60901),(2604,17640,5880,15037),(1176,8400,2604,7225),(2100,16632,5544,14533),(924,8064,2688,7141),(1596,15624,5208,14029),(1092,1404,1560,5305),(1326,5772,2886,8893),(2808,8580,4290,16537),(78,78,312,511),(1326,10608,5304,9283),(1170,10296,5148,9127),(1014,9984,4992,8971),(858,9672,4836,8815),(2592,10440,8352,16663),(3168,14472,9648,20953),(2952,14040,9360,20449),(2016,10872,5472,14473),(360,4104,2736,4321),(216,72,2088,2053),(360,4752,4752,4393),(72,1368,1368,1225),(216,3888,3888,3817),(3168,3564,66,16633),(1452,2178,1452,8185),(330,66,1122,2125),(660,1320,2178,4237),(66,660,330,541),(1782,5214,6930,12079),(858,2310,4752,6073),(1650,3894,6336,11023),(792,2508,4554,5941),(1518,4686,6270,11023),(726,2046,4158,5413),(1386,4422,5940,10495),(1254,66,4092,8071),(1254,1254,4026,7939),(1122,5214,5214,8185),(1056,5082,5082,8053),(990,4818,4158,7657),(924,4818,4818,7789),(858,4686,4686,7657),(792,4422,3894,7261),(594,66,1980,3853),(132,2244,858,1189),(462,4422,2442,3961),(198,2178,1056,1915),(66,1518,924,1189),(60,60,480,427),(540,540,3780,3727),(540,540,3720,3667),(480,1380,5100,3661),(1380,3900,11700,10321),(1320,3780,11340,10021),(420,1260,4620,3361),(1200,3540,10620,9421),(1140,3420,10260,9121),(120,60,960,913),(240,480,1860,1813),(60,540,1080,661),(780,3840,7680,6901),(180,960,2100,1741),(660,3600,7200,6541),(420,60,3480,3439),(360,3780,3540,3421),(300,3780,3780,3481),(240,3660,3660,3421),(127,752,376,0),(13,252,126,0),(107,712,356,0),(97,692,346,0),(29,352,176,0),(3731,91,26026,25986),(3276,31031,29393,27756),(2821,32396,32396,29576),(17458,95718,31906,78261),(16168,81184,25714,73101),(14878,90558,30186,75681),(13588,76884,25628,70091),(9477,58482,29241,49006),(8667,56862,28431,48196),(7857,55242,27621,47386),(3496,76,21736,21691),(3116,26676,26676,23561),(2736,22268,21356,20901),(7952,49842,22933,41891),(7242,44801,24211,41181),(6532,46647,20874,40116),(5822,41961,22436,39051),(4026,66,21186,21126),(4026,4026,20856,20796),(4026,4026,20526,20466),(5544,13926,41778,30691),(10758,22836,68508,57751),(5214,13266,39798,29371),(10098,21516,64548,54451),(4884,12606,37818,28051),(3696,66,20196,20141),(3696,3696,19866,19811),(2244,8448,16896,13531),(6402,22506,45012,38611),(6072,18744,39006,35971),(1914,9966,19932,14191),(3366,66,19206,19156),(1518,13596,13596,10561),(2706,22176,22176,19471),(594,5742,5742,4951),(35,162,81,0),(3,48,9,0),(31,154,77,0),(29,150,75,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x2cd3d100000000000c39049400000000a30e4125160000002cd3d14d55d900000c39049459869c00a30e41251661a71e2cd3d14d55d96dd7e1,0x0,0⟩,
  ⟨[3],0x17,0x10,0⟩,
  ⟨[4],0x14724b34f4535586de,0x89989889789600100200200200200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cc0978090c088807ec0738066c0588048c036c022800c0,0⟩,
  ⟨[5],0x10620a0000000000051c92ce00000000318828c3d200000010724b3504d500000520a30e4545980031c92cd3d255765b1892cd3d14d661a71e,0x89589489389289189088f88e88d88c88b88a88988888788688588403803803803803803800c00c00e00e88388288188005006006006006006005005005005005005005005005005005003403403403403403403400c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00e87f87e87d04204204204208e04704004004004004004004704704004004004004004004704704704701300c00c00c00c00c00c00c00c00c00c00c01301300c00c00c00c00c00c00c00c00c00c00c00c00c01301301300c00c00c00c00c00c00c00c00c00c00c00c00c00c00c87c87b87a08e04204204204204204704704004004004004004004704704701301301301304004004004704704704701301301301300c00c00c00c00c00c00c00c00c01301301301301300c00c00c00c00c00c00c00c00c00c00c01301301301301301300c00c00c00c00c00c00c00c00c00c00c00c00c01301301301301301300c00c00c00c00c00c00c00c00c00c00c00c00c00c00c87987887787604704204204204204204201300c03403403403403403403400c00c00c01301301301301301301303400c00c00c00c01301301301301301301300c00c00c00c00c00c00c01301301301301301301301300c00c00c00c00c00c00c00c00c01301301301301301301301301300c00c00c00c00c00c00c00c00c00c00c01301301301301301301301301300c00c00c00c00c00c00c00c00c00c00c00c00c01301301301301301301301301300c00c00c00c00c00c00c00c00c00c00c00c00c00c00c87587487304204204204204208e01306706706706706706706701301301301301301301301301301301301300c01301301301301301301301301301300c00c00c01301301301301301301301301301300c00c00c00c00c01301301301301301301301301301301300c00c00c00c00c00c00c01301301301301301301301301301301301300c00c00c00c00c00c00c00c00c01301301301301301301301301301301301300c00c00c00c00c00c00c00c00c00c00c01301301301301301301301301301301301300c00c00c00c00c00c00c00c00c00c00c00c00c01301301301301301301301301301301301300c00c00c00c00c00c00c00c00c00c00c00c00c00c00c87287187086f86e00400200200200200200200200100000200200200200200200200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a82860280027880000000000000000000000000000274c26f8268c2608256000000000000000000000253c24f42494241c238c22d82200000000000000000021d0217c2110208c1ff01f301e4c1d500000000000001d141cb41c3c1bac1b041a38194818401720000016fc16a8163c15b8151c146813901294118010540f100ec80e5c0dd80d3c0c880bbc0ad809d008b00778062804c0,0⟩,
  ⟨[6],0x10624b00000000000520a34f0000000041892ce41200000014828d3d14d500000624c3904945980041ca34f45355765a1492ce41251661a71e,0x86d86c86b86a86986886786686586486386286186085f85e85d85c85b02702702702702702702700f00f00f00f85a85985885785685585485385285185084f84e84d84c84b84a84984884784684584484302702702702702702702702700e00f00f00f84202702702702702702702702702700f00f00f00f00f84184083f83e83d83c83b83a83903a02802802802802802802803a03a02802802802802802802802803a03a03a00c00c00c03803803803803803803a00e00e00e00e00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e00f00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e00f00f00f83883783683583483383205405405405402803a02802802802802802802803a03a03a83102802802802802802802802803a03a03a03a00c00c00c00c00c00c00c03803803800e00e00e00e00e00c00c00c00c00c00c00c00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e00e00f83082f82e82d82c03a05405405405405405405403a00c82b02802802802802802802802800c00c03a82a02802802802802802802802802800c03a03a03a00c00c00c00c00c00c00c00c00c00c00c00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e00e82982882782682582482306006006003a03403403403403403403403400c00c82203403403403403403403403403400c00c00c82100c00c00c00c00c00c00c00c00c00c00c00c00c00c82000c00c00c00c00c00c00c00c00c00c00c00c00c00c00e00e81f00c00c00c00c00c00c00c00c00c00c00c00c00c00c00e00e00e00e81e00c00c00c00c00c00c00c00c00c00c00c00c00c00c00e00e00e00e00e00e81d00c00c00c00c00c00c00c00c00c00c00c00c00c00c00e00e00e00e00e00e00e00e81c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e81b81a8198180048170230230230230230230010000020020020020020020020020010000000000000000020020020020020020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a942a4c29e0295c0000000000000000000000000000292028c0284827ac26f80000000000000000000026c826802614259024e8242823500000000000000000231422b4223c21a020ec20201f3c1e400000000000001df81d8c1cfc1c541b941abc19cc18c417a400001774172016a8160c1558148c13a812ac1198106c0f340ef80e8c0e080d600ca00bc80ad809d008b00778062804c0,0⟩,
  ⟨[7],0xc51ca0000000000041882cd00000000214724c3d100000010624b39049400000520b35049459800314930e41251661a1082cd3d14d55d96dd,0x81681581481381281181080f80e80d80c80b80a80980804a04a04a04a04a0730070070070078078068058048038028018007ff7fe7fd7fc7fb7fa7f97f87f77f601e01e01e01e01e01e01e00b00b00b00b01e01e01e01e01e01e01e01e00b00b00b00b00b7f57f47f37f27f17f002d06606608d08d08d02d02d02d02d02d02d02d02d02d02d02d7ef01e01e01e01e01e01e01e00f00f00b00b00e00e01e01e01e01e01e01e01e03100f00b00b00b00b00e00e00f00f00f00f00f00f00f00f00f00b00b00b00b00b00b7ee7ed7ec7eb7ea7e97e87e702d0317e60480480480480480450310310450450450450450450450310310310317e502702702702702702702702703100f00f00f00f00e00e00e00e00e00e00e02702702700f00f00f00f00f00f00e00e00e00e00e00e00e00f00f00f00f00f00f00f00f00f00f00b00e00e00e00e00e00e00e00f00f00f00f00f00f00f00f00f00f00b00b00b7e47e37e27e10e07e07df7de7dd7dc7db0310317da7d904804805a05a05a05a0310310317d804504504504504504504504503103103103100c7d702702702702702702702702702700e00e00f00f00f00c00e00e00e00e00e00e00e00e00e00e00e00e00f00f00f00f00f00c00e00e00e00e00e00e00e00e00e00e00e00e00f00f00f00f00f00f00f00c00e00e00e00e00e00e00e00e00e00e00e00e00f00f00f00f00f00f00f00f00f00c00e00e00e00e00e00e00e00e00e00e00e00e00f00f00f00f00f00f00f00f00f00f00f7d67d57d47d37d27d17d003a7cf05a05a05a05a05a0e003a00e7ce03803803803803803803803800e00e00e00c00c00c00c03803803803803803a00e00e00e00e00c00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e00e00f00c00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e00e00f00f00f00c00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e00e00f00f00f00f00f00c00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e00e00f00f00f00f00f00f00f00c00c00c00c00e00e00e00e00e00e00e00e00e00e00e00e00e00f00f00f00f00f00f00f00f00f7cd7cc7cb7ca7c97c87c77c60230230050017c50020020020020020020020010000007c400200200200200200200200200100000000000000000000000000000000000200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027c42788273426bc0000000000000000000000000000268c264425e4256024c40000000000000000000024ac2470241c23b02320226c21a000000000000000002170212820bc20381f901ed01df81d080000000000001ccc1c6c1be81b4c1a8c19b418c417bc169c00001678163c15d01540149813d81300121011080fe80eb00e800e200d9c0d000c4c0b800a9c09a0088c0760061c04c0,0⟩,
  ⟨[8],0x8418800000000000314724c00000000210620a34f0000000c51c934f45300000418930e45355700110828d3d14d55d90c628c39049459869c,0x7c37c27c17c07bf7be7bd7bc7bb7ba7b97b80430430430430080080080087b77b67b57b47b37b27b17b07af7ae7ad7ac7ab7aa7a905f05f05f05f05f0060060060060140140140140140140140060060060060067a87a77a67a57a47a37a27a17a079f79e79d79c79b79a79979879779679501901901901901901900700700700779401901901901901901901900700700700700779301401401401401401401400700700700700700700679279179078f78e78d06602578c78b06606602902502507f07f07f07f06602002502502078a01e01e01e01e01e01e01e02500b00b00b00b78978801901901901901901901902500b00b00b00b00700f00f00f00f00f08c01901901901900b00b00b00b00700700700f00f00f00f00f00b00b00b00b00b00b00b00b00b00700700700700778778678502078478378278102902578007307304804804802502502577f02902902902902902902902502502502577e01e01e01e01e01e01e01e01e00f00f00b00b00b00e00e01e01e01e01e01e01e01e01e01e00f00b00b00b00b00b00e00e00f00f00f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00e00e00f00f00f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00b00e00e00f00f00f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00b00b00777d77c77b77a03177904804804804804803103177802902902902902902903103102577777602902902902902902902903103102502500e00e00e00e00e00e02702702703100f00f00f00f00f00e00e00e00e00e00e00f00f00f00f00f00f00f00f00f00f00f00e00e00e00e00e00e00f00f00f00f00f00f00f00f00f00f00f00b00b00e00e00e00e00e00e00f00f00f00f00f00f00f00f00f00f00f00b00b00b00b00e00e00e00e00e00e00f00f00f00f00f00f00f00f00f00f00f00b00b00b00b00b00b00e00e00e00e00e00e00f00f00f00f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b77577477377277177076f00400100200200200200200200200200000076e00200200200200200200200100000000076d00200200200200200200200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a02470242823c8000000000000000000000000000023a42368231422a8221800000000000000000000220021d02188212820b020141f6000000000000000001f3c1f001eac1e401da41cf01c241b400000000000001b101ac81a5c19cc1924185817741678156400001558152814c8145013b413001234115010540f400e140df00da80d300ca00bf80b380a60097008680748061004c0,0⟩,
  ⟨[9],0x4314700000000000210620a0000000010c51c92cd0000000841882cd41200000314728d4125160000c624c39149459808524b39049459869c,0x76c76b76a76976876776676576476376276100a01001001076075f75e75d75c75b75a75975875775675575475375275100800900900903f03f03f07207200900900900900975074f74e74d74c74b74a74974874774674574474374274104304304304303000600600600801701701701701701700600600800800801701701701701701700600600800800800800874073f73e73d73c01d73b73a73901d01d01d06d06d06d06d01d01d01d01d73801401401401401401400700700700673701401401401401401401f00700700600600673673501401401401401401401400700700600600600600600b00b00b00b01401401401401401400700600600600600600600673473373273173072f01d01f72e72d07307302201f01f72c04a04a04a04a04a01f01f01f01f72b01901901901901901901901f00b00b00700772a72901901901901901901901901900b00b00700700700700f00f00f08c08c01901901901901901900b00700700700700700700f00f00f00b00b00b00b00b00b00b00b00b00700700700700700700700700f00f00f00b00b00b00b00b00b00b00b00b00700700700700700700700700600672872702572672506604802502502902902902902902902502502572402902902902902902902902502502502572301e01e01e01e01e01e01e01e00b00b00b00b00b72200f00f00f00f00f00f00f00f01e02500b00b00b00b00b00b00f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00b00b00f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00b00b00700700f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00b00b00700700700700f00f00f00f00f00f00f00f00b00b00b00b00b00b00b00b00b00b00700700700700700772172071f71e71d07900171c02302302302302300500100000200200200200200200200200000000071b002002002002002002002002001000000000000000000000000002002002002002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221821f421b821640000000000000000000000000000214c211c20d420741ffc000000000000000000001ff01fcc1f901f3c1ed01e4c1db000000000000000001d981d681d201cc01c3c1ba01ae01a0800000000000019e419a8195418dc1840178016a815b814b000000000148c144413d8134812a011d410fc100c0f040de40dcc0d900d240ca00bf80b380a60097008680748061004c0,0⟩,
  ⟨[10],0x21060000000000010c51c900000000008418828c00000004314724b39000000210620c3914d500008520b35049459804420a34f45355765b,0x71a71971871771671571471301501501501b71271171070f70e70d70c70b70a7097087070100100100107067057047030100100100110117027017006ff6fe6fd6fc6fb6fa6f96f86f703f03f03f07200900900900903f03f03f03f03d00900900900900a01601601601601600900900900900a00a00a6f66f56f40376f36f206c0370376f106c06c03703703703704304304304302b0060080080080170170170170170170080080080080086f00170170170170170170080080080080080080086ef0180180180180180180180080080080080080080090096ee6ed6ec6eb03002a6ea6e96e802402a02a06c06c06d06d02402a02a02a6e701401401401401401402a0070070060066e601401401401401401401402a0070060060060066e56e401401401401401401401401400700600600600600600600b00b00b6e301701701701701701701700600600600600600600600800b00b00b0070070070070070070070070170060060060060060060080080086e201d6e16e06df01f01f6de04a04a04a04a01f01f01f6dd02202202202202202201f01f01f01f6dc01901901901901901901900b00700700700700f00f01901901901901901901901900700700700700700700f00f00b00b00b00b00b00b00b00b01f00700700700700700700700f00f00b00b00b00b00b00b00b00b00700700700700700700700700700600f00f00b00b00b00b00b00b00b00b00700700700700700700700700700600600600f00f00b00b00b00b00b00b00b00b0070070070070070070070070070060060060060066db6da6d96d80016d70230230230230040010016d60230230230230230050010010016d56d40050050050050050050010010010010016d30020020020020020020020020010000000000000000000000000000000000000000020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f501f201ed800000000000000000000000000001ecc1ea81e6c1e181dac0000000000000000000000001d941d641d1c1cbc1c441bb400000000000000001ba81b841b481af41a881a04195c189c00000000000018841854180c17ac171c167415a814c413c80000000013b013741314129011f41134105c0f6c0e640d440d380d080ca80c300b940ae00a1409300834072005f404b0,0⟩,
  ⟨[11],0x10c500000000000008418800000000004314724b00000000210620a30e0000010c51ca34f4940000441c930f4535570041c930e45355765b,0x6d26d16d06cf6ce0330330410416cd6cc6cb6ca6c96c86c76c60150150150156c56c46c301501501501b01b6c26c16c06bf6be6bd6bc6bb6ba6b96b86b701001001001004f05305305301001001001001104f04f04f04f0100100100100110110116b66b56b46b36b26b16b06af6ae6ad6ac6ab03f03f03f03d00900900900903f03f03f03f03b00900900900900a01601601601601600900900900900a00a00a01601601601601601600900900900a00a00a00a00a6aa6a906c0376a86a70370370376a66a56a40370370370376a30720430430430170060060080086a201701701701701701702f0060080080080086a10170170170170170170170060080080080080080086a069f69e01801801801801801801800800800800800800800900900700700701801801801801801801801800800800800800800900900900903069d69c02402a69b05f05f04a02a02a02a02402402402402402a02a02a02a69a01401401401401401402a00700700600669969801401401401401401401400700700600600600600b00b00b01401401401401401401400700600600600600600600b00b00b00700700700700700700700700600600600600600600600600b00b00b00700700700700700700700700600600600600600600600600800800b00b00b00700700700700700700700700600600600600600600600600800800800869769669500169469369269100400100169002302302302300500100100168f00500500500500500500500100100100168e0020020020020020020020010000000000000000000000000020020020020020020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf81cd41c98000000000000000000000000000000001c801c501c081ba80000000000000000000000001b9c1b781b3c1ae81a7c19f80000000000000000000019e019b019681908189018001758000000000000174c172816ec16981620158414d013f813080000000012fc12cc1278120c117c10c80ffc0f180e1c0d0800000cd80c840c180b880ae00a1409300834072005f404b0,0⟩,
  ⟨[12],0x8400000000000004314700000000000210620a0000000010c51c92cd0000000841892cd4120000431482ce4125160031882ce41251661a,0x68d68c0dd07d07d06368b68a68968868702e02c02c02c68668502c02c02c03303368468368268168067f67e67d01201201201567c67b67a01201201501501506b06b05201201201501501501501b67967867767667567467367267167005e05e00a00a01001005305305304c00a01001001001004f04f05305300a01001001001001001102602602602602601001001001001001101101166f03d66e03d03d03d66d66c03d03d03d03d66b03f03f07203b00800900900901801801801801801800900900900900966a01601601601601600900900900900900900a66966801601601601601601600900900900900900a00a00a66766601601601601601601601600900900900900a00a00a00a00a03766503702f66405f02b02f02f66304304304302f02f02f02f66201701701701701702f00600600600866166001701701701701701702f00600600800800865f65e01701701701701701701700600600800800800800800700700700701701701701701701700600800800800800800800800700700700700600600600600600600600800800800800800800800900900700700700700600600600600600600600800800800800800800800900900900965d65c00165b65a6590230010016580230230230050010010016570050050050050050050010010010016566550020020020020020020020000000000000006546530020020020020020020020010000000000000000000000000000000000020020020020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a601a30000000000000000000000000000000001a241a0019c4197000000000000000000000000000001958192818e0188018080000000000000000000017fc17d8179c174816dc165815bc000000000000000015a41574152c14c0143c13a012e012080000000011fc11d8119c113c10b810100f500e780d880c8000000c5c0c140bb40b300a8809c808f0080006f805d804a0,0⟩,
  ⟨[13],0x430000000000000021060000000000010c51c900000000008418828c00000004314724c39100000210728c3d151500214728d3d251661a,0x65208b08b08a65165004e04e04904964f04e04904905905964e64d64c64b64a01b02102102164964802102102102102e64764602102102102102e02e02e64564464364264164063f63e01101101101106506504f01101101101201205206506501101101101201201201205205205205201101101201201201201201504663d04604663c04604604604605e05e05100900a00a00a05e05e05e01600a00a00a00a00a63b01c01c01c01c00a00a00a00a00a01001063a01c01c01c01c01c00a00a00a00a01001001001063963801c01c01c01c01c01c00a00a00a01001001001001001003d03263703603203263663563402f03203203201701701701701702f00800800800863301801801801801802f00800800800800963263101801801801801801800800800800800900900963062f01801801801801801801800800800800900900900900907100600600600600601601601601602f00800800900900900900900900a00600600600600600800800800800800800800900900900900900900a00a00a62e00162d62c07900100102302302300400100100162b62a0230230230050010010010016290020020020020020020020010000000000006280020020020020020020020010000000000000000000000006270020020020020020020020010000000000000000000000000000000000000000000000000020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001850182c000000000000000000000000000000000000181417e4179c00000000000000000000000000001790176c173016dc16700000000000000000000000001658162815e01580150814780000000000000000146c1448140c13b8134c12bc121411480000000000001130110010ac10340fa40ef00e240d340c3800000c200be40b900b180a7c09c808f0080006f805d804a0,0⟩,
  ⟨[14],0xc500000000000008418800000000004314724b00000000210620a30f0000010c524b3904d500210724c3914d55d9,0x5805807e05805807e07e62662562402c03303303362303303303304104162203303303304104104104d62162061f61e61d01201501501561c05201501501501501b06b06b01501501501501b01b01b06406406401501501501b01b01b01b02161b61a61961861761661505c00a01001001004f05305d01001001001001104f04f04f01001001001001101101102602602602601001001001101101101101161403c03c03c03c03c01001001101101101101101201203204603204661304603204604661261103f03f03200900900900901801801801801803200900900900900961060f01601601601601600900900900900900a00a60e60d01601601601601601600900900900900a00a00a00a00660c60b01601601601601601601600900900900a00a00a00a00a00a00600800800800800800801c01c01c00900900900a00a00a00a00a00a01001060a004609608001001607023023004001001001606023023023005001001001001605002002002002002002001000000000000604002002002002002002002000000000000000000603602002002002002002002002001000000000000000000000000000000000002002002002002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000153814fc0000000000000000000000000000000014e414b4146c140c000000000000000000000000140013dc13a0134c12e0125c000000000000000000001244121411cc116c10f410640fb00000000000000fa40f800f440ed80e540dac0cec0c080b0c00000af40ac40a700a04097408cc0800071c0620050c03e0,0⟩,
  ⟨[15],0x400000000000000314700000000000210620a0000000010c51c92cd00000008420a30f45400110620b3904d55d9,0x8b08a08a60104e04904904e04904904905904e04904904905905906a6005ff01b01b0210215fe01b02102102102e5fd01b02102102102e02e02e08908902102102102e02e02e02c02c5fc5fb5fa5f907001101101101106505701101101101201206506501101101101201201201205205205201101101201201201201201504b04b04b04b01101201201201201201501501504c04c04c04c04c04c5f85f705e05100900a00a00a01601601601603e00a00a00a00a00a5f601c01c01c01c00a00a00a00a00a00a0105f55f401c01c01c01c01c00a00a00a00a00a0100100105f35f201c01c01c01c01c01c00a00a00a00a0100100100100100080085f15f002602602602602600a00a00a00a0100100100100100110110045ef5ee0050015ed5ec0230010010015eb0230230050010010010010020020020020020020010000000000005ea5e90020020020020020020010000000000000005e85e70020020020020020020010000000000000000000000005e65e50020020020020020020020010000000000000000000000000000000000000000000000020020020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001348000000000000000000000000000000000000132412e812940000000000000000000000000000127c124c120411a4112c00000000000000000000112010fc10c0106c10000f7c0ee000000000000000000ec80e980e380dc00d300c7c0bb00ac000000ab40a840a3c09dc095808b007f0070c061004fc03d0,0⟩,
  ⟨[16],0x860000000000000851c900000000008418828c0000000841c92cd4130010c51ca30f454598,0x6305807d06306305805807e02c02c02c02c02c03303302c02c02c0330330330415e402c02c0330330330410410415e35e20120120120150da01201201501501506b01201201501501501501b06406b01201501501501501b01b01b06406406401501501501501b01b01b01b0215e105c5e005c05c05c5df5de05d00a00a0100105dd5dc05301c00a0100100100105db02602602600a0100100100100100115da0260260260260100100100100100110110115d95d80260260260260260100100100100110110110110115d75d65d55d403c03c03c03c0100100100100110110110110110120125d35d20050015d10230010010015d00230040010010010010020020020020020010000000000000020020020020020020010000000000000005cf5ce0020020020020020020000000000000000000005cd5cc00200200200200200200100000000000000000000000000000000000200200200200200200200100000000000000000000000000000000000000000000000000000000300200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a0105800000000000000000000000000000000104010040fb00f440000000000000000000000000f2c0efc0eb40e540ddc0d4c00000000000000000d340d040cb00c440bc00b240a640980000009740950091408c0084807b807040638054804400320,0⟩,
  ⟨[17],0x300000000000004318800000000004314724b00000004314728c39100008418930e453558,0xdf0df5cb04d04d04d04d04104d04d04d04e04e04104d04d04d04e04e04e0495ca01501b01b01501b01b01b01b01501b01b01b01b0210210de01b01b01b01b0210210210210890de01b01b01b02102102102102e02e5c95c80700700570100100100105c70570100100100110110260260260100100100110110110115c603c03c03c0100100110110110110120125c503c03c03c03c0100110110110110120120120125c45c35c204b04b04b0100110110110110120120120120120150040015c10050010010230040010010010010020020020020010000000000005c00020020020020020010000000000000005bf0020020020020020020000000000000000000005be5bd0020020020020020020020000000000000000000000005bc5bb5ba0020020020020020020010000000000000000000000000000000000000000000000030020020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed4000000000000000000000000000000000ec80ea40e5c0dfc0000000000000000000000000df00dcc0d900d3c0cd00c4c00000000000000000c400c1c0be00b8c0b140a8409dc09100000000008f808c808800814078406dc0610052c04300310,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x10600000000000010620a00000000214724b35000004314828d413557,0x5905906a06a05905906a06a06a0dd02102102102e02102102102e02e02e02102102102e02e02e02c02c5b902102102e02e02e02c02c02c0335b85b70570110110110115b60d60110110110120125b55b40110110110120120120125b304b04b0110110120120120120120155b204b04b04b0110120120120120120150150155b15b05af07c07c01101201201201201201501501501501b0010050010015ae0010010010015ad0230050010000000000000020020020020010000000000000005ac0020020020020020000000000000000000005ab5aa0020020020020020020000000000000000000000005a95a85a70020020020020020020010000000000000000000000000000000000000030020020020020020020000000000000000000000000000000000000000000000000000000000020020020000000000000000000000000000000000000c800c38000000000000000000000000000000000c080bc00b600ae8000000000000000000000ad00a940a4009d4095008b407f40000000007e807c40788072806b006140554047003740260,0⟩,
  ⟨[19],0x450000000000000051c900000000010620a30e00004314728c3d14d6,0x6307d06306305805802e02c02c02c03302e02c02c02c03303303302e02c02c02c0330330330410410110120120125a60120120120120155a50120120120120150150155a40d901201201201501501501501b5a307c07c01201201501501501501b01b01b5a25a10d801201201501501501501b01b01b01b0210010050010015a000500100100159f00400100000000000000200200200200100000000000000000200200200200200000000000000000000059e59d00200200200200200000000000000000000000059c59b00200200200200200200000000000000000000000000059a5990020020020020020020000000000000000000000000000000000000000000000000020020020020020000000000000000000000000000000000000b540b180000000000000000000000000000000000000adc0a880a1c00000000000000000000000009ec09a4094408cc083c07940000000007880764072806d4065c05cc0518044c03680260,0⟩,
  ⟨[20],0x10620a30f495,0x400100400400400100000000000000200200100000000000000000200200200000000000000000000000200200200200000000000000000000000059800200200200200200000000000000000000000000059759600200200200200200000000000000000000000000000000000000059500200200200200200200000000000000000000000000000000000004b804700410039803080254017c0080,0⟩,
  ⟨[21],0x10620a30e412,0x5940040040045930050000000000005920050010000000000000000020020020000000000000000000000020020020020000000000000000000000000020020020020020000000000000000000000000000020020020020020000000000000000000000000000000005910020020020020020000000000000000000000000000000000000470042803c8035002c0021801580080,0⟩,
  ⟨[22],0x10620a30e412,0x59000400400458f00500000000000058e00500100000000000000000200200200000000000000000000000200200200200000000000000000000000058d00200200200200000000000000000000000000058c0020020020020000000000000000000000000000000000680020020020020020000000000000000000000000000000000000470042803c8035002c0021801580080,0⟩,
  ⟨[23],0x51c92cd3d1,0x500000000000058b00500000000000000000200200000000000000000000000200200200000000000000000000000000200200200200000000000000000000000000058a00200200200000000000000000000000000000000058900200200200200000000000000000000000000000000000003d0037c0310028c01f0013c0070,0⟩,
  ⟨[24],0x51c92cd3d1,0x50000000000005880050000000000000005870050000000000000000000000020020020000000000000000000000005860020020020000000000000000000000000005850020020020000000000000000000000000000000000b758400200200200000000000000000000000000000000000003d0037c0310028c01f0013c0070,0⟩,
  ⟨[25],0xe,0x20020000000000000000000000000000000000000010,0⟩,
  ⟨[26],0xd,0x20000000000000000000000000000000000000010,0⟩,
  ⟨[27],0xd,0x20000000000000000000000000000000000000010,0⟩,
  ⟨[28],0xd,0x20000000000000000000000000000000000000010,0⟩,
  ⟨[29],0xc,0x10,0⟩,
  ⟨[30],0xc,0x10,0⟩,
  ⟨[31],0xc,0x10,0⟩,
  ⟨[32],0xb,0x10,0⟩,
  ⟨[10,10],0x20000000000000431470000000000031892cd0000000431882cd4120000431882cd3d2516,0x800800700700700600700700600600600700700600600600600600b00b00b02000b00b00b00700702002200b00b00b00700700700702002200b00b00b00700700700700700701901900b00b00b00700700700700700700700702502902502502902900f00f00b00b02902900f00f00b00b00b00b58302202200f00f00b00b00b00b00b00b58202200f00f00f00b00b00b00b00b00b00b00b58158003100f00f00f00b00b00b00b00b00b00b00b00700757f00f00f00f00f00f00b00b00b00b00b00b00b00b00700700700700100500000000400500100000000000500500200000000000000057e00500500200000000000000000000057d00500500000000000000000000000000000057c0010010000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed4000000000000000000000000000000000ec80ea40e680e1400000000000000000000000000000df00da80d3c0cb80c1c00000000000000000c100bec0ba40b440ac00a240964088c000000000880085c081407b40730069405e0050804180310,8⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,9],0x20000000000000431480000000000441892cd00000004418928d3d10000441c92cd412516,0xa00a02f02b00800803700800800800857b01800800800800800900902a02400700700702400700700700600657a02400700700700600600600602401401400700700600600600600600657901700700700700600600600600600600600801f02202201f01f02202200b00b00b00702202202200b00b00b00700700702202201900b00b00700700700700757801901900b00b00b00700700700700700700757757600b00b00b00b00700700700700700700700700657500b00b00b00b00b0070070070070070070070070060060060000050020000000050050050000000000015740050050020000000000000005730050050000000000000000000000005720050000000000000000000000000000000000dc0010000000000000000000000000000000000000000005710000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1c000000000000000000000000000000000f100eec0eb00e500000000000000000000000000e440e140dcc0d600cdc0c4000000000000000000c340c040bbc0b500ad80a3c098808bc0000000008b00880082c07c0073c06a005e0050804180310,7⟩,
  ⟨[11,10],0x100000000000000110600000000000214828c00000000214828c3d100000314828c3d14d5,0xa00802b00800800857000800800800800900700701d00700700700601d02400700700700600600601d02400700700700600600600600601401400700700700600600600600600600601f01f02200b00b00b00b56f02202200b00b00b00700702202202200b00b00b00700700700702202201900b00b00b00700700700700700756e01901900b00b00b00b00700700700700700700700756d56c00b00b00b00b00b00700700700700700700700700600600500000000500200000000000500500500000000000000056b00500500000000000000000000056a0050000000000000000000000000000005690010010000000000000000000000000000000000005680000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db40000000000000000000000000000000000000da80d780d3000000000000000000000000000000d180cdc0c7c0c040b74000000000000000000000b5c0b200ac00a4809b809040838000000000000081407d807780700067005bc04f0040c0310,8⟩,
  ⟨[11,11],0x8400000000000110624b00000000110724b39000000210724c3914d5,0x800800800800800800701d00700700701d00700700700600656701d00700700700600600600601401400700700700600600600600600601f02200b00b00b56602200b00b00b00b00756502202200b00b00b00700700756402202200b00b00b00700700700700756301901900b00b00b00b00700700700700700700756256100b00b00b00b00b00700700700700700700700700600500000500000000000500500500000000000000500500500000000000000000056000400100000000000000000000000000055f00100100000000000000000000000000000000055e55d0010000000000000000000000000000000000000000000dc00100000000000000000000000000000000000000000000000000055c0000000000000000000000000000000000000000000000000000000000000bd80ba800000000000000000000000000000b9c0b6c0b240ab80a34000000000000000000000a2809f809a4093808b4080c074c0000000000000734070406b0064405b4050c0440035c0260,9⟩,
  ⟨[12,8],0x430000000000000431470000000000441c92cd0000000841892cd3d10000841882cd3d2516,0x1105301101203d03b00900a03b00900a00a00a01600900a00a00a00a00a03702b00600600802b02b00600600800800855b03600600600800800800800855a03601800600800800800800800800955901801801800800800800800800800900900955802a02402a02a02a02401900700700700755702401400700700700700600655602401401400700700700600600600655501401401400700700700600600600600600655455301700700700700700600600600600600600600855200700700700700700700600600600600600600600800800802300100500500100100500500100100100100500500200000000000000055100500200200000000000000000000055054f00200000000000000000000000000000054e0020000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f500f2c000000000000000000000000000000000f200efc0ec00e6c0000000000000000000000000e600e300ddc0d700cec0c5000000000000000000c380c080bc00b540ad00a34098008b400000000089c086c082407c4074006a405f0051804280320,6⟩,
  ⟨[12,9],0x100000000000000110600000000000314828c00000000314828c39000000318828d3d1516,0x1100903d00900a00a01600900a00a00a00a02b00600602b00600600800854d02b00600600800800800854c01700600600800800800800800854b01801800600800800800800800800900902402a02a02400700700700702402402400700700700700654a0240240070070070070060060065490140140140070070070060060060060065480140140070070070070060060060060060060065475460070070070070070060060060060060060060080080050010010050050050010010010050050020000000000000000050050050020000000000000000005450050050050000000000000000000000000005445430020000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000de40000000000000000000000000000000000000dd80da80d6000000000000000000000000000000d3c0d000ca00c280b98000000000000000000000b740b380ad80a6009d009280868000000000000084407fc079c0724068805d4050804180310,7⟩,
  ⟨[12,10],0x840000000000010c624b00000000110724c39000000214724c3904d5,0x900a00900a00a00a00600600600802b00600600800800854202b00600600800800800800854101800600600800800800800800800902a02400700700754002400700700700700702402402400700700700700600653f02402401400700700700700600600600653e01401401400700700700700600600600600600653d53c01700700700700700700600600600600600600600800500153b00500100100100500500200000000000000500500500000000000000000053a0050050050000000000000000000000005390050050000000000000000000000000000000000000010010000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd80ba800000000000000000000000000000b9c0b780b300ac40a40000000000000000000000a340a0409b0094408b4080c074c000000000000073406f806a4063805a805000440035c0260,8⟩,
  ⟨[12,11],0x430000000000000c520a0000000000c620a34f0000010c624b390494,0x900900a00a03000600603000600600800853803000600600800800800801701700600600800800800800800801f00700701d02400700700700701d02400700700700700700601d0240240070070070070060060065370140140140070070070070060060060060065360140140070070070070070060060060060060060060010050010010050050000000000005350050050010000000000000005340050050050000000000000000000005335320050010000000000000000000000000000005310050010010000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae80ac4000000000000000000000000000000000aa00a640a04098c0000000000000000000000000968092008c0084807ac06f800000000000006ec06c806800614059004e8042803500260,9⟩,
  ⟨[12,12],0x20000000000000431880000000000851c930e00000008520a34f454,0x900a00600600600803000600600800800801700600600800800800800801f00701d02400700700701d02400700700700700701d02400700700700700700600653002401400700700700700700600600600652f01401400700700700700700600600600600600600500100500100000000052e00500100000000000000052d00500500000000000000000000052c52b00500100000000000000000000000000052a00500100100000000000000000000000000000000000100000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ac0000000000000000000000000000000009a0097c093408d400000000000000000000000008bc0880082c07c00730068800000000000000000670063405d4055c04c0040c03400250,10⟩,
  ⟨[13,8],0x200000000000000210600000000000318828c00000004318828c3d100004318828c3d14d5,0x1b01b05101004c03901001002602601001001101103600800803603600800800900952903b00800800900900900952803b00800800900900900900900a52701601600800900900900900900a00a00a52602a02f02f52502b00600600600652401401400600600600600652302b01700600600600600600800852201701701700600600600600800800800852152001707101700600600600600800800800800800851f00700701800600600600600600800800800800800800800900100500100151e00500100100100151d00500200000000000000051c00200200000000000000000000051b00500000000000000000000000000000051a5190000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e140000000000000000000000000000000000000dfc0dcc0d8400000000000000000000000000000d600d180cb80c400bb000000000000000000ba40b800b380ad80a6009d0091c0850000000000844082007d807780700067005bc04f0040c0310,6⟩,
  ⟨[13,9],0xc500000000000210724b00000000214724b35000000314728c3904d5,0x51803901002601001001001103600803600800800951703600800800900900951601800800800900900900900951501600800800900900900900900a00a02a02f51400700600600602b02b00600600600600651302b02b00600600600600600851201701700600600600600600800800851101707101700600600600600800800800800851050f00701700600600600600600800800800800800800800500100100500500100100100500500000000000000050e00500500200000000000000000050d00500500000000000000000000000000050c00500000000000000000000000000000000000000100000000000000000000000000000000000000000000050b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c200be400000000000000000000000000000bcc0b9c0b480adc0a58000000000000000000000a400a0409b0094408c0082407640000000000000740070406b0063805a805000440035c0260,7⟩,
  ⟨[13,10],0x4300000000000008520a0000000010c624b34f00000210724b350494,0x3901c01001000800803600800800900950a03600800800900900900950901600800800900900900900900a02a00700600603000700600600600650802b02b00600600600600600650702b02b0170060060060060060080085060170170710060060060060060080080080085050170070170060060060060060080080080080080080050010050010010015040050050000000000005030050050000000000000000005020050050000000000000000000000005010050000000000000000000000000000000005000010010000000000000000000000000000000000000004ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b180af4000000000000000000000000000000000adc0aa00a4009c80000000000000000000009bc0998095008e4086007c4071000000000000006f806c806740608058404e8042803500260,8⟩,
  ⟨[13,11],0x10000000000000841c90000000000c51ca30e0000010c620b34f494,0x100370080370080080094fe0370080080090090090180180080080090090090090090240070060300070060060060300070060060060060064fd03002b0060060060060060060084fc0170170710060060060060060080080084fb0170070170060060060060060080080080080080010050010010050050000000000000040050050000000000000004fa0040050050000000000000000000004f90040010000000000000000000000000000004f80010010000000000000000000000000000000000004f74f60010000000000000000000000000000000000000000000004f50000000000000000000000000000000000000000000000000000000000a30000000000000000000000000000000000a1809e809940928000000000000000000000000090408c8087407fc076c06c400000000000006b80694064c05ec056804cc041803400250,9⟩,
  ⟨[13,12],0x31470000000000841892cd0000000851ca30e453,0x2f0080080370080080090090180080080090090090090240070240070060060300070060060060064f40300070060060060060060064f302b0070060060060060060060080084f20170070060060060060060060080080080080050010050050000000000050050000000000000004f10040050000000000000000000004f00040010000000000000000000000000004ef0010010000000000000000000000000000000004ee4ed0010000000000000000000000000000000000000000004ec0000000000000000000000000000000000000000000000000000000864082807d400000000000000000000000007bc078c074406d8065405b8000000000000000005a005640510049804080360029401b0,10⟩,
  ⟨[13,13],0xc600000000000214828c00000004418930e413,0x80080090180080080090090090070060240070060060064eb03000700600600600600603002b0070060060060060060060084ea0170070060060060060060060080080080010040050000000040050000000000000040050050000000000000000004e90040040010000000000000000000000004e80040010010000000000000000000000000000004e70040010000000000000000000000000000000000000000db4e6000000000000000000000000000000000000000000000000000077007280000000000000000000000000000071006d4067405fc056c00000000000000000560053004e8047c03ec0344028401a0,11⟩,
  ⟨[14,7],0x200000000000000210600000000000314728c00000008418828c3d10000841882cd3d24d6,0x2c02c05701203c01201201204b01201201201501503e00900a05100900a00a00a01600900a00a00a00a00a4e505100900a00a00a00a00a0100104e401c01c00a00a00a00a00a01001001001002b02f4e302f02f0324e20170060080080084e10170170080080080080084e00180180080080080080080080094df0180180180080080080080080090090094de4dd01800601802f0080080080080090090090090094dc4db4da00600800800800800800800900900900900900900a0230010050050010010050050010010010014d90020020000000000000004d84d70020020010000000000000000004d60020020020020000000000000000000000004d54d40020000000000000000000000000000000000000004d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e5c0000000000000000000000000000000000000e440e140dcc00000000000000000000000000000da80d6c0d180ca00c1000000000000000000bf80bc80b800b200aa80a18096408980000000008800850080807a80724068805d404fc04180310,5⟩,
  ⟨[14,8],0x10000000000000010c500000000000214724b00000000314724b39000004314728c3904d5,0x2c4d24d101201204b01201201201503b00903b03b00900a00a4d005100900a00a00a00a4cf05100900a00a00a00a00a0104ce01c00900a00a00a00a00a01001001002b02f02f4cd0060060080084cc0170060080080080084cb0170060080080080080080084ca0180180080080080080080080090094c94c80180180180080080080080080090090090094c74c60180060180080080080080080090090090090090090010050010010050050010010010050050000000000000004c54c40020020000000000000000004c34c20020020000000000000000000000004c10020020000000000000000000000000000000004c04bf0000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d300000000000000000000000000000000000000d240d000cc400000000000000000000000000000cac0c700c1c0bb00b2c000000000000000000000b080acc0a780a0c098808e0082000000000081407f007b4076006e8065805b004f0040c0310,6⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,9],0x840000000000010c620a00000000210620a30f00000214724b350493,0x4be05c03c01201201203e03b00900a4bd03b00900a00a00a4bc01600900a00a00a00a00a4bb01c00900a00a00a00a00a01001002b02f02b0060060080360060060080080084ba0360060080080080080084b90180060080080080080080080094b80180180080080080080080080090090094b74b60180060180080080080080080090090090090090050010050050010010010050050020000000000000050050050000000000000000004b50050050020000000000000000000004b40020020000000000000000000000000000004b34b20050000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3c0b0c00000000000000000000000000000b000adc0a940a3409bc0000000000000000000009a40974092c08cc085407c4071000000000000006f806bc066805fc057804dc041c03440260,7⟩,
  ⟨[14,10],0x20000000000000841c90000000000c520a30f00000110620a34f454,0x120124b100903b00900a00a4b003b00900a00a00a00a4af01c00900a00a00a00a00a01002b00600602b0060060080084ae0360060060080080080084ad0360170060080080080080080084ac0180180060080080080080080080090094ab4aa0180180060080080080080080080090090090090014a90050010010050050000000000000050050050000000000000000050050050000000000000000000004a84a70050020000000000000000000000000004a60020020000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3c000000000000000000000000000000000a2409f409a00934000000000000000000000000091008d4087407fc076c06b800000000000006ac067c063405d4055c04c0040c03400250,8⟩,
  ⟨[14,11],0x431480000000000841c92ce00000008520a30f453,0x3d03d00900a03d00900a00a00a01601600900a00a00a00a00a02b00602b0060060084a502b0060060080080084a40370060060080080080080084a30180180060080080080080080080094a24a10180180060080080080080080080090090090010010050050000000004a000500500000000000000049f00500500100000000000000000049e00500500500000000000000000000000049d49c00200100000000000000000000000000000000049b49a00100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d408b00874081400000000000000000000000007fc07cc0778070c068805e0000000000000000005c8058c052c04b40424037002a401c0,9⟩,
  ⟨[14,12],0x110600000000004314828c0000000441c930e413,0x903200900a00a01600900a00a00a00a02f02b00600602b00600600800849902b00600600800800800849801700600600800800800800800849701800600600800800800800800800900900100500500000049600500100000000000049500500100000000000000000049449300500500000000000000000000000049200500500100000000000000000000000000000049149000100100000000000000000000000000000000000048f00000000000000000000000000000000000000000000000000000007d407a4075c0000000000000000000000000750072c06f00690061805880000000000000000057c054c04f8048c03fc0354029401b0,10⟩,
  ⟨[14,13],0x8500000000000210724b0000000031882cd413,0x900a01600900a00a00a48e00602b00600600848d02b00600600800800802b01700600600800800800800848c01800600600800800800800800800900400100048b00400100000000000400500100000000000000048a00400500100000000000000000000048900500500100000000000000000000000000048848700500100100000000000000000000000000000000048648500000000000000000000000000000000000000000000000000006f806bc000000000000000000000000000006a40674062005b4053000000000000000000000050c04c4046403e00344028401a0,11⟩,
  ⟨[14,14],0x430000000000010c520b00000000214728d3d2,0x900900a00a03003000600603000600600800803002b0060060080080080080170170170060060080080080080080080040010040040010000000040040010000000000004840040040010000000000000000004830040040050010000000000000000000000004820010020020010000000000000000000000000000000db481000000000000000000000000000000000000000000000000065c06380000000000000000000000000000062c060805cc056c04e80000000000000000000004d00494044003c8032c027801a0,12⟩,
  ⟨[15,7],0x10000000000000010c500000000000210620b00000004314724b38f00004418828c391453,0x4e0da0d901b01b0d801b01b01b02103901003903901001005d03901001001001105d03901001001001101101148047f03c01001001001101101101101203203603203247e00800800800947d01800800800900900901801800800800900900900900947c01601600800900900900900900a00a47b47a01601601600900900900900900a00a00a00a47901600800800900900900900900a00a00a00a00a00a0014780050010014770050050010010014760020020010000000000004750050020010000000000000000004740020020020010000000000000000000004730020000020020000000000000000000000000004720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0c0000000000000000000000000000000000000d000cdc0ca000000000000000000000000000000c880c580c100bb00b2c00000000000000000b200afc0ac00a6c0a00097c08d4082000000000081407e4079c073c06c40634058c04c003f40310,5⟩,
  ⟨[15,8],0x840000000000010c620a00000000210620a34f00000214724b350493,0x47101b01b01b01b01b03905d03901047005d03901001001046f05d03901001001001101146e02602601001001001101101101103603203600800800846d00800800800900946c01800800800900900900946b01600800800900900900900900a46a46901601600800900900900900900a00a00a46846701601600800900900900900900a00a00a00a00a0010014660050010010014650050000000000000004640020020000000000000000004630050020010000000000000000000004620020000020000000000000000000000000004614600000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b480b1800000000000000000000000000000b0c0ae80aa00a4009c80000000000000000000009b00980093808d8086007c4071000000000000006f806bc066805fc057804dc041c03440260,6⟩,
  ⟨[15,9],0x30000000000000841c90000000010c51ca30e00000110620b34f454,0x5201b01b03903904c03901001045f05d03901001001001145e02602601001001001101101103203600800803600800800800945d00800800800900900945c01801800800800900900900900945b45a01600800800900900900900900a00a45945801601600800900900900900900a00a00a00a0010050010010010050050000000000000050050000000000000000004570050050050000000000000000000004560050020000010000000000000000000000004550050000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000d70000000000000000000000000000000000000000000000000000000000a3c000000000000000000000000000000000a2409f409a00934000000000000000000000928090408c8087407fc076c06c400000000000006b80688064005e0055c04c0040c03400250,7⟩,
  ⟨[15,10],0x10000000000000031480000000000841892ce0000010c51ca30e413,0x1b05103901004c03901001001045402602601001001001101103600803600800800803600800800800900945303b00800800800900900900945201601600800800900900900900900a45145001601600800800900900900900900a00a00a00144f00100100500000000000000500500000000000000044e00500500000000000000000000044d00500500000000000000000000000000044c0020000000000000000000000000000000000000010000000000000000000000000000000000000000000000d7000000000000000000000000000000000000000000000000000000094c000000000000000000000000000000000000092808ec088c0000000000000000000000000874084407fc0790070c06640000000000000658063405f805a4052c049c03f403340250,8⟩,
  ⟨[15,11],0x210700000000004418828d0000000841ca30e413,0x44b03944a03901001044902601001001001001103244803600800844702f00800800800944603600800800800900900901801800800800800900900900900944544401601600800800900900900900900a00a00100100500000000000400500000000000000044300400500500000000000000000044200400500500000000000000000000000044100500100000000000000000000000000000000044000100000000000000000000000000000000000000000043f0bc000000000000000000000000000000000000000000000000000081c07ec0798000000000000000000000000078c075c071406b4063c05a00000000000000000058805580504048c03fc0354029401b0,9⟩,
  ⟨[15,12],0xc500000000000214724c0000000441882cd412,0x4603901000a01001001001003200843e02f00800800843d03600800800800900903601800800800800900900900943c43b01600800800800900900900900900a00100500500000000400500000000000000400500000000000000000043a004005000000000000000000000000439005001000000000000000000000000000000438437001001000000000000000000000000000000000000436435000000000000000000000000000000000000000000000000071c06e0000000000000000000000000000006c8068c063805cc053c00000000000000000530050004b8045803d40338027801a0,10⟩,
  ⟨[15,13],0x4400000000000110624b00000000314828d3d2,0x3901c01001001003703702f00800803702f00800800800903703601800800800800900900943401801800800800800900900900900900400100000400500000000000400400500000000000000000400400500000000000000000000043300400500100000000000000000000000000043200400100100000000000000000000000000000000008643100200000000000000000000000000000000000000000000006a4067400000000000000000000000000000668063805f0058405000000000000000000000004dc04a0044003c8032c027801a0,11⟩,
  ⟨[15,14],0x8520a00000000210724c3d1,0x2f00843002f00800800842f03703600800800800900901801801800800800800900900900907900100400500000042e00400500000000000042d00400400000000000000000042c00400400100000000000000000000000042b42a005002001000000000000000000000000000000086429000000000000000000000000000000000000000000000052c04f00490041800000000000000000000040003d0037c0310028001cc0100,12⟩,
  ⟨[15,15],0x441890000000000c624c391,0x2f42802f00800842702f00800800800901801801800800800800900900900400100042600400500000000042542400400500000000000000042342242100400100000000000000000000042000400500200100000000000000000000000000041f41e00200000000000000000000000000000000000000000004c00490044803dc00000000000000000000000003b803700304027401cc0100,13⟩,
  ⟨[16,6],0x10c500000000000210620900000004314724b34f00004418828c390453,0x2e02e02e02c02e02e02c02c02c41d01141c01101101241b01101101201201241a01101101201201201201541901101201201201201501501541841741604c41500900900900a01601600900900a00a00a01601600900900a00a00a00a00a41401c01c00900a00a00a00a00a01001041301c01c01c00a00a00a00a00a01001001001041241141002600a00a00a00a00a01001001001001001100140f00100100140e00500100100100140d00200200100000000000000200200200200000000000000000040c00200200200100000000000000000000040b00200200200200100000000000000000000000040a0020000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c300c0c0bd000000000000000000000000000000bb80b880b400ae00a7400000000000000000a680a440a0809b4094808c408280774000000000768073806f006900618058804e0042003540270,4⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,7],0x840000000000010c51c900000000210624a30f00000214724c350492,0x2e02e02e02e02c02c06205701101106906201101201240901101101201201201240801101101201201201201501540704601800900900940600900900900a00a40501601600900900a00a00a00a40401c00900900a00a00a00a00a01040301c01c00900a00a00a00a00a01001001040240101c01c00900a00a00a00a00a0100100100100100010014000050010010013ff0020010000000000003fe0020020000000000000000003fd0020020020010000000000000000000003fc0020020020000000000000000000000000003fb3fa0020000000000000000000000000000000000000003f90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b240af400000000000000000000000000000ae80ac40a880a3409c80000000000000000000009b00980093808cc085407c4071000000000000006f806bc066805fc056c04d0041003380260,5⟩,
  ⟨[16,8],0x30000000000000841890000000010c51ca30e00000210620b34f452,0x2e02e02c0570110570620110120570690110120120123f83f70110110120120120120153f603b00900903b00900900900a3f500900900900a00a00a3f401601600900900a00a00a00a00a3f33f201c00900900a00a00a00a00a0100103f13f001c01c00900a00a00a00a00a0100100100100010010050010010013ef0050000000000003ee0020000000000000000003ed3ec0020020000000000000000000003eb3ea0020020000000000000000000000000003e93e80020000000000000000000000000000000000003e73e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a24000000000000000000000000000000000a0c09dc0994092800000000000000000000091c08f808bc086807f0076006b800000000000006a00670062805c8054404a803f403280250,6⟩,
  ⟨[16,9],0x10000000000000031480000000000841882cd0000010c51c92ce411,0x2e0690620110570110110120123e503c01101101201201201203e00903b00900900903b00900900900a00a01600900900900a00a00a00a3e43e301c00900900a00a00a00a00a0103e23e101c00900900a00a00a00a00a0100100100010050010010050000000000000050050000000000000000050050000000000000000000000020020020000000000000000000000003e00050020000000000000000000000000000000003df005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090400000000000000000000000000000000000008e008a40844000000000000000000000000082c07fc07b4075406d006340000000000000628060405c805740508048403dc031c0250,7⟩,
  ⟨[16,10],0x210700000000004418828d0000000841c930e411,0x5c06205c0690110123de03c01101101201201203e3dd03b00900903b03200900900900a03b03b00900900900a00a00a01601600900900900a00a00a00a00a3dc3db01c01c00900900a00a00a00a00a0100100010010050000000000050050000000000000003da0050050000000000000000003d93d80050020000000000000000000000003d73d60020020000000000000000000000000000003d53d400200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f807c807740000000000000000000000000768073806f006900618057c00000000000000000564053404e0047403e4033c027c01b0,8⟩,
  ⟨[16,11],0xc600000000000314724c0000000441892cd3d2,0x3d30690113d203c0110110120123d103e0093d00320090090093cf03200900900900a00a01601600900900900a00a00a00a3ce3cd01c00900900900a00a00a00a00a0100010050010000000050050000000000003cc0050050000000000000000003cb0040050010000000000000000000003ca0020020020000000000000000000000000003c90050010000000000000000000000000000000000003c8000000000000000000000000000000000000000000000000000073406ec000000000000000000000000000006c8068c063805cc053c00000000000000000530050004b8044c03c8032c027801a0,9⟩,
  ⟨[16,12],0x4400000000000210624b00000000318828d3d2,0x693c701101101203203e03d03200900903d03200900900900a3c603b01600900900900a00a00a3c501601600900900900a00a00a00a00a0050010003c40050050000000003c30050010000000000000003c20050010000000000000000000003c13c00050020000000000000000000000000003bf3be0050010000000000000000000000000000000003bd3bc00000000000000000000000000000000000000000000000006bc068c00000000000000000000000000000674064405fc0590050c0000000000000000000004e804a0044003c8032c027801a0,10⟩,
  ⟨[16,13],0x30000000000000c520a00000000214728c3d1,0x2601101103d03200903d03200900900903d03b03200900900900a00a3bb01601600900900900a00a00a00a0040013ba0040010000000040050010000000000003b90040050010000000000000000003b80050050010000000000000000000000003b73b60040020010000000000000000000000000000000bb3b500000000000000000000000000000000000000000000005f80000000000000000000000000000000005d40598053804c00000000000000000000004a8046c041803a00310025c0190,11⟩,
  ⟨[16,14],0x441ca0000000000c624b390,0x323b40320090093b303d03200900900900a3b201601601600900900900a00a00a0040010003b10040010000000003b03af0040010000000000000003ae0040050010000000000000000000003ad0050020020010000000000000000000000000003ac00000000000000000000000000000000000000000000004c00490043c03c400000000000000000000000003a0035802ec026801c00100,12⟩,
  ⟨[16,15],0x21490000000000c520b390,0x320093ab0320090090093aa01601600900900900900a00a0040010010040040010000003a90040040010000000000003a83a70040040010000000000000000003a60040050020020010000000000000000000000003a500200000000000000000000000000000000000000000004440408039c0000000000000000000000000378033c02dc025801b000f0,13⟩,
  ⟨[16,16],0x1070000000000441ca34f,0x3a403200900901600900900900900900a0010040010010003a30040010010000000003a23a10040010010000000000000003a000400500200100000000000000000000000039f002000000000000000000000000000000000000000038c0338000000000000000000000000032c02fc02a80230019400e0,14⟩,
  ⟨[17,6],0x40000000000010c51c800000000210620a30e00000214724b34f412,0x3304104104d39e39d01201539c01201501501539b01201501501501b01b01201501501501b01b01b01b39a04c01600a00a00a01c00a00a00a00a01001c00a00a00a00a01001001001c01c00a00a00a01001001001001039902602600a00a01001001001001001101139839702600a00a0100100100100100110110110110010010050010010010010020020010000000000000020020020010000000000000000020020020010000000000000000000000020020020020010000000000000000000000003960000020020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9000000000000000000000000000000a840a600a2409d00970000000000000000000000958092808e008800808077806d000000000000006b8067c062805bc0538049c03e803280250,4⟩,
  ⟨[17,7],0x300000000000008418800000000110620a2ce00000210724b34f452,0x330410410d501239501201501506201201501501501b39401201501501501b01b01b39339203900a00a39103e00a00a00a00a39001c00a00a00a00a01001038f01c01c00a00a00a01001001001038e02600a00a00a01001001001001001138d38c02600a00a00a01001001001001001101101100100100500100100138b00200100000000000038a0020020010000000000000003890020020010000000000000000000003880020020020010000000000000000000000003873860000020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a48000000000000000000000000000000000a300a0009b8095800000000000000000000094c091c08d4087407fc077806d000000000000006b80688063405c8054404a803f403280250,5⟩,
  ⟨[17,8],0x10000000000000031470000000000c51c92cd0000010c51c92cd411,0x410d601201538501201501501538401201501501501b01b38303900a38203e00a00a00a38103e00a00a00a00a01038001c00a00a00a00a01001001037f01c01c00a00a00a01001001001001037e37d02600a00a00a01001001001001001101100100100100100500000000000000200000000000000000000500200000000000000000000000200200100000000000000000000000000200000200000000000000000000000000000037c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091c00000000000000000000000000000000000008f808bc08680000000000000000000000000844080807b4074806c40628000000000000061c05f805bc056804fc047803dc031c0250,6⟩,
  ⟨[17,9],0x100000000000000110600000000008418828c0000000851c930e3d0,0x330d506201201501537b01201501501501b03e03905103e00a00a37a03e00a00a00a00a37901c00a00a00a00a01001037801c00a00a00a00a01001001001037737602600a00a00a010010010010010011001001005000000000000005005000000000000000005005000000000000000000000375005002002000000000000000000000000374373002000001000000000000000000000000000372000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088c00000000000000000000000000000000000008800850080800000000000000000000000007f007c00778071806a00610000000000000000005f805bc056804fc046c03c403100250,7⟩,
  ⟨[17,10],0xc500000000000314724c0000000841c92cd3d2,0x7001201501201201501501504603e00a05103e00a00a00a05103e00a00a00a00a01001c01c00a00a00a00a01001001037101c01c00a00a00a00a01001001001001000100100500000000037000500000000000000036f00500500000000000000000036e00500500000000000000000000000036d00200200000000000000000000000000000036c00200000000000000000000000000000000000000036b00000000000000000000000000000000000000000000000000007400704000000000000000000000000000006e006a4065005e405540000000000000000053c050c04b8044c03c8032c027801a0,8⟩,
  ⟨[17,11],0x8500000000000110624b0000000441882cd3d2,0x36a07036901201201501503e04603e00a00a04603e00a00a00a00a36801c03e00a00a00a00a01001036701c01c00a00a00a00a01001001001000100500100000036600500000000000036500500000000000000000036436300500500000000000000000000036200500200200000000000000000000000000036100500100000000000000000000000000000000000036008800000000000000000000000000000000000000000000000006e006a4000000000000000000000000000006980668062005b405300000000000000000052404f404ac044c03c8032c027801a0,9⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,12],0x314724b34f,0x50010000050050000000000040050000000000000000040050000000000000000000000050050000000000000000000000000000050010000000000000000000000000000000000000000000000000000000000000000000000000000000340030402b0024401c001240070,10⟩,
  ⟨[17,13],0x210620a30e,0x400100400100000000500500000000000000400500000000000000000000500100000000000000000000000000500100000000000000000000000000000000000000000000000000000000000000000000000002f802c80280022001a801180070,11⟩,
  ⟨[17,14],0xc51c930f,0x400100000400500000000000400500000000000000000400100000000000000000000000500200100000000000000000000000000035f00200000000000000000000000000000000000000002a00264021001a401140060,12⟩,
  ⟨[17,15],0x51c930f,0x35e00400100000035d00400500000000000035c00400100000000000000000000400200200100000000000000000000000035b00200000000000000000000000000000000000000002540200019401040050,13⟩,
  ⟨[17,16],0x10700000000000418930f,0x35a03d03e00a01600900900a00a00a00a359004001000358001001000000000357356001001000000000000000355005002001000000000000000000000000354353002000000000000000000000000000000000000035c0308000000000000000000000000000002d802900224019400e0,14⟩,
  ⟨[17,17],0x21882ce,0x4001352004001001000000351004001001000000000000350004005001000000000000000000000002002002000000000000000000000000000000000022401dc017c00f80050,15⟩,
  ⟨[18,6],0x20000000000000431470000000000c51ca2cd00000214728c38f492,0x4904901b01b01b02101b01b02102102101b01b02102102102102e00a01001000a01001001001000a01001001001001101134f02601001001001001101101101134e03c01001001001101101101101201234d34c01001001001101101101101201201201200100134b00100100100134a0020010000000000003490020020020010000000000000003483470020020020000000000000000000003463450020020020010000000000000000000000003440020020020020010000000000000000000000000000003433420000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a18000000000000000000000000000000000a0c09e809ac0958000000000000000000000000093408f808a4082c07a8070c00000000000006f406b8066405ec055c04b4040003280250,4⟩,
  ⟨[18,7],0x851c92cd3d1,0x1001002000000000000002001000000000000000002002000000000000000000000002002001000000000000000000000000002002002000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041c03e0038c0320029c0200014c0080,5⟩,
  ⟨[18,8],0x8418828c390,0x100100000000000000200000000000000000200000000000000000000000200200000000000000000000000000200200000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c80398035002f0027801e801400080,6⟩,
  ⟨[18,9],0x418828c390,0x50000000000050000000000000000050050000000000000000000020020000000000000000000000000050020010000000000000000000000000000050020000000000000000000000000000000000000020000000000000000000000000000000000000000000000388034002e0026801d801300070,7⟩,
  ⟨[18,10],0x314724b34f,0x10000000050000000000000050000000000000000000050010000000000000000000000020020000000000000000000000000000020020000000000000000000000000000000000020000000000000000000000000000000000000000000340030402b0024401c001240070,8⟩,
  ⟨[18,11],0x314724b34f,0x50010000050010000000000050010000000000000000040050000000000000000000000020020010000000000000000000000000050020020000000000000000000000000000000000000000000000000000000000000000000000000000340030402b0024401c001240070,9⟩,
  ⟨[18,12],0x210620a30e,0x500100500100000000500100000000000000500100000000000000000000500100000000000000000000000000500200000000000000000000000000000000000000000000000000000000000000000000000002f802c80280022001a801180070,10⟩,
  ⟨[18,13],0xc51c930f,0x100100000500100000000000500100000000000000000500100000000000000000000000400200100000000000000000000000000034100000000000000000000000000000000000000000002a00264021001a401140060,11⟩,
  ⟨[18,14],0x51c930f,0x34000400100000033f00400100000000000000400500100000000000000000000500200200100000000000000000000000033e33d00000000000000000000000000000000000000002540200019401040050,12⟩,
  ⟨[18,15],0x41882ce,0x4001001000004004001000000000004004001000000000000000005002002001000000000000000000000002000000000000000000000000000000000000000022401dc017c00f80050,13⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,16],0x21882ce,0x100133c00400100100000033b00400100100000000000000400500100000000000000000000000033a002000000000000000000000000000000000000022401dc017c00f80050,14⟩,
  ⟨[18,17],0x114728d,0x133900400100100033800400100100000000033700400100000000000000000000000200200000000000000000000000000000000001f401b8016400ec0050,15⟩,
  ⟨[18,18],0x110728d,0x433600400100133533400400100100000033333200400100000000000000000033100200200000000000000000000000000000001e801b8016400ec0050,16⟩,
  ⟨[19,6],0x851c92cd3d1,0x1001001000000000000002001000000000000000002002000000000000000000000002002001000000000000000000000000002002002001000000000000000000000000000000003002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000041c03e0038c0320029c0200014c0080,4⟩,
  ⟨[19,7],0x418828c390,0x10000000000000000020000000000000000000000020010000000000000000000000000020020010000000000000000000000000000000030020000000000000000000000000000000000000000000000000000000000000000000000000000000000388034002e0026801d801300070,5⟩,
  ⟨[19,8],0x418828c390,0x20000000000000000050000000000000000000000020020000000000000000000000000020020010000000000000000000000000003300000020000000000000000000000000000000000000000000000000000000000000000000000000000000000388034002e0026801d801300070,6⟩,
  ⟨[19,9],0x314724b34f,0x50000000000000000000020000000000000000000000000020020000000000000000000000000000050000010000000000000000000000000000000000000000000000000000000000000000000000000000340030402b0024401c001240070,7⟩,
  ⟨[19,10],0x314724b34f,0x100000000500000000000000500000000000000000000500500000000000000000000000200200000000000000000000000000000200200000000000000000000000000000000032f0000000000000000000000000000000000000000000340030402b0024401c001240070,8⟩,
  ⟨[19,11],0x10620a30e,0x100000000000500000000000000000500000000000000000000000200200000000000000000000000000200200000000000000000000000000000000000000000000000000000000000000000000000002b802700210019801080060,9⟩,
  ⟨[19,12],0x10620a30e,0x500100000000400500000000000000400500000000000000000000500100000000000000000000000000500200000000000000000000000000000000200000000000000000000000000000000000000002b802700210019801080060,10⟩,
  ⟨[19,13],0xc51c930f,0x400100000500100000000000400500000000000000000500100000000000000000000000400500100000000000000000000000000032e00200200000000000000000000000000000000000002a00264021001a401140060,11⟩,
  ⟨[19,14],0x51c92ce,0x32d00400100000032c00400500000000000000400400100000000000000000000500200100000000000000000000000032b002000000000000000000000000000000000000023c01e8017c00f80050,12⟩,
  ⟨[19,15],0x418828c,0x32a004001000329004001000000000328004001000000000000000002002001000000000000000000000002000000000000000000000000000000000020001b8015800e00050,13⟩,
  ⟨[19,16],0x114728d,0x132700100100000032600100100000000000000500200100000000000000000000032500000000000000000000000000000000000001f401b8016400ec0050,14⟩,
  ⟨[19,17],0x114728d,0x432400400100100032300400100100000000032200400500100000000000000000000200200000000000000000000000000000000001f401b8016400ec0050,15⟩,
  ⟨[19,18],0xc624c,0x40010013210040010010000003200040050000000000000000000020020000000000000000000000000000000184013c00d00040,16⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,19],0x8620b,0x400131f31e00400100100031d31c001000000000000000002000000000000000000000000000000016c012400c40040,17⟩,
  ⟨[20,5],0x51c92cd3d1,0x100000000000000200100000000000000000200200000000000000000000000200200200000000000000000000000000200200200100000000000000000000000000031b00200200200000000000000000000000000000000000000000000200200000000000000000000000000000000000003d0037c0310028c01f0013c0070,3⟩,
  ⟨[20,6],0x418828c390,0x10000000000000000020000000000000000000000020020000000000000000000000000020020010000000000000000000000000000050020020000000000000000000000000000000000000000000020000000000000000000000000000000000000388034002e0026801d801300070,4⟩,
  ⟨[20,7],0x418828c390,0x200000000000000000200000000000000000000000200200000000000000000000000000200200100000000000000000000000000000200200200000000000000000000000000000000031a0000000000000000000000000000000000000000000000388034002e0026801d801300070,5⟩,
  ⟨[20,8],0x314724b34f,0x20000000000000000000020000000000000000000000000020010000000000000000000000000000020020000000000000000000000000000000003190000000000000000000000000000000000000000000340030402b0024401c001240070,6⟩,
  ⟨[20,9],0x14724b34f,0x500000000000000500000000000000000000200100000000000000000000000500200000000000000000000000000000500200100000000000000000000000000000000200200000000000000000000000000000000000000002f402a0023401b001140060,7⟩,
  ⟨[20,10],0x10620a30e,0x100000000000100000000000000000500000000000000000000000200100000000000000000000000000200200000000000000000000000000000000200200000000000000000000000000000000000002b802700210019801080060,8⟩,
  ⟨[20,11],0x10620a30e,0x100100000000500100000000000000500100000000000000000000200200000000000000000000000000500200100000000000000000000000000000000200200000000000000000000000000000000002b802700210019801080060,9⟩,
  ⟨[20,12],0x10620a30e,0x31800100100031700500100000000031600500100000000000000000500500100000000000000000000031500200100000000000000000000000000031400000200000000000000000000000000000000002b802700210019801080060,10⟩,
  ⟨[20,13],0x51c92cd,0x4001001000000004005001000000000000005005001000000000000000000005002001000000000000000000000000002000000000000000000000000000000000000023001dc017000ec0050,11⟩,
  ⟨[20,14],0x418828c,0x4001001000004004001000000000004005001000000000000000002002001000000000000000000000000000000000000000000000000000000000020001b8015800e00050,12⟩,
  ⟨[20,15],0x114728d,0x100400100100000000400400100000000000000500200200100000000000000000000200200000000000000000000000000000000001f401b8016400ec0050,13⟩,
  ⟨[20,16],0x114728d,0x13130040010010003120040010010000000000040050010000000000000000000000ab00200000000000000000000000000000000001f401b8016400ec0050,14⟩,
  ⟨[20,17],0xa,0x10,15⟩,
  ⟨[20,18],0x9,0x10,16⟩,
  ⟨[20,19],0x9,0x10,17⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,20],0x9,0x20000000000000000000000000010,18⟩,
  ⟨[21,5],0x418828c390,0x10000000000000000020000000000000000000000020020000000000000000000000000020020010000000000000000000000000000020020020000000000000000000000000000000003110020020020000000000000000000000000000000000000388034002e0026801d801300070,3⟩,
  ⟨[21,6],0x418828c390,0x10000000000000000020000000000000000000000020020000000000000000000000000020020010000000000000000000000000000050020020000000000000000000000000000000000000020020020000000000000000000000000000000000000388034002e0026801d801300070,4⟩,
  ⟨[21,7],0x14724b34f,0x200000000000000000000000000200100000000000000000000000000000200200000000000000000000000000000000000000200200000000000000000000000000000000000002f402a0023401b001140060,5⟩,
  ⟨[21,8],0x14724b34f,0x200000000000000000000200000000000000000000000000200200000000000000000000000000031000200100000000000000000000000000000030f00000200000000000000000000000000000000000002f402a0023401b001140060,6⟩,
  ⟨[21,9],0x10620a30e,0x200000000000000000000000200000000000000000000000000000500200000000000000000000000000000000200000000000000000000000000000000000000002b802700210019801080060,7⟩,
  ⟨[21,10],0x10620a30e,0x100000000000500000000000000000500000000000000000000000200200000000000000000000000000200200000000000000000000000000000030e00200000000000000000000000000000000000002b802700210019801080060,8⟩,
  ⟨[21,11],0x51c92cd,0x1000000000000005000000000000000000002000000000000000000000000002001000000000000000000000000000002002000000000000000000000000000000000023001dc017000ec0050,9⟩,
  ⟨[21,12],0x51c92cd,0x5001000000000004005000000000000000005001000000000000000000000005001000000000000000000000000000002002000000000000000000000000000000000023001dc017000ec0050,10⟩,
  ⟨[21,13],0xb,0x10,11⟩,
  ⟨[21,14],0xa,0x10,12⟩,
  ⟨[21,15],0xa,0x10,13⟩,
  ⟨[21,16],0xa,0x10,14⟩,
  ⟨[21,17],0x9,0x10,15⟩,
  ⟨[21,18],0x9,0x10,16⟩,
  ⟨[21,19],0x9,0x10,17⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,20],0x8,0x10,18⟩,
  ⟨[21,21],0x8,0x10,19⟩,
  ⟨[22,5],0x14724b34f,0x200000000000000000000000000200200000000000000000000000000000200200000000000000000000000000000000000200200200000000000000000000000000000000000002f402a0023401b001140060,3⟩,
  ⟨[22,6],0x14724b34f,0x200000000000000000000000000200200000000000000000000000000000500200000000000000000000000000000000000200200200000000000000000000000000000000000002f402a0023401b001140060,4⟩,
  ⟨[22,7],0x14724b34f,0x200000000000000000000200000000000000000000000000200100000000000000000000000000000200200000000000000000000000000000000030d00200200000000000000000000000000000000000002f402a0023401b001140060,5⟩,
  ⟨[22,8],0x10620a30e,0x100000000000000000000000200000000000000000000000000000200100000000000000000000000000000030c00200000000000000000000000000000000000002b802700210019801080060,6⟩,
  ⟨[22,9],0xc,0x10,7⟩,
  ⟨[22,10],0xb,0x10,8⟩,
  ⟨[22,11],0xb,0x10,9⟩,
  ⟨[22,12],0xb,0x10,10⟩,
  ⟨[22,13],0xa,0x10,11⟩,
  ⟨[22,14],0xa,0x10,12⟩,
  ⟨[22,15],0xa,0x10,13⟩,
  ⟨[22,16],0x9,0x10,14⟩,
  ⟨[22,17],0x9,0x10,15⟩,
  ⟨[22,18],0x9,0x20000000000000000000000000010,16⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,19],0x8,0x10,17⟩,
  ⟨[22,20],0x8,0x10,18⟩,
  ⟨[22,21],0x8,0x10,19⟩,
  ⟨[22,22],0x8,0x10,20⟩,
  ⟨[23,5],0xd,0x20000000000000000000000000000000000000010,3⟩,
  ⟨[23,6],0xc,0x10,4⟩,
  ⟨[23,7],0xc,0x10,5⟩,
  ⟨[23,8],0xc,0x10,6⟩,
  ⟨[23,9],0xb,0x10,7⟩,
  ⟨[23,10],0xb,0x10,8⟩,
  ⟨[23,11],0xb,0x10,9⟩,
  ⟨[23,12],0xa,0x10,10⟩,
  ⟨[23,13],0xa,0x10,11⟩,
  ⟨[23,14],0xa,0x10,12⟩,
  ⟨[23,15],0x9,0x10,13⟩,
  ⟨[23,16],0x9,0x10,14⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,17],0x9,0x10,15⟩,
  ⟨[23,18],0x8,0x10,16⟩,
  ⟨[23,19],0x8,0x10,17⟩,
  ⟨[23,20],0x8,0x20000000000000000000000010,18⟩,
  ⟨[23,21],0x8,0x10,19⟩,
  ⟨[23,22],0x7,0x10,20⟩,
  ⟨[23,23],0x7,0x10,21⟩,
  ⟨[24,4],0xd,0x20000000000000000000000000000000000000010,2⟩,
  ⟨[24,5],0xc,0x10,3⟩,
  ⟨[24,6],0xc,0x10,4⟩,
  ⟨[24,7],0xc,0x10,5⟩,
  ⟨[24,8],0xb,0x10,6⟩,
  ⟨[24,9],0xb,0x10,7⟩,
  ⟨[24,10],0xb,0x10,8⟩,
  ⟨[24,11],0xa,0x10,9⟩,
  ⟨[24,12],0xa,0x10,10⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,13],0xa,0x10,11⟩,
  ⟨[24,14],0x9,0x10,12⟩,
  ⟨[24,15],0x9,0x10,13⟩,
  ⟨[24,16],0x9,0x10,14⟩,
  ⟨[24,17],0x8,0x10,15⟩,
  ⟨[24,18],0x8,0x10,16⟩,
  ⟨[24,19],0x8,0x10,17⟩,
  ⟨[24,20],0x8,0x20000000000000000000000010,18⟩,
  ⟨[24,21],0x7,0x10,19⟩,
  ⟨[24,22],0x7,0x10,20⟩,
  ⟨[24,23],0x7,0x10,21⟩,
  ⟨[24,24],0x7,0x10,22⟩,
  ⟨[25,4],0xc,0x10,2⟩,
  ⟨[25,5],0xc,0x10,3⟩,
  ⟨[25,6],0xc,0x10,4⟩,
  ⟨[25,7],0xb,0x10,5⟩]
def gateData13 : Array RowGate := #[
  ⟨[25,8],0xb,0x10,6⟩,
  ⟨[25,9],0xb,0x10,7⟩,
  ⟨[25,10],0xa,0x10,8⟩,
  ⟨[25,11],0xa,0x10,9⟩,
  ⟨[25,12],0xa,0x10,10⟩,
  ⟨[25,13],0x9,0x10,11⟩,
  ⟨[25,14],0x9,0x10,12⟩,
  ⟨[25,15],0x9,0x10,13⟩,
  ⟨[25,16],0x8,0x10,14⟩,
  ⟨[25,17],0x8,0x10,15⟩,
  ⟨[25,18],0x8,0x10,16⟩,
  ⟨[25,19],0x8,0x10,17⟩,
  ⟨[25,20],0x7,0x10,18⟩,
  ⟨[25,21],0x7,0x10,19⟩,
  ⟨[26,4],0xc,0x10,2⟩,
  ⟨[26,5],0xc,0x10,3⟩]
def gateData14 : Array RowGate := #[
  ⟨[26,6],0xb,0x10,4⟩,
  ⟨[26,7],0xb,0x10,5⟩,
  ⟨[26,8],0xb,0x10,6⟩,
  ⟨[26,9],0xa,0x10,7⟩,
  ⟨[26,10],0xa,0x10,8⟩,
  ⟨[26,11],0xa,0x10,9⟩,
  ⟨[26,12],0x9,0x10,10⟩,
  ⟨[26,13],0x9,0x10,11⟩,
  ⟨[26,14],0x9,0x10,12⟩,
  ⟨[26,15],0x8,0x10,13⟩,
  ⟨[26,16],0x8,0x10,14⟩,
  ⟨[26,17],0x8,0x10,15⟩,
  ⟨[26,18],0x8,0x20000000000000000000000010,16⟩,
  ⟨[27,4],0xc,0x10,2⟩,
  ⟨[27,5],0xb,0x10,3⟩,
  ⟨[27,6],0xb,0x10,4⟩]
def gateData15 : Array RowGate := #[
  ⟨[27,7],0xb,0x10,5⟩,
  ⟨[27,8],0xa,0x10,6⟩,
  ⟨[27,9],0xa,0x10,7⟩,
  ⟨[27,10],0xa,0x10,8⟩,
  ⟨[27,11],0x9,0x10,9⟩,
  ⟨[27,12],0x9,0x10,10⟩,
  ⟨[27,13],0x9,0x10,11⟩,
  ⟨[27,14],0x8,0x10,12⟩,
  ⟨[27,15],0x8,0x10,13⟩,
  ⟨[28,4],0xb,0x10,2⟩,
  ⟨[28,5],0xb,0x10,3⟩,
  ⟨[28,6],0xb,0x10,4⟩,
  ⟨[28,7],0xa,0x10,5⟩,
  ⟨[28,8],0xa,0x10,6⟩,
  ⟨[28,9],0xa,0x10,7⟩,
  ⟨[28,10],0x9,0x10,8⟩]
def gateData16 : Array RowGate := #[
  ⟨[28,11],0x9,0x10,9⟩,
  ⟨[28,12],0x9,0x10,10⟩,
  ⟨[29,4],0xb,0x10,2⟩,
  ⟨[29,5],0xb,0x10,3⟩,
  ⟨[29,6],0xa,0x10,4⟩,
  ⟨[29,7],0xa,0x10,5⟩,
  ⟨[29,8],0xa,0x10,6⟩,
  ⟨[29,9],0x9,0x10,7⟩,
  ⟨[30,4],0xb,0x10,2⟩,
  ⟨[30,5],0xa,0x10,3⟩,
  ⟨[30,6],0xa,0x10,4⟩,
  ⟨[10,10,10],0x210600000000000210724c00000000214724c391,0x30b02d30a02d02500b01e01e00b00b00b00b30902d02d02d03103130802d04503100f00f00f02d02703103100f00f00f00f00f30701e01e00f00f00f00f00f00f00f00b00b00400100400400500100100400100100100100100100400100100100000000000000000400100100000000000000000000000000000500100000000000000000000000000000000000008700000000000000000000000000000000000000000000000006d806a8066000000000000000000000000000000648061805c4055804c80000000000000000000004b00474042003b40324027c01b0,31⟩,
  ⟨[11,10,10],0x10c500000000000110620b00000000110724b390,0xd430602001f01900700700700702d02d02d02d02502d02d02502500b00b02903101e00b00b00b00b00b01e01e00f00f00b00b00b00b00b00b00b0010040050010013050040010010010010013040040010010010000000000000040050010010000000000000000000003030010000000000000000000000000000000000000000000000000000000000000000000000000000000000000660063c0600000000000000000000000000000005f405c4057c051c049800000000000000000000048c045c0408039c0318027001b0,31⟩,
  ⟨[11,11,9],0x10c50000000000010c620a00000000210624c390,0xd402002200700b00700700700702d02d02d02502d02902502500b00b02903100f00b00b00b00b00b00f00f00f00b00b00b00b00b00b00b0040010040010010010040010010010010010040040010010010000000000003020040010010000000000000000000000003010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000654063005f4000000000000000000000000000005e805c4057c051c04a400000000000000000000048c045c041403a80318027001b0,32⟩,
  ⟨[11,11,10],0x840000000000000c520a0000000010c620b34f,0x30002000b00700700702d02d02d02d02d02902500b02d02903100f00b00b00b00b01e01e00f00f00b00b00b00b00b00b0040040040012ff0040010010010010040040010010010010000002fe00400100100100000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000005b40584000000000000000000000000000000000560052404c4044c000000000000000000000440041c03d4037402f0025401a0,33⟩,
  ⟨[11,11,11],0x440000000000000841c90000000000c520a34f,0x2fd2fc00b0070072fb02d2fa02d02d02502d02903100f00b00b00b01e01e00f00f00b00b00b00b00b2f90040040040040040010012f80040040040010010010000040050010010010000000000000002f70010000000000000000000000000000000002f60000000000000000000000000000000000000000000560053000000000000000000000000000000000051804e804940428000000000000000000000000040403c8036802f0025401a0,34⟩]
def gateData17 : Array RowGate := #[
  ⟨[12,10,10],0x840000000000000c520b0000000010c620b350,0xd301d00700600600602002002002002501f00b00702002201900b00b0070070072f501901900b00b00b0070070070070072f40040010012f30040050010010012f20010010010000000000002f10050010010000000000000000000000050010000000000000000000000000000000000d20d100000000000000000000000000000000000000000005cc059c000000000000000000000000000000000578053c04dc045800000000000000000000044c042803e0038002fc026001a0,31⟩,
  ⟨[12,11,9],0x8500000000000008520a00000000210620b390,0x1d02a2f000700600600602002002002501f00b0072ef02202500b00b0070070072ee01900b00b00b0070070070070072ed0042ec0040010012eb0040010010010010040010010010000000000002ea0010010000000000000000000000002e92e80010000000000000000000000000000000002e700000000000000000000000000000000000000000000005e405a8000000000000000000000000000000000590055404f4047c000000000000000000000464043403ec038c0308026001a0,32⟩,
  ⟨[12,11,10],0x440000000000000841ca0000000010c520a34f,0xd00cf00700600602002002002001f00b02002202500b00b0070072e601901900b00b00b0070070070070040040040040040040050010010040040010010010010000000040010010010000000000000000002e50050010000000000000000000000000000002e400000000000000000000000000000000000000000005780548000000000000000000000000000000000530050004ac0434000000000000000000000428040403c8036802f0025401a0,33⟩,
  ⟨[12,11,11],0x30000000000000431890000000000851ca30f,0xce0070060cd2e302002002002200b00b00b0070cc01901900b00b00b0070070070040040040040040040010040040040040010010010040040010010010000000000000000040050010000000000000000000000000000cb00200000000000000000000000000000000000000004d80000000000000000000000000000000004cc04a8046003f400000000000000000000000003dc03a0034c02d402440190,34⟩,
  ⟨[12,12,8],0x850000000000010c520a00000000110620b350,0xd301d2e200700600600602002002001f02002501f00b0072e102202500b00b0070070072e000b00b00b00b0070070070070072df2de0040010012dd0040010010010012dc0010010010000000000002db0010010000000000000000000000002da0010000000000000000000000000000000000d20d100000000000000000000000000000000000000000005e405a80000000000000000000000000000059c0578053c04dc0464000000000000000000000458042803e0038002fc026001a0,35⟩,
  ⟨[12,12,9],0x440000000000000841c90000000010c620a350,0xd00cf00700600602002002002001f00b2d902200b00b00b0070072d801900b00b00b0070070070070040040040040040040040050010010040040010010010010000000040010010000000000000000000002d70010010000000000000000000000000000002d60020000000000000000000000000000000000000000000584055400000000000000000000000000000000053c050c04b8044c000000000000000000000440041c03d4037402fc026001a0,36⟩,
  ⟨[12,12,10],0x30000000000000441c90000000000851ca30f,0xce0070060cd2d52d40200202d302002202500b00b0070cc01901900b00b00b0070070070040040040040040040010040040040040010010012d20040010010010000000000000000040010010000000000000000000000000000cb00200000000000000000000000000000000000000004f00000000000000000000000000000000004e404b4046003f400000000000000000000000003dc03a0034c02d402440190,37⟩,
  ⟨[12,12,11],0x20000000000000021480000000000841c930e,0x70072d102002002500b00b00b2d001900b00b00b00b0070070040040040040040042cf0040040040040010010040040010010010000000000002ce0040050010000000000000000000000002cd0020000000000000000000000000000000000000484000000000000000000000000000000000000046c043003d000000000000000000000000003b80388033402c802380190,38⟩,
  ⟨[12,12,12],0x11070000000000431882cd,0x2cc2cb02900b00b2ca01900b00b00b00b0072c92c80040042c70040040040040012c60040040010010000000002c5004005001000000000000000000000002002000000000000000000000000000000000036c033c02e800000000000000000000000002dc02b802700210018c00f0,39⟩,
  ⟨[13,10,10],0x440000000000000851ca0000000000c520a34f,0xc90ca00600800801d01d2c401d01f01f00701d01901f0070070070072c30140140070070070070070060060040010010040050010010012c20040010010010000000000040050010010010000000000000002c10010000010000000000000000000000000000680000000000000000000000000000000000000000000578054800000000000000000000000000000000053004f404a00428000000000000000000000000040403c8036802f0025401a0,31⟩,
  ⟨[13,11,9],0x440000000000000841c90000000010c520b34f,0x300ca0060080082c001d02201f01f0072bf0190070070070070072be0140070070070070070060060040040010010040010010010010040040010010010000000002bd0040050010010000000000000000002bc00100000000000000000000000000000000000000000000000000000000000000000000000000000005780548000000000000000000000000000000000530050004ac0440000000000000000000000434041003d4037402f0025401a0,32⟩,
  ⟨[13,11,10],0x30000000000000441890000000000851ca30f,0x600600801d0c801d01f01f0220190070070070072bb0140140070070070070070060040042ba0040050010010040040010010010000002b90040050010010000000000000002b800100000100000000000000000000000008800000000000000000000000000000000000000000004e40000000000000000000000000000000004d804a8046003f400000000000000000000000003dc03a0034c02d402440190,33⟩,
  ⟨[13,11,11],0x20000000000000031880000000000841c92ce,0x60062b702002002002201f0070070070190190070070070070070072b60040040040040012b50040040040010010010040050050010010000000000000040010000010000000000000000000000770000000000000000000000000000000000000000490000000000000000000000000000000000000046c042403c400000000000000000000000003ac037c032802bc02380190,34⟩,
  ⟨[13,12,8],0x440000000000000851c90000000010c520a34f,0xc900600600800801d01f2b401d01f01f0072b301900700700700700700b0070070070070070070060062b20040010010040010010010012b10040010010010000000000040010010010000000000000000002b00010000000000000000000000000000000000680000000000000000000000000000000000000000000578054800000000000000000000000000000000053004f404a00434000000000000000000000428040403c8036802f0025401a0,35⟩,
  ⟨[13,12,9],0x30000000000000441880000000000c520a30f,0x600600801d0c801d01f01f02201f0070070070072af0070070070070070070060c70040040040040050010012ae0040040010010010000002ad00400500100100000000000000000100100000000000000000000000000000007b00000000000000000000000000000000000000000004f00000000000000000000000000000000004e404b4046c040c00000000000000000000000003e803ac034c02d402440190,36⟩,
  ⟨[13,12,10],0x20000000000000031880000000000441c92ce,0x60062ac0200200200220190070070070190190070070070070070070040040040040012ab0040040040010010012aa00500500100100000000000000100100000100000000000000000000007700000000000000000000000000000000000000004840000000000000000000000000000000000000460041803b800000000000000000000000003ac037c032802bc02380190,37⟩]
def gateData18 : Array RowGate := #[
  ⟨[13,12,11],0x10000000000000021470000000000441892ce,0x62a902002002201f00700701900b0070070070070070042a80040040042a70040040040010012a60040050050010000000000002a50050010000010000000000000000002a42a30000000000000000000000000000000000000454000000000000000000000000000000000000043c040003ac00000000000000000000000003a00370032802bc02380190,38⟩,
  ⟨[13,12,12],0x10600000000000214728d,0x2a202001f00701900b00700700700700400400400400400400100400400500100100000000400500100000000000000000000000200200000000000000000000000000000000002e4029c00000000000000000000000000000284024801f4017c00e0,39⟩,
  ⟨[13,13,8],0x30000000000000841890000000000c51ca30f,0x60060082a101d2a001d01f01f02201f00700700700729f00b0070070070070070070060c700400129e00400100100100400400100100100000029d00400100100100000000000000000100000000000000000000000000000000008800000000000000000000000000000000000000000004fc0000000000000000000000000000000004e404b4046c040000000000000000000000000003dc03a0034c02d402440190,40⟩,
  ⟨[13,13,9],0x20000000000000431480000000000851c92ce,0x600602002002001f02201f00700700701900b00700700700700700700400429c00400400500129b004004001001001000001005001001000000000000000001000000000000000000000000000000068000000000000000000000000000000000000000049c000000000000000000000000000000000490046c043003d000000000000000000000000003b8037c032802bc02380190,41⟩,
  ⟨[13,13,10],0x10000000000000031470000000000431892ce,0x629a29902002002201f00700701900b0070070070070072980040040042970040040040010012960040050050010010000000002950010010000000000000000000000002940000000000000000000000000000000000000000454000000000000000000000000000000000000043003f403a000000000000000000000000003940370032802bc02380190,42⟩,
  ⟨[13,13,11],0x110700000000004314728d,0x29302002200700729200b00b0070070070070040040040040040040040040040040050010010000000000040010000000000000000000000000020000000000000000000000000000000000000348031802c400000000000000000000000002b8029402580204018c00f0,43⟩,
  ⟨[13,13,12],0xc600000000000214728c,0x29102001f29000b00b00700700700400428f00400400400428e00400400500100000028d00400100000000000000000000000200000000000000000000000000000000002d8029000000000000000000000000000000278023c01e8017000e0,44⟩,
  ⟨[13,13,13],0x8500000000000010624c,0x28c02028b00b00b00700728a2890040042880040040050010002870040050010000000000000000020020000000000000000000000000000000290025400000000000000000000000000000000022401dc017000e0,45⟩,
  ⟨[14,10,10],0x30000000000000841c90000000000851ca30f,0x800800901d01d01d01d02a02a01d02401400600600600601401400700600600600600600600400428600400400100128500100500100000000028400500100100100000000000000000500200100000000000000000000000000028306100000000000000000000000000000000000000004fc0000000000000000000000000000000004e404b4046003f400000000000000000000000003dc03a0034c02d402440190,31⟩,
  ⟨[14,11,9],0x30000000000000441890000000000c51ca30e,0x800800901d01d02402a00602400700600600600628201400700600600600600600628100400428000400400100100400100100100000000027f00500100100000000000000000027e00100000000000000000000000000000000000000000000000000000000000000000000000004e40000000000000000000000000000000004d804a8046003f400000000000000000000000003d00394034002c802380190,32⟩,
  ⟨[14,11,10],0x20000000000000431880000000000841c92ce,0x800801d01d01d02a01d0240070060060060140140070060060060060060040040040040040010040040010050010000000040050010010000000000000000050010010000000000000000000000000c5002000000000000000000000000000000000000049c000000000000000000000000000000000490046c042403c400000000000000000000000003ac037c032802bc02380190,33⟩,
  ⟨[14,11,11],0x10000000000000021480000000000441882ce,0x827d01d01d01f0070060060c601400700700600600600600400400400400400400400400400100100400500100100000000000000400500100100000000000000000000007b0020020000000000000000000000000000000000454000000000000000000000000000000000000043c040003a000000000000000000000000003940364031c02bc02380190,34⟩,
  ⟨[14,12,8],0x30000000000000841890000000000c51ca30e,0x800800901d01d01d01d02a02a02400700600600600627c00700700600600600600600627b00400127a00400100100127900100100100000000027800100100100000000000000000027700100000000000000000000000000000006100000000000000000000000000000000000000004f00000000000000000000000000000000004d804a8046003f400000000000000000000000003d00394034002c802380190,35⟩,
  ⟨[14,12,9],0x20000000000000431480000000000851c92ce,0x800801d01d01d02a01f007006006006276007007006006006006006004004004004004004001004004001005001000000004005001001000000000000000004001000000000000000000000000000002000000000000000000000000000000000000000049c000000000000000000000000000000000490046c043003d000000000000000000000000003b8037c032802bc02380190,36⟩,
  ⟨[14,12,10],0x10000000000000031480000000000441882ce,0x827527401d01d0240070060060c601400700700600600600600400400400400400400400400400100100400500100100000000000000400500100100000000000000000000007b0020000000000000000000000000000000000000460000000000000000000000000000000000000043c040003a000000000000000000000000003940364031c02bc02380190,37⟩,
  ⟨[14,12,11],0x110700000000004314728d,0x27301d01f0070062720140070070060060060040040040040040040040040010040050010000000000000040050010010000000000000000000610020020000000000000000000000000000000348031802c400000000000000000000000002b8029402580204018c00f0,38⟩]
def gateData19 : Array RowGate := #[
  ⟨[14,12,12],0xc600000000000214728d,0x27101f00727000700700700600626f00426e00400400400426d00400400100100000026c00400500100000000000000000008700200200200000000000000000000000000002e4029c00000000000000000000000000000284024801f4017c00e0,39⟩,
  ⟨[14,13,8],0x20000000000000431880000000000841c92ce,0x800801d01d01d02a01d01f0070060060060140070070060060060060060040040040040010010040040010010010000000040010010010000000000000000050010000000000000000000000000000c5000000000000000000000000000000000000000049c000000000000000000000000000000000490046c042403c400000000000000000000000003ac037c032802bc02380190,40⟩,
  ⟨[14,13,9],0x10000000000000011470000000000841882ce,0x801d26b01f0070060060140070070060060060060040040040040040040040040010050010000040010010000000000000000040010010000000000000000000000000610020000000000000000000000000000000000000448000000000000000000000000000000000000043c040003ac00000000000000000000000003940364031c02bc02380190,41⟩,
  ⟨[14,13,10],0x110700000000004314728d,0x26a01d01f0070062690140070070060060062680040040040040040040040010040050010010000000000040050010000000000000000000000000020000000000000000000000000000000000348031802c400000000000000000000000002b8029402580204018c00f0,42⟩,
  ⟨[14,13,11],0x10600000000000214728d,0x26701d00700726600700700700600600400400400400400400400400400100100000000026500400100100000000000000000026400000200000000000000000000000000000002e4029c00000000000000000000000000000284024801f4017c00e0,43⟩,
  ⟨[14,13,12],0x210624c,0x26300426200400400426100400400100000026000400100000000000000000007b00000200000000000000000000000000001c40194014c00e00050,44⟩,
  ⟨[14,13,13],0x10620b,0x25f25e25d00425c25b0040050010000c4004002001000000000000002000002000000000000000000000000016c012400c40040,45⟩,
  ⟨[14,14,7],0x20000000000000431880000000000851ca2ce,0x800801d01d01d02a01d01f00700600600600700700700600600600600600400400400400400100100400400100100100000000400400100100100000000000000000100000000000000000000000000000000200000000000000000000000000000000000000004b40000000000000000000000000000000004a80484043c03dc00000000000000000000000003c40388033402bc02380190,46⟩,
  ⟨[14,14,8],0x10000000000000021480000000000841882ce,0x801d01d01d00700700600625a00700700700600600600600400400400400400100400400100100100000100100100000000000000000400100000000000000000000000000006100200000000000000000000000000000000000004600000000000000000000000000000000000000448040c03ac00000000000000000000000003940364031c02bc02380190,47⟩,
  ⟨[14,14,9],0x10600000000004314828d,0x259007007006007007007006006006004004004004004004001001001258004001001000000000000004001000000000000000000000000000000000000000000000000000000000000000030802c000000000000000000000000002b40290025401f4017c00e0,48⟩,
  ⟨[14,14,10],0x10600000000000214728d,0x25701d00700701400700700700600600400400400400400400400400400100100000000025600500100100000000000000000008700000000000000000000000000000000000002e4029c00000000000000000000000000000284024801f4017c00e0,49⟩,
  ⟨[14,14,11],0xc500000000000210728c,0x25502200701400700700700625400425300400400425200400400100100000025100400500100000000000000000006100000200000000000000000000000000002c002840000000000000000000000000000026c023c01e8017000e0,50⟩,
  ⟨[14,14,12],0x10620b,0x25024f00400424e24d0040050010000c4004001000000000000000002000002000000000000000000000000016c012400c40040,51⟩,
  ⟨[14,14,13],0xc520b,0x24c24b24a2492480040050012472460050010000000000000020020000020000000000000000000000160012400c40040,52⟩,
  ⟨[14,14,14],0x300000000000004520a,0x1900700724524424324200400424100400500200100000000000200200000000000000000000000001f00000000000000000000000000000000001e401a8014800d0,53⟩,
  ⟨[15,10,10],0x20000000000000031890000000000841882ce,0x900a03003002f03002b00600600800824001701700600600800800800800400400400400100100400400100100000000500100100000000000000000500100000000000000000000000000008500000000000000000000000000000000000000004840000000000000000000000000000000000000460041803ac00000000000000000000000003940364031c02bc02380190,31⟩]
def gateData20 : Array RowGate := #[
  ⟨[15,11,9],0x20000000000000031880000000000841ca30e,0x900a03002b00623f02a00600600800823e00600600600800800800800400400400400100100400400100100100000023d00400500100100000000000000023c00100000000000000000000000000000000000000000000000000000000000000000000000004a80000000000000000000000000000000000000484043c03dc00000000000000000000000003c40394034002c802380190,32⟩,
  ⟨[15,11,10],0x21480000000000041882ce,0x3003003002a00600600823b01700600600600800800823a0040040010040040050010010000040050010010000000000002390010010000000000000000000000000822380000000000000000000000000000000000000390035402f4000000000000000000000000000002c4027c021c019800f0,33⟩,
  ⟨[15,11,11],0x314724c,0xc300400423700400400100100500500100000000000000100100000000000000000000000200000000000000000000000000000000001dc01a0014c00e00050,34⟩,
  ⟨[15,12,8],0x20000000000000031480000000000841882ce,0x900a03003002f02a006006008008236006006006008008008008004001004001001001004001001001000000001001001000000000000000001000000000000000000000000000000085000000000000000000000000000000000000000046c0000000000000000000000000000000000000448040c03ac00000000000000000000000003940364031c02bc02380190,35⟩,
  ⟨[15,12,9],0x11470000000000041882ce,0x3023502a0060060082340060060060080080080040040040010040040050010010000040050010000000000000002330010000000000000000000000000000af0000000000000000000000000000000000000000384034802f4000000000000000000000000000002c4027c021c019800f0,36⟩,
  ⟨[15,12,10],0x314724c,0xc300400423200400400100100500500100100000000000100100000000000000000000000000000000000000000000000000000000001dc01a0014c00e00050,37⟩,
  ⟨[15,12,11],0x314724b,0x23123000422f22e00400400100400500500000000000000500100100000000000000000000200000000000000000000000000000001d00194014000d40050,38⟩,
  ⟨[15,12,12],0x10624c,0x40040040040040040050010000000040050010000000000000000000020020020000000000000000000000000000184013c00d00040,39⟩,
  ⟨[15,13,8],0x21480000000000841882ce,0x3003003000600600600822d01700600600600800800822c00422b00400100100400400100100100000100100100000000000000022a00100000000000000000000000000008200000000000000000000000000000000000000003a8036c030c00000000000000000000000002f402c4027c021c019800f0,40⟩,
  ⟨[15,13,9],0x418828c,0xc2004004004229004004005001001228001001000000000000000001001000000000000000000000000000000000000000000000000000000000000020001b8015800e00050,41⟩,
  ⟨[15,13,10],0x14724c,0x2272260040040010040050050010000000000050010000000000000000000000860000000000000000000000000000000000190013c00d00040,42⟩,
  ⟨[15,13,11],0x210624c,0x400400400400400400400100100000000000400100100000000000000000000200200000000000000000000000000000001c40194014c00e00050,43⟩,
  ⟨[15,13,12],0x10620b,0x225004004004224004004001000000004001000000000000000000002002000000000000000000000000000016c012400c40040,44⟩,
  ⟨[15,13,13],0x430000000000000c620b,0x22300600600622222100422021f0040040050000c10040050010000000000000020020020000000000000000000000000254023000000000000000000000000000000000020c01c4016400e0,45⟩,
  ⟨[15,14,7],0x21480000000000841882ce,0x3003003002a00600600821e00600600600600800800800400400400400100100400400100100100000100100100000000000000000100000000000000000000000000000008500000000000000000000000000000000000000003a8036c030c00000000000000000000000002f402c4027c021c019800f0,46⟩,
  ⟨[15,14,8],0x418828c,0xc200400400121d004004001001001001001001000000000000000001000000000000000000000000000000000000000000000000000000000000000020001b8015800e00050,47⟩]
def gateData21 : Array RowGate := #[
  ⟨[15,14,9],0x314724b,0xc000400421c00400400100121b00100100000000000000100000000000000000000000000000000000000000000000000000000001d00194014000d40050,48⟩,
  ⟨[15,14,10],0x210624c,0x400400400400400400400100100000000000500100100000000000000000000200000000000000000000000000000000001c40194014c00e00050,49⟩,
  ⟨[15,14,11],0x210620b,0x21a0040bf00400400400400400100100000000500100000000000000000000200200000000000000000000000000001ac017c013400d40050,50⟩,
  ⟨[15,14,12],0xc520b,0x2190040042180040040010000c10040010000000000000000020020020000000000000000000000000160012400c40040,51⟩,
  ⟨[15,14,13],0x451ca,0x2172162150040040012140040010000000000000020020020000000000000000000000148010c00b80040,52⟩,
  ⟨[15,14,14],0x451ca,0xbe21321221121000420f0040020010000000000020020020000000000000000000000148010c00b80040,53⟩,
  ⟨[15,15,7],0x418828c,0x20e00400400120d004004001001001004001001000000000000000001000000000000000000000000000000000000000000000000000000000000000020001b8015800e00050,54⟩,
  ⟨[15,15,8],0x314724b,0xc000400420c00400400100100400100100000000000000100000000000000000000000000000000000000000000000000000000001d00194014000d40050,55⟩,
  ⟨[15,15,9],0x210624c,0x400400400400400100400100100000000000400100000000000000000000000200000000000000000000000000000000001c40194014c00e00050,56⟩,
  ⟨[15,15,10],0x10620b,0xbf004004004004004005001000000005001000000000000000000002000000000000000000000000000000016c012400c40040,57⟩,
  ⟨[15,15,11],0x10620b,0x20b20a004004209004004001001000004005001000000000000000002002000000000000000000000000000016c012400c40040,58⟩,
  ⟨[15,15,12],0xc51ca,0x2082070042062050040010010040050010000000000000020020000000000000000000000000148010c00b80040,59⟩,
  ⟨[15,15,13],0x451ca,0xbe2042032020040012010040020000000000000020020020000000000000000000000148010c00b80040,60⟩,
  ⟨[15,15,14],0x441ca,0x782001ff1fe1fd1fc1fb0050020000000001fa002002000000000000000000000013c010c00b80040,61⟩,
  ⟨[15,15,15],0x418a,0x1f91f81f71f61f500400500100000000200200200200000000000000000000f000a80030,62⟩,
  ⟨[16,10,10],0x418828d,0x1f40040040011f30040010010000000050010010000000000000000020010000000000000000000000001f2002000000000000000000000000000000000020c01c4016400ec0050,31⟩]
def gateData22 : Array RowGate := #[
  ⟨[16,11,9],0x8418828c,0x1f10041f00040040010040010010010000000050010010000000000000000050010000000000000000000000000000000000000000000000000000000000000240021001c8016800f00060,32⟩,
  ⟨[16,11,10],0x314724c,0x400400400400400500100000500100100000000000000200100000000000000000000000200000000000000000000000000000000001dc01a0014c00e00050,33⟩,
  ⟨[16,11,11],0x314724b,0xbd0040041ef00400400400100400500100000000000000500200100000000000000000000200000000000000000000000000000001d00194014000d40050,34⟩,
  ⟨[16,12,8],0x8418828c,0x1ee0041ed0040010011ec0010010010000000010010010000000000000000010000000000000000000000000000000000000000000000000000000000000000240021001c8016800f00060,35⟩,
  ⟨[16,12,9],0x418828c,0x4004004004004004004005001000004005001000000000000000004005001000000000000000000000002000000000000000000000000000000000020001b8015800e00050,36⟩,
  ⟨[16,12,10],0x314724b,0xbd0040041eb00400400400100400500100100000000000500200100000000000000000000200000000000000000000000000000001d00194014000d40050,37⟩,
  ⟨[16,12,11],0x10624c,0x1ea0040040040040050010000000000040050020000000000000000000bc0020020000000000000000000000000000184013c00d00040,38⟩,
  ⟨[16,12,12],0x10620b,0x1e91e80040041e7004004001000000004005001000000000000000002002002000000000000000000000000016c012400c40040,39⟩,
  ⟨[16,13,8],0x314724c,0x400400100400100100100000100100000000000000000100000000000000000000000000200000000000000000000000000000000001dc01a0014c00e00050,40⟩,
  ⟨[16,13,9],0x314724b,0x400400400400400400100100400100100000000000000500100000000000000000000000000000000000000000000000000000001d00194014000d40050,41⟩,
  ⟨[16,13,10],0x10624c,0x1e60040040040040050010000000000040050010000000000000000000bb0000000000000000000000000000000000184013c00d00040,42⟩,
  ⟨[16,13,11],0x10620b,0x1e51e41e3004004004001001000000004005000000000000000000002000000000000000000000000000000016c012400c40040,43⟩,
  ⟨[16,13,12],0x451ca,0xba1e20040010010000040010000000000000000020000000000000000000000000000148010c00b80040,44⟩,
  ⟨[16,13,13],0xc51ca,0x1e11e007a1df1de0040050011dd0050020000000000000020020000000000000000000000000148010c00b80040,45⟩,
  ⟨[16,14,7],0x418828c,0x4004004001004004001001001000004001001000000000000000001000000000000000000000000000000000000000000000000000000000000000020001b8015800e00050,46⟩,
  ⟨[16,14,8],0x314724b,0x400400400400400100100100400100100000000000000100100000000000000000000000000000000000000000000000000000001d00194014000d40050,47⟩]
def gateData23 : Array RowGate := #[
  ⟨[16,14,9],0x10624c,0x40040010010040010010000000000040010000000000000000000000000000000000000000000000000000000000184013c00d00040,48⟩,
  ⟨[16,14,10],0x10620b,0x1dc1db004004004004001001000000005002000000000000000000000000000000000000000000000000000016c012400c40040,49⟩,
  ⟨[16,14,11],0x451ca,0xba0040050010010000020010000000000000000020000000000000000000000000000148010c00b80040,50⟩,
  ⟨[16,14,12],0xc51ca,0x1da1d907a1d81d70040010011d60050010000000000000020020000000000000000000000000148010c00b80040,51⟩,
  ⟨[16,14,13],0x451ca,0x841d51d40040040011d30040050010000000000020020020000000000000000000000148010c00b80040,52⟩,
  ⟨[16,14,14],0x441ca,0xb61d21d11d00041cf004005002001000000002002002000000000000000000000013c010c00b80040,53⟩,
  ⟨[16,15,7],0x314724b,0x400400400400400100100100400100100000000000000100000000000000000000000000000000000000000000000000000000001d00194014000d40050,54⟩,
  ⟨[16,15,8],0x10624c,0x40040010010040010010000000000040010000000000000000000000000000000000000000000000000000000000184013c00d00040,55⟩,
  ⟨[16,15,9],0x10620b,0x1ce004004001004004001001000000004001000000000000000000000000000000000000000000000000000016c012400c40040,56⟩,
  ⟨[16,15,10],0x451ca,0x40040050010010000020010000000000000000000000000000000000000000000000148010c00b80040,57⟩,
  ⟨[16,15,11],0xc51ca,0x1cd1cc07a1cb0040050010000050020000000000000000020000000000000000000000000000148010c00b80040,58⟩,
  ⟨[16,15,12],0x451ca,0x41ca1c90040040010040050020000000000000020020000000000000000000000000148010c00b80040,59⟩,
  ⟨[16,15,13],0x441ca,0x841c80b90040040b8004005000000000000002002002000000000000000000000013c010c00b80040,60⟩,
  ⟨[16,15,14],0x3189,0x1c71c61c51c400400500000000000200200000000000000000000000e4009c0030,61⟩,
  ⟨[16,15,15],0x3189,0x1c31c21c11c01bf00400100000000200200200000000000000000000e4009c0030,62⟩,
  ⟨[16,16,6],0x314724b,0x40040040040040010010011be00400100100000000000100000000000000000000000000000000000000000000000000000000001d00194014000d40050,63⟩]
def gateData24 : Array RowGate := #[
  ⟨[16,16,7],0x314724b,0x1bd0040041bc0040040010011bb00400100100000000000400100000000000000000000000000000000000000000000000000000001d00194014000d40050,64⟩,
  ⟨[16,16,8],0x10620b,0x1ba004004001004004001001000000004001000000000000000000000000000000000000000000000000000016c012400c40040,65⟩,
  ⟨[16,16,9],0x451ca,0x40040050010010000040010000000000000000000000000000000000000000000000148010c00b80040,66⟩,
  ⟨[16,16,10],0xc51ca,0x1b91b807a1b70040050010000050020000000000000001b60000000000000000000000000000148010c00b80040,67⟩,
  ⟨[16,16,11],0x451ca,0x41b50040040050010040050000000000000000020020000000000000000000000000148010c00b80040,68⟩,
  ⟨[16,16,12],0x441ca,0x841b40b90040040b8004001000000000000002002002000000000000000000000013c010c00b80040,69⟩,
  ⟨[16,16,13],0x441ca,0x1b31b21b11b00041af1ae0040010000000000b7002002000000000000000000000013c010c00b80040,70⟩,
  ⟨[16,16,14],0x3189,0x1ad1ac0b61ab0040050010000001aa00200200000000000000000000e4009c0030,71⟩,
  ⟨[16,16,15],0x2148,0x1a91a81a707900400100000200200000000000000000000cc00900030,72⟩,
  ⟨[16,16,16],0x148,0x1a61a51a40050001a300200200000000000000000800020,73⟩,
  ⟨[17,10,10],0x418828c,0x1a20040040011a1004001001001000004005002001000000000000005001000000000000000000000000002000000000000000000000000000000000020001b8015800e00050,31⟩,
  ⟨[17,11,9],0x418828c,0x1a0004004001004005001001001000004005001000000000000000004001000000000000000000000000000000000000000000000000000000000000020001b8015800e00050,32⟩,
  ⟨[17,11,10],0x314724b,0x19f00400400400400500100100500500100000000000000200100000000000000000000000000000000000000000000000000000001d00194014000d40050,33⟩,
  ⟨[17,11,11],0x10624c,0xb500400400100500500000000000000500200100000000000000000019e0020000000000000000000000000000000184013c00d00040,34⟩,
  ⟨[17,12,8],0x418828c,0x19d00400100119c004001001001000001005001000000000000000001000000000000000000000000000000000000000000000000000000000000000020001b8015800e00050,35⟩,
  ⟨[17,12,9],0x314724b,0x400400400400400500100100500500000000000000000400100000000000000000000000000000000000000000000000000000001d00194014000d40050,36⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,12,10],0x10624c,0xb50040040010050050010000000000050020010000000000000000000770020000000000000000000000000000000184013c00d00040,37⟩,
  ⟨[17,12,11],0x10620a,0x19b0040040040040050010000000000050020000000000000000000020000000000000000000000000000160011800b80040,38⟩,
  ⟨[17,12,12],0x451ca,0x40040040050000000050010000000000000000020020000000000000000000000000148010c00b80040,39⟩,
  ⟨[17,13,8],0x314724b,0x19a00400100400400100100100100500000000000000000100000000000000000000000000000000000000000000000000000000001d00194014000d40050,40⟩,
  ⟨[17,13,9],0x314724b,0xb400400419900400400100119800100100000000000000500100000000000000000000000000000000000000000000000000000001d00194014000d40050,41⟩,
  ⟨[17,13,10],0x10620a,0x1970040040040040050050000000000050010000000000000000000000000000000000000000000000000160011800b80040,42⟩,
  ⟨[17,13,11],0x10620a,0x1961951940040040040010010000000040050000000000000000000020000000000000000000000000000160011800b80040,43⟩,
  ⟨[17,13,12],0x451ca,0x561930040010010000040010000000000000000020020000000000000000000000000148010c00b80040,44⟩,
  ⟨[17,13,13],0x451ca,0xb31921910040040011900040050000000000000020020020000000000000000000000148010c00b80040,45⟩,
  ⟨[17,14,7],0x314724b,0x400400100400400100100100100500000000000000000000000000000000000000000000000000000000000000000000000000001d00194014000d40050,46⟩,
  ⟨[17,14,8],0x314724b,0xb400400418f00400400100118e00100100000000000000100100000000000000000000000000000000000000000000000000000001d00194014000d40050,47⟩,
  ⟨[17,14,9],0x10620a,0x40040040010040010010000000000010000000000000000000000000000000000000000000000000000160011800b80040,48⟩,
  ⟨[17,14,10],0x10620a,0x18d18c0040040040040010010000000050020000000000000000000020000000000000000000000000000160011800b80040,49⟩,
  ⟨[17,14,11],0x451ca,0x560040040010010000050010000000000000000020020000000000000000000000000148010c00b80040,50⟩,
  ⟨[17,14,12],0xc51c9,0x18b18a083189188004001001187004001000000000000002002000000000000000000000013c010000ac0040,51⟩,
  ⟨[17,14,13],0x441ca,0xb3186185004001184183004001000000000002002002000000000000000000000013c010c00b80040,52⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,14,14],0x418a,0x8108118218118000500200100000017f00200200000000000000000000000f000a80030,53⟩,
  ⟨[17,15,7],0x314724b,0x17e00400417d00400400100100400100100000000000000100000000000000000000000000000000000000000000000000000000001d00194014000d40050,54⟩,
  ⟨[17,15,8],0x10620a,0x40040040010040010010000000000010000000000000000000000000000000000000000000000000000160011800b80040,55⟩,
  ⟨[17,15,9],0x10620a,0x17c0040040040040040010010000000040010000000000000000000020000000000000000000000000000160011800b80040,56⟩,
  ⟨[17,15,10],0x451ca,0x40040040010010000050010000000000000000000000000000000000000000000000148010c00b80040,57⟩,
  ⟨[17,15,11],0xc51c9,0x17b17a083179004004001000004005000000000000000000000000000000000000000000013c010000ac0040,58⟩,
  ⟨[17,15,12],0x441ca,0x761781770040011760040020000000000000a7002000000000000000000000000013c010c00b80040,59⟩,
  ⟨[17,15,13],0x441ca,0x781750b20b10040b01740050010000000000a3002002000000000000000000000013c010c00b80040,60⟩,
  ⟨[17,15,14],0x7,0x10,61⟩,
  ⟨[17,15,15],0x7,0x20000000000000000000010,62⟩,
  ⟨[17,16,6],0x314724b,0x17300400417200400400100117117000400100100000000100000000000000000000000000000000000000000000000000000000001d00194014000d40050,63⟩,
  ⟨[17,16,7],0x10620a,0x40040040010040010010000000000010000000000000000000000000000000000000000000000000000160011800b80040,64⟩,
  ⟨[17,16,8],0x10620a,0x16f0040040040040040010010000000040010000000000000000000000000000000000000000000000000160011800b80040,65⟩,
  ⟨[17,16,9],0x451ca,0x40040040010010000040010000000000000000000000000000000000000000000000148010c00b80040,66⟩,
  ⟨[17,16,10],0xc51c9,0xae0ad08316e004004001000004005000000000000000000000000000000000000000000013c010000ac0040,67⟩,
  ⟨[17,16,11],0x441ca,0x7616d00400500116c004001000000000000068002000000000000000000000000013c010c00b80040,68⟩]
def gateData27 : Array RowGate := #[
  ⟨[17,16,12],0x441ca,0x7816b0b20b10040b016a0050010000000000af002002000000000000000000000013c010c00b80040,69⟩,
  ⟨[17,16,13],0x7,0x10,70⟩,
  ⟨[17,16,14],0x7,0x20000000000000000000010,71⟩,
  ⟨[17,16,15],0x7,0x20000000000000000000010,72⟩,
  ⟨[17,16,16],0x6,0x20000000000000000010,73⟩,
  ⟨[17,17,6],0x10620a,0x40040040011690040040010010000010000000000000000000000000000000000000000000000000000160011800b80040,74⟩,
  ⟨[17,17,7],0x10620a,0x1680040040041670040010010000000040010000000000000000000000000000000000000000000000000160011800b80040,75⟩,
  ⟨[17,17,8],0x451ca,0x41660040010010000040000000000000000000000000000000000000000000000000148010c00b80040,76⟩,
  ⟨[17,17,9],0xc51c9,0xae0ad004165164004001001163001000000000000000000000000000000000000000000013c010000ac0040,77⟩,
  ⟨[17,17,10],0x441ca,0x76162161004001160004001000000000000068000000000000000000000000000013c010c00b80040,78⟩,
  ⟨[17,17,11],0x441ca,0x7815f15e00400115d15c005001000000000082002000000000000000000000000013c010c00b80040,79⟩,
  ⟨[17,17,12],0x7,0x10,80⟩,
  ⟨[17,17,13],0x7,0x10,81⟩,
  ⟨[17,17,14],0x7,0x20000000000000000000010,82⟩,
  ⟨[17,17,15],0x6,0x20000000000000000010,83⟩,
  ⟨[17,17,16],0x1107,0x15b15a08100500000200200000000000000000b400840030,84⟩]
def gateData28 : Array RowGate := #[
  ⟨[17,17,17],0x6,0x20020000000000000010,85⟩,
  ⟨[18,10,10],0x314724b,0x400400400400100100100000500500100000000000000200100000000000000000000000200000000000000000000000000000001d00194014000d40050,31⟩,
  ⟨[18,11,9],0x314724b,0x400400400400100100100000500100000000000000000500100000000000000000000000200000000000000000000000000000001d00194014000d40050,32⟩,
  ⟨[18,11,10],0x10620a,0x40040010010050010000000000000020010000000000000000000020000000000000000000000000000160011800b80040,33⟩,
  ⟨[18,11,11],0x10620a,0xac0040040010040050010000000000050020000000000000000000000000000000000000000000000000160011800b80040,34⟩,
  ⟨[18,12,8],0x314724b,0x400100100400100100100000500100000000000000000100000000000000000000000000000000000000000000000000000000001d00194014000d40050,35⟩,
  ⟨[18,12,9],0x10620a,0x40040010010050010000000000000050000000000000000000000020000000000000000000000000000160011800b80040,36⟩,
  ⟨[18,12,10],0x10620a,0xac0040040010040050010000000000050020000000000000000000000000000000000000000000000000160011800b80040,37⟩,
  ⟨[18,12,11],0x10620a,0x1591580040040040050010010000000040020010000000000000000020000000000000000000000000000160011800b80040,38⟩,
  ⟨[18,12,12],0x451ca,0x41570040050010000050020000000000000000020020000000000000000000000000148010c00b80040,39⟩,
  ⟨[18,13,8],0x10620a,0x40010010010050010000000000000010000000000000000000000000000000000000000000000000000160011800b80040,40⟩,
  ⟨[18,13,9],0x10620a,0x40040010010040010010000000000050010000000000000000000000000000000000000000000000000160011800b80040,41⟩,
  ⟨[18,13,10],0x451ca,0x40050050010000000020010000000000000000000000000000000000000000000000148010c00b80040,42⟩,
  ⟨[18,13,11],0x451ca,0x750040050010000000050000000000000000000020000000000000000000000000000148010c00b80040,43⟩,
  ⟨[18,13,12],0x8,0x10,44⟩,
  ⟨[18,13,13],0x8,0x20000000000000000000000010,45⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,14,7],0x10620a,0x40010010010050010000000000000000000000000000000000000000000000000000000000000000000160011800b80040,46⟩,
  ⟨[18,14,8],0x10620a,0x40040010010040010000000000000050000000000000000000000000000000000000000000000000000160011800b80040,47⟩,
  ⟨[18,14,9],0x10620a,0x1560040040011550050010000000000010000000000000000000000000000000000000000000000000000160011800b80040,48⟩,
  ⟨[18,14,10],0x451ca,0x40040050010000000020000000000000000000020000000000000000000000000000148010c00b80040,49⟩,
  ⟨[18,14,11],0x8,0x10,50⟩,
  ⟨[18,14,12],0x8,0x20000000000000000000000010,51⟩,
  ⟨[18,14,13],0x7,0x10,52⟩,
  ⟨[18,14,14],0x7,0x20000000000000000000010,53⟩,
  ⟨[18,15,7],0x10620a,0x40040010010040010010000000000000000000000000000000000000000000000000000000000000000160011800b80040,54⟩,
  ⟨[18,15,8],0x10620a,0x1540040040010040050010000000000010000000000000000000000000000000000000000000000000000160011800b80040,55⟩,
  ⟨[18,15,9],0x451ca,0x40040050010000000010000000000000000000020000000000000000000000000000148010c00b80040,56⟩,
  ⟨[18,15,10],0x8,0x10,57⟩,
  ⟨[18,15,11],0x8,0x10,58⟩,
  ⟨[18,15,12],0x7,0x10,59⟩,
  ⟨[18,15,13],0x7,0x10,60⟩,
  ⟨[18,15,14],0x7,0x20000000000000000000010,61⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,15,15],0x7,0x20020000000000000000010,62⟩,
  ⟨[18,16,6],0x10620a,0x40040010011530040010010000000000000000000000000000000000000000000000000000000000000160011800b80040,63⟩,
  ⟨[18,16,7],0x10620a,0x1520040040011510040010010000000010000000000000000000000000000000000000000000000000000160011800b80040,64⟩,
  ⟨[18,16,8],0x451ca,0x40040050010010000010000000000000000000000000000000000000000000000000148010c00b80040,65⟩,
  ⟨[18,16,9],0x8,0x10,66⟩,
  ⟨[18,16,10],0x8,0x10,67⟩,
  ⟨[18,16,11],0x7,0x10,68⟩,
  ⟨[18,16,12],0x7,0x10,69⟩,
  ⟨[18,16,13],0x7,0x20000000000000000000010,70⟩,
  ⟨[18,16,14],0x7,0x20020000000000000000010,71⟩,
  ⟨[18,16,15],0x6,0x10,72⟩,
  ⟨[18,16,16],0x6,0x20000000000000000010,73⟩,
  ⟨[18,17,6],0x10620a,0x15000400400114f14e0040010010000010000000000000000000000000000000000000000000000000000160011800b80040,74⟩,
  ⟨[18,17,7],0x10620a,0x14d14c00400414b14a0040010010001490010000000000000000000000000000000000000000000000000160011800b80040,75⟩,
  ⟨[18,17,8],0x8,0x10,76⟩,
  ⟨[18,17,9],0x8,0x10,77⟩]
def gateData31 : Array RowGate := #[
  ⟨[18,17,10],0x7,0x10,78⟩,
  ⟨[18,17,11],0x7,0x10,79⟩,
  ⟨[18,17,12],0x7,0x10,80⟩,
  ⟨[18,17,13],0x7,0x10,81⟩,
  ⟨[18,17,14],0x6,0x10,82⟩,
  ⟨[18,17,15],0x6,0x20000000000000000010,83⟩,
  ⟨[18,17,16],0x6,0x20000000000000000010,84⟩,
  ⟨[18,17,17],0x6,0x20020000000000000010,85⟩,
  ⟨[18,18,6],0x10620a,0x1481471460041451441430040010011421410000000000000000000000000000000000000000000000000160011800b80040,86⟩,
  ⟨[18,18,7],0x8,0x10,87⟩,
  ⟨[18,18,8],0x8,0x10,88⟩,
  ⟨[18,18,9],0x7,0x10,89⟩,
  ⟨[18,18,10],0x7,0x10,90⟩,
  ⟨[18,18,11],0x7,0x10,91⟩,
  ⟨[18,18,12],0x7,0x10,92⟩,
  ⟨[18,18,13],0x6,0x10,93⟩]
def gateData32 : Array RowGate := #[
  ⟨[18,18,14],0x6,0x20000000000000000010,94⟩,
  ⟨[18,18,15],0x6,0x20000000000000000010,95⟩,
  ⟨[18,18,16],0x6,0x20020000000000000010,96⟩,
  ⟨[18,18,17],0x5,0x20000000000000010,97⟩,
  ⟨[18,18,18],0x5,0x20020000000000010,98⟩,
  ⟨[19,10,10],0x10620a,0x40010010010050010000000000000010000000000000000000000000000000000000000000000000000160011800b80040,31⟩,
  ⟨[19,11,9],0x10620a,0x50010010000010000000000000000010000000000000000000000000000000000000000000000000000160011800b80040,32⟩,
  ⟨[19,11,10],0x9,0x10,33⟩,
  ⟨[19,11,11],0x8,0x10,34⟩,
  ⟨[19,12,8],0x10620a,0x40010010010010000000000000000000000000000000000000000000000000000000000000000000000160011800b80040,35⟩,
  ⟨[19,12,9],0x9,0x10,36⟩,
  ⟨[19,12,10],0x8,0x10,37⟩,
  ⟨[19,12,11],0x8,0x10,38⟩,
  ⟨[19,12,12],0x8,0x20000000000000000000000010,39⟩,
  ⟨[19,13,8],0x9,0x10,40⟩,
  ⟨[19,13,9],0x8,0x10,41⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,13,10],0x8,0x10,42⟩,
  ⟨[19,13,11],0x8,0x10,43⟩,
  ⟨[19,13,12],0x8,0x10,44⟩,
  ⟨[19,13,13],0x7,0x10,45⟩,
  ⟨[19,14,7],0x9,0x10,46⟩,
  ⟨[19,14,8],0x8,0x10,47⟩,
  ⟨[19,14,9],0x8,0x10,48⟩,
  ⟨[19,14,10],0x8,0x10,49⟩,
  ⟨[19,14,11],0x8,0x10,50⟩,
  ⟨[19,14,12],0x7,0x10,51⟩,
  ⟨[19,14,13],0x7,0x10,52⟩,
  ⟨[19,14,14],0x7,0x20000000000000000000010,53⟩,
  ⟨[19,15,7],0x8,0x10,54⟩,
  ⟨[19,15,8],0x8,0x10,55⟩,
  ⟨[19,15,9],0x8,0x10,56⟩,
  ⟨[19,15,10],0x8,0x10,57⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,15,11],0x7,0x10,58⟩,
  ⟨[19,15,12],0x7,0x10,59⟩,
  ⟨[19,15,13],0x7,0x10,60⟩,
  ⟨[19,15,14],0x7,0x20000000000000000000010,61⟩,
  ⟨[19,15,15],0x6,0x20000000000000000010,62⟩,
  ⟨[19,16,6],0x8,0x10,63⟩,
  ⟨[19,16,7],0x8,0x10,64⟩,
  ⟨[19,16,8],0x8,0x10,65⟩,
  ⟨[19,16,9],0x8,0x10,66⟩,
  ⟨[19,16,10],0x7,0x10,67⟩,
  ⟨[19,16,11],0x7,0x10,68⟩,
  ⟨[19,16,12],0x7,0x10,69⟩,
  ⟨[19,16,13],0x7,0x20000000000000000000010,70⟩,
  ⟨[19,16,14],0x6,0x20000000000000000010,71⟩,
  ⟨[19,16,15],0x6,0x20000000000000000010,72⟩,
  ⟨[19,16,16],0x6,0x20020000000000000010,73⟩]
def gateData35 : Array RowGate := #[
  ⟨[19,17,6],0x8,0x10,74⟩,
  ⟨[19,17,7],0x8,0x10,75⟩,
  ⟨[19,17,8],0x8,0x10,76⟩,
  ⟨[19,17,9],0x7,0x10,77⟩,
  ⟨[19,17,10],0x7,0x10,78⟩,
  ⟨[19,17,11],0x7,0x10,79⟩,
  ⟨[19,17,12],0x7,0x10,80⟩,
  ⟨[19,17,13],0x6,0x10,81⟩,
  ⟨[19,17,14],0x6,0x20000000000000000010,82⟩,
  ⟨[19,17,15],0x6,0x20000000000000000010,83⟩,
  ⟨[19,17,16],0x6,0x20000000000000000010,84⟩,
  ⟨[19,17,17],0x5,0x20000000000000010,85⟩,
  ⟨[19,18,6],0x8,0x10,86⟩,
  ⟨[19,18,7],0x8,0x10,87⟩,
  ⟨[19,18,8],0x7,0x10,88⟩,
  ⟨[19,18,9],0x7,0x10,89⟩]
def gateData36 : Array RowGate := #[
  ⟨[19,18,10],0x7,0x10,90⟩,
  ⟨[19,18,11],0x7,0x10,91⟩,
  ⟨[19,18,12],0x6,0x10,92⟩,
  ⟨[19,18,13],0x6,0x20000000000000000010,93⟩,
  ⟨[19,18,14],0x6,0x20000000000000000010,94⟩,
  ⟨[19,18,15],0x6,0x20000000000000000010,95⟩,
  ⟨[19,18,16],0x5,0x20000000000000010,96⟩,
  ⟨[19,18,17],0x5,0x20000000000000010,97⟩,
  ⟨[19,18,18],0x5,0x20020000000000010,98⟩,
  ⟨[19,19,6],0x8,0x10,99⟩,
  ⟨[19,19,7],0x7,0x10,100⟩,
  ⟨[19,19,8],0x7,0x10,101⟩,
  ⟨[19,19,9],0x7,0x10,102⟩,
  ⟨[19,19,10],0x7,0x10,103⟩,
  ⟨[19,19,11],0x6,0x10,104⟩,
  ⟨[19,19,12],0x6,0x10,105⟩]
def gateData37 : Array RowGate := #[
  ⟨[19,19,13],0x6,0x10,106⟩,
  ⟨[19,19,14],0x6,0x20000000000000000010,107⟩,
  ⟨[19,19,15],0x5,0x10,108⟩,
  ⟨[19,19,16],0x5,0x20000000000000010,109⟩,
  ⟨[19,19,17],0x5,0x20000000000000010,110⟩,
  ⟨[19,19,18],0x5,0x20020000000000010,111⟩,
  ⟨[19,19,19],0x4,0x20000000000010,112⟩,
  ⟨[20,10,10],0x9,0x10,31⟩,
  ⟨[20,11,9],0x9,0x10,32⟩,
  ⟨[20,11,10],0x8,0x10,33⟩,
  ⟨[20,11,11],0x8,0x10,34⟩,
  ⟨[20,12,8],0x9,0x10,35⟩,
  ⟨[20,12,9],0x8,0x10,36⟩,
  ⟨[20,12,10],0x8,0x10,37⟩,
  ⟨[20,12,11],0x8,0x10,38⟩,
  ⟨[20,12,12],0x8,0x20000000000000000000000010,39⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,13,8],0x8,0x10,40⟩,
  ⟨[20,13,9],0x8,0x10,41⟩,
  ⟨[20,13,10],0x8,0x10,42⟩,
  ⟨[20,13,11],0x8,0x10,43⟩,
  ⟨[20,13,12],0x7,0x10,44⟩,
  ⟨[20,13,13],0x7,0x10,45⟩,
  ⟨[20,14,7],0x8,0x10,46⟩,
  ⟨[20,14,8],0x8,0x10,47⟩,
  ⟨[20,14,9],0x8,0x10,48⟩,
  ⟨[20,14,10],0x8,0x10,49⟩,
  ⟨[20,14,11],0x7,0x10,50⟩,
  ⟨[20,14,12],0x7,0x10,51⟩,
  ⟨[20,14,13],0x7,0x10,52⟩,
  ⟨[20,14,14],0x7,0x20000000000000000000010,53⟩,
  ⟨[20,15,7],0x8,0x10,54⟩,
  ⟨[20,15,8],0x8,0x10,55⟩]
def gateData39 : Array RowGate := #[
  ⟨[20,15,9],0x8,0x10,56⟩,
  ⟨[20,15,10],0x7,0x10,57⟩,
  ⟨[20,15,11],0x7,0x10,58⟩,
  ⟨[20,15,12],0x7,0x10,59⟩,
  ⟨[20,15,13],0x7,0x10,60⟩,
  ⟨[20,15,14],0x6,0x10,61⟩,
  ⟨[20,15,15],0x6,0x20000000000000000010,62⟩,
  ⟨[20,16,6],0x8,0x10,63⟩,
  ⟨[20,16,7],0x8,0x10,64⟩,
  ⟨[20,16,8],0x8,0x10,65⟩,
  ⟨[20,16,9],0x7,0x10,66⟩,
  ⟨[20,16,10],0x7,0x10,67⟩,
  ⟨[20,16,11],0x7,0x10,68⟩,
  ⟨[20,16,12],0x7,0x10,69⟩,
  ⟨[20,16,13],0x6,0x10,70⟩,
  ⟨[20,16,14],0x6,0x20000000000000000010,71⟩]
def gateData40 : Array RowGate := #[
  ⟨[20,16,15],0x6,0x20000000000000000010,72⟩,
  ⟨[20,16,16],0x6,0x20020000000000000010,73⟩,
  ⟨[20,17,6],0x8,0x10,74⟩,
  ⟨[20,17,7],0x8,0x10,75⟩,
  ⟨[20,17,8],0x7,0x10,76⟩,
  ⟨[20,17,9],0x7,0x10,77⟩,
  ⟨[20,17,10],0x7,0x10,78⟩,
  ⟨[20,17,11],0x7,0x10,79⟩,
  ⟨[20,17,12],0x6,0x10,80⟩,
  ⟨[20,17,13],0x6,0x10,81⟩,
  ⟨[20,17,14],0x6,0x20000000000000000010,82⟩,
  ⟨[20,17,15],0x6,0x20000000000000000010,83⟩,
  ⟨[20,17,16],0x5,0x20000000000000010,84⟩,
  ⟨[20,17,17],0x5,0x20000000000000010,85⟩,
  ⟨[20,18,6],0x8,0x10,86⟩,
  ⟨[20,18,7],0x7,0x10,87⟩]
def gateData41 : Array RowGate := #[
  ⟨[20,18,8],0x7,0x10,88⟩,
  ⟨[20,18,9],0x7,0x10,89⟩,
  ⟨[20,18,10],0x7,0x10,90⟩,
  ⟨[20,18,11],0x6,0x10,91⟩,
  ⟨[20,18,12],0x6,0x10,92⟩,
  ⟨[20,18,13],0x6,0x20000000000000000010,93⟩,
  ⟨[20,18,14],0x6,0x20000000000000000010,94⟩,
  ⟨[20,18,15],0x5,0x20000000000000010,95⟩,
  ⟨[20,18,16],0x5,0x20000000000000010,96⟩,
  ⟨[20,18,17],0x5,0x20000000000000010,97⟩,
  ⟨[20,18,18],0x5,0x20020000000000010,98⟩,
  ⟨[20,19,6],0x7,0x10,99⟩,
  ⟨[20,19,7],0x7,0x10,100⟩,
  ⟨[20,19,8],0x7,0x10,101⟩,
  ⟨[20,19,9],0x7,0x10,102⟩,
  ⟨[20,19,10],0x6,0x10,103⟩]
def gateData42 : Array RowGate := #[
  ⟨[20,19,11],0x6,0x10,104⟩,
  ⟨[20,19,12],0x6,0x10,105⟩,
  ⟨[20,19,13],0x6,0x20000000000000000010,106⟩,
  ⟨[20,19,14],0x5,0x10,107⟩,
  ⟨[20,19,15],0x5,0x10,108⟩,
  ⟨[20,19,16],0x5,0x20000000000000010,109⟩,
  ⟨[20,19,17],0x5,0x20000000000000010,110⟩,
  ⟨[20,20,5],0x7,0x10,113⟩,
  ⟨[20,20,6],0x7,0x10,114⟩,
  ⟨[20,20,7],0x7,0x10,115⟩,
  ⟨[20,20,8],0x7,0x10,116⟩,
  ⟨[20,20,9],0x6,0x10,117⟩,
  ⟨[20,20,10],0x6,0x10,118⟩,
  ⟨[20,20,11],0x6,0x10,119⟩,
  ⟨[20,20,12],0x6,0x10,120⟩,
  ⟨[20,20,13],0x5,0x10,121⟩]
def gateData43 : Array RowGate := #[
  ⟨[20,20,14],0x5,0x10,122⟩,
  ⟨[20,20,15],0x5,0x20000000000000010,123⟩,
  ⟨[20,20,16],0x5,0x20000000000000010,124⟩,
  ⟨[21,10,10],0x8,0x10,31⟩,
  ⟨[21,11,9],0x8,0x10,32⟩,
  ⟨[21,11,10],0x8,0x10,33⟩,
  ⟨[21,11,11],0x8,0x10,34⟩,
  ⟨[21,12,8],0x8,0x10,35⟩,
  ⟨[21,12,9],0x8,0x10,36⟩,
  ⟨[21,12,10],0x8,0x10,37⟩,
  ⟨[21,12,11],0x8,0x10,38⟩,
  ⟨[21,12,12],0x7,0x10,39⟩,
  ⟨[21,13,8],0x8,0x10,40⟩,
  ⟨[21,13,9],0x8,0x10,41⟩,
  ⟨[21,13,10],0x8,0x10,42⟩,
  ⟨[21,13,11],0x7,0x10,43⟩]
def gateData44 : Array RowGate := #[
  ⟨[21,13,12],0x7,0x10,44⟩,
  ⟨[21,13,13],0x7,0x10,45⟩,
  ⟨[21,14,7],0x8,0x10,46⟩,
  ⟨[21,14,8],0x8,0x10,47⟩,
  ⟨[21,14,9],0x8,0x10,48⟩,
  ⟨[21,14,10],0x7,0x10,49⟩,
  ⟨[21,14,11],0x7,0x10,50⟩,
  ⟨[21,14,12],0x7,0x10,51⟩,
  ⟨[21,14,13],0x7,0x20000000000000000000010,52⟩,
  ⟨[21,14,14],0x6,0x10,53⟩,
  ⟨[21,15,7],0x8,0x10,54⟩,
  ⟨[21,15,8],0x8,0x10,55⟩,
  ⟨[21,15,9],0x7,0x10,56⟩,
  ⟨[21,15,10],0x7,0x10,57⟩,
  ⟨[21,15,11],0x7,0x10,58⟩,
  ⟨[21,15,12],0x7,0x10,59⟩]
def gateData45 : Array RowGate := #[
  ⟨[21,15,13],0x6,0x10,60⟩,
  ⟨[21,15,14],0x6,0x10,61⟩,
  ⟨[21,15,15],0x6,0x20000000000000000010,62⟩,
  ⟨[21,16,6],0x8,0x10,63⟩,
  ⟨[21,16,7],0x8,0x10,64⟩,
  ⟨[21,16,8],0x7,0x10,65⟩,
  ⟨[21,16,9],0x7,0x10,66⟩,
  ⟨[21,16,10],0x7,0x10,67⟩,
  ⟨[21,16,11],0x7,0x10,68⟩,
  ⟨[21,16,12],0x6,0x10,69⟩,
  ⟨[21,16,13],0x6,0x10,70⟩,
  ⟨[21,16,14],0x6,0x20000000000000000010,71⟩,
  ⟨[21,16,15],0x6,0x20000000000000000010,72⟩,
  ⟨[21,16,16],0x5,0x20000000000000010,73⟩,
  ⟨[21,17,6],0x8,0x10,74⟩,
  ⟨[21,17,7],0x7,0x10,75⟩]
def gateData46 : Array RowGate := #[
  ⟨[21,17,8],0x7,0x10,76⟩,
  ⟨[21,17,9],0x7,0x10,77⟩,
  ⟨[21,17,10],0x7,0x10,78⟩,
  ⟨[21,17,11],0x6,0x10,79⟩,
  ⟨[21,17,12],0x6,0x10,80⟩,
  ⟨[21,17,13],0x6,0x10,81⟩,
  ⟨[21,17,14],0x6,0x20000000000000000010,82⟩,
  ⟨[21,17,15],0x5,0x10,83⟩,
  ⟨[21,17,16],0x5,0x20000000000000010,84⟩,
  ⟨[21,18,6],0x7,0x10,86⟩,
  ⟨[21,18,7],0x7,0x10,87⟩,
  ⟨[21,18,8],0x7,0x10,88⟩,
  ⟨[21,18,9],0x7,0x10,89⟩,
  ⟨[21,18,10],0x6,0x10,90⟩,
  ⟨[21,18,11],0x6,0x10,91⟩,
  ⟨[21,18,12],0x6,0x10,92⟩]
def gateData47 : Array RowGate := #[
  ⟨[21,18,13],0x6,0x20000000000000000010,93⟩,
  ⟨[21,18,14],0x5,0x10,94⟩,
  ⟨[21,18,15],0x5,0x20000000000000010,95⟩,
  ⟨[21,19,6],0x7,0x10,99⟩,
  ⟨[21,19,7],0x7,0x10,100⟩,
  ⟨[21,19,8],0x7,0x10,101⟩,
  ⟨[21,19,9],0x6,0x10,102⟩,
  ⟨[21,19,10],0x6,0x10,103⟩,
  ⟨[21,19,11],0x6,0x10,104⟩,
  ⟨[21,19,12],0x6,0x10,105⟩,
  ⟨[21,19,13],0x5,0x10,106⟩,
  ⟨[21,19,14],0x5,0x10,107⟩,
  ⟨[21,20,5],0x7,0x10,113⟩,
  ⟨[21,20,6],0x7,0x10,114⟩,
  ⟨[21,20,7],0x7,0x10,115⟩,
  ⟨[21,20,8],0x6,0x10,116⟩]
def gateData48 : Array RowGate := #[
  ⟨[21,20,9],0x6,0x10,117⟩,
  ⟨[21,20,10],0x6,0x10,118⟩,
  ⟨[21,20,11],0x6,0x10,119⟩,
  ⟨[21,20,12],0x5,0x10,120⟩,
  ⟨[21,20,13],0x5,0x10,121⟩,
  ⟨[21,21,5],0x7,0x10,129⟩,
  ⟨[21,21,6],0x7,0x10,130⟩,
  ⟨[21,21,7],0x6,0x10,131⟩,
  ⟨[21,21,8],0x6,0x10,132⟩,
  ⟨[21,21,9],0x6,0x10,133⟩,
  ⟨[21,21,10],0x6,0x10,134⟩,
  ⟨[21,21,11],0x5,0x10,135⟩,
  ⟨[21,21,12],0x5,0x10,136⟩,
  ⟨[22,10,10],0x8,0x10,31⟩,
  ⟨[22,11,9],0x8,0x10,32⟩,
  ⟨[22,11,10],0x8,0x10,33⟩]
def gateData49 : Array RowGate := #[
  ⟨[22,11,11],0x8,0x10,34⟩,
  ⟨[22,12,8],0x8,0x10,35⟩,
  ⟨[22,12,9],0x8,0x10,36⟩,
  ⟨[22,12,10],0x8,0x10,37⟩,
  ⟨[22,12,11],0x7,0x10,38⟩,
  ⟨[22,12,12],0x7,0x10,39⟩,
  ⟨[22,13,8],0x8,0x10,40⟩,
  ⟨[22,13,9],0x8,0x10,41⟩,
  ⟨[22,13,10],0x7,0x10,42⟩,
  ⟨[22,13,11],0x7,0x10,43⟩,
  ⟨[22,13,12],0x7,0x10,44⟩,
  ⟨[22,13,13],0x7,0x10,45⟩,
  ⟨[22,14,7],0x8,0x10,46⟩,
  ⟨[22,14,8],0x8,0x10,47⟩,
  ⟨[22,14,9],0x7,0x10,48⟩,
  ⟨[22,14,10],0x7,0x10,49⟩]
def gateData50 : Array RowGate := #[
  ⟨[22,14,11],0x7,0x10,50⟩,
  ⟨[22,14,12],0x7,0x10,51⟩,
  ⟨[22,14,13],0x6,0x10,52⟩,
  ⟨[22,14,14],0x6,0x10,53⟩,
  ⟨[22,15,7],0x8,0x10,54⟩,
  ⟨[22,15,8],0x7,0x10,55⟩,
  ⟨[22,15,9],0x7,0x10,56⟩,
  ⟨[22,15,10],0x7,0x10,57⟩,
  ⟨[22,15,11],0x7,0x10,58⟩,
  ⟨[22,15,12],0x6,0x10,59⟩,
  ⟨[22,15,13],0x6,0x10,60⟩,
  ⟨[22,15,14],0x6,0x20000000000000000010,61⟩,
  ⟨[22,15,15],0x6,0x20000000000000000010,62⟩,
  ⟨[22,16,6],0x8,0x10,63⟩,
  ⟨[22,16,7],0x7,0x10,64⟩,
  ⟨[22,16,8],0x7,0x10,65⟩]
def gateData51 : Array RowGate := #[
  ⟨[22,16,9],0x7,0x10,66⟩,
  ⟨[22,16,10],0x7,0x10,67⟩,
  ⟨[22,16,11],0x6,0x10,68⟩,
  ⟨[22,16,12],0x6,0x10,69⟩,
  ⟨[22,16,13],0x6,0x10,70⟩,
  ⟨[22,16,14],0x6,0x20000000000000000010,71⟩,
  ⟨[22,17,6],0x7,0x10,74⟩,
  ⟨[22,17,7],0x7,0x10,75⟩,
  ⟨[22,17,8],0x7,0x10,76⟩,
  ⟨[22,17,9],0x7,0x10,77⟩,
  ⟨[22,17,10],0x6,0x10,78⟩,
  ⟨[22,17,11],0x6,0x10,79⟩,
  ⟨[22,17,12],0x6,0x10,80⟩,
  ⟨[22,17,13],0x6,0x10,81⟩,
  ⟨[22,18,6],0x7,0x10,86⟩,
  ⟨[22,18,7],0x7,0x10,87⟩]
def gateData52 : Array RowGate := #[
  ⟨[22,18,8],0x7,0x10,88⟩,
  ⟨[22,18,9],0x6,0x10,89⟩,
  ⟨[22,18,10],0x6,0x10,90⟩,
  ⟨[22,18,11],0x6,0x10,91⟩,
  ⟨[22,18,12],0x6,0x10,92⟩,
  ⟨[22,19,6],0x7,0x10,99⟩,
  ⟨[22,19,7],0x7,0x10,100⟩,
  ⟨[22,19,8],0x6,0x10,101⟩,
  ⟨[22,19,9],0x6,0x10,102⟩,
  ⟨[22,19,10],0x6,0x10,103⟩,
  ⟨[22,19,11],0x6,0x10,104⟩,
  ⟨[22,20,5],0x7,0x10,113⟩,
  ⟨[22,20,6],0x7,0x10,114⟩,
  ⟨[22,20,7],0x6,0x10,115⟩,
  ⟨[22,20,8],0x6,0x10,116⟩,
  ⟨[22,20,9],0x6,0x10,117⟩]
def gateData53 : Array RowGate := #[
  ⟨[22,20,10],0x6,0x10,118⟩,
  ⟨[22,21,5],0x7,0x10,129⟩,
  ⟨[22,21,6],0x6,0x10,130⟩,
  ⟨[22,21,7],0x6,0x10,131⟩,
  ⟨[22,21,8],0x6,0x10,132⟩,
  ⟨[22,21,9],0x6,0x10,133⟩,
  ⟨[22,22,5],0x6,0x10,146⟩,
  ⟨[22,22,6],0x6,0x10,147⟩,
  ⟨[22,22,7],0x6,0x10,148⟩,
  ⟨[22,22,8],0x6,0x10,149⟩,
  ⟨[23,10,10],0x8,0x10,31⟩,
  ⟨[23,11,9],0x8,0x10,32⟩,
  ⟨[23,11,10],0x8,0x10,33⟩,
  ⟨[23,11,11],0x7,0x10,34⟩,
  ⟨[23,12,8],0x8,0x10,35⟩,
  ⟨[23,12,9],0x8,0x10,36⟩]
def gateData54 : Array RowGate := #[
  ⟨[23,12,10],0x7,0x10,37⟩,
  ⟨[23,12,11],0x7,0x10,38⟩,
  ⟨[23,12,12],0x7,0x10,39⟩,
  ⟨[23,13,8],0x8,0x10,40⟩,
  ⟨[23,13,9],0x7,0x10,41⟩,
  ⟨[23,13,10],0x7,0x10,42⟩,
  ⟨[23,13,11],0x7,0x10,43⟩,
  ⟨[23,13,12],0x7,0x10,44⟩,
  ⟨[23,13,13],0x6,0x10,45⟩,
  ⟨[23,14,7],0x8,0x10,46⟩,
  ⟨[23,14,8],0x7,0x10,47⟩,
  ⟨[23,14,9],0x7,0x10,48⟩,
  ⟨[23,14,10],0x7,0x10,49⟩,
  ⟨[23,14,11],0x7,0x10,50⟩,
  ⟨[23,14,12],0x6,0x10,51⟩,
  ⟨[23,14,13],0x6,0x10,52⟩]
def gateData55 : Array RowGate := #[
  ⟨[23,15,7],0x7,0x10,54⟩,
  ⟨[23,15,8],0x7,0x10,55⟩,
  ⟨[23,15,9],0x7,0x10,56⟩,
  ⟨[23,15,10],0x7,0x10,57⟩,
  ⟨[23,15,11],0x6,0x10,58⟩,
  ⟨[23,15,12],0x6,0x10,59⟩,
  ⟨[23,16,6],0x7,0x10,63⟩,
  ⟨[23,16,7],0x7,0x10,64⟩,
  ⟨[23,16,8],0x7,0x10,65⟩,
  ⟨[23,16,9],0x7,0x10,66⟩,
  ⟨[23,16,10],0x6,0x10,67⟩,
  ⟨[23,16,11],0x6,0x10,68⟩,
  ⟨[23,17,6],0x7,0x10,74⟩,
  ⟨[23,17,7],0x7,0x10,75⟩,
  ⟨[23,17,8],0x7,0x10,76⟩,
  ⟨[23,17,9],0x6,0x10,77⟩]
def gateData56 : Array RowGate := #[
  ⟨[23,17,10],0x6,0x10,78⟩,
  ⟨[23,18,6],0x7,0x10,86⟩,
  ⟨[23,18,7],0x7,0x10,87⟩,
  ⟨[23,18,8],0x6,0x10,88⟩,
  ⟨[23,18,9],0x6,0x10,89⟩,
  ⟨[23,19,6],0x7,0x10,99⟩,
  ⟨[23,19,7],0x6,0x10,100⟩,
  ⟨[23,19,8],0x6,0x10,101⟩,
  ⟨[23,20,5],0x7,0x10,113⟩,
  ⟨[23,20,6],0x6,0x10,114⟩,
  ⟨[23,20,7],0x6,0x10,115⟩,
  ⟨[23,21,5],0x6,0x10,129⟩,
  ⟨[23,21,6],0x6,0x10,130⟩,
  ⟨[23,22,5],0x6,0x10,146⟩,
  ⟨[24,10,10],0x8,0x10,31⟩,
  ⟨[24,11,9],0x8,0x10,32⟩]
def gateData57 : Array RowGate := #[
  ⟨[24,11,10],0x7,0x10,33⟩,
  ⟨[24,11,11],0x7,0x10,34⟩,
  ⟨[24,12,8],0x8,0x10,35⟩,
  ⟨[24,12,9],0x7,0x10,36⟩,
  ⟨[24,12,10],0x7,0x10,37⟩,
  ⟨[24,12,11],0x7,0x10,38⟩,
  ⟨[24,12,12],0x7,0x10,39⟩,
  ⟨[24,13,8],0x7,0x10,40⟩,
  ⟨[24,13,9],0x7,0x10,41⟩,
  ⟨[24,13,10],0x7,0x10,42⟩,
  ⟨[24,13,11],0x7,0x10,43⟩,
  ⟨[24,14,7],0x7,0x10,46⟩,
  ⟨[24,14,8],0x7,0x10,47⟩,
  ⟨[24,14,9],0x7,0x10,48⟩,
  ⟨[24,14,10],0x7,0x10,49⟩,
  ⟨[24,15,7],0x7,0x10,54⟩]
def gateData58 : Array RowGate := #[
  ⟨[24,15,8],0x7,0x10,55⟩,
  ⟨[24,15,9],0x7,0x10,56⟩,
  ⟨[24,16,6],0x7,0x10,63⟩,
  ⟨[24,16,7],0x7,0x10,64⟩,
  ⟨[24,16,8],0x7,0x10,65⟩,
  ⟨[24,17,6],0x7,0x10,74⟩,
  ⟨[24,17,7],0x7,0x10,75⟩,
  ⟨[24,18,6],0x7,0x10,86⟩,
  ⟨[25,10,10],0x7,0x10,31⟩,
  ⟨[25,11,9],0x7,0x10,32⟩,
  ⟨[25,11,10],0x7,0x10,33⟩,
  ⟨[25,12,8],0x7,0x10,35⟩,
  ⟨[25,12,9],0x7,0x10,36⟩,
  ⟨[25,13,8],0x7,0x10,40⟩,
  ⟨[25,14,7],0x7,0x10,46⟩,
  ⟨[10,10,10,10],0x210724c,0x400100400100100100400400100100000000000100200100000000000000000000200000000000000000000000000000000001d001a0014c00e00050,267⟩]
def gateData59 : Array RowGate := #[
  ⟨[11,10,10,10],0x110624b,0x114000100100100400100100000000013f00500100000000000000000000200000000000000000000000000000001b80188014000d40050,267⟩,
  ⟨[11,11,10,10],0x10c620b,0x400400100113e00400100100000000400200100000000000000009f00200000000000000000000000000001a0017c013400d40050,268⟩,
  ⟨[11,11,11,9],0xc624b,0x400100113d00400100100000013c13b00400100000000000000013a0020000000000000000000000000000178013000c40040,269⟩,
  ⟨[11,11,11,10],0xc520a,0x1390040011380040010010001370050010010000000000000610020000000000000000000000000154011800b80040,270⟩,
  ⟨[11,11,11,11],0x851ca,0x40040040040050010000040050010000000000000020020000000000000000000000000148010c00b80040,271⟩,
  ⟨[12,10,10,10],0x10c520b,0x400400400400400100100000000500100000000000000000000200000000000000000000000000000001940170013400d40050,267⟩,
  ⟨[12,11,10,10],0x10c520a,0x400400400400400400100100000400500100000000000000000200000000000000000000000000001880164012800c80050,268⟩,
  ⟨[12,11,11,9],0xc520a,0x40040040040040010010001360040010000000000000000020000000000000000000000000000154011800b80040,269⟩,
  ⟨[12,11,11,10],0x851ca,0x40040aa0040040010010040010010000000000000ab0020000000000000000000000000148010c00b80040,270⟩,
  ⟨[12,11,11,11],0x841ca,0xa90040040040050001350040010000000000000a8002000000000000000000000000013c010c00b80040,271⟩,
  ⟨[12,12,10,10],0x851ca,0x40040aa0040040010010050010010000000000000020020000000000000000000000000148010c00b80040,272⟩,
  ⟨[12,12,11,9],0x8520a,0x40040040040050010001340040050010000000000000020000000000000000000000000000154011800b80040,273⟩,
  ⟨[12,12,11,10],0x841ca,0xa90040040040050000040050010000000000000a8002000000000000000000000000013c010c00b80040,274⟩,
  ⟨[12,12,11,11],0x41c9,0x13300400400113200400500100000000000200200000000000000000000000f0009c0030,275⟩,
  ⟨[12,12,12,8],0x851ca,0x40040040040050010000040010000000000000000020000000000000000000000000000148010c00b80040,276⟩,
  ⟨[12,12,12,9],0x841ca,0x131004004004005000130004001000000000000002002000000000000000000000000013c010c00b80040,277⟩]
def gateData60 : Array RowGate := #[
  ⟨[12,12,12,10],0x4189,0x12f00400400100400500100000000000200200000000000000000000000e4009c0030,278⟩,
  ⟨[12,12,12,11],0x3189,0x12e00400112d00400200100000012c00200000000000000000000000e4009c0030,279⟩,
  ⟨[12,12,12,12],0x2148,0x12b12a12900500200000012800200000000000000000000cc00900030,280⟩,
  ⟨[13,10,10,10],0xc520a,0x1270040040040010010000001260020010000000000000000000020000000000000000000000000154011800b80040,267⟩,
  ⟨[13,11,10,10],0xc51ca,0x1250040041240040010010000050020010000000000000770000020000000000000000000000148010c00b80040,268⟩,
  ⟨[13,11,11,9],0x8520a,0x40041230040010010001221210050010000000000000a70000000000000000000000000000154011800b80040,269⟩,
  ⟨[13,11,11,10],0x841c9,0x40040040040010010040050020000000000000020000000000000000000000000130010000ac0040,270⟩,
  ⟨[13,11,11,11],0x4189,0x400400500100400500100000000000200000000000000000000000000e4009c0030,271⟩,
  ⟨[13,12,10,10],0x841ca,0x4004004004001001005002002000000000000002002000000000000000000000000013c010c00b80040,272⟩,
  ⟨[13,12,11,9],0x841ca,0x4004004005001000004005002001000000000002000000000000000000000000000013c010c00b80040,273⟩,
  ⟨[13,12,11,10],0x41c9,0x400400500100400500200100000000000200000000000000000000000000f0009c0030,274⟩,
  ⟨[13,12,11,11],0x4189,0x12000400400100400500200100000000200200000000000000000000000e4009c0030,275⟩,
  ⟨[13,12,12,8],0x841ca,0x4004004005001000004005001000000000000002000000000000000000000000000013c010c00b80040,276⟩,
  ⟨[13,12,12,9],0x4189,0x400400500100400500100000000000200000000000000000000000000e4009c0030,277⟩,
  ⟨[13,12,12,10],0x4189,0x11f00400400100400500200000000000200200000000000000000000000e4009c0030,278⟩,
  ⟨[13,12,12,11],0x3148,0x11e00400400400500200000000200000000000000000000000cc00900030,279⟩]
def gateData61 : Array RowGate := #[
  ⟨[13,12,12,12],0x2148,0x11d07611c00400500000011b00200000000000000000000cc00900030,280⟩,
  ⟨[13,13,10,10],0x84189,0xa6004004004005001005002001000000000002000000000000000000000000012400f400ac0040,281⟩,
  ⟨[13,13,11,9],0x4189,0x400400500100400500100000000000200000000000000000000000000e4009c0030,282⟩,
  ⟨[13,13,11,10],0x4189,0xa400400400100400500200000000000200200000000000000000000000e4009c0030,283⟩,
  ⟨[13,13,11,11],0x3148,0xa500400400400500000000000200000000000000000000000cc00900030,284⟩,
  ⟨[13,13,12,8],0x84189,0xa6004004004005001004005001000000000002000000000000000000000000012400f400ac0040,285⟩,
  ⟨[13,13,12,9],0x4189,0x11a00400400111900400500000000000200000000000000000000000000e4009c0030,286⟩,
  ⟨[13,13,12,10],0x3148,0xa500400400400500000000000200200000000000000000000cc00900030,287⟩,
  ⟨[13,13,12,11],0x3148,0x11811700411600400100000000200200000000000000000000cc00900030,288⟩,
  ⟨[13,13,12,12],0x1107,0x5611500400000000200200000000000000000b400840030,289⟩,
  ⟨[13,13,13,8],0x4189,0xa400400400100400100000000000000200000000000000000000000000e4009c0030,290⟩,
  ⟨[13,13,13,9],0x3148,0x11400400400400100000000000200000000000000000000000cc00900030,291⟩,
  ⟨[13,13,13,10],0x3148,0x11311200411100400000000000200200000000000000000000cc00900030,292⟩,
  ⟨[13,13,13,11],0x1107,0x5600400200000000200000000000000000000b400840030,293⟩,
  ⟨[13,13,13,12],0x1107,0x561100050010000a300200000000000000000b400840030,294⟩,
  ⟨[13,13,13,13],0xc7,0x400500000200200200000000000000740020,295⟩]
def gateData62 : Array RowGate := #[
  ⟨[14,10,10,10],0x441ca,0x4001001000000005001000000000000000002002000000000000000000000000013c010c00b80040,267⟩,
  ⟨[14,11,10,10],0x841ca,0x400400400100100000400500100000000000010f002002000000000000000000000013c010c00b80040,268⟩,
  ⟨[14,11,11,9],0x841ca,0x400400400100100010e00400100000000000010d002000000000000000000000000013c010c00b80040,269⟩,
  ⟨[14,11,11,10],0x4189,0xa200400100100400500000000000010c00200000000000000000000000e4009c0030,270⟩,
  ⟨[14,11,11,11],0x3189,0x400500110b00400100000000006f00200200000000000000000000e4009c0030,271⟩,
  ⟨[14,12,10,10],0x4189,0xa200400100100500200000000000000200200000000000000000000000e4009c0030,272⟩,
  ⟨[14,12,11,9],0x4189,0x400400100000400500100000000000200000000000000000000000000e4009c0030,273⟩,
  ⟨[14,12,11,10],0x3189,0x400500100400200100000000006f00200000000000000000000000e4009c0030,274⟩,
  ⟨[14,12,11,11],0x3188,0x10a00400110900500200100000000200200000000000000000000d800900030,275⟩,
  ⟨[14,12,12,8],0x4189,0x400400100000400100000000000000200200000000000000000000000e4009c0030,276⟩,
  ⟨[14,12,12,9],0x3189,0x400500110800400100000000000200200000000000000000000000e4009c0030,277⟩,
  ⟨[14,12,12,10],0x3188,0x10700400109e00500200000000000200200000000000000000000d800900030,278⟩,
  ⟨[14,12,12,11],0x2148,0x400400400500200000000200000000000000000000000cc00900030,279⟩,
  ⟨[14,12,12,12],0x1107,0x7500400500100000200000000000000000000b400840030,280⟩,
  ⟨[14,13,10,10],0x4189,0xa100400500100400200100000000006f00200200000000000000000000e4009c0030,281⟩,
  ⟨[14,13,11,9],0x4189,0x10600400500110500400100000000006f00200000000000000000000000e4009c0030,282⟩]
def gateData63 : Array RowGate := #[
  ⟨[14,13,11,10],0x3188,0x9d00400110400500200000000000200200000000000000000000d800900030,283⟩,
  ⟨[14,13,11,11],0x3147,0xa000400400400500100000000000000000000000000000c000840030,284⟩,
  ⟨[14,13,12,8],0x4189,0xa100400500110300400100000000006f00200000000000000000000000e4009c0030,285⟩,
  ⟨[14,13,12,9],0x3148,0x10200400110100500000000000000200000000000000000000cc00900030,286⟩,
  ⟨[14,13,12,10],0x3147,0xa000400400400500100000000200200000000000000000c000840030,287⟩,
  ⟨[14,13,12,11],0x1107,0x400400500000000200000000000000000000b400840030,288⟩,
  ⟨[14,13,12,12],0x1107,0x5610000400100000200200000000000000000b400840030,289⟩,
  ⟨[14,13,13,8],0x3148,0x9c00400100500100000000000000200000000000000000000cc00900030,290⟩,
  ⟨[14,13,13,9],0x3147,0x9b00400400400500100000000000000000000000000000c000840030,291⟩,
  ⟨[14,13,13,10],0x1107,0x400400100000000200000000000000000000b400840030,292⟩,
  ⟨[14,13,13,11],0x1107,0x5600400500100000200000000000000000000b400840030,293⟩,
  ⟨[14,13,13,12],0x1107,0x9a09900400500009f00200000000000000000b400840030,294⟩,
  ⟨[14,13,13,13],0x5,0x20000000000000010,295⟩,
  ⟨[14,14,10,10],0x3188,0xff00400109e00500100000000000200200000000000000000000d800900030,296⟩,
  ⟨[14,14,11,9],0x3148,0x9d00400100500200000000000000200000000000000000000cc00900030,297⟩,
  ⟨[14,14,11,10],0x3147,0x9800400400400500100000000000000000000000000000c000840030,298⟩]
def gateData64 : Array RowGate := #[
  ⟨[14,14,11,11],0x1107,0x400500200000000200000000000000000000b400840030,299⟩,
  ⟨[14,14,12,8],0x3148,0x9c00400100500100000000000000200000000000000000000cc00900030,300⟩,
  ⟨[14,14,12,9],0x3147,0x9b00400400400500100000000000000000000000000000c000840030,301⟩,
  ⟨[14,14,12,10],0x1107,0x400500100000000200000000000000000000b400840030,302⟩,
  ⟨[14,14,12,11],0x1107,0x5600400500100000200000000000000000000b400840030,303⟩,
  ⟨[14,14,12,12],0x1107,0x9a09900400500000200200000000000000000b400840030,304⟩,
  ⟨[14,14,13,8],0x3147,0x9800400400400500100000000000000000000000000000c000840030,305⟩,
  ⟨[14,14,13,9],0x1107,0x400400500000000000000000000000000000b400840030,306⟩,
  ⟨[14,14,13,10],0x1107,0x5600400500100000200000000000000000000b400840030,307⟩,
  ⟨[14,14,13,11],0x1107,0x7509700400000000200200000000000000000b400840030,308⟩,
  ⟨[14,14,13,12],0x5,0x10,309⟩,
  ⟨[14,14,13,13],0x5,0x20000000000000010,310⟩,
  ⟨[14,14,14,7],0x3147,0xfe00400400400500100000000000000000000000000000c000840030,311⟩,
  ⟨[14,14,14,8],0x1107,0x400500200000000000000000000000000000b400840030,312⟩,
  ⟨[14,14,14,9],0x1107,0x560fd00400100000200000000000000000000b400840030,313⟩,
  ⟨[14,14,14,10],0x1107,0x7509700400000000200200000000000000000b400840030,314⟩]
def gateData65 : Array RowGate := #[
  ⟨[14,14,14,11],0x1107,0xfc0fb0fa0010000f900200000000000000000b400840030,315⟩,
  ⟨[14,14,14,12],0x5,0x20000000000000010,316⟩,
  ⟨[14,14,14,13],0x5,0x20000000000000010,317⟩,
  ⟨[14,14,14,14],0x85,0xf8004002002000000000005c0020,318⟩,
  ⟨[14,15,13,13],0x85,0xf7004002000000000000005c0020,333⟩,
  ⟨[15,10,10,10],0x441ca,0x4004001001000005002001000000000000002002000000000000000000000000013c010c00b80040,267⟩,
  ⟨[15,11,10,10],0x4189,0x400400100100500200000000000000200200000000000000000000000e4009c0030,268⟩,
  ⟨[15,11,11,9],0x4189,0x400400100100400500100000000000200000000000000000000000000e4009c0030,269⟩,
  ⟨[15,11,11,10],0x4189,0x960040040010040050000000000000f600200000000000000000000000e4009c0030,270⟩,
  ⟨[15,11,11,11],0x3148,0x400400100400100000000000200200000000000000000000cc00900030,271⟩,
  ⟨[15,12,10,10],0x4189,0x9600400400100500200000000000000200200000000000000000000000e4009c0030,272⟩,
  ⟨[15,12,11,9],0x4189,0x400400500100400500200000000000200000000000000000000000000e4009c0030,273⟩,
  ⟨[15,12,11,10],0x3148,0x400400100500100000000000200000000000000000000000cc00900030,274⟩,
  ⟨[15,12,11,11],0x3147,0xf500400400400500100000000200000000000000000000c000840030,275⟩,
  ⟨[15,12,12,8],0x4189,0x400400500100400100000000000000200200000000000000000000000e4009c0030,276⟩,
  ⟨[15,12,12,9],0x3148,0x400400100400100000000000200000000000000000000000cc00900030,277⟩]
def gateData66 : Array RowGate := #[
  ⟨[15,12,12,10],0x3147,0xf400400400400500000000000200000000000000000000c000840030,278⟩,
  ⟨[15,12,12,11],0x1107,0x400400200000000200000000000000000000b400840030,279⟩,
  ⟨[15,12,12,12],0x1107,0xf30f20050010000f100200000000000000000b400840030,280⟩,
  ⟨[15,13,10,10],0x3148,0x400400100500100000000000200200000000000000000000cc00900030,281⟩,
  ⟨[15,13,11,9],0x4188,0xf000400400109100400100000000000200000000000000000000000d800900030,282⟩,
  ⟨[15,13,11,10],0x3147,0x9500400400400500000000000200000000000000000000c000840030,283⟩,
  ⟨[15,13,11,11],0x1107,0x400400100000000200000000000000000000b400840030,284⟩,
  ⟨[15,13,12,8],0x3148,0x400400100400100000000000200000000000000000000000cc00900030,285⟩,
  ⟨[15,13,12,9],0x3147,0xef0040040ee00400000000000200000000000000000000c000840030,286⟩,
  ⟨[15,13,12,10],0x1107,0x400400100000000200200000000000000000b400840030,287⟩,
  ⟨[15,13,12,11],0x1107,0x5509300500000000200200000000000000000b400840030,288⟩,
  ⟨[15,13,12,12],0x6,0x20020000000000000010,289⟩,
  ⟨[15,13,13,8],0x3147,0x9400400400400100000000000200000000000000000000c000840030,290⟩,
  ⟨[15,13,13,9],0x1107,0x400400100000000200000000000000000000b400840030,291⟩,
  ⟨[15,13,13,10],0x1107,0x550ed00100000000200200000000000000000b400840030,292⟩,
  ⟨[15,13,13,11],0x6,0x20000000000000000010,293⟩]
def gateData67 : Array RowGate := #[
  ⟨[15,13,13,12],0x5,0x20000000000000010,294⟩,
  ⟨[15,13,13,13],0x5,0x20000000000000010,295⟩,
  ⟨[15,14,10,10],0x3147,0xec00400400400100000000000200000000000000000000c000840030,296⟩,
  ⟨[15,14,11,9],0x3147,0x9500400400400500000000000200000000000000000000c000840030,297⟩,
  ⟨[15,14,11,10],0x1107,0x400400100000000200000000000000000000b400840030,298⟩,
  ⟨[15,14,11,11],0x1107,0x5500500200000000200200000000000000000b400840030,299⟩,
  ⟨[15,14,12,8],0x3147,0x9400400400400100000000000200000000000000000000c000840030,300⟩,
  ⟨[15,14,12,9],0x1107,0x400400100000000200000000000000000000b400840030,301⟩,
  ⟨[15,14,12,10],0x1107,0x5500500100000000200200000000000000000b400840030,302⟩,
  ⟨[15,14,12,11],0x6,0x20000000000000000010,303⟩,
  ⟨[15,14,12,12],0x5,0x20000000000000010,304⟩,
  ⟨[15,14,13,8],0x1107,0x400400100000000200000000000000000000b400840030,305⟩,
  ⟨[15,14,13,9],0x1107,0x5509300500000000200000000000000000000b400840030,306⟩,
  ⟨[15,14,13,10],0x6,0x20000000000000000010,307⟩,
  ⟨[15,14,13,11],0x5,0x20000000000000010,308⟩,
  ⟨[15,14,13,12],0x5,0x10,309⟩]
def gateData68 : Array RowGate := #[
  ⟨[15,14,13,13],0x5,0x20000000000000010,310⟩,
  ⟨[15,14,14,7],0x3147,0xeb0920040ea00400100000000200000000000000000000c000840030,311⟩,
  ⟨[15,14,14,8],0x1107,0x5500500200000000200000000000000000000b400840030,312⟩,
  ⟨[15,14,14,9],0x6,0x20000000000000000010,313⟩,
  ⟨[15,14,14,10],0x5,0x20000000000000010,314⟩,
  ⟨[15,14,14,11],0x5,0x10,315⟩,
  ⟨[15,14,14,12],0x5,0x20000000000000010,316⟩,
  ⟨[15,14,14,13],0x5,0x20000000000000010,317⟩,
  ⟨[15,14,14,14],0x4,0x20000000000010,318⟩,
  ⟨[15,15,10,10],0x1107,0x400200100000000200000000000000000000b400840030,319⟩,
  ⟨[15,15,11,9],0x3147,0xe909200409100400100000000200000000000000000000c000840030,320⟩,
  ⟨[15,15,11,10],0x1107,0x5500500200000000200200000000000000000b400840030,321⟩,
  ⟨[15,15,11,11],0x6,0x20000000000000000010,322⟩,
  ⟨[15,15,12,8],0x1107,0x400400100000000200000000000000000000b400840030,323⟩,
  ⟨[15,15,12,9],0x1107,0x550e800500000000200200000000000000000b400840030,324⟩,
  ⟨[15,15,12,10],0x6,0x20000000000000000010,325⟩]
def gateData69 : Array RowGate := #[
  ⟨[15,15,12,11],0x5,0x10,326⟩,
  ⟨[15,15,12,12],0x5,0x20000000000000010,327⟩,
  ⟨[15,15,13,8],0x1107,0x5500500200000000200000000000000000000b400840030,328⟩,
  ⟨[15,15,13,9],0x6,0x20000000000000000010,329⟩,
  ⟨[15,15,13,10],0x5,0x20000000000000010,330⟩,
  ⟨[15,15,13,11],0x5,0x10,331⟩,
  ⟨[15,15,13,12],0x5,0x20000000000000010,332⟩,
  ⟨[15,15,13,13],0x5,0x20000000000000010,333⟩,
  ⟨[15,15,14,7],0x1107,0x5500500200000000200000000000000000000b400840030,334⟩,
  ⟨[15,15,14,8],0x6,0x20000000000000000010,335⟩,
  ⟨[15,15,14,9],0x5,0x10,336⟩,
  ⟨[15,15,14,10],0x5,0x10,337⟩,
  ⟨[15,15,14,11],0x5,0x10,338⟩,
  ⟨[15,15,14,12],0x5,0x20000000000000010,339⟩,
  ⟨[15,15,14,13],0x4,0x20000000000010,340⟩,
  ⟨[15,15,14,14],0x4,0x20000000000010,341⟩]
def gateData70 : Array RowGate := #[
  ⟨[15,15,15,7],0x6,0x20000000000000000010,342⟩,
  ⟨[15,15,15,8],0x5,0x10,343⟩,
  ⟨[15,15,15,9],0x5,0x10,344⟩,
  ⟨[15,15,15,10],0x5,0x20000000000000010,345⟩,
  ⟨[15,15,15,11],0x5,0x20000000000000010,346⟩,
  ⟨[15,15,15,12],0x4,0x10,347⟩,
  ⟨[15,15,15,13],0x4,0x20000000000010,348⟩,
  ⟨[15,15,15,14],0x4,0x20000000000010,349⟩,
  ⟨[15,15,15,15],0x4,0x20000000000010,350⟩,
  ⟨[15,17,17,16],0x3,0x20000000010,447⟩,
  ⟨[16,10,10,10],0x4189,0x400100100000500100000000000000200200000000000000000000000e4009c0030,267⟩,
  ⟨[16,11,10,10],0x4188,0xe700400100100400200000000000000200200000000000000000000d800900030,268⟩,
  ⟨[16,11,11,9],0x4188,0xe60040010010e500400100000000000200000000000000000000000d800900030,269⟩,
  ⟨[16,11,11,10],0x2148,0x40010050010000000000e400200000000000000000000cc00900030,270⟩,
  ⟨[16,11,11,11],0x6,0x10,271⟩,
  ⟨[16,12,10,10],0x2148,0x400100200100000000000200200000000000000000000cc00900030,272⟩]
def gateData71 : Array RowGate := #[
  ⟨[16,12,11,9],0x2148,0x500100500200000000000000000000000000000000000cc00900030,273⟩,
  ⟨[16,12,11,10],0x6,0x10,274⟩,
  ⟨[16,12,11,11],0x6,0x10,275⟩,
  ⟨[16,12,12,8],0x3188,0x40050010e300500100000000000200200000000000000000000d800900030,276⟩,
  ⟨[16,12,12,9],0x6,0x10,277⟩,
  ⟨[16,12,12,10],0x6,0x10,278⟩,
  ⟨[16,12,12,11],0x6,0x10,279⟩,
  ⟨[16,12,12,12],0x6,0x20000000000000000010,280⟩,
  ⟨[16,13,10,10],0x6,0x10,281⟩,
  ⟨[16,13,11,9],0x6,0x10,282⟩,
  ⟨[16,13,11,10],0x6,0x10,283⟩,
  ⟨[16,13,11,11],0x6,0x10,284⟩,
  ⟨[16,13,12,8],0x6,0x10,285⟩,
  ⟨[16,13,12,9],0x6,0x10,286⟩,
  ⟨[16,13,12,10],0x6,0x20000000000000000010,287⟩,
  ⟨[16,13,12,11],0x6,0x20000000000000000010,288⟩]
def gateData72 : Array RowGate := #[
  ⟨[16,13,12,12],0x5,0x20000000000000010,289⟩,
  ⟨[16,13,13,8],0x6,0x10,290⟩,
  ⟨[16,13,13,9],0x6,0x10,291⟩,
  ⟨[16,13,13,10],0x6,0x20000000000000000010,292⟩,
  ⟨[16,13,13,11],0x5,0x10,293⟩,
  ⟨[16,13,13,12],0x5,0x20000000000000010,294⟩,
  ⟨[16,13,13,13],0x5,0x20000000000000010,295⟩,
  ⟨[16,14,10,10],0x6,0x10,296⟩,
  ⟨[16,14,11,9],0x6,0x10,297⟩,
  ⟨[16,14,11,10],0x6,0x10,298⟩,
  ⟨[16,14,11,11],0x6,0x20000000000000000010,299⟩,
  ⟨[16,14,12,8],0x6,0x10,300⟩,
  ⟨[16,14,12,9],0x6,0x10,301⟩,
  ⟨[16,14,12,10],0x6,0x20000000000000000010,302⟩,
  ⟨[16,14,12,11],0x5,0x10,303⟩,
  ⟨[16,14,12,12],0x5,0x20000000000000010,304⟩]
def gateData73 : Array RowGate := #[
  ⟨[16,14,13,8],0x6,0x10,305⟩,
  ⟨[16,14,13,9],0x6,0x10,306⟩,
  ⟨[16,14,13,10],0x5,0x10,307⟩,
  ⟨[16,14,13,11],0x5,0x20000000000000010,308⟩,
  ⟨[16,14,13,12],0x5,0x20000000000000010,309⟩,
  ⟨[16,14,13,13],0x5,0x20000000000000010,310⟩,
  ⟨[16,14,14,7],0x6,0x10,311⟩,
  ⟨[16,14,14,8],0x6,0x10,312⟩,
  ⟨[16,14,14,9],0x5,0x10,313⟩,
  ⟨[16,14,14,10],0x5,0x20000000000000010,314⟩,
  ⟨[16,14,14,11],0x5,0x20000000000000010,315⟩,
  ⟨[16,14,14,12],0x5,0x20000000000000010,316⟩,
  ⟨[16,14,14,13],0x4,0x20000000000010,317⟩,
  ⟨[16,14,14,14],0x4,0x20000000000010,318⟩,
  ⟨[16,15,10,10],0x6,0x10,319⟩,
  ⟨[16,15,11,9],0x6,0x10,320⟩]
def gateData74 : Array RowGate := #[
  ⟨[16,15,11,10],0x6,0x20000000000000000010,321⟩,
  ⟨[16,15,11,11],0x5,0x10,322⟩,
  ⟨[16,15,12,8],0x6,0x10,323⟩,
  ⟨[16,15,12,9],0x6,0x20000000000000000010,324⟩,
  ⟨[16,15,12,10],0x5,0x10,325⟩,
  ⟨[16,15,12,11],0x5,0x10,326⟩,
  ⟨[16,15,12,12],0x5,0x20000000000000010,327⟩,
  ⟨[16,15,13,8],0x6,0x10,328⟩,
  ⟨[16,15,13,9],0x5,0x10,329⟩,
  ⟨[16,15,13,10],0x5,0x20000000000000010,330⟩,
  ⟨[16,15,13,11],0x5,0x20000000000000010,331⟩,
  ⟨[16,15,13,12],0x5,0x20000000000000010,332⟩,
  ⟨[16,15,13,13],0x4,0x20000000000010,333⟩,
  ⟨[16,15,14,7],0x6,0x10,334⟩,
  ⟨[16,15,14,8],0x5,0x10,335⟩,
  ⟨[16,15,14,9],0x5,0x10,336⟩]
def gateData75 : Array RowGate := #[
  ⟨[16,15,14,10],0x5,0x20000000000000010,337⟩,
  ⟨[16,15,14,11],0x5,0x20000000000000010,338⟩,
  ⟨[16,15,14,12],0x4,0x20000000000010,339⟩,
  ⟨[16,15,14,13],0x4,0x20000000000010,340⟩,
  ⟨[16,15,14,14],0x4,0x20000000000010,341⟩,
  ⟨[16,15,15,7],0x5,0x10,342⟩,
  ⟨[16,15,15,8],0x5,0x10,343⟩,
  ⟨[16,15,15,9],0x5,0x20000000000000010,344⟩,
  ⟨[16,15,15,10],0x5,0x20000000000000010,345⟩,
  ⟨[16,15,15,11],0x4,0x10,346⟩,
  ⟨[16,15,15,12],0x4,0x10,347⟩,
  ⟨[16,15,15,13],0x4,0x20000000000010,348⟩,
  ⟨[16,15,15,14],0x4,0x20000000000010,349⟩,
  ⟨[16,15,15,15],0x4,0x20000000000010,350⟩,
  ⟨[16,16,10,10],0x6,0x20000000000000000010,351⟩,
  ⟨[16,16,11,9],0x6,0x10,352⟩]
def gateData76 : Array RowGate := #[
  ⟨[16,16,11,10],0x5,0x10,353⟩,
  ⟨[16,16,11,11],0x5,0x10,354⟩,
  ⟨[16,16,12,8],0x6,0x10,355⟩,
  ⟨[16,16,12,9],0x5,0x10,356⟩,
  ⟨[16,16,12,10],0x5,0x10,357⟩,
  ⟨[16,16,12,11],0x5,0x20000000000000010,358⟩,
  ⟨[16,16,12,12],0x5,0x20000000000000010,359⟩,
  ⟨[16,16,13,8],0x5,0x10,360⟩,
  ⟨[16,16,13,9],0x5,0x10,361⟩,
  ⟨[16,16,13,10],0x5,0x20000000000000010,362⟩,
  ⟨[16,16,13,11],0x5,0x20000000000000010,363⟩,
  ⟨[16,16,13,12],0x4,0x20000000000010,364⟩,
  ⟨[16,16,13,13],0x4,0x10,365⟩,
  ⟨[16,16,14,7],0x5,0x10,366⟩,
  ⟨[16,16,14,8],0x5,0x10,367⟩,
  ⟨[16,16,14,9],0x5,0x20000000000000010,368⟩]
def gateData77 : Array RowGate := #[
  ⟨[16,16,14,10],0x5,0x20000000000000010,369⟩,
  ⟨[16,16,14,11],0x4,0x20000000000010,370⟩,
  ⟨[16,16,14,12],0x4,0x10,371⟩,
  ⟨[16,16,14,13],0x4,0x20000000000010,372⟩,
  ⟨[16,16,14,14],0x4,0x20000000000010,373⟩,
  ⟨[16,16,15,7],0x5,0x10,374⟩,
  ⟨[16,16,15,8],0x5,0x20000000000000010,375⟩,
  ⟨[16,16,15,9],0x5,0x20000000000000010,376⟩,
  ⟨[16,16,15,10],0x4,0x20000000000010,377⟩,
  ⟨[16,16,15,11],0x4,0x10,378⟩,
  ⟨[16,16,15,12],0x4,0x20000000000010,379⟩,
  ⟨[16,16,15,13],0x4,0x20000000000010,380⟩,
  ⟨[16,16,15,14],0x4,0x20020000000010,381⟩,
  ⟨[16,16,15,15],0x4,0x20020000000010,382⟩,
  ⟨[16,16,16,6],0x5,0x10,383⟩,
  ⟨[16,16,16,7],0x5,0x10,384⟩]
def gateData78 : Array RowGate := #[
  ⟨[16,16,16,8],0x5,0x20000000000000010,385⟩,
  ⟨[16,16,16,9],0x4,0x20000000000010,386⟩,
  ⟨[16,16,16,10],0x4,0x10,387⟩,
  ⟨[16,16,16,11],0x4,0x20000000000010,388⟩,
  ⟨[16,16,16,12],0x4,0x20000000000010,389⟩,
  ⟨[16,16,16,13],0x4,0x20000000000010,390⟩,
  ⟨[16,16,16,14],0x4,0x20020000000010,391⟩,
  ⟨[16,16,16,15],0x3,0x20000000010,392⟩,
  ⟨[16,16,16,16],0x3,0x230000000010,393⟩,
  ⟨[17,10,10,10],0x7,0x10,267⟩,
  ⟨[17,11,10,10],0x7,0x20000000000000000000010,268⟩,
  ⟨[17,11,11,9],0x7,0x10,269⟩,
  ⟨[17,11,11,10],0x6,0x10,270⟩,
  ⟨[17,11,11,11],0x6,0x10,271⟩,
  ⟨[17,12,10,10],0x6,0x10,272⟩,
  ⟨[17,12,11,9],0x6,0x10,273⟩]
def gateData79 : Array RowGate := #[
  ⟨[17,12,11,10],0x6,0x10,274⟩,
  ⟨[17,12,11,11],0x6,0x20000000000000000010,275⟩,
  ⟨[17,12,12,8],0x6,0x10,276⟩,
  ⟨[17,12,12,9],0x6,0x10,277⟩,
  ⟨[17,12,12,10],0x6,0x20000000000000000010,278⟩,
  ⟨[17,12,12,11],0x6,0x10,279⟩,
  ⟨[17,12,12,12],0x5,0x10,280⟩,
  ⟨[17,13,10,10],0x6,0x10,281⟩,
  ⟨[17,13,11,9],0x6,0x10,282⟩,
  ⟨[17,13,11,10],0x6,0x20000000000000000010,283⟩,
  ⟨[17,13,11,11],0x6,0x10,284⟩,
  ⟨[17,13,12,8],0x6,0x10,285⟩,
  ⟨[17,13,12,9],0x6,0x10,286⟩,
  ⟨[17,13,12,10],0x6,0x20000000000000000010,287⟩,
  ⟨[17,13,12,11],0x5,0x10,288⟩,
  ⟨[17,13,12,12],0x5,0x20000000000000010,289⟩]
def gateData80 : Array RowGate := #[
  ⟨[17,13,13,8],0x6,0x10,290⟩,
  ⟨[17,13,13,9],0x6,0x10,291⟩,
  ⟨[17,13,13,10],0x5,0x10,292⟩,
  ⟨[17,13,13,11],0x5,0x10,293⟩,
  ⟨[17,13,13,12],0x5,0x20000000000000010,294⟩,
  ⟨[17,13,13,13],0x5,0x20000000000000010,295⟩,
  ⟨[17,14,10,10],0x6,0x20000000000000000010,296⟩,
  ⟨[17,14,11,9],0x6,0x10,297⟩,
  ⟨[17,14,11,10],0x6,0x10,298⟩,
  ⟨[17,14,11,11],0x5,0x10,299⟩,
  ⟨[17,14,12,8],0x6,0x10,300⟩,
  ⟨[17,14,12,9],0x6,0x10,301⟩,
  ⟨[17,14,12,10],0x5,0x10,302⟩,
  ⟨[17,14,12,11],0x5,0x10,303⟩,
  ⟨[17,14,12,12],0x5,0x20000000000000010,304⟩,
  ⟨[17,14,13,8],0x6,0x10,305⟩]
def gateData81 : Array RowGate := #[
  ⟨[17,14,13,9],0x5,0x10,306⟩,
  ⟨[17,14,13,10],0x5,0x10,307⟩,
  ⟨[17,14,13,11],0x5,0x20000000000000010,308⟩,
  ⟨[17,14,13,12],0x5,0x20000000000000010,309⟩,
  ⟨[17,14,13,13],0x4,0x10,310⟩,
  ⟨[17,14,14,7],0x6,0x10,311⟩,
  ⟨[17,14,14,8],0x5,0x10,312⟩,
  ⟨[17,14,14,9],0x5,0x10,313⟩,
  ⟨[17,14,14,10],0x5,0x20000000000000010,314⟩,
  ⟨[17,14,14,11],0x5,0x20000000000000010,315⟩,
  ⟨[17,14,14,12],0x4,0x10,316⟩,
  ⟨[17,14,14,13],0x4,0x20000000000010,317⟩,
  ⟨[17,14,14,14],0x4,0x20000000000010,318⟩,
  ⟨[17,15,10,10],0x6,0x10,319⟩,
  ⟨[17,15,11,9],0x6,0x10,320⟩,
  ⟨[17,15,11,10],0x5,0x10,321⟩]
def gateData82 : Array RowGate := #[
  ⟨[17,15,11,11],0x5,0x10,322⟩,
  ⟨[17,15,12,8],0x6,0x10,323⟩,
  ⟨[17,15,12,9],0x5,0x10,324⟩,
  ⟨[17,15,12,10],0x5,0x10,325⟩,
  ⟨[17,15,12,11],0x5,0x10,326⟩,
  ⟨[17,15,12,12],0x5,0x20000000000000010,327⟩,
  ⟨[17,15,13,8],0x5,0x10,328⟩,
  ⟨[17,15,13,9],0x5,0x10,329⟩,
  ⟨[17,15,13,10],0x5,0x20000000000000010,330⟩,
  ⟨[17,15,13,11],0x5,0x20000000000000010,331⟩,
  ⟨[17,15,13,12],0x4,0x10,332⟩,
  ⟨[17,15,13,13],0x4,0x20000000000010,333⟩,
  ⟨[17,15,14,7],0x5,0x10,334⟩,
  ⟨[17,15,14,8],0x5,0x10,335⟩,
  ⟨[17,15,14,9],0x5,0x10,336⟩,
  ⟨[17,15,14,10],0x5,0x20000000000000010,337⟩]
def gateData83 : Array RowGate := #[
  ⟨[17,15,14,11],0x4,0x10,338⟩,
  ⟨[17,15,14,12],0x4,0x20000000000010,339⟩,
  ⟨[17,15,14,13],0x4,0x20000000000010,340⟩,
  ⟨[17,15,14,14],0x4,0x20000000000010,341⟩,
  ⟨[17,15,15,7],0x5,0x10,342⟩,
  ⟨[17,15,15,8],0x5,0x10,343⟩,
  ⟨[17,15,15,9],0x5,0x20000000000000010,344⟩,
  ⟨[17,15,15,10],0x4,0x10,345⟩,
  ⟨[17,15,15,11],0x4,0x10,346⟩,
  ⟨[17,15,15,12],0x4,0x20000000000010,347⟩,
  ⟨[17,15,15,13],0x4,0x20000000000010,348⟩,
  ⟨[17,15,15,14],0x4,0x20000000000010,349⟩,
  ⟨[17,15,15,15],0x4,0x230000000000010,350⟩,
  ⟨[17,16,10,10],0x5,0x10,351⟩,
  ⟨[17,16,11,9],0x5,0x10,352⟩,
  ⟨[17,16,11,10],0x5,0x10,353⟩]
def gateData84 : Array RowGate := #[
  ⟨[17,16,11,11],0x5,0x10,354⟩,
  ⟨[17,16,12,8],0x5,0x10,355⟩,
  ⟨[17,16,12,9],0x5,0x10,356⟩,
  ⟨[17,16,12,10],0x5,0x10,357⟩,
  ⟨[17,16,12,11],0x5,0x20000000000000010,358⟩,
  ⟨[17,16,12,12],0x4,0x10,359⟩,
  ⟨[17,16,13,8],0x5,0x10,360⟩,
  ⟨[17,16,13,9],0x5,0x10,361⟩,
  ⟨[17,16,13,10],0x5,0x20000000000000010,362⟩,
  ⟨[17,16,13,11],0x4,0x10,363⟩,
  ⟨[17,16,13,12],0x4,0x20000000000010,364⟩,
  ⟨[17,16,13,13],0x4,0x20000000000010,365⟩,
  ⟨[17,16,14,7],0x5,0x10,366⟩,
  ⟨[17,16,14,8],0x5,0x10,367⟩,
  ⟨[17,16,14,9],0x5,0x20000000000000010,368⟩,
  ⟨[17,16,14,10],0x4,0x10,369⟩]
def gateData85 : Array RowGate := #[
  ⟨[17,16,14,11],0x4,0x20000000000010,370⟩,
  ⟨[17,16,14,12],0x4,0x20000000000010,371⟩,
  ⟨[17,16,14,13],0x4,0x20000000000010,372⟩,
  ⟨[17,16,14,14],0x4,0x20000000000010,373⟩,
  ⟨[17,16,15,7],0x5,0x10,374⟩,
  ⟨[17,16,15,8],0x5,0x20000000000000010,375⟩,
  ⟨[17,16,15,9],0x4,0x10,376⟩,
  ⟨[17,16,15,10],0x4,0x20000000000010,377⟩,
  ⟨[17,16,15,11],0x4,0x20000000000010,378⟩,
  ⟨[17,16,15,12],0x4,0x20000000000010,379⟩,
  ⟨[17,16,15,13],0x4,0x20000000000010,380⟩,
  ⟨[17,16,16,6],0x5,0x10,383⟩,
  ⟨[17,16,16,7],0x5,0x10,384⟩,
  ⟨[17,16,16,8],0x4,0x10,385⟩,
  ⟨[17,16,16,9],0x4,0x20000000000010,386⟩,
  ⟨[17,16,16,10],0x4,0x20000000000010,387⟩]
def gateData86 : Array RowGate := #[
  ⟨[17,16,16,11],0x4,0x20000000000010,388⟩,
  ⟨[17,16,16,12],0x4,0x20000000000010,389⟩,
  ⟨[17,16,16,13],0x4,0x20000000000010,390⟩,
  ⟨[17,17,10,10],0x5,0x10,394⟩,
  ⟨[17,17,11,9],0x5,0x10,395⟩,
  ⟨[17,17,11,10],0x5,0x10,396⟩,
  ⟨[17,17,11,11],0x5,0x20000000000000010,397⟩,
  ⟨[17,17,12,8],0x5,0x10,398⟩,
  ⟨[17,17,12,9],0x5,0x10,399⟩,
  ⟨[17,17,12,10],0x5,0x20000000000000010,400⟩,
  ⟨[17,17,12,11],0x4,0x10,401⟩,
  ⟨[17,17,12,12],0x4,0x20000000000010,402⟩,
  ⟨[17,17,13,8],0x5,0x10,403⟩,
  ⟨[17,17,13,9],0x5,0x10,404⟩,
  ⟨[17,17,13,10],0x4,0x10,405⟩,
  ⟨[17,17,13,11],0x4,0x10,406⟩]
def gateData87 : Array RowGate := #[
  ⟨[17,17,13,12],0x4,0x20000000000010,407⟩,
  ⟨[17,17,13,13],0x4,0x20000000000010,408⟩,
  ⟨[17,17,14,7],0x5,0x10,409⟩,
  ⟨[17,17,14,8],0x5,0x10,410⟩,
  ⟨[17,17,14,9],0x4,0x10,411⟩,
  ⟨[17,17,14,10],0x4,0x10,412⟩,
  ⟨[17,17,14,11],0x4,0x20000000000010,413⟩,
  ⟨[17,17,14,12],0x4,0x10,414⟩,
  ⟨[17,17,14,13],0x4,0x20000000000010,415⟩,
  ⟨[17,17,14,14],0x4,0x230000000000010,416⟩,
  ⟨[17,17,15,7],0x5,0x10,417⟩,
  ⟨[17,17,15,8],0x4,0x10,418⟩,
  ⟨[17,17,15,9],0x4,0x10,419⟩,
  ⟨[17,17,15,10],0x4,0x20000000000010,420⟩,
  ⟨[17,17,15,11],0x4,0x10,421⟩,
  ⟨[17,17,15,12],0x4,0x20000000000010,422⟩]
def gateData88 : Array RowGate := #[
  ⟨[17,17,15,13],0x4,0x20000000000010,423⟩,
  ⟨[17,17,16,6],0x5,0x10,426⟩,
  ⟨[17,17,16,7],0x4,0x10,427⟩,
  ⟨[17,17,16,8],0x4,0x10,428⟩,
  ⟨[17,17,16,9],0x4,0x20000000000010,429⟩,
  ⟨[17,17,16,10],0x4,0x10,430⟩,
  ⟨[17,17,16,11],0x4,0x20000000000010,431⟩,
  ⟨[17,17,16,12],0x4,0x20000000000010,432⟩,
  ⟨[17,17,17,6],0x4,0x10,437⟩,
  ⟨[17,17,17,7],0x4,0x10,438⟩,
  ⟨[17,17,17,8],0x4,0x20000000000010,439⟩,
  ⟨[17,17,17,9],0x4,0x10,440⟩,
  ⟨[17,17,17,10],0x4,0x20000000000010,441⟩,
  ⟨[17,17,17,11],0x4,0x20000000000010,442⟩,
  ⟨[18,10,10,10],0x7,0x10,267⟩,
  ⟨[18,11,10,10],0x6,0x10,268⟩]
def gateData89 : Array RowGate := #[
  ⟨[18,11,11,9],0x6,0x10,269⟩,
  ⟨[18,11,11,10],0x6,0x10,270⟩,
  ⟨[18,11,11,11],0x6,0x10,271⟩,
  ⟨[18,12,10,10],0x6,0x10,272⟩,
  ⟨[18,12,11,9],0x6,0x10,273⟩,
  ⟨[18,12,11,10],0x6,0x10,274⟩,
  ⟨[18,12,11,11],0x6,0x20000000000000000010,275⟩,
  ⟨[18,12,12,8],0x6,0x10,276⟩,
  ⟨[18,12,12,9],0x6,0x10,277⟩,
  ⟨[18,12,12,10],0x6,0x20000000000000000010,278⟩,
  ⟨[18,12,12,11],0x5,0x10,279⟩,
  ⟨[18,12,12,12],0x5,0x20000000000000010,280⟩,
  ⟨[18,13,10,10],0x6,0x10,281⟩,
  ⟨[18,13,11,9],0x6,0x10,282⟩,
  ⟨[18,13,11,10],0x6,0x20000000000000000010,283⟩,
  ⟨[18,13,11,11],0x5,0x10,284⟩]
def gateData90 : Array RowGate := #[
  ⟨[18,13,12,8],0x6,0x10,285⟩,
  ⟨[18,13,12,9],0x6,0x10,286⟩,
  ⟨[18,13,12,10],0x5,0x10,287⟩,
  ⟨[18,13,12,11],0x5,0x10,288⟩,
  ⟨[18,13,12,12],0x5,0x20000000000000010,289⟩,
  ⟨[18,13,13,8],0x6,0x10,290⟩,
  ⟨[18,13,13,9],0x5,0x10,291⟩,
  ⟨[18,13,13,10],0x5,0x20000000000000010,292⟩,
  ⟨[18,13,13,11],0x5,0x10,293⟩,
  ⟨[18,13,13,12],0x5,0x20000000000000010,294⟩,
  ⟨[18,13,13,13],0x4,0x10,295⟩,
  ⟨[18,14,10,10],0x6,0x20000000000000000010,296⟩,
  ⟨[18,14,11,9],0x6,0x10,297⟩,
  ⟨[18,14,11,10],0x5,0x10,298⟩,
  ⟨[18,14,11,11],0x5,0x10,299⟩,
  ⟨[18,14,12,8],0x6,0x10,300⟩]
def gateData91 : Array RowGate := #[
  ⟨[18,14,12,9],0x5,0x10,301⟩,
  ⟨[18,14,12,10],0x5,0x10,302⟩,
  ⟨[18,14,12,11],0x5,0x10,303⟩,
  ⟨[18,14,12,12],0x5,0x20000000000000010,304⟩,
  ⟨[18,14,13,8],0x5,0x10,305⟩,
  ⟨[18,14,13,9],0x5,0x10,306⟩,
  ⟨[18,14,13,10],0x5,0x10,307⟩,
  ⟨[18,14,13,11],0x5,0x20000000000000010,308⟩,
  ⟨[18,14,13,12],0x4,0x10,309⟩,
  ⟨[18,14,13,13],0x4,0x10,310⟩,
  ⟨[18,14,14,7],0x5,0x10,311⟩,
  ⟨[18,14,14,8],0x5,0x10,312⟩,
  ⟨[18,14,14,9],0x5,0x10,313⟩,
  ⟨[18,14,14,10],0x5,0x20000000000000010,314⟩,
  ⟨[18,14,14,11],0x4,0x10,315⟩,
  ⟨[18,14,14,12],0x4,0x10,316⟩]
def gateData92 : Array RowGate := #[
  ⟨[18,14,14,13],0x4,0x20000000000010,317⟩,
  ⟨[18,14,14,14],0x4,0x20000000000010,318⟩,
  ⟨[18,15,10,10],0x5,0x10,319⟩,
  ⟨[18,15,11,9],0x5,0x10,320⟩,
  ⟨[18,15,11,10],0x5,0x10,321⟩,
  ⟨[18,15,11,11],0x5,0x10,322⟩,
  ⟨[18,15,12,8],0x5,0x10,323⟩,
  ⟨[18,15,12,9],0x5,0x10,324⟩,
  ⟨[18,15,12,10],0x5,0x10,325⟩,
  ⟨[18,15,12,11],0x5,0x10,326⟩,
  ⟨[18,15,12,12],0x4,0x10,327⟩,
  ⟨[18,15,13,8],0x5,0x10,328⟩,
  ⟨[18,15,13,9],0x5,0x10,329⟩,
  ⟨[18,15,13,10],0x5,0x20000000000000010,330⟩,
  ⟨[18,15,13,11],0x4,0x10,331⟩,
  ⟨[18,15,13,12],0x4,0x10,332⟩]
def gateData93 : Array RowGate := #[
  ⟨[18,15,13,13],0x4,0x20000000000010,333⟩,
  ⟨[18,15,14,7],0x5,0x10,334⟩,
  ⟨[18,15,14,8],0x5,0x10,335⟩,
  ⟨[18,15,14,9],0x5,0x10,336⟩,
  ⟨[18,15,14,10],0x4,0x10,337⟩,
  ⟨[18,15,14,11],0x4,0x10,338⟩,
  ⟨[18,15,14,12],0x4,0x20000000000010,339⟩,
  ⟨[18,15,14,13],0x4,0x20000000000010,340⟩,
  ⟨[18,15,15,7],0x5,0x10,342⟩,
  ⟨[18,15,15,8],0x5,0x10,343⟩,
  ⟨[18,15,15,9],0x4,0x10,344⟩,
  ⟨[18,15,15,10],0x4,0x10,345⟩,
  ⟨[18,15,15,11],0x4,0x10,346⟩,
  ⟨[18,15,15,12],0x4,0x20000000000010,347⟩,
  ⟨[18,16,10,10],0x5,0x10,351⟩,
  ⟨[18,16,11,9],0x5,0x10,352⟩]
def gateData94 : Array RowGate := #[
  ⟨[18,16,11,10],0x5,0x10,353⟩,
  ⟨[18,16,11,11],0x5,0x10,354⟩,
  ⟨[18,16,12,8],0x5,0x10,355⟩,
  ⟨[18,16,12,9],0x5,0x10,356⟩,
  ⟨[18,16,12,10],0x5,0x10,357⟩,
  ⟨[18,16,12,11],0x4,0x10,358⟩,
  ⟨[18,16,12,12],0x4,0x10,359⟩,
  ⟨[18,16,13,8],0x5,0x10,360⟩,
  ⟨[18,16,13,9],0x5,0x10,361⟩,
  ⟨[18,16,13,10],0x4,0x10,362⟩,
  ⟨[18,16,13,11],0x4,0x10,363⟩,
  ⟨[18,16,13,12],0x4,0x20000000000010,364⟩,
  ⟨[18,16,13,13],0x4,0x20000000000010,365⟩,
  ⟨[18,16,14,7],0x5,0x10,366⟩,
  ⟨[18,16,14,8],0x5,0x10,367⟩,
  ⟨[18,16,14,9],0x4,0x10,368⟩]
def gateData95 : Array RowGate := #[
  ⟨[18,16,14,10],0x4,0x10,369⟩,
  ⟨[18,16,14,11],0x4,0x20000000000010,370⟩,
  ⟨[18,16,14,12],0x4,0x20000000000010,371⟩,
  ⟨[18,16,15,7],0x5,0x10,374⟩,
  ⟨[18,16,15,8],0x4,0x10,375⟩,
  ⟨[18,16,15,9],0x4,0x10,376⟩,
  ⟨[18,16,15,10],0x4,0x20000000000010,377⟩,
  ⟨[18,16,15,11],0x4,0x20000000000010,378⟩,
  ⟨[18,16,16,6],0x5,0x10,383⟩,
  ⟨[18,16,16,7],0x4,0x10,384⟩,
  ⟨[18,16,16,8],0x4,0x10,385⟩,
  ⟨[18,16,16,9],0x4,0x20000000000010,386⟩,
  ⟨[18,16,16,10],0x4,0x20000000000010,387⟩,
  ⟨[18,17,10,10],0x5,0x10,394⟩,
  ⟨[18,17,11,9],0x5,0x10,395⟩,
  ⟨[18,17,11,10],0x5,0x10,396⟩]
def gateData96 : Array RowGate := #[
  ⟨[18,17,11,11],0x4,0x10,397⟩,
  ⟨[18,17,12,8],0x5,0x10,398⟩,
  ⟨[18,17,12,9],0x5,0x10,399⟩,
  ⟨[18,17,12,10],0x4,0x10,400⟩,
  ⟨[18,17,12,11],0x4,0x10,401⟩,
  ⟨[18,17,12,12],0x4,0x20000000000010,402⟩,
  ⟨[18,17,13,8],0x5,0x10,403⟩,
  ⟨[18,17,13,9],0x4,0x10,404⟩,
  ⟨[18,17,13,10],0x4,0x10,405⟩,
  ⟨[18,17,13,11],0x4,0x10,406⟩,
  ⟨[18,17,13,12],0x4,0x20000000000010,407⟩,
  ⟨[18,17,14,7],0x5,0x10,409⟩,
  ⟨[18,17,14,8],0x4,0x10,410⟩,
  ⟨[18,17,14,9],0x4,0x10,411⟩,
  ⟨[18,17,14,10],0x4,0x10,412⟩,
  ⟨[18,17,14,11],0x4,0x20000000000010,413⟩]
def gateData97 : Array RowGate := #[
  ⟨[18,17,15,7],0x4,0x10,417⟩,
  ⟨[18,17,15,8],0x4,0x10,418⟩,
  ⟨[18,17,15,9],0x4,0x10,419⟩,
  ⟨[18,17,15,10],0x4,0x20000000000010,420⟩,
  ⟨[18,17,16,6],0x4,0x10,426⟩,
  ⟨[18,17,16,7],0x4,0x10,427⟩,
  ⟨[18,17,16,8],0x4,0x10,428⟩,
  ⟨[18,17,16,9],0x4,0x20000000000010,429⟩,
  ⟨[18,17,17,6],0x4,0x10,437⟩,
  ⟨[18,17,17,7],0x4,0x10,438⟩,
  ⟨[18,17,17,8],0x4,0x20000000000010,439⟩,
  ⟨[18,18,10,10],0x5,0x10,449⟩,
  ⟨[18,18,11,9],0x5,0x10,450⟩,
  ⟨[18,18,11,10],0x4,0x10,451⟩,
  ⟨[18,18,11,11],0x4,0x10,452⟩,
  ⟨[18,18,12,8],0x5,0x10,453⟩]
def gateData98 : Array RowGate := #[
  ⟨[18,18,12,9],0x4,0x10,454⟩,
  ⟨[18,18,12,10],0x4,0x10,455⟩,
  ⟨[18,18,12,11],0x4,0x10,456⟩,
  ⟨[18,18,12,12],0x4,0x20000000000010,457⟩,
  ⟨[18,18,13,8],0x4,0x10,458⟩,
  ⟨[18,18,13,9],0x4,0x10,459⟩,
  ⟨[18,18,13,10],0x4,0x20000000000010,460⟩,
  ⟨[18,18,13,11],0x4,0x20000000000010,461⟩,
  ⟨[18,18,14,7],0x4,0x10,464⟩,
  ⟨[18,18,14,8],0x4,0x10,465⟩,
  ⟨[18,18,14,9],0x4,0x10,466⟩,
  ⟨[18,18,14,10],0x4,0x20000000000010,467⟩,
  ⟨[18,18,15,7],0x4,0x10,472⟩,
  ⟨[18,18,15,8],0x4,0x10,473⟩,
  ⟨[18,18,15,9],0x4,0x20000000000010,474⟩,
  ⟨[18,18,16,6],0x4,0x10,481⟩]
def gateData99 : Array RowGate := #[
  ⟨[18,18,16,7],0x4,0x10,482⟩,
  ⟨[18,18,16,8],0x4,0x20000000000010,483⟩,
  ⟨[18,18,17,6],0x4,0x10,492⟩,
  ⟨[18,18,17,7],0x4,0x10,493⟩,
  ⟨[18,18,18,6],0x4,0x10,504⟩,
  ⟨[19,10,10,10],0x6,0x10,267⟩,
  ⟨[19,11,10,10],0x6,0x10,268⟩,
  ⟨[19,11,11,9],0x6,0x10,269⟩,
  ⟨[19,11,11,10],0x6,0x10,270⟩,
  ⟨[19,11,11,11],0x6,0x10,271⟩,
  ⟨[19,12,10,10],0x6,0x10,272⟩,
  ⟨[19,12,11,9],0x6,0x10,273⟩,
  ⟨[19,12,11,10],0x6,0x10,274⟩,
  ⟨[19,12,11,11],0x5,0x10,275⟩,
  ⟨[19,12,12,8],0x6,0x10,276⟩,
  ⟨[19,12,12,9],0x6,0x10,277⟩]
def gateData100 : Array RowGate := #[
  ⟨[19,12,12,10],0x5,0x10,278⟩,
  ⟨[19,12,12,11],0x5,0x10,279⟩,
  ⟨[19,12,12,12],0x5,0x20000000000000010,280⟩,
  ⟨[19,13,10,10],0x6,0x10,281⟩,
  ⟨[19,13,11,9],0x6,0x10,282⟩,
  ⟨[19,13,11,10],0x5,0x10,283⟩,
  ⟨[19,13,11,11],0x5,0x10,284⟩,
  ⟨[19,13,12,8],0x6,0x10,285⟩,
  ⟨[19,13,12,9],0x5,0x10,286⟩,
  ⟨[19,13,12,10],0x5,0x10,287⟩,
  ⟨[19,13,12,11],0x5,0x10,288⟩,
  ⟨[19,13,12,12],0x5,0x20000000000000010,289⟩,
  ⟨[19,13,13,8],0x5,0x10,290⟩,
  ⟨[19,13,13,9],0x5,0x10,291⟩,
  ⟨[19,13,13,10],0x5,0x20000000000000010,292⟩,
  ⟨[19,13,13,11],0x5,0x20000000000000010,293⟩]
def gateData101 : Array RowGate := #[
  ⟨[19,13,13,12],0x4,0x10,294⟩,
  ⟨[19,13,13,13],0x4,0x10,295⟩,
  ⟨[19,14,10,10],0x5,0x10,296⟩,
  ⟨[19,14,11,9],0x5,0x10,297⟩,
  ⟨[19,14,11,10],0x5,0x10,298⟩,
  ⟨[19,14,11,11],0x5,0x10,299⟩,
  ⟨[19,14,12,8],0x5,0x10,300⟩,
  ⟨[19,14,12,9],0x5,0x10,301⟩,
  ⟨[19,14,12,10],0x5,0x10,302⟩,
  ⟨[19,14,12,11],0x5,0x20000000000000010,303⟩,
  ⟨[19,14,12,12],0x4,0x10,304⟩,
  ⟨[19,14,13,8],0x5,0x10,305⟩,
  ⟨[19,14,13,9],0x5,0x10,306⟩,
  ⟨[19,14,13,10],0x5,0x20000000000000010,307⟩,
  ⟨[19,14,13,11],0x4,0x10,308⟩,
  ⟨[19,14,13,12],0x4,0x10,309⟩]
def gateData102 : Array RowGate := #[
  ⟨[19,14,14,7],0x5,0x10,311⟩,
  ⟨[19,14,14,8],0x5,0x10,312⟩,
  ⟨[19,14,14,9],0x5,0x20000000000000010,313⟩,
  ⟨[19,14,14,10],0x4,0x10,314⟩,
  ⟨[19,14,14,11],0x4,0x10,315⟩,
  ⟨[19,15,10,10],0x5,0x10,319⟩,
  ⟨[19,15,11,9],0x5,0x10,320⟩,
  ⟨[19,15,11,10],0x5,0x10,321⟩,
  ⟨[19,15,11,11],0x5,0x20000000000000010,322⟩,
  ⟨[19,15,12,8],0x5,0x10,323⟩,
  ⟨[19,15,12,9],0x5,0x10,324⟩,
  ⟨[19,15,12,10],0x5,0x20000000000000010,325⟩,
  ⟨[19,15,12,11],0x4,0x10,326⟩,
  ⟨[19,15,12,12],0x4,0x10,327⟩,
  ⟨[19,15,13,8],0x5,0x10,328⟩,
  ⟨[19,15,13,9],0x5,0x10,329⟩]
def gateData103 : Array RowGate := #[
  ⟨[19,15,13,10],0x4,0x10,330⟩,
  ⟨[19,15,13,11],0x4,0x10,331⟩,
  ⟨[19,15,14,7],0x5,0x10,334⟩,
  ⟨[19,15,14,8],0x5,0x10,335⟩,
  ⟨[19,15,14,9],0x4,0x10,336⟩,
  ⟨[19,15,14,10],0x4,0x10,337⟩,
  ⟨[19,15,15,7],0x5,0x10,342⟩,
  ⟨[19,15,15,8],0x4,0x10,343⟩,
  ⟨[19,15,15,9],0x4,0x10,344⟩,
  ⟨[19,16,10,10],0x5,0x10,351⟩,
  ⟨[19,16,11,9],0x5,0x10,352⟩,
  ⟨[19,16,11,10],0x5,0x20000000000000010,353⟩,
  ⟨[19,16,11,11],0x4,0x10,354⟩,
  ⟨[19,16,12,8],0x5,0x10,355⟩,
  ⟨[19,16,12,9],0x5,0x10,356⟩,
  ⟨[19,16,12,10],0x4,0x10,357⟩]
def gateData104 : Array RowGate := #[
  ⟨[19,16,12,11],0x4,0x10,358⟩,
  ⟨[19,16,13,8],0x5,0x20000000000000010,360⟩,
  ⟨[19,16,13,9],0x4,0x10,361⟩,
  ⟨[19,16,13,10],0x4,0x10,362⟩,
  ⟨[19,16,14,7],0x5,0x10,366⟩,
  ⟨[19,16,14,8],0x4,0x10,367⟩,
  ⟨[19,16,14,9],0x4,0x10,368⟩,
  ⟨[19,16,15,7],0x4,0x10,374⟩,
  ⟨[19,16,15,8],0x4,0x10,375⟩,
  ⟨[19,16,16,6],0x4,0x10,383⟩,
  ⟨[19,16,16,7],0x4,0x10,384⟩,
  ⟨[19,17,10,10],0x5,0x10,394⟩,
  ⟨[19,17,11,9],0x5,0x10,395⟩,
  ⟨[19,17,11,10],0x4,0x10,396⟩,
  ⟨[19,17,11,11],0x4,0x10,397⟩,
  ⟨[19,17,12,8],0x5,0x10,398⟩]
def gateData105 : Array RowGate := #[
  ⟨[19,17,12,9],0x4,0x10,399⟩,
  ⟨[19,17,12,10],0x4,0x10,400⟩,
  ⟨[19,17,13,8],0x4,0x10,403⟩,
  ⟨[19,17,13,9],0x4,0x10,404⟩,
  ⟨[19,17,14,7],0x4,0x10,409⟩,
  ⟨[19,17,14,8],0x4,0x10,410⟩,
  ⟨[19,17,15,7],0x4,0x10,417⟩,
  ⟨[19,17,16,6],0x4,0x10,426⟩,
  ⟨[19,18,10,10],0x4,0x10,449⟩,
  ⟨[19,18,11,9],0x4,0x10,450⟩,
  ⟨[19,18,11,10],0x4,0x10,451⟩,
  ⟨[19,18,12,8],0x4,0x10,453⟩,
  ⟨[19,18,12,9],0x4,0x10,454⟩,
  ⟨[19,18,13,8],0x4,0x10,458⟩,
  ⟨[19,18,14,7],0x4,0x10,464⟩,
  ⟨[19,19,10,10],0x4,0x10,517⟩]
def gateData106 : Array RowGate := #[
  ⟨[19,19,11,9],0x4,0x10,518⟩,
  ⟨[19,19,12,8],0x4,0x10,521⟩,
  ⟨[20,10,10,10],0x6,0x10,267⟩,
  ⟨[20,11,10,10],0x6,0x10,268⟩,
  ⟨[20,11,11,9],0x6,0x10,269⟩,
  ⟨[20,11,11,10],0x6,0x20000000000000000010,270⟩,
  ⟨[20,11,11,11],0x5,0x10,271⟩,
  ⟨[20,12,10,10],0x6,0x20000000000000000010,272⟩,
  ⟨[20,12,11,9],0x6,0x10,273⟩,
  ⟨[20,12,11,10],0x5,0x10,274⟩,
  ⟨[20,12,11,11],0x5,0x10,275⟩,
  ⟨[20,12,12,8],0x6,0x10,276⟩,
  ⟨[20,12,12,9],0x5,0x10,277⟩,
  ⟨[20,12,12,10],0x5,0x10,278⟩,
  ⟨[20,12,12,11],0x5,0x10,279⟩,
  ⟨[20,12,12,12],0x5,0x20000000000000010,280⟩]
def gateData107 : Array RowGate := #[
  ⟨[20,13,10,10],0x5,0x10,281⟩,
  ⟨[20,13,11,9],0x5,0x10,282⟩,
  ⟨[20,13,11,10],0x5,0x10,283⟩,
  ⟨[20,13,11,11],0x5,0x10,284⟩,
  ⟨[20,13,12,8],0x5,0x10,285⟩,
  ⟨[20,13,12,9],0x5,0x10,286⟩,
  ⟨[20,13,12,10],0x5,0x10,287⟩,
  ⟨[20,13,12,11],0x5,0x10,288⟩,
  ⟨[20,13,13,8],0x5,0x10,290⟩,
  ⟨[20,13,13,9],0x5,0x10,291⟩,
  ⟨[20,13,13,10],0x5,0x20000000000000010,292⟩,
  ⟨[20,14,10,10],0x5,0x10,296⟩,
  ⟨[20,14,11,9],0x5,0x10,297⟩,
  ⟨[20,14,11,10],0x5,0x10,298⟩,
  ⟨[20,14,11,11],0x5,0x10,299⟩,
  ⟨[20,14,12,8],0x5,0x10,300⟩]
def gateData108 : Array RowGate := #[
  ⟨[20,14,12,9],0x5,0x10,301⟩,
  ⟨[20,14,12,10],0x5,0x10,302⟩,
  ⟨[20,14,13,8],0x5,0x10,305⟩,
  ⟨[20,14,13,9],0x5,0x10,306⟩,
  ⟨[20,14,14,7],0x5,0x10,311⟩,
  ⟨[20,14,14,8],0x5,0x10,312⟩,
  ⟨[20,15,10,10],0x5,0x10,319⟩,
  ⟨[20,15,11,9],0x5,0x10,320⟩,
  ⟨[20,15,11,10],0x5,0x10,321⟩,
  ⟨[20,15,12,8],0x5,0x10,323⟩,
  ⟨[20,15,12,9],0x5,0x10,324⟩,
  ⟨[20,15,13,8],0x5,0x10,328⟩,
  ⟨[20,15,14,7],0x5,0x10,334⟩,
  ⟨[20,16,10,10],0x5,0x10,351⟩,
  ⟨[20,16,11,9],0x5,0x10,352⟩,
  ⟨[20,16,12,8],0x5,0x10,355⟩]
def gateData109 : Array RowGate := #[
  ⟨[21,10,10,10],0x6,0x10,267⟩,
  ⟨[21,11,10,10],0x6,0x10,268⟩,
  ⟨[21,11,11,9],0x6,0x10,269⟩,
  ⟨[21,11,11,10],0x5,0x10,270⟩,
  ⟨[21,11,11,11],0x5,0x10,271⟩,
  ⟨[21,12,10,10],0x5,0x10,272⟩,
  ⟨[21,12,11,9],0x5,0x10,273⟩,
  ⟨[21,12,11,10],0x5,0x10,274⟩,
  ⟨[21,12,12,8],0x5,0x10,276⟩,
  ⟨[21,12,12,9],0x5,0x10,277⟩,
  ⟨[21,13,10,10],0x5,0x10,281⟩,
  ⟨[21,13,11,9],0x5,0x10,282⟩,
  ⟨[21,13,12,8],0x5,0x10,285⟩,
  ⟨[22,10,10,10],0x6,0x10,267⟩,
  ⟨[10,10,10,10,10],0x2148,0x3501a09004404404401a00d00d00300300300300300300cc00900030,943⟩,
  ⟨[11,10,10,10,10],0x2107,0x3501a03501a01a01a00d00300300300300300300b400840030,943⟩]
def gateData110 : Array RowGate := #[
  ⟨[11,11,10,10,10],0x1107,0x1a03501a01a01a06e00d00300300300300300b400840030,944⟩,
  ⟨[11,11,11,10,10],0x1107,0x1a09004401a01a00d00d00300300300300300b400840030,945⟩,
  ⟨[11,11,11,11,9],0x1107,0x1a03504401a01a00d00d00d00300300300300b400840030,946⟩,
  ⟨[11,11,11,11,10],0xc6,0x4404401a00d00d00300300300300680020,947⟩,
  ⟨[11,11,11,11,11],0xc6,0x8004404400d00d00300300300300680020,948⟩,
  ⟨[12,10,10,10,10],0x1107,0x7403501a01a01a00d00300300300300300300b400840030,943⟩,
  ⟨[12,11,10,10,10],0xc6,0x1a01a01a00d00300300300300300680020,944⟩,
  ⟨[12,11,11,10,10],0xc6,0x3501a01a00d00300300300300300680020,945⟩,
  ⟨[12,11,11,11,9],0xc6,0x3501a01a00d00d00300300300300680020,946⟩,
  ⟨[12,11,11,11,10],0xc6,0x3501a01a06e00d00300300300300680020,947⟩,
  ⟨[12,11,11,11,11],0x85,0x1a01a00d003003003003005c0020,948⟩,
  ⟨[12,12,10,10,10],0xc6,0x3501a01a00d00300300300300300680020,949⟩,
  ⟨[12,12,11,10,10],0xc6,0x3501a01a06e00300300300300300680020,950⟩,
  ⟨[12,12,11,11,9],0xc6,0x3501a01a06e00d00300300300300680020,951⟩,
  ⟨[12,12,11,11,10],0x85,0x1a01a00d003003003003005c0020,952⟩,
  ⟨[12,12,11,11,11],0x85,0x3501a00d003003003003005c0020,953⟩]
def gateData111 : Array RowGate := #[
  ⟨[12,12,12,10,10],0x85,0x1a01a00d003003003003005c0020,954⟩,
  ⟨[12,12,12,11,9],0xc6,0x3501a01a0e200d00300300300300680020,955⟩,
  ⟨[12,12,12,11,10],0x85,0x3501a00d003003003003005c0020,956⟩,
  ⟨[12,12,12,11,11],0x85,0x4401a00d00d003003003005c0020,957⟩,
  ⟨[12,12,12,12,8],0x85,0x1a01a00d003003003003005c0020,958⟩,
  ⟨[12,12,12,12,9],0x85,0x3501a00d003003003003005c0020,959⟩,
  ⟨[12,12,12,12,10],0x85,0x4401a00d00d003003003005c0020,960⟩,
  ⟨[12,12,12,12,11],0x85,0x8004400d00d003003003005c0020,961⟩,
  ⟨[12,12,12,12,12],0x44,0x4400d00d00300300500020,962⟩,
  ⟨[12,15,12,12,8],0x85,0x4404400d00d003003003005c0020,1054⟩,
  ⟨[12,16,12,12,8],0x84,0x8004400d00300300300500020,1139⟩,
  ⟨[13,10,10,10,10],0xc7,0x1a07407400d00d00300300300300300740020,943⟩,
  ⟨[13,11,10,10,10],0xc6,0x1a01a07400d00d00300300300300680020,944⟩,
  ⟨[13,11,11,10,10],0xc6,0x3501a01a00d00d00300300300300680020,945⟩,
  ⟨[13,11,11,11,9],0xc6,0x3501a01a00d00d00300300300300680020,946⟩,
  ⟨[13,11,11,11,10],0xc5,0x3501a01a00d003003003003005c0020,947⟩]
def gateData112 : Array RowGate := #[
  ⟨[13,11,11,11,11],0x85,0x1a01a00d003003003003005c0020,948⟩,
  ⟨[13,12,10,10,10],0xc6,0x3501a01a00d00d00300300300300680020,949⟩,
  ⟨[13,12,11,10,10],0xc5,0x3501a01a003003003003003005c0020,950⟩,
  ⟨[13,12,11,11,9],0xc5,0x3501a01a00d003003003003005c0020,951⟩,
  ⟨[13,12,11,11,10],0x85,0x1a01a00d003003003003005c0020,952⟩,
  ⟨[13,12,11,11,11],0x4,0x30030030030010,953⟩,
  ⟨[13,12,12,10,10],0x85,0x1a01a00d003003003003005c0020,954⟩,
  ⟨[13,12,12,11,9],0xc5,0x3501a01a00d003003003003005c0020,955⟩,
  ⟨[13,12,12,11,10],0x4,0x30030030030010,956⟩,
  ⟨[13,12,12,11,11],0x84,0x3501a00d00300300300500020,957⟩,
  ⟨[13,12,12,12,8],0x85,0x1a01a00d003003003003005c0020,958⟩,
  ⟨[13,12,12,12,9],0x4,0x30030030030010,959⟩,
  ⟨[13,12,12,12,10],0x4,0xd0030030030010,960⟩,
  ⟨[13,12,12,12,11],0x44,0x1a00d00300300300500020,961⟩,
  ⟨[13,12,12,12,12],0x4,0xd00d0030030010,962⟩,
  ⟨[13,13,10,10,10],0xc5,0x3501a01a00d003003003003005c0020,963⟩]
def gateData113 : Array RowGate := #[
  ⟨[13,13,11,10,10],0x85,0x1a01a00d003003003003005c0020,964⟩,
  ⟨[13,13,11,11,9],0xc5,0x3501a01a00d003003003003005c0020,965⟩,
  ⟨[13,13,11,11,10],0x4,0x30030030030010,966⟩,
  ⟨[13,13,11,11,11],0x4,0xd0030030030010,967⟩,
  ⟨[13,13,12,10,10],0x4,0x30030030030010,968⟩,
  ⟨[13,13,12,11,9],0x4,0x30030030030010,969⟩,
  ⟨[13,13,12,11,10],0x84,0x3501a00d00300300300500020,970⟩,
  ⟨[13,13,12,11,11],0x4,0xd0030030030010,971⟩,
  ⟨[13,13,12,12,8],0x4,0x30030030030010,972⟩,
  ⟨[13,13,12,12,9],0x4,0xd0030030030010,973⟩,
  ⟨[13,13,12,12,10],0x4,0xd0030030030010,974⟩,
  ⟨[13,13,12,12,11],0x4,0xd0030030030010,975⟩,
  ⟨[13,13,12,12,12],0x4,0xd00d0030030010,976⟩,
  ⟨[13,13,13,10,10],0x4,0x30030030030010,977⟩,
  ⟨[13,13,13,11,9],0x4,0xd0030030030010,978⟩,
  ⟨[13,13,13,11,10],0x4,0xd0030030030010,979⟩]
def gateData114 : Array RowGate := #[
  ⟨[13,13,13,11,11],0x4,0xd0030030030010,980⟩,
  ⟨[13,13,13,12,8],0x4,0x30030030030010,981⟩,
  ⟨[13,13,13,12,9],0x4,0xd0030030030010,982⟩,
  ⟨[13,13,13,12,10],0x4,0xd0030030030010,983⟩,
  ⟨[13,13,13,12,11],0x4,0xd0030030030010,984⟩,
  ⟨[13,13,13,12,12],0x3,0xd0030030010,985⟩,
  ⟨[13,13,13,13,8],0x4,0xd0030030030010,986⟩,
  ⟨[13,13,13,13,9],0x4,0xd0030030030010,987⟩,
  ⟨[13,13,13,13,10],0x4,0xd0030030030010,988⟩,
  ⟨[13,13,13,13,11],0x3,0xd0030030010,989⟩,
  ⟨[13,13,13,13,12],0x3,0xd0030030010,990⟩,
  ⟨[13,13,13,13,13],0x3,0x5b00d0030010,991⟩,
  ⟨[13,14,14,14,14],0x2,0xd0030010,1043⟩,
  ⟨[14,10,10,10,10],0x5,0x30030030030030010,943⟩,
  ⟨[14,11,10,10,10],0x5,0xd0030030030030010,944⟩,
  ⟨[14,11,11,10,10],0x5,0xd0030030030030010,945⟩]
def gateData115 : Array RowGate := #[
  ⟨[14,11,11,11,9],0x5,0xd0030030030030010,946⟩,
  ⟨[14,11,11,11,10],0x4,0x30030030030010,947⟩,
  ⟨[14,11,11,11,11],0x4,0xd0030030030010,948⟩,
  ⟨[14,12,10,10,10],0x5,0xd0030030030030010,949⟩,
  ⟨[14,12,11,10,10],0x4,0x30030030030010,950⟩,
  ⟨[14,12,11,11,9],0x4,0x30030030030010,951⟩,
  ⟨[14,12,11,11,10],0x4,0xd0030030030010,952⟩,
  ⟨[14,12,11,11,11],0x4,0x30030030030010,953⟩,
  ⟨[14,12,12,10,10],0x4,0xd0030030030010,954⟩,
  ⟨[14,12,12,11,9],0x4,0xd0030030030010,955⟩,
  ⟨[14,12,12,11,10],0x4,0x30030030030010,956⟩,
  ⟨[14,12,12,11,11],0x84,0x3501a00d00300300300500020,957⟩,
  ⟨[14,12,12,12,8],0x4,0xd0030030030010,958⟩,
  ⟨[14,12,12,12,9],0x4,0x30030030030010,959⟩,
  ⟨[14,12,12,12,10],0x4,0xd0030030030010,960⟩,
  ⟨[14,12,12,12,11],0x44,0x1a00d00300300300500020,961⟩]
def gateData116 : Array RowGate := #[
  ⟨[14,12,12,12,12],0x4,0xd00d0030030010,962⟩,
  ⟨[14,13,10,10,10],0x4,0x30030030030010,963⟩,
  ⟨[14,13,11,10,10],0x4,0x30030030030010,964⟩,
  ⟨[14,13,11,11,9],0x4,0xd0030030030010,965⟩,
  ⟨[14,13,11,11,10],0x4,0x30030030030010,966⟩,
  ⟨[14,13,11,11,11],0x4,0xd0030030030010,967⟩,
  ⟨[14,13,12,10,10],0x4,0x30030030030010,968⟩,
  ⟨[14,13,12,11,9],0x4,0x30030030030010,969⟩,
  ⟨[14,13,12,11,10],0x84,0x3501a00d00300300300500020,970⟩,
  ⟨[14,13,12,11,11],0x4,0xd0030030030010,971⟩,
  ⟨[14,13,12,12,8],0x4,0x30030030030010,972⟩,
  ⟨[14,13,12,12,9],0x4,0xd0030030030010,973⟩,
  ⟨[14,13,12,12,10],0x4,0xd0030030030010,974⟩,
  ⟨[14,13,12,12,11],0x4,0xd0030030030010,975⟩,
  ⟨[14,13,12,12,12],0x3,0xd0030030010,976⟩,
  ⟨[14,13,13,10,10],0x4,0x30030030030010,977⟩]
def gateData117 : Array RowGate := #[
  ⟨[14,13,13,11,9],0x4,0xd0030030030010,978⟩,
  ⟨[14,13,13,11,10],0x4,0xd0030030030010,979⟩,
  ⟨[14,13,13,11,11],0x4,0xd0030030030010,980⟩,
  ⟨[14,13,13,12,8],0x4,0x30030030030010,981⟩,
  ⟨[14,13,13,12,9],0x4,0xd0030030030010,982⟩,
  ⟨[14,13,13,12,10],0x4,0xd0030030030010,983⟩,
  ⟨[14,13,13,12,11],0x3,0x30030030010,984⟩,
  ⟨[14,13,13,12,12],0x3,0xd0030030010,985⟩,
  ⟨[14,13,13,13,8],0x4,0xd0030030030010,986⟩,
  ⟨[14,13,13,13,9],0x4,0xd0030030030010,987⟩,
  ⟨[14,13,13,13,10],0x3,0x30030030010,988⟩,
  ⟨[14,13,13,13,11],0x3,0xd0030030010,989⟩,
  ⟨[14,13,13,13,12],0x3,0xd0030030010,990⟩,
  ⟨[14,13,13,13,13],0x3,0x5b00d0030010,991⟩,
  ⟨[14,14,10,10,10],0x4,0xd0030030030010,992⟩,
  ⟨[14,14,11,10,10],0x4,0x30030030030010,993⟩]
def gateData118 : Array RowGate := #[
  ⟨[14,14,11,11,9],0x4,0x30030030030010,994⟩,
  ⟨[14,14,11,11,10],0x4,0xd0030030030010,995⟩,
  ⟨[14,14,11,11,11],0x44,0x1a00d00300300300500020,996⟩,
  ⟨[14,14,12,10,10],0x4,0xd0030030030010,997⟩,
  ⟨[14,14,12,11,9],0x4,0xd0030030030010,998⟩,
  ⟨[14,14,12,11,10],0x44,0x1a00d00300300300500020,999⟩,
  ⟨[14,14,12,11,11],0x44,0x1a00d00300300300500020,1000⟩,
  ⟨[14,14,12,12,8],0x4,0xd0030030030010,1001⟩,
  ⟨[14,14,12,12,9],0x4,0xd0030030030010,1002⟩,
  ⟨[14,14,12,12,10],0x44,0x1a00d00300300300500020,1003⟩,
  ⟨[14,14,12,12,11],0x3,0xd0030030010,1004⟩,
  ⟨[14,14,12,12,12],0x3,0xd0030030010,1005⟩,
  ⟨[14,14,13,10,10],0x4,0xd0030030030010,1006⟩,
  ⟨[14,14,13,11,9],0x4,0xd0030030030010,1007⟩,
  ⟨[14,14,13,11,10],0x44,0x1a00d00300300300500020,1008⟩,
  ⟨[14,14,13,11,11],0x3,0x30030030010,1009⟩]
def gateData119 : Array RowGate := #[
  ⟨[14,14,13,12,8],0x4,0xd0030030030010,1010⟩,
  ⟨[14,14,13,12,9],0x4,0xd0030030030010,1011⟩,
  ⟨[14,14,13,12,10],0x3,0x30030030010,1012⟩,
  ⟨[14,14,13,12,11],0x3,0xd0030030010,1013⟩,
  ⟨[14,14,13,12,12],0x3,0xd0030030010,1014⟩,
  ⟨[14,14,13,13,8],0x4,0xd0030030030010,1015⟩,
  ⟨[14,14,13,13,9],0x3,0x30030030010,1016⟩,
  ⟨[14,14,13,13,10],0x3,0xd0030030010,1017⟩,
  ⟨[14,14,13,13,11],0x3,0xd0030030010,1018⟩,
  ⟨[14,14,13,13,12],0x3,0xd0030030010,1019⟩,
  ⟨[14,14,14,10,10],0x44,0x1a00d00300300300500020,1021⟩,
  ⟨[14,14,14,11,9],0x4,0xd0030030030010,1022⟩,
  ⟨[14,14,14,11,10],0x3,0x30030030010,1023⟩,
  ⟨[14,14,14,11,11],0x3,0xd0030030010,1024⟩,
  ⟨[14,14,14,12,8],0x4,0xd0030030030010,1025⟩,
  ⟨[14,14,14,12,9],0x3,0x30030030010,1026⟩]
def gateData120 : Array RowGate := #[
  ⟨[14,14,14,12,10],0x3,0xd0030030010,1027⟩,
  ⟨[14,14,14,12,11],0x3,0xd0030030010,1028⟩,
  ⟨[14,14,14,12,12],0x3,0xd0030030010,1029⟩,
  ⟨[14,14,14,13,8],0x3,0x30030030010,1030⟩,
  ⟨[14,14,14,13,9],0x3,0xd0030030010,1031⟩,
  ⟨[14,14,14,13,10],0x3,0xd0030030010,1032⟩,
  ⟨[14,14,14,13,11],0x3,0xd0030030010,1033⟩,
  ⟨[14,14,14,14,7],0x3,0x30030030010,1036⟩,
  ⟨[14,14,14,14,8],0x3,0xd0030030010,1037⟩,
  ⟨[14,14,14,14,9],0x3,0xd0030030010,1038⟩,
  ⟨[14,14,14,14,10],0x3,0xd0030030010,1039⟩,
  ⟨[14,14,14,14,11],0x3,0xd0030030010,1040⟩,
  ⟨[14,14,14,14,14],0x2,0xd0030010,1043⟩,
  ⟨[14,14,15,13,13],0x2,0xd0030010,1044⟩,
  ⟨[15,10,10,10,10],0x5,0x30030030030030010,943⟩,
  ⟨[15,11,10,10,10],0x5,0xd0030030030030010,944⟩]
def gateData121 : Array RowGate := #[
  ⟨[15,11,11,10,10],0x4,0x30030030030010,945⟩,
  ⟨[15,11,11,11,9],0x4,0x30030030030010,946⟩,
  ⟨[15,11,11,11,10],0x4,0x30030030030010,947⟩,
  ⟨[15,11,11,11,11],0x4,0xd0030030030010,948⟩,
  ⟨[15,12,10,10,10],0x4,0x30030030030010,949⟩,
  ⟨[15,12,11,10,10],0x4,0x30030030030010,950⟩,
  ⟨[15,12,11,11,9],0x4,0x30030030030010,951⟩,
  ⟨[15,12,11,11,10],0x4,0xd0030030030010,952⟩,
  ⟨[15,12,11,11,11],0x4,0xd0030030030010,953⟩,
  ⟨[15,12,12,10,10],0x4,0xd0030030030010,954⟩,
  ⟨[15,12,12,11,9],0x4,0xd0030030030010,955⟩,
  ⟨[15,12,12,11,10],0x4,0xd0030030030010,956⟩,
  ⟨[15,12,12,11,11],0x4,0xd0030030030010,957⟩,
  ⟨[15,12,12,12,8],0x4,0xd0030030030010,958⟩,
  ⟨[15,12,12,12,9],0x4,0xd0030030030010,959⟩,
  ⟨[15,12,12,12,10],0x4,0xd0030030030010,960⟩]
def gateData122 : Array RowGate := #[
  ⟨[15,12,12,12,11],0x4,0xd00d0030030010,961⟩,
  ⟨[15,12,12,12,12],0x3,0xd0030030010,962⟩,
  ⟨[15,13,10,10,10],0x4,0x30030030030010,963⟩,
  ⟨[15,13,11,10,10],0x4,0x30030030030010,964⟩,
  ⟨[15,13,11,11,9],0x4,0xd0030030030010,965⟩,
  ⟨[15,13,11,11,10],0x4,0xd0030030030010,966⟩,
  ⟨[15,13,11,11,11],0x4,0xd0030030030010,967⟩,
  ⟨[15,13,12,10,10],0x4,0xd0030030030010,968⟩,
  ⟨[15,13,12,11,9],0x4,0xd0030030030010,969⟩,
  ⟨[15,13,12,11,10],0x84,0x3501a00d00300300300500020,970⟩,
  ⟨[15,13,12,11,11],0x4,0xd0030030030010,971⟩,
  ⟨[15,13,12,12,8],0x4,0xd0030030030010,972⟩,
  ⟨[15,13,12,12,9],0x4,0xd0030030030010,973⟩,
  ⟨[15,13,12,12,10],0x4,0xd0030030030010,974⟩,
  ⟨[15,13,12,12,11],0x3,0x30030030010,975⟩,
  ⟨[15,13,12,12,12],0x3,0xd0030030010,976⟩]
def gateData123 : Array RowGate := #[
  ⟨[15,13,13,10,10],0x4,0xd0030030030010,977⟩,
  ⟨[15,13,13,11,9],0x4,0xd0030030030010,978⟩,
  ⟨[15,13,13,11,10],0x4,0xd0030030030010,979⟩,
  ⟨[15,13,13,11,11],0x3,0x30030030010,980⟩,
  ⟨[15,13,13,12,8],0x4,0xd0030030030010,981⟩,
  ⟨[15,13,13,12,9],0x4,0xd0030030030010,982⟩,
  ⟨[15,13,13,12,10],0x3,0x30030030010,983⟩,
  ⟨[15,13,13,12,11],0x3,0x30030030010,984⟩,
  ⟨[15,13,13,12,12],0x3,0xd0030030010,985⟩,
  ⟨[15,13,13,13,8],0x4,0xd0030030030010,986⟩,
  ⟨[15,13,13,13,9],0x3,0x30030030010,987⟩,
  ⟨[15,13,13,13,10],0x3,0x30030030010,988⟩,
  ⟨[15,13,13,13,11],0x3,0xd0030030010,989⟩,
  ⟨[15,13,13,13,12],0x3,0xd0030030010,990⟩,
  ⟨[15,14,10,10,10],0x4,0xd0030030030010,992⟩,
  ⟨[15,14,11,10,10],0x4,0xd0030030030010,993⟩]
def gateData124 : Array RowGate := #[
  ⟨[15,14,11,11,9],0x4,0xd0030030030010,994⟩,
  ⟨[15,14,11,11,10],0x4,0xd0030030030010,995⟩,
  ⟨[15,14,11,11,11],0x4,0xd00d0030030010,996⟩,
  ⟨[15,14,12,10,10],0x4,0xd0030030030010,997⟩,
  ⟨[15,14,12,11,9],0x4,0xd0030030030010,998⟩,
  ⟨[15,14,12,11,10],0x4,0xd00d0030030010,999⟩,
  ⟨[15,14,12,11,11],0x3,0x30030030010,1000⟩,
  ⟨[15,14,12,12,8],0x4,0xd0030030030010,1001⟩,
  ⟨[15,14,12,12,9],0x4,0xd00d0030030010,1002⟩,
  ⟨[15,14,12,12,10],0x3,0x30030030010,1003⟩,
  ⟨[15,14,12,12,11],0x3,0xd0030030010,1004⟩,
  ⟨[15,14,12,12,12],0x3,0xd0030030010,1005⟩,
  ⟨[15,14,13,10,10],0x4,0xd0030030030010,1006⟩,
  ⟨[15,14,13,11,9],0x4,0xd0030030030010,1007⟩,
  ⟨[15,14,13,11,10],0x3,0x30030030010,1008⟩,
  ⟨[15,14,13,11,11],0x3,0x30030030010,1009⟩]
def gateData125 : Array RowGate := #[
  ⟨[15,14,13,12,8],0x4,0xd0030030030010,1010⟩,
  ⟨[15,14,13,12,9],0x3,0x30030030010,1011⟩,
  ⟨[15,14,13,12,10],0x3,0x30030030010,1012⟩,
  ⟨[15,14,13,12,11],0x3,0xd0030030010,1013⟩,
  ⟨[15,14,13,12,12],0x3,0xd0030030010,1014⟩,
  ⟨[15,14,13,13,8],0x3,0x30030030010,1015⟩,
  ⟨[15,14,13,13,9],0x3,0x30030030010,1016⟩,
  ⟨[15,14,13,13,10],0x3,0xd0030030010,1017⟩,
  ⟨[15,14,13,13,11],0x3,0xd0030030010,1018⟩,
  ⟨[15,14,14,10,10],0x3,0x30030030010,1021⟩,
  ⟨[15,14,14,11,9],0x3,0x30030030010,1022⟩,
  ⟨[15,14,14,11,10],0x3,0x30030030010,1023⟩,
  ⟨[15,14,14,11,11],0x3,0xd0030030010,1024⟩,
  ⟨[15,14,14,12,8],0x3,0x30030030010,1025⟩,
  ⟨[15,14,14,12,9],0x3,0x30030030010,1026⟩,
  ⟨[15,14,14,12,10],0x3,0xd0030030010,1027⟩]
def gateData126 : Array RowGate := #[
  ⟨[15,14,14,12,11],0x3,0xd0030030010,1028⟩,
  ⟨[15,14,14,13,8],0x3,0x30030030010,1030⟩,
  ⟨[15,14,14,13,9],0x3,0xd0030030010,1031⟩,
  ⟨[15,14,14,13,10],0x3,0xd0030030010,1032⟩,
  ⟨[15,14,14,14,7],0x3,0x30030030010,1036⟩,
  ⟨[15,14,14,14,8],0x3,0xd0030030010,1037⟩,
  ⟨[15,14,14,14,9],0x3,0xd0030030010,1038⟩,
  ⟨[15,15,10,10,10],0x4,0xd0030030030010,1045⟩,
  ⟨[15,15,11,10,10],0x4,0xd0030030030010,1046⟩,
  ⟨[15,15,11,11,9],0x4,0xd0030030030010,1047⟩,
  ⟨[15,15,11,11,10],0x4,0xd0030030030010,1048⟩,
  ⟨[15,15,11,11,11],0x3,0x30030030010,1049⟩,
  ⟨[15,15,12,10,10],0x4,0xd0030030030010,1050⟩,
  ⟨[15,15,12,11,9],0x4,0xd0030030030010,1051⟩,
  ⟨[15,15,12,11,10],0x3,0x30030030010,1052⟩,
  ⟨[15,15,12,11,11],0x3,0x30030030010,1053⟩]
def gateData127 : Array RowGate := #[
  ⟨[15,15,12,12,8],0x4,0xd0030030030010,1054⟩,
  ⟨[15,15,12,12,9],0x3,0x30030030010,1055⟩,
  ⟨[15,15,12,12,10],0x3,0x30030030010,1056⟩,
  ⟨[15,15,12,12,11],0x3,0xd0030030010,1057⟩,
  ⟨[15,15,12,12,12],0x3,0xd0030030010,1058⟩,
  ⟨[15,15,13,10,10],0x3,0x30030030010,1059⟩,
  ⟨[15,15,13,11,9],0x3,0x30030030010,1060⟩,
  ⟨[15,15,13,11,10],0x3,0x30030030010,1061⟩,
  ⟨[15,15,13,11,11],0x3,0xd0030030010,1062⟩,
  ⟨[15,15,13,12,8],0x3,0x30030030010,1063⟩,
  ⟨[15,15,13,12,9],0x3,0x30030030010,1064⟩,
  ⟨[15,15,13,12,10],0x3,0xd0030030010,1065⟩,
  ⟨[15,15,13,12,11],0x3,0xd0030030010,1066⟩,
  ⟨[15,15,13,13,8],0x3,0x30030030010,1068⟩,
  ⟨[15,15,13,13,9],0x3,0xd0030030010,1069⟩,
  ⟨[15,15,13,13,10],0x3,0xd0030030010,1070⟩]
def gateData128 : Array RowGate := #[
  ⟨[15,15,14,10,10],0x3,0x30030030010,1074⟩,
  ⟨[15,15,14,11,9],0x3,0x30030030010,1075⟩,
  ⟨[15,15,14,11,10],0x3,0xd0030030010,1076⟩,
  ⟨[15,15,14,11,11],0x3,0xd0030030010,1077⟩,
  ⟨[15,15,14,12,8],0x3,0x30030030010,1078⟩,
  ⟨[15,15,14,12,9],0x3,0xd0030030010,1079⟩,
  ⟨[15,15,14,12,10],0x3,0xd0030030010,1080⟩,
  ⟨[15,15,14,13,8],0x3,0xd0030030010,1083⟩,
  ⟨[15,15,14,13,9],0x3,0xd0030030010,1084⟩,
  ⟨[15,15,14,14,7],0x3,0x30030030010,1089⟩,
  ⟨[15,15,14,14,8],0x3,0xd0030030010,1090⟩,
  ⟨[15,15,15,10,10],0x3,0xd0030030010,1097⟩,
  ⟨[15,15,15,11,9],0x3,0x30030030010,1098⟩,
  ⟨[15,15,15,11,10],0x3,0xd0030030010,1099⟩,
  ⟨[15,15,15,12,8],0x3,0xd0030030010,1101⟩,
  ⟨[15,15,15,12,9],0x3,0xd0030030010,1102⟩]
def gateData129 : Array RowGate := #[
  ⟨[15,15,15,13,8],0x3,0xd0030030010,1106⟩,
  ⟨[15,15,15,14,7],0x3,0xd0030030010,1112⟩,
  ⟨[16,10,10,10,10],0x5,0xd0030030030030010,943⟩,
  ⟨[16,11,10,10,10],0x4,0x30030030030010,944⟩,
  ⟨[16,11,11,10,10],0x4,0x30030030030010,945⟩,
  ⟨[16,11,11,11,9],0x4,0x30030030030010,946⟩,
  ⟨[16,11,11,11,10],0x4,0x30030030030010,947⟩,
  ⟨[16,11,11,11,11],0x4,0xd0030030030010,948⟩,
  ⟨[16,12,10,10,10],0x4,0x30030030030010,949⟩,
  ⟨[16,12,11,10,10],0x4,0x30030030030010,950⟩,
  ⟨[16,12,11,11,9],0x4,0x30030030030010,951⟩,
  ⟨[16,12,11,11,10],0x4,0xd0030030030010,952⟩,
  ⟨[16,12,11,11,11],0x4,0xd0030030030010,953⟩,
  ⟨[16,12,12,10,10],0x4,0xd0030030030010,954⟩,
  ⟨[16,12,12,11,9],0x4,0xd0030030030010,955⟩,
  ⟨[16,12,12,11,10],0x4,0xd0030030030010,956⟩]
def gateData130 : Array RowGate := #[
  ⟨[16,12,12,11,11],0x4,0xd0030030030010,957⟩,
  ⟨[16,12,12,12,8],0x4,0xd0030030030010,958⟩,
  ⟨[16,12,12,12,9],0x4,0xd0030030030010,959⟩,
  ⟨[16,12,12,12,10],0x4,0xd0030030030010,960⟩,
  ⟨[16,12,12,12,11],0x3,0xd0030030010,961⟩,
  ⟨[16,12,12,12,12],0x3,0xd0030030010,962⟩,
  ⟨[16,13,10,10,10],0x4,0x30030030030010,963⟩,
  ⟨[16,13,11,10,10],0x4,0x30030030030010,964⟩,
  ⟨[16,13,11,11,9],0x4,0xd0030030030010,965⟩,
  ⟨[16,13,11,11,10],0x4,0xd0030030030010,966⟩,
  ⟨[16,13,11,11,11],0x4,0xd0030030030010,967⟩,
  ⟨[16,13,12,10,10],0x4,0xd0030030030010,968⟩,
  ⟨[16,13,12,11,9],0x4,0xd0030030030010,969⟩,
  ⟨[16,13,12,11,10],0x4,0xd0030030030010,970⟩,
  ⟨[16,13,12,11,11],0x3,0x30030030010,971⟩,
  ⟨[16,13,12,12,8],0x4,0xd0030030030010,972⟩]
def gateData131 : Array RowGate := #[
  ⟨[16,13,12,12,9],0x4,0xd0030030030010,973⟩,
  ⟨[16,13,12,12,10],0x3,0x30030030010,974⟩,
  ⟨[16,13,12,12,11],0x3,0xd0030030010,975⟩,
  ⟨[16,13,13,10,10],0x4,0xd0030030030010,977⟩,
  ⟨[16,13,13,11,9],0x4,0xd0030030030010,978⟩,
  ⟨[16,13,13,11,10],0x3,0x30030030010,979⟩,
  ⟨[16,13,13,11,11],0x3,0xd0030030010,980⟩,
  ⟨[16,13,13,12,8],0x4,0xd0030030030010,981⟩,
  ⟨[16,13,13,12,9],0x3,0x30030030010,982⟩,
  ⟨[16,13,13,12,10],0x3,0xd0030030010,983⟩,
  ⟨[16,13,13,13,8],0x3,0x30030030010,986⟩,
  ⟨[16,13,13,13,9],0x3,0xd0030030010,987⟩,
  ⟨[16,14,10,10,10],0x4,0xd0030030030010,992⟩,
  ⟨[16,14,11,10,10],0x4,0xd0030030030010,993⟩,
  ⟨[16,14,11,11,9],0x4,0xd0030030030010,994⟩,
  ⟨[16,14,11,11,10],0x4,0xd0030030030010,995⟩]
def gateData132 : Array RowGate := #[
  ⟨[16,14,11,11,11],0x3,0xd0030030010,996⟩,
  ⟨[16,14,12,10,10],0x4,0xd0030030030010,997⟩,
  ⟨[16,14,12,11,9],0x4,0xd0030030030010,998⟩,
  ⟨[16,14,12,11,10],0x3,0xd0030030010,999⟩,
  ⟨[16,14,12,11,11],0x3,0xd0030030010,1000⟩,
  ⟨[16,14,12,12,8],0x4,0xd0030030030010,1001⟩,
  ⟨[16,14,12,12,9],0x3,0xd0030030010,1002⟩,
  ⟨[16,14,12,12,10],0x3,0xd0030030010,1003⟩,
  ⟨[16,14,13,10,10],0x3,0x30030030010,1006⟩,
  ⟨[16,14,13,11,9],0x3,0x30030030010,1007⟩,
  ⟨[16,14,13,11,10],0x3,0xd0030030010,1008⟩,
  ⟨[16,14,13,12,8],0x3,0x30030030010,1010⟩,
  ⟨[16,14,13,12,9],0x3,0xd0030030010,1011⟩,
  ⟨[16,14,13,13,8],0x3,0xd0030030010,1015⟩,
  ⟨[16,14,14,10,10],0x3,0xd0030030010,1021⟩,
  ⟨[16,14,14,11,9],0x3,0xd0030030010,1022⟩]
def gateData133 : Array RowGate := #[
  ⟨[16,14,14,12,8],0x3,0xd0030030010,1025⟩,
  ⟨[16,15,10,10,10],0x4,0xd0030030030010,1045⟩,
  ⟨[16,15,11,10,10],0x4,0xd0030030030010,1046⟩,
  ⟨[16,15,11,11,9],0x4,0xd0030030030010,1047⟩,
  ⟨[16,15,11,11,10],0x3,0x30030030010,1048⟩,
  ⟨[16,15,11,11,11],0x3,0xd0030030010,1049⟩,
  ⟨[16,15,12,10,10],0x3,0x30030030010,1050⟩,
  ⟨[16,15,12,11,9],0x3,0x30030030010,1051⟩,
  ⟨[16,15,12,11,10],0x3,0xd0030030010,1052⟩,
  ⟨[16,15,12,12,8],0x3,0x30030030010,1054⟩,
  ⟨[16,15,12,12,9],0x3,0xd0030030010,1055⟩,
  ⟨[16,15,13,10,10],0x3,0xd0030030010,1059⟩,
  ⟨[16,15,13,11,9],0x3,0x30030030010,1060⟩,
  ⟨[16,15,13,12,8],0x3,0xd0030030010,1063⟩,
  ⟨[16,16,10,10,10],0x4,0xd0030030030010,1130⟩,
  ⟨[16,16,11,10,10],0x3,0x30030030010,1131⟩]
def gateData134 : Array RowGate := #[
  ⟨[16,16,11,11,9],0x3,0x30030030010,1132⟩,
  ⟨[16,16,11,11,10],0x3,0xd0030030010,1133⟩,
  ⟨[16,16,12,10,10],0x3,0xd0030030010,1135⟩,
  ⟨[16,16,12,11,9],0x3,0xd0030030010,1136⟩,
  ⟨[16,16,12,12,8],0x3,0xd0030030010,1139⟩,
  ⟨[17,10,10,10,10],0x4,0x30030030030010,943⟩,
  ⟨[17,11,10,10,10],0x4,0x30030030030010,944⟩,
  ⟨[17,11,11,10,10],0x4,0xd0030030030010,945⟩,
  ⟨[17,11,11,11,9],0x4,0xd0030030030010,946⟩,
  ⟨[17,11,11,11,10],0x4,0x30030030030010,947⟩,
  ⟨[17,11,11,11,11],0x4,0xd0030030030010,948⟩,
  ⟨[17,12,10,10,10],0x4,0xd0030030030010,949⟩,
  ⟨[17,12,11,10,10],0x4,0x30030030030010,950⟩,
  ⟨[17,12,11,11,9],0x4,0x30030030030010,951⟩,
  ⟨[17,12,11,11,10],0x4,0xd0030030030010,952⟩,
  ⟨[17,12,11,11,11],0x4,0xd0030030030010,953⟩]
def gateData135 : Array RowGate := #[
  ⟨[17,12,12,10,10],0x4,0xd0030030030010,954⟩,
  ⟨[17,12,12,11,9],0x4,0xd0030030030010,955⟩,
  ⟨[17,12,12,11,10],0x4,0xd0030030030010,956⟩,
  ⟨[17,12,12,12,8],0x4,0xd0030030030010,958⟩,
  ⟨[17,12,12,12,9],0x4,0xd0030030030010,959⟩,
  ⟨[17,13,10,10,10],0x4,0x30030030030010,963⟩,
  ⟨[17,13,11,10,10],0x4,0x30030030030010,964⟩,
  ⟨[17,13,11,11,9],0x4,0xd0030030030010,965⟩,
  ⟨[17,13,11,11,10],0x4,0x6e0030030030010,966⟩,
  ⟨[17,13,12,10,10],0x4,0xd0030030030010,968⟩,
  ⟨[17,13,12,11,9],0x4,0xd0030030030010,969⟩,
  ⟨[17,13,12,12,8],0x4,0xd0030030030010,972⟩,
  ⟨[17,14,10,10,10],0x4,0xd0030030030010,992⟩,
  ⟨[17,14,11,10,10],0x4,0xd0030030030010,993⟩,
  ⟨[17,14,11,11,9],0x4,0xd0030030030010,994⟩,
  ⟨[17,15,10,10,10],0x4,0xd0030030030010,1045⟩]
def gateData136 : Array RowGate := #[
  ⟨[18,10,10,10,10],0x4,0x30030030030010,943⟩,
  ⟨[18,11,10,10,10],0x4,0x30030030030010,944⟩,
  ⟨[18,11,11,10,10],0x4,0xd0030030030010,945⟩,
  ⟨[18,11,11,11,9],0x4,0xd0030030030010,946⟩,
  ⟨[18,12,10,10,10],0x4,0xd0030030030010,949⟩,
  ⟨[10,10,10,10,10,10],0x84,0xe108f00d00300300300500020,1758⟩,
  ⟨[10,12,12,12,12,12],0x2,0xd0030010,1784⟩,
  ⟨[10,13,12,12,12,12],0x2,0x5b0030010,1806⟩,
  ⟨[10,13,13,12,11,10],0x2,0x30030010,1814⟩,
  ⟨[10,14,12,12,12,12],0x2,0x5b0030010,1856⟩,
  ⟨[10,14,13,12,11,10],0x2,0x30030010,1864⟩,
  ⟨[10,14,14,12,11,10],0x2,0xd0030010,1893⟩,
  ⟨[10,14,14,12,11,11],0x2,0xd0030010,1894⟩,
  ⟨[10,14,14,12,12,10],0x2,0xd0030010,1897⟩,
  ⟨[10,14,14,13,11,10],0x2,0xd0030010,1902⟩,
  ⟨[10,14,14,14,10,10],0x2,0xd0030010,1914⟩]
def gateData137 : Array RowGate := #[
  ⟨[10,15,13,12,11,10],0x2,0x30030010,1961⟩,
  ⟨[11,10,10,10,10,10],0x44,0x4400d00300300300500020,1758⟩,
  ⟨[11,11,10,10,10,10],0x4,0xd0030030030010,1759⟩,
  ⟨[11,11,11,10,10,10],0x44,0x8f00d00d00300300500020,1760⟩,
  ⟨[11,11,11,11,10,10],0x3,0xd0030030010,1761⟩,
  ⟨[11,11,11,11,11,9],0x3,0xd0030030010,1762⟩,
  ⟨[11,11,11,11,11,10],0x3,0xd0030030010,1763⟩,
  ⟨[11,11,11,11,11,11],0x3,0xd0030030010,1764⟩,
  ⟨[11,12,12,12,11,11],0x2,0x30030010,1779⟩,
  ⟨[11,12,12,12,12,11],0x2,0x30030010,1783⟩,
  ⟨[11,13,12,12,11,11],0x2,0x30030010,1801⟩,
  ⟨[11,13,12,12,12,11],0x2,0xd0030010,1805⟩,
  ⟨[11,14,12,12,11,11],0x2,0x30030010,1851⟩,
  ⟨[11,14,12,12,12,11],0x2,0xd0030010,1855⟩,
  ⟨[11,14,14,11,11,11],0x2,0xd0030010,1890⟩,
  ⟨[11,14,14,12,11,11],0x2,0xd0030010,1894⟩]
def gateData138 : Array RowGate := #[
  ⟨[12,10,10,10,10,10],0x4,0xd00d0030030010,1758⟩,
  ⟨[12,11,10,10,10,10],0x3,0x30030030010,1759⟩,
  ⟨[12,11,11,10,10,10],0x3,0xd0030030010,1760⟩,
  ⟨[12,11,11,11,10,10],0x3,0xd0030030010,1761⟩,
  ⟨[12,11,11,11,11,9],0x3,0xd0030030010,1762⟩,
  ⟨[12,11,11,11,11,10],0x3,0xd0030030010,1763⟩,
  ⟨[12,11,11,11,11,11],0x3,0xd0030030010,1764⟩,
  ⟨[12,12,10,10,10,10],0x3,0xd0030030010,1765⟩,
  ⟨[12,12,11,10,10,10],0x3,0xd0030030010,1766⟩,
  ⟨[12,12,11,11,10,10],0x3,0xd0030030010,1767⟩,
  ⟨[12,12,11,11,11,9],0x3,0xd0030030010,1768⟩,
  ⟨[12,12,11,11,11,10],0x3,0xd0030030010,1769⟩,
  ⟨[12,12,12,10,10,10],0x3,0xd0030030010,1771⟩,
  ⟨[12,12,12,11,10,10],0x3,0xd0030030010,1772⟩,
  ⟨[12,12,12,11,11,9],0x3,0xd0030030010,1773⟩,
  ⟨[12,12,12,11,11,11],0x2,0xd0030010,1775⟩]
def gateData139 : Array RowGate := #[
  ⟨[12,12,12,12,11,9],0x3,0xd0030030010,1777⟩,
  ⟨[12,12,12,12,11,10],0x2,0xd0030010,1778⟩,
  ⟨[12,12,12,12,11,11],0x2,0xd0030010,1779⟩,
  ⟨[12,12,12,12,12,9],0x2,0xd0030010,1781⟩,
  ⟨[12,12,12,12,12,10],0x2,0xd0030010,1782⟩,
  ⟨[12,12,12,12,12,11],0x2,0xd0030010,1783⟩,
  ⟨[12,12,15,12,12,8],0x2,0xd0030010,1785⟩,
  ⟨[12,12,16,12,12,8],0x2,0x30030010,1786⟩,
  ⟨[12,14,12,12,12,12],0x2,0x5b0030010,1856⟩,
  ⟨[13,10,10,10,10,10],0x3,0xd0030030010,1758⟩,
  ⟨[13,11,10,10,10,10],0x3,0xd0030030010,1759⟩,
  ⟨[13,11,11,10,10,10],0x3,0xd0030030010,1760⟩,
  ⟨[13,11,11,11,10,10],0x3,0xd0030030010,1761⟩,
  ⟨[13,11,11,11,11,9],0x3,0xd0030030010,1762⟩,
  ⟨[13,11,11,11,11,10],0x3,0xd0030030010,1763⟩,
  ⟨[13,11,11,11,11,11],0x3,0xd0030030010,1764⟩]
def gateData140 : Array RowGate := #[
  ⟨[13,12,10,10,10,10],0x3,0xd0030030010,1765⟩,
  ⟨[13,12,11,11,10,10],0x3,0xd0030030010,1767⟩,
  ⟨[13,12,11,11,11,9],0x3,0xd0030030010,1768⟩,
  ⟨[13,12,11,11,11,10],0x3,0xd0030030010,1769⟩,
  ⟨[13,12,11,11,11,11],0x2,0xd0030010,1770⟩,
  ⟨[13,12,12,10,10,10],0x3,0xd0030030010,1771⟩,
  ⟨[13,12,12,11,10,10],0x3,0xd0030030010,1772⟩,
  ⟨[13,12,12,11,11,9],0x3,0xd0030030010,1773⟩,
  ⟨[13,12,12,11,11,10],0x2,0xd0030010,1774⟩,
  ⟨[13,12,12,11,11,11],0x2,0xd0030010,1775⟩,
  ⟨[13,12,12,12,10,10],0x2,0xd0030010,1776⟩,
  ⟨[13,12,12,12,11,9],0x2,0x30030010,1777⟩,
  ⟨[13,12,12,12,11,10],0x2,0xd0030010,1778⟩,
  ⟨[13,12,12,12,12,8],0x2,0xd0030010,1780⟩,
  ⟨[13,12,12,12,12,9],0x2,0xd0030010,1781⟩,
  ⟨[13,13,10,10,10,10],0x3,0x5b0030030010,1787⟩]
def gateData141 : Array RowGate := #[
  ⟨[13,13,11,10,10,10],0x3,0xd0030030010,1788⟩,
  ⟨[13,13,11,11,10,10],0x3,0xd0030030010,1789⟩,
  ⟨[13,13,11,11,11,9],0x3,0xd0030030010,1790⟩,
  ⟨[13,13,11,11,11,10],0x2,0x30030010,1791⟩,
  ⟨[13,13,11,11,11,11],0x2,0xd0030010,1792⟩,
  ⟨[13,13,12,10,10,10],0x3,0xd0030030010,1793⟩,
  ⟨[13,13,12,11,10,10],0x2,0x30030010,1794⟩,
  ⟨[13,13,12,11,11,9],0x2,0x30030010,1795⟩,
  ⟨[13,13,12,11,11,10],0x2,0xd0030010,1796⟩,
  ⟨[13,13,12,12,10,10],0x2,0xd0030010,1798⟩,
  ⟨[13,13,12,12,11,9],0x2,0x30030010,1799⟩,
  ⟨[13,13,12,12,12,8],0x2,0xd0030010,1802⟩,
  ⟨[13,13,13,10,10,10],0x2,0x30030010,1807⟩,
  ⟨[13,13,13,11,10,10],0x2,0xd0030010,1808⟩,
  ⟨[13,13,13,11,11,9],0x2,0x30030010,1809⟩,
  ⟨[14,10,10,10,10,10],0x3,0xd0030030010,1758⟩]
def gateData142 : Array RowGate := #[
  ⟨[14,11,10,10,10,10],0x3,0xd0030030010,1759⟩,
  ⟨[14,11,11,10,10,10],0x3,0xd0030030010,1760⟩,
  ⟨[14,11,11,11,10,10],0x3,0xd0030030010,1761⟩,
  ⟨[14,11,11,11,11,9],0x3,0xd0030030010,1762⟩,
  ⟨[14,12,10,10,10,10],0x3,0xd0030030010,1765⟩,
  ⟨[14,13,10,10,10,10],0x3,0x5b00d0030010,1787⟩,
  ⟨[15,10,10,10,10,10],0x3,0xd0030030010,1758⟩,
  ⟨[15,11,10,10,10,10],0x3,0xd0030030010,1759⟩,
  ⟨[10,10,10,10,10,10,10],0x2,0x30030010,2181⟩,
  ⟨[11,10,10,10,10,10,10],0x2,0x30030010,2181⟩,
  ⟨[11,11,10,10,10,10,10],0x2,0xd0030010,2193⟩,
  ⟨[11,11,11,10,10,10,10],0x2,0x5b0030010,2194⟩,
  ⟨[11,11,11,11,10,10,10],0x2,0xd0030010,2195⟩,
  ⟨[12,10,10,10,10,10,10],0x2,0x30030010,2181⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 2286
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [183,183,183,183,183,183,183,183,183,183,183,2,204,204,204,204,204,204,204,204,204,2,222,222,222,222,222,222,222,222,2,237,237,237,237,237,237,2,249,249,249,249,249,2,258,258,258,2,264,264,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [679,679,679,679,679,679,113,764,764,764,764,764,113,843,843,843,113,904,904,113,113,113,113,113,113,113,113,113,113,113,113,113,3,773,773,773,773,129,849,849,849,129,907,129,129,129,129,129,129,129,129,129,129,129,129,129,3,854,854,146,909,146,146,146,146,146,146,146,146,146,146,146,146,3,164,164,164,164,164,164,164,164,164,164,164,164,3,184,184,184,184,184,184,184,184,184,184,3,205,205,205,205,205,205,205,205,205,3,223,223,223,223,223,223,223,3,238,238,238,238,238,238,3,250,250,250,250,3,259,259,259,3,265,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [1246,1246,1246,1246,1246,1246,383,1371,1371,1371,1371,383,1528,1528,1528,383,1673,383,383,383,383,383,383,383,383,383,383,383,63,1409,1409,1409,1409,426,1556,1556,426,1687,426,426,426,426,426,426,426,426,426,426,63,1583,1583,481,481,481,481,481,481,481,481,481,481,481,63,549,549,549,549,549,549,549,549,549,63,631,631,631,631,631,631,631,631,63,723,723,723,723,723,723,63,813,813,813,813,813,63,886,886,886,63,930,930,63,63,63,63,63,63,63,63,63,63,63,63,63,63,4,1416,1416,1416,437,1560,1560,437,437,437,437,437,437,437,437,437,437,437,74,1586,492,492,492,492,492,492,492,492,492,492,74,560,560,560,560,560,560,560,560,560,74,642,642,642,642,642,642,642,74,734,734,734,734,734,734,74,822,822,822,822,74,892,892,892,74,933,74,74,74,74,74,74,74,74,74,74,74,74,74,4,1588,504,504,504,504,504,504,504,504,504,504,86,572,572,572,572,572,572,572,572,86,654,654,654,654,654,654,654,86,745,745,745,745,745,86,830,830,830,830,86,897,897,86,935,86,86,86,86,86,86,86,86,86,86,86,86,86,4,585,585,585,585,585,585,585,585,99,667,667,667,667,667,667,99,755,755,755,755,755,99,837,837,837,99,901,901,99,99,99,99,99,99,99,99,99,99,99,99,99,4,680,680,680,680,680,680,114,765,765,765,765,114,844,844,844,114,905,114,114,114,114,114,114,114,114,114,114,114,114,114,4,774,774,774,774,130,850,850,130,908,130,130,130,130,130,130,130,130,130,130,130,130,4,855,855,147,147,147,147,147,147,147,147,147,147,147,147,147,4,165,165,165,165,165,165,165,165,165,165,165,4,185,185,185,185,185,185,185,185,185,185,4,206,206,206,206,206,206,206,206,4,224,224,224,224,224,224,224,4,239,239,239,239,239,4,251,251,251,251,4,260,260,4,266,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [1927,1927,1927,1036,2020,2020,1036,1036,1036,1036,1036,1036,1036,1036,1036,311,2057,1089,1089,1089,1089,1089,1089,1089,1089,1089,311,1174,1174,1174,1174,1174,1174,1174,311,1301,1301,1301,1301,1301,1301,311,1466,1466,1466,1466,311,1632,1632,1632,311,1732,311,311,311,311,311,311,311,311,311,311,311,46,2065,1112,1112,1112,1112,1112,1112,1112,1112,334,1197,1197,1197,1197,1197,1197,1197,334,1324,1324,1324,1324,1324,334,1489,1489,1489,1489,334,1650,1650,334,1740,334,334,334,334,334,334,334,334,334,334,334,46,1229,1229,1229,1229,1229,1229,366,1356,1356,1356,1356,1356,366,1517,1517,1517,366,1668,1668,366,366,366,366,366,366,366,366,366,366,366,46,1394,1394,1394,1394,409,1547,1547,1547,409,1684,409,409,409,409,409,409,409,409,409,409,409,46,1576,1576,464,1694,464,464,464,464,464,464,464,464,464,464,46,532,532,532,532,532,532,532,532,532,532,46,614,614,614,614,614,614,614,614,46,706,706,706,706,706,706,706,46,796,796,796,796,796,46,873,873,873,873,46,923,923,46,942,46,46,46,46,46,46,46,46,46,46,46,46,46,5,1120,1120,1120,1120,1120,1120,1120,1120,342,1205,1205,1205,1205,1205,1205,342,1332,1332,1332,1332,1332,342,1496,1496,1496,342,1654,1654,342,342,342,342,342,342,342,342,342,342,342,54,1237,1237,1237,1237,1237,1237,374,1364,1364,1364,1364,374,1523,1523,1523,374,1671,374,374,374,374,374,374,374,374,374,374,374,54,1402,1402,1402,1402,417,1552,1552,417,1686,417,417,417,417,417,417,417,417,417,417,54,1580,1580,472,472,472,472,472,472,472,472,472,472,472,54,540,540,540,540,540,540,540,540,540,54,622,622,622,622,622,622,622,622,54,714,714,714,714,714,714,54,804,804,804,804,804,54,880,880,880,54,927,927,54,54,54,54,54,54,54,54,54,54,54,54,54,54,5,1247,1247,1247,1247,1247,384,1372,1372,1372,1372,384,1529,1529,384,1674,384,384,384,384,384,384,384,384,384,384,64,1410,1410,1410,427,1557,1557,427,427,427,427,427,427,427,427,427,427,427,64,1584,482,482,482,482,482,482,482,482,482,482,64,550,550,550,550,550,550,550,550,550,64,632,632,632,632,632,632,632,64,724,724,724,724,724,724,64,814,814,814,814,64,887,887,887,64,931,64,64,64,64,64,64,64,64,64,64,64,64,64,5,1417,1417,1417,438,1561,438,438,438,438,438,438,438,438,438,438,75,1587,493,493,493,493,493,493,493,493,493,493,75,561,561,561,561,561,561,561,561,75,643,643,643,643,643,643,643,75,735,735,735,735,735,75,823,823,823,823,75,893,893,75,934,75,75,75,75,75,75,75,75,75,75,75,75,75,5,505,505,505,505,505,505,505,505,505,87,573,573,573,573,573,573,573,573,87,655,655,655,655,655,655,87,746,746,746,746,746,87,831,831,831,87,898,898,87,87,87,87,87,87,87,87,87,87,87,87,87,5,586,586,586,586,586,586,586,100,668,668,668,668,668,668,100,756,756,756,756,100,838,838,838,100,902,100,100,100,100,100,100,100,100,100,100,100,100,100,5,681,681,681,681,681,115,766,766,766,766,115,845,845,115,906,115,115,115,115,115,115,115,115,115,115,115,115,5,775,775,775,131,851,851,131,131,131,131,131,131,131,131,131,131,131,131,131,5,856,148,148,148,148,148,148,148,148,148,148,148,148,5,166,166,166,166,166,166,166,166,166,166,166,5,186,186,186,186,186,186,186,186,186,5,207,207,207,207,207,207,207,207,5,225,225,225,225,225,225,5,240,240,240,240,240,5,252,252,252,5,261,261,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [2231,2230,2232,1780,2253,1780,1780,1780,1780,1780,1780,1780,1780,958,2267,1802,1802,1802,1802,1802,1802,1802,958,1852,1852,1852,1852,1852,1852,958,1949,1949,1949,1949,958,2081,2081,2081,958,2163,958,958,958,958,958,958,958,958,958,958,276,1816,1816,1816,1816,1816,1816,1816,972,1866,1866,1866,1866,1866,972,1963,1963,1963,1963,972,2095,2095,972,2171,972,972,972,972,972,972,972,972,972,276,1895,1895,1895,1895,1895,1001,1991,1991,1991,1001,2117,2117,1001,1001,1001,1001,1001,1001,1001,1001,1001,1001,276,2032,2032,2032,1054,2137,1054,1054,1054,1054,1054,1054,1054,1054,1054,276,2148,1139,1139,1139,1139,1139,1139,1139,1139,1139,276,1266,1266,1266,1266,1266,1266,1266,276,1431,1431,1431,1431,1431,1431,276,1598,1598,1598,1598,276,1707,1707,1707,276,1752,276,276,276,276,276,276,276,276,276,276,276,276,35,1825,1825,1825,1825,1825,1825,981,1875,1875,1875,1875,1875,981,1972,1972,1972,981,2103,2103,981,981,981,981,981,981,981,981,981,981,285,1904,1904,1904,1904,1010,2000,2000,2000,1010,2123,1010,1010,1010,1010,1010,1010,1010,1010,1010,285,2041,2041,1063,2141,1063,1063,1063,1063,1063,1063,1063,1063,1063,285,1148,1148,1148,1148,1148,1148,1148,1148,285,1275,1275,1275,1275,1275,1275,1275,285,1440,1440,1440,1440,1440,285,1607,1607,1607,1607,285,1716,1716,285,1756,285,285,285,285,285,285,285,285,285,285,285,35,1918,1918,1918,1918,1025,2013,2013,1025,2128,1025,1025,1025,1025,1025,1025,1025,1025,1025,300,2052,2052,1078,1078,1078,1078,1078,1078,1078,1078,1078,300,1163,1163,1163,1163,1163,1163,1163,1163,300,1290,1290,1290,1290,1290,1290,300,1455,1455,1455,1455,1455,300,1622,1622,1622,300,1727,1727,300,300,300,300,300,300,300,300,300,300,300,300,35,2062,1101,1101,1101,1101,1101,1101,1101,1101,1101,323,1186,1186,1186,1186,1186,1186,1186,323,1313,1313,1313,1313,1313,1313,323,1478,1478,1478,1478,323,1641,1641,1641,323,1737,323,323,323,323,323,323,323,323,323,323,323,35,1218,1218,1218,1218,1218,1218,1218,355,1345,1345,1345,1345,1345,355,1506,1506,1506,1506,355,1661,1661,355,1743,355,355,355,355,355,355,355,355,355,355,355,35,1383,1383,1383,1383,1383,398,1537,1537,1537,398,1679,1679,398,398,398,398,398,398,398,398,398,398,398,35,1567,1567,1567,453,1691,453,453,453,453,453,453,453,453,453,453,453,35,1697,521,521,521,521,521,521,521,521,521,521,35,603,603,603,603,603,603,603,603,603,35,695,695,695,695,695,695,695,35,785,785,785,785,785,785,35,862,862,862,862,35,914,914,914,35,939,35,35,35,35,35,35,35,35,35,35,35,35,35,35,6,1830,1830,1830,1830,1830,1830,986,1880,1880,1880,1880,986,1977,1977,1977,986,2106,986,986,986,986,986,986,986,986,986,290,1909,1909,1909,1909,1015,2005,2005,1015,2125,1015,1015,1015,1015,1015,1015,1015,1015,1015,290,2045,2045,1068,1068,1068,1068,1068,1068,1068,1068,1068,290,1153,1153,1153,1153,1153,1153,1153,1153,290,1280,1280,1280,1280,1280,1280,290,1445,1445,1445,1445,1445,290,1612,1612,1612,290,1720,1720,290,290,290,290,290,290,290,290,290,290,290,290,40,1923,1923,1923,1030,2017,2017,1030,1030,1030,1030,1030,1030,1030,1030,1030,305,2055,1083,1083,1083,1083,1083,1083,1083,1083,1083,305,1168,1168,1168,1168,1168,1168,1168,305,1295,1295,1295,1295,1295,1295,305,1460,1460,1460,1460,305,1627,1627,1627,305,1730,305,305,305,305,305,305,305,305,305,305,305,40,2064,1106,1106,1106,1106,1106,1106,1106,1106,328,1191,1191,1191,1191,1191,1191,1191,328,1318,1318,1318,1318,1318,328,1483,1483,1483,1483,328,1646,1646,328,1739,328,328,328,328,328,328,328,328,328,328,328,40,1223,1223,1223,1223,1223,1223,360,1350,1350,1350,1350,1350,360,1511,1511,1511,360,1665,1665,360,360,360,360,360,360,360,360,360,360,360,40,1388,1388,1388,1388,403,1542,1542,1542,403,1682,403,403,403,403,403,403,403,403,403,403,403,40,1572,1572,458,1693,458,458,458,458,458,458,458,458,458,458,40,526,526,526,526,526,526,526,526,526,526,40,608,608,608,608,608,608,608,608,40,700,700,700,700,700,700,700,40,790,790,790,790,790,40,867,867,867,867,40,919,919,40,941,40,40,40,40,40,40,40,40,40,40,40,40,40,6,1928,1928,1928,1037,2021,1037,1037,1037,1037,1037,1037,1037,1037,1037,312,2058,1090,1090,1090,1090,1090,1090,1090,1090,312,1175,1175,1175,1175,1175,1175,1175,312,1302,1302,1302,1302,1302,312,1467,1467,1467,1467,312,1633,1633,312,1733,312,312,312,312,312,312,312,312,312,312,312,47,1113,1113,1113,1113,1113,1113,1113,1113,335,1198,1198,1198,1198,1198,1198,335,1325,1325,1325,1325,1325,335,1490,1490,1490,335,1651,1651,335,335,335,335,335,335,335,335,335,335,335,47,1230,1230,1230,1230,1230,1230,367,1357,1357,1357,1357,367,1518,1518,1518,367,1669,367,367,367,367,367,367,367,367,367,367,367,47,1395,1395,1395,1395,410,1548,1548,410,1685,410,410,410,410,410,410,410,410,410,410,47,1577,1577,465,465,465,465,465,465,465,465,465,465,465,47,533,533,533,533,533,533,533,533,533,47,615,615,615,615,615,615,615,615,47,707,707,707,707,707,707,47,797,797,797,797,797,47,874,874,874,47,924,924,47,47,47,47,47,47,47,47,47,47,47,47,47,47,6,1121,1121,1121,1121,1121,1121,1121,343,1206,1206,1206,1206,1206,1206,343,1333,1333,1333,1333,343,1497,1497,1497,343,1655,343,343,343,343,343,343,343,343,343,343,343,55,1238,1238,1238,1238,1238,375,1365,1365,1365,1365,375,1524,1524,375,1672,375,375,375,375,375,375,375,375,375,375,55,1403,1403,1403,418,1553,1553,418,418,418,418,418,418,418,418,418,418,418,55,1581,473,473,473,473,473,473,473,473,473,473,55,541,541,541,541,541,541,541,541,541,55,623,623,623,623,623,623,623,55,715,715,715,715,715,715,55,805,805,805,805,55,881,881,881,55,928,55,55,55,55,55,55,55,55,55,55,55,55,55,6,1248,1248,1248,1248,1248,385,1373,1373,1373,385,1530,1530,385,385,385,385,385,385,385,385,385,385,385,65,1411,1411,1411,428,1558,428,428,428,428,428,428,428,428,428,428,65,1585,483,483,483,483,483,483,483,483,483,483,65,551,551,551,551,551,551,551,551,65,633,633,633,633,633,633,633,65,725,725,725,725,725,65,815,815,815,815,65,888,888,65,932,65,65,65,65,65,65,65,65,65,65,65,65,65,6,1418,1418,439,1562,439,439,439,439,439,439,439,439,439,439,76,494,494,494,494,494,494,494,494,494,76,562,562,562,562,562,562,562,562,76,644,644,644,644,644,644,76,736,736,736,736,736,76,824,824,824,76,894,894,76,76,76,76,76,76,76,76,76,76,76,76,76,6,506,506,506,506,506,506,506,506,506,88,574,574,574,574,574,574,574,88,656,656,656,656,656,656,88,747,747,747,747,88,832,832,832,88,899,88,88,88,88,88,88,88,88,88,88,88,88,88,6,587,587,587,587,587,587,587,101,669,669,669,669,669,101,757,757,757,757,101,839,839,101,903,101,101,101,101,101,101,101,101,101,101,101,101,6,682,682,682,682,682,116,767,767,767,116,846,846,116,116,116,116,116,116,116,116,116,116,116,116,116,6,776,776,776,132,852,132,132,132,132,132,132,132,132,132,132,132,132,6,857,149,149,149,149,149,149,149,149,149,149,149,149,6,167,167,167,167,167,167,167,167,167,167,6,187,187,187,187,187,187,187,187,187,6,208,208,208,208,208,208,208,6,226,226,226,226,226,226,6,241,241,241,241,6,253,253,253,6,262,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [2197,2197,2197,2197,2197,2197,1762,2212,2212,2212,2212,1762,2237,2237,2237,1762,2275,1762,1762,1762,1762,1762,1762,1762,1762,946,2218,2218,2218,2218,1768,2242,2242,1768,2207,1768,1768,1768,1768,1768,1768,1768,1768,946,2258,2258,1790,1790,1790,1790,1790,1790,1790,1790,946,1840,1840,1840,1840,1840,1840,1840,946,1937,1937,1937,1937,1937,946,2069,2069,2069,2069,946,2152,2152,946,2179,946,946,946,946,946,946,946,946,946,946,269,2222,2222,2222,1773,2247,2247,1773,1773,1773,1773,1773,1773,1773,1773,951,2263,1795,1795,1795,1795,1795,1795,1795,1795,951,1845,1845,1845,1845,1845,1845,951,1942,1942,1942,1942,1942,951,2074,2074,2074,951,2157,2157,951,951,951,951,951,951,951,951,951,951,269,2270,1809,1809,1809,1809,1809,1809,1809,965,1859,1859,1859,1859,1859,1859,965,1956,1956,1956,1956,965,2088,2088,2088,965,2167,965,965,965,965,965,965,965,965,965,965,269,1888,1888,1888,1888,1888,994,1984,1984,1984,1984,994,2110,2110,994,2174,994,994,994,994,994,994,994,994,994,269,2025,2025,2025,1047,2131,2131,1047,1047,1047,1047,1047,1047,1047,1047,1047,1047,269,2144,1132,1132,1132,1132,1132,1132,1132,1132,1132,269,1259,1259,1259,1259,1259,1259,1259,1259,269,1424,1424,1424,1424,1424,1424,269,1591,1591,1591,1591,1591,269,1700,1700,1700,269,1746,1746,269,269,269,269,269,269,269,269,269,269,269,269,32,2224,2224,2224,1777,2251,1777,1777,1777,1777,1777,1777,1777,1777,955,2266,1799,1799,1799,1799,1799,1799,1799,955,1849,1849,1849,1849,1849,1849,955,1946,1946,1946,1946,955,2078,2078,2078,955,2161,955,955,955,955,955,955,955,955,955,955,273,1813,1813,1813,1813,1813,1813,1813,969,1863,1863,1863,1863,1863,969,1960,1960,1960,1960,969,2092,2092,969,2170,969,969,969,969,969,969,969,969,969,273,1892,1892,1892,1892,1892,998,1988,1988,1988,998,2114,2114,998,998,998,998,998,998,998,998,998,998,273,2029,2029,2029,1051,2135,1051,1051,1051,1051,1051,1051,1051,1051,1051,273,2147,1136,1136,1136,1136,1136,1136,1136,1136,1136,273,1263,1263,1263,1263,1263,1263,1263,273,1428,1428,1428,1428,1428,1428,273,1595,1595,1595,1595,273,1704,1704,1704,273,1750,273,273,273,273,273,273,273,273,273,273,273,273,32,1822,1822,1822,1822,1822,1822,978,1872,1872,1872,1872,1872,978,1969,1969,1969,978,2100,2100,978,978,978,978,978,978,978,978,978,978,282,1901,1901,1901,1901,1007,1997,1997,1997,1007,2121,1007,1007,1007,1007,1007,1007,1007,1007,1007,282,2038,2038,1060,2140,1060,1060,1060,1060,1060,1060,1060,1060,1060,282,1145,1145,1145,1145,1145,1145,1145,1145,282,1272,1272,1272,1272,1272,1272,1272,282,1437,1437,1437,1437,1437,282,1604,1604,1604,1604,282,1713,1713,282,1755,282,282,282,282,282,282,282,282,282,282,282,32,1915,1915,1915,1915,1022,2010,2010,1022,2127,1022,1022,1022,1022,1022,1022,1022,1022,1022,297,2049,2049,1075,1075,1075,1075,1075,1075,1075,1075,1075,297,1160,1160,1160,1160,1160,1160,1160,1160,297,1287,1287,1287,1287,1287,1287,297,1452,1452,1452,1452,1452,297,1619,1619,1619,297,1724,1724,297,297,297,297,297,297,297,297,297,297,297,297,32,2060,1098,1098,1098,1098,1098,1098,1098,1098,1098,320,1183,1183,1183,1183,1183,1183,1183,320,1310,1310,1310,1310,1310,1310,320,1475,1475,1475,1475,320,1638,1638,1638,320,1735,320,320,320,320,320,320,320,320,320,320,320,32,1215,1215,1215,1215,1215,1215,1215,352,1342,1342,1342,1342,1342,352,1503,1503,1503,1503,352,1658,1658,352,1742,352,352,352,352,352,352,352,352,352,352,352,32,1380,1380,1380,1380,1380,395,1534,1534,1534,395,1676,1676,395,395,395,395,395,395,395,395,395,395,395,32,1564,1564,1564,450,1689,450,450,450,450,450,450,450,450,450,450,450,32,1696,518,518,518,518,518,518,518,518,518,518,32,600,600,600,600,600,600,600,600,600,32,692,692,692,692,692,692,692,32,782,782,782,782,782,782,32,859,859,859,859,32,911,911,911,32,937,32,32,32,32,32,32,32,32,32,32,32,32,32,32,7,2227,2227,1781,2254,1781,1781,1781,1781,1781,1781,1781,959,1803,1803,1803,1803,1803,1803,1803,959,1853,1853,1853,1853,1853,959,1950,1950,1950,1950,959,2082,2082,959,2164,959,959,959,959,959,959,959,959,959,277,1817,1817,1817,1817,1817,1817,973,1867,1867,1867,1867,1867,973,1964,1964,1964,973,2096,2096,973,973,973,973,973,973,973,973,973,973,277,1896,1896,1896,1896,1002,1992,1992,1992,1002,2118,1002,1002,1002,1002,1002,1002,1002,1002,1002,277,2033,2033,1055,2138,1055,1055,1055,1055,1055,1055,1055,1055,1055,277,1140,1140,1140,1140,1140,1140,1140,1140,277,1267,1267,1267,1267,1267,1267,1267,277,1432,1432,1432,1432,1432,277,1599,1599,1599,1599,277,1708,1708,277,1753,277,277,277,277,277,277,277,277,277,277,277,36,1826,1826,1826,1826,1826,1826,982,1876,1876,1876,1876,982,1973,1973,1973,982,2104,982,982,982,982,982,982,982,982,982,286,1905,1905,1905,1905,1011,2001,2001,1011,2124,1011,1011,1011,1011,1011,1011,1011,1011,1011,286,2042,2042,1064,1064,1064,1064,1064,1064,1064,1064,1064,286,1149,1149,1149,1149,1149,1149,1149,1149,286,1276,1276,1276,1276,1276,1276,286,1441,1441,1441,1441,1441,286,1608,1608,1608,286,1717,1717,286,286,286,286,286,286,286,286,286,286,286,286,36,1919,1919,1919,1026,2014,2014,1026,1026,1026,1026,1026,1026,1026,1026,1026,301,2053,1079,1079,1079,1079,1079,1079,1079,1079,1079,301,1164,1164,1164,1164,1164,1164,1164,301,1291,1291,1291,1291,1291,1291,301,1456,1456,1456,1456,301,1623,1623,1623,301,1728,301,301,301,301,301,301,301,301,301,301,301,36,2063,1102,1102,1102,1102,1102,1102,1102,1102,324,1187,1187,1187,1187,1187,1187,1187,324,1314,1314,1314,1314,1314,324,1479,1479,1479,1479,324,1642,1642,324,1738,324,324,324,324,324,324,324,324,324,324,324,36,1219,1219,1219,1219,1219,1219,356,1346,1346,1346,1346,1346,356,1507,1507,1507,356,1662,1662,356,356,356,356,356,356,356,356,356,356,356,36,1384,1384,1384,1384,399,1538,1538,1538,399,1680,399,399,399,399,399,399,399,399,399,399,399,36,1568,1568,454,1692,454,454,454,454,454,454,454,454,454,454,36,522,522,522,522,522,522,522,522,522,522,36,604,604,604,604,604,604,604,604,36,696,696,696,696,696,696,696,36,786,786,786,786,786,36,863,863,863,863,36,915,915,36,940,36,36,36,36,36,36,36,36,36,36,36,36,36,7,1831,1831,1831,1831,1831,987,1881,1881,1881,1881,987,1978,1978,987,2107,987,987,987,987,987,987,987,987,987,291,1910,1910,1910,1016,2006,2006,1016,1016,1016,1016,1016,1016,1016,1016,1016,291,2046,1069,1069,1069,1069,1069,1069,1069,1069,1069,291,1154,1154,1154,1154,1154,1154,1154,291,1281,1281,1281,1281,1281,1281,291,1446,1446,1446,1446,291,1613,1613,1613,291,1721,291,291,291,291,291,291,291,291,291,291,291,41,1924,1924,1924,1031,2018,1031,1031,1031,1031,1031,1031,1031,1031,1031,306,2056,1084,1084,1084,1084,1084,1084,1084,1084,306,1169,1169,1169,1169,1169,1169,1169,306,1296,1296,1296,1296,1296,306,1461,1461,1461,1461,306,1628,1628,306,1731,306,306,306,306,306,306,306,306,306,306,306,41,1107,1107,1107,1107,1107,1107,1107,1107,329,1192,1192,1192,1192,1192,1192,329,1319,1319,1319,1319,1319,329,1484,1484,1484,329,1647,1647,329,329,329,329,329,329,329,329,329,329,329,41,1224,1224,1224,1224,1224,1224,361,1351,1351,1351,1351,361,1512,1512,1512,361,1666,361,361,361,361,361,361,361,361,361,361,361,41,1389,1389,1389,1389,404,1543,1543,404,1683,404,404,404,404,404,404,404,404,404,404,41,1573,1573,459,459,459,459,459,459,459,459,459,459,459,41,527,527,527,527,527,527,527,527,527,41,609,609,609,609,609,609,609,609,41,701,701,701,701,701,701,41,791,791,791,791,791,41,868,868,868,41,920,920,41,41,41,41,41,41,41,41,41,41,41,41,41,41,7,1929,1929,1038,2022,1038,1038,1038,1038,1038,1038,1038,1038,313,1091,1091,1091,1091,1091,1091,1091,1091,313,1176,1176,1176,1176,1176,1176,313,1303,1303,1303,1303,1303,313,1468,1468,1468,313,1634,1634,313,313,313,313,313,313,313,313,313,313,313,48,1114,1114,1114,1114,1114,1114,1114,336,1199,1199,1199,1199,1199,1199,336,1326,1326,1326,1326,336,1491,1491,1491,336,1652,336,336,336,336,336,336,336,336,336,336,336,48,1231,1231,1231,1231,1231,368,1358,1358,1358,1358,368,1519,1519,368,1670,368,368,368,368,368,368,368,368,368,368,48,1396,1396,1396,411,1549,1549,411,411,411,411,411,411,411,411,411,411,411,48,1578,466,466,466,466,466,466,466,466,466,466,48,534,534,534,534,534,534,534,534,534,48,616,616,616,616,616,616,616,48,708,708,708,708,708,708,48,798,798,798,798,48,875,875,875,48,925,48,48,48,48,48,48,48,48,48,48,48,48,48,7,1122,1122,1122,1122,1122,1122,1122,344,1207,1207,1207,1207,1207,344,1334,1334,1334,1334,344,1498,1498,344,1656,344,344,344,344,344,344,344,344,344,344,56,1239,1239,1239,1239,1239,376,1366,1366,1366,376,1525,1525,376,376,376,376,376,376,376,376,376,376,376,56,1404,1404,1404,419,1554,419,419,419,419,419,419,419,419,419,419,56,1582,474,474,474,474,474,474,474,474,474,474,56,542,542,542,542,542,542,542,542,56,624,624,624,624,624,624,624,56,716,716,716,716,716,56,806,806,806,806,56,882,882,56,929,56,56,56,56,56,56,56,56,56,56,56,56,56,7,1249,1249,1249,1249,386,1374,1374,1374,386,1531,386,386,386,386,386,386,386,386,386,386,66,1412,1412,429,1559,429,429,429,429,429,429,429,429,429,429,66,484,484,484,484,484,484,484,484,484,66,552,552,552,552,552,552,552,552,66,634,634,634,634,634,634,66,726,726,726,726,726,66,816,816,816,66,889,889,66,66,66,66,66,66,66,66,66,66,66,66,66,7,1419,1419,440,440,440,440,440,440,440,440,440,440,77,495,495,495,495,495,495,495,495,495,77,563,563,563,563,563,563,563,77,645,645,645,645,645,645,77,737,737,737,737,77,825,825,825,77,895,77,77,77,77,77,77,77,77,77,77,77,77,77,7,507,507,507,507,507,507,507,507,89,575,575,575,575,575,575,575,89,657,657,657,657,657,89,748,748,748,748,89,833,833,89,900,89,89,89,89,89,89,89,89,89,89,89,89,7,588,588,588,588,588,588,102,670,670,670,670,670,102,758,758,758,102,840,840,102,102,102,102,102,102,102,102,102,102,102,102,102,7,683,683,683,683,117,768,768,768,117,847,117,117,117,117,117,117,117,117,117,117,117,117,7,777,777,133,853,133,133,133,133,133,133,133,133,133,133,133,133,7,150,150,150,150,150,150,150,150,150,150,150,7,168,168,168,168,168,168,168,168,168,168,7,188,188,188,188,188,188,188,188,7,209,209,209,209,209,209,209,7,227,227,227,227,227,7,242,242,242,242,7,254,254,7,263,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [2280,2280,2280,2280,2181,2281,2281,2181,2285,2181,2181,2181,2181,2181,2181,2181,1758,2282,2282,2193,2193,2193,2193,2193,2193,2193,1758,2208,2208,2208,2208,2208,2208,1758,2233,2233,2233,2233,1758,2271,2271,2271,1758,2278,1758,1758,1758,1758,1758,1758,1758,1758,1758,943,2283,2194,2194,2194,2194,2194,2194,2194,1759,2209,2209,2209,2209,2209,1759,2234,2234,2234,2234,1759,2272,2272,1759,2279,1759,1759,1759,1759,1759,1759,1759,1759,943,2215,2215,2215,2215,2215,1765,2240,2240,2240,1765,2276,2276,1765,1765,1765,1765,1765,1765,1765,1765,1765,943,2255,2255,2255,1787,2277,1787,1787,1787,1787,1787,1787,1787,1787,943,2191,1837,1837,1837,1837,1837,1837,1837,1837,943,1934,1934,1934,1934,1934,1934,943,2066,2066,2066,2066,2066,943,2149,2149,2149,943,2176,2176,943,943,943,943,943,943,943,943,943,943,943,267,2284,2195,2195,2195,2195,2195,2195,1760,2210,2210,2210,2210,2210,1760,2235,2235,2235,1760,2273,2273,1760,1760,1760,1760,1760,1760,1760,1760,1760,944,2216,2216,2216,2216,1766,2184,2186,2192,1766,2187,1766,1766,1766,1766,1766,1766,1766,1766,944,2256,2256,1788,2190,1788,1788,1788,1788,1788,1788,1788,1788,944,1838,1838,1838,1838,1838,1838,1838,944,1935,1935,1935,1935,1935,1935,944,2067,2067,2067,2067,944,2150,2150,2150,944,2177,944,944,944,944,944,944,944,944,944,944,267,2220,2220,2220,2220,1771,2245,2245,1771,2189,1771,1771,1771,1771,1771,1771,1771,1771,949,2261,2261,1793,1793,1793,1793,1793,1793,1793,1793,949,1843,1843,1843,1843,1843,1843,1843,949,1940,1940,1940,1940,1940,949,2072,2072,2072,2072,949,2155,2155,949,2180,949,949,949,949,949,949,949,949,949,949,267,2268,1807,1807,1807,1807,1807,1807,1807,1807,963,1857,1857,1857,1857,1857,1857,963,1954,1954,1954,1954,1954,963,2086,2086,2086,963,2165,2165,963,963,963,963,963,963,963,963,963,963,267,1886,1886,1886,1886,1886,1886,992,1982,1982,1982,1982,992,2108,2108,2108,992,2172,992,992,992,992,992,992,992,992,992,992,267,2023,2023,2023,2023,1045,2129,2129,1045,2175,1045,1045,1045,1045,1045,1045,1045,1045,1045,267,2142,2142,1130,1130,1130,1130,1130,1130,1130,1130,1130,1130,267,1257,1257,1257,1257,1257,1257,1257,1257,267,1422,1422,1422,1422,1422,1422,1422,267,1589,1589,1589,1589,1589,267,1698,1698,1698,1698,267,1744,1744,267,1757,267,267,267,267,267,267,267,267,267,267,267,267,31,2196,2196,2196,2196,2196,2196,1761,2211,2211,2211,2211,1761,2236,2236,2236,1761,2274,1761,1761,1761,1761,1761,1761,1761,1761,945,2217,2217,2217,2217,1767,2241,2241,1767,2188,1767,1767,1767,1767,1767,1767,1767,1767,945,2257,2257,1789,1789,1789,1789,1789,1789,1789,1789,945,1839,1839,1839,1839,1839,1839,1839,945,1936,1936,1936,1936,1936,945,2068,2068,2068,2068,945,2151,2151,945,2178,945,945,945,945,945,945,945,945,945,945,268,2221,2221,2221,1772,2246,2246,1772,1772,1772,1772,1772,1772,1772,1772,950,2262,1794,1794,1794,1794,1794,1794,1794,1794,950,1844,1844,1844,1844,1844,1844,950,1941,1941,1941,1941,1941,950,2073,2073,2073,950,2156,2156,950,950,950,950,950,950,950,950,950,950,268,2269,1808,1808,1808,1808,1808,1808,1808,964,1858,1858,1858,1858,1858,1858,964,1955,1955,1955,1955,964,2087,2087,2087,964,2166,964,964,964,964,964,964,964,964,964,964,268,1887,1887,1887,1887,1887,993,1983,1983,1983,1983,993,2109,2109,993,2173,993,993,993,993,993,993,993,993,993,268,2024,2024,2024,1046,2130,2130,1046,1046,1046,1046,1046,1046,1046,1046,1046,1046,268,2143,1131,1131,1131,1131,1131,1131,1131,1131,1131,268,1258,1258,1258,1258,1258,1258,1258,1258,268,1423,1423,1423,1423,1423,1423,268,1590,1590,1590,1590,1590,268,1699,1699,1699,268,1745,1745,268,268,268,268,268,268,268,268,268,268,268,268,31,2182,2183,2185,1776,2250,1776,1776,1776,1776,1776,1776,1776,1776,954,2265,1798,1798,1798,1798,1798,1798,1798,954,1848,1848,1848,1848,1848,1848,954,1945,1945,1945,1945,954,2077,2077,2077,954,2160,954,954,954,954,954,954,954,954,954,954,272,1812,1812,1812,1812,1812,1812,1812,968,1862,1862,1862,1862,1862,968,1959,1959,1959,1959,968,2091,2091,968,2169,968,968,968,968,968,968,968,968,968,272,1891,1891,1891,1891,1891,997,1987,1987,1987,997,2113,2113,997,997,997,997,997,997,997,997,997,997,272,2028,2028,2028,1050,2134,1050,1050,1050,1050,1050,1050,1050,1050,1050,272,2146,1135,1135,1135,1135,1135,1135,1135,1135,1135,272,1262,1262,1262,1262,1262,1262,1262,272,1427,1427,1427,1427,1427,1427,272,1594,1594,1594,1594,272,1703,1703,1703,272,1749,272,272,272,272,272,272,272,272,272,272,272,272,31,1821,1821,1821,1821,1821,1821,977,1871,1871,1871,1871,1871,977,1968,1968,1968,977,2099,2099,977,977,977,977,977,977,977,977,977,977,281,1900,1900,1900,1900,1006,1996,1996,1996,1006,2120,1006,1006,1006,1006,1006,1006,1006,1006,1006,281,2037,2037,1059,2139,1059,1059,1059,1059,1059,1059,1059,1059,1059,281,1144,1144,1144,1144,1144,1144,1144,1144,281,1271,1271,1271,1271,1271,1271,1271,281,1436,1436,1436,1436,1436,281,1603,1603,1603,1603,281,1712,1712,281,1754,281,281,281,281,281,281,281,281,281,281,281,31,1914,1914,1914,1914,1021,2009,2009,1021,2126,1021,1021,1021,1021,1021,1021,1021,1021,1021,296,2048,2048,1074,1074,1074,1074,1074,1074,1074,1074,1074,296,1159,1159,1159,1159,1159,1159,1159,1159,296,1286,1286,1286,1286,1286,1286,296,1451,1451,1451,1451,1451,296,1618,1618,1618,296,1723,1723,296,296,296,296,296,296,296,296,296,296,296,296,31,2059,1097,1097,1097,1097,1097,1097,1097,1097,1097,319,1182,1182,1182,1182,1182,1182,1182,319,1309,1309,1309,1309,1309,1309,319,1474,1474,1474,1474,319,1637,1637,1637,319,1734,319,319,319,319,319,319,319,319,319,319,319,31,1214,1214,1214,1214,1214,1214,1214,351,1341,1341,1341,1341,1341,351,1502,1502,1502,1502,351,1657,1657,351,1741,351,351,351,351,351,351,351,351,351,351,351,31,1379,1379,1379,1379,1379,394,1533,1533,1533,394,1675,1675,394,394,394,394,394,394,394,394,394,394,394,31,1563,1563,1563,449,1688,449,449,449,449,449,449,449,449,449,449,449,31,1695,517,517,517,517,517,517,517,517,517,517,31,599,599,599,599,599,599,599,599,599,31,691,691,691,691,691,691,691,31,781,781,781,781,781,781,31,858,858,858,858,31,910,910,910,31,936,31,31,31,31,31,31,31,31,31,31,31,31,31,31,8,2198,2198,2198,2198,2198,1763,2213,2213,2213,2213,1763,2238,2238,1763,2206,1763,1763,1763,1763,1763,1763,1763,1763,947,2219,2219,2219,1769,2243,2243,1769,1769,1769,1769,1769,1769,1769,1769,947,2259,1791,1791,1791,1791,1791,1791,1791,1791,947,1841,1841,1841,1841,1841,1841,947,1938,1938,1938,1938,1938,947,2070,2070,2070,947,2153,2153,947,947,947,947,947,947,947,947,947,947,270,2201,2203,2205,1774,2248,1774,1774,1774,1774,1774,1774,1774,1774,952,2264,1796,1796,1796,1796,1796,1796,1796,952,1846,1846,1846,1846,1846,1846,952,1943,1943,1943,1943,952,2075,2075,2075,952,2158,952,952,952,952,952,952,952,952,952,952,270,1810,1810,1810,1810,1810,1810,1810,966,1860,1860,1860,1860,1860,966,1957,1957,1957,1957,966,2089,2089,966,2168,966,966,966,966,966,966,966,966,966,270,1889,1889,1889,1889,1889,995,1985,1985,1985,995,2111,2111,995,995,995,995,995,995,995,995,995,995,270,2026,2026,2026,1048,2132,1048,1048,1048,1048,1048,1048,1048,1048,1048,270,2145,1133,1133,1133,1133,1133,1133,1133,1133,1133,270,1260,1260,1260,1260,1260,1260,1260,270,1425,1425,1425,1425,1425,1425,270,1592,1592,1592,1592,270,1701,1701,1701,270,1747,270,270,270,270,270,270,270,270,270,270,270,270,33,2225,2225,1778,2252,1778,1778,1778,1778,1778,1778,1778,956,1800,1800,1800,1800,1800,1800,1800,956,1850,1850,1850,1850,1850,956,1947,1947,1947,1947,956,2079,2079,956,2162,956,956,956,956,956,956,956,956,956,274,1814,1814,1814,1814,1814,1814,970,1864,1864,1864,1864,1864,970,1961,1961,1961,970,2093,2093,970,970,970,970,970,970,970,970,970,970,274,1893,1893,1893,1893,999,1989,1989,1989,999,2115,999,999,999,999,999,999,999,999,999,274,2030,2030,1052,2136,1052,1052,1052,1052,1052,1052,1052,1052,1052,274,1137,1137,1137,1137,1137,1137,1137,1137,274,1264,1264,1264,1264,1264,1264,1264,274,1429,1429,1429,1429,1429,274,1596,1596,1596,1596,274,1705,1705,274,1751,274,274,274,274,274,274,274,274,274,274,274,33,1823,1823,1823,1823,1823,1823,979,1873,1873,1873,1873,979,1970,1970,1970,979,2101,979,979,979,979,979,979,979,979,979,283,1902,1902,1902,1902,1008,1998,1998,1008,2122,1008,1008,1008,1008,1008,1008,1008,1008,1008,283,2039,2039,1061,1061,1061,1061,1061,1061,1061,1061,1061,283,1146,1146,1146,1146,1146,1146,1146,1146,283,1273,1273,1273,1273,1273,1273,283,1438,1438,1438,1438,1438,283,1605,1605,1605,283,1714,1714,283,283,283,283,283,283,283,283,283,283,283,283,33,1916,1916,1916,1023,2011,2011,1023,1023,1023,1023,1023,1023,1023,1023,1023,298,2050,1076,1076,1076,1076,1076,1076,1076,1076,1076,298,1161,1161,1161,1161,1161,1161,1161,298,1288,1288,1288,1288,1288,1288,298,1453,1453,1453,1453,298,1620,1620,1620,298,1725,298,298,298,298,298,298,298,298,298,298,298,33,2061,1099,1099,1099,1099,1099,1099,1099,1099,321,1184,1184,1184,1184,1184,1184,1184,321,1311,1311,1311,1311,1311,321,1476,1476,1476,1476,321,1639,1639,321,1736,321,321,321,321,321,321,321,321,321,321,321,33,1216,1216,1216,1216,1216,1216,353,1343,1343,1343,1343,1343,353,1504,1504,1504,353,1659,1659,353,353,353,353,353,353,353,353,353,353,353,33,1381,1381,1381,1381,396,1535,1535,1535,396,1677,396,396,396,396,396,396,396,396,396,396,396,33,1565,1565,451,1690,451,451,451,451,451,451,451,451,451,451,33,519,519,519,519,519,519,519,519,519,519,33,601,601,601,601,601,601,601,601,33,693,693,693,693,693,693,693,33,783,783,783,783,783,33,860,860,860,860,33,912,912,33,938,33,33,33,33,33,33,33,33,33,33,33,33,33,8,2228,2228,1782,1782,1782,1782,1782,1782,1782,1782,960,1804,1804,1804,1804,1804,1804,960,1854,1854,1854,1854,1854,960,1951,1951,1951,960,2083,2083,960,960,960,960,960,960,960,960,960,960,278,1818,1818,1818,1818,1818,1818,974,1868,1868,1868,1868,974,1965,1965,1965,974,2097,974,974,974,974,974,974,974,974,974,278,1897,1897,1897,1897,1003,1993,1993,1003,2119,1003,1003,1003,1003,1003,1003,1003,1003,1003,278,2034,2034,1056,1056,1056,1056,1056,1056,1056,1056,1056,278,1141,1141,1141,1141,1141,1141,1141,1141,278,1268,1268,1268,1268,1268,1268,278,1433,1433,1433,1433,1433,278,1600,1600,1600,278,1709,1709,278,278,278,278,278,278,278,278,278,278,278,278,37,1827,1827,1827,1827,1827,983,1877,1877,1877,1877,983,1974,1974,983,2105,983,983,983,983,983,983,983,983,983,287,1906,1906,1906,1012,2002,2002,1012,1012,1012,1012,1012,1012,1012,1012,1012,287,2043,1065,1065,1065,1065,1065,1065,1065,1065,1065,287,1150,1150,1150,1150,1150,1150,1150,287,1277,1277,1277,1277,1277,1277,287,1442,1442,1442,1442,287,1609,1609,1609,287,1718,287,287,287,287,287,287,287,287,287,287,287,37,1920,1920,1920,1027,2015,1027,1027,1027,1027,1027,1027,1027,1027,1027,302,2054,1080,1080,1080,1080,1080,1080,1080,1080,302,1165,1165,1165,1165,1165,1165,1165,302,1292,1292,1292,1292,1292,302,1457,1457,1457,1457,302,1624,1624,302,1729,302,302,302,302,302,302,302,302,302,302,302,37,1103,1103,1103,1103,1103,1103,1103,1103,325,1188,1188,1188,1188,1188,1188,325,1315,1315,1315,1315,1315,325,1480,1480,1480,325,1643,1643,325,325,325,325,325,325,325,325,325,325,325,37,1220,1220,1220,1220,1220,1220,357,1347,1347,1347,1347,357,1508,1508,1508,357,1663,357,357,357,357,357,357,357,357,357,357,357,37,1385,1385,1385,1385,400,1539,1539,400,1681,400,400,400,400,400,400,400,400,400,400,37,1569,1569,455,455,455,455,455,455,455,455,455,455,455,37,523,523,523,523,523,523,523,523,523,37,605,605,605,605,605,605,605,605,37,697,697,697,697,697,697,37,787,787,787,787,787,37,864,864,864,37,916,916,37,37,37,37,37,37,37,37,37,37,37,37,37,37,8,1832,1832,1832,1832,1832,988,1882,1882,1882,988,1979,1979,988,988,988,988,988,988,988,988,988,292,1911,1911,1911,1017,2007,1017,1017,1017,1017,1017,1017,1017,1017,1017,292,2047,1070,1070,1070,1070,1070,1070,1070,1070,292,1155,1155,1155,1155,1155,1155,1155,292,1282,1282,1282,1282,1282,292,1447,1447,1447,1447,292,1614,1614,292,1722,292,292,292,292,292,292,292,292,292,292,292,42,1925,1925,1032,2019,1032,1032,1032,1032,1032,1032,1032,1032,307,1085,1085,1085,1085,1085,1085,1085,1085,307,1170,1170,1170,1170,1170,1170,307,1297,1297,1297,1297,1297,307,1462,1462,1462,307,1629,1629,307,307,307,307,307,307,307,307,307,307,307,42,1108,1108,1108,1108,1108,1108,1108,330,1193,1193,1193,1193,1193,1193,330,1320,1320,1320,1320,330,1485,1485,1485,330,1648,330,330,330,330,330,330,330,330,330,330,330,42,1225,1225,1225,1225,1225,362,1352,1352,1352,1352,362,1513,1513,362,1667,362,362,362,362,362,362,362,362,362,362,42,1390,1390,1390,405,1544,1544,405,405,405,405,405,405,405,405,405,405,405,42,1574,460,460,460,460,460,460,460,460,460,460,42,528,528,528,528,528,528,528,528,528,42,610,610,610,610,610,610,610,42,702,702,702,702,702,702,42,792,792,792,792,42,869,869,869,42,921,42,42,42,42,42,42,42,42,42,42,42,42,42,8,1930,1930,1039,1039,1039,1039,1039,1039,1039,1039,1039,314,1092,1092,1092,1092,1092,1092,1092,314,1177,1177,1177,1177,1177,1177,314,1304,1304,1304,1304,314,1469,1469,1469,314,1635,314,314,314,314,314,314,314,314,314,314,314,49,1115,1115,1115,1115,1115,1115,1115,337,1200,1200,1200,1200,1200,337,1327,1327,1327,1327,337,1492,1492,337,1653,337,337,337,337,337,337,337,337,337,337,49,1232,1232,1232,1232,1232,369,1359,1359,1359,369,1520,1520,369,369,369,369,369,369,369,369,369,369,369,49,1397,1397,1397,412,1550,412,412,412,412,412,412,412,412,412,412,49,1579,467,467,467,467,467,467,467,467,467,467,49,535,535,535,535,535,535,535,535,49,617,617,617,617,617,617,617,49,709,709,709,709,709,49,799,799,799,799,49,876,876,49,926,49,49,49,49,49,49,49,49,49,49,49,49,49,8,1123,1123,1123,1123,1123,1123,345,1208,1208,1208,1208,1208,345,1335,1335,1335,345,1499,1499,345,345,345,345,345,345,345,345,345,345,345,57,1240,1240,1240,1240,377,1367,1367,1367,377,1526,377,377,377,377,377,377,377,377,377,377,57,1405,1405,420,1555,420,420,420,420,420,420,420,420,420,420,57,475,475,475,475,475,475,475,475,475,57,543,543,543,543,543,543,543,543,57,625,625,625,625,625,625,57,717,717,717,717,717,57,807,807,807,57,883,883,57,57,57,57,57,57,57,57,57,57,57,57,57,8,1250,1250,1250,1250,387,1375,1375,387,1532,387,387,387,387,387,387,387,387,387,387,67,1413,1413,430,430,430,430,430,430,430,430,430,430,67,485,485,485,485,485,485,485,485,485,67,553,553,553,553,553,553,553,67,635,635,635,635,635,635,67,727,727,727,727,67,817,817,817,67,890,67,67,67,67,67,67,67,67,67,67,67,67,67,8,1420,441,441,441,441,441,441,441,441,441,441,78,496,496,496,496,496,496,496,496,78,564,564,564,564,564,564,564,78,646,646,646,646,646,78,738,738,738,738,78,826,826,78,896,78,78,78,78,78,78,78,78,78,78,78,78,8,508,508,508,508,508,508,508,508,90,576,576,576,576,576,576,90,658,658,658,658,658,90,749,749,749,90,834,834,90,90,90,90,90,90,90,90,90,90,90,90,90,8,589,589,589,589,589,589,103,671,671,671,671,103,759,759,759,103,841,103,103,103,103,103,103,103,103,103,103,103,103,8,684,684,684,684,118,769,769,118,848,118,118,118,118,118,118,118,118,118,118,118,118,8,778,778,134,134,134,134,134,134,134,134,134,134,134,134,8,151,151,151,151,151,151,151,151,151,151,151,8,169,169,169,169,169,169,169,169,169,8,189,189,189,189,189,189,189,189,8,210,210,210,210,210,210,8,228,228,228,228,228,8,243,243,243,8,255,255,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [2199,2199,2199,2199,2199,1764,2214,2214,2214,1764,2239,2239,1764,1764,1764,1764,1764,1764,1764,1764,948,2200,2202,2204,1770,2244,1770,1770,1770,1770,1770,1770,1770,1770,948,2260,1792,1792,1792,1792,1792,1792,1792,948,1842,1842,1842,1842,1842,1842,948,1939,1939,1939,1939,948,2071,2071,2071,948,2154,948,948,948,948,948,948,948,948,948,948,271,2223,2223,1775,2249,1775,1775,1775,1775,1775,1775,1775,953,1797,1797,1797,1797,1797,1797,1797,953,1847,1847,1847,1847,1847,953,1944,1944,1944,1944,953,2076,2076,953,2159,953,953,953,953,953,953,953,953,953,271,1811,1811,1811,1811,1811,1811,967,1861,1861,1861,1861,1861,967,1958,1958,1958,967,2090,2090,967,967,967,967,967,967,967,967,967,967,271,1890,1890,1890,1890,996,1986,1986,1986,996,2112,996,996,996,996,996,996,996,996,996,271,2027,2027,1049,2133,1049,1049,1049,1049,1049,1049,1049,1049,1049,271,1134,1134,1134,1134,1134,1134,1134,1134,271,1261,1261,1261,1261,1261,1261,1261,271,1426,1426,1426,1426,1426,271,1593,1593,1593,1593,271,1702,1702,271,1748,271,271,271,271,271,271,271,271,271,271,271,34,2226,2226,1779,1779,1779,1779,1779,1779,1779,1779,957,1801,1801,1801,1801,1801,1801,957,1851,1851,1851,1851,1851,957,1948,1948,1948,957,2080,2080,957,957,957,957,957,957,957,957,957,957,275,1815,1815,1815,1815,1815,1815,971,1865,1865,1865,1865,971,1962,1962,1962,971,2094,971,971,971,971,971,971,971,971,971,275,1894,1894,1894,1894,1000,1990,1990,1000,2116,1000,1000,1000,1000,1000,1000,1000,1000,1000,275,2031,2031,1053,1053,1053,1053,1053,1053,1053,1053,1053,275,1138,1138,1138,1138,1138,1138,1138,1138,275,1265,1265,1265,1265,1265,1265,275,1430,1430,1430,1430,1430,275,1597,1597,1597,275,1706,1706,275,275,275,275,275,275,275,275,275,275,275,275,34,1824,1824,1824,1824,1824,980,1874,1874,1874,1874,980,1971,1971,980,2102,980,980,980,980,980,980,980,980,980,284,1903,1903,1903,1009,1999,1999,1009,1009,1009,1009,1009,1009,1009,1009,1009,284,2040,1062,1062,1062,1062,1062,1062,1062,1062,1062,284,1147,1147,1147,1147,1147,1147,1147,284,1274,1274,1274,1274,1274,1274,284,1439,1439,1439,1439,284,1606,1606,1606,284,1715,284,284,284,284,284,284,284,284,284,284,284,34,1917,1917,1917,1024,2012,1024,1024,1024,1024,1024,1024,1024,1024,1024,299,2051,1077,1077,1077,1077,1077,1077,1077,1077,299,1162,1162,1162,1162,1162,1162,1162,299,1289,1289,1289,1289,1289,299,1454,1454,1454,1454,299,1621,1621,299,1726,299,299,299,299,299,299,299,299,299,299,299,34,1100,1100,1100,1100,1100,1100,1100,1100,322,1185,1185,1185,1185,1185,1185,322,1312,1312,1312,1312,1312,322,1477,1477,1477,322,1640,1640,322,322,322,322,322,322,322,322,322,322,322,34,1217,1217,1217,1217,1217,1217,354,1344,1344,1344,1344,354,1505,1505,1505,354,1660,354,354,354,354,354,354,354,354,354,354,354,34,1382,1382,1382,1382,397,1536,1536,397,1678,397,397,397,397,397,397,397,397,397,397,34,1566,1566,452,452,452,452,452,452,452,452,452,452,452,34,520,520,520,520,520,520,520,520,520,34,602,602,602,602,602,602,602,602,34,694,694,694,694,694,694,34,784,784,784,784,784,34,861,861,861,34,913,913,34,34,34,34,34,34,34,34,34,34,34,34,34,34,9,2229,1783,1783,1783,1783,1783,1783,1783,961,1805,1805,1805,1805,1805,1805,961,1855,1855,1855,1855,961,1952,1952,1952,961,2084,961,961,961,961,961,961,961,961,961,279,1819,1819,1819,1819,1819,975,1869,1869,1869,1869,975,1966,1966,975,2098,975,975,975,975,975,975,975,975,975,279,1898,1898,1898,1004,1994,1994,1004,1004,1004,1004,1004,1004,1004,1004,1004,279,2035,1057,1057,1057,1057,1057,1057,1057,1057,1057,279,1142,1142,1142,1142,1142,1142,1142,279,1269,1269,1269,1269,1269,1269,279,1434,1434,1434,1434,279,1601,1601,1601,279,1710,279,279,279,279,279,279,279,279,279,279,279,38,1828,1828,1828,1828,1828,984,1878,1878,1878,984,1975,1975,984,984,984,984,984,984,984,984,984,288,1907,1907,1907,1013,2003,1013,1013,1013,1013,1013,1013,1013,1013,1013,288,2044,1066,1066,1066,1066,1066,1066,1066,1066,288,1151,1151,1151,1151,1151,1151,1151,288,1278,1278,1278,1278,1278,288,1443,1443,1443,1443,288,1610,1610,288,1719,288,288,288,288,288,288,288,288,288,288,288,38,1921,1921,1028,2016,1028,1028,1028,1028,1028,1028,1028,1028,303,1081,1081,1081,1081,1081,1081,1081,1081,303,1166,1166,1166,1166,1166,1166,303,1293,1293,1293,1293,1293,303,1458,1458,1458,303,1625,1625,303,303,303,303,303,303,303,303,303,303,303,38,1104,1104,1104,1104,1104,1104,1104,326,1189,1189,1189,1189,1189,1189,326,1316,1316,1316,1316,326,1481,1481,1481,326,1644,326,326,326,326,326,326,326,326,326,326,326,38,1221,1221,1221,1221,1221,358,1348,1348,1348,1348,358,1509,1509,358,1664,358,358,358,358,358,358,358,358,358,358,38,1386,1386,1386,401,1540,1540,401,401,401,401,401,401,401,401,401,401,401,38,1570,456,456,456,456,456,456,456,456,456,456,38,524,524,524,524,524,524,524,524,524,38,606,606,606,606,606,606,606,38,698,698,698,698,698,698,38,788,788,788,788,38,865,865,865,38,917,38,38,38,38,38,38,38,38,38,38,38,38,38,9,1833,1833,1833,1833,989,1883,1883,1883,989,1980,989,989,989,989,989,989,989,989,989,293,1912,1912,1018,2008,1018,1018,1018,1018,1018,1018,1018,1018,293,1071,1071,1071,1071,1071,1071,1071,1071,293,1156,1156,1156,1156,1156,1156,293,1283,1283,1283,1283,1283,293,1448,1448,1448,293,1615,1615,293,293,293,293,293,293,293,293,293,293,293,43,1926,1926,1033,1033,1033,1033,1033,1033,1033,1033,1033,308,1086,1086,1086,1086,1086,1086,1086,308,1171,1171,1171,1171,1171,1171,308,1298,1298,1298,1298,308,1463,1463,1463,308,1630,308,308,308,308,308,308,308,308,308,308,308,43,1109,1109,1109,1109,1109,1109,1109,331,1194,1194,1194,1194,1194,331,1321,1321,1321,1321,331,1486,1486,331,1649,331,331,331,331,331,331,331,331,331,331,43,1226,1226,1226,1226,1226,363,1353,1353,1353,363,1514,1514,363,363,363,363,363,363,363,363,363,363,363,43,1391,1391,1391,406,1545,406,406,406,406,406,406,406,406,406,406,43,1575,461,461,461,461,461,461,461,461,461,461,43,529,529,529,529,529,529,529,529,43,611,611,611,611,611,611,611,43,703,703,703,703,703,43,793,793,793,793,43,870,870,43,922,43,43,43,43,43,43,43,43,43,43,43,43,43,9,1931,1040,1040,1040,1040,1040,1040,1040,1040,315,1093,1093,1093,1093,1093,1093,1093,315,1178,1178,1178,1178,1178,315,1305,1305,1305,1305,315,1470,1470,315,1636,315,315,315,315,315,315,315,315,315,315,50,1116,1116,1116,1116,1116,1116,338,1201,1201,1201,1201,1201,338,1328,1328,1328,338,1493,1493,338,338,338,338,338,338,338,338,338,338,338,50,1233,1233,1233,1233,370,1360,1360,1360,370,1521,370,370,370,370,370,370,370,370,370,370,50,1398,1398,413,1551,413,413,413,413,413,413,413,413,413,413,50,468,468,468,468,468,468,468,468,468,50,536,536,536,536,536,536,536,536,50,618,618,618,618,618,618,50,710,710,710,710,710,50,800,800,800,50,877,877,50,50,50,50,50,50,50,50,50,50,50,50,50,9,1124,1124,1124,1124,1124,1124,346,1209,1209,1209,1209,346,1336,1336,1336,346,1500,346,346,346,346,346,346,346,346,346,346,58,1241,1241,1241,1241,378,1368,1368,378,1527,378,378,378,378,378,378,378,378,378,378,58,1406,1406,421,421,421,421,421,421,421,421,421,421,58,476,476,476,476,476,476,476,476,476,58,544,544,544,544,544,544,544,58,626,626,626,626,626,626,58,718,718,718,718,58,808,808,808,58,884,58,58,58,58,58,58,58,58,58,58,58,58,58,9,1251,1251,1251,388,1376,1376,388,388,388,388,388,388,388,388,388,388,68,1414,431,431,431,431,431,431,431,431,431,431,68,486,486,486,486,486,486,486,486,68,554,554,554,554,554,554,554,68,636,636,636,636,636,68,728,728,728,728,68,818,818,68,891,68,68,68,68,68,68,68,68,68,68,68,68,9,1421,442,442,442,442,442,442,442,442,442,79,497,497,497,497,497,497,497,497,79,565,565,565,565,565,565,79,647,647,647,647,647,79,739,739,739,79,827,827,79,79,79,79,79,79,79,79,79,79,79,79,79,9,509,509,509,509,509,509,509,91,577,577,577,577,577,577,91,659,659,659,659,91,750,750,750,91,835,91,91,91,91,91,91,91,91,91,91,91,91,9,590,590,590,590,590,104,672,672,672,672,104,760,760,104,842,104,104,104,104,104,104,104,104,104,104,104,104,9,685,685,685,119,770,770,119,119,119,119,119,119,119,119,119,119,119,119,9,779,135,135,135,135,135,135,135,135,135,135,135,135,9,152,152,152,152,152,152,152,152,152,152,9,170,170,170,170,170,170,170,170,170,9,190,190,190,190,190,190,190,9,211,211,211,211,211,211,9,229,229,229,229,9,244,244,244,9,256,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [0,1784,1784,1784,1784,1784,1784,1784,962,1806,1806,1806,1806,1806,962,1856,1856,1856,1856,962,1953,1953,962,2085,962,962,962,962,962,962,962,962,962,280,1820,1820,1820,1820,1820,976,1870,1870,1870,976,1967,1967,976,976,976,976,976,976,976,976,976,280,1899,1899,1899,1005,1995,1005,1005,1005,1005,1005,1005,1005,1005,1005,280,2036,1058,1058,1058,1058,1058,1058,1058,1058,280,1143,1143,1143,1143,1143,1143,1143,280,1270,1270,1270,1270,1270,280,1435,1435,1435,1435,280,1602,1602,280,1711,280,280,280,280,280,280,280,280,280,280,280,39,1829,1829,1829,1829,985,1879,1879,1879,985,1976,985,985,985,985,985,985,985,985,985,289,1908,1908,1014,2004,1014,1014,1014,1014,1014,1014,1014,1014,289,1067,1067,1067,1067,1067,1067,1067,1067,289,1152,1152,1152,1152,1152,1152,289,1279,1279,1279,1279,1279,289,1444,1444,1444,289,1611,1611,289,289,289,289,289,289,289,289,289,289,289,39,1922,1922,1029,1029,1029,1029,1029,1029,1029,1029,1029,304,1082,1082,1082,1082,1082,1082,1082,304,1167,1167,1167,1167,1167,1167,304,1294,1294,1294,1294,304,1459,1459,1459,304,1626,304,304,304,304,304,304,304,304,304,304,304,39,1105,1105,1105,1105,1105,1105,1105,327,1190,1190,1190,1190,1190,327,1317,1317,1317,1317,327,1482,1482,327,1645,327,327,327,327,327,327,327,327,327,327,39,1222,1222,1222,1222,1222,359,1349,1349,1349,359,1510,1510,359,359,359,359,359,359,359,359,359,359,359,39,1387,1387,1387,402,1541,402,402,402,402,402,402,402,402,402,402,39,1571,457,457,457,457,457,457,457,457,457,457,39,525,525,525,525,525,525,525,525,39,607,607,607,607,607,607,607,39,699,699,699,699,699,39,789,789,789,789,39,866,866,39,918,39,39,39,39,39,39,39,39,39,39,39,39,39,10,1834,1834,1834,1834,990,1884,1884,990,1981,990,990,990,990,990,990,990,990,294,1913,1913,1019,1019,1019,1019,1019,1019,1019,1019,1019,294,1072,1072,1072,1072,1072,1072,1072,294,1157,1157,1157,1157,1157,1157,294,1284,1284,1284,1284,294,1449,1449,1449,294,1616,294,294,294,294,294,294,294,294,294,294,294,44,1836,1034,1034,1034,1034,1034,1034,1034,1034,309,1087,1087,1087,1087,1087,1087,1087,309,1172,1172,1172,1172,1172,309,1299,1299,1299,1299,309,1464,1464,309,1631,309,309,309,309,309,309,309,309,309,309,44,1110,1110,1110,1110,1110,1110,332,1195,1195,1195,1195,1195,332,1322,1322,1322,332,1487,1487,332,332,332,332,332,332,332,332,332,332,332,44,1227,1227,1227,1227,364,1354,1354,1354,364,1515,364,364,364,364,364,364,364,364,364,364,44,1392,1392,407,1546,407,407,407,407,407,407,407,407,407,407,44,462,462,462,462,462,462,462,462,462,44,530,530,530,530,530,530,530,530,44,612,612,612,612,612,612,44,704,704,704,704,704,44,794,794,794,44,871,871,44,44,44,44,44,44,44,44,44,44,44,44,44,10,1932,1041,1041,1041,1041,1041,1041,1041,1041,316,1094,1094,1094,1094,1094,1094,316,1179,1179,1179,1179,1179,316,1306,1306,1306,316,1471,1471,316,316,316,316,316,316,316,316,316,316,316,51,1117,1117,1117,1117,1117,1117,339,1202,1202,1202,1202,339,1329,1329,1329,339,1494,339,339,339,339,339,339,339,339,339,339,51,1234,1234,1234,1234,371,1361,1361,371,1522,371,371,371,371,371,371,371,371,371,371,51,1399,1399,414,414,414,414,414,414,414,414,414,414,51,469,469,469,469,469,469,469,469,469,51,537,537,537,537,537,537,537,51,619,619,619,619,619,619,51,711,711,711,711,51,801,801,801,51,878,51,51,51,51,51,51,51,51,51,51,51,51,51,10,1125,1125,1125,1125,1125,347,1210,1210,1210,1210,347,1337,1337,347,1501,347,347,347,347,347,347,347,347,347,347,59,1242,1242,1242,379,1369,1369,379,379,379,379,379,379,379,379,379,379,59,1407,422,422,422,422,422,422,422,422,422,422,59,477,477,477,477,477,477,477,477,59,545,545,545,545,545,545,545,59,627,627,627,627,627,59,719,719,719,719,59,809,809,59,885,59,59,59,59,59,59,59,59,59,59,59,59,10,1252,1252,1252,389,1377,389,389,389,389,389,389,389,389,389,389,69,1415,432,432,432,432,432,432,432,432,432,69,487,487,487,487,487,487,487,487,69,555,555,555,555,555,555,69,637,637,637,637,637,69,729,729,729,69,819,819,69,69,69,69,69,69,69,69,69,69,69,69,69,10,443,443,443,443,443,443,443,443,443,80,498,498,498,498,498,498,498,80,566,566,566,566,566,566,80,648,648,648,648,80,740,740,740,80,828,80,80,80,80,80,80,80,80,80,80,80,80,10,510,510,510,510,510,510,510,92,578,578,578,578,578,92,660,660,660,660,92,751,751,92,836,92,92,92,92,92,92,92,92,92,92,92,92,10,591,591,591,591,591,105,673,673,673,105,761,761,105,105,105,105,105,105,105,105,105,105,105,105,10,686,686,686,120,771,120,120,120,120,120,120,120,120,120,120,120,120,10,780,136,136,136,136,136,136,136,136,136,136,136,10,153,153,153,153,153,153,153,153,153,153,10,171,171,171,171,171,171,171,171,10,191,191,191,191,191,191,191,10,212,212,212,212,212,10,230,230,230,230,10,245,245,10,257,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [1835,1835,1835,991,1885,1885,991,991,991,991,991,991,991,991,991,295,1933,1020,1020,1020,1020,1020,1020,1020,1020,295,1073,1073,1073,1073,1073,1073,1073,295,1158,1158,1158,1158,1158,295,1285,1285,1285,1285,295,1450,1450,295,1617,295,295,295,295,295,295,295,295,295,295,45,1836,1035,1035,1035,1035,1035,1035,1035,1035,310,1088,1088,1088,1088,1088,1088,310,1173,1173,1173,1173,1173,310,1300,1300,1300,310,1465,1465,310,310,310,310,310,310,310,310,310,310,310,45,1111,1111,1111,1111,1111,1111,333,1196,1196,1196,1196,333,1323,1323,1323,333,1488,333,333,333,333,333,333,333,333,333,333,45,1228,1228,1228,1228,365,1355,1355,365,1516,365,365,365,365,365,365,365,365,365,365,45,1393,1393,408,408,408,408,408,408,408,408,408,408,45,463,463,463,463,463,463,463,463,463,45,531,531,531,531,531,531,531,45,613,613,613,613,613,613,45,705,705,705,705,45,795,795,795,45,872,45,45,45,45,45,45,45,45,45,45,45,45,45,11,1042,1042,1042,1042,1042,1042,1042,317,1095,1095,1095,1095,1095,1095,317,1180,1180,1180,1180,317,1307,1307,1307,317,1472,317,317,317,317,317,317,317,317,317,317,52,1118,1118,1118,1118,1118,340,1203,1203,1203,1203,340,1330,1330,340,1495,340,340,340,340,340,340,340,340,340,340,52,1235,1235,1235,372,1362,1362,372,372,372,372,372,372,372,372,372,372,52,1400,415,415,415,415,415,415,415,415,415,415,52,470,470,470,470,470,470,470,470,52,538,538,538,538,538,538,538,52,620,620,620,620,620,52,712,712,712,712,52,802,802,52,879,52,52,52,52,52,52,52,52,52,52,52,52,11,1126,1126,1126,1126,1126,348,1211,1211,1211,348,1338,1338,348,348,348,348,348,348,348,348,348,348,60,1243,1243,1243,380,1370,380,380,380,380,380,380,380,380,380,380,60,1408,423,423,423,423,423,423,423,423,423,60,478,478,478,478,478,478,478,478,60,546,546,546,546,546,546,60,628,628,628,628,628,60,720,720,720,60,810,810,60,60,60,60,60,60,60,60,60,60,60,60,60,11,1253,1253,390,1378,390,390,390,390,390,390,390,390,390,70,433,433,433,433,433,433,433,433,433,70,488,488,488,488,488,488,488,70,556,556,556,556,556,556,70,638,638,638,638,70,730,730,730,70,820,70,70,70,70,70,70,70,70,70,70,70,70,11,444,444,444,444,444,444,444,444,81,499,499,499,499,499,499,499,81,567,567,567,567,567,81,649,649,649,649,81,741,741,81,829,81,81,81,81,81,81,81,81,81,81,81,81,11,511,511,511,511,511,511,93,579,579,579,579,579,93,661,661,661,93,752,752,93,93,93,93,93,93,93,93,93,93,93,93,11,592,592,592,592,106,674,674,674,106,762,106,106,106,106,106,106,106,106,106,106,106,106,11,687,687,121,772,121,121,121,121,121,121,121,121,121,121,121,11,137,137,137,137,137,137,137,137,137,137,137,11,154,154,154,154,154,154,154,154,154,11,172,172,172,172,172,172,172,172,11,192,192,192,192,192,192,11,213,213,213,213,213,11,231,231,231,11,246,246,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [1043,1043,1043,1043,1043,1043,1043,318,1096,1096,1096,1096,1096,318,1181,1181,1181,1181,318,1308,1308,318,1473,318,318,318,318,318,318,318,318,318,318,53,1119,1119,1119,1119,1119,341,1204,1204,1204,341,1331,1331,341,341,341,341,341,341,341,341,341,341,53,1236,1236,1236,373,1363,373,373,373,373,373,373,373,373,373,373,53,1401,416,416,416,416,416,416,416,416,416,53,471,471,471,471,471,471,471,471,53,539,539,539,539,539,539,53,621,621,621,621,621,53,713,713,713,53,803,803,53,53,53,53,53,53,53,53,53,53,53,53,53,12,1127,1127,1127,1127,349,1212,1212,1212,349,1339,349,349,349,349,349,349,349,349,349,349,61,1244,1244,381,1129,381,381,381,381,381,381,381,381,381,61,424,424,424,424,424,424,424,424,424,61,479,479,479,479,479,479,479,61,547,547,547,547,547,547,61,629,629,629,629,61,721,721,721,61,811,61,61,61,61,61,61,61,61,61,61,61,61,12,1254,1254,391,391,391,391,391,391,391,391,391,391,71,434,434,434,434,434,434,434,434,71,489,489,489,489,489,489,489,71,557,557,557,557,557,71,639,639,639,639,71,731,731,71,821,71,71,71,71,71,71,71,71,71,71,71,71,12,445,445,445,445,445,445,445,445,82,500,500,500,500,500,500,82,568,568,568,568,568,82,650,650,650,82,742,742,82,82,82,82,82,82,82,82,82,82,82,82,12,512,512,512,512,512,512,94,580,580,580,580,94,662,662,662,94,753,94,94,94,94,94,94,94,94,94,94,94,94,12,593,593,593,593,107,675,675,107,763,107,107,107,107,107,107,107,107,107,107,107,12,688,688,122,122,122,122,122,122,122,122,122,122,122,122,12,138,138,138,138,138,138,138,138,138,138,12,155,155,155,155,155,155,155,155,155,12,173,173,173,173,173,173,173,12,193,193,193,193,193,193,12,214,214,214,214,12,232,232,232,12,247,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [1128,1128,1128,1128,350,1213,1213,350,1340,350,350,350,350,350,350,350,350,350,62,1245,1245,382,382,382,382,382,382,382,382,382,382,62,425,425,425,425,425,425,425,425,62,480,480,480,480,480,480,480,62,548,548,548,548,548,62,630,630,630,630,62,722,722,62,812,62,62,62,62,62,62,62,62,62,62,62,62,13,1255,392,392,392,392,392,392,392,392,392,72,435,435,435,435,435,435,435,435,72,490,490,490,490,490,490,72,558,558,558,558,558,72,640,640,640,72,732,732,72,72,72,72,72,72,72,72,72,72,72,72,13,446,446,446,446,446,446,446,83,501,501,501,501,501,501,83,569,569,569,569,83,651,651,651,83,743,83,83,83,83,83,83,83,83,83,83,83,83,13,513,513,513,513,513,95,581,581,581,581,95,663,663,95,754,95,95,95,95,95,95,95,95,95,95,95,13,594,594,594,108,676,676,108,108,108,108,108,108,108,108,108,108,108,108,13,689,123,123,123,123,123,123,123,123,123,123,123,13,139,139,139,139,139,139,139,139,139,139,13,156,156,156,156,156,156,156,156,13,174,174,174,174,174,174,174,13,194,194,194,194,194,13,215,215,215,215,13,233,233,13,248,13,13,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [1256,393,393,393,393,393,393,393,393,393,73,436,436,436,436,436,436,436,73,491,491,491,491,491,491,73,559,559,559,559,73,641,641,641,73,733,73,73,73,73,73,73,73,73,73,73,73,73,14,447,447,447,447,447,447,447,84,502,502,502,502,502,84,570,570,570,570,84,652,652,84,744,84,84,84,84,84,84,84,84,84,84,84,14,514,514,514,514,514,96,582,582,582,96,664,664,96,96,96,96,96,96,96,96,96,96,96,96,14,595,595,595,109,677,109,109,109,109,109,109,109,109,109,109,109,14,690,124,124,124,124,124,124,124,124,124,124,124,14,140,140,140,140,140,140,140,140,140,14,157,157,157,157,157,157,157,157,14,175,175,175,175,175,175,14,195,195,195,195,195,14,216,216,216,14,234,234,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [448,448,448,448,448,448,85,503,503,503,503,503,85,571,571,571,85,653,653,85,85,85,85,85,85,85,85,85,85,85,85,15,515,515,515,515,97,583,583,583,97,665,97,97,97,97,97,97,97,97,97,97,97,15,596,596,110,678,110,110,110,110,110,110,110,110,110,110,110,15,125,125,125,125,125,125,125,125,125,125,15,141,141,141,141,141,141,141,141,141,15,158,158,158,158,158,158,158,15,176,176,176,176,176,176,15,196,196,196,196,15,217,217,217,15,235,15,15,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [516,516,516,516,98,584,584,98,666,98,98,98,98,98,98,98,98,98,98,98,16,597,597,111,111,111,111,111,111,111,111,111,111,111,16,126,126,126,126,126,126,126,126,126,126,16,142,142,142,142,142,142,142,142,16,159,159,159,159,159,159,159,16,177,177,177,177,177,16,197,197,197,197,16,218,218,16,236,16,16,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [598,112,112,112,112,112,112,112,112,112,112,112,17,127,127,127,127,127,127,127,127,127,17,143,143,143,143,143,143,143,143,17,160,160,160,160,160,160,17,178,178,178,178,178,17,198,198,198,17,219,219,17,17,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [128,128,128,128,128,128,128,128,128,18,144,144,144,144,144,144,144,18,161,161,161,161,161,161,18,179,179,179,179,18,199,199,199,18,220,18,18,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [145,145,145,145,145,145,145,19,162,162,162,162,162,19,180,180,180,180,19,200,200,19,221,19,19,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [163,163,163,163,163,20,181,181,181,20,201,201,20,20,20,20,20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [182,182,182,21,202,21,21,21,21,21,21,21,21,21,21,21,21,21,0]
  | 24 => [203,22,22,22,22,22,22,22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,23,23,23,23,23,23,0]
  | 26 => [24,24,24,24,24,24,24,24,24,24,0]
  | 27 => [25,25,25,25,25,25,25,25,0]
  | 28 => [26,26,26,26,26,26,26,0]
  | 29 => [27,27,27,27,27,0]
  | 30 => [28,28,28,28,0]
  | 31 => [29,29,0]
  | 32 => [30,0]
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
  | 46 => [0]
  | 47 => [0]
  | 48 => [0]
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
  | 91 => []
  | 92 => []
  | 93 => []
  | 94 => []
  | 95 => []
  | 96 => [0]
  | _ => []


end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
def gateBlock (b : ℕ) : Bool :=
  let size := if b < 64 then 1 else 8
  let start := if b < 64 then 1*b else 64+8*(b-64)
  (List.range size).all (fun j=> if start+j < gateCount then gateOK gateData coeffId (start+j) else true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock5 : gateBlock 5=true := by decide +kernel

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock6 : gateBlock 6=true := by decide +kernel

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock7 : gateBlock 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock8 : gateBlock 8=true := by decide +kernel

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock9 : gateBlock 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock10 : gateBlock 10=true := by decide +kernel

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock11 : gateBlock 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock12 : gateBlock 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock13 : gateBlock 13=true := by decide +kernel

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock64 : gateBlock 64=true := by decide +kernel

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock65 : gateBlock 65=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock66 : gateBlock 66=true := by decide +kernel

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
private theorem gateBlocks_0_10 (b : ℕ) (low : 0 ≤ b) (high : b < 10) : gateBlock b=true := by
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

private theorem gateBlocks_10_21 (b : ℕ) (low : 10 ≤ b) (high : b < 21) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_0_21 (b : ℕ) (low : 0 ≤ b) (high : b < 21) : gateBlock b=true := by
  by_cases bound : b < 10
  · exact gateBlocks_0_10 b low bound
  · exact gateBlocks_10_21 b (by omega) high

private theorem gateBlocks_21_31 (b : ℕ) (low : 21 ≤ b) (high : b < 31) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_31_42 (b : ℕ) (low : 31 ≤ b) (high : b < 42) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_21_42 (b : ℕ) (low : 21 ≤ b) (high : b < 42) : gateBlock b=true := by
  by_cases bound : b < 31
  · exact gateBlocks_21_31 b low bound
  · exact gateBlocks_31_42 b (by omega) high

private theorem gateBlocks_0_42 (b : ℕ) (low : 0 ≤ b) (high : b < 42) : gateBlock b=true := by
  by_cases bound : b < 21
  · exact gateBlocks_0_21 b low bound
  · exact gateBlocks_21_42 b (by omega) high

private theorem gateBlocks_42_52 (b : ℕ) (low : 42 ≤ b) (high : b < 52) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_52_63 (b : ℕ) (low : 52 ≤ b) (high : b < 63) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_42_63 (b : ℕ) (low : 42 ≤ b) (high : b < 63) : gateBlock b=true := by
  by_cases bound : b < 52
  · exact gateBlocks_42_52 b low bound
  · exact gateBlocks_52_63 b (by omega) high

private theorem gateBlocks_63_74 (b : ℕ) (low : 63 ≤ b) (high : b < 74) : gateBlock b=true := by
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
  · exact gateBlock73

private theorem gateBlocks_74_85 (b : ℕ) (low : 74 ≤ b) (high : b < 85) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_63_85 (b : ℕ) (low : 63 ≤ b) (high : b < 85) : gateBlock b=true := by
  by_cases bound : b < 74
  · exact gateBlocks_63_74 b low bound
  · exact gateBlocks_74_85 b (by omega) high

private theorem gateBlocks_42_85 (b : ℕ) (low : 42 ≤ b) (high : b < 85) : gateBlock b=true := by
  by_cases bound : b < 63
  · exact gateBlocks_42_63 b low bound
  · exact gateBlocks_63_85 b (by omega) high

private theorem gateBlocks_0_85 (b : ℕ) (low : 0 ≤ b) (high : b < 85) : gateBlock b=true := by
  by_cases bound : b < 42
  · exact gateBlocks_0_42 b low bound
  · exact gateBlocks_42_85 b (by omega) high

private theorem gateBlocks_85_95 (b : ℕ) (low : 85 ≤ b) (high : b < 95) : gateBlock b=true := by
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

private theorem gateBlocks_95_106 (b : ℕ) (low : 95 ≤ b) (high : b < 106) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_85_106 (b : ℕ) (low : 85 ≤ b) (high : b < 106) : gateBlock b=true := by
  by_cases bound : b < 95
  · exact gateBlocks_85_95 b low bound
  · exact gateBlocks_95_106 b (by omega) high

private theorem gateBlocks_106_117 (b : ℕ) (low : 106 ≤ b) (high : b < 117) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_117_128 (b : ℕ) (low : 117 ≤ b) (high : b < 128) : gateBlock b=true := by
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

private theorem gateBlocks_106_128 (b : ℕ) (low : 106 ≤ b) (high : b < 128) : gateBlock b=true := by
  by_cases bound : b < 117
  · exact gateBlocks_106_117 b low bound
  · exact gateBlocks_117_128 b (by omega) high

private theorem gateBlocks_85_128 (b : ℕ) (low : 85 ≤ b) (high : b < 128) : gateBlock b=true := by
  by_cases bound : b < 106
  · exact gateBlocks_85_106 b low bound
  · exact gateBlocks_106_128 b (by omega) high

private theorem gateBlocks_128_138 (b : ℕ) (low : 128 ≤ b) (high : b < 138) : gateBlock b=true := by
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
  · exact gateBlock137

private theorem gateBlocks_138_149 (b : ℕ) (low : 138 ≤ b) (high : b < 149) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_128_149 (b : ℕ) (low : 128 ≤ b) (high : b < 149) : gateBlock b=true := by
  by_cases bound : b < 138
  · exact gateBlocks_128_138 b low bound
  · exact gateBlocks_138_149 b (by omega) high

private theorem gateBlocks_149_160 (b : ℕ) (low : 149 ≤ b) (high : b < 160) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_160_171 (b : ℕ) (low : 160 ≤ b) (high : b < 171) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_149_171 (b : ℕ) (low : 149 ≤ b) (high : b < 171) : gateBlock b=true := by
  by_cases bound : b < 160
  · exact gateBlocks_149_160 b low bound
  · exact gateBlocks_160_171 b (by omega) high

private theorem gateBlocks_128_171 (b : ℕ) (low : 128 ≤ b) (high : b < 171) : gateBlock b=true := by
  by_cases bound : b < 149
  · exact gateBlocks_128_149 b low bound
  · exact gateBlocks_149_171 b (by omega) high

private theorem gateBlocks_85_171 (b : ℕ) (low : 85 ≤ b) (high : b < 171) : gateBlock b=true := by
  by_cases bound : b < 128
  · exact gateBlocks_85_128 b low bound
  · exact gateBlocks_128_171 b (by omega) high

private theorem gateBlocks_0_171 (b : ℕ) (low : 0 ≤ b) (high : b < 171) : gateBlock b=true := by
  by_cases bound : b < 85
  · exact gateBlocks_0_85 b low bound
  · exact gateBlocks_85_171 b (by omega) high

private theorem gateBlocks_171_181 (b : ℕ) (low : 171 ≤ b) (high : b < 181) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_181_192 (b : ℕ) (low : 181 ≤ b) (high : b < 192) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_171_192 (b : ℕ) (low : 171 ≤ b) (high : b < 192) : gateBlock b=true := by
  by_cases bound : b < 181
  · exact gateBlocks_171_181 b low bound
  · exact gateBlocks_181_192 b (by omega) high

private theorem gateBlocks_192_202 (b : ℕ) (low : 192 ≤ b) (high : b < 202) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_202_213 (b : ℕ) (low : 202 ≤ b) (high : b < 213) : gateBlock b=true := by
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
  · exact gateBlock211
  · exact gateBlock212

private theorem gateBlocks_192_213 (b : ℕ) (low : 192 ≤ b) (high : b < 213) : gateBlock b=true := by
  by_cases bound : b < 202
  · exact gateBlocks_192_202 b low bound
  · exact gateBlocks_202_213 b (by omega) high

private theorem gateBlocks_171_213 (b : ℕ) (low : 171 ≤ b) (high : b < 213) : gateBlock b=true := by
  by_cases bound : b < 192
  · exact gateBlocks_171_192 b low bound
  · exact gateBlocks_192_213 b (by omega) high

private theorem gateBlocks_213_223 (b : ℕ) (low : 213 ≤ b) (high : b < 223) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_223_234 (b : ℕ) (low : 223 ≤ b) (high : b < 234) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_213_234 (b : ℕ) (low : 213 ≤ b) (high : b < 234) : gateBlock b=true := by
  by_cases bound : b < 223
  · exact gateBlocks_213_223 b low bound
  · exact gateBlocks_223_234 b (by omega) high

private theorem gateBlocks_234_245 (b : ℕ) (low : 234 ≤ b) (high : b < 245) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_245_256 (b : ℕ) (low : 245 ≤ b) (high : b < 256) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock245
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

private theorem gateBlocks_234_256 (b : ℕ) (low : 234 ≤ b) (high : b < 256) : gateBlock b=true := by
  by_cases bound : b < 245
  · exact gateBlocks_234_245 b low bound
  · exact gateBlocks_245_256 b (by omega) high

private theorem gateBlocks_213_256 (b : ℕ) (low : 213 ≤ b) (high : b < 256) : gateBlock b=true := by
  by_cases bound : b < 234
  · exact gateBlocks_213_234 b low bound
  · exact gateBlocks_234_256 b (by omega) high

private theorem gateBlocks_171_256 (b : ℕ) (low : 171 ≤ b) (high : b < 256) : gateBlock b=true := by
  by_cases bound : b < 213
  · exact gateBlocks_171_213 b low bound
  · exact gateBlocks_213_256 b (by omega) high

private theorem gateBlocks_256_266 (b : ℕ) (low : 256 ≤ b) (high : b < 266) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock256
  · exact gateBlock257
  · exact gateBlock258
  · exact gateBlock259
  · exact gateBlock260
  · exact gateBlock261
  · exact gateBlock262
  · exact gateBlock263
  · exact gateBlock264
  · exact gateBlock265

private theorem gateBlocks_266_277 (b : ℕ) (low : 266 ≤ b) (high : b < 277) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock266
  · exact gateBlock267
  · exact gateBlock268
  · exact gateBlock269
  · exact gateBlock270
  · exact gateBlock271
  · exact gateBlock272
  · exact gateBlock273
  · exact gateBlock274
  · exact gateBlock275
  · exact gateBlock276

private theorem gateBlocks_256_277 (b : ℕ) (low : 256 ≤ b) (high : b < 277) : gateBlock b=true := by
  by_cases bound : b < 266
  · exact gateBlocks_256_266 b low bound
  · exact gateBlocks_266_277 b (by omega) high

private theorem gateBlocks_277_288 (b : ℕ) (low : 277 ≤ b) (high : b < 288) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock277
  · exact gateBlock278
  · exact gateBlock279
  · exact gateBlock280
  · exact gateBlock281
  · exact gateBlock282
  · exact gateBlock283
  · exact gateBlock284
  · exact gateBlock285
  · exact gateBlock286
  · exact gateBlock287

private theorem gateBlocks_288_299 (b : ℕ) (low : 288 ≤ b) (high : b < 299) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock288
  · exact gateBlock289
  · exact gateBlock290
  · exact gateBlock291
  · exact gateBlock292
  · exact gateBlock293
  · exact gateBlock294
  · exact gateBlock295
  · exact gateBlock296
  · exact gateBlock297
  · exact gateBlock298

private theorem gateBlocks_277_299 (b : ℕ) (low : 277 ≤ b) (high : b < 299) : gateBlock b=true := by
  by_cases bound : b < 288
  · exact gateBlocks_277_288 b low bound
  · exact gateBlocks_288_299 b (by omega) high

private theorem gateBlocks_256_299 (b : ℕ) (low : 256 ≤ b) (high : b < 299) : gateBlock b=true := by
  by_cases bound : b < 277
  · exact gateBlocks_256_277 b low bound
  · exact gateBlocks_277_299 b (by omega) high

private theorem gateBlocks_299_309 (b : ℕ) (low : 299 ≤ b) (high : b < 309) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock299
  · exact gateBlock300
  · exact gateBlock301
  · exact gateBlock302
  · exact gateBlock303
  · exact gateBlock304
  · exact gateBlock305
  · exact gateBlock306
  · exact gateBlock307
  · exact gateBlock308

private theorem gateBlocks_309_320 (b : ℕ) (low : 309 ≤ b) (high : b < 320) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock319

private theorem gateBlocks_299_320 (b : ℕ) (low : 299 ≤ b) (high : b < 320) : gateBlock b=true := by
  by_cases bound : b < 309
  · exact gateBlocks_299_309 b low bound
  · exact gateBlocks_309_320 b (by omega) high

private theorem gateBlocks_320_331 (b : ℕ) (low : 320 ≤ b) (high : b < 331) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_331_342 (b : ℕ) (low : 331 ≤ b) (high : b < 342) : gateBlock b=true := by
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

private theorem gateBlocks_320_342 (b : ℕ) (low : 320 ≤ b) (high : b < 342) : gateBlock b=true := by
  by_cases bound : b < 331
  · exact gateBlocks_320_331 b low bound
  · exact gateBlocks_331_342 b (by omega) high

private theorem gateBlocks_299_342 (b : ℕ) (low : 299 ≤ b) (high : b < 342) : gateBlock b=true := by
  by_cases bound : b < 320
  · exact gateBlocks_299_320 b low bound
  · exact gateBlocks_320_342 b (by omega) high

private theorem gateBlocks_256_342 (b : ℕ) (low : 256 ≤ b) (high : b < 342) : gateBlock b=true := by
  by_cases bound : b < 299
  · exact gateBlocks_256_299 b low bound
  · exact gateBlocks_299_342 b (by omega) high

private theorem gateBlocks_171_342 (b : ℕ) (low : 171 ≤ b) (high : b < 342) : gateBlock b=true := by
  by_cases bound : b < 256
  · exact gateBlocks_171_256 b low bound
  · exact gateBlocks_256_342 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 342) : gateBlock b=true := by
  by_cases bound : b < 171
  · exact gateBlocks_0_171 b low bound
  · exact gateBlocks_171_342 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 2286 := hi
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 96 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 48 2 0 96

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 96 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 96 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=96) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 96 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 48 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
open ToroidalSide96Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 96)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=96 ∧ b*a/96 < width (gateData id).cap 0 0)
  | [],_ => false

def nextFirst : List ℕ → List ℕ
  | a::b::xs =>
    match xs.reverse with
    | [] => [a,b]
    | c::cs => a::c::b::cs
  | xs => xs

private theorem nextFirst_perm (s : List ℕ) : (nextFirst s).Perm s := by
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

private theorem firstFifth_perm (s : List ℕ) : (firstFifth s).Perm s := by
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

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  if s=[12,12,12,12,12,12,12,12] then true else
    canStart s.reverse id || (canStart (nextFirst s) id || canStart (firstFifth s.reverse) id)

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
  (enum 47 b b (96-b)).map (b::·)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first92 : cover (initial 92) (origins 92) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first93 : cover (initial 93) (origins 93) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first94 : cover (initial 94) (origins 94) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first95 : cover (initial 95) (origins 95) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first96 : cover (initial 96) (origins 96) = true := by decide +kernel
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

private theorem byFirst_13_25 (b : ℕ) (low : 13 ≤ b) (high : b < 25) : cover (initial b) (origins b) = true := by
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
  · exact first24

private theorem byFirst_2_25 (b : ℕ) (low : 2 ≤ b) (high : b < 25) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 13
  · exact byFirst_2_13 b low bound
  · exact byFirst_13_25 b (by omega) high

private theorem byFirst_25_37 (b : ℕ) (low : 25 ≤ b) (high : b < 37) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first35
  · exact first36

private theorem byFirst_37_49 (b : ℕ) (low : 37 ≤ b) (high : b < 49) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first47
  · exact first48

private theorem byFirst_25_49 (b : ℕ) (low : 25 ≤ b) (high : b < 49) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 37
  · exact byFirst_25_37 b low bound
  · exact byFirst_37_49 b (by omega) high

private theorem byFirst_2_49 (b : ℕ) (low : 2 ≤ b) (high : b < 49) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 25
  · exact byFirst_2_25 b low bound
  · exact byFirst_25_49 b (by omega) high

private theorem byFirst_49_61 (b : ℕ) (low : 49 ≤ b) (high : b < 61) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first49
  · exact first50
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

private theorem byFirst_61_73 (b : ℕ) (low : 61 ≤ b) (high : b < 73) : cover (initial b) (origins b) = true := by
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
  · exact first70
  · exact first71
  · exact first72

private theorem byFirst_49_73 (b : ℕ) (low : 49 ≤ b) (high : b < 73) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 61
  · exact byFirst_49_61 b low bound
  · exact byFirst_61_73 b (by omega) high

private theorem byFirst_73_85 (b : ℕ) (low : 73 ≤ b) (high : b < 85) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first73
  · exact first74
  · exact first75
  · exact first76
  · exact first77
  · exact first78
  · exact first79
  · exact first80
  · exact first81
  · exact first82
  · exact first83
  · exact first84

private theorem byFirst_85_97 (b : ℕ) (low : 85 ≤ b) (high : b < 97) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first85
  · exact first86
  · exact first87
  · exact first88
  · exact first89
  · exact first90
  · exact first91
  · exact first92
  · exact first93
  · exact first94
  · exact first95
  · exact first96

private theorem byFirst_73_97 (b : ℕ) (low : 73 ≤ b) (high : b < 97) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 85
  · exact byFirst_73_85 b low bound
  · exact byFirst_85_97 b (by omega) high

private theorem byFirst_49_97 (b : ℕ) (low : 49 ≤ b) (high : b < 97) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 73
  · exact byFirst_49_73 b low bound
  · exact byFirst_73_97 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 97) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 49
  · exact byFirst_2_49 b low bound
  · exact byFirst_49_97 b (by omega) high

private theorem launch (s : List ℕ) (mem : s∈profiles) : ∃id,rootOK s id=true := by
  unfold profiles at mem
  rw [enum, if_neg (by decide)] at mem
  obtain ⟨b,hb,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨less,ok⟩ := List.mem_filter.mp hb
  have lo : 2 ≤ b := (of_decide_eq_true ok).1
  exact cover_mem (initial b) (origins b) (byFirst b lo (List.mem_range.mp less)) s here

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem afterThree : Wins [12,12,12,12,12] [63,30,3,0,0] ∧
    Wins [12,12,12,12,12] [62,33,0,1,0] := by
  let i : ℕ := 1784
  have good : i < gateCount ∧ (gateData i).order = [12,12,12,12,12] ∧
      3 < width (gateData i).cap 0 0 ∧ 0 < width (gateData i).cap 1 0 := by
    unfold i
    decide +kernel
  obtain ⟨bound,eq,three,one⟩ := good
  have pairs := gates_win gateData coeffId gateCount checkedGate i bound 3 0 0 three
  have triple := gates_win gateData coeffId gateCount checkedGate i bound 0 1 0 one
  rw [eq] at pairs triple
  exact ⟨pairs,triple⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) (ne : s ≠ [12,12,12,12,12,12,12,12]) :
    ∃w,w.Perm s ∧ Wins w [96,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  rw [rootOK, if_neg ne] at h
  have chosen : ∃w,w.Perm s ∧ canStart w id=true := by
    rcases Bool.or_eq_true_iff.mp h with deflt|alt
    · exact ⟨_,List.reverse_perm s,deflt⟩
    · rcases Bool.or_eq_true_iff.mp alt with nxt|fifth
      · exact ⟨_,nextFirst_perm s,nxt⟩
      · exact ⟨_,(firstFifth_perm s.reverse).trans (List.reverse_perm s),fifth⟩
  obtain ⟨w,ord,good⟩ := chosen
  refine ⟨_,ord,?_⟩
  clear h
  have h := good
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 96 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=96 ∧
      b*a/96 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide96Irreducible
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
namespace ToroidalSide96Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 96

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

end ToroidalSide96Strong
end

section
namespace ToroidalSide96Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 96 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [96,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[96,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [96,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide96Strong
end

namespace ToroidalTriangle
open Finset ToroidalSide40Reshift

variable {n : ℕ} [NeZero n]

private theorem valOne (hn : 1 < n) : (1 : Fin n).val = 1 := by
  change 1 % n = 1
  exact Nat.mod_eq_of_lt hn

private def sign (x : Fin n) : ℤ := if x.val % 2 = 0 then 1 else -1

private def bias (A : Finset (Fin n)) : ℤ := ∑ x∈A, sign x

omit [NeZero n] in
private theorem sign_add (even : n % 2 = 0) (x y : Fin n) : sign (x+y) = sign x * sign y := by
  unfold sign
  rw [Fin.val_add_eq_ite]
  split_ifs <;> norm_num <;> omega

private theorem sign_step (even : n % 2 = 0) (hn : 1 < n) (x : Fin n) : sign (x+1) = -sign x := by
  have one : sign (1:(Fin n)) = -1 := by unfold sign; rw [valOne hn]; decide
  rw [sign_add even,one,mul_neg_one]

private theorem sign_total (even : n % 2 = 0) (hn : 1 < n) : (∑ d : Fin n, sign d) = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight (1:(Fin n))) sign
  change (∑ d : Fin n, sign (d+1)) = ∑ d : Fin n, sign d at h
  simp_rw [sign_step even hn] at h
  rw [sum_neg_distrib] at h
  omega

/-- Count each ordered pair once, with the sign of its difference. -/
private theorem signed_hits (even : n % 2 = 0) (A B : Finset (Fin n)) :
    (∑ d : Fin n, sign d * (hits A B d : ℤ)) = bias A * bias B := by
  have diff (y d : Fin n) : sign d = sign y * sign (y-d) := by
    have sq : sign (y-d)*sign (y-d)=1 := by
      unfold sign
      split <;> norm_num
    calc
      _ = sign d * (sign (y-d)*sign (y-d)) := by rw [sq,mul_one]
      _ = _ := by rw [←mul_assoc,←sign_add even,show d+(y-d)=y by abel]
  have visits (y : Fin n) : (∑ d : Fin n, if y-d∈B then sign d else 0) = sign y * bias B := by
    let f (x : Fin n) := if x∈B then sign y * sign x else 0
    calc
      _ = ∑ d : Fin n, f ((Equiv.subLeft y) d) := by
        apply sum_congr rfl
        intro d _
        change (if y-d∈B then sign d else 0) = if y-d∈B then sign y * sign (y-d) else 0
        rw [diff y d]
      _ = ∑ x : Fin n, f x := (Equiv.subLeft y).sum_comp f
      _ = _ := by
        dsimp only [f]
        rw [←sum_filter]
        simp [bias,mul_sum]
  have point (d : Fin n) : sign d * (hits A B d : ℤ) =
      ∑ y∈A, if y-d∈B then sign d else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl
  simp_rw [point]
  rw [sum_comm]
  simp_rw [visits]
  rw [←sum_mul]; rfl

private theorem walk (P : Fin n → Prop) (zero : P 0)
    (step : ∀ d : Fin n, P d → P (d+1)) (d : Fin n) : P d := by
  have aux (j : ℕ) : ∀ h : j < n, P ⟨j,h⟩ := by
    induction j with
    | zero =>
      intro h
      exact zero
    | succ j ih =>
      intro h
      have lt : j < n := by omega
      let x : Fin n := ⟨j,lt⟩
      have eq : (⟨j.succ,h⟩ : Fin n) = x + 1 := by
        apply Fin.ext
        change j+1 = (x+1).val
        rw [Fin.val_add_eq_ite,show x.val=j by rfl,valOne (n:=n) (by omega)]
        split <;> omega
      rw [eq]
      exact step x (ih lt)
  exact aux d.val d.isLt

/-- The two alternating hit counts must be 1 and 2. Their signed sum is ±n/2. -/
private theorem bias_product (even : n % 2 = 0) (hn : 1 < n) (A B : Finset (Fin n))
    (alt : ∀ d : Fin n, hits A B d + hits A B (d+1) = 3)
    (pos : ∀ d : Fin n, 0 < hits A B d) :
    (bias A).natAbs * (bias B).natAbs * 2 = n := by
  have fixed : ∀ d : Fin n, sign d * (2*(hits A B d : ℤ)-3) = 2*(hits A B 0 : ℤ)-3 := by
    intro x
    refine walk (fun d => sign d * (2*(hits A B d : ℤ)-3) =
      2*(hits A B 0 : ℤ)-3) ?_ ?_ x
    · rw [show sign (0:(Fin n)) = 1 by simp [sign],one_mul]
    · intro d ih
      have neg : 2*(hits A B (d+1) : ℤ)-3 = -(2*(hits A B d : ℤ)-3) := by
        have := alt d
        omega
      rw [sign_step even hn,neg,neg_mul_neg,ih]
  have total : 2*(∑ d : Fin n, sign d * (hits A B d : ℤ)) - 3*(∑ d : Fin n, sign d) =
      ∑ _d : Fin n, (2*(hits A B 0 : ℤ)-3) := by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    rw [←fixed d]
    ring
  rw [signed_hits even,sign_total even hn,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have h := alt 0
  have p := pos 0
  have q := pos (0+1)
  have either : 2*(hits A B 0 : ℤ)-3 = 1 ∨ 2*(hits A B 0 : ℤ)-3 = -1 := by omega
  rw [← Int.natAbs_mul]
  rcases either with e|e <;> rw [e] at total <;> simp only [mul_one,mul_neg_one] at total <;> omega

private theorem descent (a b : ℕ) (ha : 0 < a) (sq : a*a=3*(b*b)) : False := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    have prime : Nat.Prime 3 := by decide
    have factor : 3 ∣ a*a := ⟨_,sq⟩
    have t := prime.dvd_mul.mp factor
    obtain ⟨c,ac⟩ := t.elim id id
    have s : b*b = 3*(c*c) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
      rw [←sq,ac]
      ring
    have f : 3 ∣ b*b := ⟨_,s⟩
    have u := prime.dvd_mul.mp f
    obtain ⟨d,bd⟩ := u.elim id id
    apply ih c (by omega) d (by omega)
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    rw [←s,bd]
    ring

omit [NeZero n] in
private theorem tight_sum (r : Fin n → ℕ) (low : ∀ x, 3 ≤ r x)
    (total : (∑ x, r x) ≤ n*3) (x : Fin n) : r x = 3 := by
  by_contra h
  have lt : (∑ _ : Fin n, (3 : ℕ)) < ∑ y, r y :=
    sum_lt_sum (fun y _ => low y) ⟨x,mem_univ _,lt_of_le_of_ne (low x) (Ne.symm h)⟩
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at lt
  exact (not_lt_of_ge total) lt

/-- If one-overlap shifts never form a triangle, a one-overlap shift for
the first pair forces the other two overlaps to sum to three at every shift. -/
private theorem adjacent (f g h : Fin n → ℕ)
    (sf : 2*(∑ x, f x) ≤ 3*n) (sg : 2*(∑ x, g x) ≤ 3*n) (sh : 2*(∑ x, h x) ≤ 3*n)
    (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x) (ph : ∀ x, 0 < h x)
    (no : ∀ x y, f x = 1 → g y = 1 → h (y-x) ≠ 1) :
    ∀ x, f x + f (x+1) = 3 := by
  have forced (x : Fin n) (one : f x = 1) (y : Fin n) : g y + h (y-x) = 3 := by
    apply tight_sum (fun z => g z + h (z-x)) _ _ y
    · intro z
      have p := no x z one
      have a := pg z
      have b := ph (z-x)
      omega
    · have eq : (∑ z : Fin n, h (z-x)) = ∑ z, h z := (Equiv.subRight x).sum_comp h
      rw [sum_add_distrib,eq]
      omega
  have low (x : Fin n) : 3 ≤ f x + f (x+1) := by
    by_contra bad
    have left : f x = 1 := by have := pf x; have := pf (x+1); omega
    have right : f (x+1) = 1 := by have := pf x; have := pf (x+1); omega
    have step (y : Fin n) : g (y+1) = g y := by
      have a := forced x left y
      have b := forced (x+1) right (y+1)
      rw [add_sub_add_right_eq_sub] at b
      omega
    have flat : ∀ y : Fin n, g y = g 0 :=
      walk (fun y => g y = g 0) rfl (fun y eq => (step y).trans eq)
    have eq : (∑ y : Fin n, g y) = ∑ _ : Fin n, g 0 := sum_congr rfl (fun y _ => flat y)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at eq
    have all : (∑ z : Fin n, (g z + h (z-x))) = ∑ _ : Fin n, (3:ℕ) := sum_congr rfl (fun z _ => forced x left z)
    have move : (∑ z : Fin n, h (z-x)) = ∑ z, h z := (Equiv.subRight x).sum_comp h
    rw [sum_add_distrib,move,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at all
    have cancel : n*(2*g 0) = n*3 := by
      rw [mul_left_comm]
      omega
    have := Nat.eq_of_mul_eq_mul_left (NeZero.pos n) cancel
    omega
  have next : (∑ x : Fin n, f (x+1)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight (1:(Fin n))) f
  exact tight_sum (fun x => f x + f (x+1)) low (by rw [sum_add_distrib,next]; omega)

/-- If no two columns can be shifted apart, the three pairwise overlaps can
all be made exactly one whenever each mean overlap is at most three halves. -/
theorem triangle (A B C : Finset (Fin n))
    (a : 2*(A.card*B.card) ≤ 3*n) (b : 2*(A.card*C.card) ≤ 3*n)
    (c : 2*(B.card*C.card) ≤ 3*n)
    (ab : ∀ d : Fin n, hits A B d ≠ 0) (ac : ∀ d : Fin n, hits A C d ≠ 0)
    (bc : ∀ d : Fin n, hits B C d ≠ 0) :
    ∃ x y : Fin n, hits A B x = 1 ∧ hits A C y = 1 ∧ hits B C (y-x) = 1 := by
  by_contra no
  have bad (x y : Fin n) (l : hits A B x = 1) (r : hits A C y = 1) :
      hits B C (y-x) ≠ 1 := fun p => no ⟨x,y,l,r,p⟩
  have f : 2*(∑ d, hits A B d) ≤ 3*n := by rwa [sum_hits]
  have g : 2*(∑ d, hits A C d) ≤ 3*n := by rwa [sum_hits]
  have h : 2*(∑ d, hits B C d) ≤ 3*n := by rwa [sum_hits]
  have h' : 2*(∑ d : Fin n, hits B C (-d)) ≤ 3*n := by
    rw [show (∑ d : Fin n, hits B C (-d)) = ∑ d, hits B C d from Equiv.sum_comp (Equiv.neg (Fin n)) (hits B C)]
    exact h
  have u := fun d => Nat.pos_of_ne_zero (ab d)
  have v := fun d => Nat.pos_of_ne_zero (ac d)
  have w := fun d => Nat.pos_of_ne_zero (bc d)
  have pab := adjacent _ _ _ f g h u v w bad
  have pac : ∀ d : Fin n, hits A C d + hits A C (d+1) = 3 := by
    refine adjacent _ _ (fun d => hits B C (-d)) g f h' v u (fun d => w (-d)) ?_
    intro y x r l
    rw [neg_sub]
    exact bad x y l r
  have pbc : ∀ d : Fin n, hits B C d + hits B C (d+1) = 3 := by
    refine adjacent _ _ _ h g f w v u ?_
    intro z y k r l
    apply bad (y-z) y l r
    rw [sub_sub_cancel]
    exact k


  have tight (X Y : Finset (Fin n)) (alt : ∀ d : Fin n, hits X Y d + hits X Y (d+1) = 3) :
      2*(X.card*Y.card) = 3*n := by
    have tot : (∑ d : Fin n, (hits X Y d + hits X Y (d+1))) = ∑ _ : Fin n, (3:ℕ) :=
      sum_congr rfl (fun z _ => alt z)
    have shift : (∑ d : Fin n, hits X Y (d+1)) = ∑ d, hits X Y d :=
      Equiv.sum_comp (Equiv.addRight (1:(Fin n))) (hits X Y)
    rw [sum_add_distrib,shift,sum_hits,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at tot
    omega
  have fab := tight A B pab
  have fac := tight A C pac
  have fbc := tight B C pbc
  have positive := NeZero.pos n
  have even : n % 2 = 0 := by omega
  have hn : 1 < n := by omega
  have xy := bias_product even hn A B pab u
  have xz := bias_product even hn A C pac v
  have yz := bias_product even hn B C pbc w
  have nx : 0 < (bias A).natAbs := by
    by_contra! h0
    rw [show (bias A).natAbs=0 by omega,Nat.zero_mul] at xy
    omega
  have ny : 0 < A.card := by
    by_contra! h0
    rw [show A.card=0 by omega,Nat.zero_mul] at fab
    omega
  have nz : 0 < C.card := by
    by_contra! h0
    rw [show C.card=0 by omega,Nat.mul_zero] at fac
    omega
  have eq1 := Nat.eq_of_mul_eq_mul_left nx (show (bias A).natAbs * (bias B).natAbs =
      (bias A).natAbs * (bias C).natAbs by omega)
  have eq2 := Nat.eq_of_mul_eq_mul_left ny (show A.card * B.card=A.card * C.card by omega)
  rw [eq1] at yz
  rw [eq2] at fbc
  exact descent C.card (bias C).natAbs nz (by omega)

end ToroidalTriangle

namespace ToroidalSide96Irreducible
open Finset ToroidalSide40Reshift ToroidalSide96Strong

theorem triangle96 (A B C : Finset K) (a : A.card=12) (b : B.card=12) (c : C.card=12)
    (ab : ∀ d : K, hits A B d ≠ 0) (ac : ∀ d : K, hits A C d ≠ 0)
    (bc : ∀ d : K, hits B C d ≠ 0) :
    ∃ x y : K, hits A B x = 1 ∧ hits A C y = 1 ∧ hits B C (y-x) = 1 := by
  exact ToroidalTriangle.triangle A B C
    (by rw [a,b] <;> decide) (by rw [a,c] <;> decide) (by rw [b,c] <;> decide) ab ac bc

end ToroidalSide96Irreducible

namespace ToroidalSide96Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide96Strong

private def mark96 (A : Finset K) (x y : K) : ℕ := if y-x ∈ A then 1 else 0

private theorem count96 (A : Finset K) (x : K) :
    (∑ y : K, mark96 A x y) = A.card := by
  change (∑ y : K, (fun w : K => if w∈A then (1:ℕ) else 0) ((Equiv.subRight x) y)) = _
  rw [(Equiv.subRight x).sum_comp (fun w : K => if w∈A then (1:ℕ) else 0), ← card_filter]
  simp

private theorem overlap96 (A B : Finset K) (x z : K) :
    (∑ y : K, mark96 A x y * mark96 B z y) = hits A B (z-x) := by
  let f := fun w : K => if w∈A then (if w-(z-x)∈B then (1:ℕ) else 0) else 0
  have eq : (∑ y : K, mark96 A x y * mark96 B z y) =
      ∑ y : K, f ((Equiv.subRight x) y) := by
    apply sum_congr rfl
    intro y _
    change (if y-x∈A then (1:ℕ) else 0) * (if y-z∈B then 1 else 0) =
      if y-x∈A then (if y-x-(z-x)∈B then 1 else 0) else 0
    rw [show y-x-(z-x)=y-z by abel]
    by_cases h : y-x∈A <;> simp [h]
  rw [eq,(Equiv.subRight x).sum_comp f]
  dsimp only [f]
  rw [← sum_filter]
  rw [show (univ.filter (fun y : K => y ∈ A)) = A by ext; simp, hits, card_filter]

/-- Three pairwise overlaps of size one give three double rows or one triple row. -/
private theorem anchor_hist (l : K → ℕ) (cap : ∀ y, l y ≤ 3) (mass : (∑ y, l y)=36)
    (pairs : (level l 2).card+3*(level l 3).card=3) :
    hist 4 l = [63,30,3,0,0] ∨ hist 4 l = [62,33,0,1,0] := by
  have shape (y : K) : l y=0 ∨ l y=1 ∨ l y=2 ∨ l y=3 := by
    have := cap y
    omega
  have marks : (level l 1).card + 2*(level l 2).card + 3*(level l 3).card = ∑ y, l y := by
    simp only [level,card_filter]
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rcases shape y with h|h|h|h <;> simp [h]
  have rows : (level l 0).card + (level l 1).card + (level l 2).card + (level l 3).card = 96 := by
    have total : (univ : Finset K).card = 96 := by rw [card_univ,Fintype.card_fin]
    simp only [level,card_filter]
    refine Eq.trans ?_ total
    rw [card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rcases shape y with h|h|h|h <;> simp [h]
  have missing : level l 4 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have high : l y=4 := (mem_filter.mp hy).2
    have := cap y
    omega
  rw [mass] at marks
  change [(level l 0).card,(level l 1).card,(level l 2).card,(level l 3).card,
    (level l 4).card] = _ ∨ [(level l 0).card,(level l 1).card,(level l 2).card,
    (level l 3).card,(level l 4).card] = _
  rw [missing,card_empty]
  simp only [List.cons.injEq, and_true]
  omega

private theorem firstThree (A B C : Finset K) (a : A.card=12) (b : B.card=12)
    (c : C.card=12) (x z : K) (ab : hits A B x=1) (ac : hits A C z=1)
    (bc : hits B C (z-x)=1) :
    let l := added (added (added (fun _ : K => 0) A 0) B x) C z
    (∀ y, l y ≤ 4) ∧ (hist 4 l = [63,30,3,0,0] ∨ hist 4 l = [62,33,0,1,0]) := by
  intro l
  have form (y : K) : l y = mark96 A 0 y + mark96 B x y + mark96 C z y := by
    simp only [l,added,mark96,Nat.zero_add]
  have cap (y : K) : l y ≤ 3 := by
    rw [form]
    unfold mark96
    split_ifs <;> omega
  have mass : (∑ y,l y)=36 := by
    simp_rw [form]
    rw [sum_add_distrib,sum_add_distrib,count96,count96,count96,a,b,c]
  have pairs : (level l 2).card+3*(level l 3).card =
      ∑ y : K, (mark96 A 0 y * mark96 B x y + mark96 A 0 y * mark96 C z y +
        mark96 B x y * mark96 C z y) := by
    simp only [level,card_filter]
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [form y]
    by_cases ha : y-0 ∈ A <;> by_cases hb : y-x ∈ B <;> by_cases hc : y-z ∈ C <;>
      simp only [mark96,ha,hb,hc,if_true,if_false] <;> decide
  rw [sum_add_distrib,sum_add_distrib,overlap96,overlap96,overlap96,sub_zero,sub_zero,ab,ac,bc]
    at pairs
  exact ⟨fun y => (cap y).trans (by decide),anchor_hist l cap mass pairs⟩

/-- Choose shifts for the first three columns and continue with the matching five-column proof. -/
theorem play_anchor (B : K → Finset K) (C : Finset K)
    (cover : ∀ i, (B i).Nonempty → i∈C)
    (meet : ∀ i j, i≠j → (B i).Nonempty → (B j).Nonempty → ∀z:K,hits (B i) (B j) z ≠ 0)
    (xs : List K) (p : xs.Perm C.toList)
    (sizes : xs.map (fun i => (B i).card) = [12,12,12,12,12,12,12,12])
    (win : Wins [12,12,12,12,12] [63,30,3,0,0])
    (win' : Wins [12,12,12,12,12] [62,33,0,1,0]) :
    ∃ v : K→K, Reached (load B v) := by
  classical
  rcases xs with _|⟨i,_|⟨j,_|⟨k,cols⟩⟩⟩
  · simp at sizes
  · simp at sizes
  · simp at sizes
  simp only [List.map_cons,List.cons.injEq] at sizes
  obtain ⟨si,sj,sk,tail⟩ := sizes
  have nd := p.nodup_iff.mpr C.nodup_toList
  obtain ⟨oi,ndj⟩ := List.nodup_cons.mp nd
  obtain ⟨oj,ndk⟩ := List.nodup_cons.mp ndj
  obtain ⟨ok,rest⟩ := List.nodup_cons.mp ndk
  have ij : i≠j := fun e => oi (by simp [e])
  have ik : i≠k := fun e => oi (by simp [e])
  have jk : j≠k := fun e => oj (by simp [e])
  have ai : (B i).Nonempty := card_pos.mp (by rw [si]; decide)
  have aj : (B j).Nonempty := card_pos.mp (by rw [sj]; decide)
  have ak : (B k).Nonempty := card_pos.mp (by rw [sk]; decide)
  obtain ⟨x,z,ab,ac,bc⟩ := triangle96 (B i) (B j) (B k) si sj sk
    (meet i j ij ai aj) (meet i k ik ai ak) (meet j k jk aj ak)
  let l := added (added (added (fun _ : K => 0) (B i) 0) (B j) x) (B k) z
  obtain ⟨cap,history⟩ := firstThree (B i) (B j) (B k) si sj sk x z ab ac bc
  have after : Wins (cols.map (fun r => (B r).card)) (hist 4 l) := by
    rw [tail]
    change hist 4 l = [63,30,3,0,0] ∨ hist 4 l = [62,33,0,1,0] at history
    rcases history with h|h
    · rw [h]; exact win
    · rw [h]; exact win'
  obtain ⟨w,done⟩ := follow B cols rest l cap after
  let v := Function.update (Function.update (Function.update w k z) j x) i 0
  have whole : Reached (finish B (fun _ => 0) (i::j::k::cols) v) := by
    dsimp only [v]
    rw [finish_cons B _ i 0 _ oi,finish_cons B _ j x _ oj,finish_cons B _ k z _ ok]
    exact done
  have same : finish B (fun _ => 0) (i::j::k::cols) v = load B v := by
    funext y
    have eq : row B (i::j::k::cols).toFinset v y = row B univ v y := by
      ext a
      simp only [row,mem_filter,mem_univ,true_and,List.mem_toFinset]
      exact ⟨And.right,fun h => ⟨p.mem_iff.mpr (mem_toList.mpr (cover a ⟨_,h⟩)),h⟩⟩
    simp only [finish,eq,load,zero_add]
  exact ⟨v,same ▸ whole⟩

end ToroidalSide96Irreducible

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
namespace ToroidalSide96Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide96Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→96 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 96 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,s ≠ [12,12,12,12,12,12,12,12] → ∃w,w.Perm s ∧ Wins w [96,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=96)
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
  change c.sum=96 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 96 ≤ x*y) := by
    rw [eq]
    apply sizes_pairwise _ _ (p.nodup_iff.mpr C.nodup_toList)
    intro i hi j hj ne
    have h : (∑ _z:K, 1) ≤ ∑ z:K,hits (B i) (B j) z :=
      sum_le_sum (fun z _ => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (separated i j ne (on i hi) (on j hj) z)))
    rw [sum_hits] at h
    simpa [f,K] using h
  have mem := listed s (order.sum_eq.trans data.1) (fun x h=> data.2 _ (order.mem_iff.mp h)) sorted large
  by_cases same : s = [12,12,12,12,12,12,12,12]
  · exact play_anchor B C cover separated xs p (eq.symm.trans same) afterThree.1 afterThree.2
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=96)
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

end ToroidalSide96Irreducible
end

section
namespace ToroidalSide96Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide96Strong
theorem shape96 (A : K→Finset K) (mass : (∑i,(A i).card)=96)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide96Irreducible
end
end ToroidalR8Vertical96

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  ToroidalR8Vertical96.ToroidalSide96Irreducible.shape96
