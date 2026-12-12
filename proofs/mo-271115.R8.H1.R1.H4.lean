import OMAReductions.R_mo_271115_R8_H1_R1
import Mathlib

/-! A transversal for 58 marks by averaging vertical intersections and packing pairs and triples in two layers.
Credit: @Katsurado
-/

namespace ToroidalR8FiftyEight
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
      (∀ y, next y ≤ 2) ∧ ((doubles next).card≤(doubles l).card ∨
        (A.card=2 ∧ (doubles next).card≤(doubles l).card+1 ∧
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
  change (doubles next).card≤(doubles l).card ∨
    (A.card=2 ∧ (doubles next).card≤(doubles l).card+1 ∧ _)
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
namespace ToroidalSide58Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (58*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t : ℕ) : Prop := t ≤ 7 ∧ p+2*t ≤ 21
instance (p t : ℕ) : Decidable (permitted p t) := by unfold permitted; infer_instance

def terminal (u : State) : Bool :=
  decide (permitted (u.getD 2 0) (u.getD 3 0))

def Wins : List ℕ→State→Prop
  | [],u => terminal u=true
  | a::rest,u => ∃w : List ℤ, ∀h : State, h.length=4 → h.sum=a →
      (∀j<4,h.getD j 0 ≤ u.getD j 0) → score 3 a u h w ≤ 0 →
        h.getD 3 0=0 ∧ Wins rest (next 3 u h)

theorem tab_at (d : ℕ) (f : ℕ → ℕ) {k : ℕ} (h : k < d+1) :
    (tab d f).getD k 0=f k := by
  rw [List.getD_eq_getElem _ _ (by simpa [tab] using h)]
  simp [tab]

theorem tab_total (d : ℕ) (f : ℕ → ℕ) : (tab d f).sum=∑ k∈range (d+1), f k := by
  have eq : (List.range (d+1)).toFinset=range (d+1) := by ext k; simp
  simpa only [tab,eq] using (List.sum_toFinset f (List.nodup_range (n:=d+1))).symm

end ToroidalSide58Strong
end

section
namespace ToroidalSide58Irreducible
open ToroidalSide58Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t<8 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=58-r-2*p-3*t
  [58-(y+p+t),y,p,t]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=58-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 58 ∧ (t=0 ∨ bound<58*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound<58*(b*first+c*j)))
private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 3 a [x,y,p,t] [e,f,g,k] [0,b,c,d] =
      ((58*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(58*(e:ℤ)-a*x)+(b:ℤ)*(58*f-a*y)+(c:ℤ)*(58*g-a*p)+(d:ℤ)*(58*k-a*t)=_
  push_cast
  ring
private theorem move_wins (a : ℕ) (rest : List ℕ) (p t b c d nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t (b,c,d) nextCap=true)
    (after : ∀p' t', p'< width nextCap t' → Wins rest (shape rest.sum p' t')) :
    Wins (a::rest) (shape (a+rest.sum) p t) := by
  let y:=58-(a+rest.sum)-2*p-3*t
  let x:=58-(y+p+t)
  let bound:=a*(b*y+c*p+d*t)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t ≤ 58 ∧ (t=0 ∨ bound<58*d) := of_decide_eq_true ok
  refine ⟨[0,b,c,d],?_⟩
  intro h len mass cap scoreOK
  rcases h with _|⟨e,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨f,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨g,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨k,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨l,h⟩
  case cons => simp only [List.length_cons] at len;omega
  have hx : e ≤ x := cap 0 (by decide)
  have hy : f ≤ y := cap 1 (by decide)
  have hp : g ≤ p := cap 2 (by decide)
  have ht : k ≤ t := cap 3 (by decide)
  change score 3 a [x,y,p,t] [e,f,g,k] [0,b,c,d] ≤ 0 at scoreOK
  rw [expand_score] at scoreOK
  have sc : 58*(b*f+c*g+d*k) ≤ bound := by
    have z : ((58*(b*f+c*g+d*k):ℕ):ℤ)≤((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
    exact_mod_cast z
  have k0 : k=0 := by
    rcases input.2 with h|h
    · omega
    · by_contra! pos
      have dk : d ≤ d*k := by simpa using (Nat.mul_le_mul_left d (show 1 ≤ k by omega))
      omega
  subst k
  change e+(f+(g+(0+0)))=a at mass
  simp only [Nat.mul_zero,Nat.add_zero] at sc mass
  have inside : g∈List.range (min p a+1) := List.mem_range.mpr (by omega)
  have rule:=of_decide_eq_true (List.all_eq_true.mp all g inside)
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound<58*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
  have admits : p-g+f < width nextCap (t+g) := by
    by_contra! h
    have hf : width nextCap (t+g)-(p-g) ≤ f := by omega
    have bf:=Nat.mul_le_mul_left b hf
    omega
  refine ⟨rfl,?_⟩
  have nextShape : next 3 [x,y,p,t] [e,f,g,0]=shape rest.sum (p-g+f) (t+g) := by
    change [x-e,y-f+e,p-g+f,t+g]=_
    unfold shape
    have total:=input.1
    dsimp [x,y] at hx hy ⊢
    simp only [List.cons.injEq, and_true]
    omega
  change Wins rest (next 3 [x,y,p,t] [e,f,g,0])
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
        smallMove (a+tail.sum) a p t (prices ((row.coeff >>> (8*(p+32*t)))%256)) child.cap))

theorem gates_win (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ) (count : ℕ)
    (checks : ∀i < count,gateOK get prices i=true) (i : ℕ) (inside : i < count)
    (p t : ℕ) (fits : p < width (get i).cap t) : Wins (get i).order (shape (get i).order.sum p t) := by
  induction i using Nat.strong_induction_on generalizing p t with
  | h i ih =>
    have check:=checks i inside
    have ht : t<8 := by by_contra! h;simp [width,show ¬t<8 by omega] at fits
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
      apply move_wins a tail p t ((prices (((get i).coeff >>> (8*(p+32*t)))%256)).1)
        ((prices (((get i).coeff >>> (8*(p+32*t)))%256)).2.1)
        ((prices (((get i).coeff >>> (8*(p+32*t)))%256)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide58Irreducible
end

section
namespace ToroidalSide58Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,3,0),(1,1,8),(1,1,7),(1,1,4),(1,1,6),(1,1,5),(1,1,9),(3,8,0),(1,1,10),(1,2,0),(1,1,11),(1,4,0),(2,7,0),(1,1,12),(2,3,0),(1,2,8),(5,8,0),(1,2,10),(2,5,0),(1,3,6),(5,9,0),(4,7,0),(1,1,13),(8,11,0),(7,10,0),(3,7,0),(2,9,0),(1,1,15),(1,2,9),(1,2,6),(1,1,16),(1,1,14),(4,9,0),(1,3,7),(3,5,0),(8,9,0),(7,11,0),(1,2,7),(4,5,0),(1,3,9),(1,3,11),(1,1,3),(14,313,0),(13,360,0),(14,345,0),(15,332,0),(2,55,0),(13,314,0),(7,150,0),(3,4,0),(1,2,11),(1,3,10),(6,11,0),(1,5,10),(1,5,11),(1,2,12),(1,1,20),(1,1,19),(13,326,0),(7,134,0),(1,4,7),(11,300,0),(12,283,0),(13,268,0),(14,255,0),(3,59,0),(13,222,0),(1,15,0),(1,18,0),(2,3,17),(2,3,15),(2,5,14),(1,3,8),(1,4,15),(1,1,26),(1,3,14),(1,1,23),(1,1,21),(1,1,17),(8,13,0),(1,1,18),(9,214,0),(10,199,0),(11,186,0),(12,175,0),(13,372,0),(7,179,0),(12,341,0),(13,280,0),(3,56,23),(11,252,0),(12,247,0),(13,188,0),(11,204,0),(4,63,0),(13,176,0),(76,435,0),(65,448,0),(81,422,0),(52,459,0),(23,145,0),(86,411,0),(37,468,0),(55,446,0),(73,424,0),(91,402,0),(5,7,46),(5,7,0),(2,3,21),(5,7,50),(13,348,0),(3,362,0),(65,464,0),(13,119,0),(69,452,0),(5,7,37),(7,10,52),(3,5,28),(5,8,46),(61,435,0),(7,64,0),(65,422,0),(35,459,0),(52,435,0),(23,137,0),(5,7,33),(2,3,14),(5,8,41),(4,7,37),(49,464,0),(5,68,0),(13,113,0),(2,3,13),(2,5,16),(5,8,37),(2,5,17),(4,7,33),(2,5,19),(46,435,0),(33,448,0),(49,422,0),(33,464,0),(31,435,0),(17,448,0),(33,422,0),(16,435,0),(8,225,0),(1,28,0),(1,2,5),(4,5,19),(5,6,27),(1,4,11),(1,6,12),(6,7,35),(5,7,35),(1,5,14),(1,5,15),(7,8,42),(3,4,22),(6,7,40),(1,8,24),(1,1,25),(7,9,50),(7,8,46),(2,3,18),(1,6,22),(1,1,24),(1,1,70),(7,10,58),(7,9,55),(7,8,51),(1,4,18),(1,1,42),(1,1,41),(7,11,66),(7,10,63),(7,9,60),(7,8,56),(1,3,15),(1,1,28),(1,1,27),(1,1,118),(7,12,75),(7,11,72),(7,13,83),(7,12,81),(106,435,0),(97,448,0),(113,422,0),(86,459,0),(103,435,0),(40,137,0),(73,468,0),(91,446,0),(109,424,0),(58,475,0),(11,65,0),(32,145,0),(23,83,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x20a30e412516,0x0,0⟩,
  ⟨[2],0x1,0x0,0⟩,
  ⟨[3],0xe,0x0,0⟩,
  ⟨[4],0x210724b3d4,0x606000000000000000000000000000000000000000000000000000000009504060600000000000000000000000000000000000000000000000000040404040404060000000000000000000000000000000000000000000000040404040404040404000000000000000000000000000000000000000000040404040404040404040400000000000000000000000000000000002a2a2a2a04040404040404040404040000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x318a30f454,0x3d030300000000000000000000000000000000000000000000000000001e1e1e05050500000000000000000000000000000000000000000000961e1e1e1e1e050505050000000000000000000000000000000000000000040406060606060606060505000000000000000000000000000000000004040404040406060606060606060600000000000000000000000000000004040404040404040406060606060606060000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x31882ce453,0x990909000000000000000000000000000000000000000000000000000098282802020200000000000000000000000000000000000000000000000010101010030303020000000000000000000000000000000000000000009726262626260503030303000000000000000000000000000000000000060606060606050505050505050300000000000000000000000000000004040606060606060606060505050505050000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x214728d413,0x1c1c0000000000000000000000000000000000000000000000000000009d9c0b0b0b0000000000000000000000000000000000000000000000000029292907070709000000000000000000000000000000000000000000009b10101010020202020200000000000000000000000000000000000000059a050505101003030303020200000000000000000000000000000000060606060505050505050503030303030000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x210620c3d2,0xa24b00000000000000000000000000000000000000000000000000000000a11c1f1f00000000000000000000000000000000000000000000000000004a4a0b0e0e0e00000000000000000000000000000000000000000000000012121207070909090000000000000000000000000000000000000000a09f1d1d1d1d020202070707000000000000000000000000000000000005059e0505030303030303020202020000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x10c51ca392,0xa800000000000000000000000000000000000000000000000000000000004d4da7000000000000000000000000000000000000000000000000000000a6201c1c1f000000000000000000000000000000000000000000000000004c4c0b0b0e0e0e00000000000000000000000000000000000000000000a512121207070909090900000000000000000000000000000000000003a4a30303031d020202020707070000000000000000000000000000000000002400000000000000000000000000,0⟩,
  ⟨[10],0x84188391,0xaead000000000000000000000000000000000000000000000000000000003a3a394e0000000000000000000000000000000000000000000000000000ac17172020200000000000000000000000000000000000000000000000003838090b0b0b0b0e00000000000000000000000000000000000003abaaa9121212070707070709090000000000000000000000000000000000002427000000000000000000000000,0⟩,
  ⟨[11],0x43147351,0xb600000000000000000000000000000000000000000000000000000000004bb5b40000000000000000000000000000000000000000000000000000001c1f1f4f4f00000000000000000000000000000000000000000000000000b30e0e0e0e171700000000000000000000000000000000000000b2b1b0af333307090909090b0b0000000000000000000000000000000000002427180000000000000000000000,0⟩,
  ⟨[12],0x106290,0x3a39394e000000000000000000000000000000000000000000000000000017172020201c00000000000000000000000000000000000000000000b8b73809090b0b0b0b0e0000000000000000000000000000000000002427180f00000000000000000000,0⟩,
  ⟨[13],0x5250,0x1c1c1f1f1f0000000000000000000000000000000000000000000000bab90b0b0b0e0e0e170000000000000000000000000000000000002427180f500a0000000000000000,0⟩,
  ⟨[14],0x21cf,0x5151000000000000000000000000000000000000000000000000000e0e0e171717200000000000000000000000000000000000002427180f50160000000000000000,0⟩,
  ⟨[15],0x8,0xbb00000000000000,0⟩,
  ⟨[16],0x8,0xbdbc000000000000,0⟩]

def gateData1 : Array RowGate := #[
  ⟨[17],0x8,0xc0bfbe0000000000,0⟩,
  ⟨[18],0x7,0xc3c2c100000000,0⟩,
  ⟨[19],0x7,0xc7c6c5c4000000,0⟩,
  ⟨[20],0x1,0x0,0⟩,
  ⟨[21],0x1,0x0,0⟩,
  ⟨[22],0x1,0x0,0⟩,
  ⟨[23],0x1,0x0,0⟩,
  ⟨[24],0x1,0x0,0⟩,
  ⟨[25],0x1,0x0,0⟩,
  ⟨[26],0x1,0x0,0⟩,
  ⟨[27],0x1,0x0,0⟩,
  ⟨[28],0x1,0x0,0⟩,
  ⟨[29],0x1,0x0,0⟩,
  ⟨[58],0x1,0x0,0⟩,
  ⟨[8,8],0x4524d,0x200000000000000000000000000000000000000000000000000000049030303030000000000000000000000000000000000000000000000484805050505050303000000000000000000000000000000000000000a1a1a16000000000000000000,7⟩,
  ⟨[9,7],0x4524d,0x90000000000000000000000000000000000000000000000000000001d020202070000000000000000000000000000000000000000000000107f7e030303030302000000000000000000000000000000000000000a0a1511000000000000000000,6⟩]

def gateData2 : Array RowGate := #[
  ⟨[9,8],0x420c,0x28020202000000000000000000000000000000000000000000000000868503030303030300000000000000000000000000000000000000001a1a15110000000000000000,7⟩,
  ⟨[9,9],0x31cb,0x101002000000000000000000000000000000000000000000000000004905030303030300000000000000000000000000000000000000000001080a0000000000000000,8⟩,
  ⟨[10,6],0x4524d,0xe000000000000000000000000000000000000000000000000000000120707090900000000000000000000000000000000000000000000001d75740202020202070000000000000000000000000000000000000016160f19000000000000000000,5⟩,
  ⟨[10,7],0x320c,0x70709000000000000000000000000000000000000000000000000104747020202020200000000000000000000000000000000000000000a0a230f0000000000000000,6⟩,
  ⟨[10,8],0x31cb,0x34070700000000000000000000000000000000000000000000000000888703020202020000000000000000000000000000000000000000001a1a230f00000000000000,7⟩,
  ⟨[10,9],0x218a,0x1d0700000000000000000000000000000000000000000000000000002803030202020000000000000000000000000000000000000000000008081500000000000000,8⟩,
  ⟨[10,10],0x149,0x360303020200000000000000000000000000000000000000000000000d0d15000000000000,9⟩,
  ⟨[11,6],0x31cc,0x330b0b00000000000000000000000000000000000000000000000000464602070707070000000000000000000000000000000000000000160f19180000000000000000,5⟩,
  ⟨[11,7],0x218c,0xb0b000000000000000000000000000000000000000000000000000080020207070700000000000000000000000000000000000000000a0a23250f00000000000000,6⟩,
  ⟨[11,8],0x218a,0x290b00000000000000000000000000000000000000000000000000008a8902020707000000000000000000000000000000000000000000001a232511000000000000,7⟩,
  ⟨[11,9],0x14a,0x34020202070000000000000000000000000000000000000000000001083515000000000000,8⟩,
  ⟨[11,10],0x108,0x370202020000000000000000000000000000000000000000000000000d35000000000000,9⟩,
  ⟨[11,11],0x108,0x363602020000000000000000000000000000000000000000000000000c0c000000000000,10⟩,
  ⟨[12,5],0x18d,0x6b0709090909000000000000000000000000000000000000000f1119180f3200000000000000,4⟩,
  ⟨[12,6],0x18c,0x7776070909090000000000000000000000000000000000000000161619181900000000000000,5⟩,
  ⟨[12,7],0x18b,0x1281070709090000000000000000000000000000000000000000000a0a252511000000000000,6⟩]

def gateData3 : Array RowGate := #[
  ⟨[12,8],0x10a,0x12070709000000000000000000000000000000000000000000001a1a2523160000000000,7⟩,
  ⟨[12,9],0x109,0x3407070700000000000000000000000000000000000000000000000808350a0000000000,8⟩,
  ⟨[12,10],0x108,0x373707070000000000000000000000000000000000000000000000000d0d0a0000000000,9⟩,
  ⟨[12,11],0x6,0xc0000000000,10⟩,
  ⟨[12,12],0x5,0xc00000000,11⟩,
  ⟨[13,5],0x18c,0x6e6d090b0b0b00000000000000000000000000000000000000001119180f196c000000000000,4⟩,
  ⟨[13,6],0x10b,0x9090b0b000000000000000000000000000000000000000000161918190f000000000000,5⟩,
  ⟨[13,7],0x7,0x23160000000000,6⟩,
  ⟨[13,8],0x6,0x150000000000,7⟩,
  ⟨[13,9],0x6,0xa0000000000,8⟩,
  ⟨[13,10],0x6,0xa2100000000,9⟩,
  ⟨[13,11],0x5,0x1300000000,10⟩,
  ⟨[13,12],0x5,0xc01000000,11⟩,
  ⟨[13,13],0x5,0x1b1b000000,12⟩,
  ⟨[14,5],0x7,0xf6f0000000000,4⟩,
  ⟨[14,6],0x7,0xf110000000000,5⟩]

def gateData4 : Array RowGate := #[
  ⟨[14,7],0x6,0x150000000000,6⟩,
  ⟨[14,8],0x6,0x150a00000000,7⟩,
  ⟨[14,9],0x6,0xa2100000000,8⟩,
  ⟨[14,10],0x5,0x2108000000,9⟩,
  ⟨[14,11],0x5,0xc01000000,10⟩,
  ⟨[14,12],0x5,0xc0c0c0000,11⟩,
  ⟨[14,13],0x5,0x1b1b1b0000,12⟩,
  ⟨[14,14],0x4,0x1b1b9400,13⟩,
  ⟨[15,4],0x7,0x32610000000000,3⟩,
  ⟨[15,5],0x7,0xf117000000000,4⟩,
  ⟨[15,6],0x6,0x117800000000,5⟩,
  ⟨[15,7],0x6,0x150a00000000,6⟩,
  ⟨[15,8],0x6,0x150a8b000000,7⟩,
  ⟨[15,9],0x5,0x2108000000,8⟩,
  ⟨[15,10],0x5,0x21088f0000,9⟩,
  ⟨[15,11],0x5,0xc010c0000,10⟩]

def gateData5 : Array RowGate := #[
  ⟨[15,12],0x5,0xc0c0c9200,11⟩,
  ⟨[15,13],0x4,0x1b1b9300,12⟩,
  ⟨[15,14],0x1,0x0,13⟩,
  ⟨[15,15],0x1,0x0,14⟩,
  ⟨[16,4],0x7,0x32636200000000,3⟩,
  ⟨[16,5],0x6,0x117100000000,4⟩,
  ⟨[16,6],0x6,0x117a79000000,5⟩,
  ⟨[16,7],0x6,0x150a82000000,6⟩,
  ⟨[16,8],0x5,0xa8d8c0000,7⟩,
  ⟨[16,9],0x5,0x21088e0000,8⟩,
  ⟨[16,10],0x5,0x2108919000,9⟩,
  ⟨[16,11],0x1,0x0,10⟩,
  ⟨[16,12],0x1,0x0,11⟩,
  ⟨[16,13],0x1,0x0,12⟩,
  ⟨[16,14],0x1,0x0,13⟩,
  ⟨[16,15],0x1,0x0,14⟩]

def gateData6 : Array RowGate := #[
  ⟨[16,16],0x1,0x0,15⟩,
  ⟨[17,4],0x6,0x666564000000,3⟩,
  ⟨[17,5],0x6,0x117372000000,4⟩,
  ⟨[17,6],0x6,0x117d7c7b0000,5⟩,
  ⟨[17,7],0x5,0xa84830000,6⟩,
  ⟨[17,8],0x1,0x0,7⟩,
  ⟨[17,9],0x1,0x0,8⟩,
  ⟨[17,10],0x1,0x0,9⟩,
  ⟨[17,11],0x1,0x0,10⟩,
  ⟨[17,12],0x1,0x0,11⟩,
  ⟨[17,13],0x1,0x0,12⟩,
  ⟨[17,14],0x1,0x0,13⟩,
  ⟨[17,15],0x1,0x0,14⟩,
  ⟨[17,16],0x1,0x0,15⟩,
  ⟨[17,17],0x1,0x0,16⟩,
  ⟨[18,4],0x6,0x6a6968670000,3⟩]

def gateData7 : Array RowGate := #[
  ⟨[18,5],0x1,0x0,4⟩,
  ⟨[18,6],0x1,0x0,5⟩,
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
  ⟨[19,4],0x1,0x0,3⟩,
  ⟨[19,5],0x1,0x0,4⟩]

def gateData8 : Array RowGate := #[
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
  ⟨[20,3],0x1,0x0,2⟩,
  ⟨[20,4],0x1,0x0,3⟩]

def gateData9 : Array RowGate := #[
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
  ⟨[22,3],0x1,0x0,2⟩,
  ⟨[22,4],0x1,0x0,3⟩,
  ⟨[22,5],0x1,0x0,4⟩,
  ⟨[22,6],0x1,0x0,5⟩]

def gateData11 : Array RowGate := #[
  ⟨[22,7],0x1,0x0,6⟩,
  ⟨[22,8],0x1,0x0,7⟩,
  ⟨[22,9],0x1,0x0,8⟩,
  ⟨[22,10],0x1,0x0,9⟩,
  ⟨[22,11],0x1,0x0,10⟩,
  ⟨[22,12],0x1,0x0,11⟩,
  ⟨[22,13],0x1,0x0,12⟩,
  ⟨[22,14],0x1,0x0,13⟩,
  ⟨[23,3],0x1,0x0,2⟩,
  ⟨[23,4],0x1,0x0,3⟩,
  ⟨[23,5],0x1,0x0,4⟩,
  ⟨[23,6],0x1,0x0,5⟩,
  ⟨[23,7],0x1,0x0,6⟩,
  ⟨[23,8],0x1,0x0,7⟩,
  ⟨[23,9],0x1,0x0,8⟩,
  ⟨[23,10],0x1,0x0,9⟩]

def gateData12 : Array RowGate := #[
  ⟨[23,11],0x1,0x0,10⟩,
  ⟨[23,12],0x1,0x0,11⟩,
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩,
  ⟨[24,5],0x1,0x0,4⟩,
  ⟨[24,6],0x1,0x0,5⟩,
  ⟨[24,7],0x1,0x0,6⟩,
  ⟨[24,8],0x1,0x0,7⟩,
  ⟨[24,9],0x1,0x0,8⟩,
  ⟨[24,10],0x1,0x0,9⟩,
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[25,6],0x1,0x0,5⟩,
  ⟨[25,7],0x1,0x0,6⟩,
  ⟨[25,8],0x1,0x0,7⟩]

def gateData13 : Array RowGate := #[
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩,
  ⟨[26,5],0x1,0x0,4⟩,
  ⟨[26,6],0x1,0x0,5⟩,
  ⟨[27,3],0x1,0x0,2⟩,
  ⟨[27,4],0x1,0x0,3⟩,
  ⟨[29,29],0x1,0x0,28⟩,
  ⟨[30,28],0x1,0x0,27⟩,
  ⟨[31,27],0x1,0x0,26⟩,
  ⟨[32,26],0x1,0x0,25⟩,
  ⟨[33,25],0x1,0x0,24⟩,
  ⟨[34,24],0x1,0x0,23⟩,
  ⟨[35,23],0x1,0x0,22⟩,
  ⟨[36,22],0x1,0x0,21⟩,
  ⟨[37,21],0x1,0x0,20⟩,
  ⟨[38,20],0x1,0x0,19⟩]

def gateData14 : Array RowGate := #[
  ⟨[39,19],0x1,0x0,18⟩,
  ⟨[40,18],0x1,0x0,17⟩,
  ⟨[41,17],0x1,0x0,16⟩,
  ⟨[42,16],0x1,0x0,15⟩,
  ⟨[43,15],0x1,0x0,14⟩,
  ⟨[44,14],0x1,0x0,13⟩,
  ⟨[45,13],0x1,0x0,12⟩,
  ⟨[46,12],0x1,0x0,11⟩,
  ⟨[47,11],0x1,0x0,10⟩,
  ⟨[48,10],0x1,0x0,9⟩,
  ⟨[49,9],0x1,0x0,8⟩,
  ⟨[50,8],0x1,0x0,7⟩,
  ⟨[51,7],0x1,0x0,6⟩,
  ⟨[52,6],0x1,0x0,5⟩,
  ⟨[53,5],0x1,0x0,4⟩,
  ⟨[54,4],0x1,0x0,3⟩]

def gateData15 : Array RowGate := #[
  ⟨[55,3],0x1,0x0,2⟩,
  ⟨[56,2],0x1,0x0,1⟩,
  ⟨[8,8,8],0x108,0x14145a060000000000000000000000000000000000000000000000000101080a0a000000,30⟩,
  ⟨[9,8,8],0xc7,0x141405000000000000000000000000000000000000000000000000000108010a000000,30⟩,
  ⟨[9,9,7],0xc7,0x141405000000000000000000000000000000000000000000000000000108010a000000,31⟩,
  ⟨[9,9,8],0xc6,0x1414050000000000000000000000000000000000000000000000000000010801000000,32⟩,
  ⟨[9,9,9],0x86,0x14050000000000000000000000000000000000000000000000000000010108010000,33⟩,
  ⟨[10,8,8],0xc6,0x2222030000000000000000000000000000000000000000000000000000080101000000,30⟩,
  ⟨[10,9,7],0xc6,0x2222030000000000000000000000000000000000000000000000000000080101000000,31⟩,
  ⟨[10,9,8],0x45,0x50000000000000000000000000000000000000000000000000000000801010000,32⟩,
  ⟨[10,9,9],0x85,0x14050000000000000000000000000000000000000000000000000000000108013e00,33⟩,
  ⟨[10,10,6],0xc6,0x2222030000000000000000000000000000000000000000000000000000080808000000,34⟩,
  ⟨[10,10,7],0x85,0x3d050000000000000000000000000000000000000000000000000000000801010000,35⟩,
  ⟨[10,10,8],0x85,0x14050000000000000000000000000000000000000000000000000000000108013e00,36⟩,
  ⟨[10,10,9],0x4,0x1015b00,37⟩,
  ⟨[10,10,10],0x4,0x10d5e00,38⟩]

def gateData16 : Array RowGate := #[
  ⟨[11,8,8],0x5,0x101010000,30⟩,
  ⟨[11,9,7],0x5,0x101010000,31⟩,
  ⟨[11,9,8],0x4,0x1012f00,32⟩,
  ⟨[11,9,9],0x4,0x8013f00,33⟩,
  ⟨[11,10,6],0x5,0x808010000,34⟩,
  ⟨[11,10,7],0x4,0x1012f00,35⟩,
  ⟨[11,10,8],0x4,0x8013f00,36⟩,
  ⟨[11,10,9],0x4,0x1014200,37⟩,
  ⟨[11,10,10],0x4,0x10d5f00,38⟩,
  ⟨[11,11,6],0x4,0x8012f00,39⟩,
  ⟨[11,11,7],0x4,0x10d5800,40⟩,
  ⟨[11,11,8],0x4,0x1014200,41⟩,
  ⟨[11,11,9],0x4,0xd0d5c00,42⟩,
  ⟨[11,11,10],0x3,0x10100,43⟩,
  ⟨[11,11,11],0x3,0x10100,44⟩,
  ⟨[12,8,8],0x4,0x1012c00,30⟩]

def gateData17 : Array RowGate := #[
  ⟨[12,9,7],0x4,0x1012c00,31⟩,
  ⟨[12,9,8],0x4,0x1013000,32⟩,
  ⟨[12,9,9],0x4,0x8014000,33⟩,
  ⟨[12,10,6],0x4,0x8012c00,34⟩,
  ⟨[12,10,7],0x4,0x1013000,35⟩,
  ⟨[12,10,8],0x4,0x8014000,36⟩,
  ⟨[12,10,9],0x4,0x1014300,37⟩,
  ⟨[12,10,10],0x3,0xd6000,38⟩,
  ⟨[12,11,6],0x4,0x8013000,39⟩,
  ⟨[12,11,7],0x4,0x10d3b00,40⟩,
  ⟨[12,11,8],0x4,0x1014300,41⟩,
  ⟨[12,11,9],0x3,0xd4500,42⟩,
  ⟨[12,11,10],0x3,0x10100,43⟩,
  ⟨[12,11,11],0x3,0x10100,44⟩,
  ⟨[12,12,5],0x4,0xc0c5600,45⟩,
  ⟨[12,12,6],0x4,0xc0c3b00,46⟩]

def gateData18 : Array RowGate := #[
  ⟨[12,12,7],0x4,0xd0d5900,47⟩,
  ⟨[12,12,8],0x3,0xd4500,48⟩,
  ⟨[12,12,9],0x3,0xd5d00,49⟩,
  ⟨[12,12,10],0x3,0x10100,50⟩,
  ⟨[12,12,11],0x1,0x0,51⟩,
  ⟨[12,12,12],0x1,0x0,52⟩,
  ⟨[13,8,8],0x4,0x1012d00,30⟩,
  ⟨[13,9,7],0x4,0x1012d00,31⟩,
  ⟨[13,9,8],0x4,0x1013100,32⟩,
  ⟨[13,9,9],0x4,0x1014100,33⟩,
  ⟨[13,10,6],0x4,0x8012d00,34⟩,
  ⟨[13,10,7],0x4,0x1013100,35⟩,
  ⟨[13,10,8],0x4,0x1014100,36⟩,
  ⟨[13,10,9],0x3,0x14400,37⟩,
  ⟨[13,10,10],0x1,0x0,38⟩,
  ⟨[13,11,6],0x4,0x8013100,39⟩]

def gateData19 : Array RowGate := #[
  ⟨[13,11,7],0x4,0xd0d2b00,40⟩,
  ⟨[13,11,8],0x3,0x14400,41⟩,
  ⟨[13,11,9],0x1,0x0,42⟩,
  ⟨[13,11,10],0x1,0x0,43⟩,
  ⟨[13,11,11],0x1,0x0,44⟩,
  ⟨[13,12,5],0x4,0xc0c5700,45⟩,
  ⟨[13,12,6],0x4,0xc0c2b00,46⟩,
  ⟨[13,12,7],0x3,0xd3c00,47⟩,
  ⟨[13,12,8],0x1,0x0,48⟩,
  ⟨[13,12,9],0x1,0x0,49⟩,
  ⟨[13,12,10],0x1,0x0,50⟩,
  ⟨[13,12,11],0x1,0x0,51⟩,
  ⟨[13,12,12],0x1,0x0,52⟩,
  ⟨[13,13,5],0x4,0xc0c2b00,53⟩,
  ⟨[13,13,6],0x3,0xc3c00,54⟩,
  ⟨[13,13,7],0x1,0x0,55⟩]

def gateData20 : Array RowGate := #[
  ⟨[13,13,8],0x1,0x0,56⟩,
  ⟨[13,13,9],0x1,0x0,57⟩,
  ⟨[13,13,10],0x1,0x0,58⟩,
  ⟨[13,13,11],0x1,0x0,59⟩,
  ⟨[13,13,12],0x1,0x0,60⟩,
  ⟨[13,13,13],0x1,0x0,61⟩,
  ⟨[14,8,8],0x4,0x1012e00,30⟩,
  ⟨[14,9,7],0x4,0x1012e00,31⟩,
  ⟨[14,9,8],0x1,0x0,32⟩,
  ⟨[14,9,9],0x1,0x0,33⟩,
  ⟨[14,10,6],0x4,0x8012e00,34⟩,
  ⟨[14,10,7],0x1,0x0,35⟩,
  ⟨[14,10,8],0x1,0x0,36⟩,
  ⟨[14,10,9],0x1,0x0,37⟩,
  ⟨[14,10,10],0x1,0x0,38⟩,
  ⟨[14,11,6],0x1,0x0,39⟩]

def gateData21 : Array RowGate := #[
  ⟨[14,11,7],0x1,0x0,40⟩,
  ⟨[14,11,8],0x1,0x0,41⟩,
  ⟨[14,11,9],0x1,0x0,42⟩,
  ⟨[14,11,10],0x1,0x0,43⟩,
  ⟨[14,11,11],0x1,0x0,44⟩,
  ⟨[14,12,5],0x1,0x0,45⟩,
  ⟨[14,12,6],0x1,0x0,46⟩,
  ⟨[14,12,7],0x1,0x0,47⟩,
  ⟨[14,12,8],0x1,0x0,48⟩,
  ⟨[14,12,9],0x1,0x0,49⟩,
  ⟨[14,12,10],0x1,0x0,50⟩,
  ⟨[14,12,11],0x1,0x0,51⟩,
  ⟨[14,12,12],0x1,0x0,52⟩,
  ⟨[14,13,5],0x1,0x0,53⟩,
  ⟨[14,13,6],0x1,0x0,54⟩,
  ⟨[14,13,7],0x1,0x0,55⟩]

def gateData22 : Array RowGate := #[
  ⟨[14,13,8],0x1,0x0,56⟩,
  ⟨[14,13,9],0x1,0x0,57⟩,
  ⟨[14,13,10],0x1,0x0,58⟩,
  ⟨[14,13,11],0x1,0x0,59⟩,
  ⟨[14,13,12],0x1,0x0,60⟩,
  ⟨[14,13,13],0x1,0x0,61⟩,
  ⟨[14,14,5],0x1,0x0,62⟩,
  ⟨[14,14,6],0x1,0x0,63⟩,
  ⟨[14,14,7],0x1,0x0,64⟩,
  ⟨[14,14,8],0x1,0x0,65⟩,
  ⟨[14,14,9],0x1,0x0,66⟩,
  ⟨[14,14,10],0x1,0x0,67⟩,
  ⟨[14,14,11],0x1,0x0,68⟩,
  ⟨[14,14,12],0x1,0x0,69⟩,
  ⟨[14,14,13],0x1,0x0,70⟩,
  ⟨[14,14,14],0x1,0x0,71⟩]

def gateData23 : Array RowGate := #[
  ⟨[15,8,8],0x1,0x0,30⟩,
  ⟨[15,9,7],0x1,0x0,31⟩,
  ⟨[15,9,8],0x1,0x0,32⟩,
  ⟨[15,9,9],0x1,0x0,33⟩,
  ⟨[15,10,6],0x1,0x0,34⟩,
  ⟨[15,10,7],0x1,0x0,35⟩,
  ⟨[15,10,8],0x1,0x0,36⟩,
  ⟨[15,10,9],0x1,0x0,37⟩,
  ⟨[15,10,10],0x1,0x0,38⟩,
  ⟨[15,11,6],0x1,0x0,39⟩,
  ⟨[15,11,7],0x1,0x0,40⟩,
  ⟨[15,11,8],0x1,0x0,41⟩,
  ⟨[15,11,9],0x1,0x0,42⟩,
  ⟨[15,11,10],0x1,0x0,43⟩,
  ⟨[15,11,11],0x1,0x0,44⟩,
  ⟨[15,12,5],0x1,0x0,45⟩]

def gateData24 : Array RowGate := #[
  ⟨[15,12,6],0x1,0x0,46⟩,
  ⟨[15,12,7],0x1,0x0,47⟩,
  ⟨[15,12,8],0x1,0x0,48⟩,
  ⟨[15,12,9],0x1,0x0,49⟩,
  ⟨[15,12,10],0x1,0x0,50⟩,
  ⟨[15,12,11],0x1,0x0,51⟩,
  ⟨[15,12,12],0x1,0x0,52⟩,
  ⟨[15,13,5],0x1,0x0,53⟩,
  ⟨[15,13,6],0x1,0x0,54⟩,
  ⟨[15,13,7],0x1,0x0,55⟩,
  ⟨[15,13,8],0x1,0x0,56⟩,
  ⟨[15,13,9],0x1,0x0,57⟩,
  ⟨[15,13,10],0x1,0x0,58⟩,
  ⟨[15,13,11],0x1,0x0,59⟩,
  ⟨[15,13,12],0x1,0x0,60⟩,
  ⟨[15,13,13],0x1,0x0,61⟩]

def gateData25 : Array RowGate := #[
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
  ⟨[15,15,4],0x1,0x0,72⟩,
  ⟨[15,15,5],0x1,0x0,73⟩,
  ⟨[15,15,6],0x1,0x0,74⟩,
  ⟨[15,15,7],0x1,0x0,75⟩,
  ⟨[15,15,8],0x1,0x0,76⟩,
  ⟨[15,15,9],0x1,0x0,77⟩]

def gateData26 : Array RowGate := #[
  ⟨[15,15,10],0x1,0x0,78⟩,
  ⟨[15,15,11],0x1,0x0,79⟩,
  ⟨[15,15,12],0x1,0x0,80⟩,
  ⟨[15,15,13],0x1,0x0,81⟩,
  ⟨[16,8,8],0x1,0x0,30⟩,
  ⟨[16,9,7],0x1,0x0,31⟩,
  ⟨[16,9,8],0x1,0x0,32⟩,
  ⟨[16,9,9],0x1,0x0,33⟩,
  ⟨[16,10,6],0x1,0x0,34⟩,
  ⟨[16,10,7],0x1,0x0,35⟩,
  ⟨[16,10,8],0x1,0x0,36⟩,
  ⟨[16,10,9],0x1,0x0,37⟩,
  ⟨[16,10,10],0x1,0x0,38⟩,
  ⟨[16,11,6],0x1,0x0,39⟩,
  ⟨[16,11,7],0x1,0x0,40⟩,
  ⟨[16,11,8],0x1,0x0,41⟩]

def gateData27 : Array RowGate := #[
  ⟨[16,11,9],0x1,0x0,42⟩,
  ⟨[16,11,10],0x1,0x0,43⟩,
  ⟨[16,11,11],0x1,0x0,44⟩,
  ⟨[16,12,5],0x1,0x0,45⟩,
  ⟨[16,12,6],0x1,0x0,46⟩,
  ⟨[16,12,7],0x1,0x0,47⟩,
  ⟨[16,12,8],0x1,0x0,48⟩,
  ⟨[16,12,9],0x1,0x0,49⟩,
  ⟨[16,12,10],0x1,0x0,50⟩,
  ⟨[16,12,11],0x1,0x0,51⟩,
  ⟨[16,12,12],0x1,0x0,52⟩,
  ⟨[16,13,5],0x1,0x0,53⟩,
  ⟨[16,13,6],0x1,0x0,54⟩,
  ⟨[16,13,7],0x1,0x0,55⟩,
  ⟨[16,13,8],0x1,0x0,56⟩,
  ⟨[16,13,9],0x1,0x0,57⟩]

def gateData28 : Array RowGate := #[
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
  ⟨[16,14,12],0x1,0x0,69⟩,
  ⟨[16,15,4],0x1,0x0,72⟩,
  ⟨[16,15,5],0x1,0x0,73⟩,
  ⟨[16,15,6],0x1,0x0,74⟩,
  ⟨[16,15,7],0x1,0x0,75⟩]

def gateData29 : Array RowGate := #[
  ⟨[16,15,8],0x1,0x0,76⟩,
  ⟨[16,15,9],0x1,0x0,77⟩,
  ⟨[16,15,10],0x1,0x0,78⟩,
  ⟨[16,15,11],0x1,0x0,79⟩,
  ⟨[16,16,4],0x1,0x0,84⟩,
  ⟨[16,16,5],0x1,0x0,85⟩,
  ⟨[16,16,6],0x1,0x0,86⟩,
  ⟨[16,16,7],0x1,0x0,87⟩,
  ⟨[16,16,8],0x1,0x0,88⟩,
  ⟨[16,16,9],0x1,0x0,89⟩,
  ⟨[16,16,10],0x1,0x0,90⟩,
  ⟨[17,8,8],0x1,0x0,30⟩,
  ⟨[17,9,7],0x1,0x0,31⟩,
  ⟨[17,9,8],0x1,0x0,32⟩,
  ⟨[17,9,9],0x1,0x0,33⟩,
  ⟨[17,10,6],0x1,0x0,34⟩]

def gateData30 : Array RowGate := #[
  ⟨[17,10,7],0x1,0x0,35⟩,
  ⟨[17,10,8],0x1,0x0,36⟩,
  ⟨[17,10,9],0x1,0x0,37⟩,
  ⟨[17,10,10],0x1,0x0,38⟩,
  ⟨[17,11,6],0x1,0x0,39⟩,
  ⟨[17,11,7],0x1,0x0,40⟩,
  ⟨[17,11,8],0x1,0x0,41⟩,
  ⟨[17,11,9],0x1,0x0,42⟩,
  ⟨[17,11,10],0x1,0x0,43⟩,
  ⟨[17,11,11],0x1,0x0,44⟩,
  ⟨[17,12,5],0x1,0x0,45⟩,
  ⟨[17,12,6],0x1,0x0,46⟩,
  ⟨[17,12,7],0x1,0x0,47⟩,
  ⟨[17,12,8],0x1,0x0,48⟩,
  ⟨[17,12,9],0x1,0x0,49⟩,
  ⟨[17,12,10],0x1,0x0,50⟩]

def gateData31 : Array RowGate := #[
  ⟨[17,12,11],0x1,0x0,51⟩,
  ⟨[17,12,12],0x1,0x0,52⟩,
  ⟨[17,13,5],0x1,0x0,53⟩,
  ⟨[17,13,6],0x1,0x0,54⟩,
  ⟨[17,13,7],0x1,0x0,55⟩,
  ⟨[17,13,8],0x1,0x0,56⟩,
  ⟨[17,13,9],0x1,0x0,57⟩,
  ⟨[17,13,10],0x1,0x0,58⟩,
  ⟨[17,13,11],0x1,0x0,59⟩,
  ⟨[17,14,5],0x1,0x0,62⟩,
  ⟨[17,14,6],0x1,0x0,63⟩,
  ⟨[17,14,7],0x1,0x0,64⟩,
  ⟨[17,14,8],0x1,0x0,65⟩,
  ⟨[17,14,9],0x1,0x0,66⟩,
  ⟨[17,14,10],0x1,0x0,67⟩,
  ⟨[17,15,4],0x1,0x0,72⟩]

def gateData32 : Array RowGate := #[
  ⟨[17,15,5],0x1,0x0,73⟩,
  ⟨[17,15,6],0x1,0x0,74⟩,
  ⟨[17,15,7],0x1,0x0,75⟩,
  ⟨[17,15,8],0x1,0x0,76⟩,
  ⟨[17,15,9],0x1,0x0,77⟩,
  ⟨[17,16,4],0x1,0x0,84⟩,
  ⟨[17,16,5],0x1,0x0,85⟩,
  ⟨[17,16,6],0x1,0x0,86⟩,
  ⟨[17,16,7],0x1,0x0,87⟩,
  ⟨[17,16,8],0x1,0x0,88⟩,
  ⟨[17,17,4],0x1,0x0,97⟩,
  ⟨[17,17,5],0x1,0x0,98⟩,
  ⟨[17,17,6],0x1,0x0,99⟩,
  ⟨[17,17,7],0x1,0x0,100⟩,
  ⟨[18,8,8],0x1,0x0,30⟩,
  ⟨[18,9,7],0x1,0x0,31⟩]

def gateData33 : Array RowGate := #[
  ⟨[18,9,8],0x1,0x0,32⟩,
  ⟨[18,9,9],0x1,0x0,33⟩,
  ⟨[18,10,6],0x1,0x0,34⟩,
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
  ⟨[18,12,5],0x1,0x0,45⟩,
  ⟨[18,12,6],0x1,0x0,46⟩,
  ⟨[18,12,7],0x1,0x0,47⟩]

def gateData34 : Array RowGate := #[
  ⟨[18,12,8],0x1,0x0,48⟩,
  ⟨[18,12,9],0x1,0x0,49⟩,
  ⟨[18,12,10],0x1,0x0,50⟩,
  ⟨[18,13,5],0x1,0x0,53⟩,
  ⟨[18,13,6],0x1,0x0,54⟩,
  ⟨[18,13,7],0x1,0x0,55⟩,
  ⟨[18,13,8],0x1,0x0,56⟩,
  ⟨[18,13,9],0x1,0x0,57⟩,
  ⟨[18,14,5],0x1,0x0,62⟩,
  ⟨[18,14,6],0x1,0x0,63⟩,
  ⟨[18,14,7],0x1,0x0,64⟩,
  ⟨[18,14,8],0x1,0x0,65⟩,
  ⟨[18,15,4],0x1,0x0,72⟩,
  ⟨[18,15,5],0x1,0x0,73⟩,
  ⟨[18,15,6],0x1,0x0,74⟩,
  ⟨[18,15,7],0x1,0x0,75⟩]

def gateData35 : Array RowGate := #[
  ⟨[18,16,4],0x1,0x0,84⟩,
  ⟨[18,16,5],0x1,0x0,85⟩,
  ⟨[18,16,6],0x1,0x0,86⟩,
  ⟨[18,17,4],0x1,0x0,97⟩,
  ⟨[18,17,5],0x1,0x0,98⟩,
  ⟨[18,18,4],0x1,0x0,111⟩,
  ⟨[19,8,8],0x1,0x0,30⟩,
  ⟨[19,9,7],0x1,0x0,31⟩,
  ⟨[19,9,8],0x1,0x0,32⟩,
  ⟨[19,9,9],0x1,0x0,33⟩,
  ⟨[19,10,6],0x1,0x0,34⟩,
  ⟨[19,10,7],0x1,0x0,35⟩,
  ⟨[19,10,8],0x1,0x0,36⟩,
  ⟨[19,10,9],0x1,0x0,37⟩,
  ⟨[19,10,10],0x1,0x0,38⟩,
  ⟨[19,11,6],0x1,0x0,39⟩]

def gateData36 : Array RowGate := #[
  ⟨[19,11,7],0x1,0x0,40⟩,
  ⟨[19,11,8],0x1,0x0,41⟩,
  ⟨[19,11,9],0x1,0x0,42⟩,
  ⟨[19,12,5],0x1,0x0,45⟩,
  ⟨[19,12,6],0x1,0x0,46⟩,
  ⟨[19,12,7],0x1,0x0,47⟩,
  ⟨[19,12,8],0x1,0x0,48⟩,
  ⟨[19,13,5],0x1,0x0,53⟩,
  ⟨[19,13,6],0x1,0x0,54⟩,
  ⟨[19,13,7],0x1,0x0,55⟩,
  ⟨[19,14,5],0x1,0x0,62⟩,
  ⟨[19,14,6],0x1,0x0,63⟩,
  ⟨[19,15,4],0x1,0x0,72⟩,
  ⟨[19,15,5],0x1,0x0,73⟩,
  ⟨[19,16,4],0x1,0x0,84⟩,
  ⟨[20,8,8],0x1,0x0,30⟩]

def gateData37 : Array RowGate := #[
  ⟨[20,9,7],0x1,0x0,31⟩,
  ⟨[20,9,8],0x1,0x0,32⟩,
  ⟨[20,9,9],0x1,0x0,33⟩,
  ⟨[20,10,6],0x1,0x0,34⟩,
  ⟨[20,10,7],0x1,0x0,35⟩,
  ⟨[20,10,8],0x1,0x0,36⟩,
  ⟨[20,11,6],0x1,0x0,39⟩,
  ⟨[20,11,7],0x1,0x0,40⟩,
  ⟨[20,12,5],0x1,0x0,45⟩,
  ⟨[20,12,6],0x1,0x0,46⟩,
  ⟨[20,13,5],0x1,0x0,53⟩,
  ⟨[20,19,19],0x1,0x0,141⟩,
  ⟨[20,20,18],0x1,0x0,157⟩,
  ⟨[21,8,8],0x1,0x0,30⟩,
  ⟨[21,9,7],0x1,0x0,31⟩,
  ⟨[21,10,6],0x1,0x0,34⟩]

def gateData38 : Array RowGate := #[
  ⟨[21,19,18],0x1,0x0,140⟩,
  ⟨[21,20,17],0x1,0x0,156⟩,
  ⟨[21,21,16],0x1,0x0,171⟩,
  ⟨[22,18,18],0x1,0x0,125⟩,
  ⟨[22,19,17],0x1,0x0,139⟩,
  ⟨[22,20,16],0x1,0x0,155⟩,
  ⟨[22,21,15],0x1,0x0,170⟩,
  ⟨[22,22,14],0x1,0x0,183⟩,
  ⟨[23,18,17],0x1,0x0,124⟩,
  ⟨[23,19,16],0x1,0x0,138⟩,
  ⟨[23,20,15],0x1,0x0,154⟩,
  ⟨[23,21,14],0x1,0x0,169⟩,
  ⟨[23,22,13],0x1,0x0,182⟩,
  ⟨[23,23,12],0x1,0x0,193⟩,
  ⟨[24,17,17],0x1,0x0,110⟩,
  ⟨[24,18,16],0x1,0x0,123⟩]

def gateData39 : Array RowGate := #[
  ⟨[24,19,15],0x1,0x0,137⟩,
  ⟨[24,20,14],0x1,0x0,153⟩,
  ⟨[24,21,13],0x1,0x0,168⟩,
  ⟨[24,22,12],0x1,0x0,181⟩,
  ⟨[24,23,11],0x1,0x0,192⟩,
  ⟨[24,24,10],0x1,0x0,201⟩,
  ⟨[25,17,16],0x1,0x0,109⟩,
  ⟨[25,18,15],0x1,0x0,122⟩,
  ⟨[25,19,14],0x1,0x0,136⟩,
  ⟨[25,20,13],0x1,0x0,152⟩,
  ⟨[25,21,12],0x1,0x0,167⟩,
  ⟨[25,22,11],0x1,0x0,180⟩,
  ⟨[25,23,10],0x1,0x0,191⟩,
  ⟨[25,24,9],0x1,0x0,200⟩,
  ⟨[25,25,8],0x1,0x0,207⟩,
  ⟨[26,16,16],0x1,0x0,96⟩]

def gateData40 : Array RowGate := #[
  ⟨[26,17,15],0x1,0x0,108⟩,
  ⟨[26,18,14],0x1,0x0,121⟩,
  ⟨[26,19,13],0x1,0x0,135⟩,
  ⟨[26,20,12],0x1,0x0,151⟩,
  ⟨[26,21,11],0x1,0x0,166⟩,
  ⟨[26,22,10],0x1,0x0,179⟩,
  ⟨[26,23,9],0x1,0x0,190⟩,
  ⟨[26,24,8],0x1,0x0,199⟩,
  ⟨[26,25,7],0x1,0x0,206⟩,
  ⟨[26,26,6],0x1,0x0,211⟩,
  ⟨[27,16,15],0x1,0x0,95⟩,
  ⟨[27,17,14],0x1,0x0,107⟩,
  ⟨[27,18,13],0x1,0x0,120⟩,
  ⟨[27,19,12],0x1,0x0,134⟩,
  ⟨[27,20,11],0x1,0x0,150⟩,
  ⟨[27,21,10],0x1,0x0,165⟩]

def gateData41 : Array RowGate := #[
  ⟨[27,22,9],0x1,0x0,178⟩,
  ⟨[27,23,8],0x1,0x0,189⟩,
  ⟨[27,24,7],0x1,0x0,198⟩,
  ⟨[27,25,6],0x1,0x0,205⟩,
  ⟨[27,26,5],0x1,0x0,210⟩,
  ⟨[27,27,4],0x1,0x0,213⟩,
  ⟨[28,15,15],0x1,0x0,83⟩,
  ⟨[28,16,14],0x1,0x0,94⟩,
  ⟨[28,17,13],0x1,0x0,106⟩,
  ⟨[28,18,12],0x1,0x0,119⟩,
  ⟨[28,19,11],0x1,0x0,133⟩,
  ⟨[28,20,10],0x1,0x0,149⟩,
  ⟨[28,21,9],0x1,0x0,164⟩,
  ⟨[28,22,8],0x1,0x0,177⟩,
  ⟨[28,23,7],0x1,0x0,188⟩,
  ⟨[28,24,6],0x1,0x0,197⟩]

def gateData42 : Array RowGate := #[
  ⟨[28,25,5],0x1,0x0,204⟩,
  ⟨[28,26,4],0x1,0x0,209⟩,
  ⟨[28,27,3],0x1,0x0,212⟩,
  ⟨[29,15,14],0x1,0x0,82⟩,
  ⟨[29,16,13],0x1,0x0,93⟩,
  ⟨[29,17,12],0x1,0x0,105⟩,
  ⟨[29,18,11],0x1,0x0,118⟩,
  ⟨[29,19,10],0x1,0x0,132⟩,
  ⟨[29,20,9],0x1,0x0,148⟩,
  ⟨[29,21,8],0x1,0x0,163⟩,
  ⟨[29,22,7],0x1,0x0,176⟩,
  ⟨[29,23,6],0x1,0x0,187⟩,
  ⟨[29,24,5],0x1,0x0,196⟩,
  ⟨[29,25,4],0x1,0x0,203⟩,
  ⟨[29,26,3],0x1,0x0,208⟩,
  ⟨[30,14,14],0x1,0x0,71⟩]

def gateData43 : Array RowGate := #[
  ⟨[30,15,13],0x1,0x0,81⟩,
  ⟨[30,16,12],0x1,0x0,92⟩,
  ⟨[30,17,11],0x1,0x0,104⟩,
  ⟨[30,18,10],0x1,0x0,117⟩,
  ⟨[30,19,9],0x1,0x0,131⟩,
  ⟨[30,20,8],0x1,0x0,147⟩,
  ⟨[30,21,7],0x1,0x0,162⟩,
  ⟨[30,22,6],0x1,0x0,175⟩,
  ⟨[30,23,5],0x1,0x0,186⟩,
  ⟨[30,24,4],0x1,0x0,195⟩,
  ⟨[30,25,3],0x1,0x0,202⟩,
  ⟨[31,14,13],0x1,0x0,70⟩,
  ⟨[31,15,12],0x1,0x0,80⟩,
  ⟨[31,16,11],0x1,0x0,91⟩,
  ⟨[31,17,10],0x1,0x0,103⟩,
  ⟨[31,18,9],0x1,0x0,116⟩]

def gateData44 : Array RowGate := #[
  ⟨[31,19,8],0x1,0x0,130⟩,
  ⟨[31,20,7],0x1,0x0,146⟩,
  ⟨[31,21,6],0x1,0x0,161⟩,
  ⟨[31,22,5],0x1,0x0,174⟩,
  ⟨[31,23,4],0x1,0x0,185⟩,
  ⟨[31,24,3],0x1,0x0,194⟩,
  ⟨[32,13,13],0x1,0x0,61⟩,
  ⟨[32,14,12],0x1,0x0,69⟩,
  ⟨[32,15,11],0x1,0x0,79⟩,
  ⟨[32,16,10],0x1,0x0,90⟩,
  ⟨[32,17,9],0x1,0x0,102⟩,
  ⟨[32,18,8],0x1,0x0,115⟩,
  ⟨[32,19,7],0x1,0x0,129⟩,
  ⟨[32,20,6],0x1,0x0,145⟩,
  ⟨[32,21,5],0x1,0x0,160⟩,
  ⟨[32,22,4],0x1,0x0,173⟩]

def gateData45 : Array RowGate := #[
  ⟨[32,23,3],0x1,0x0,184⟩,
  ⟨[33,13,12],0x1,0x0,60⟩,
  ⟨[33,14,11],0x1,0x0,68⟩,
  ⟨[33,15,10],0x1,0x0,78⟩,
  ⟨[33,16,9],0x1,0x0,89⟩,
  ⟨[33,17,8],0x1,0x0,101⟩,
  ⟨[33,18,7],0x1,0x0,114⟩,
  ⟨[33,19,6],0x1,0x0,128⟩,
  ⟨[33,20,5],0x1,0x0,144⟩,
  ⟨[33,21,4],0x1,0x0,159⟩,
  ⟨[33,22,3],0x1,0x0,172⟩,
  ⟨[34,12,12],0x1,0x0,52⟩,
  ⟨[34,13,11],0x1,0x0,59⟩,
  ⟨[34,14,10],0x1,0x0,67⟩,
  ⟨[34,15,9],0x1,0x0,77⟩,
  ⟨[34,16,8],0x1,0x0,88⟩]

def gateData46 : Array RowGate := #[
  ⟨[34,17,7],0x1,0x0,100⟩,
  ⟨[34,18,6],0x1,0x0,113⟩,
  ⟨[34,19,5],0x1,0x0,127⟩,
  ⟨[34,20,4],0x1,0x0,143⟩,
  ⟨[34,21,3],0x1,0x0,158⟩,
  ⟨[35,12,11],0x1,0x0,51⟩,
  ⟨[35,13,10],0x1,0x0,58⟩,
  ⟨[35,14,9],0x1,0x0,66⟩,
  ⟨[35,15,8],0x1,0x0,76⟩,
  ⟨[35,16,7],0x1,0x0,87⟩,
  ⟨[35,17,6],0x1,0x0,99⟩,
  ⟨[35,18,5],0x1,0x0,112⟩,
  ⟨[35,19,4],0x1,0x0,126⟩,
  ⟨[35,20,3],0x1,0x0,142⟩,
  ⟨[36,11,11],0x1,0x0,44⟩,
  ⟨[36,12,10],0x1,0x0,50⟩]

def gateData47 : Array RowGate := #[
  ⟨[36,13,9],0x1,0x0,57⟩,
  ⟨[36,14,8],0x1,0x0,65⟩,
  ⟨[36,15,7],0x1,0x0,75⟩,
  ⟨[36,16,6],0x1,0x0,86⟩,
  ⟨[36,17,5],0x1,0x0,98⟩,
  ⟨[36,18,4],0x1,0x0,111⟩,
  ⟨[37,11,10],0x1,0x0,43⟩,
  ⟨[37,12,9],0x1,0x0,49⟩,
  ⟨[37,13,8],0x1,0x0,56⟩,
  ⟨[37,14,7],0x1,0x0,64⟩,
  ⟨[37,15,6],0x1,0x0,74⟩,
  ⟨[37,16,5],0x1,0x0,85⟩,
  ⟨[37,17,4],0x1,0x0,97⟩,
  ⟨[38,10,10],0x1,0x0,38⟩,
  ⟨[38,11,9],0x1,0x0,42⟩,
  ⟨[38,12,8],0x1,0x0,48⟩]

def gateData48 : Array RowGate := #[
  ⟨[38,13,7],0x1,0x0,55⟩,
  ⟨[38,14,6],0x1,0x0,63⟩,
  ⟨[38,15,5],0x1,0x0,73⟩,
  ⟨[38,16,4],0x1,0x0,84⟩,
  ⟨[39,10,9],0x1,0x0,37⟩,
  ⟨[39,11,8],0x1,0x0,41⟩,
  ⟨[39,12,7],0x1,0x0,47⟩,
  ⟨[39,13,6],0x1,0x0,54⟩,
  ⟨[39,14,5],0x1,0x0,62⟩,
  ⟨[39,15,4],0x1,0x0,72⟩,
  ⟨[40,9,9],0x1,0x0,33⟩,
  ⟨[40,10,8],0x1,0x0,36⟩,
  ⟨[40,11,7],0x1,0x0,40⟩,
  ⟨[40,12,6],0x1,0x0,46⟩,
  ⟨[40,13,5],0x1,0x0,53⟩,
  ⟨[41,9,8],0x1,0x0,32⟩]

def gateData49 : Array RowGate := #[
  ⟨[41,10,7],0x1,0x0,35⟩,
  ⟨[41,11,6],0x1,0x0,39⟩,
  ⟨[41,12,5],0x1,0x0,45⟩,
  ⟨[42,8,8],0x1,0x0,30⟩,
  ⟨[42,9,7],0x1,0x0,31⟩,
  ⟨[42,10,6],0x1,0x0,34⟩,
  ⟨[8,8,8,8],0x44,0x40000000000000000000000000000000000000000000000000000000013015200,242⟩,
  ⟨[9,8,8,8],0x3,0x15300,242⟩,
  ⟨[9,9,8,8],0x3,0x130100,243⟩,
  ⟨[9,9,9,7],0x3,0x130100,244⟩,
  ⟨[9,9,9,8],0x3,0x130100,245⟩,
  ⟨[9,9,9,9],0x3,0x10100,246⟩,
  ⟨[10,8,8,8],0x3,0x15400,242⟩,
  ⟨[10,9,8,8],0x3,0x130100,243⟩,
  ⟨[10,9,9,7],0x3,0x130100,244⟩,
  ⟨[10,9,9,8],0x3,0x130100,245⟩]

def gateData50 : Array RowGate := #[
  ⟨[10,9,9,9],0x2,0x100,246⟩,
  ⟨[10,10,8,8],0x3,0x130100,247⟩,
  ⟨[10,10,9,7],0x3,0x130100,248⟩,
  ⟨[10,10,9,8],0x2,0x100,249⟩,
  ⟨[10,10,9,9],0x2,0xa00,250⟩,
  ⟨[10,10,10,6],0x3,0x130100,251⟩,
  ⟨[10,10,10,7],0x2,0xa00,252⟩,
  ⟨[10,10,10,8],0x2,0xa00,253⟩,
  ⟨[10,10,10,9],0x1,0x0,254⟩,
  ⟨[10,10,10,10],0x1,0x0,255⟩,
  ⟨[11,8,8,8],0x3,0x15500,242⟩,
  ⟨[11,9,8,8],0x3,0x10100,243⟩,
  ⟨[11,9,9,7],0x3,0x10100,244⟩,
  ⟨[11,9,9,8],0x1,0x0,245⟩,
  ⟨[11,9,9,9],0x1,0x0,246⟩,
  ⟨[11,10,8,8],0x1,0x0,247⟩]

def gateData51 : Array RowGate := #[
  ⟨[11,10,9,7],0x1,0x0,248⟩,
  ⟨[11,10,9,8],0x1,0x0,249⟩,
  ⟨[11,10,9,9],0x1,0x0,250⟩,
  ⟨[11,10,10,6],0x1,0x0,251⟩,
  ⟨[11,10,10,7],0x1,0x0,252⟩,
  ⟨[11,10,10,8],0x1,0x0,253⟩,
  ⟨[11,10,10,9],0x1,0x0,254⟩,
  ⟨[11,10,10,10],0x1,0x0,255⟩,
  ⟨[11,11,8,8],0x1,0x0,256⟩,
  ⟨[11,11,9,7],0x1,0x0,257⟩,
  ⟨[11,11,9,8],0x1,0x0,258⟩,
  ⟨[11,11,9,9],0x1,0x0,259⟩,
  ⟨[11,11,10,6],0x1,0x0,260⟩,
  ⟨[11,11,10,7],0x1,0x0,261⟩,
  ⟨[11,11,10,8],0x1,0x0,262⟩,
  ⟨[11,11,10,9],0x1,0x0,263⟩]

def gateData52 : Array RowGate := #[
  ⟨[11,11,10,10],0x1,0x0,264⟩,
  ⟨[11,11,11,6],0x1,0x0,265⟩,
  ⟨[11,11,11,7],0x1,0x0,266⟩,
  ⟨[11,11,11,8],0x1,0x0,267⟩,
  ⟨[11,11,11,9],0x1,0x0,268⟩,
  ⟨[11,11,11,10],0x1,0x0,269⟩,
  ⟨[11,11,11,11],0x1,0x0,270⟩,
  ⟨[12,8,8,8],0x1,0x0,242⟩,
  ⟨[12,9,8,8],0x1,0x0,243⟩,
  ⟨[12,9,9,7],0x1,0x0,244⟩,
  ⟨[12,9,9,8],0x1,0x0,245⟩,
  ⟨[12,9,9,9],0x1,0x0,246⟩,
  ⟨[12,10,8,8],0x1,0x0,247⟩,
  ⟨[12,10,9,7],0x1,0x0,248⟩,
  ⟨[12,10,9,8],0x1,0x0,249⟩,
  ⟨[12,10,9,9],0x1,0x0,250⟩]

def gateData53 : Array RowGate := #[
  ⟨[12,10,10,6],0x1,0x0,251⟩,
  ⟨[12,10,10,7],0x1,0x0,252⟩,
  ⟨[12,10,10,8],0x1,0x0,253⟩,
  ⟨[12,10,10,9],0x1,0x0,254⟩,
  ⟨[12,10,10,10],0x1,0x0,255⟩,
  ⟨[12,11,8,8],0x1,0x0,256⟩,
  ⟨[12,11,9,7],0x1,0x0,257⟩,
  ⟨[12,11,9,8],0x1,0x0,258⟩,
  ⟨[12,11,9,9],0x1,0x0,259⟩,
  ⟨[12,11,10,6],0x1,0x0,260⟩,
  ⟨[12,11,10,7],0x1,0x0,261⟩,
  ⟨[12,11,10,8],0x1,0x0,262⟩,
  ⟨[12,11,10,9],0x1,0x0,263⟩,
  ⟨[12,11,10,10],0x1,0x0,264⟩,
  ⟨[12,11,11,6],0x1,0x0,265⟩,
  ⟨[12,11,11,7],0x1,0x0,266⟩]

def gateData54 : Array RowGate := #[
  ⟨[12,11,11,8],0x1,0x0,267⟩,
  ⟨[12,11,11,9],0x1,0x0,268⟩,
  ⟨[12,11,11,10],0x1,0x0,269⟩,
  ⟨[12,11,11,11],0x1,0x0,270⟩,
  ⟨[12,12,8,8],0x1,0x0,271⟩,
  ⟨[12,12,9,7],0x1,0x0,272⟩,
  ⟨[12,12,9,8],0x1,0x0,273⟩,
  ⟨[12,12,9,9],0x1,0x0,274⟩,
  ⟨[12,12,10,6],0x1,0x0,275⟩,
  ⟨[12,12,10,7],0x1,0x0,276⟩,
  ⟨[12,12,10,8],0x1,0x0,277⟩,
  ⟨[12,12,10,9],0x1,0x0,278⟩,
  ⟨[12,12,10,10],0x1,0x0,279⟩,
  ⟨[12,12,11,6],0x1,0x0,280⟩,
  ⟨[12,12,11,7],0x1,0x0,281⟩,
  ⟨[12,12,11,8],0x1,0x0,282⟩]

def gateData55 : Array RowGate := #[
  ⟨[12,12,11,9],0x1,0x0,283⟩,
  ⟨[12,12,11,10],0x1,0x0,284⟩,
  ⟨[12,12,11,11],0x1,0x0,285⟩,
  ⟨[12,12,12,5],0x1,0x0,286⟩,
  ⟨[12,12,12,6],0x1,0x0,287⟩,
  ⟨[12,12,12,7],0x1,0x0,288⟩,
  ⟨[12,12,12,8],0x1,0x0,289⟩,
  ⟨[12,12,12,9],0x1,0x0,290⟩,
  ⟨[12,12,12,10],0x1,0x0,291⟩,
  ⟨[13,8,8,8],0x1,0x0,242⟩,
  ⟨[13,9,8,8],0x1,0x0,243⟩,
  ⟨[13,9,9,7],0x1,0x0,244⟩,
  ⟨[13,9,9,8],0x1,0x0,245⟩,
  ⟨[13,9,9,9],0x1,0x0,246⟩,
  ⟨[13,10,8,8],0x1,0x0,247⟩,
  ⟨[13,10,9,7],0x1,0x0,248⟩]

def gateData56 : Array RowGate := #[
  ⟨[13,10,9,8],0x1,0x0,249⟩,
  ⟨[13,10,9,9],0x1,0x0,250⟩,
  ⟨[13,10,10,6],0x1,0x0,251⟩,
  ⟨[13,10,10,7],0x1,0x0,252⟩,
  ⟨[13,10,10,8],0x1,0x0,253⟩,
  ⟨[13,10,10,9],0x1,0x0,254⟩,
  ⟨[13,10,10,10],0x1,0x0,255⟩,
  ⟨[13,11,8,8],0x1,0x0,256⟩,
  ⟨[13,11,9,7],0x1,0x0,257⟩,
  ⟨[13,11,9,8],0x1,0x0,258⟩,
  ⟨[13,11,9,9],0x1,0x0,259⟩,
  ⟨[13,11,10,6],0x1,0x0,260⟩,
  ⟨[13,11,10,7],0x1,0x0,261⟩,
  ⟨[13,11,10,8],0x1,0x0,262⟩,
  ⟨[13,11,10,9],0x1,0x0,263⟩,
  ⟨[13,11,10,10],0x1,0x0,264⟩]

def gateData57 : Array RowGate := #[
  ⟨[13,11,11,6],0x1,0x0,265⟩,
  ⟨[13,11,11,7],0x1,0x0,266⟩,
  ⟨[13,11,11,8],0x1,0x0,267⟩,
  ⟨[13,11,11,9],0x1,0x0,268⟩,
  ⟨[13,11,11,10],0x1,0x0,269⟩,
  ⟨[13,12,8,8],0x1,0x0,271⟩,
  ⟨[13,12,9,7],0x1,0x0,272⟩,
  ⟨[13,12,9,8],0x1,0x0,273⟩,
  ⟨[13,12,9,9],0x1,0x0,274⟩,
  ⟨[13,12,10,6],0x1,0x0,275⟩,
  ⟨[13,12,10,7],0x1,0x0,276⟩,
  ⟨[13,12,10,8],0x1,0x0,277⟩,
  ⟨[13,12,10,9],0x1,0x0,278⟩,
  ⟨[13,12,10,10],0x1,0x0,279⟩,
  ⟨[13,12,11,6],0x1,0x0,280⟩,
  ⟨[13,12,11,7],0x1,0x0,281⟩]

def gateData58 : Array RowGate := #[
  ⟨[13,12,11,8],0x1,0x0,282⟩,
  ⟨[13,12,11,9],0x1,0x0,283⟩,
  ⟨[13,12,12,5],0x1,0x0,286⟩,
  ⟨[13,12,12,6],0x1,0x0,287⟩,
  ⟨[13,12,12,7],0x1,0x0,288⟩,
  ⟨[13,12,12,8],0x1,0x0,289⟩,
  ⟨[13,13,8,8],0x1,0x0,294⟩,
  ⟨[13,13,9,7],0x1,0x0,295⟩,
  ⟨[13,13,9,8],0x1,0x0,296⟩,
  ⟨[13,13,9,9],0x1,0x0,297⟩,
  ⟨[13,13,10,6],0x1,0x0,298⟩,
  ⟨[13,13,10,7],0x1,0x0,299⟩,
  ⟨[13,13,10,8],0x1,0x0,300⟩,
  ⟨[13,13,10,9],0x1,0x0,301⟩,
  ⟨[13,13,11,6],0x1,0x0,303⟩,
  ⟨[13,13,11,7],0x1,0x0,304⟩]

def gateData59 : Array RowGate := #[
  ⟨[13,13,11,8],0x1,0x0,305⟩,
  ⟨[13,13,12,5],0x1,0x0,309⟩,
  ⟨[13,13,12,6],0x1,0x0,310⟩,
  ⟨[13,13,12,7],0x1,0x0,311⟩,
  ⟨[13,13,13,5],0x1,0x0,317⟩,
  ⟨[13,13,13,6],0x1,0x0,318⟩,
  ⟨[14,8,8,8],0x1,0x0,242⟩,
  ⟨[14,9,8,8],0x1,0x0,243⟩,
  ⟨[14,9,9,7],0x1,0x0,244⟩,
  ⟨[14,9,9,8],0x1,0x0,245⟩,
  ⟨[14,9,9,9],0x1,0x0,246⟩,
  ⟨[14,10,8,8],0x1,0x0,247⟩,
  ⟨[14,10,9,7],0x1,0x0,248⟩,
  ⟨[14,10,9,8],0x1,0x0,249⟩,
  ⟨[14,10,9,9],0x1,0x0,250⟩,
  ⟨[14,10,10,6],0x1,0x0,251⟩]

def gateData60 : Array RowGate := #[
  ⟨[14,10,10,7],0x1,0x0,252⟩,
  ⟨[14,10,10,8],0x1,0x0,253⟩,
  ⟨[14,10,10,9],0x1,0x0,254⟩,
  ⟨[14,10,10,10],0x1,0x0,255⟩,
  ⟨[14,11,8,8],0x1,0x0,256⟩,
  ⟨[14,11,9,7],0x1,0x0,257⟩,
  ⟨[14,11,9,8],0x1,0x0,258⟩,
  ⟨[14,11,9,9],0x1,0x0,259⟩,
  ⟨[14,11,10,6],0x1,0x0,260⟩,
  ⟨[14,11,10,7],0x1,0x0,261⟩,
  ⟨[14,11,10,8],0x1,0x0,262⟩,
  ⟨[14,11,10,9],0x1,0x0,263⟩,
  ⟨[14,11,11,6],0x1,0x0,265⟩,
  ⟨[14,11,11,7],0x1,0x0,266⟩,
  ⟨[14,11,11,8],0x1,0x0,267⟩,
  ⟨[14,12,8,8],0x1,0x0,271⟩]

def gateData61 : Array RowGate := #[
  ⟨[14,12,9,7],0x1,0x0,272⟩,
  ⟨[14,12,9,8],0x1,0x0,273⟩,
  ⟨[14,12,9,9],0x1,0x0,274⟩,
  ⟨[14,12,10,6],0x1,0x0,275⟩,
  ⟨[14,12,10,7],0x1,0x0,276⟩,
  ⟨[14,12,10,8],0x1,0x0,277⟩,
  ⟨[14,12,11,6],0x1,0x0,280⟩,
  ⟨[14,12,11,7],0x1,0x0,281⟩,
  ⟨[14,12,12,5],0x1,0x0,286⟩,
  ⟨[14,12,12,6],0x1,0x0,287⟩,
  ⟨[14,13,8,8],0x1,0x0,294⟩,
  ⟨[14,13,9,7],0x1,0x0,295⟩,
  ⟨[14,13,9,8],0x1,0x0,296⟩,
  ⟨[14,13,10,6],0x1,0x0,298⟩,
  ⟨[14,13,10,7],0x1,0x0,299⟩,
  ⟨[14,13,11,6],0x1,0x0,303⟩]

def gateData62 : Array RowGate := #[
  ⟨[14,13,12,5],0x1,0x0,309⟩,
  ⟨[14,14,8,8],0x1,0x0,326⟩,
  ⟨[14,14,9,7],0x1,0x0,327⟩,
  ⟨[14,14,10,6],0x1,0x0,330⟩,
  ⟨[15,8,8,8],0x1,0x0,242⟩,
  ⟨[15,9,8,8],0x1,0x0,243⟩,
  ⟨[15,9,9,7],0x1,0x0,244⟩,
  ⟨[15,9,9,8],0x1,0x0,245⟩,
  ⟨[15,9,9,9],0x1,0x0,246⟩,
  ⟨[15,10,8,8],0x1,0x0,247⟩,
  ⟨[15,10,9,7],0x1,0x0,248⟩,
  ⟨[15,10,9,8],0x1,0x0,249⟩,
  ⟨[15,10,9,9],0x1,0x0,250⟩,
  ⟨[15,10,10,6],0x1,0x0,251⟩,
  ⟨[15,10,10,7],0x1,0x0,252⟩,
  ⟨[15,10,10,8],0x1,0x0,253⟩]

def gateData63 : Array RowGate := #[
  ⟨[15,11,8,8],0x1,0x0,256⟩,
  ⟨[15,11,9,7],0x1,0x0,257⟩,
  ⟨[15,11,9,8],0x1,0x0,258⟩,
  ⟨[15,11,10,6],0x1,0x0,260⟩,
  ⟨[15,11,10,7],0x1,0x0,261⟩,
  ⟨[15,11,11,6],0x1,0x0,265⟩,
  ⟨[15,12,8,8],0x1,0x0,271⟩,
  ⟨[15,12,9,7],0x1,0x0,272⟩,
  ⟨[15,12,10,6],0x1,0x0,275⟩,
  ⟨[15,15,14,14],0x1,0x0,409⟩,
  ⟨[15,15,15,13],0x1,0x0,419⟩,
  ⟨[16,8,8,8],0x1,0x0,242⟩,
  ⟨[16,9,8,8],0x1,0x0,243⟩,
  ⟨[16,9,9,7],0x1,0x0,244⟩,
  ⟨[16,9,9,8],0x1,0x0,245⟩,
  ⟨[16,10,8,8],0x1,0x0,247⟩]

def gateData64 : Array RowGate := #[
  ⟨[16,10,9,7],0x1,0x0,248⟩,
  ⟨[16,10,10,6],0x1,0x0,251⟩,
  ⟨[16,14,14,14],0x1,0x0,367⟩,
  ⟨[16,15,14,13],0x1,0x0,408⟩,
  ⟨[16,15,15,12],0x1,0x0,418⟩,
  ⟨[16,16,13,13],0x1,0x0,451⟩,
  ⟨[16,16,14,12],0x1,0x0,459⟩,
  ⟨[16,16,15,11],0x1,0x0,467⟩,
  ⟨[16,16,16,10],0x1,0x0,474⟩,
  ⟨[17,8,8,8],0x1,0x0,242⟩,
  ⟨[17,14,14,13],0x1,0x0,366⟩,
  ⟨[17,15,13,13],0x1,0x0,399⟩,
  ⟨[17,15,14,12],0x1,0x0,407⟩,
  ⟨[17,15,15,11],0x1,0x0,417⟩,
  ⟨[17,16,13,12],0x1,0x0,450⟩,
  ⟨[17,16,14,11],0x1,0x0,458⟩]

def gateData65 : Array RowGate := #[
  ⟨[17,16,15,10],0x1,0x0,466⟩,
  ⟨[17,16,16,9],0x1,0x0,473⟩,
  ⟨[17,17,12,12],0x1,0x0,497⟩,
  ⟨[17,17,13,11],0x1,0x0,504⟩,
  ⟨[17,17,14,10],0x1,0x0,510⟩,
  ⟨[17,17,15,9],0x1,0x0,516⟩,
  ⟨[17,17,16,8],0x1,0x0,521⟩,
  ⟨[17,17,17,7],0x1,0x0,525⟩,
  ⟨[18,14,13,13],0x1,0x0,357⟩,
  ⟨[18,14,14,12],0x1,0x0,365⟩,
  ⟨[18,15,13,12],0x1,0x0,398⟩,
  ⟨[18,15,14,11],0x1,0x0,406⟩,
  ⟨[18,15,15,10],0x1,0x0,416⟩,
  ⟨[18,16,12,12],0x1,0x0,442⟩,
  ⟨[18,16,13,11],0x1,0x0,449⟩,
  ⟨[18,16,14,10],0x1,0x0,457⟩]

def gateData66 : Array RowGate := #[
  ⟨[18,16,15,9],0x1,0x0,465⟩,
  ⟨[18,16,16,8],0x1,0x0,472⟩,
  ⟨[18,17,12,11],0x1,0x0,496⟩,
  ⟨[18,17,13,10],0x1,0x0,503⟩,
  ⟨[18,17,14,9],0x1,0x0,509⟩,
  ⟨[18,17,15,8],0x1,0x0,515⟩,
  ⟨[18,17,16,7],0x1,0x0,520⟩,
  ⟨[18,17,17,6],0x1,0x0,524⟩,
  ⟨[18,18,11,11],0x1,0x0,540⟩,
  ⟨[18,18,12,10],0x1,0x0,546⟩,
  ⟨[18,18,13,9],0x1,0x0,551⟩,
  ⟨[18,18,14,8],0x1,0x0,555⟩,
  ⟨[18,18,15,7],0x1,0x0,559⟩,
  ⟨[18,18,16,6],0x1,0x0,562⟩,
  ⟨[18,18,17,5],0x1,0x0,564⟩,
  ⟨[18,18,18,4],0x1,0x0,565⟩]

def gateData67 : Array RowGate := #[
  ⟨[19,13,13,13],0x1,0x0,325⟩,
  ⟨[19,14,13,12],0x1,0x0,356⟩,
  ⟨[19,14,14,11],0x1,0x0,364⟩,
  ⟨[19,15,12,12],0x1,0x0,390⟩,
  ⟨[19,15,13,11],0x1,0x0,397⟩,
  ⟨[19,15,14,10],0x1,0x0,405⟩,
  ⟨[19,15,15,9],0x1,0x0,415⟩,
  ⟨[19,16,12,11],0x1,0x0,441⟩,
  ⟨[19,16,13,10],0x1,0x0,448⟩,
  ⟨[19,16,14,9],0x1,0x0,456⟩,
  ⟨[19,16,15,8],0x1,0x0,464⟩,
  ⟨[19,16,16,7],0x1,0x0,471⟩,
  ⟨[19,17,11,11],0x1,0x0,489⟩,
  ⟨[19,17,12,10],0x1,0x0,495⟩,
  ⟨[19,17,13,9],0x1,0x0,502⟩,
  ⟨[19,17,14,8],0x1,0x0,508⟩]

def gateData68 : Array RowGate := #[
  ⟨[19,17,15,7],0x1,0x0,514⟩,
  ⟨[19,17,16,6],0x1,0x0,519⟩,
  ⟨[19,17,17,5],0x1,0x0,523⟩,
  ⟨[19,18,11,10],0x1,0x0,539⟩,
  ⟨[19,18,12,9],0x1,0x0,545⟩,
  ⟨[19,18,13,8],0x1,0x0,550⟩,
  ⟨[19,18,14,7],0x1,0x0,554⟩,
  ⟨[19,18,15,6],0x1,0x0,558⟩,
  ⟨[19,18,16,5],0x1,0x0,561⟩,
  ⟨[19,18,17,4],0x1,0x0,563⟩,
  ⟨[19,19,10,10],0x1,0x0,574⟩,
  ⟨[19,19,11,9],0x1,0x0,578⟩,
  ⟨[19,19,12,8],0x1,0x0,582⟩,
  ⟨[19,19,13,7],0x1,0x0,585⟩,
  ⟨[19,19,14,6],0x1,0x0,587⟩,
  ⟨[19,19,15,5],0x1,0x0,589⟩]

def gateData69 : Array RowGate := #[
  ⟨[19,19,16,4],0x1,0x0,590⟩,
  ⟨[20,13,13,12],0x1,0x0,324⟩,
  ⟨[20,14,12,12],0x1,0x0,348⟩,
  ⟨[20,14,13,11],0x1,0x0,355⟩,
  ⟨[20,14,14,10],0x1,0x0,363⟩,
  ⟨[20,15,12,11],0x1,0x0,389⟩,
  ⟨[20,15,13,10],0x1,0x0,396⟩,
  ⟨[20,15,14,9],0x1,0x0,404⟩,
  ⟨[20,15,15,8],0x1,0x0,414⟩,
  ⟨[20,16,11,11],0x1,0x0,434⟩,
  ⟨[20,16,12,10],0x1,0x0,440⟩,
  ⟨[20,16,13,9],0x1,0x0,447⟩,
  ⟨[20,16,14,8],0x1,0x0,455⟩,
  ⟨[20,16,15,7],0x1,0x0,463⟩,
  ⟨[20,16,16,6],0x1,0x0,470⟩,
  ⟨[20,17,11,10],0x1,0x0,488⟩]

def gateData70 : Array RowGate := #[
  ⟨[20,17,12,9],0x1,0x0,494⟩,
  ⟨[20,17,13,8],0x1,0x0,501⟩,
  ⟨[20,17,14,7],0x1,0x0,507⟩,
  ⟨[20,17,15,6],0x1,0x0,513⟩,
  ⟨[20,17,16,5],0x1,0x0,518⟩,
  ⟨[20,17,17,4],0x1,0x0,522⟩,
  ⟨[20,18,10,10],0x1,0x0,534⟩,
  ⟨[20,18,11,9],0x1,0x0,538⟩,
  ⟨[20,18,12,8],0x1,0x0,544⟩,
  ⟨[20,18,13,7],0x1,0x0,549⟩,
  ⟨[20,18,14,6],0x1,0x0,553⟩,
  ⟨[20,18,15,5],0x1,0x0,557⟩,
  ⟨[20,18,16,4],0x1,0x0,560⟩,
  ⟨[20,19,10,9],0x1,0x0,573⟩,
  ⟨[20,19,11,8],0x1,0x0,577⟩,
  ⟨[20,19,12,7],0x1,0x0,581⟩]

def gateData71 : Array RowGate := #[
  ⟨[20,19,13,6],0x1,0x0,584⟩,
  ⟨[20,19,14,5],0x1,0x0,586⟩,
  ⟨[20,19,15,4],0x1,0x0,588⟩,
  ⟨[20,20,9,9],0x1,0x0,594⟩,
  ⟨[20,20,10,8],0x1,0x0,597⟩,
  ⟨[20,20,11,7],0x1,0x0,599⟩,
  ⟨[20,20,12,6],0x1,0x0,601⟩,
  ⟨[20,20,13,5],0x1,0x0,602⟩,
  ⟨[21,13,12,12],0x1,0x0,316⟩,
  ⟨[21,13,13,11],0x1,0x0,323⟩,
  ⟨[21,14,12,11],0x1,0x0,347⟩,
  ⟨[21,14,13,10],0x1,0x0,354⟩,
  ⟨[21,14,14,9],0x1,0x0,362⟩,
  ⟨[21,15,11,11],0x1,0x0,382⟩,
  ⟨[21,15,12,10],0x1,0x0,388⟩,
  ⟨[21,15,13,9],0x1,0x0,395⟩]

def gateData72 : Array RowGate := #[
  ⟨[21,15,14,8],0x1,0x0,403⟩,
  ⟨[21,15,15,7],0x1,0x0,413⟩,
  ⟨[21,16,11,10],0x1,0x0,433⟩,
  ⟨[21,16,12,9],0x1,0x0,439⟩,
  ⟨[21,16,13,8],0x1,0x0,446⟩,
  ⟨[21,16,14,7],0x1,0x0,454⟩,
  ⟨[21,16,15,6],0x1,0x0,462⟩,
  ⟨[21,16,16,5],0x1,0x0,469⟩,
  ⟨[21,17,10,10],0x1,0x0,483⟩,
  ⟨[21,17,11,9],0x1,0x0,487⟩,
  ⟨[21,17,12,8],0x1,0x0,493⟩,
  ⟨[21,17,13,7],0x1,0x0,500⟩,
  ⟨[21,17,14,6],0x1,0x0,506⟩,
  ⟨[21,17,15,5],0x1,0x0,512⟩,
  ⟨[21,17,16,4],0x1,0x0,517⟩,
  ⟨[21,18,10,9],0x1,0x0,533⟩]

def gateData73 : Array RowGate := #[
  ⟨[21,18,11,8],0x1,0x0,537⟩,
  ⟨[21,18,12,7],0x1,0x0,543⟩,
  ⟨[21,18,13,6],0x1,0x0,548⟩,
  ⟨[21,18,14,5],0x1,0x0,552⟩,
  ⟨[21,18,15,4],0x1,0x0,556⟩,
  ⟨[21,19,9,9],0x1,0x0,569⟩,
  ⟨[21,19,10,8],0x1,0x0,572⟩,
  ⟨[21,19,11,7],0x1,0x0,576⟩,
  ⟨[21,19,12,6],0x1,0x0,580⟩,
  ⟨[21,19,13,5],0x1,0x0,583⟩,
  ⟨[21,20,9,8],0x1,0x0,593⟩,
  ⟨[21,20,10,7],0x1,0x0,596⟩,
  ⟨[21,20,11,6],0x1,0x0,598⟩,
  ⟨[21,20,12,5],0x1,0x0,600⟩,
  ⟨[21,21,8,8],0x1,0x0,605⟩,
  ⟨[21,21,9,7],0x1,0x0,606⟩]

def gateData74 : Array RowGate := #[
  ⟨[21,21,10,6],0x1,0x0,607⟩,
  ⟨[22,12,12,12],0x1,0x0,293⟩,
  ⟨[22,13,12,11],0x1,0x0,315⟩,
  ⟨[22,13,13,10],0x1,0x0,322⟩,
  ⟨[22,14,11,11],0x1,0x0,340⟩,
  ⟨[22,14,12,10],0x1,0x0,346⟩,
  ⟨[22,14,13,9],0x1,0x0,353⟩,
  ⟨[22,14,14,8],0x1,0x0,361⟩,
  ⟨[22,15,11,10],0x1,0x0,381⟩,
  ⟨[22,15,12,9],0x1,0x0,387⟩,
  ⟨[22,15,13,8],0x1,0x0,394⟩,
  ⟨[22,15,14,7],0x1,0x0,402⟩,
  ⟨[22,15,15,6],0x1,0x0,412⟩,
  ⟨[22,16,10,10],0x1,0x0,428⟩,
  ⟨[22,16,11,9],0x1,0x0,432⟩,
  ⟨[22,16,12,8],0x1,0x0,438⟩]

def gateData75 : Array RowGate := #[
  ⟨[22,16,13,7],0x1,0x0,445⟩,
  ⟨[22,16,14,6],0x1,0x0,453⟩,
  ⟨[22,16,15,5],0x1,0x0,461⟩,
  ⟨[22,16,16,4],0x1,0x0,468⟩,
  ⟨[22,17,10,9],0x1,0x0,482⟩,
  ⟨[22,17,11,8],0x1,0x0,486⟩,
  ⟨[22,17,12,7],0x1,0x0,492⟩,
  ⟨[22,17,13,6],0x1,0x0,499⟩,
  ⟨[22,17,14,5],0x1,0x0,505⟩,
  ⟨[22,17,15,4],0x1,0x0,511⟩,
  ⟨[22,18,9,9],0x1,0x0,529⟩,
  ⟨[22,18,10,8],0x1,0x0,532⟩,
  ⟨[22,18,11,7],0x1,0x0,536⟩,
  ⟨[22,18,12,6],0x1,0x0,542⟩,
  ⟨[22,18,13,5],0x1,0x0,547⟩,
  ⟨[22,19,9,8],0x1,0x0,568⟩]

def gateData76 : Array RowGate := #[
  ⟨[22,19,10,7],0x1,0x0,571⟩,
  ⟨[22,19,11,6],0x1,0x0,575⟩,
  ⟨[22,19,12,5],0x1,0x0,579⟩,
  ⟨[22,20,8,8],0x1,0x0,591⟩,
  ⟨[22,20,9,7],0x1,0x0,592⟩,
  ⟨[22,20,10,6],0x1,0x0,595⟩,
  ⟨[23,12,12,11],0x1,0x0,292⟩,
  ⟨[23,13,11,11],0x1,0x0,308⟩,
  ⟨[23,13,12,10],0x1,0x0,314⟩,
  ⟨[23,13,13,9],0x1,0x0,321⟩,
  ⟨[23,14,11,10],0x1,0x0,339⟩,
  ⟨[23,14,12,9],0x1,0x0,345⟩,
  ⟨[23,14,13,8],0x1,0x0,352⟩,
  ⟨[23,14,14,7],0x1,0x0,360⟩,
  ⟨[23,15,10,10],0x1,0x0,376⟩,
  ⟨[23,15,11,9],0x1,0x0,380⟩]

def gateData77 : Array RowGate := #[
  ⟨[23,15,12,8],0x1,0x0,386⟩,
  ⟨[23,15,13,7],0x1,0x0,393⟩,
  ⟨[23,15,14,6],0x1,0x0,401⟩,
  ⟨[23,15,15,5],0x1,0x0,411⟩,
  ⟨[23,16,10,9],0x1,0x0,427⟩,
  ⟨[23,16,11,8],0x1,0x0,431⟩,
  ⟨[23,16,12,7],0x1,0x0,437⟩,
  ⟨[23,16,13,6],0x1,0x0,444⟩,
  ⟨[23,16,14,5],0x1,0x0,452⟩,
  ⟨[23,16,15,4],0x1,0x0,460⟩,
  ⟨[23,17,9,9],0x1,0x0,478⟩,
  ⟨[23,17,10,8],0x1,0x0,481⟩,
  ⟨[23,17,11,7],0x1,0x0,485⟩,
  ⟨[23,17,12,6],0x1,0x0,491⟩,
  ⟨[23,17,13,5],0x1,0x0,498⟩,
  ⟨[23,18,9,8],0x1,0x0,528⟩]

def gateData78 : Array RowGate := #[
  ⟨[23,18,10,7],0x1,0x0,531⟩,
  ⟨[23,18,11,6],0x1,0x0,535⟩,
  ⟨[23,18,12,5],0x1,0x0,541⟩,
  ⟨[23,19,8,8],0x1,0x0,566⟩,
  ⟨[23,19,9,7],0x1,0x0,567⟩,
  ⟨[23,19,10,6],0x1,0x0,570⟩,
  ⟨[24,12,11,11],0x1,0x0,285⟩,
  ⟨[24,12,12,10],0x1,0x0,291⟩,
  ⟨[24,13,11,10],0x1,0x0,307⟩,
  ⟨[24,13,12,9],0x1,0x0,313⟩,
  ⟨[24,13,13,8],0x1,0x0,320⟩,
  ⟨[24,14,10,10],0x1,0x0,334⟩,
  ⟨[24,14,11,9],0x1,0x0,338⟩,
  ⟨[24,14,12,8],0x1,0x0,344⟩,
  ⟨[24,14,13,7],0x1,0x0,351⟩,
  ⟨[24,14,14,6],0x1,0x0,359⟩]

def gateData79 : Array RowGate := #[
  ⟨[24,15,10,9],0x1,0x0,375⟩,
  ⟨[24,15,11,8],0x1,0x0,379⟩,
  ⟨[24,15,12,7],0x1,0x0,385⟩,
  ⟨[24,15,13,6],0x1,0x0,392⟩,
  ⟨[24,15,14,5],0x1,0x0,400⟩,
  ⟨[24,15,15,4],0x1,0x0,410⟩,
  ⟨[24,16,9,9],0x1,0x0,423⟩,
  ⟨[24,16,10,8],0x1,0x0,426⟩,
  ⟨[24,16,11,7],0x1,0x0,430⟩,
  ⟨[24,16,12,6],0x1,0x0,436⟩,
  ⟨[24,16,13,5],0x1,0x0,443⟩,
  ⟨[24,17,9,8],0x1,0x0,477⟩,
  ⟨[24,17,10,7],0x1,0x0,480⟩,
  ⟨[24,17,11,6],0x1,0x0,484⟩,
  ⟨[24,17,12,5],0x1,0x0,490⟩,
  ⟨[24,18,8,8],0x1,0x0,526⟩]

def gateData80 : Array RowGate := #[
  ⟨[24,18,9,7],0x1,0x0,527⟩,
  ⟨[24,18,10,6],0x1,0x0,530⟩,
  ⟨[25,11,11,11],0x1,0x0,270⟩,
  ⟨[25,12,11,10],0x1,0x0,284⟩,
  ⟨[25,12,12,9],0x1,0x0,290⟩,
  ⟨[25,13,10,10],0x1,0x0,302⟩,
  ⟨[25,13,11,9],0x1,0x0,306⟩,
  ⟨[25,13,12,8],0x1,0x0,312⟩,
  ⟨[25,13,13,7],0x1,0x0,319⟩,
  ⟨[25,14,10,9],0x1,0x0,333⟩,
  ⟨[25,14,11,8],0x1,0x0,337⟩,
  ⟨[25,14,12,7],0x1,0x0,343⟩,
  ⟨[25,14,13,6],0x1,0x0,350⟩,
  ⟨[25,14,14,5],0x1,0x0,358⟩,
  ⟨[25,15,9,9],0x1,0x0,371⟩,
  ⟨[25,15,10,8],0x1,0x0,374⟩]

def gateData81 : Array RowGate := #[
  ⟨[25,15,11,7],0x1,0x0,378⟩,
  ⟨[25,15,12,6],0x1,0x0,384⟩,
  ⟨[25,15,13,5],0x1,0x0,391⟩,
  ⟨[25,16,9,8],0x1,0x0,422⟩,
  ⟨[25,16,10,7],0x1,0x0,425⟩,
  ⟨[25,16,11,6],0x1,0x0,429⟩,
  ⟨[25,16,12,5],0x1,0x0,435⟩,
  ⟨[25,17,8,8],0x1,0x0,475⟩,
  ⟨[25,17,9,7],0x1,0x0,476⟩,
  ⟨[25,17,10,6],0x1,0x0,479⟩,
  ⟨[26,11,11,10],0x1,0x0,269⟩,
  ⟨[26,12,10,10],0x1,0x0,279⟩,
  ⟨[26,12,11,9],0x1,0x0,283⟩,
  ⟨[26,12,12,8],0x1,0x0,289⟩,
  ⟨[26,13,10,9],0x1,0x0,301⟩,
  ⟨[26,13,11,8],0x1,0x0,305⟩]

def gateData82 : Array RowGate := #[
  ⟨[26,13,12,7],0x1,0x0,311⟩,
  ⟨[26,13,13,6],0x1,0x0,318⟩,
  ⟨[26,14,9,9],0x1,0x0,329⟩,
  ⟨[26,14,10,8],0x1,0x0,332⟩,
  ⟨[26,14,11,7],0x1,0x0,336⟩,
  ⟨[26,14,12,6],0x1,0x0,342⟩,
  ⟨[26,14,13,5],0x1,0x0,349⟩,
  ⟨[26,15,9,8],0x1,0x0,370⟩,
  ⟨[26,15,10,7],0x1,0x0,373⟩,
  ⟨[26,15,11,6],0x1,0x0,377⟩,
  ⟨[26,15,12,5],0x1,0x0,383⟩,
  ⟨[26,16,8,8],0x1,0x0,420⟩,
  ⟨[26,16,9,7],0x1,0x0,421⟩,
  ⟨[26,16,10,6],0x1,0x0,424⟩,
  ⟨[27,11,10,10],0x1,0x0,264⟩,
  ⟨[27,11,11,9],0x1,0x0,268⟩]

def gateData83 : Array RowGate := #[
  ⟨[27,12,10,9],0x1,0x0,278⟩,
  ⟨[27,12,11,8],0x1,0x0,282⟩,
  ⟨[27,12,12,7],0x1,0x0,288⟩,
  ⟨[27,13,9,9],0x1,0x0,297⟩,
  ⟨[27,13,10,8],0x1,0x0,300⟩,
  ⟨[27,13,11,7],0x1,0x0,304⟩,
  ⟨[27,13,12,6],0x1,0x0,310⟩,
  ⟨[27,13,13,5],0x1,0x0,317⟩,
  ⟨[27,14,9,8],0x1,0x0,328⟩,
  ⟨[27,14,10,7],0x1,0x0,331⟩,
  ⟨[27,14,11,6],0x1,0x0,335⟩,
  ⟨[27,14,12,5],0x1,0x0,341⟩,
  ⟨[27,15,8,8],0x1,0x0,368⟩,
  ⟨[27,15,9,7],0x1,0x0,369⟩,
  ⟨[27,15,10,6],0x1,0x0,372⟩,
  ⟨[28,10,10,10],0x1,0x0,255⟩]

def gateData84 : Array RowGate := #[
  ⟨[28,11,10,9],0x1,0x0,263⟩,
  ⟨[28,11,11,8],0x1,0x0,267⟩,
  ⟨[28,12,9,9],0x1,0x0,274⟩,
  ⟨[28,12,10,8],0x1,0x0,277⟩,
  ⟨[28,12,11,7],0x1,0x0,281⟩,
  ⟨[28,12,12,6],0x1,0x0,287⟩,
  ⟨[28,13,9,8],0x1,0x0,296⟩,
  ⟨[28,13,10,7],0x1,0x0,299⟩,
  ⟨[28,13,11,6],0x1,0x0,303⟩,
  ⟨[28,13,12,5],0x1,0x0,309⟩,
  ⟨[28,14,8,8],0x1,0x0,326⟩,
  ⟨[28,14,9,7],0x1,0x0,327⟩,
  ⟨[28,14,10,6],0x1,0x0,330⟩,
  ⟨[29,10,10,9],0x1,0x0,254⟩,
  ⟨[29,11,9,9],0x1,0x0,259⟩,
  ⟨[29,11,10,8],0x1,0x0,262⟩]

def gateData85 : Array RowGate := #[
  ⟨[29,11,11,7],0x1,0x0,266⟩,
  ⟨[29,12,9,8],0x1,0x0,273⟩,
  ⟨[29,12,10,7],0x1,0x0,276⟩,
  ⟨[29,12,11,6],0x1,0x0,280⟩,
  ⟨[29,12,12,5],0x1,0x0,286⟩,
  ⟨[29,13,8,8],0x1,0x0,294⟩,
  ⟨[29,13,9,7],0x1,0x0,295⟩,
  ⟨[29,13,10,6],0x1,0x0,298⟩,
  ⟨[30,10,9,9],0x1,0x0,250⟩,
  ⟨[30,10,10,8],0x1,0x0,253⟩,
  ⟨[30,11,9,8],0x1,0x0,258⟩,
  ⟨[30,11,10,7],0x1,0x0,261⟩,
  ⟨[30,11,11,6],0x1,0x0,265⟩,
  ⟨[30,12,8,8],0x1,0x0,271⟩,
  ⟨[30,12,9,7],0x1,0x0,272⟩,
  ⟨[30,12,10,6],0x1,0x0,275⟩]

def gateData86 : Array RowGate := #[
  ⟨[31,9,9,9],0x1,0x0,246⟩,
  ⟨[31,10,9,8],0x1,0x0,249⟩,
  ⟨[31,10,10,7],0x1,0x0,252⟩,
  ⟨[31,11,8,8],0x1,0x0,256⟩,
  ⟨[31,11,9,7],0x1,0x0,257⟩,
  ⟨[31,11,10,6],0x1,0x0,260⟩,
  ⟨[32,9,9,8],0x1,0x0,245⟩,
  ⟨[32,10,8,8],0x1,0x0,247⟩,
  ⟨[32,10,9,7],0x1,0x0,248⟩,
  ⟨[32,10,10,6],0x1,0x0,251⟩,
  ⟨[33,9,8,8],0x1,0x0,243⟩,
  ⟨[33,9,9,7],0x1,0x0,244⟩,
  ⟨[34,8,8,8],0x1,0x0,242⟩,
  ⟨[8,8,8,8,8],0x2,0xa00,790⟩,
  ⟨[9,8,8,8,8],0x1,0x0,790⟩,
  ⟨[9,9,8,8,8],0x1,0x0,791⟩]

def gateData87 : Array RowGate := #[
  ⟨[9,9,9,8,8],0x1,0x0,792⟩,
  ⟨[9,9,9,9,7],0x1,0x0,793⟩,
  ⟨[9,9,9,9,8],0x1,0x0,794⟩,
  ⟨[9,9,9,9,9],0x1,0x0,795⟩,
  ⟨[10,8,8,8,8],0x1,0x0,790⟩,
  ⟨[10,9,8,8,8],0x1,0x0,791⟩,
  ⟨[10,9,9,8,8],0x1,0x0,792⟩,
  ⟨[10,9,9,9,7],0x1,0x0,793⟩,
  ⟨[10,9,9,9,8],0x1,0x0,794⟩,
  ⟨[10,9,9,9,9],0x1,0x0,795⟩,
  ⟨[10,10,8,8,8],0x1,0x0,796⟩,
  ⟨[10,10,9,8,8],0x1,0x0,797⟩,
  ⟨[10,10,9,9,7],0x1,0x0,798⟩,
  ⟨[10,10,9,9,8],0x1,0x0,799⟩,
  ⟨[10,10,9,9,9],0x1,0x0,800⟩,
  ⟨[10,10,10,8,8],0x1,0x0,801⟩]

def gateData88 : Array RowGate := #[
  ⟨[10,10,10,9,7],0x1,0x0,802⟩,
  ⟨[10,10,10,9,8],0x1,0x0,803⟩,
  ⟨[10,10,10,9,9],0x1,0x0,804⟩,
  ⟨[10,10,10,10,6],0x1,0x0,805⟩,
  ⟨[10,10,10,10,7],0x1,0x0,806⟩,
  ⟨[10,10,10,10,8],0x1,0x0,807⟩,
  ⟨[11,8,8,8,8],0x1,0x0,790⟩,
  ⟨[11,9,8,8,8],0x1,0x0,791⟩,
  ⟨[11,9,9,8,8],0x1,0x0,792⟩,
  ⟨[11,9,9,9,7],0x1,0x0,793⟩,
  ⟨[11,9,9,9,8],0x1,0x0,794⟩,
  ⟨[11,9,9,9,9],0x1,0x0,795⟩,
  ⟨[11,10,8,8,8],0x1,0x0,796⟩,
  ⟨[11,10,9,8,8],0x1,0x0,797⟩,
  ⟨[11,10,9,9,7],0x1,0x0,798⟩,
  ⟨[11,10,9,9,8],0x1,0x0,799⟩]

def gateData89 : Array RowGate := #[
  ⟨[11,10,10,8,8],0x1,0x0,801⟩,
  ⟨[11,10,10,9,7],0x1,0x0,802⟩,
  ⟨[11,10,10,10,6],0x1,0x0,805⟩,
  ⟨[11,11,8,8,8],0x1,0x0,810⟩,
  ⟨[11,11,9,8,8],0x1,0x0,811⟩,
  ⟨[11,11,9,9,7],0x1,0x0,812⟩,
  ⟨[12,8,8,8,8],0x1,0x0,790⟩,
  ⟨[12,9,8,8,8],0x1,0x0,791⟩,
  ⟨[12,9,9,8,8],0x1,0x0,792⟩,
  ⟨[12,9,9,9,7],0x1,0x0,793⟩,
  ⟨[12,10,8,8,8],0x1,0x0,796⟩,
  ⟨[12,12,12,11,11],0x1,0x0,882⟩,
  ⟨[12,12,12,12,10],0x1,0x0,888⟩,
  ⟨[13,8,8,8,8],0x1,0x0,790⟩,
  ⟨[13,12,11,11,11],0x1,0x0,867⟩,
  ⟨[13,12,12,11,10],0x1,0x0,881⟩]

def gateData90 : Array RowGate := #[
  ⟨[13,12,12,12,9],0x1,0x0,887⟩,
  ⟨[13,13,11,11,10],0x1,0x0,916⟩,
  ⟨[13,13,12,10,10],0x1,0x0,925⟩,
  ⟨[13,13,12,11,9],0x1,0x0,929⟩,
  ⟨[13,13,12,12,8],0x1,0x0,933⟩,
  ⟨[13,13,13,10,9],0x1,0x0,941⟩,
  ⟨[13,13,13,11,8],0x1,0x0,944⟩,
  ⟨[13,13,13,12,7],0x1,0x0,947⟩,
  ⟨[13,13,13,13,6],0x1,0x0,949⟩,
  ⟨[14,11,11,11,11],0x1,0x0,838⟩,
  ⟨[14,12,11,11,10],0x1,0x0,866⟩,
  ⟨[14,12,12,10,10],0x1,0x0,876⟩,
  ⟨[14,12,12,11,9],0x1,0x0,880⟩,
  ⟨[14,12,12,12,8],0x1,0x0,886⟩,
  ⟨[14,13,11,10,10],0x1,0x0,911⟩,
  ⟨[14,13,11,11,9],0x1,0x0,915⟩]

def gateData91 : Array RowGate := #[
  ⟨[14,13,12,10,9],0x1,0x0,924⟩,
  ⟨[14,13,12,11,8],0x1,0x0,928⟩,
  ⟨[14,13,12,12,7],0x1,0x0,932⟩,
  ⟨[14,13,13,9,9],0x1,0x0,937⟩,
  ⟨[14,13,13,10,8],0x1,0x0,940⟩,
  ⟨[14,13,13,11,7],0x1,0x0,943⟩,
  ⟨[14,13,13,12,6],0x1,0x0,946⟩,
  ⟨[14,13,13,13,5],0x1,0x0,948⟩,
  ⟨[14,14,10,10,10],0x1,0x0,963⟩,
  ⟨[14,14,11,10,9],0x1,0x0,971⟩,
  ⟨[14,14,11,11,8],0x1,0x0,974⟩,
  ⟨[14,14,12,9,9],0x1,0x0,978⟩,
  ⟨[14,14,12,10,8],0x1,0x0,981⟩,
  ⟨[14,14,12,11,7],0x1,0x0,983⟩,
  ⟨[14,14,12,12,6],0x1,0x0,985⟩,
  ⟨[14,14,13,9,8],0x1,0x0,988⟩]

def gateData92 : Array RowGate := #[
  ⟨[14,14,13,10,7],0x1,0x0,990⟩,
  ⟨[14,14,13,11,6],0x1,0x0,991⟩,
  ⟨[14,14,13,12,5],0x1,0x0,992⟩,
  ⟨[14,14,14,8,8],0x1,0x0,993⟩,
  ⟨[14,14,14,9,7],0x1,0x0,994⟩,
  ⟨[14,14,14,10,6],0x1,0x0,995⟩,
  ⟨[15,11,11,11,10],0x1,0x0,837⟩,
  ⟨[15,12,11,10,10],0x1,0x0,861⟩,
  ⟨[15,12,11,11,9],0x1,0x0,865⟩,
  ⟨[15,12,12,10,9],0x1,0x0,875⟩,
  ⟨[15,12,12,11,8],0x1,0x0,879⟩,
  ⟨[15,12,12,12,7],0x1,0x0,885⟩,
  ⟨[15,13,10,10,10],0x1,0x0,902⟩,
  ⟨[15,13,11,10,9],0x1,0x0,910⟩,
  ⟨[15,13,11,11,8],0x1,0x0,914⟩,
  ⟨[15,13,12,9,9],0x1,0x0,920⟩]

def gateData93 : Array RowGate := #[
  ⟨[15,13,12,10,8],0x1,0x0,923⟩,
  ⟨[15,13,12,11,7],0x1,0x0,927⟩,
  ⟨[15,13,12,12,6],0x1,0x0,931⟩,
  ⟨[15,13,13,9,8],0x1,0x0,936⟩,
  ⟨[15,13,13,10,7],0x1,0x0,939⟩,
  ⟨[15,13,13,11,6],0x1,0x0,942⟩,
  ⟨[15,13,13,12,5],0x1,0x0,945⟩,
  ⟨[15,14,10,10,9],0x1,0x0,962⟩,
  ⟨[15,14,11,9,9],0x1,0x0,967⟩,
  ⟨[15,14,11,10,8],0x1,0x0,970⟩,
  ⟨[15,14,11,11,7],0x1,0x0,973⟩,
  ⟨[15,14,12,9,8],0x1,0x0,977⟩,
  ⟨[15,14,12,10,7],0x1,0x0,980⟩,
  ⟨[15,14,12,11,6],0x1,0x0,982⟩,
  ⟨[15,14,12,12,5],0x1,0x0,984⟩,
  ⟨[15,14,13,8,8],0x1,0x0,986⟩]

def gateData94 : Array RowGate := #[
  ⟨[15,14,13,9,7],0x1,0x0,987⟩,
  ⟨[15,14,13,10,6],0x1,0x0,989⟩,
  ⟨[15,15,10,9,9],0x1,0x0,1004⟩,
  ⟨[15,15,10,10,8],0x1,0x0,1007⟩,
  ⟨[15,15,11,9,8],0x1,0x0,1010⟩,
  ⟨[15,15,11,10,7],0x1,0x0,1012⟩,
  ⟨[15,15,11,11,6],0x1,0x0,1013⟩,
  ⟨[15,15,12,8,8],0x1,0x0,1014⟩,
  ⟨[15,15,12,9,7],0x1,0x0,1015⟩,
  ⟨[15,15,12,10,6],0x1,0x0,1016⟩,
  ⟨[16,11,11,10,10],0x1,0x0,832⟩,
  ⟨[16,11,11,11,9],0x1,0x0,836⟩,
  ⟨[16,12,10,10,10],0x1,0x0,852⟩,
  ⟨[16,12,11,10,9],0x1,0x0,860⟩,
  ⟨[16,12,11,11,8],0x1,0x0,864⟩,
  ⟨[16,12,12,9,9],0x1,0x0,871⟩]

def gateData95 : Array RowGate := #[
  ⟨[16,12,12,10,8],0x1,0x0,874⟩,
  ⟨[16,12,12,11,7],0x1,0x0,878⟩,
  ⟨[16,12,12,12,6],0x1,0x0,884⟩,
  ⟨[16,13,10,10,9],0x1,0x0,901⟩,
  ⟨[16,13,11,9,9],0x1,0x0,906⟩,
  ⟨[16,13,11,10,8],0x1,0x0,909⟩,
  ⟨[16,13,11,11,7],0x1,0x0,913⟩,
  ⟨[16,13,12,9,8],0x1,0x0,919⟩,
  ⟨[16,13,12,10,7],0x1,0x0,922⟩,
  ⟨[16,13,12,11,6],0x1,0x0,926⟩,
  ⟨[16,13,12,12,5],0x1,0x0,930⟩,
  ⟨[16,13,13,8,8],0x1,0x0,934⟩,
  ⟨[16,13,13,9,7],0x1,0x0,935⟩,
  ⟨[16,13,13,10,6],0x1,0x0,938⟩,
  ⟨[16,14,10,9,9],0x1,0x0,958⟩,
  ⟨[16,14,10,10,8],0x1,0x0,961⟩]

def gateData96 : Array RowGate := #[
  ⟨[16,14,11,9,8],0x1,0x0,966⟩,
  ⟨[16,14,11,10,7],0x1,0x0,969⟩,
  ⟨[16,14,11,11,6],0x1,0x0,972⟩,
  ⟨[16,14,12,8,8],0x1,0x0,975⟩,
  ⟨[16,14,12,9,7],0x1,0x0,976⟩,
  ⟨[16,14,12,10,6],0x1,0x0,979⟩,
  ⟨[16,15,9,9,9],0x1,0x0,1000⟩,
  ⟨[16,15,10,9,8],0x1,0x0,1003⟩,
  ⟨[16,15,10,10,7],0x1,0x0,1006⟩,
  ⟨[16,15,11,8,8],0x1,0x0,1008⟩,
  ⟨[16,15,11,9,7],0x1,0x0,1009⟩,
  ⟨[16,15,11,10,6],0x1,0x0,1011⟩,
  ⟨[16,16,9,9,8],0x1,0x0,1022⟩,
  ⟨[16,16,10,8,8],0x1,0x0,1023⟩,
  ⟨[16,16,10,9,7],0x1,0x0,1024⟩,
  ⟨[16,16,10,10,6],0x1,0x0,1025⟩]

def gateData97 : Array RowGate := #[
  ⟨[17,11,10,10,10],0x1,0x0,823⟩,
  ⟨[17,11,11,10,9],0x1,0x0,831⟩,
  ⟨[17,11,11,11,8],0x1,0x0,835⟩,
  ⟨[17,12,10,10,9],0x1,0x0,851⟩,
  ⟨[17,12,11,9,9],0x1,0x0,856⟩,
  ⟨[17,12,11,10,8],0x1,0x0,859⟩,
  ⟨[17,12,11,11,7],0x1,0x0,863⟩,
  ⟨[17,12,12,9,8],0x1,0x0,870⟩,
  ⟨[17,12,12,10,7],0x1,0x0,873⟩,
  ⟨[17,12,12,11,6],0x1,0x0,877⟩,
  ⟨[17,12,12,12,5],0x1,0x0,883⟩,
  ⟨[17,13,10,9,9],0x1,0x0,897⟩,
  ⟨[17,13,10,10,8],0x1,0x0,900⟩,
  ⟨[17,13,11,9,8],0x1,0x0,905⟩,
  ⟨[17,13,11,10,7],0x1,0x0,908⟩,
  ⟨[17,13,11,11,6],0x1,0x0,912⟩]

def gateData98 : Array RowGate := #[
  ⟨[17,13,12,8,8],0x1,0x0,917⟩,
  ⟨[17,13,12,9,7],0x1,0x0,918⟩,
  ⟨[17,13,12,10,6],0x1,0x0,921⟩,
  ⟨[17,14,9,9,9],0x1,0x0,954⟩,
  ⟨[17,14,10,9,8],0x1,0x0,957⟩,
  ⟨[17,14,10,10,7],0x1,0x0,960⟩,
  ⟨[17,14,11,8,8],0x1,0x0,964⟩,
  ⟨[17,14,11,9,7],0x1,0x0,965⟩,
  ⟨[17,14,11,10,6],0x1,0x0,968⟩,
  ⟨[17,15,9,9,8],0x1,0x0,999⟩,
  ⟨[17,15,10,8,8],0x1,0x0,1001⟩,
  ⟨[17,15,10,9,7],0x1,0x0,1002⟩,
  ⟨[17,15,10,10,6],0x1,0x0,1005⟩,
  ⟨[17,16,9,8,8],0x1,0x0,1020⟩,
  ⟨[17,16,9,9,7],0x1,0x0,1021⟩,
  ⟨[17,17,8,8,8],0x1,0x0,1033⟩]

def gateData99 : Array RowGate := #[
  ⟨[18,10,10,10,10],0x1,0x0,809⟩,
  ⟨[18,11,10,10,9],0x1,0x0,822⟩,
  ⟨[18,11,11,9,9],0x1,0x0,827⟩,
  ⟨[18,11,11,10,8],0x1,0x0,830⟩,
  ⟨[18,11,11,11,7],0x1,0x0,834⟩,
  ⟨[18,12,10,9,9],0x1,0x0,847⟩,
  ⟨[18,12,10,10,8],0x1,0x0,850⟩,
  ⟨[18,12,11,9,8],0x1,0x0,855⟩,
  ⟨[18,12,11,10,7],0x1,0x0,858⟩,
  ⟨[18,12,11,11,6],0x1,0x0,862⟩,
  ⟨[18,12,12,8,8],0x1,0x0,868⟩,
  ⟨[18,12,12,9,7],0x1,0x0,869⟩,
  ⟨[18,12,12,10,6],0x1,0x0,872⟩,
  ⟨[18,13,9,9,9],0x1,0x0,893⟩,
  ⟨[18,13,10,9,8],0x1,0x0,896⟩,
  ⟨[18,13,10,10,7],0x1,0x0,899⟩]

def gateData100 : Array RowGate := #[
  ⟨[18,13,11,8,8],0x1,0x0,903⟩,
  ⟨[18,13,11,9,7],0x1,0x0,904⟩,
  ⟨[18,13,11,10,6],0x1,0x0,907⟩,
  ⟨[18,14,9,9,8],0x1,0x0,953⟩,
  ⟨[18,14,10,8,8],0x1,0x0,955⟩,
  ⟨[18,14,10,9,7],0x1,0x0,956⟩,
  ⟨[18,14,10,10,6],0x1,0x0,959⟩,
  ⟨[18,15,9,8,8],0x1,0x0,997⟩,
  ⟨[18,15,9,9,7],0x1,0x0,998⟩,
  ⟨[18,16,8,8,8],0x1,0x0,1019⟩,
  ⟨[19,10,10,10,9],0x1,0x0,808⟩,
  ⟨[19,11,10,9,9],0x1,0x0,818⟩,
  ⟨[19,11,10,10,8],0x1,0x0,821⟩,
  ⟨[19,11,11,9,8],0x1,0x0,826⟩,
  ⟨[19,11,11,10,7],0x1,0x0,829⟩,
  ⟨[19,11,11,11,6],0x1,0x0,833⟩]

def gateData101 : Array RowGate := #[
  ⟨[19,12,9,9,9],0x1,0x0,843⟩,
  ⟨[19,12,10,9,8],0x1,0x0,846⟩,
  ⟨[19,12,10,10,7],0x1,0x0,849⟩,
  ⟨[19,12,11,8,8],0x1,0x0,853⟩,
  ⟨[19,12,11,9,7],0x1,0x0,854⟩,
  ⟨[19,12,11,10,6],0x1,0x0,857⟩,
  ⟨[19,13,9,9,8],0x1,0x0,892⟩,
  ⟨[19,13,10,8,8],0x1,0x0,894⟩,
  ⟨[19,13,10,9,7],0x1,0x0,895⟩,
  ⟨[19,13,10,10,6],0x1,0x0,898⟩,
  ⟨[19,14,9,8,8],0x1,0x0,951⟩,
  ⟨[19,14,9,9,7],0x1,0x0,952⟩,
  ⟨[19,15,8,8,8],0x1,0x0,996⟩,
  ⟨[20,10,10,9,9],0x1,0x0,804⟩,
  ⟨[20,10,10,10,8],0x1,0x0,807⟩,
  ⟨[20,11,9,9,9],0x1,0x0,814⟩]

def gateData102 : Array RowGate := #[
  ⟨[20,11,10,9,8],0x1,0x0,817⟩,
  ⟨[20,11,10,10,7],0x1,0x0,820⟩,
  ⟨[20,11,11,8,8],0x1,0x0,824⟩,
  ⟨[20,11,11,9,7],0x1,0x0,825⟩,
  ⟨[20,11,11,10,6],0x1,0x0,828⟩,
  ⟨[20,12,9,9,8],0x1,0x0,842⟩,
  ⟨[20,12,10,8,8],0x1,0x0,844⟩,
  ⟨[20,12,10,9,7],0x1,0x0,845⟩,
  ⟨[20,12,10,10,6],0x1,0x0,848⟩,
  ⟨[20,13,9,8,8],0x1,0x0,890⟩,
  ⟨[20,13,9,9,7],0x1,0x0,891⟩,
  ⟨[20,14,8,8,8],0x1,0x0,950⟩,
  ⟨[21,10,9,9,9],0x1,0x0,800⟩,
  ⟨[21,10,10,9,8],0x1,0x0,803⟩,
  ⟨[21,10,10,10,7],0x1,0x0,806⟩,
  ⟨[21,11,9,9,8],0x1,0x0,813⟩]

def gateData103 : Array RowGate := #[
  ⟨[21,11,10,8,8],0x1,0x0,815⟩,
  ⟨[21,11,10,9,7],0x1,0x0,816⟩,
  ⟨[21,11,10,10,6],0x1,0x0,819⟩,
  ⟨[21,12,9,8,8],0x1,0x0,840⟩,
  ⟨[21,12,9,9,7],0x1,0x0,841⟩,
  ⟨[21,13,8,8,8],0x1,0x0,889⟩,
  ⟨[22,9,9,9,9],0x1,0x0,795⟩,
  ⟨[22,10,9,9,8],0x1,0x0,799⟩,
  ⟨[22,10,10,8,8],0x1,0x0,801⟩,
  ⟨[22,10,10,9,7],0x1,0x0,802⟩,
  ⟨[22,10,10,10,6],0x1,0x0,805⟩,
  ⟨[22,11,9,8,8],0x1,0x0,811⟩,
  ⟨[22,11,9,9,7],0x1,0x0,812⟩,
  ⟨[22,12,8,8,8],0x1,0x0,839⟩,
  ⟨[23,9,9,9,8],0x1,0x0,794⟩,
  ⟨[23,10,9,8,8],0x1,0x0,797⟩]

def gateData104 : Array RowGate := #[
  ⟨[23,10,9,9,7],0x1,0x0,798⟩,
  ⟨[23,11,8,8,8],0x1,0x0,810⟩,
  ⟨[24,9,9,8,8],0x1,0x0,792⟩,
  ⟨[24,9,9,9,7],0x1,0x0,793⟩,
  ⟨[24,10,8,8,8],0x1,0x0,796⟩,
  ⟨[25,9,8,8,8],0x1,0x0,791⟩,
  ⟨[26,8,8,8,8],0x1,0x0,790⟩,
  ⟨[8,8,8,8,8,8],0x1,0x0,1389⟩,
  ⟨[9,8,8,8,8,8],0x1,0x0,1389⟩,
  ⟨[10,10,10,10,9,9],0x1,0x0,1410⟩,
  ⟨[10,10,10,10,10,8],0x1,0x0,1413⟩,
  ⟨[11,10,10,9,9,9],0x1,0x0,1406⟩,
  ⟨[11,10,10,10,9,8],0x1,0x0,1409⟩,
  ⟨[11,10,10,10,10,7],0x1,0x0,1412⟩,
  ⟨[11,11,9,9,9,9],0x1,0x0,1419⟩,
  ⟨[11,11,10,9,9,8],0x1,0x0,1423⟩]

def gateData105 : Array RowGate := #[
  ⟨[11,11,10,10,8,8],0x1,0x0,1424⟩,
  ⟨[11,11,10,10,9,7],0x1,0x0,1425⟩,
  ⟨[11,11,10,10,10,6],0x1,0x0,1426⟩,
  ⟨[11,11,11,9,8,8],0x1,0x0,1428⟩,
  ⟨[11,11,11,9,9,7],0x1,0x0,1429⟩,
  ⟨[12,10,9,9,9,9],0x1,0x0,1401⟩,
  ⟨[12,10,10,9,9,8],0x1,0x0,1405⟩,
  ⟨[12,10,10,10,8,8],0x1,0x0,1407⟩,
  ⟨[12,10,10,10,9,7],0x1,0x0,1408⟩,
  ⟨[12,10,10,10,10,6],0x1,0x0,1411⟩,
  ⟨[12,11,9,9,9,8],0x1,0x0,1418⟩,
  ⟨[12,11,10,9,8,8],0x1,0x0,1421⟩,
  ⟨[12,11,10,9,9,7],0x1,0x0,1422⟩,
  ⟨[12,11,11,8,8,8],0x1,0x0,1427⟩,
  ⟨[12,12,9,9,8,8],0x1,0x0,1432⟩,
  ⟨[12,12,9,9,9,7],0x1,0x0,1433⟩]

def gateData106 : Array RowGate := #[
  ⟨[12,12,10,8,8,8],0x1,0x0,1434⟩,
  ⟨[13,9,9,9,9,9],0x1,0x0,1395⟩,
  ⟨[13,10,9,9,9,8],0x1,0x0,1400⟩,
  ⟨[13,10,10,9,8,8],0x1,0x0,1403⟩,
  ⟨[13,10,10,9,9,7],0x1,0x0,1404⟩,
  ⟨[13,11,9,9,8,8],0x1,0x0,1416⟩,
  ⟨[13,11,9,9,9,7],0x1,0x0,1417⟩,
  ⟨[13,11,10,8,8,8],0x1,0x0,1420⟩,
  ⟨[13,12,9,8,8,8],0x1,0x0,1431⟩,
  ⟨[13,13,8,8,8,8],0x1,0x0,1437⟩,
  ⟨[14,9,9,9,9,8],0x1,0x0,1394⟩,
  ⟨[14,10,9,9,8,8],0x1,0x0,1398⟩,
  ⟨[14,10,9,9,9,7],0x1,0x0,1399⟩,
  ⟨[14,10,10,8,8,8],0x1,0x0,1402⟩,
  ⟨[14,11,9,8,8,8],0x1,0x0,1415⟩,
  ⟨[14,12,8,8,8,8],0x1,0x0,1430⟩]

def gateData107 : Array RowGate := #[
  ⟨[15,9,9,9,8,8],0x1,0x0,1392⟩,
  ⟨[15,9,9,9,9,7],0x1,0x0,1393⟩,
  ⟨[15,10,9,8,8,8],0x1,0x0,1397⟩,
  ⟨[15,11,8,8,8,8],0x1,0x0,1414⟩,
  ⟨[16,9,9,8,8,8],0x1,0x0,1391⟩,
  ⟨[16,10,8,8,8,8],0x1,0x0,1396⟩,
  ⟨[17,9,8,8,8,8],0x1,0x0,1390⟩,
  ⟨[18,8,8,8,8,8],0x1,0x0,1389⟩,
  ⟨[9,9,8,8,8,8,8],0x1,0x0,1672⟩,
  ⟨[10,8,8,8,8,8,8],0x1,0x0,1671⟩]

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
  | _ => default

def gateCount : ℕ := 1722
def rootIDs : List ℕ := [241,749,740,730,720,709,698,686,674,240,1269,1241,1209,1172,1138,777,1203,1166,1132,1104,771,1125,1097,764,1071,757,748,739,729,719,708,697,685,673,661,239,1562,1530,1502,1364,1494,1474,1353,1339,1322,1302,1278,1250,1218,1181,786,1463,1335,1318,1298,1274,1246,1214,1177,1143,782,1293,1268,1240,1208,1171,1137,776,1235,1202,1165,1131,1103,770,1159,1124,1096,763,1090,1070,756,747,738,728,718,707,696,684,672,660,238,1689,1682,1658,1650,1640,1625,1606,1580,1551,1385,1636,1621,1602,1576,1547,1381,1596,1570,1541,1513,1375,1533,1505,1367,1477,1356,1342,1325,1305,1281,1253,1221,1184,789,1615,1593,1567,1538,1510,1372,1561,1529,1501,1363,1493,1473,1352,1338,1321,1301,1277,1249,1217,1180,785,1522,1490,1470,1349,1462,1334,1317,1297,1273,1245,1213,1176,1142,781,1448,1313,1292,1267,1239,1207,1170,1136,775,1263,1234,1201,1164,1130,1102,769,1196,1158,1123,1095,762,1118,1089,1069,755,1063,746,737,727,717,706,695,683,671,659,649,237,1713,1708,1702,1695,1667,1700,1692,1664,1684,1660,1652,1642,1627,1608,1582,1387,1688,1681,1657,1649,1639,1624,1605,1579,1550,1384,1635,1620,1601,1575,1546,1380,1595,1569,1540,1512,1374,1532,1504,1366,1476,1355,1341,1324,1304,1280,1252,1220,1183,788,1677,1646,1633,1618,1599,1573,1544,1378,1614,1592,1566,1537,1509,1371,1560,1528,1500,1362,1492,1472,1351,1337,1320,1300,1276,1248,1216,1179,784,1588,1558,1526,1498,1360,1521,1489,1469,1348,1461,1333,1316,1296,1272,1244,1212,1175,1141,780,1483,1458,1330,1447,1312,1291,1266,1238,1206,1169,1135,774,1288,1262,1233,1200,1163,1129,1101,768,1229,1195,1157,1122,1094,761,1153,1117,1088,1068,754,1083,1062,745,1047,736,726,716,705,694,682,670,658,648,236,1721,1720,1719,1718,1717,1715,1711,1705,1670,1716,1714,1710,1704,1669,1709,1703,1696,1668,1693,1665,1661,1653,1643,1628,1609,1583,1388,1712,1707,1701,1694,1666,1699,1691,1663,1683,1659,1651,1641,1626,1607,1581,1386,1687,1680,1656,1648,1638,1623,1604,1578,1549,1383,1634,1619,1600,1574,1545,1379,1594,1568,1539,1511,1373,1531,1503,1365,1475,1354,1340,1323,1303,1279,1251,1219,1182,787,1706,1698,1690,1662,1686,1679,1655,1647,1637,1622,1603,1577,1548,1382,1676,1645,1632,1617,1598,1572,1543,1377,1613,1591,1565,1536,1508,1370,1559,1527,1499,1361,1491,1471,1350,1336,1319,1299,1275,1247,1215,1178,783,1674,1630,1612,1590,1564,1535,1507,1369,1587,1557,1525,1497,1359,1520,1488,1468,1347,1460,1332,1315,1295,1271,1243,1211,1174,1140,779,1554,1518,1486,1466,1345,1482,1457,1329,1446,1311,1290,1265,1237,1205,1168,1134,773,1453,1444,1309,1287,1261,1232,1199,1162,1128,1100,767,1258,1228,1194,1156,1121,1093,760,1191,1152,1116,1087,1067,753,1112,1082,1061,744,1057,1046,735,725,715,704,693,681,669,657,647,638,235,1697,1685,1678,1654,1675,1644,1631,1616,1597,1571,1542,1376,1673,1629,1611,1589,1563,1534,1506,1368,1586,1556,1524,1496,1358,1519,1487,1467,1346,1459,1331,1314,1294,1270,1242,1210,1173,1139,778,1610,1585,1555,1523,1495,1357,1553,1517,1485,1465,1344,1481,1456,1328,1445,1310,1289,1264,1236,1204,1167,1133,772,1515,1480,1455,1327,1452,1443,1308,1286,1260,1231,1198,1161,1127,1099,766,1440,1284,1257,1227,1193,1155,1120,1092,759,1225,1190,1151,1115,1086,1066,752,1148,1111,1081,1060,743,1078,1056,1045,734,1041,724,714,703,692,680,668,656,646,637,234,1584,1552,1516,1484,1464,1343,1514,1479,1454,1326,1451,1442,1307,1285,1259,1230,1197,1160,1126,1098,765,1478,1450,1441,1306,1439,1283,1256,1226,1192,1154,1119,1091,758,1436,1255,1224,1189,1150,1114,1085,1065,751,1187,1147,1110,1080,1059,742,1108,1077,1055,1044,733,1052,1040,723,1032,713,702,691,679,667,655,645,636,629,233,1449,1438,1282,1435,1254,1223,1188,1149,1113,1084,1064,750,1222,1186,1146,1109,1079,1058,741,1145,1107,1076,1054,1043,732,1074,1051,1039,722,1037,1031,712,701,690,678,666,654,644,635,628,232,1185,1144,1106,1075,1053,1042,731,1105,1073,1050,1038,721,1049,1036,1030,711,1028,700,689,677,665,653,643,634,627,621,231,1072,1048,1035,1029,710,1034,1027,699,1018,688,676,664,652,642,633,626,620,230,1026,1017,687,675,663,651,641,632,625,619,615,229,662,650,640,631,624,618,614,228,639,630,623,617,613,610,227,622,616,612,609,226,611,608,604,225,603,224,223,222,221,220,219,218,217,216,215,214,29]

end ToroidalSide58Irreducible
end

section
namespace ToroidalSide58Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock5 : gateBlock 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock6 : gateBlock 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock7 : gateBlock 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock8 : gateBlock 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock9 : gateBlock 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock10 : gateBlock 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock11 : gateBlock 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock12 : gateBlock 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock13 : gateBlock 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock14 : gateBlock 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock15 : gateBlock 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock16 : gateBlock 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock17 : gateBlock 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock18 : gateBlock 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock19 : gateBlock 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock20 : gateBlock 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock21 : gateBlock 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock22 : gateBlock 22=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock23 : gateBlock 23=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock24 : gateBlock 24=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock25 : gateBlock 25=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock26 : gateBlock 26=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock27 : gateBlock 27=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock28 : gateBlock 28=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock29 : gateBlock 29=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock30 : gateBlock 30=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock31 : gateBlock 31=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock32 : gateBlock 32=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock33 : gateBlock 33=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock34 : gateBlock 34=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock35 : gateBlock 35=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock36 : gateBlock 36=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock37 : gateBlock 37=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock38 : gateBlock 38=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock39 : gateBlock 39=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock40 : gateBlock 40=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock41 : gateBlock 41=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock42 : gateBlock 42=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock43 : gateBlock 43=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock44 : gateBlock 44=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock45 : gateBlock 45=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock46 : gateBlock 46=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock47 : gateBlock 47=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock48 : gateBlock 48=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock49 : gateBlock 49=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock50 : gateBlock 50=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock51 : gateBlock 51=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock52 : gateBlock 52=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock53 : gateBlock 53=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock54 : gateBlock 54=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock55 : gateBlock 55=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock56 : gateBlock 56=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock57 : gateBlock 57=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock58 : gateBlock 58=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock59 : gateBlock 59=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock60 : gateBlock 60=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock61 : gateBlock 61=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock62 : gateBlock 62=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock63 : gateBlock 63=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock64 : gateBlock 64=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock65 : gateBlock 65=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock66 : gateBlock 66=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock67 : gateBlock 67=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock68 : gateBlock 68=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock69 : gateBlock 69=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock70 : gateBlock 70=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock71 : gateBlock 71=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock72 : gateBlock 72=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock73 : gateBlock 73=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock74 : gateBlock 74=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock75 : gateBlock 75=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock76 : gateBlock 76=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock77 : gateBlock 77=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock78 : gateBlock 78=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock79 : gateBlock 79=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock80 : gateBlock 80=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock81 : gateBlock 81=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock82 : gateBlock 82=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock83 : gateBlock 83=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock84 : gateBlock 84=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock85 : gateBlock 85=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock86 : gateBlock 86=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock87 : gateBlock 87=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock88 : gateBlock 88=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock89 : gateBlock 89=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock90 : gateBlock 90=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock91 : gateBlock 91=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock92 : gateBlock 92=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock93 : gateBlock 93=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock94 : gateBlock 94=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock95 : gateBlock 95=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock96 : gateBlock 96=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock97 : gateBlock 97=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock98 : gateBlock 98=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock99 : gateBlock 99=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock100 : gateBlock 100=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock101 : gateBlock 101=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock102 : gateBlock 102=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock103 : gateBlock 103=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock104 : gateBlock 104=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock105 : gateBlock 105=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock106 : gateBlock 106=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock107 : gateBlock 107=true := by decide +kernel

theorem gateBlocks (b:ℕ) (h:b<108) : gateBlock b=true := by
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
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i<1722:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide58Irreducible
end

section
namespace ToroidalSide58Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 58 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 29 2 0 58

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 58 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=>58 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=58) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=>58 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 29 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide58Irreducible
end

section
namespace ToroidalSide58Irreducible
open ToroidalSide58Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=58 ∧ 0 < width (gateData id).cap 0)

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
    ∃w,w.Perm s ∧ Wins w [58,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=58 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide58Irreducible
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
  change s*f≤(Fintype.card K-s)*u
  have eq := Nat.sub_add_cancel cap
  have prod := congrArg (fun x => x*u) eq
  simp only [Nat.add_mul] at prod
  nlinarith only [b,prod]

end ToroidalSide40Incidence
end

section
namespace ToroidalSide58Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 58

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
        ∀ j < d+1, (hitvec d r A z).getD j 0≤(hist d r).getD j 0 := by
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

end ToroidalSide58Strong
end

section
namespace ToroidalSide58Strong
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

def Reached (r : K→ℕ) : Prop := (∀y,r y ≤ 3) ∧ terminal (hist 3 r)=true

theorem follow (R : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (r : K→ℕ) (cap : ∀y,r y ≤ 3)
    (win : Wins (cols.map (fun i=>(R i).card)) (hist 3 r)) :
    ∃v : K→K, Reached (finish R r cols v) := by
  induction cols generalizing r with
  | nil =>
    have final : finish R r [] (fun _=>0)=r := by funext y; simp [finish,row]
    refine ⟨fun _=>0,?_⟩
    rw [final]
    exact ⟨cap,win⟩
  | cons i tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨w,step⟩ := win
    obtain ⟨z,hz⟩ := choose_offset 3 r (R i) w
    obtain ⟨len,total,box⟩ := physical_hits 3 r (R i) z cap
    obtain ⟨noTop,cont⟩ := step _ len total box hz
    rw [←hist_after 3 r (R i) z] at cont
    obtain ⟨v,h⟩ := ih rest _ (cap_after 3 r (R i) z cap noTop) cont
    exact ⟨Function.update v i z,by rw [finish_cons R r i z tail fresh v]; exact h⟩

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 58 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [58,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 3 (fun _=>0)=[58,0,0,0] := hist_initial 3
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
    (win : Wins sizes [58,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide58Strong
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
      (univ.filter (fun k=>(B k).Nonempty)).card<(univ.filter (fun k=>(A k).Nonempty)).card ∧
      (∀k,(B k).Nonempty→2≤(A i).card→(∀u,(A u).Nonempty→2≤(A u).card)→2≤(B k).card) ∧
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
      (∀i,(A i).Nonempty→2≤(A i).card)→
      (∀i j,i≠j→(A i).Nonempty→(A j).Nonempty→Fintype.card K≤(A i).card*(A j).card)→
      ∃v:K→K,G (load A v)) (A:K→Finset K) (mass:(∑i,(A i).card)=Fintype.card K)
    (two:∀i,(A i).Nonempty→2≤(A i).card) : ∃v:K→K,G (load A v) := by
  classical
  let size (X:K→Finset K):=(univ.filter (fun k=>(X k).Nonempty)).card
  generalize e:size A=s
  induction s using Nat.strong_induction_on generalizing A with
  | h s ih =>
    by_cases stop:∀i j,i≠j→(A i).Nonempty→(A j).Nonempty→Fintype.card K≤(A i).card*(A j).card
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
namespace ToroidalSide58Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide58Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→58 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=>58 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [58,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=58)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) : ∃v:K→K,Reached (load A v) := by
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
  change c.sum=58 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=>58 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=58)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ permitted (r.count 2) (r.count 3) := by
  have result := attained winner A mass two
  obtain ⟨v,cap,ok⟩ := result
  let f := load A v
  let r := (univ.filter (fun y=>2 ≤ f y)).toList.map f
  have cnt (k : ℕ) (lo : 2 ≤ k) (hi : k<4) : r.count k=(hist 3 f).getD k 0 :=
    (body_count f r (List.Perm.refl _) k lo).trans (hist_at 3 f hi).symm
  refine ⟨v,r,List.Perm.refl _,?_,?_⟩
  · intro k hk
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
    have lo := (mem_filter.mp (mem_toList.mp hy)).2
    have hi := cap y
    change 2 ≤ f y at lo
    change f y ≤ 3 at hi
    omega
  · rw [cnt 3 (by decide) (by decide),cnt 2 (by decide) (by decide)]
    exact of_decide_eq_true ok

end ToroidalSide58Irreducible
end

section
namespace ToroidalSide58Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide58Strong
theorem shape58 (A : K→Finset K) (mass : (∑i,(A i).card)=58)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ permitted (r.count 2) (r.count 3) :=
  shape_of_wins winner A mass two
end ToroidalSide58Irreducible
end

section
/-! Horizontal placement for three large columns on a cyclic board.
The pair replacement and singleton completion arguments are adapted from the H3 proof. -/
namespace ToroidalThreeHorizontal
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
private def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card < free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



private theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card < Fintype.card K + 2) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card ≤ 2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne

private theorem finish (T : K → Finset K) (s : Finset K) (light : ∀ i∉s, (T i).card ≤ 1)
    (mass : (∑ y, (T y).card) ≤ Fintype.card K)
    (h₀ : K → K) (ok : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (T i) (h₀ i)) (shift (T j) (h₀ j))) :
    ∃ h : K → K, ∀ i j : K, i≠j → Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
  classical
  have run (u : Finset K) (dis : Disjoint u s) : ∃ h : K → K, ∀ i∈s∪u, ∀ j∈s∪u, i≠j →
      Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
    induction u using Finset.induction_on with
    | empty => exact ⟨h₀,by simpa using ok⟩
    | @insert i u fresh ih =>
      obtain ⟨v,hv⟩ := ih (dis.mono_left (subset_insert _ _))
      have hs : i∉s := disjoint_left.mp dis (mem_insert_self _ _)
      have ni : i∉s∪u := by simp [hs,fresh]
      let used := (s∪u).biUnion (fun j => shift (T j) (v j))
      obtain ⟨z,hz⟩ : ∃ z : K, Disjoint (shift (T i) z) used := by
        by_cases zero : (T i).card=0
        · exact ⟨0,by simp [card_eq_zero.mp zero,shift]⟩
        have one : (T i).card=1 := by have := light i hs;omega
        obtain ⟨a,ha⟩ := card_eq_one.mp one
        have uc : used.card≤∑ j∈s∪u, (T j).card := by
          simpa [used,shift] using (card_biUnion_le (s:=s∪u) (t:=fun j => shift (T j) (v j)))
        have sz := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (s∪u))) (by intros; omega)).trans mass
        rw [sum_insert ni,one] at sz
        obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card
          (show used.card<(univ : Finset K).card by rw [card_univ];omega)
        have geom : a+(q-a)=q := by abel
        exact ⟨q-a,by simpa [ha,shift,geom] using hq⟩
      let h := Function.update v i z
      have new (j) (hj : j∈s∪u) : Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
        have ne : j≠i := fun e => ni (e ▸ hj)
        have subset : shift (T j) (v j) ⊆ used := fun _ hy => mem_biUnion.mpr ⟨j,hj,hy⟩
        simpa [h,Function.update_of_ne ne] using hz.mono_right subset
      have eq : s∪insert i u = insert i (s∪u) := by ext; simp
      rw [eq]
      refine ⟨h,fun j hj l hl ne => ?_⟩
      rcases mem_insert.mp hj with hj'|hj'
      · subst j
        exact new _ ((mem_insert.mp hl).resolve_left ne.symm)
      · rcases mem_insert.mp hl with hl'|hl'
        · subst l; exact (new _ hj').symm
        · have nj : j≠i := fun e => ni (e ▸ hj')
          have nl : l≠i := fun e => ni (e ▸ hl')
          simpa [h,Function.update_of_ne nj,Function.update_of_ne nl] using hv j hj' l hl' ne
  obtain ⟨h,works⟩ := run sᶜ disjoint_compl_left
  exact ⟨h,fun i j => works i (by simp) j (by simp)⟩

private def diffs (B A : Finset K) : Finset K :=
  (B ×ˢ A).image (fun p => p.1-p.2)

private def forbidden (B A Z : Finset K) : Finset K :=
  Z.biUnion (fun z => shift (diffs B A) z)

private theorem cost (B A Z : Finset K) :
    (forbidden B A Z).card ≤ Z.card*(diffs B A).card := by
  classical
  simpa [forbidden,shift] using
    (card_biUnion_le (s:=Z) (t:=fun z => shift (diffs B A) z))

private theorem avoids {A B Z : Finset K} {z w : K}
    (hz : z∉forbidden B A Z) (hw : w∈Z) :
    Disjoint (shift A z) (shift B w) := by
  classical
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨a,ha,ea⟩ := mem_map.mp hy
  obtain ⟨b,hb,eb⟩ := mem_map.mp hy'
  change a+z=y at ea
  change b+w=y at eb
  apply hz
  apply mem_biUnion.mpr
  refine ⟨w,hw,mem_map.mpr ⟨b-a,?_,?_⟩⟩
  · exact mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a)∈B ×ˢ A)
  · change b-a+w=z
    calc
      b-a+w=(b+w)-a := by abel
      _=(a+z)-a := by rw [ea,eb]
      _=z := by abel

private theorem count_diffs (A B : Finset K) (xs : List K)
    (cover : ∀ b∈B, ∀ a∈A, b-a∈xs.toFinset) :
    (diffs B A).card ≤ xs.length := by
  apply (Finset.card_le_card (t:=xs.toFinset) ?_).trans
  · exact List.toFinset_card_le _
  · rintro x hx
    obtain ⟨⟨b,a⟩,hm,rfl⟩ := mem_image.mp hx
    exact cover b (mem_product.mp hm).1 a (mem_product.mp hm).2

private theorem tri_tri (a b c : K) :
    (diffs {a,b,c} {a,b,c}).card ≤ 7 := by
  apply count_diffs _ _ [0,a-b,a-c,b-a,b-c,c-a,c-b]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp

private theorem tri_pair (a b c : K) :
    (diffs {a,b,c} {a,b}).card ≤ 5 := by
  apply count_diffs _ _ [0,a-b,b-a,c-a,c-b]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl <;> simp

private theorem pair_pair (a b : K) :
    (diffs {a,b} {a,b}).card ≤ 3 := by
  apply count_diffs _ _ [0,a-b,b-a]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp

/-- Reserve translates of one shape while avoiding specified offsets. -/
private theorem reserve_shape (A X : Finset K) (nonempty : A.Nonempty) (k : ℕ)
    (budget : ∀ j < k, X.card + j*(diffs A A).card < Fintype.card K) :
    ∃ Z : Finset K, Z.card=k ∧ (∀ z∈Z,z∉X) ∧
      ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (shift A z) (shift A w) := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨Z,cz,clear,sep⟩ := ih (fun j hj => budget j (by omega))
    let bad := X ∪ forbidden A A Z
    have ub : bad.card < Fintype.card K := by
      exact (card_union_le _ _).trans_lt ((Nat.add_le_add_left (cost A A Z) _).trans_lt
        (by simpa [cz] using budget k (Nat.lt_succ_self k)))
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
        (show bad.card < (univ : Finset K).card by simpa using ub)
    have hx : z∉X := fun mem => hz (mem_union_left _ mem)
    have hf : z∉forbidden A A Z := fun mem => hz (mem_union_right _ mem)
    have new (w) (hw : w∈Z) := avoids hf hw
    have fresh : z∉Z := by
      intro hold
      obtain ⟨a,ha⟩ := nonempty
      have hm : a+z∈shift A z := mem_map.mpr ⟨a,ha,rfl⟩
      exact disjoint_left.mp (new z hold) hm hm
    refine ⟨insert z Z,by rw [card_insert_of_notMem fresh,cz],?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|h
      · exact hx
      · exact clear _ h
    · intro w hw u hu ne
      rcases mem_insert.mp hw with ew|hw0
      · subst w
        exact new _ ((mem_insert.mp hu).resolve_left ne.symm)
      · rcases mem_insert.mp hu with eu|hu0
        · subst u
          exact (new _ hw0).symm
        · exact sep _ hw0 _ hu0 ne

/-- The triple rows all use columns a,b,c. The preferred pairs all use a,b.
The remaining pairs may have any spacing. Every other row has at most one mark. -/
theorem pack (S : K → Finset K) (a b c : K) (tr old todo : Finset K)
    (dt : Disjoint tr (old∪todo)) (dp : Disjoint old todo)
    (triples : ∀ i∈tr, S i={a,b,c}) (same : ∀ i∈old, S i={a,b})
    (pairs : ∀ i∈todo, (S i).card=2)
    (light : ∀ i∉tr∪(old∪todo), (S i).card ≤ 1)
    (mass : (∑ i, (S i).card) ≤ Fintype.card K)
    (tr_room : 7*tr.card < Fintype.card K+7)
    (reserve_room : 5*tr.card+3*(old.card+todo.card) < Fintype.card K+3)
    (replace_room : 6*tr.card+2*(old.card+todo.card)+2*todo.card < Fintype.card K+2) :
    ∃ h : K → K, ∀ i j : K, i≠j →
      Disjoint (shift (S i) (h i)) (shift (S j) (h j)) := by
  classical
  let C : Finset K := {a,b,c}
  let A : Finset K := {a,b}
  have hC : C.Nonempty := ⟨a,mem_insert_self _ _⟩
  have hA : A.Nonempty := ⟨a,mem_insert_self _ _⟩
  have cc : C.card ≤ 3 := by
    have e := card_insert_le a ({b,c}:Finset K)
    have f := card_insert_le b ({c}:Finset K)
    simp only [card_singleton] at f
    change ({a,b,c}:Finset K).card ≤ 3
    omega
  obtain ⟨Zt,nt,_,tri_sep⟩ := reserve_shape C ∅ hC tr.card (fun j hj => by
    have d := Nat.mul_le_mul_left j (tri_tri a b c)
    simp only [card_empty,zero_add]
    change j*(diffs {a,b,c} {a,b,c}).card < Fintype.card K
    omega)
  let F := Zt.biUnion (shift C)
  have fcard : F.card ≤ 3*tr.card := by
    have t := card_biUnion_le (s:=Zt) (t:=shift C)
    have sumEq : (∑ z∈Zt, (shift C z).card) = Zt.card*C.card := by simp [shift]
    rw [sumEq,nt] at t
    exact t.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left tr.card cc)
  let X := forbidden C A Zt
  have xc : X.card ≤ 5*tr.card := by
    have bound := (cost C A Zt).trans (Nat.mul_le_mul_left Zt.card (tri_pair a b c))
    simpa [X,nt,Nat.mul_comm] using bound
  obtain ⟨Zp,np,allowed,pair_sep⟩ := reserve_shape A X hA (old.card+todo.card) (fun j hj => by
    have d := Nat.mul_le_mul_left j (pair_pair a b)
    change X.card+j*(diffs {a,b} {a,b}).card < Fintype.card K
    omega)
  have outside (z : K) (hz : z∈Zp) : Disjoint (shift A z) F := by
    apply disjoint_left.mpr
    intro x hx hF
    obtain ⟨w,hw,hw'⟩ := mem_biUnion.mp hF
    exact disjoint_left.mp (avoids (allowed z hz) hw) hx hw'
  let E := Zp.map (Equiv.addRight a).toEmbedding
  have eq_edge (z : K) : edge (b-a) (z+a) = shift A z := by
    rw [← shape a b (z+a)]
    simp [A]
  have ecount : E.card=old.card+todo.card := by simpa [E] using np
  have esep : ∀ z∈E, ∀ w∈E, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w) := by
    intro z hz w hw ne
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    change Disjoint (edge _ (u+a)) (edge _ (v+a))
    rw [eq_edge,eq_edge]
    exact pair_sep _ hu _ hv (fun e => ne (e ▸ rfl))
  have eavoid : ∀ z∈E, Disjoint (edge (b-a) z) F := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    change Disjoint (edge _ (u+a)) F
    rw [eq_edge]
    exact outside _ hu
  obtain ⟨hp,hpF,hpp⟩ := replace_pairs S a b old todo dp same pairs F E ecount esep eavoid
    (by omega)
  let e : tr ≃ Zt := Finset.equivOfCardEq nt.symm
  let ht (i : K) := if hi : i∈tr then (e ⟨i,hi⟩).val else 0
  have htz (i) (hi : i∈tr) : ht i∈Zt := by simpa [ht,hi] using (e ⟨i,hi⟩).property
  have subset (i) (hi : i∈tr) : shift (S i) (ht i) ⊆ F := by
    rw [triples i hi]
    exact fun x hx => mem_biUnion.mpr ⟨ht i,htz i hi,hx⟩
  let h (i : K) := if i∈tr then ht i else hp i
  apply finish S _ light mass h
  intro i hi j hj ne
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · simp only [h,if_pos hi,if_pos hj,triples i hi,triples j hj]
    apply tri_sep _ (htz _ hi) _ (htz _ hj)
    intro eq
    have ev : (e ⟨i,hi⟩).val=(e ⟨j,hj⟩).val := by simpa [ht,hi,hj] using eq
    exact ne (congrArg Subtype.val (e.injective (Subtype.ext ev)))
  · have notj : j∉tr := fun mem => disjoint_left.mp dt mem hj
    simpa [h,hi,notj] using (hpF j hj).symm.mono_left (subset _ hi)
  · have noti : i∉tr := fun mem => disjoint_left.mp dt mem hi
    simpa [h,noti,hj] using (hpF i hi).mono_right (subset _ hj)
  · have noti : i∉tr := fun mem => disjoint_left.mp dt mem hi
    have notj : j∉tr := fun mem => disjoint_left.mp dt mem hj
    simpa [h,noti,notj] using hpp _ hi _ hj ne

end ToroidalThreeHorizontal
end

section
namespace ShufflePrime.Difference

variable {V K : Type*} [AddCommMonoid V] [CommRing K]
def delta (h : V) (f : V → K) (x : V) : K := f (x+h) - f x

/-- All mixed forward differences of the specified order vanish. -/
def vanishes : Nat → (V → K) → Prop
  | 0, f => ∀ x, f x=0
  | n+1, f => ∀ h, vanishes n (delta h f)

theorem zero (n : Nat) : vanishes n (fun _ : V => (0 : K)) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro h; change vanishes n (fun _ : V => (0:K)-0); simpa using ih

private theorem plus {n : Nat} {f g : V → K} (hf : vanishes n f) (hg : vanishes n g) :
    vanishes n (fun x => f x+g x) := by
  induction n generalizing f g with
  | zero => intro x; change f x+g x=0; rw [hf x,hg x,add_zero]
  | succ n ih =>
    intro h
    have e : delta h (fun x => f x+g x) = fun x => delta h f x+delta h g x := by
      funext x; unfold delta; ring
    rw [e]
    exact ih (hf h) (hg h)

private theorem scale (b : K) {n : Nat} {f : V → K} (hf : vanishes n f) :
    vanishes n (fun x => b*f x) := by
  induction n generalizing f with
  | zero => intro x; change b*f x=0; rw [hf x,mul_zero]
  | succ n ih =>
    intro h
    have e : delta h (fun x => b*f x) = fun x => b*delta h f x := by
      funext x; unfold delta; ring
    rw [e]
    exact ih (hf h)

private theorem affine (l : V →+ K) (a : K) {n : Nat} {f : V → K} (hf : vanishes n f) :
    vanishes (n+1) (fun x => (l x+a)*f x) := by
  induction n generalizing a f with
  | zero =>
    intro h x
    simp [delta,hf x,hf (x+h)]
  | succ n ih =>
    intro h
    have e : delta h (fun x => (l x+a)*f x) =
        fun x => (l x+(a+l h))*delta h f x + l h*f x := by
      funext x; simp only [delta,map_add]; ring
    rw [e]
    exact plus (ih (a:=a+l h) (hf h)) (scale (l h) hf)

/-- A common list of linear parts with two choices of constant term. -/
structure Factor (V K : Type*) [AddCommMonoid V] [CommRing K] where
  linear : V →+ K
  a : K
  b : K

def product (right : Bool) : List (Factor V K) → V → K
  | [], _ => 1
  | q::qs, x => (q.linear x + (if right then q.b else q.a)) * product right qs x

theorem above (side : Bool) (fs : List (Factor V K)) :
    vanishes (fs.length+1) (product side fs) := by
  induction fs with
  | nil => intro h x; exact sub_self _
  | cons q fs ih => exact affine q.linear _ ih

theorem transfer (fs : List (Factor V K)) :
    vanishes fs.length (fun x => product false fs x - product true fs x) := by
  induction fs with
  | nil => intro x; exact sub_self _
  | cons q fs ih =>
    have e : (fun x => product false (q::fs) x-product true (q::fs) x) =
        fun x => (q.linear x+q.a)*(product false fs x-product true fs x) +
          (q.a-q.b)*product true fs x := by
      funext x; simp only [product, Bool.false_eq_true,if_false,if_true]; ring
    rw [e]
    exact plus (affine q.linear q.a ih) (scale (q.a-q.b) (above true fs))

end ShufflePrime.Difference
end

section
namespace ShufflePrime.Difference
variable {V K : Type*} [AddCommMonoid V] [Field K]

structure Axis (V : Type*) where
  dir : V
  degree : Nat
  special : Nat
  within : special ≤ degree

def order : List (Axis V) → Nat
  | [] => 0
  | a::rest => a.degree + order rest

def test : List (Axis V) → (V → K) → V → K
  | [], f => f
  | a::rest, f => (fwdDiff a.dir)^[a.degree] (test rest f)

/-- On the integer grid there is at most one nonzero value, of amplitude c. -/
def spike : List (Axis V) → (V → K) → V → K → Prop
  | [], f, x, c => f x=c
  | a::rest, f, x, c => ∀ k ≤ a.degree, spike rest f (x+k • a.dir) (if k=a.special then c else 0)

private theorem consume (v : V) (m d : Nat) (f : V → K) (hf : vanishes (m+d) f) :
    vanishes m ((fwdDiff v)^[d] f) := by
  induction d generalizing f with
  | zero => exact hf
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih (fwdDiff v f) (hf v)

private theorem consumes (axes : List (Axis V)) (m : Nat) (f : V → K)
    (hf : vanishes (m+order axes) f) : vanishes m (test axes f) := by
  induction axes generalizing m with
  | nil => exact hf
  | cons a rest ih =>
    apply consume a.dir m a.degree
    apply ih
    simpa only [order,Nat.add_assoc] using hf

def factor (a : Axis V) (K : Type*) [Field K] : K :=
  ((-1 : K)^(a.degree-a.special)) * (a.degree.choose a.special : K)

def amplitude (K : Type*) [Field K] : List (Axis V) → K
  | [] => 1
  | a::rest => factor a K * amplitude K rest

theorem test_spike (axes : List (Axis V)) (f : V → K) (x : V) (c : K) (h : spike axes f x c) :
    test axes f x = amplitude K axes * c := by
  induction axes generalizing x c with
  | nil => simpa only [test,amplitude,one_mul,spike] using h
  | cons a rest ih =>
    change ((fwdDiff a.dir)^[a.degree] (test rest f)) x = _
    rw [fwdDiff_iter_eq_sum_shift]
    rw [Finset.sum_eq_single a.special]
    · rw [ih _ _ (h a.special a.within)]
      simp [factor,amplitude,zsmul_eq_mul,mul_assoc]
    · intro k hk hn
      rw [ih _ _ (h k (by simpa using hk))]
      simp [hn]
    · intro no
      exact False.elim (no (Finset.mem_range.mpr (by have := a.within; omega)))

theorem special_zero (axes : List (Axis V)) (f : V → K) (x : V) (c : K)
    (onlyOne : spike axes f x c) (hf : vanishes (order axes) f)
    (units : amplitude K axes ≠ 0) : c=0 := by
  have hz := consumes axes 0 f (by simpa only [Nat.zero_add] using hf)
  have e := (test_spike axes f x c onlyOne).symm.trans (hz x)
  exact (mul_eq_zero.mp e).resolve_left units

theorem prime_factors {p : Nat} [Fact p.Prime] (axes : List (Axis V))
    (bound : ∀ a ∈ axes, a.degree < p) : amplitude (ZMod p) axes ≠ 0 := by
  induction axes with
  | nil => exact one_ne_zero
  | cons a rest ih =>
    change factor a (ZMod p) * amplitude (ZMod p) rest ≠ 0
    apply mul_ne_zero _ (ih (fun b hb => bound b (List.mem_cons_of_mem a hb)))
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hp : p.Prime := Fact.out
    have cop := hp.coprime_choose_of_lt (bound a (List.mem_cons_self)) a.within
    exact fun h => (hp.coprime_iff_not_dvd.mp cop) ((ZMod.natCast_eq_zero_iff _ _).mp h)
end ShufflePrime.Difference
end

section
namespace ShufflePrime.Difference
variable {I K : Type*} [DecidableEq I] [Field K]

def direction (i : I) : I → Nat := fun j => if j=i then 1 else 0

def axesOf (ids : List I) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) : List (Axis (I→Nat)) :=
  ids.map (fun i => ⟨direction i,d i,u i,hu i⟩)

theorem box_order (ids : List I) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) :
    order (axesOf ids d u hu) = (ids.map d).sum := by
  induction ids with
  | nil => rfl
  | cons i l ih => exact congrArg (d i+·) ih

def agreesOn (ids : List I) (x u : I → Nat) := ∀ i ∈ ids, x i = u i

theorem box_spike (ids : List I) (nd : ids.Nodup) (d u : I → Nat) (hu : ∀ i, u i ≤ d i)
    (f : (I → Nat) → K) (origin : I → Nat) (c : K) (fresh : ∀ i ∈ ids, origin i=0)
    (values : ∀ t, (∀ i ∈ ids, t i ≤ d i) → (∀ i ∉ ids, t i=origin i) →
      f t = (@ite _ (agreesOn ids t u) (Classical.propDecidable _) c 0)) :
    spike (axesOf ids d u hu) f origin c := by
  classical
  induction ids generalizing origin c with
  | nil =>
    have eq := values origin (by simp) (by simp)
    simpa [spike,axesOf,agreesOn] using eq
  | cons i rest ih =>
    obtain ⟨away,nd'⟩ := List.nodup_cons.mp nd
    intro k hk
    let next := origin + k • direction i
    have same (j : I) (hj : j ≠ i) : next j=origin j := by simp [next, direction, hj]
    have selected : next i=k := by simp [next,direction, fresh i List.mem_cons_self]
    apply ih nd' next (if k=u i then c else 0)
    · intro j hj
      rw [same j (by intro e; exact away (e ▸ hj))]
      exact fresh j (List.mem_cons_of_mem i hj)
    · intro t small outside
      have index : t i=k := (outside i away).trans selected
      have within : ∀ j ∈ i::rest, t j ≤ d j := by
        intro j h
        rcases List.mem_cons.mp h with rfl|later
        · exact index ▸ hk
        · exact small j later
      have agree : ∀ j ∉ i::rest, t j=origin j := by
        intro j hj
        have ne : j ≠ i := fun e => hj (List.mem_cons.mpr (Or.inl e))
        have hr : j ∉ rest := fun m => hj (List.mem_cons_of_mem i m)
        exact (outside j hr).trans (same j ne)
      rw [values t within agree]
      by_cases ek : k=u i <;> by_cases tail : agreesOn rest t u
      all_goals simp_all [agreesOn]

theorem box_nonzero {p : Nat} [Fact p.Prime] (ids : List I) (nd : ids.Nodup)
    (full : ∀ i, i∈ids) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) (bound : ∀ i, d i < p)
    (f : (I→Nat) → ZMod p) (c : ZMod p)
    (values : ∀ t, (∀ i, t i ≤ d i) → f t=(@ite _ (t=u) (Classical.propDecidable _) c 0))
    (kill : vanishes (ids.map d).sum f) : c=0 := by
  classical
  let axes := axesOf ids d u hu
  apply special_zero axes f 0 c
  · apply box_spike ids nd d u hu f 0 c (by simp)
    intro t within _
    have eq : agreesOn ids t u ↔ t=u := ⟨fun h => funext (fun i => h i (full i)),by rintro rfl; simp [agreesOn]⟩
    simpa only [eq] using values t (fun i => within i (full i))
  · simpa only [axes,box_order] using kill
  · apply prime_factors
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact bound i

end ShufflePrime.Difference
end

section
namespace ShufflePrime.Tiles

structure Tile where
  start : Nat
  width : Nat

def separated (a b : Tile) : Prop := a.start+a.width ≤ b.start ∨ b.start+b.width < a.start

def volume (ts : List Tile) : Nat := (ts.map Tile.width).sum

def covers : List Tile → Finset Nat
  | [] => ∅
  | a::ts => Finset.Ico a.start (a.start+a.width) ∪ covers ts

theorem mem_covers (ts : List Tile) (k : Nat) :
    k ∈ covers ts ↔ ∃ a ∈ ts, a.start ≤ k ∧ k < a.start+a.width := by
  induction ts with
  | nil => simp [covers]
  | cons a ts ih =>
    simp only [covers,Finset.mem_union,Finset.mem_Ico,ih,List.mem_cons]
    constructor
    · rintro (h|⟨b,hb,eq⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr hb,eq⟩
    · rintro ⟨b,rfl|hb,eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨b,hb,eq⟩

private theorem card (ts : List Tile) (h : ts.Pairwise separated) : (covers ts).card = volume ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have hh := List.pairwise_cons.mp h
    have ds : Disjoint (Finset.Ico a.start (a.start+a.width)) (covers ts) := by
      apply Finset.disjoint_left.mpr
      intro k hk hrest
      obtain ⟨l,r⟩ := Finset.mem_Ico.mp hk
      obtain ⟨b,hb,lo,hi⟩ := (mem_covers ts k).mp hrest
      rcases hh.1 b hb with h|h <;> omega
    rw [covers,Finset.card_union_of_disjoint ds,ih hh.2,Nat.card_Ico]
    simp [volume]

def aligned : Nat → List Tile → Prop
  | _, [] => True
  | lo, a::ts => a.start=lo ∧ aligned (lo+a.width) ts

theorem unique (ts : List Tile) (lo : Nat) (h : ts.Pairwise separated)
    (pos : ∀ a ∈ ts, 0 < a.width)
    (fits : ∀ a ∈ ts, lo ≤ a.start ∧ a.start+a.width ≤ lo+volume ts) : aligned lo ts := by
  induction ts generalizing lo with
  | nil => trivial
  | cons a ts ih =>
    have hh := List.pairwise_cons.mp h
    have cover : covers (a::ts) = Finset.Ico lo (lo+volume (a::ts)) := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        obtain ⟨b,hb,l,r⟩ := (mem_covers _ _).mp hk
        have := fits b hb
        exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      · rw [card _ h,Nat.card_Ico]; omega
    have headFit := fits a List.mem_cons_self
    have start : a.start=lo := by
      by_contra ne
      have e : a.start-1 ∈ covers (a::ts) := by
        rw [cover]; exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      obtain ⟨b,hb,l,r⟩ := (mem_covers _ _).mp e
      rcases List.mem_cons.mp hb with eq|later
      · subst b; omega
      · rcases hh.1 b later with z|z <;> omega
    refine ⟨start,ih (lo+a.width) hh.2 (fun b hb => pos b (List.mem_cons_of_mem a hb)) ?_⟩
    intro b hb
    have input := fits b (List.mem_cons_of_mem a hb)
    have width : volume (a::ts) = a.width+volume ts := rfl
    rcases hh.1 b hb with first|second
    · constructor <;> omega
    · omega

end ShufflePrime.Tiles
end

section
namespace ShufflePrime.Layout
variable {I : Type*} [DecidableEq I]

def total (w : I→Nat) (ids : List I) := (ids.map w).sum

def before (w : I→Nat) : List I → I → Nat
  | [], _ => 0
  | i::ids, j => if j=i then 0 else w i+before w ids j

def tiles (w t : I→Nat) (ids : List I) : List Tiles.Tile :=
  ids.map fun i => ⟨t i,w i⟩

theorem bound (w : I→Nat) (ids : List I) (i : I) (hi : i∈ids) :
    before w ids i + w i ≤ total w ids := by
  induction ids with
  | nil => simp at hi
  | cons j ids ih =>
    rcases List.mem_cons.mp hi with eq|later
    · subst i; simp [before,total]
    · by_cases eq : i=j
      · subst i; simp [before,total]
      · rw [before,if_neg eq]
        have z := ih later
        change _ ≤ w j+total w ids
        omega

theorem aligned_iff (w t : I→Nat) (ids : List I) (nd : ids.Nodup) (lo : Nat) :
    Tiles.aligned lo (tiles w t ids) ↔ ∀ i ∈ ids, t i=lo+before w ids i := by
  induction ids generalizing lo with
  | nil => simp [tiles,Tiles.aligned]
  | cons i ids ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    change (t i=lo ∧ Tiles.aligned (lo+w i) (tiles w t ids)) ↔ _
    rw [ih nd' (lo+w i)]
    simp only [List.forall_mem_cons, before,if_pos rfl,Nat.add_zero]
    constructor
    · rintro ⟨head,tail⟩
      refine ⟨head,?_⟩
      intro j hj
      have ne : j≠i := by intro e; exact ni (e ▸ hj)
      simpa [ne,Nat.add_assoc] using tail j hj
    · rintro ⟨head,tail⟩
      refine ⟨head,?_⟩
      intro j hj
      have ne : j≠i := by intro e; exact ni (e ▸ hj)
      simpa [ne,Nat.add_assoc] using tail j hj

theorem aligned_sep (ts : List Tiles.Tile) (lo : Nat) (h : Tiles.aligned lo ts) :
    ts.Pairwise Tiles.separated ∧ ∀ a∈ts, lo ≤ a.start := by
  induction ts generalizing lo with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨eq,tail⟩ := h
    obtain ⟨pairs,lower⟩ := ih _ tail
    refine ⟨List.pairwise_cons.mpr ⟨?_,pairs⟩,?_⟩
    · intro b hb; exact Or.inl (eq ▸ lower b hb)
    · intro b hb; rcases List.mem_cons.mp hb with rfl|later
      · omega
      · have := lower b later; omega

theorem numbered (w t : I→Nat) (ids : List I) (nd : ids.Nodup)
    (pos : ∀ i ∈ ids, 0 < w i) (fit : ∀ i ∈ ids, t i+w i ≤ total w ids) :
    (tiles w t ids).Pairwise Tiles.separated ↔ ∀ i∈ids, t i=before w ids i := by
  have aligned := aligned_iff w t ids nd 0
  simp only [Nat.zero_add] at aligned
  constructor
  · intro pairs
    apply aligned.mp
    apply Tiles.unique _ _ pairs
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact pos i hi
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      refine ⟨Nat.zero_le _,?_⟩
      simpa [Tiles.volume,tiles,total,Function.comp_def] using fit i hi
  · intro h
    exact (aligned_sep _ _ (aligned.mpr h)).1

end ShufflePrime.Layout
end

section
namespace ShufflePrime.Packing
open Difference Layout
variable {I : Type*} [DecidableEq I] {p : Nat} [Fact p.Prime]

def form (i j : I) : (I → Nat) →+ ZMod p where
  toFun x := (x j : ZMod p) - (x i : ZMod p)
  map_zero' := by simp
  map_add' x y := by simp; ring

def block (w : I → Nat) (bad : I → I → List (ZMod p)) (i j : I) :
    List (Factor (I→Nat) (ZMod p)) :=
  (List.range (w i + w j)).map (fun (k : Nat) => ⟨form i j, -((bad i j)[k]?.getD 0), (w j : ZMod p)-k⟩)

def factors (w : I → Nat) (bad : I → I → List (ZMod p)) : List I → List (Factor (I→Nat) (ZMod p))
  | [] => []
  | i::ids => (ids.flatMap (block w bad i)) ++ factors w bad ids

private theorem length_first (w : I→Nat) (bad : I → I → List (ZMod p)) (i : I) (ids : List I) :
    (ids.flatMap (block w bad i)).length = ids.length*w i + total w ids := by
  induction ids with
  | nil => simp [total]
  | cons j ids ih =>
    simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,block,List.length_map,List.length_range]
    change _ = (ids.length+1)*w i + (w j+total w ids)
    ring

private theorem length_factors (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    (factors w bad ids).length + total w ids = ids.length * total w ids := by
  induction ids with
  | nil => simp [factors,total]
  | cons i ids ih =>
    rw [factors,List.length_append,length_first]
    change ids.length*w i+total w ids + (factors w bad ids).length + (w i+total w ids) =
      (ids.length+1)*(w i+total w ids)
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,← ih]
    omega

private theorem degree_sum (w : I→Nat) (ids : List I) (S : Nat) (hs : ∀ i∈ids, w i ≤ S) :
    (ids.map (fun i => S - w i)).sum + total w ids = ids.length * S := by
  induction ids with
  | nil => simp [factors,total]
  | cons i ids ih =>
    specialize ih (fun j hj => hs j (List.mem_cons_of_mem i hj))
    have hi := hs i List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    change _ + (w i + total w ids) = _
    omega

theorem number_of_factors (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    (factors w bad ids).length = (ids.map (fun i => total w ids - w i)).sum := by
  apply Nat.add_right_cancel (m:=total w ids)
  rw [length_factors, degree_sum]
  intro i hi; have h := bound w ids i hi; omega

def evalFactor (right : Bool) (x : I→Nat) (q : Factor (I→Nat) (ZMod p)) :=
  q.linear x + if right then q.b else q.a

private theorem nonzero_product (right : Bool) (x : I→Nat) (fs : List (Factor (I→Nat) (ZMod p))) :
    product right fs x ≠ 0 ↔ ∀ q∈fs, evalFactor right x q≠0 := by
  induction fs with
  | nil => simp [product]
  | cons q fs ih =>
    simp only [product,mul_ne_zero_iff,ih,List.forall_mem_cons,evalFactor]

theorem blocks_iff (right : Bool) (x : I→Nat) (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    product right (factors w bad ids) x ≠ 0 ↔ ids.Pairwise
      (fun i j => ∀ k < w i+w j, (form (p:=p) i j x +
        (if right then (w j : ZMod p)-k else -((bad i j)[k]?.getD 0)))≠0) := by
  rw [nonzero_product]
  induction ids with
  | nil => simp [factors]
  | cons i ids ih =>
    simp only [factors,List.forall_mem_append,List.pairwise_cons]
    rw [← ih]
    apply and_congr_left
    intro _
    constructor
    · intro h j hj k hk
      apply h ⟨form i j, -((bad i j)[k]?.getD 0), (w j : ZMod p)-(k : ZMod p)⟩
      exact List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩
    · intro h q hq
      obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      exact h j hj k (List.mem_range.mp hk)

private theorem residue_ok (tj ti wj k S wi : Nat) (hb : tj+wj ≤ S) (ha : ti+wi ≤ S)
    (hk : k < wi+wj) (hs : S < p) :
    ((tj : ZMod p) - ti + ((wj : ZMod p) - k) = 0) ↔ tj+wj=ti+k := by
  let z : Int := (tj : Int) - ti + (wj-k)
  have equiv : ((tj : ZMod p) - ti + ((wj : ZMod p)-k)=0) ↔ (z : ZMod p)=0 := by simp [z]
  rw [equiv,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro div
    have small : |z| < (p : Int) := by rw [abs_lt]; dsimp [z]; omega
    have := Int.eq_zero_of_abs_lt_dvd div small
    dsimp [z] at this; omega
  · intro eq
    have ez : z=0 := by dsimp [z]; omega
    simp [ez]

theorem auxiliary_iff (x : I→Nat) (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I)
    (hs : total w ids < p) (fit : ∀ i ∈ ids, x i+w i ≤ total w ids) :
    product true (factors w bad ids) x ≠ 0 ↔ (tiles w x ids).Pairwise Tiles.separated := by
  rw [blocks_iff,tiles,List.pairwise_map]
  apply List.Pairwise.iff_of_mem
  intro i j hi hj
  change (∀ k < w i + w j, (form (p:=p) i j x + ((w j : ZMod p)-(k:ZMod p)))≠0) ↔
    x i+w i ≤ x j ∨ x j+w j < x i
  constructor
  · intro all
    by_contra! neither
    let k := x j+w j-x i
    have hk : k < w i+w j := by dsimp [k]; omega
    apply all k hk
    apply (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mpr
    dsimp [k]; omega
  · intro sep k hk hz
    have eq := (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mp hz
    omega

end ShufflePrime.Packing
end

section
namespace ShufflePrime.Packing
open Difference Layout
variable {I : Type*} [DecidableEq I] {p : Nat} [Fact p.Prime]

theorem exists_eval (ids : List I) (nd : ids.Nodup) (full : ∀ i, i ∈ ids)
    (w : I→Nat) (pos : ∀ i, 0 < w i) (hs : total w ids < p) (bad : I→I→List (ZMod p)) :
    ∃ t : I→Nat, product false (factors w bad ids) t ≠ 0 := by
  classical
  let S := total w ids
  let d := fun i => S-w i
  let u := before w ids
  let F := factors w bad ids
  have hfit (i : I) : u i+w i ≤ S := bound w ids i (full i)
  have hu (i : I) : u i ≤ d i := by have := hfit i; dsimp [d]; omega
  have hb (i : I) : d i < p := (Nat.sub_le _ _).trans_lt hs
  have unique (t : I→Nat) (small : ∀ i, t i ≤ d i) : product true F t≠0 ↔ t=u := by
    have fits (i : I) (_ : i∈ids) : t i+w i ≤ total w ids := by
      have h := small i; have := hfit i; change t i ≤ total w ids-w i at h
      change u i+w i ≤ total w ids at this; omega
    rw [show F=factors w bad ids by rfl,auxiliary_iff t w bad ids hs fits,
      numbered w t ids nd (fun i _ => pos i) fits]
    exact ⟨fun h => funext (fun i => h i (full i)), by rintro rfl; intro i _; rfl⟩
  have anchor := (unique u hu).mpr rfl
  by_contra! allzero
  have grade : vanishes (ids.map d).sum (fun x => product false F x-product true F x) := by
    rw [show (ids.map d).sum=F.length from (number_of_factors w bad ids).symm]
    exact transfer F
  have out := box_nonzero ids nd full d u hu hb
    (fun x => product false F x-product true F x) (-product true F u) (by
      intro t small
      rw [show product false F t=0 from allzero t,zero_sub]
      by_cases e : t=u
      · simp [e]
      · have off : product true F t=0 := by
          by_contra hn; exact e ((unique t small).mp hn)
        simp [e,off]) grade
  exact anchor (neg_eq_zero.mp out)

noncomputable def differences (R : I → Finset (ZMod p)) (i j : I) :=
  (R i).toList.flatMap fun a => (R j).toList.map (fun b => a-b)

private theorem length_diffs (R : I → Finset (ZMod p)) (i j : I) :
    (differences R i j).length = (R i).card * (R j).card := by
  simp [differences,List.length_flatMap]

private theorem has_diff (R : I → Finset (ZMod p)) {i j : I} {a b : ZMod p}
    (ha : a∈R i) (hb : b∈R j) : a-b∈differences R i j := by
  exact List.mem_flatMap.mpr ⟨a,Finset.mem_toList.mpr ha,List.mem_map.mpr ⟨b,Finset.mem_toList.mpr hb,rfl⟩⟩

theorem pack (ids : List I) (nd : ids.Nodup) (full : ∀ i, i∈ids)
    (R : I → Finset (ZMod p)) (w : I→Nat) (pos : ∀ i, 0 < w i)
    (hs : total w ids < p) (enough : ∀ i j, i≠j → (R i).card * (R j).card ≤ w i + w j) :
    ∃ t : I → ZMod p, ∀ i j, i≠j → ∀ a∈R i, ∀ b∈R j, a+t i ≠ b+t j := by
  obtain ⟨x,hx⟩ := exists_eval ids nd full w pos hs (differences R)
  let t : I → ZMod p := fun i => x i
  let clean := fun i j => ∀ a∈R i, ∀ b∈R j, a+t i ≠ b+t j
  have pairs : ids.Pairwise clean := by
    have h := (blocks_iff false x w (differences R) ids).mp hx
    apply List.Pairwise.imp₂ _ h nd
    intro i j all ne a ha b hb clash
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp (has_diff R ha hb)
    have le : k < w i+w j := hk.trans_le ((length_diffs R i j) ▸ enough i j ne)
    have hit := all k le
    simp only [Bool.false_eq_true,if_false,List.getElem?_eq_getElem hk,Option.getD_some] at hit
    apply hit
    change (t j-t i) + -(differences R i j)[k] = 0
    rw [e]
    have eq : t j-t i = a-b := by
      apply (sub_eq_sub_iff_add_eq_add).2
      calc
        t j + b = b+t j := add_comm _ _
        _ = a+t i := clash.symm
    rw [eq,add_neg_cancel]
  refine ⟨t,?_⟩
  intro i j ne
  letI : Std.Symm clean := ⟨fun _ _ h b hb a ha => (h a ha b hb).symm⟩
  exact pairs.forall (full i) (full j) ne

end ShufflePrime.Packing
end

section
namespace ShufflePrime.Packing
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- Unrestricted offsets with positive weights and arbitrary forbidden differences. -/
private theorem free_pos (w : I→ℕ) (pos : ∀i,0 < w i) (room : (∑i,w i) < p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p, ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let ids := (univ : Finset I).toList
  let bad (i j : I) := (D i j).toList
  have nd : ids.Nodup := nodup_toList _
  have full (i : I) : i∈ids := by simp [ids]
  have total : Layout.total w ids = ∑i,w i := by
    rw [Layout.total,←List.sum_toFinset _ nd]; simp [ids]
  obtain ⟨x,hx⟩ := exists_eval ids nd full w pos (total ▸ room) bad
  let t (i : I) : ZMod p := x i
  let clean (i j : I) := t j-t i∉D i j
  have pairs : ids.Pairwise clean := by
    apply List.Pairwise.imp₂ _ ((blocks_iff false x w bad ids).mp hx) nd
    intro i j all ne hit
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp (show t j-t i∈bad i j from mem_toList.mpr hit)
    have cap : (bad i j).length ≤ w i+w j := by simpa [bad] using cost i j ne
    have avoid := all k (hk.trans_le cap)
    simp only [Bool.false_eq_true,if_false,List.getElem?_eq_getElem hk,Option.getD_some] at avoid
    apply avoid
    change (t j-t i) + -(bad i j)[k] = 0
    rw [e,add_neg_cancel]
  refine ⟨t,?_⟩
  let _ : Std.Symm clean := ⟨fun i j ok clash=> ok (by simpa using rev j i _ clash)⟩
  exact fun i j ne=> pairs.forall (full i) (full j) ne

/-- Zero-weight vertices do not constrain each other. Each excludes at most
the total positive weight when it is added after the positive vertices. -/
private theorem free (w : I→ℕ) (room : (∑i,w i) < p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p, ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let P := {i : I // 0 < w i}
  have mass : (∑j:P,w j.val)≤∑i,w i := by
    have eq := Fintype.sum_subtype_add_sum_subtype (fun i : I=>0 < w i) w
    dsimp only [P]
    rw [←eq]
    exact Nat.le_add_right _ _
  obtain ⟨t,ok⟩ := free_pos (fun j:P=> w j.val) (fun j=> j.property) (mass.trans_lt room)
    (fun a b:P=> D a.val b.val) (fun i j ne=> cost _ _ (fun eq=> ne (Subtype.ext eq)))
    (fun i j=> rev i.val j.val)
  let ban (i : I) := (univ : Finset P).biUnion (fun j=>(D j.val i).image (fun d=> t j+d))
  have fresh (i : I) (z:w i=0) : ∃x : ZMod p,x∉ban i := by
    have cnt : (ban i).card ≤ ∑j:P,w j.val := by
      refine (card_biUnion_le).trans (sum_le_sum (fun j _=>?_))
      have ne : j.val≠i := fun eq=> by have := j.property; rw [eq,z] at this; omega
      exact card_image_le.trans (by simpa [z] using cost _ _ ne)
    obtain ⟨x,_,no⟩ := exists_mem_notMem_of_card_lt_card
      (show (ban i).card < (univ : Finset (ZMod p)).card by simpa only [card_univ,ZMod.card] using cnt.trans_lt (mass.trans_lt room))
    exact ⟨x,no⟩
  let u (i : I) : ZMod p := if hp:0 < w i then t ⟨i,hp⟩ else (fresh i (by omega)).choose
  have atP (i : I) (hp : 0 < w i) : u i=t ⟨i,hp⟩ := by simp [u,hp]
  have atZ (i : I) (hp : ¬0 < w i) : u i∉ban i := by
    simpa [u,hp] using (fresh i (by omega)).choose_spec
  have cross (i j : I) (hi : 0 < w i) (hj : ¬0 < w j) : u j-u i∉D i j := by
    intro hit
    apply atZ j hj
    apply mem_biUnion.mpr
    refine ⟨⟨i,hi⟩,mem_univ _,mem_image.mpr ⟨u j-u i,hit,?_⟩⟩
    rw [←atP i hi]; abel
  refine ⟨u,fun i j ne=>?_⟩
  by_cases hi : 0 < w i <;> by_cases hj : 0 < w j
  · rw [atP i hi,atP j hj]
    exact ok _ _ (fun eq=> ne (congrArg Subtype.val eq))
  · exact cross i j hi hj
  · exact fun hit=> cross j i hj hi (by simpa using rev i j _ hit)
  · have lim := cost i j ne
    have zero : D i j=∅ := card_eq_zero.mp (by omega)
    simp [zero]

/-- A forbidden set for an individual offset is a difference constraint with
one extra vertex. Give that vertex all spare weight and then place it at zero. -/
private theorem lists_symm (w : I→ℕ) (B : I→Finset (ZMod p))
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i) < p)
    (one : ∀i,(B i).card+((∑j,w j)-w i) < p)
    (two : ∀i j,i≠j→(D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p,(∀i,t i∉B i) ∧ ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let m := p-1-(∑i,w i)
  let W : Option I→ℕ := fun i => i.elim m w
  let F : Option I→Option I→Finset (ZMod p)
    | none, none => ∅
    | none, some i => B i
    | some i, none => (B i).image Neg.neg
    | some i, some j => D i j
  have budget : (∑i,W i) < p := by
    rw [Fintype.sum_option]
    change m+(∑i,w i) < p
    dsimp [m]; omega
  have unary (i : I) : (B i).card ≤ m+w i := by
    have hi : w i≤∑j,w j := single_le_sum (f:=w) (fun _ _=> Nat.zero_le _) (mem_univ i)
    have := one i; dsimp [m]; omega
  have cap (i j : Option I) (ne:i≠j) : (F i j).card ≤ W i+W j := by
    cases i with
    | none =>
      cases j with
      | none => exact (ne rfl).elim
      | some j => exact unary j
    | some i =>
      cases j with
      | none =>
        change ((B i).image Neg.neg).card ≤ w i+m
        exact card_image_le.trans (by simpa only [Nat.add_comm] using unary i)
      | some j => exact two i j (fun eq=> ne (congrArg some eq))
  have swap (i j : Option I) (x : ZMod p) (hx:x∈F i j) : -x∈F j i := by
    cases i with
    | none =>
      cases j with
      | none => exact (notMem_empty _ hx).elim
      | some j => exact mem_image_of_mem _ hx
    | some i =>
      cases j with
      | none =>
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        simpa [F] using hy
      | some j => exact rev i j _ hx
  obtain ⟨t,ok⟩ := free W budget F cap swap
  refine ⟨fun i=> t (some i)-t none,fun i=> ok none (some i) (by simp),fun i j ne=>?_⟩
  simpa only [sub_sub_sub_cancel_right] using ok (some i) (some j) (fun eq=> ne (Option.some.inj eq))

/-- Prime packing with arbitrary allowed lists and pairwise forbidden differences.
Only the listed orientation i < j is constrained. Zero weights and empty families are allowed. -/
theorem forbidden_lists [LinearOrder I] (w : I→ℕ) (L : I→Finset (ZMod p))
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i) < p)
    (lists : ∀i,(∑j,w j)-w i<(L i).card)
    (pairs : ∀i j,i < j→(D i j).card ≤ w i+w j) :
    ∃t : I→ZMod p,(∀i,t i∈L i) ∧ ∀i j,i < j → t j-t i∉D i j := by
  classical
  let F (i j : I) := if i < j then D i j else if j < i then (D j i).image Neg.neg else ∅
  have bound (i j : I) (ne:i≠j) : (F i j).card ≤ w i+w j := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · simpa [F,lt] using pairs i j lt
    · simp only [F,if_neg gt.not_gt,if_pos gt]
      exact card_image_le.trans (by simpa only [Nat.add_comm] using pairs j i gt)
  have rev (i j : I) (x : ZMod p) (hx : x∈F i j) : -x∈F j i := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · simp only [F,if_pos lt,if_neg lt.not_gt] at hx ⊢
      exact mem_image_of_mem _ hx
    · simp [F] at hx
    · simp only [F,if_pos gt,if_neg gt.not_gt] at hx ⊢
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simpa using hy
  have one (i : I) : ((L i)ᶜ).card+((∑j,w j)-w i) < p := by
    rw [card_compl,ZMod.card]
    have h := lists i
    have cap := card_le_univ (L i)
    rw [ZMod.card] at cap
    omega
  obtain ⟨t,allowed,pair⟩ := lists_symm w (fun i=>(L i)ᶜ) F room one bound rev
  exact ⟨t,fun i=> by simpa using allowed i,fun i j lt=> by simpa [F,lt] using pair i j lt.ne⟩
end ShufflePrime.Packing
end

section
namespace ToroidalPrimeFibers
open Finset ToroidalThreeHorizontal

variable (L p : ℕ) [NeZero L] [Fact (Nat.Prime p)]
abbrev Board (L p : ℕ) := Fin (L*p)

def residue (x : Board L p) : Fin L := ⟨x.val%L,Nat.mod_lt _ (NeZero.pos L)⟩
def field (x : Board L p) : ZMod p := (x.val/L : ℕ)
def lift (t : ZMod p) : Board L p := ⟨L*t.val,Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) (NeZero.pos L)⟩
def layer (A : Finset (Board L p)) (r : Fin L) := A.filter (fun x=> residue L p x=r)
def counts (A : Finset (Board L p)) (r : Fin L) := (layer L p A r).card
def dot (a b : Fin L→ℕ) := ∑r,a r*b r

theorem lift_coords (x : Board L p) (t : ZMod p) :
    residue L p (x+lift L p t)=residue L p x ∧ field L p (x+lift L p t)=field L p x+t := by
  constructor
  · apply Fin.ext
    change ((x.val+L*t.val)%(L*p))%L=x.val%L
    rw [Nat.mod_mul_right_mod,Nat.add_mul_mod_self_left]
  · change (((x.val+L*t.val)%(L*p)/L : ℕ) : ZMod p)=(x.val/L : ℕ)+t
    rw [Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ (NeZero.pos L),ZMod.natCast_mod,
      Nat.cast_add,ZMod.natCast_zmod_val]

theorem counts_fixed (A : Finset (Board L p)) (t : ZMod p) :
    counts L p (shift A (lift L p t))=counts L p A := by
  funext r
  have eq : layer L p (shift A (lift L p t)) r=shift (layer L p A r) (lift L p t) := by
    ext z
    constructor
    · intro hz
      obtain ⟨az,rz⟩ := mem_filter.mp hz
      obtain ⟨x,hx,e⟩ := mem_map.mp az
      change x+lift L p t=z at e
      refine mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,e⟩
      exact (lift_coords L p x t).1.symm.trans (e.symm ▸ rz)
    · intro hz
      obtain ⟨x,hx,e⟩ := mem_map.mp hz
      change x+lift L p t=z at e
      refine mem_filter.mpr ⟨mem_map.mpr ⟨x,(mem_filter.mp hx).1,e⟩,?_⟩
      exact e ▸ (lift_coords L p x t).1.trans (mem_filter.mp hx).2
  unfold counts
  rw [eq]
  exact card_map _

private def bad (A B : Fin L→Finset (ZMod p)) :=
  univ.biUnion (fun r=>(A r ×ˢ B r).image (fun z=> z.1-z.2))

omit [NeZero L] in
private theorem cost (A B : Fin L→Finset (ZMod p)) :
    (bad L p A B).card≤∑r,(A r).card*(B r).card := by
  exact card_biUnion_le.trans (sum_le_sum (fun r _=> card_image_le.trans_eq (card_product ..)))

omit [NeZero L] in
private theorem clash {A B : Fin L→Finset (ZMod p)} (r : Fin L) {a b : ZMod p}
    (ha:a∈A r) (hb:b∈B r) : a-b∈bad L p A B :=
  mem_biUnion.mpr ⟨r,mem_univ _,mem_image_of_mem (fun z:ZMod p×ZMod p=> z.1-z.2)
    (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈A r ×ˢ B r)⟩

/-- Independently weighted rows on prime fibers. The allowed shifts are all
multiples of L, so each row keeps all its residue counts. -/
theorem weighted_batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (occupied : Finset (Board L p)) (w : I→ℕ)
    (room : (∑i∈ids,w i) < p)
    (available : ∀i∈ids,dot L (counts L p occupied) (counts L p (R i)) +
      ((∑j∈ids,w j)-w i) < p)
    (pair : ∀i∈ids,∀j∈ids,i < j → dot L (counts L p (R i)) (counts L p (R j)) ≤ w i+w j) :
    ∃h:I→Board L p, (∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=counts L p (R i) := by
  classical
  let S (A : Finset (Board L p)) (r : Fin L) := (layer L p A r).image (field L p)
  have charge (A B : Finset (Board L p)) :
      (bad L p (S A) (S B)).card ≤ dot L (counts L p A) (counts L p B) :=
    (cost L p _ _).trans (sum_le_sum (fun r _=> Nat.mul_le_mul card_image_le card_image_le))
  let allowed (i : ids) := (bad L p (S occupied) (S (R i.val)))ᶜ
  have total : (∑i:ids,w i.val)=∑i∈ids,w i := Finset.sum_coe_sort ids w
  have enough (i : ids) : (∑j:ids,w j.val)-w i.val<(allowed i).card := by
    rw [total,show (allowed i).card=p-(bad L p (S occupied) (S (R i.val))).card by
      simp [allowed,card_compl,ZMod.card]]
    have := charge occupied (R i.val)
    have := available i.val i.property
    omega
  have rel (i j : ids) (lt : i < j) : (bad L p (S (R i.val)) (S (R j.val))).card ≤ w i.val+w j.val :=
    (charge _ _).trans (pair i.val i.property j.val j.property lt)
  obtain ⟨t,on,apart⟩ := ShufflePrime.Packing.forbidden_lists (p:=p) (fun i:ids=> w i.val) allowed
    (fun i j=> bad L p (S (R i.val)) (S (R j.val))) (total ▸ room) enough rel
  let h (i : I) := if hi:i∈ids then lift L p (t ⟨i,hi⟩) else 0
  have mv (i : ids) : h i.val=lift L p (t i) := by simp [h,i.property]
  have seen (i : ids) (z : Board L p) (hz:z∈shift (R i.val) (h i.val)) :
      field L p z-t i∈S (R i.val) (residue L p z) := by
    obtain ⟨x,hx,e⟩ := mem_map.mp hz
    change x+h i.val=z at e
    rw [←e,mv,(lift_coords L p x (t i)).1,(lift_coords L p x (t i)).2,add_sub_cancel_right]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)
  have sep (i j : ids) (lt:i < j) : Disjoint (shift (R i.val) (h i.val)) (shift (R j.val) (h j.val)) := by
    refine disjoint_left.mpr (fun z hi hj=>?_)
    have hit := clash L p (residue L p z) (seen i z hi) (seen j z hj)
    apply apart i j lt
    convert hit using 1; abel
  refine ⟨h,?_,?_,?_⟩
  · intro i hi
    let a : ids := ⟨i,hi⟩
    apply disjoint_left.mpr
    intro z old here
    have hit := clash L p (A:=S occupied) (residue L p z)
      (mem_image_of_mem (field L p) (mem_filter.mpr ⟨old,rfl⟩)) (seen a z here)
    apply mem_compl.mp (on a)
    convert hit using 1; abel
  · intro i hi j hj ne
    let a : ids := ⟨i,hi⟩
    let b : ids := ⟨j,hj⟩
    rcases lt_or_gt_of_ne (show a≠b from fun e=> ne (congrArg Subtype.val e)) with lt|gt
    · exact sep a b lt
    · exact (sep b a gt).symm
  · intro i hi
    rw [mv ⟨i,hi⟩,counts_fixed]

/-- Equal oriented counts give the constant-weight batch test. For a singleton,
the pair bound is vacuous and the row can be assigned weight zero. -/
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (occupied : Finset (Board L p)) (t : Fin L→ℕ) (w : ℕ)
    (shape : ∀i∈ids,counts L p (R i)=t)
    (factor : ids.card ≤ 1 ∨ dot L t t ≤ 2*w)
    (room : ids.card*w < p)
    (available : dot L t (counts L p occupied)+(ids.card-1)*w < p) :
    ∃h:I→Board L p,(∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=t := by
  have fee : dot L (counts L p occupied) t=dot L t (counts L p occupied) := by
    unfold dot
    apply sum_congr rfl
    intro r _
    exact Nat.mul_comm _ _
  have total : (∑_j∈ids,w)=ids.card*w := by simp
  have avail (i) (hi:i∈ids) : dot L (counts L p occupied) (counts L p (R i))+
      ((∑_j∈ids,w)-w) < p := by
    rw [shape i hi,fee,total]
    simpa only [Nat.sub_mul,Nat.one_mul] using available
  have pair (i) (hi:i∈ids) (j) (hj:j∈ids) (lt:i < j) :
      dot L (counts L p (R i)) (counts L p (R j)) ≤ w+w := by
    have two := card_le_card (show {i,j}⊆ids from insert_subset hi (singleton_subset_iff.mpr hj))
    rw [card_pair lt.ne] at two
    rw [shape i hi,shape j hj,←two_mul]
    exact factor.resolve_left (by omega)
  obtain ⟨h,away,apart,size⟩ := weighted_batch L p R ids occupied (fun _=> w)
    (by simpa only [total] using room) avail pair
  exact ⟨h,away,apart,fun i hi=>(size i hi).trans (shape i hi)⟩

private theorem double_shift (A : Finset (Board L p)) (x y : Board L p) :
    shift (shift A x) y=shift A (x+y) := by
  ext z
  simp only [shift,mem_map,Equiv.coe_toEmbedding,Equiv.coe_addRight]
  constructor
  · rintro ⟨v,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,(add_assoc ..).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u+x,⟨u,hu,rfl⟩,add_assoc ..⟩

/-- An independent preliminary translation can orient each row before the
equal-vector prime-fiber bound is applied. -/
theorem oriented_batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (o : I→Board L p) (occupied : Finset (Board L p)) (t : Fin L→ℕ) (w : ℕ)
    (shape : ∀i∈ids,counts L p (shift (R i) (o i))=t)
    (factor : ids.card ≤ 1 ∨ dot L t t ≤ 2*w) (room : ids.card*w < p)
    (available : dot L t (counts L p occupied)+(ids.card-1)*w < p) :
    ∃h:I→Board L p,(∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=t := by
  obtain ⟨h,away,apart,size⟩ := batch L p (fun i=> shift (R i) (o i)) ids occupied t w shape factor room available
  refine ⟨fun i=> o i+h i,?_,?_,?_⟩
  · simpa only [double_shift] using away
  · simpa only [double_shift] using apart
  · simpa only [double_shift] using size

end ToroidalPrimeFibers
end

section
namespace ToroidalSide58Layers
open Finset ToroidalThreeHorizontal
abbrev K := Fin 58
abbrev Move := List ℕ × ℕ

def layer (L : ℕ) (A : Finset K) (r : ℕ) := A.filter (fun x=> x.val%L=r)
def counts (L : ℕ) (A : Finset K) := (List.range L).map (fun r=>(layer L A r).card)
def canon (v : List ℕ) := (List.range v.length).foldl (fun best k=> min best (v.rotateLeft k)) v
def dot (v b : List ℕ) := (List.zipWith (·*·) v b).sum
def advance (e t : List ℕ) (k : ℕ) := List.zipWith (fun x y=> x+k*y) e t

/-- At three residue classes, a batch uses a greedy step or the prime-field
coefficient bound for its pairwise forbidden shifts. -/
def permitted (L : ℕ) (e t : List ℕ) (k : ℕ) : Bool :=
  let w := (dot t t + 1)/2
  decide (t.length=L ∧ 0 < k ∧ L=2 ∧ dot t e+(k-1)*w<29 ∧ (k=1 ∨ k*w<29))

def inventory (moves : List Move) := moves.flatMap (fun (t,k)=> List.replicate k (canon t))
def run (L : ℕ) (e : List ℕ) : List Move → Bool
  | [] => true
  | (t,k)::rest => permitted L e t k && run L (advance e t k) rest

/-- The cardinality of either layer after adding disjoint translated rows. -/
theorem layer_grow {I : Type*} [DecidableEq I] (L : ℕ) (old : Finset K) (s : Finset I)
    (A : I→Finset K) (away : ∀i∈s, Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j → Disjoint (A i) (A j)) (r : ℕ) :
    (layer L (old ∪ s.biUnion A) r).card=(layer L old r).card+∑i∈s,(layer L (A i) r).card := by
  classical
  have eq : layer L (old ∪ s.biUnion A) r = layer L old r ∪ s.biUnion (fun i=> layer L (A i) r) := by
    ext x
    simp only [layer,mem_filter,mem_union,mem_biUnion]
    constructor
    · rintro ⟨hx,pr⟩
      rcases hx with prev|⟨i,hi,here⟩
      · exact Or.inl ⟨prev,pr⟩
      · exact Or.inr ⟨i,hi,here,pr⟩
    · rintro (⟨prev,pr⟩|⟨i,hi,here,pr⟩)
      · exact ⟨Or.inl prev,pr⟩
      · exact ⟨Or.inr ⟨i,hi,here⟩,pr⟩
  have one : Disjoint (layer L old r) (s.biUnion (fun i=> layer L (A i) r)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (away i hi) (mem_filter.mp hx).1 (mem_filter.mp h).1
  have two : (s : Set I).PairwiseDisjoint (fun i=> layer L (A i) r) :=
    fun i hi j hj ne => (apart i hi j hj ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [eq,card_union_of_disjoint one,card_biUnion two]

end ToroidalSide58Layers
end

section
namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]

/-- All possible differences of a point of P and a point of Q. -/
def diff (P Q : Finset K) := (P ×ˢ Q).image (fun p => p.1-p.2)

private theorem mem_diff {P Q : Finset K} {d : K} : d∈diff P Q ↔ ∃ a∈P, ∃ b∈Q, a-b=d := by
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp hp).1,b,(mem_product.mp hp).2,eq⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈P ×ˢ Q)

private theorem card_swap (P Q : Finset K) : (diff Q P).card = (diff P Q).card := by
  have inc (A B : Finset K) : (diff A B).card ≤ (diff B A).card := by
    apply card_le_card_of_injOn (fun d : K => -d) _ (fun a _ b _ e => neg_injective e)
    intro d hd
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_diff.mp hd
    exact mem_diff.mpr ⟨b,hb,a,ha,by abel⟩
  exact le_antisymm (inc Q P) (inc P Q)

private def agree (P : Finset K) (d : K) := P.filter (fun x => x-d∈P)

private theorem many {P Q : Finset K} {s t u : ℕ} (hp : P.card=s)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d : K} (hd : d∈diff Q Q) : u ≤ (agree P d).card := by
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_diff.mp hd
  let T (q : K) := P.map (Equiv.subRight q).toEmbedding
  have restricted (q : K) (hq : q∈Q) : T q ⊆ diff P Q := by
    intro p hu
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    exact mem_diff.mpr ⟨x,hx,q,hq,rfl⟩
  have cap := (card_le_card (union_subset (restricted b hb) (restricted c hc))).trans small
  have count := card_inter_add_card_union (T b) (T c)
  have trans (q : K) : (T q).card=s := by simp [T,hp]
  rw [trans,trans] at count
  have inject : ((T b)∩(T c)).card ≤ (agree P (b-c)).card := by
    apply card_le_card_of_injOn (fun x : K => x+b) _ (fun a _ z _ e => add_right_cancel e)
    intro x hx
    obtain ⟨u,hu,eu⟩ := mem_map.mp (mem_inter.mp hx).1
    obtain ⟨z,hz,ez⟩ := mem_map.mp (mem_inter.mp hx).2
    change u-b=x at eu
    change z-c=x at ez
    have h1 : x+b=u := by rw [←eu]; abel
    have h2 : x+b-(b-c)=z := by rw [←ez]; abel
    change x+b∈agree P (b-c)
    exact mem_filter.mpr ⟨by rwa [h1],by rwa [h2]⟩
  omega

private theorem closes {P Q : Finset K} {s t u : ℕ} (hp : P.card=s) (hs : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d e : K} (hd : d∈diff Q Q) (he : e∈diff Q Q) :
    d-e∈diff P P := by
  have h1 := many hp bound small hd
  have h2 := many hp bound small he
  have cap := card_le_card (union_subset (filter_subset _ _ : agree P d ⊆ P) (filter_subset _ _ : agree P e ⊆ P))
  change ((agree P d)∪(agree P e)).card ≤ P.card at cap
  have count := card_inter_add_card_union (agree P d) (agree P e)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((agree P d)∩(agree P e)).card by omega)
  have a := (mem_filter.mp (mem_inter.mp hx).1).2
  have b := (mem_filter.mp (mem_inter.mp hx).2).2
  exact mem_diff.mpr ⟨x-e,b,x-d,a,by abel⟩

/-- If each self-difference has more than half of the available representations,
the self-difference set forms a subgroup with the stated energy bound. -/
theorem difference_subgroup_budget [Fintype K] {P Q : Finset K} {s t u : ℕ}
    (hp : P.card=s) (hq : Q.card=s) (hs : 0 < s) (majority : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) :
    ∃ H : AddSubgroup K, (H : Set K)=(diff P P : Set K) ∧ s ≤ Nat.card H ∧ Nat.card H*u ≤ s*s := by
  classical
  have rev : (diff Q P).card ≤ t := (card_swap P Q).le.trans small
  have zero (A : Finset K) (sz : A.card=s) : (0:K) ∈ diff A A := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    exact mem_diff.mpr ⟨a,ha,a,ha,sub_self _⟩
  have same : diff P P = diff Q Q := by
    apply Subset.antisymm
    · intro d hd
      simpa only [sub_zero] using closes hq majority bound rev hd (zero P hp)
    · intro d hd
      simpa only [sub_zero] using closes hp majority bound small hd (zero Q hq)
  let D := diff P P
  have sub {x y : K} (hx : x∈D) (hy : y∈D) : x-y∈D :=
    closes hp majority bound small (same ▸ hx) (same ▸ hy)
  let H : AddSubgroup K := {
    carrier := (D : Set K)
    zero_mem' := zero P hp
    neg_mem' := fun {x} hx => by
      change -x∈D; simpa only [zero_sub] using sub (zero P hp) hx
    add_mem' := fun {x y} hx hy => by
      change x+y∈D
      have h := sub hx (sub (zero P hp) hy)
      simpa only [zero_sub,sub_neg_eq_add] using h }
  have sizeH : Nat.card H=D.card := by
    change Nat.card (↥(D : Set K))=D.card
    simp
  have lower : s ≤ D.card := by
    obtain ⟨p,pr⟩ := card_pos.mp (show 0 < P.card by omega)
    rw [←hp]
    apply card_le_card_of_injOn (fun x : K => x-p) _ (fun a _ b _ e => sub_left_inj.mp e)
    exact fun a ha => mem_diff.mpr ⟨a,ha,p,pr,rfl⟩
  have energy (d : K) : (agree P d).card ≤ ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
    apply card_le_card_of_injOn (fun x : K => (x,x-d)) _ (fun a _ b _ e => congrArg Prod.fst e)
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,by dsimp; abel⟩
  have total : D.card*u ≤ s*s := calc
    _ = ∑ _d∈D, u := by simp
    _ ≤ ∑ d∈D, ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
      apply sum_le_sum
      intro d hd
      exact (many hp bound small (same ▸ hd)).trans (energy d)
    _ ≤ (P×ˢP).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _
    _ = _ := by simp [hp]
  exact ⟨H,rfl,by simpa only [sizeH] using lower,by simpa only [sizeH] using total⟩

/-- A difference set of size at most s+1 from two s-point sets, for s ≥ 3,
forces the ambient group to have a subgroup of order s or s+1. -/
theorem subgroup_order [Fintype K] {P Q : Finset K} {s : ℕ} (hp : P.card=s) (hq : Q.card=s)
    (hs : 3 ≤ s) (small : (diff P Q).card ≤ s+1) :
    ∃ h : ℕ, h ∣ Fintype.card K ∧ s ≤ h ∧ h ≤ s+1 := by
  obtain ⟨H,_,lower,total⟩ := difference_subgroup_budget (u:=s-1) hp hq (by omega) (by omega) (by omega) small
  have dvd := H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α:=K)] at dvd
  refine ⟨Nat.card H,dvd,lower,?_⟩
  by_contra! bad
  have upper := (Nat.mul_le_mul_right (s-1) (by omega : s+2 ≤ Nat.card H)).trans total
  have add := Nat.sub_add_cancel (show 1 ≤ s by omega)
  nlinarith only [upper,congrArg (fun a : ℕ => a*s) add,add,hs]

/-- The three growth cases used in the side-35 packing proof. -/
theorem growth (P Q : Finset (Fin 35)) (s : ℕ) (hp : P.card=s) (hq : Q.card=s)
    (cases : s=3 ∨ s=8 ∨ s=15) : s+1 < (diff P Q).card := by
  by_contra! small
  have low : 3 ≤ s := by rcases cases with h|h|h <;> omega
  obtain ⟨d,dvd,lo,hi⟩ := subgroup_order hp hq low small
  simp only [Fintype.card_fin] at dvd
  rcases cases with rfl|rfl|rfl <;> interval_cases d <;> norm_num at dvd

end ToroidalSide35Difference
end

section
namespace ToroidalReservedPairs
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

theorem reserve (d : K) (m : ℕ) (bound : 3*m ≤ Fintype.card K) :
    ∃ Z : Finset K, Z.card=m ∧ ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w) := by
  classical
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨Z,cz,sep⟩ := ih (by omega)
    let bad := Z.biUnion (fun z => {z,z+d,z-d})
    have bc : bad.card ≤ 3*m := by
      calc
        _ ≤ ∑ z∈Z, ({z,z+d,z-d} : Finset K).card := card_biUnion_le
        _ ≤ ∑ _∈Z, 3 := sum_le_sum (fun z _ => by
          have := card_insert_le z ({z+d,z-d}:Finset K)
          have := card_insert_le (z+d) ({z-d}:Finset K)
          simp only [card_singleton] at *; omega)
        _ = _ := by simp [cz,Nat.mul_comm]
    obtain ⟨x,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show bad.card < (univ : Finset K).card by rw [card_univ]; omega)
    have clean (z) (hz : z∈Z) : x≠z ∧ x≠z+d ∧ x≠z-d := by
      have h : x∉({z,z+d,z-d} : Finset K) := fun h => free (mem_biUnion.mpr ⟨z,hz,h⟩)
      simpa using h
    have dis (z) (hz : z∈Z) : Disjoint (edge d x) (edge d z) := by
      apply disjoint_left.mpr
      intro y hy h
      have ex := clean z hz
      simp only [edge,mem_insert,mem_singleton] at hy h
      rcases hy with rfl|rfl <;> rcases h with h|h
      · exact ex.1 h
      · exact ex.2.1 h
      · exact ex.2.2 (eq_sub_of_add_eq h)
      · exact ex.1 (add_right_cancel h)
    refine ⟨insert x Z,by rw [card_insert_of_notMem (fun hx => (clean x hx).1 rfl),cz],?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with ha'|ha'
    · subst a
      exact dis _ ((mem_insert.mp hb).resolve_left (Ne.symm ne))
    · rcases mem_insert.mp hb with hb'|hb'
      · subst b; exact (dis _ ha').symm
      · exact sep _ ha' _ hb' ne

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card < free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card ≤ 2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne

/-- Pack repeated copies of one pair together with pairs of arbitrary differences. -/
theorem mixed_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (length : 3*(old.card+todo.card) ≤ Fintype.card K)
    (space : 2*old.card+4*todo.card ≤ Fintype.card K) :
    ∃ h : K → K, ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j →
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  obtain ⟨Z,cz,sep⟩ := reserve (b-a) _ length
  obtain ⟨h,_,works⟩ := replace_pairs R a b old todo split same pairs ∅ Z cz sep
    (by simp) (by simp only [card_empty,cz]; omega)
  exact ⟨h,works⟩

end ToroidalReservedPairs
end

section
namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
variable {I : Type*} [DecidableEq I]

def five (d : K) := Function.Injective (fun k : Fin 5 => k.val • d)
theorem diff_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun z => z.1-z.2)

theorem member {F A : Finset K} {d : K} : d∈diff F A ↔ ∃ f∈F, ∃ a∈A, f-a=d := by
  constructor
  · rintro h
    obtain ⟨⟨f,a⟩,mem,eq⟩ := mem_image.mp h
    exact ⟨f,(mem_product.mp mem).1,a,(mem_product.mp mem).2,eq⟩
  · rintro ⟨f,hf,a,ha,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨hf,ha⟩ : (f,a)∈F×ˢA)

theorem avoid {F A : Finset K} {u : K} (hu : u∉diff F A) : Disjoint F (shift A u) := by
  apply disjoint_left.mpr
  intro z hz hza
  obtain ⟨a,ha,eq⟩ := mem_map.mp hza
  change a+u=z at eq
  apply hu
  exact member.mpr ⟨z,hz,a,ha,by rw [←eq]; abel⟩

theorem any_shift (F A : Finset K) (bound : (diff F A).card < Fintype.card K) : ∃ u, Disjoint F (shift A u) := by
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card (by simpa using bound : (diff F A).card < (univ : Finset K).card)
  exact ⟨u,avoid hu⟩

def linked (F : Finset K) (d : K) := ∃ x∈F, x+d∈F

private theorem walk {S : Finset K} {d : K} (stable : ∀ x∈S, x+d∈S) {x : K}
    (hx : x∈S) (t : ℕ) : x+t • d∈S := by
  induction t with
  | zero => simpa using hx
  | succ t ih => simpa only [succ_nsmul,←add_assoc] using stable _ ih

private theorem link_of_boundary {F A : Finset K} {d : K}
    (boundary : ∃ x∈diff F A, x+d∉diff F A) :
    ∃ u, Disjoint F (shift A u) ∧ ∃ x∈F, x+d∈shift A u := by
  obtain ⟨z,hz,free⟩ := boundary
  obtain ⟨x,hx,a,ha,eq⟩ := member.mp hz
  refine ⟨z+d,avoid free,x,hx,mem_map.mpr ⟨a,ha,?_⟩⟩
  change a+(z+d)=x+d
  rw [←eq]; abel

/-- The first two pairs use a relative shift that forces their union to contain
one prescribed difference having at least five distinct multiples. -/
theorem link_two (A B : Finset K) (a : A.card=2) (b : B.card=2) (d : K) (big : five d) :
    ∃ u, Disjoint A (shift B u) ∧ ∃ x∈A, x+d∈shift B u := by
  apply link_of_boundary
  by_contra! stable
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  have st := walk stable (member.mpr ⟨x,hx,y,hy,rfl⟩)
  let f (k : Fin 5) : diff A B := ⟨x-y+k.val • d,st k.val⟩
  have fi : Function.Injective f := by
    intro u v eq
    exact big (add_left_cancel (congrArg Subtype.val eq))
  have bound := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_fin,Fintype.card_coe] at bound
  have size := diff_le A B
  rw [a,b] at size
  omega

theorem diff_union (F T C : Finset K) : diff (F∪T) C=diff F C∪diff T C := by

  ext z
  simp only [member,mem_union]
  constructor
  · rintro ⟨x,fx,y,cy,h⟩
    rcases fx with f|t
    · exact Or.inl ⟨x,f,y,cy,h⟩
    · exact Or.inr ⟨x,t,y,cy,h⟩
  · rintro (⟨x,fx,y,cy,h⟩|⟨x,tx,y,cy,h⟩)
    · exact ⟨x,Or.inl fx,y,cy,h⟩
    · exact ⟨x,Or.inr tx,y,cy,h⟩

theorem add_forbidden (F T C : Finset K) : (diff (F∪T) C).card ≤ (diff F C).card + (diff T C).card := by
  rw [diff_union]; exact card_union_le _ _

theorem already_linked (F C : Finset K) (a b d : K) (ha : a∈C) (hb : b∈C) (ne : a≠b)
    (dist : b-a=d) (linkedF : linked F d) : (diff F C).card < F.card*C.card := by
  obtain ⟨x,hx,hd⟩ := linkedF
  let f (p : K×K) := p.1-p.2
  have no : ¬ Set.InjOn f (F×ˢC : Finset (K×K)) := by
    intro inj
    have eq : x-a=x+d-b := by rw [←dist]; abel
    have same := inj (x₁:=(x,a)) (x₂:=(x+d,b)) (mem_product.mpr ⟨hx,ha⟩) (mem_product.mpr ⟨hd,hb⟩) eq
    exact ne (congrArg Prod.snd same)
  have lt := lt_of_le_of_ne (card_image_le (s:=F×ˢC) (f:=f)) (fun eq => no (card_image_iff.mp eq))
  simpa [diff,f] using lt

theorem shift_twice (A : Finset K) (v w : K) : shift (shift A v) w=shift A (v+w) := by
  ext x
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a,ha,(add_assoc ..).symm⟩
  · rintro ⟨a,ha,rfl⟩; exact ⟨a+v,⟨a,ha,rfl⟩,add_assoc ..⟩

def joint (R : I → Finset K) (s : Finset I) := ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem restore (R : I → Finset K) (s : Finset I) (v : I→K) (ok : joint (fun i => shift (R i) (v i)) s) : joint R s := by
  obtain ⟨h,sep⟩ := ok
  exact ⟨fun i => v i+h i,fun i hi j hj ne => by simpa only [shift_twice] using sep i hi j hj ne⟩

/-- Reserve parallel disjoint edges and discard at most one for each preoccupied cell. -/
theorem repeated (R : K → Finset K) (s : Finset K) (d : K) (old : Finset K) (sub : old⊆s)
    (same : ∀ i∈old, R i={0,d}) (pairs : ∀i∈s, (R i).card=2) (F : Finset K)
    (slots : 3*(s.card+F.card) ≤ Fintype.card K) (space : 2*F.card+2*s.card+2*(s.card-old.card) ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈s, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let todo := s\old
  have tc : todo.card=s.card-old.card := card_sdiff_of_subset sub
  have eq : old∪todo=s := by ext i; simp [todo]; tauto
  have split : Disjoint old todo := disjoint_left.mpr (fun _ ho ht => (mem_sdiff.mp ht).2 ho)
  obtain ⟨Z,count,edges⟩ := ToroidalReservedPairs.reserve (d-0) (s.card+F.card) (by simpa using slots)
  let dirty := Z.filter (fun z => ¬Disjoint (ToroidalReservedPairs.edge (d-0) z) F)
  have witness (z : dirty) : ∃ x∈(ToroidalReservedPairs.edge (d-0) z), x∈F := not_disjoint_iff.mp (mem_filter.mp z.property).2
  choose x in_edge in_F using witness
  let f (z : dirty) : F := ⟨x z,in_F z⟩
  have inj : Function.Injective f := by
    intro z w samePoint
    by_contra ne
    have neq : z.val≠w.val := fun h => ne (Subtype.ext h)
    have pt : x z=x w := congrArg Subtype.val samePoint
    exact disjoint_left.mp (edges _ (mem_filter.mp z.property).1 _ (mem_filter.mp w.property).1 neq) (in_edge z) (pt ▸ in_edge w)
  have dc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at dc
  have ds : dirty⊆Z := filter_subset _ _
  have left := card_sdiff_of_subset ds
  obtain ⟨T,tz,tcard⟩ := exists_subset_card_eq (by omega : s.card≤(Z\dirty).card)
  have avoid (z) (hz:z∈T) : Disjoint (ToroidalReservedPairs.edge (d-0) z) F := by
    have e := mem_sdiff.mp (tz hz)
    by_contra bad
    exact e.2 (mem_filter.mpr ⟨e.1,bad⟩)
  have sum : old.card+todo.card=s.card := by rw [tc]; have := card_le_card sub; omega
  obtain ⟨h,clear,sep⟩ := ToroidalReservedPairs.replace_pairs R 0 d old todo split same
    (fun i hi => pairs i (mem_sdiff.mp hi).1) F T (tcard.trans sum.symm)
    (fun z hz w hw ne => edges z (mem_sdiff.mp (tz hz)).1 w (mem_sdiff.mp (tz hw)).1 ne) avoid (by simpa [tcard,tc] using space)
  rw [eq] at clear sep
  exact ⟨h,clear,sep⟩

structure Pack (R : I → Finset K) where
  rows : Finset I
  occupied : Finset K
  move : I → K
  kept : ∀ i∈rows, shift (R i) (move i) ⊆ occupied
  apart : ∀ i∈rows, ∀ j∈rows, i≠j → Disjoint (shift (R i) (move i)) (shift (R j) (move j))

protected def Pack.empty (R : I → Finset K) : Pack R where
  rows := ∅
  occupied := ∅
  move := fun _ => 0
  kept := by simp
  apart := by simp

def Pack.put (p : Pack R) (i : I) (fresh : i∉p.rows) (u : K) (free : Disjoint p.occupied (shift (R i) u)) : Pack R where
  rows := insert i p.rows
  occupied := p.occupied∪shift (R i) u
  move := Function.update p.move i u
  kept := by
    intro j hj
    rcases mem_insert.mp hj with rfl|old
    · simpa using (subset_union_right : shift (R i) u ⊆ p.occupied∪shift (R i) u)
    · have ne : j≠i := fun h => fresh (h ▸ old)
      simpa [Function.update_of_ne ne] using (p.kept j old).trans (subset_union_left (s₂:=shift (R i) u))
  apart := by
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|oldJ <;> rcases mem_insert.mp hk with rfl|oldK
    · exact (ne rfl).elim
    · simpa [Function.update_of_ne ne.symm] using free.symm.mono_right (p.kept k oldK)
    · simpa [Function.update_of_ne ne] using free.mono_left (p.kept j oldJ)
    · have ji : j≠i := fun h => fresh (h ▸ oldJ)
      have ki : k≠i := fun h => fresh (h ▸ oldK)
      simpa [Function.update_of_ne ji,Function.update_of_ne ki] using p.apart _ oldJ _ oldK ne

end ToroidalLinkedPairs
end

section
namespace ToroidalSide58Layers
open Finset ToroidalThreeHorizontal

theorem counts_length (L : ℕ) (A : Finset K) : (counts L A).length=L := by simp [counts]

theorem counts_sum (L : ℕ) (hL : 0 < L) (A : Finset K) : (counts L A).sum=A.card := by
  unfold counts
  rw [←List.sum_toFinset _ List.nodup_range]
  have rangeEq : (List.range L).toFinset=Finset.range L := by ext i; simp
  rw [rangeEq]
  change (∑r∈Finset.range L,(A.filter (fun x=> x.val%L=r)).card)=A.card
  rw [sum_card_fiberwise_eq_card_filter A (Finset.range L) (fun x : K=> x.val%L)]
  simp [Nat.mod_lt _ hL]

/-- The occupied counts increase coordinate by coordinate by the batch size
times its common count vector. -/
theorem counts_grow {I : Type*} [DecidableEq I] (L : ℕ) (old : Finset K) (s : Finset I)
    (A : I→Finset K) (t : List ℕ) (len : t.length=L)
    (away : ∀i∈s,Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (A i) (A j)) (shape : ∀i∈s,counts L (A i)=t) :
    counts L (old∪s.biUnion A)=advance (counts L old) t s.card := by
  apply List.ext_getElem
  · simp [advance,counts_length,len]
  · intro r hr ht
    have lo : r < L := by simpa only [counts_length] using hr
    have tr : r < t.length := by omega
    have atR (i) (hi:i∈s) : (layer L (A i) r).card=t[r] := calc
      _ = (counts L (A i))[r]'(by simpa only [counts_length] using lo) := by simp [counts]
      _ = t[r] := List.getElem_of_eq (shape i hi) _
    simp only [advance,List.getElem_zipWith,counts,List.getElem_map,List.getElem_range]
    rw [layer_grow L old s A away apart r,sum_congr rfl atR,sum_const,nsmul_eq_mul]
    simp

/-- Each permitted batch can be placed with the requested final orientation.
The executor handles the order and all occupied classes across batches. -/
def Batches (L : ℕ) (R : K→Finset K) := ∀(s : Finset K) (old : Finset K) (t : List ℕ),
  (∀i∈s,canon (counts L (R i))=canon t) →
  permitted L (counts L old) t s.card=true →
  ∃h : K→K, (∀i∈s,Disjoint old (shift (R i) (h i))) ∧
    (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
    ∀i∈s,counts L (shift (R i) (h i))=t

private def clears (R : K→Finset K) (ids : Finset K) (old : Finset K) :=
  ∃h : K→K, (∀i∈ids,Disjoint old (shift (R i) (h i))) ∧
    ∀i∈ids,∀j∈ids,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))

private theorem glue (R : K→Finset K) (s t old : Finset K) (h : K→K)
    (sep : Disjoint s t)
    (away : ∀i∈s,Disjoint old (shift (R i) (h i)))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))
    (later : clears R t (old ∪ s.biUnion (fun i=> shift (R i) (h i)))) :
    clears R (s∪t) old := by
  classical
  obtain ⟨g,avoid,next⟩ := later
  let combined := fun i=> if i∈s then h i else g i
  have first (i) (hi:i∈s) : combined i=h i := if_pos hi
  have second (i) (hi:i∈t) : combined i=g i :=
    if_neg (fun hs=> disjoint_left.mp sep hs hi)
  have cross (i) (hi:i∈s) (j) (hj:j∈t) :
      Disjoint (shift (R i) (h i)) (shift (R j) (g j)) := by
    apply (avoid j hj).mono_left
    intro x hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hx⟩)
  refine ⟨combined,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hs|ht
    · rw [first i hs]
      exact away i hs
    · rw [second i ht]
      exact (avoid i ht).mono_left subset_union_left
  · intro i hi j hj ne
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · rw [first i a,first j b]
      exact apart i a j b ne
    · rw [first i a,second j b]
      exact cross i a j b
    · rw [second i a,first j b]
      exact (cross j b i a).symm
    · rw [second i a,second j b]
      exact next i a j b ne

private theorem execute_from (L : ℕ) (R : K→Finset K) (place : Batches L R)
    (moves : List Move) (ids : List K) (old : Finset K) (nd : ids.Nodup)
    (shape : ids.map (fun i=> canon (counts L (R i)))=inventory moves)
    (ok : run L (counts L old) moves=true) : clears R ids.toFinset old := by
  classical
  induction moves generalizing ids old with
  | nil =>
    have e : ids=[] := List.map_eq_nil_iff.mp shape
    subst ids
    exact ⟨fun _=>0,by simp,by simp⟩
  | cons m moves ih =>
    obtain ⟨t,k⟩ := m
    change ids.map (fun i=> canon (counts L (R i)))=List.replicate k (canon t) ++ inventory moves at shape
    obtain ⟨pre,rest,rfl,ps,rs⟩ := List.map_eq_append_iff.mp shape
    obtain ⟨pn,rn,separate⟩ := List.nodup_append.mp nd
    let s := pre.toFinset
    have count : s.card=k := by
      rw [List.toFinset_card_of_nodup pn]
      simpa using congrArg List.length ps
    have asType (i) (hi:i∈s) : canon (counts L (R i))=canon t := by
      have entry := List.mem_map_of_mem (f:=fun j=> canon (counts L (R j))) (List.mem_toFinset.mp hi)
      rw [ps] at entry
      exact (List.mem_replicate.mp entry).2
    obtain ⟨step,tailOk⟩ := Bool.and_eq_true_iff.mp ok
    have permittedNow : permitted L (counts L old) t s.card=true := by simpa only [count] using step
    have len : t.length=L := (of_decide_eq_true permittedNow).1
    obtain ⟨h,away,apart,layers⟩ := place s old t asType permittedNow
    let newOcc := old ∪ s.biUnion (fun i=> shift (R i) (h i))
    have grow : counts L newOcc=advance (counts L old) t k := by
      simpa only [count] using counts_grow L old s _ t len away apart layers
    have later := ih rest newOcc rn rs (by rwa [grow])
    rw [List.toFinset_append]
    exact glue R s rest.toFinset old h
      (disjoint_left.mpr (fun _ hs ht=> separate _ (List.mem_toFinset.mp hs) _ (List.mem_toFinset.mp ht) rfl))
      away apart later

theorem execute_with (L : ℕ) (R : K→Finset K) (place : Batches L R)
    (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=> canon (counts L (R i)))))
    (ok : run L (List.replicate L 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset := by
  classical
  let tag := fun i=> canon (counts L (R i))
  have lift : Relation.Comp (fun ts labels=> ts=labels.map tag) List.Perm (inventory moves) ids := by
    rw [List.eq_map_comp_perm]
    exact shapes
  obtain ⟨order,eq,perm⟩ := lift
  have empty : counts L ∅=List.replicate L 0 := by simp [counts,layer]
  obtain ⟨h,_,apart⟩ := execute_from L R place moves order ∅ (perm.nodup_iff.mpr nd) eq.symm (by rwa [empty])
  rw [←List.toFinset_eq_of_perm _ _ perm]
  exact ⟨h,apart⟩

end ToroidalSide58Layers
end

section
namespace ToroidalSide58Layers
open Finset ToroidalThreeHorizontal

/-- Translate a filter through a bijective rotation using its residue formula. -/
theorem layer_card (L : ℕ) (A : Finset K) (h : K) (r q : ℕ)
    (formula : ∀x:K,(x+h).val%L=r ↔ x.val%L=q) :
    (layer L (shift A h) r).card=(layer L A q).card := by
  have eq : layer L (shift A h) r=shift (layer L A q) h := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,pr⟩:=mem_filter.mp hz
      obtain ⟨x,hx,e⟩:=mem_map.mp hz
      change x+h=z at e
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,(formula x).mp (e.symm ▸ pr)⟩,e⟩
    · intro hz
      obtain ⟨x,hx,e⟩:=mem_map.mp hz
      change x+h=z at e
      exact mem_filter.mpr ⟨mem_map.mpr ⟨x,(mem_filter.mp hx).1,e⟩,e ▸ (formula x).mpr (mem_filter.mp hx).2⟩
  rw [eq]; exact card_map _

private theorem negative_coords (L : ℕ) (good : L=2) :
    ∀q r:Fin L, ∀x:K,(x+ -(Fin.ofNat 58 q.val)).val%L=r.val ↔ x.val%L=(r.val+q.val)%L := by
  subst L
  decide +kernel

theorem counts_rotate (L : ℕ) (good : L=2) (A : Finset K) (q : Fin L) :
    counts L (shift A (-(Fin.ofNat 58 q.val)))=(counts L A).rotate q.val := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i < L := by simpa [counts] using hi
    rw [List.getElem_rotate]
    simpa [counts] using layer_card L A (-(Fin.ofNat 58 q.val)) i ((i+q.val)%L)
      (negative_coords L good q ⟨i,lo⟩)

private theorem canon_rotation (v : List ℕ) (len : 1 < v.length) : v.IsRotated (canon v) := by
  have rotate (k : ℕ) : v.rotateLeft k=v.rotate k := by
    simp only [List.rotateLeft,if_neg (not_le.mpr len),List.rotate_eq_drop_append_take_mod]
  have go (l : List ℕ) (b : List ℕ) (hb:v.IsRotated b) :
      v.IsRotated (l.foldl (fun best k=> min best (v.rotateLeft k)) b) := by
    induction l generalizing b with
    | nil => exact hb
    | cons k ks ih =>
      apply ih
      change v.IsRotated (min b (v.rotateLeft k))
      rcases min_choice b (v.rotateLeft k) with e|e
      · rwa [e]
      · rw [e,rotate]; exact ⟨k,rfl⟩
  exact go _ _ (.refl _)

/-- Matching canonical vectors determines an actual row rotation. -/
theorem orient_to (L : ℕ) (good : L=2) (A : Finset K) (t : List ℕ)
    (len : t.length=L) (eq : canon (counts L A)=canon t) :
    ∃h:K,counts L (shift A h)=t := by
  have high : 1 < L := by omega
  have length : (counts L A).length=L := by simp [counts]
  have a := canon_rotation (counts L A) (by omega)
  have b := canon_rotation t (by omega)
  rw [eq] at a
  obtain ⟨k,rot⟩ := a.trans b.symm
  let q : Fin L := ⟨k%L,Nat.mod_lt _ (by omega)⟩
  refine ⟨_,(counts_rotate L good A q).trans ?_⟩
  change (counts L A).rotate (k%L)=t
  have e := List.rotate_mod (counts L A) k
  rw [length] at e
  exact e.trans rot

end ToroidalSide58Layers
end

section
namespace ToroidalSide58Layers
open Finset ToroidalThreeHorizontal
private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- The two encodings of the physical residue counts. -/
theorem ofFn_counts (A : Finset K) :
    List.ofFn (ToroidalPrimeFibers.counts 2 29 A)=counts 2 A := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i<2 := by simpa [counts] using hj
    simp only [List.getElem_ofFn,counts,List.getElem_map,List.getElem_range]
    unfold ToroidalPrimeFibers.counts ToroidalPrimeFibers.layer layer
    congr 1
    ext x
    simp [ToroidalPrimeFibers.residue,Fin.ext_iff]

theorem ofFn_dot (t u : Fin 2→ℕ) :
    dot (List.ofFn t) (List.ofFn u)=ToroidalPrimeFibers.dot 2 t u := by
  simp [dot,ToroidalPrimeFibers.dot,Fin.sum_univ_succ,List.ofFn_succ,List.zipWith]

private theorem repr (t : List ℕ) (len:t.length=2) :
    List.ofFn (fun r:Fin 2=> t.getD r.val 0)=t := by
  apply List.ext_getElem
  · simpa using len.symm
  · intro i hi hj
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj

/-- Place one equal-vector batch of oriented rows and keep every residue count. -/
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset K) (s : Finset I) (old : Finset K)
    (t : List ℕ) (same : ∀i∈s,canon (counts 2 (R i))=canon t)
    (ok : permitted 2 (counts 2 old) t s.card=true) :
    ∃h:I→K,(∀i∈s,Disjoint old (shift (R i) (h i))) ∧
      (∀i∈s,∀j∈s,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈s,counts 2 (shift (R i) (h i))=t := by
  classical
  let a (r : Fin 2) := t.getD r.val 0
  let w := (dot t t+1)/2
  obtain ⟨len,pos,_,avail,room⟩ := of_decide_eq_true ok
  have list : List.ofFn a=t := repr t len
  have sq : ToroidalPrimeFibers.dot 2 a a=dot t t := by rw [←ofFn_dot,list]
  have load : ToroidalPrimeFibers.dot 2 a (ToroidalPrimeFibers.counts 2 29 old)=dot t (counts 2 old) := by
    rw [←ofFn_dot,list,ofFn_counts]
  have orient (i : I) : ∃o:K, i∈s → counts 2 (shift (R i) o)=t := by
    by_cases hi:i∈s
    · obtain ⟨v,hv⟩ := orient_to 2 rfl (R i) t len (same i hi)
      exact ⟨v,fun _=> hv⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose o he using orient
  have counts_eq (i) (hi:i∈s) : ToroidalPrimeFibers.counts 2 29 (shift (R i) (o i))=a := by
    apply List.ofFn_injective
    rw [ofFn_counts,list,he i hi]
  have weight : ∃ u : ℕ,(s.card ≤ 1 ∨ ToroidalPrimeFibers.dot 2 a a ≤ 2*u) ∧ s.card*u<29 ∧
      ToroidalPrimeFibers.dot 2 a (ToroidalPrimeFibers.counts 2 29 old)+(s.card-1)*u<29 := by
    rcases room with one|many
    · refine ⟨0,Or.inl one.le,by simp,?_⟩
      simpa [one,load] using avail
    · refine ⟨w,Or.inr ?_,many,by simpa only [load,w] using avail⟩
      rw [sq]
      dsimp only [w]
      omega
  obtain ⟨u,pair,limit,free⟩ := weight
  obtain ⟨h,away,apart,final⟩ := ToroidalPrimeFibers.oriented_batch 2 29 R s o old a u counts_eq pair limit free
  refine ⟨h,away,apart,fun i hi=>?_⟩
  rw [←ofFn_counts,final i hi,list]

theorem batches (R : K→Finset K) : Batches 2 R := fun s old t same ok=> batch R s old t same ok

theorem execute (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=> canon (counts 2 (R i)))))
    (ok : run 2 (List.replicate 2 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset :=
  execute_with 2 R (batches R) ids nd moves shapes ok

end ToroidalSide58Layers
end

section
namespace ToroidalSide58Packing
open Finset ToroidalSide58Layers
abbrev Shape := List ℕ

def pairTypes : List Shape := [[0,2],[1,1]]
def tripleTypes : List Shape := [[0,3],[1,2]]
def tag (R : K→Finset K) (i : K) := canon (counts 2 (R i))

def parts : ℕ → ℕ → List (List ℕ)
  | 0,s => if s=0 then [[]] else []
  | n+1,s => (List.range (s+1)).flatMap (fun a=>(parts n (s-a)).map (a::·))

theorem parts_mem (v : List ℕ) : v∈parts v.length v.sum := by
  induction v with
  | nil => decide
  | cons a l ih =>
    simp only [List.length_cons,List.sum_cons,parts,List.mem_flatMap]
    exact ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,by simpa using ih,rfl⟩⟩

theorem shape_of (A : Finset K) (r : ℕ) (keys : List Shape) (size : A.card=r)
    (ok : (parts 2 r).all (fun v=> decide (canon v∈keys))=true) : canon (counts 2 A)∈keys := by
  have mem:=parts_mem (counts 2 A)
  rw [counts_length,counts_sum 2 (by decide),size] at mem
  exact of_decide_eq_true (List.all_eq_true.mp ok _ mem)

def freq (keys l : List Shape) := keys.map (fun k=> l.count k)
def copies : List Shape → List ℕ → List Shape
  | k::ks,v::vs => List.replicate v k ++ copies ks vs
  | _,_ => []

theorem grouped (l keys : List Shape) (nd : keys.Nodup) (known : ∀k∈l,k∈keys) :
    l.Perm (copies keys (freq keys l)) := by
  apply List.perm_iff_count.mpr
  intro x
  have aux (ks : List Shape) (hn : ks.Nodup) :
      (copies ks (freq ks l)).count x = if x∈ks then l.count x else 0 := by
    induction ks with
    | nil => simp [copies]
    | cons y ys ih =>
      obtain ⟨out,nodup⟩:=List.nodup_cons.mp hn
      change (List.replicate (l.count y) y ++ copies ys (freq ys l)).count x=_
      rw [List.count_append,List.count_replicate,ih nodup]
      by_cases e : y=x
      · subst y
        simp [out]
      · simp [e,Ne.symm e]
  rw [aux keys nd]
  by_cases h : x∈keys
  · simp [h]
  · have hx : x∉l := fun e=> h (known x e)
    simp [h,List.count_eq_zero.mpr hx]

theorem freq_total (keys l : List Shape) (nd : keys.Nodup) (known : ∀k∈l,k∈keys) :
    (freq keys l).sum=l.length := by
  have lengths (ks : List Shape) : (copies ks (freq ks l)).length=(freq ks l).sum := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      change (List.replicate (l.count k) k ++ copies ks (freq ks l)).length=_
      simp [freq] at ih ⊢
      omega
  exact (lengths keys).symm.trans (grouped l keys nd known).length_eq.symm

def expected (v : List ℕ) : List Shape :=
  copies pairTypes (v.take 2) ++ copies tripleTypes (v.drop 2)

def Evidence (v : List ℕ) : Prop := ∃ms, (inventory ms).Perm (expected v) ∧ run 2 [0,0] ms=true

def Coverage (p t : ℕ) : Prop :=
  ∀a ≤ p,∀v∈parts 2 t,Evidence ([a,p-a]++v)

/-- Decode one byte per homogeneous prime-fiber batch. The low digit of the
whole word records the number of batches. -/
def alphabet : List Shape :=
  [[2, 0], [0, 2], [1, 1], [3, 0], [0, 3], [2, 1], [1, 2]]

def readMoves : ℕ → ℕ → List Move
  | 0,_ => []
  | n+1,w => (alphabet.getD ((w/32)%8) [],(w%32)+1)::readMoves n (w/256)

def decode (w : ℕ) := readMoves (w%32) (w/32)
def wordOK (v : List ℕ) (w : ℕ) : Bool :=
  decide ((inventory (decode w)).Perm (expected v)) && run 2 [0,0] (decode w)

def readBlock (a b : ℕ) : List (List ℕ) → List ℕ → Bool
  | [],[] => true
  | v::vs,w::ws => wordOK ([a,b]++v) w && readBlock a b vs ws
  | _,_ => false

theorem block_sound (a b : ℕ) (vs : List (List ℕ)) (ws : List ℕ)
    (ok : readBlock a b vs ws=true) : ∀v∈vs,Evidence ([a,b]++v) := by
  induction vs generalizing ws with
  | nil => simp
  | cons u vs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp ok
      intro v hv
      rcases List.mem_cons.mp hv with rfl|more
      · have both:=Bool.and_eq_true_iff.mp first
        exact ⟨decode w,of_decide_eq_true both.1,both.2⟩
      · exact ih ws rest v more

end ToroidalSide58Packing
end

section
namespace ToroidalSide58Packing
open Finset ToroidalSide58Layers

def Placed (R : K→Finset K) (s : Finset K) : Prop :=
  ∃h : K→K,∀i∈s,∀j∈s,i≠j→Disjoint
    ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- A placement theorem for the largest requested number of pairs at a fixed triple count. -/
def ExactRows (t p : ℕ) : Prop :=
  ∀(R : K→Finset K) (P T : Finset K), Disjoint P T → P.card=p → T.card=t →
    (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) → Placed R (P∪T)

/-- Unused row labels can carry artificial pairs. Restriction afterwards preserves all original rows. -/
theorem fewer_pairs {t p : ℕ} (solver : ExactRows t p) (space : t+p ≤ 58)
    (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T) (pc : P.card ≤ p) (tc : T.card=t)
    (two : ∀i∈P,(R i).card=2) (three : ∀i∈T,(R i).card=3) : Placed R (P∪T) := by
  classical
  have subset : P⊆Tᶜ := fun _ hi=> mem_compl.mpr (disjoint_left.mp dis hi)
  have room : p ≤ Tᶜ.card := by rw [card_compl,Fintype.card_fin,tc]; omega
  obtain ⟨U,sub,away,uc⟩:=exists_subsuperset_card_eq subset pc room
  let RR (i:K) : Finset K := if i∈P∪T then R i else {0,1}
  have same (i : K) (hi:i∈P∪T) : RR i=R i := if_pos hi
  have clear : Disjoint U T := disjoint_left.mpr (fun _ hi=> mem_compl.mp (away hi))
  obtain ⟨h,hh⟩:=solver RR U T clear uc tc (by
    intro i hi
    by_cases inside:i∈P
    · rw [same i (mem_union_left _ inside)]
      exact two i inside
    · have outside : i∉P∪T := fun hx=>(mem_union.mp hx).elim inside (disjoint_left.mp clear hi)
      rw [show RR i=({0,1}:Finset K) from if_neg outside]
      decide) (fun i hi=> by rw [same i (mem_union_right _ hi)]; exact three i hi)
  have keep : P∪T⊆U∪T := fun _ hi=>(mem_union.mp hi).elim
    (fun hp=> mem_union_left _ (sub hp)) (mem_union_right _)
  refine ⟨h,fun i hi j hj ne=>?_⟩
  simpa only [same i hi,same j hj] using hh i (keep hi) j (keep hj) ne

/-- Convert the six counts in a row-family certificate into a placement of
the original labeled rows. Only the two explicitly named inventories need
the separate crossed-pair argument. -/
theorem place_of_coverage {p t : ℕ} (cover : Coverage p t) : ExactRows t p := by
  classical
  intro R P T dis pc tc pairs triples
  let pl:=P.toList.map (tag R)
  let tl:=T.toList.map (tag R)
  have ps (u) (hu : u∈pl) : u∈pairTypes := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hu
    exact shape_of _ 2 pairTypes (pairs _ (mem_toList.mp hi)) (by decide +kernel)
  have ts (u) (hu : u∈tl) : u∈tripleTypes := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hu
    exact shape_of _ 3 tripleTypes (triples _ (mem_toList.mp hi)) (by decide +kernel)
  let a:=pl.count [0,2]
  let b:=pl.count [1,1]
  let c:=tl.count [0,3]
  let d:=tl.count [1,2]
  have pcount : a+b=p := by
    have h:=freq_total pairTypes pl (by decide) ps
    simpa [a,b,pairTypes,freq,pl,pc] using h
  have tcount : c+d=t := by
    have h:=freq_total tripleTypes tl (by decide) ts
    simpa [c,d,tripleTypes,freq,tl,tc] using h
  have porder : pl.Perm (copies pairTypes [a,b]) := grouped pl pairTypes (by decide) ps
  have torder : tl.Perm (copies tripleTypes [c,d]) := grouped tl tripleTypes (by decide) ts
  have inside := parts_mem [c,d]
  have sz : [c,d].sum=t := by simpa using tcount
  rw [sz] at inside
  have ev:=cover a (by omega) [c,d] inside
  rw [show p-a=b by omega] at ev
  obtain ⟨ms,perm,run⟩:=ev
  let ids:=P.toList++T.toList
  have nd : ids.Nodup := List.nodup_append.mpr ⟨P.nodup_toList,T.nodup_toList,by
    intro i hi j hj eq
    subst j
    exact disjoint_left.mp dis (mem_toList.mp hi) (mem_toList.mp hj)⟩
  have ordered : (inventory ms).Perm (ids.map (fun i=> canon (counts 2 (R i)))) := by
    rw [List.map_append]
    exact perm.trans (porder.append torder).symm
  change ToroidalLinkedPairs.joint R (P∪T)
  simpa [ids] using execute R ids nd ms ordered run

end ToroidalSide58Packing
end

section
namespace ToroidalSide58Packing.P21T0
private def words0 : List ℕ := [0xa81]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 21 (parts 2 0) words0=true := by decide +kernel
private def words1 : List ℕ := [0x98408c3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 20 (parts 2 0) words1=true := by decide +kernel
private def words2 : List ℕ := [0x98428a3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 19 (parts 2 0) words2=true := by decide +kernel
private def words3 : List ℕ := [0x9844883]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 18 (parts 2 0) words3=true := by decide +kernel
private def words4 : List ℕ := [0xa0462]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 17 (parts 2 0) words4=true := by decide +kernel
private def words5 : List ℕ := [0x9e482]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 16 (parts 2 0) words5=true := by decide +kernel
private def words6 : List ℕ := [0x9c4a2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 15 (parts 2 0) words6=true := by decide +kernel
private def words7 : List ℕ := [0x9a4c2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 14 (parts 2 0) words7=true := by decide +kernel
private def words8 : List ℕ := [0x984e2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 13 (parts 2 0) words8=true := by decide +kernel
private def words9 : List ℕ := [0x964e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 12 (parts 2 0) words9=true := by decide +kernel
private def words10 : List ℕ := [0x94503]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 11 (parts 2 0) words10=true := by decide +kernel
private def words11 : List ℕ := [0x292503]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 10 (parts 2 0) words11=true := by decide +kernel
private def words12 : List ℕ := [0x290523]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 9 (parts 2 0) words12=true := by decide +kernel
private def words13 : List ℕ := [0x48e523]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 8 (parts 2 0) words13=true := by decide +kernel
private def words14 : List ℕ := [0x48c543]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked14 : readBlock 14 7 (parts 2 0) words14=true := by decide +kernel
private def words15 : List ℕ := [0x68a543]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked15 : readBlock 15 6 (parts 2 0) words15=true := by decide +kernel
private def words16 : List ℕ := [0x688563]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked16 : readBlock 16 5 (parts 2 0) words16=true := by decide +kernel
private def words17 : List ℕ := [0x886563]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked17 : readBlock 17 4 (parts 2 0) words17=true := by decide +kernel
private def words18 : List ℕ := [0x884583]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked18 : readBlock 18 3 (parts 2 0) words18=true := by decide +kernel
private def words19 : List ℕ := [0xa82583]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked19 : readBlock 19 2 (parts 2 0) words19=true := by decide +kernel
private def words20 : List ℕ := [0xa805a3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked20 : readBlock 20 1 (parts 2 0) words20=true := by decide +kernel
private def words21 : List ℕ := [0xc5a2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked21 : readBlock 21 0 (parts 2 0) words21=true := by decide +kernel
theorem coverage : Coverage 21 0 := by
  intro a ha
  interval_cases a
  · exact block_sound _ _ _ _ checked0
  · exact block_sound _ _ _ _ checked1
  · exact block_sound _ _ _ _ checked2
  · exact block_sound _ _ _ _ checked3
  · exact block_sound _ _ _ _ checked4
  · exact block_sound _ _ _ _ checked5
  · exact block_sound _ _ _ _ checked6
  · exact block_sound _ _ _ _ checked7
  · exact block_sound _ _ _ _ checked8
  · exact block_sound _ _ _ _ checked9
  · exact block_sound _ _ _ _ checked10
  · exact block_sound _ _ _ _ checked11
  · exact block_sound _ _ _ _ checked12
  · exact block_sound _ _ _ _ checked13
  · exact block_sound _ _ _ _ checked14
  · exact block_sound _ _ _ _ checked15
  · exact block_sound _ _ _ _ checked16
  · exact block_sound _ _ _ _ checked17
  · exact block_sound _ _ _ _ checked18
  · exact block_sound _ _ _ _ checked19
  · exact block_sound _ _ _ _ checked20
  · exact block_sound _ _ _ _ checked21
end ToroidalSide58Packing.P21T0
end

section
namespace ToroidalSide58Packing.P19T1
private def words0 : List ℕ := [0x97808c3,0x97008c3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 19 (parts 2 1) words0=true := by decide +kernel
private def words1 : List ℕ := [0x9601808a4,0x9601008a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 18 (parts 2 1) words1=true := by decide +kernel
private def words2 : List ℕ := [0x974042884,0x96c042884]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 17 (parts 2 1) words2=true := by decide +kernel
private def words3 : List ℕ := [0x974044864,0x96c044864]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 16 (parts 2 1) words3=true := by decide +kernel
private def words4 : List ℕ := [0x974084464,0x96c084464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 15 (parts 2 1) words4=true := by decide +kernel
private def words5 : List ℕ := [0x974082484,0x96c082484]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 14 (parts 2 1) words5=true := by decide +kernel
private def words6 : List ℕ := [0x99404a3,0x98c04a3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 13 (parts 2 1) words6=true := by decide +kernel
private def words7 : List ℕ := [0x97404c3,0x96c04c3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 12 (parts 2 1) words7=true := by decide +kernel
private def words8 : List ℕ := [0x95404c4,0x94c04c4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 11 (parts 2 1) words8=true := by decide +kernel
private def words9 : List ℕ := [0x93404e4,0x92c04e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 10 (parts 2 1) words9=true := by decide +kernel
private def words10 : List ℕ := [0x291404e4,0xc090523]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 9 (parts 2 1) words10=true := by decide +kernel
private def words11 : List ℕ := [0x28f40504,0xc08e524]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 8 (parts 2 1) words11=true := by decide +kernel
private def words12 : List ℕ := [0x48d40504,0xc08c544]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 7 (parts 2 1) words12=true := by decide +kernel
private def words13 : List ℕ := [0x48b40524,0x2c08a544]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 6 (parts 2 1) words13=true := by decide +kernel
private def words14 : List ℕ := [0x68940524,0xc00288564]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked14 : readBlock 14 5 (parts 2 1) words14=true := by decide +kernel
private def words15 : List ℕ := [0x68740544,0xc00286565]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked15 : readBlock 15 4 (parts 2 1) words15=true := by decide +kernel
private def words16 : List ℕ := [0x88540544,0xc00484584]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked16 : readBlock 16 3 (parts 2 1) words16=true := by decide +kernel
private def words17 : List ℕ := [0x88340564,0xc00482585]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked17 : readBlock 17 2 (parts 2 1) words17=true := by decide +kernel
private def words18 : List ℕ := [0xa8140564,0xc006805a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked18 : readBlock 18 1 (parts 2 1) words18=true := by decide +kernel
private def words19 : List ℕ := [0x9405a3,0xc0065a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked19 : readBlock 19 0 (parts 2 1) words19=true := by decide +kernel
theorem coverage : Coverage 19 1 := by
  intro a ha
  interval_cases a
  · exact block_sound _ _ _ _ checked0
  · exact block_sound _ _ _ _ checked1
  · exact block_sound _ _ _ _ checked2
  · exact block_sound _ _ _ _ checked3
  · exact block_sound _ _ _ _ checked4
  · exact block_sound _ _ _ _ checked5
  · exact block_sound _ _ _ _ checked6
  · exact block_sound _ _ _ _ checked7
  · exact block_sound _ _ _ _ checked8
  · exact block_sound _ _ _ _ checked9
  · exact block_sound _ _ _ _ checked10
  · exact block_sound _ _ _ _ checked11
  · exact block_sound _ _ _ _ checked12
  · exact block_sound _ _ _ _ checked13
  · exact block_sound _ _ _ _ checked14
  · exact block_sound _ _ _ _ checked15
  · exact block_sound _ _ _ _ checked16
  · exact block_sound _ _ _ _ checked17
  · exact block_sound _ _ _ _ checked18
  · exact block_sound _ _ _ _ checked19
end ToroidalSide58Packing.P19T1
end

section
namespace ToroidalSide58Packing.P17T2
private def words0 : List ℕ := [0x95828a3,0x9541008a4,0x95028a3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 17 (parts 2 2) words0=true := by decide +kernel
private def words1 : List ℕ := [0x940182884,0x94014100885,0x940102884]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 16 (parts 2 2) words1=true := by decide +kernel
private def words2 : List ℕ := [0x940382864,0x9540c042865,0x940302864]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 15 (parts 2 2) words2=true := by decide +kernel
private def words3 : List ℕ := [0x954284444,0x9540c084445,0x904302885]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 14 (parts 2 2) words3=true := by decide +kernel
private def words4 : List ℕ := [0x9942463,0x9540c082465,0x28c43028a5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 13 (parts 2 2) words4=true := by decide +kernel
private def words5 : List ℕ := [0x9742483,0x9740c0484,0x48843028c5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 12 (parts 2 2) words5=true := by decide +kernel
private def words6 : List ℕ := [0x95424a3,0x9540c04a4,0x68643028c5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 11 (parts 2 2) words6=true := by decide +kernel
private def words7 : List ℕ := [0x93424a4,0x6844581008c6,0x88443028c5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 10 (parts 2 2) words7=true := by decide +kernel
private def words8 : List ℕ := [0x91424c4,0x9140c04c5,0xa8243028c5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 9 (parts 2 2) words8=true := by decide +kernel
private def words9 : List ℕ := [0x28f424c4,0x28f40c04c5,0xc8043028c5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 8 (parts 2 2) words9=true := by decide +kernel
private def words10 : List ℕ := [0x28d424e4,0xc08d40505,0xc28c523]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 7 (parts 2 2) words10=true := by decide +kernel
private def words11 : List ℕ := [0x48b424e4,0xc08b40525,0xc28a543]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 6 (parts 2 2) words11=true := by decide +kernel
private def words12 : List ℕ := [0x48942504,0x2c08940525,0xc288563]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 5 (parts 2 2) words12=true := by decide +kernel
private def words13 : List ℕ := [0x68742504,0x2c08740545,0xc286564]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 4 (parts 2 2) words13=true := by decide +kernel
private def words14 : List ℕ := [0x68542524,0xc0028540546,0xc284584]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked14 : readBlock 14 3 (parts 2 2) words14=true := by decide +kernel
private def words15 : List ℕ := [0x88342524,0xc0028340566,0x2c282584]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked15 : readBlock 15 2 (parts 2 2) words15=true := by decide +kernel
private def words16 : List ℕ := [0x88142544,0xc0048140566,0x2c2805a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked16 : readBlock 16 1 (parts 2 2) words16=true := by decide +kernel
private def words17 : List ℕ := [0x942563,0xc005405a4,0xc2045a3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked17 : readBlock 17 0 (parts 2 2) words17=true := by decide +kernel
theorem coverage : Coverage 17 2 := by
  intro a ha
  interval_cases a
  · exact block_sound _ _ _ _ checked0
  · exact block_sound _ _ _ _ checked1
  · exact block_sound _ _ _ _ checked2
  · exact block_sound _ _ _ _ checked3
  · exact block_sound _ _ _ _ checked4
  · exact block_sound _ _ _ _ checked5
  · exact block_sound _ _ _ _ checked6
  · exact block_sound _ _ _ _ checked7
  · exact block_sound _ _ _ _ checked8
  · exact block_sound _ _ _ _ checked9
  · exact block_sound _ _ _ _ checked10
  · exact block_sound _ _ _ _ checked11
  · exact block_sound _ _ _ _ checked12
  · exact block_sound _ _ _ _ checked13
  · exact block_sound _ _ _ _ checked14
  · exact block_sound _ _ _ _ checked15
  · exact block_sound _ _ _ _ checked16
  · exact block_sound _ _ _ _ checked17
end ToroidalSide58Packing.P17T2
end

section
namespace ToroidalSide58Packing.P15T3
private def words0 : List ℕ := [0x9384883,0x92c182884,0x934102884,0x9304883]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 15 (parts 2 3) words0=true := by decide +kernel
private def words1 : List ℕ := [0x920184864,0x9240c182865,0x92014102865,0x8f048a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 14 (parts 2 3) words1=true := by decide +kernel
private def words2 : List ℕ := [0x920285844,0x93000382845,0x8e418102886,0x28d048a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 13 (parts 2 3) words2=true := by decide +kernel
private def words3 : List ℕ := [0x9605843,0x8e430182866,0x28c418102886,0x48b048a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 12 (parts 2 3) words3=true := by decide +kernel
private def words4 : List ℕ := [0x9544463,0x28a430182886,0x28b404302886,0x689048a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 11 (parts 2 3) words4=true := by decide +kernel
private def words5 : List ℕ := [0x9344483,0x4864383008a6,0x4874043028a6,0x887048a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 10 (parts 2 3) words5=true := by decide +kernel
private def words6 : List ℕ := [0x9184484,0x6844383008a6,0x6854043028a6,0xa85048a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 9 (parts 2 3) words6=true := by decide +kernel
private def words7 : List ℕ := [0x8f444a4,0x8ec1824a5,0x8834043028a6,0xc83048a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 8 (parts 2 3) words7=true := by decide +kernel
private def words8 : List ℕ := [0x28d444a4,0x2c08d824a5,0xa814043028a6,0xe81048a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 7 (parts 2 3) words8=true := by decide +kernel
private def words9 : List ℕ := [0x28b444c4,0x28ac1424c5,0x2c28b804c5,0xc48a503]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 6 (parts 2 3) words9=true := by decide +kernel
private def words10 : List ℕ := [0x489444c4,0xc08942505,0xc28940524,0xc488523]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 5 (parts 2 3) words10=true := by decide +kernel
private def words11 : List ℕ := [0x487444e4,0x2c08742505,0xc28740544,0xc486543]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 4 (parts 2 3) words11=true := by decide +kernel
private def words12 : List ℕ := [0x685444e4,0x2c08542525,0xc28540545,0xc484563]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 3 (parts 2 3) words12=true := by decide +kernel
private def words13 : List ℕ := [0x68344504,0x4c08342525,0xc28340565,0xc482583]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 2 (parts 2 3) words13=true := by decide +kernel
private def words14 : List ℕ := [0x88144504,0xc0028142546,0x2c28140565,0xc4805a3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked14 : readBlock 14 1 (parts 2 3) words14=true := by decide +kernel
private def words15 : List ℕ := [0x744543,0xc00342565,0xc3405a4,0xc45a3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked15 : readBlock 15 0 (parts 2 3) words15=true := by decide +kernel
theorem coverage : Coverage 15 3 := by
  intro a ha
  interval_cases a
  · exact block_sound _ _ _ _ checked0
  · exact block_sound _ _ _ _ checked1
  · exact block_sound _ _ _ _ checked2
  · exact block_sound _ _ _ _ checked3
  · exact block_sound _ _ _ _ checked4
  · exact block_sound _ _ _ _ checked5
  · exact block_sound _ _ _ _ checked6
  · exact block_sound _ _ _ _ checked7
  · exact block_sound _ _ _ _ checked8
  · exact block_sound _ _ _ _ checked9
  · exact block_sound _ _ _ _ checked10
  · exact block_sound _ _ _ _ checked11
  · exact block_sound _ _ _ _ checked12
  · exact block_sound _ _ _ _ checked13
  · exact block_sound _ _ _ _ checked14
  · exact block_sound _ _ _ _ checked15
end ToroidalSide58Packing.P15T3
end

section
namespace ToroidalSide58Packing.P13T4
private def words0 : List ℕ := [0x99862,0x90c184864,0x914302864,0x914104864,0x99062]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 13 (parts 2 4) words0=true := by decide +kernel
private def words1 : List ℕ := [0x900085864,0x9040c085845,0x8f8302865,0x8d4104885,0x97063]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 12 (parts 2 4) words1=true := by decide +kernel
private def words2 : List ℕ := [0x9403863,0x8c41810182867,0x28d8302865,0x28941048a5,0x295063]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 11 (parts 2 4) words2=true := by decide +kernel
private def words3 : List ℕ := [0x9205863,0x288418500886,0x28841418102887,0x48741048a5,0x28840c104886]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 10 (parts 2 4) words3=true := by decide +kernel
private def words4 : List ℕ := [0x9007863,0x486418500886,0x48641418102887,0x68541048a5,0x48640c104886]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 9 (parts 2 4) words4=true := by decide +kernel
private def words5 : List ℕ := [0x4844386885,0x48443410182887,0x484434302886,0x88341048a5,0x68440c104886]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 8 (parts 2 4) words5=true := by decide +kernel
private def words6 : List ℕ := [0x8d4184485,0x8cc184485,0x682434302886,0xa8141048a5,0x88240c104886]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 7 (parts 2 4) words6=true := by decide +kernel
private def words7 : List ℕ := [0x28b4184485,0x2c08b84485,0x880434302886,0xd41048a4,0xa8040c104886]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 6 (parts 2 4) words7=true := by decide +kernel
private def words8 : List ℕ := [0x289464a4,0x2c0854083824a7,0x2c289824a5,0xc4884580485,0x400cc104885]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 5 (parts 2 4) words8=true := by decide +kernel
private def words9 : List ℕ := [0x487464a4,0x2c08743804c6,0x2c2814085804c7,0xc4814084505,0xc686503]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 4 (parts 2 4) words9=true := by decide +kernel
private def words10 : List ℕ := [0x485464c4,0x2c085444e5,0xc28542524,0xc4814082525,0xc684523]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 3 (parts 2 4) words10=true := by decide +kernel
private def words11 : List ℕ := [0x683464c4,0x2c08344505,0xc28342525,0xc54082544,0xc682543]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 2 (parts 2 4) words11=true := by decide +kernel
private def words12 : List ℕ := [0x681464e4,0x4c08144505,0xc28142545,0xc48140564,0xc480c0564]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 1 (parts 2 4) words12=true := by decide +kernel
private def words13 : List ℕ := [0x746503,0x2c144544,0xc342564,0xc540583,0xc6582]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 0 (parts 2 4) words13=true := by decide +kernel
theorem coverage : Coverage 13 4 := by
  intro a ha
  interval_cases a
  · exact block_sound _ _ _ _ checked0
  · exact block_sound _ _ _ _ checked1
  · exact block_sound _ _ _ _ checked2
  · exact block_sound _ _ _ _ checked3
  · exact block_sound _ _ _ _ checked4
  · exact block_sound _ _ _ _ checked5
  · exact block_sound _ _ _ _ checked6
  · exact block_sound _ _ _ _ checked7
  · exact block_sound _ _ _ _ checked8
  · exact block_sound _ _ _ _ checked9
  · exact block_sound _ _ _ _ checked10
  · exact block_sound _ _ _ _ checked11
  · exact block_sound _ _ _ _ checked12
  · exact block_sound _ _ _ _ checked13
end ToroidalSide58Packing.P13T4
end

section
namespace ToroidalSide58Packing.P11T5
private def words0 : List ℕ := [0x95882,0x8ec085864,0x8ec285844,0x8f4285044,0x8f4085064,0x95082]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 11 (parts 2 5) words0=true := by decide +kernel
private def words1 : List ℕ := [0x8e0083884,0x8e00c083865,0x8b418302866,0x8b4304865,0x8b4087065,0x93083]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 10 (parts 2 5) words1=true := by decide +kernel
private def words2 : List ℕ := [0x8a4085885,0x910003864,0x289418302866,0x2874304885,0x2874089065,0x291083]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 9 (parts 2 5) words2=true := by decide +kernel
private def words3 : List ℕ := [0x2864087885,0x8f0005864,0x487418302866,0x4854304885,0x4854089065,0x48f083]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 8 (parts 2 5) words3=true := by decide +kernel
private def words4 : List ℕ := [0x4844087885,0x8cc045865,0x685418302866,0x6834304885,0x4c083404104887,0x68d083]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 7 (parts 2 5) words4=true := by decide +kernel
private def words5 : List ℕ := [0x8a47884,0x8ac047865,0x8b418300c0467,0x8814304885,0x680c1404104887,0x88b083]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 6 (parts 2 5) words5=true := by decide +kernel
private def words6 : List ℕ := [0x28847884,0xc0884b864,0x289418300c0467,0xb4304884,0x8c1404104886,0xa89083]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 5 (parts 2 5) words6=true := by decide +kernel
private def words7 : List ℕ := [0x28649884,0x2c083408384487,0x2c28784485,0x28641418100c2468,0xd4087064,0x48607084]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 4 (parts 2 5) words7=true := by decide +kernel
private def words8 : List ℕ := [0x48449884,0x2c08543824a6,0x2c2814083824a7,0xc48140824580487,0xc6844580485,0x68407084]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 3 (parts 2 5) words8=true := by decide +kernel
private def words9 : List ℕ := [0x483484a4,0x2c08345804c6,0x2c28343804c6,0xc48342504,0xc74082504,0xc882503]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 2 (parts 2 5) words9=true := by decide +kernel
private def words10 : List ℕ := [0x681484a4,0x2c081464e5,0xc28144505,0xc48142524,0xc48140c0525,0xc680c0524]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 1 (parts 2 5) words10=true := by decide +kernel
private def words11 : List ℕ := [0x5484e3,0x2c146504,0xc344543,0xc542543,0xc540c0544,0xc8542]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 0 (parts 2 5) words11=true := by decide +kernel
theorem coverage : Coverage 11 5 := by
  intro a ha
  interval_cases a
  · exact block_sound _ _ _ _ checked0
  · exact block_sound _ _ _ _ checked1
  · exact block_sound _ _ _ _ checked2
  · exact block_sound _ _ _ _ checked3
  · exact block_sound _ _ _ _ checked4
  · exact block_sound _ _ _ _ checked5
  · exact block_sound _ _ _ _ checked6
  · exact block_sound _ _ _ _ checked7
  · exact block_sound _ _ _ _ checked8
  · exact block_sound _ _ _ _ checked9
  · exact block_sound _ _ _ _ checked10
  · exact block_sound _ _ _ _ checked11
end ToroidalSide58Packing.P11T5
end

section
namespace ToroidalSide58Packing.P9T6
private def words0 : List ℕ := [0x918a2,0x8cc083884,0x90c3863,0x9145043,0x9143063,0x8d4083084,0xc091083]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 9 (parts 2 6) words0=true := by decide +kernel
private def words1 : List ℕ := [0x8f8a3,0x8e00c1884,0x8e40c3864,0x8f45044,0x894285065,0x894085085,0xc08f084]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 8 (parts 2 6) words1=true := by decide +kernel
private def words2 : List ℕ := [0x28d8a3,0x8cc003884,0x8c42c3864,0x2854504865,0x2854287065,0x2854087085,0x2c08d084]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 7 (parts 2 6) words2=true := by decide +kernel
private def words3 : List ℕ := [0x48b8a3,0x8ac043885,0x408a02c3865,0x4834504865,0x4834287065,0x4834087085,0x4c08b084]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 6 (parts 2 6) words3=true := by decide +kernel
private def words4 : List ℕ := [0x6898a3,0x88c045885,0x408804c3865,0x6814504865,0x480014287066,0x480014087086,0x2c00289085]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 5 (parts 2 6) words4=true := by decide +kernel
private def words5 : List ℕ := [0x8878a3,0xc08649884,0x448002c285866,0xc2878500466,0x94287064,0x94087084,0x4c00287085]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 4 (parts 2 6) words5=true := by decide +kernel
private def words6 : List ℕ := [0x484458a4,0xc08449885,0xc2844b864,0x284c1418300c0468,0x284414205066,0x4854005085,0x4c08405085]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 3 (parts 2 6) words6=true := by decide +kernel
private def words7 : List ℕ := [0x682458a4,0x2c08249885,0x2c3408384486,0xc540824582466,0x482414205066,0x6834005085,0x6c08205085]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 2 (parts 2 6) words7=true := by decide +kernel
private def words8 : List ℕ := [0x48002458a5,0x2c08145824a6,0x2c28143824a6,0xc481424580486,0xc681404580486,0x680014005086,0x880c005085]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 1 (parts 2 6) words8=true := by decide +kernel
private def words9 : List ℕ := [0x118a2,0x2c147804c5,0x2c345804c5,0xc544503,0xc742503,0xc940503,0xac005084]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 0 (parts 2 6) words9=true := by decide +kernel
theorem coverage : Coverage 9 6 := by
  intro a ha
  interval_cases a
  · exact block_sound _ _ _ _ checked0
  · exact block_sound _ _ _ _ checked1
  · exact block_sound _ _ _ _ checked2
  · exact block_sound _ _ _ _ checked3
  · exact block_sound _ _ _ _ checked4
  · exact block_sound _ _ _ _ checked5
  · exact block_sound _ _ _ _ checked6
  · exact block_sound _ _ _ _ checked7
  · exact block_sound _ _ _ _ checked8
  · exact block_sound _ _ _ _ checked9
end ToroidalSide58Packing.P9T6
end

section
namespace ToroidalSide58Packing.P7T7
private def words0 : List ℕ := [0x8d8c2,0x8cc18a3,0x8cc3883,0x8cc5863,0x8d45063,0x8d43083,0xc0854087085,0xc28d083]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 7 (parts 2 7) words0=true := by decide +kernel
private def words1 : List ℕ := [0x8b8c3,0x8a00c18a4,0x8a40c3884,0x408ac5864,0x8b45064,0x8b43084,0xc0834087086,0xc28b084]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 6 (parts 2 7) words1=true := by decide +kernel
private def words2 : List ℕ := [0x2898c3,0x8840c18a5,0x40880140c3866,0x4288c5864,0x28945064,0x2834285085,0xc080014087087,0x2c289084]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 5 (parts 2 7) words2=true := by decide +kernel
private def words3 : List ℕ := [0x4878c3,0x86c0438a5,0x408602c3885,0x4486c5864,0x48745064,0x4814285085,0x4c14087085,0x4c287084]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 4 (parts 2 7) words3=true := by decide +kernel
private def words4 : List ℕ := [0x6858c3,0xc084458a5,0x428402c3885,0x4684c5864,0x68545064,0x74285084,0x2c0034085086,0x6c285084]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 3 (parts 2 7) words4=true := by decide +kernel
private def words5 : List ℕ := [0x28240038c5,0x2c082458a5,0xc28249884,0xc48249864,0x4820345065,0x2820543085,0x282c14005086,0x48202c3085]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 2 (parts 2 7) words5=true := by decide +kernel
private def words6 : List ℕ := [0x48040038c5,0x480c0458a5,0xc080c049886,0xc4804b864,0x6800345065,0x4800543085,0x480c14005086,0x68002c3085]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 1 (parts 2 7) words6=true := by decide +kernel
private def words7 : List ℕ := [0xd8c2,0x6c0458a4,0x2c249884,0xc44d863,0xd45063,0xd43083,0x6c14005085,0xcc3083]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 0 (parts 2 7) words7=true := by decide +kernel
theorem coverage : Coverage 7 7 := by
  intro a ha
  interval_cases a
  · exact block_sound _ _ _ _ checked0
  · exact block_sound _ _ _ _ checked1
  · exact block_sound _ _ _ _ checked2
  · exact block_sound _ _ _ _ checked3
  · exact block_sound _ _ _ _ checked4
  · exact block_sound _ _ _ _ checked5
  · exact block_sound _ _ _ _ checked6
  · exact block_sound _ _ _ _ checked7
end ToroidalSide58Packing.P7T7
end

section
namespace ToroidalSide58Packing
open Finset ToroidalSide58Layers

theorem regular (t : ℕ) (ht:t ≤ 7) : Coverage (21-2*t) t := by
  interval_cases t
  · exact P21T0.coverage
  · exact P19T1.coverage
  · exact P17T2.coverage
  · exact P15T3.coverage
  · exact P13T4.coverage
  · exact P11T5.coverage
  · exact P9T6.coverage
  · exact P7T7.coverage

theorem all_rows (R : K→Finset K) (s : Finset K) (r : List ℕ)
    (perm : r.Perm (s.toList.map (fun i=>(R i).card))) (entries : ∀k∈r,k=2 ∨ k=3)
    (allow : ToroidalSide58Strong.permitted (r.count 2) (r.count 3)) : ToroidalLinkedPairs.joint R s := by
  classical
  let f := fun i => (R i).card
  let xs := s.toList.filter (fun i=> f i==3)
  let ys := s.toList.filter (fun i=>!(f i==3))
  have split : (xs++ys).Perm s.toList := List.filter_append_perm _ _
  have nd := split.nodup_iff.mpr s.nodup_toList
  have tx (i) (hi:i∈xs) : f i=3 := beq_iff_eq.mp (List.mem_filter.mp hi).2
  have py (i) (hi:i∈ys) : f i=2 := by
    have h:=List.mem_filter.mp hi
    have occ : f i∈r := perm.mem_iff.mpr (List.mem_map_of_mem (f:=f) h.1)
    rcases entries _ occ with e|e
    · exact e
    · simp [e] at h
  have mx : xs.map f=List.replicate xs.length 3 := List.eq_replicate_iff.mpr
    ⟨by simp,fun x hx=> by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact tx i hi⟩
  have my : ys.map f=List.replicate ys.length 2 := List.eq_replicate_iff.mpr
    ⟨by simp,fun x hx=> by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact py i hi⟩
  have both : r.Perm ((xs++ys).map f) := perm.trans (split.map f).symm
  rw [List.map_append,mx,my] at both
  have cx : r.count 3=xs.length := by simpa [List.count_replicate] using both.count_eq 3
  have cy : r.count 2=ys.length := by simpa [List.count_replicate] using both.count_eq 2
  have sets := (List.toFinset_eq_of_perm _ _ split).trans s.toList_toFinset
  rw [←sets]
  obtain ⟨nx,ny,cross⟩:=List.nodup_append.mp nd
  have pc:=List.toFinset_card_of_nodup ny
  have tc:=List.toFinset_card_of_nodup nx
  have dis : Disjoint ys.toFinset xs.toFinset := disjoint_left.mpr (fun i iy ix=>
    cross i (List.mem_toFinset.mp ix) i (List.mem_toFinset.mp iy) rfl)
  rw [List.toFinset_append,union_comm]

  have py' (i) (hi:i∈ys.toFinset) := py i (List.mem_toFinset.mp hi)
  have tx' (i) (hi:i∈xs.toFinset) := tx i (List.mem_toFinset.mp hi)
  rw [ToroidalSide58Strong.permitted,cy,cx] at allow
  obtain ⟨bound,room⟩:=allow
  exact fewer_pairs (place_of_coverage (regular xs.length bound)) (by omega)
      R _ _ dis (by omega) tc py' tx'

end ToroidalSide58Packing
end

section
/-! The two reduction lemmas below are copied from the pinned side-35 and side-48 reductions. -/
namespace ToroidalSide50Restore
open Finset OMA.S_mo_271115

/-- Restore marks from singleton columns without disturbing the packed core. -/
theorem restoreSingletonCols (n : ℕ) [NeZero n]
    (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n)) (core : Finset (Cell n))
    (base : ∃ v h : Shifts n, ∀ p ∈ core, ∀ q ∈ core,
      (shiftRows h (shiftColumns v p)).2 = (shiftRows h (shiftColumns v q)).2 → p=q)
    (sub : core ⊆ S) (small : ∀ p ∈ S, p ∉ core → ¬ ∃ q ∈ S, q.2 = p.2 ∧ q ≠ p) :
    ∃ v h : Shifts n, ∀ p ∈ S, ∀ q ∈ S,
      (shiftRows h (shiftColumns v p)).2 = (shiftRows h (shiftColumns v q)).2 → p=q := by
  classical
  let row := fun (v : Shifts n) (p : Cell n) => p.1 + v p.2
  let finalCol := fun (v h : Shifts n) (p : Cell n) => p.2 + h (row v p)
  let Packs := fun (S : Finset (Cell n)) => ∃ v h : Shifts n,
    ∀ p ∈ S, ∀ q ∈ S, finalCol v h p = finalCol v h q → p = q
  let HasMate := fun (S : Finset (Cell n)) (p : Cell n) => ∃ q ∈ S, q.2 = p.2 ∧ q ≠ p
  have unused {I : Type} (S : Finset I) (f : I → Fin n) (small : S.card < Fintype.card (Fin n)) :
      ∃ x : Fin n, ∀ p ∈ S, f p ≠ x := by
    classical
    have lt : (S.image f).card < (univ : Finset (Fin n)).card := by
      rw [card_univ]; exact lt_of_le_of_lt card_image_le small
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card lt
    exact ⟨x, fun p hp eq => hx (mem_image.mpr ⟨p,hp,eq⟩)⟩

  have insert_single (S : Finset (Cell n)) (p : Cell n)
      (fresh : ∀ q ∈ S, q.2 ≠ p.2) (small : S.card < Fintype.card (Fin n)) (old : Packs S) :
      Packs (insert p S) := by
    classical
    obtain ⟨v,h,packed⟩ := old
    obtain ⟨r,hr⟩ := unused S (row v) small
    obtain ⟨c,hc⟩ := unused S (finalCol v h) small
    let v' := Function.update v p.2 (r-p.1)
    let h' := Function.update h r (c-p.2)
    have place : finalCol v' h' p = c := by
      have hp : row v' p = r := by simp [row,v',add_sub_cancel]
      simp [finalCol,hp,h',add_sub_cancel]
    have stays (q) (hq : q ∈ S) : finalCol v' h' q = finalCol v h q := by
      have same : row v' q = row v q := by simp [row,v',Function.update_of_ne (fresh q hq)]
      simp [finalCol,same,h',Function.update_of_ne (hr q hq)]
    refine ⟨v',h',?_⟩
    intro a ha b hb eq
    by_cases ap : a = p
    · by_cases bp : b = p
      · exact ap.trans bp.symm
      · have bs := (mem_insert.mp hb).resolve_left bp
        rw [ap, place, stays b bs] at eq
        exact False.elim (hc b bs eq.symm)
    · have areIn := (mem_insert.mp ha).resolve_left ap
      by_cases bp : b = p
      · rw [bp, place, stays a areIn] at eq
        exact False.elim (hc a areIn eq)
      · have bs := (mem_insert.mp hb).resolve_left bp
        exact packed a areIn b bs ((stays a areIn).symm.trans (eq.trans (stays b bs)))

  have restore (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n))
      (core : Finset (Cell n)) (base : Packs core) (sub : core ⊆ S)
      (small : ∀ p ∈ S, p ∉ core → ¬ HasMate S p) : Packs S := by
    classical
    have run (D : Finset (Cell n)) (allowed : D ⊆ S \ core) : Packs (D ∪ core) := by
      induction D using Finset.induction_on with
      | empty => simpa using base
      | @insert p D fresh ih =>
        have hp := mem_sdiff.mp (allowed (mem_insert_self p D))
        have subset : D ∪ core ⊆ S := union_subset (fun q hq => (mem_sdiff.mp (allowed (mem_insert_of_mem hq))).1) sub
        have distinct : p ∉ D ∪ core := by simp [fresh,hp.2]
        have cap : (D ∪ core).card < Fintype.card (Fin n) := by
          have := (card_le_card (insert_subset hp.1 subset)).trans size
          rw [card_insert_of_notMem distinct] at this
          omega
        rw [insert_union]
        apply insert_single _ _ _ cap (ih (fun q hq => allowed (mem_insert_of_mem hq)))
        intro q hq e
        exact small p hp.1 hp.2 ⟨q,subset hq,e,fun eq => distinct (eq ▸ hq)⟩
    simpa [sdiff_union_of_subset sub] using run (S \ core) (Subset.rfl)

  exact restore S size core base sub small

/-- Remove singleton columns, pad to n marks, then restore the removed marks. -/
theorem restore_from_core (n : ℕ) [NeZero n]
    (core_solution : ∀ T : Finset (Cell n), T.card = n →
      (∀ p ∈ T, ∃ q ∈ T, q.2 = p.2 ∧ q ≠ p) →
      ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
        p ∈ T ∧ (shiftRows h (shiftColumns v p)).2 = j) : hasColumnTransversal n := by
  classical
  let row := fun (v : Shifts n) (p : Cell n) => p.1 + v p.2
  let finalCol := fun (v h : Shifts n) (p : Cell n) => p.2 + h (row v p)
  let Packs := fun (S : Finset (Cell n)) => ∃ v h : Shifts n,
    ∀ p ∈ S, ∀ q ∈ S, finalCol v h p = finalCol v h q → p = q
  let HasMate := fun (S : Finset (Cell n)) (p : Cell n) => ∃ q ∈ S, q.2 = p.2 ∧ q ≠ p
  let NoSingletons := fun (S : Finset (Cell n)) => ∀ p ∈ S, HasMate S p
  let Transversal := fun (S : Finset (Cell n)) => ∃ v h : Shifts n, ∀ j : Fin n,
    ∃! p : Cell n, p ∈ S ∧ finalCol v h p = j

  have restore (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n))
      (core : Finset (Cell n)) (base : Packs core) (sub : core ⊆ S)
      (small : ∀ p ∈ S, p ∉ core → ¬ HasMate S p) : Packs S :=
    restoreSingletonCols n S size core base sub small

  have reduce_to_no_singletons
      (solve : ∀ T : Finset (Cell n), T.card = Fintype.card (Fin n) → NoSingletons T → Packs T)
      (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n)) : Packs S := by
    classical
    let core := S.filter (HasMate S)
    have sub : core ⊆ S := filter_subset _ _
    apply restore S size core _ sub (fun p hp h => fun mate => h (mem_filter.mpr ⟨hp,mate⟩))
    by_cases empty : core = ∅
    · rw [empty]; exact ⟨0,0,by simp⟩
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have partners (x) (hx : x ∈ core) : HasMate core x := by
      obtain ⟨q,hq,col,ne⟩ := (mem_filter.mp hx).2
      exact ⟨q,mem_filter.mpr ⟨hq,⟨x,sub hx,col.symm,ne.symm⟩⟩,col,ne⟩
    let strip := (univ : Finset (Fin n)).image (fun y => (y,p.2))
    have full : strip.card = Fintype.card (Fin n) := by
      rw [show strip.card = (univ : Finset (Fin n)).card from card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq),card_univ]
    obtain ⟨T,ct,tu,card⟩ := exists_subsuperset_card_eq (show core ⊆ core ∪ strip from subset_union_left)
      ((card_le_card sub).trans size) (show Fintype.card (Fin n) ≤ (core ∪ strip).card by rw [← full]; exact card_le_card subset_union_right)
    have ok : NoSingletons T := by
      intro x hx
      rcases mem_union.mp (tu hx) with hcore | hstrip
      · obtain ⟨y,hy,col,ne⟩ := partners x hcore
        exact ⟨y,ct hy,col,ne⟩
      · obtain ⟨y,_,hy⟩ := mem_image.mp hstrip
        have col := congrArg (fun pair : Cell n => pair.2) hy
        change p.2 = x.2 at col
        by_cases xp : x=p
        · rw [xp]; obtain ⟨z,hz,eq,ne⟩ := partners p hp; exact ⟨z,ct hz,eq,ne⟩
        · exact ⟨p,ct hp,col,Ne.symm xp⟩
    obtain ⟨v,h,pack⟩ := solve T card ok
    exact ⟨v,h,fun a ha b hb => pack a (ct ha) b (ct hb)⟩

  have transversal_iff_packs (S : Finset (Cell n)) (size : S.card = Fintype.card (Fin n)) :
      Transversal S ↔ Packs S := by
    classical
    constructor
    · rintro ⟨v,h,all⟩
      exact ⟨v,h,fun p hp q hq eq => (all (finalCol v h p)).unique ⟨hp,rfl⟩ ⟨hq,eq.symm⟩⟩
    · rintro ⟨v,h,pack⟩
      let f : S → (Fin n) := fun p => finalCol v h p.val
      have inj : Function.Injective f := fun p q e => Subtype.ext (pack _ p.property _ q.property e)
      have bij := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, by simpa using size⟩
      refine ⟨v,h,fun j => ?_⟩
      obtain ⟨p,hp⟩ := bij.surjective j
      refine ⟨p.val,⟨p.property,hp⟩,fun q hq => ?_⟩
      exact pack q hq.1 p.val p.property (hq.2.trans hp.symm)
  intro S size
  have exactSize : S.card = Fintype.card (Fin n) := by simpa using size
  apply (transversal_iff_packs S exactSize).2
  apply reduce_to_no_singletons _ S exactSize.le
  intro T count noSingles
  exact (transversal_iff_packs T count).1 (core_solution T (by simpa using count) noSingles)

namespace Bridge
open Finset
section
variable {K I : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] [DecidableEq I]
omit [DecidableEq I] in
theorem row_sum (R : I → Finset K) (s : Finset I) (v : I → K) :
    (∑ y, (s.filter (fun i => y-v i∈R i)).card) = ∑ i∈s, (R i).card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change (∑ y : K, (fun z => if z∈R i then 1 else 0) ((Equiv.subRight (v i)) y)) = _
  rw [(Equiv.subRight (v i)).sum_comp (fun z => if z∈R i then (1:ℕ) else 0)]
  simp

theorem finish (T : K → Finset K) (s : Finset K) (light : ∀ i∉s, (T i).card ≤ 1)
    (mass : (∑ y, (T y).card) ≤ Fintype.card K)
    (h₀ : K → K) (ok : ∀ i∈s, ∀ j∈s, i≠j → Disjoint ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T i) (h₀ i)) ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T j) (h₀ j))) :
    ∃ h : K → K, ∀ i j : K, i≠j → Disjoint ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T i) (h i)) ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T j) (h j)) := by
  classical
  let shift := (fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding)
  have run (u : Finset K) (dis : Disjoint u s) : ∃ h : K → K, ∀ i∈s∪u, ∀ j∈s∪u, i≠j →
      Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
    induction u using Finset.induction_on with
    | empty => exact ⟨h₀,by simpa using ok⟩
    | @insert i u fresh ih =>
      obtain ⟨v,hv⟩ := ih (dis.mono_left (subset_insert _ _))
      have hs : i∉s := disjoint_left.mp dis (mem_insert_self _ _)
      have ni : i∉s∪u := by simp [hs,fresh]
      let used := (s∪u).biUnion (fun j => shift (T j) (v j))
      obtain ⟨z,hz⟩ : ∃ z : K, Disjoint (shift (T i) z) used := by
        by_cases zero : (T i).card=0
        · exact ⟨0,by simp [card_eq_zero.mp zero,shift]⟩
        have one : (T i).card=1 := by have := light i hs;omega
        obtain ⟨a,ha⟩ := card_eq_one.mp one
        have uc : used.card≤∑ j∈s∪u, (T j).card := by
          simpa [used,shift] using (card_biUnion_le (s:=s∪u) (t:=fun j => shift (T j) (v j)))
        have sz := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (s∪u))) (by intros; omega)).trans mass
        rw [sum_insert ni,one] at sz
        obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card
          (show used.card<(univ : Finset K).card by rw [card_univ];omega)
        have geom : a+(q-a)=q := by abel
        exact ⟨q-a,by simpa [ha,shift,geom] using hq⟩
      let h := Function.update v i z
      have new (j) (hj : j∈s∪u) : Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
        have ne : j≠i := fun e => ni (e ▸ hj)
        have subset : shift (T j) (v j) ⊆ used := fun _ hy => mem_biUnion.mpr ⟨j,hj,hy⟩
        simpa [h,Function.update_of_ne ne] using hz.mono_right subset
      have eq : s∪insert i u = insert i (s∪u) := by ext; simp
      rw [eq]
      refine ⟨h,fun j hj l hl ne => ?_⟩
      rcases mem_insert.mp hj with hj'|hj'
      · subst j
        exact new _ ((mem_insert.mp hl).resolve_left ne.symm)
      · rcases mem_insert.mp hl with hl'|hl'
        · subst l; exact (new _ hj').symm
        · have nj : j≠i := fun e => ni (e ▸ hj')
          have nl : l≠i := fun e => ni (e ▸ hl')
          simpa [h,Function.update_of_ne nj,Function.update_of_ne nl] using hv j hj' l hl' ne
  obtain ⟨h,works⟩ := run sᶜ disjoint_compl_left
  exact ⟨h,fun i j => works i (by simp) j (by simp)⟩
end

theorem column_sum {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (∑ i, (univ.filter (fun a => (a,i)∈S)).card) = S.card := by
  classical
  simp only [card_filter]
  rw [sum_comm,← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p∈S then (1:ℕ) else 0)]
  simp

/-- Convert a placement of all nonsingleton rows into the board's exact transversal. -/
theorem core {n : ℕ} [NeZero n]
    (prepare : ∀ A : Fin n → Finset (Fin n), (∑ i, (A i).card)=n →
      (∀ i, (A i).Nonempty → 2 ≤ (A i).card) →
      ∃ v h : Fin n → Fin n, ∀ i∈univ.filter (fun y => 2 ≤ (univ.filter (fun i => y-v i∈A i)).card),
        ∀ j∈univ.filter (fun y => 2 ≤ (univ.filter (fun i => y-v i∈A i)).card), i≠j →
        Disjoint ((univ.filter (fun c => i-v c∈A c)).map (Equiv.addRight (h i)).toEmbedding) ((univ.filter (fun c => j-v c∈A c)).map (Equiv.addRight (h j)).toEmbedding))
    (S : Finset (Fin n × Fin n)) (size : S.card = n)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : Fin n → Fin n, ∀ j : Fin n, ∃! p : Fin n × Fin n,
      p ∈ S ∧ p.2+h (p.1+v p.2)=j := by
  classical
  let column := fun (T : Finset (Fin n × Fin n)) (i : Fin n) =>
    univ.filter (fun a => (a,i)∈T)
  let row := fun (B : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (u : Fin n → Fin n) (y : Fin n) =>
    s.filter (fun i => y-u i∈B i)
  let shift := fun (B : Finset (Fin n)) (z : Fin n) => B.map (Equiv.addRight z).toEmbedding
  let A := column S
  have total : (∑ i, (A i).card)=n := (column_sum S).trans size
  have cols (i : Fin n) (hi : (A i).Nonempty) : 2 ≤ (A i).card := by
    obtain ⟨a,ha⟩ := hi
    have mark : (a,i)∈S := (mem_filter.mp ha).2
    obtain ⟨⟨b,j⟩,hb,c,nq⟩ := paired (a,i) mark
    change j=i at c
    subst j
    have bmem : b∈A i := mem_filter.mpr ⟨mem_univ _,hb⟩
    have diff : b≠a := fun h => nq (Prod.ext h rfl)
    exact Finset.one_lt_card.mpr ⟨b,bmem,a,ha,diff⟩
  obtain ⟨v,h₀,apart₀⟩ := prepare A total cols
  let R := row A univ v
  let active := univ.filter (fun y => 2 ≤ (R y).card)
  have light (i : Fin n) (hi : i∉active) : (R i).card ≤ 1 := by
    by_contra! large
    exact hi (mem_filter.mpr ⟨mem_univ _,large⟩)
  have mass : (∑ i, (R i).card) ≤ Fintype.card (Fin n) := by
    change (∑ y, (univ.filter (fun i => y-v i∈A i)).card) ≤ Fintype.card (Fin n)
    rw [row_sum,Fintype.card_fin]
    exact total.le
  obtain ⟨h,apart⟩ := finish R active light mass h₀ apart₀
  let dest (p : S) := p.val.2+h (p.val.1+v p.val.2)
  have inj : Function.Injective dest := by
    rintro ⟨⟨r,i⟩,hi⟩ ⟨⟨w,j⟩,hj⟩ eq
    change i+h (r+v i) = j+h (w+v j) at eq
    have mem (r i : Fin n) (hi : (r,i)∈S) : i+h (r+v i) ∈ shift (R (r+v i)) (h (r+v i)) := by
      apply mem_map.mpr
      exact ⟨i,by simpa [R,row,A,column] using hi,rfl⟩
    have same : r+v i = w+v j := by
      by_contra diff
      exact disjoint_left.mp (apart _ _ diff) (mem r i hi) (eq ▸ mem w j hj)
    rw [same] at eq
    have ij := add_right_cancel eq
    subst j
    exact Subtype.ext (Prod.ext (add_right_cancel same) rfl)
  have both := (Fintype.bijective_iff_injective_and_card dest).mpr ⟨inj,by simpa using size⟩
  refine ⟨v,h,fun j => ?_⟩
  obtain ⟨p,hp⟩ := both.surjective j
  exact ⟨p.val,⟨p.property,hp⟩,fun q hq => congrArg Subtype.val
    (inj (a₁:=(⟨q,hq.1⟩:S)) (a₂:=p) (hq.2.trans hp.symm))⟩
end Bridge
end ToroidalSide50Restore
end

section
namespace ToroidalSide58
open Finset

private def physicalRow (A : Fin 58→Finset (Fin 58)) (v : Fin 58→Fin 58) (y : Fin 58) :=
  univ.filter (fun i=> y-v i∈A i)

/-- Place the rows from the vertical profile and restore the singleton columns of the physical board. -/
theorem physical_of_profiles (permitted : ℕ→ℕ→Prop)
    (vertical : ∀A : Fin 58→Finset (Fin 58),(∑i,(A i).card)=58 →
      (∀i,(A i).Nonempty→2≤(A i).card) → ∃v : Fin 58→Fin 58,∃r:List ℕ,
      r.Perm ((univ.filter (fun y=>2≤(physicalRow A v y).card)).toList.map (fun y=>(physicalRow A v y).card)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ permitted (r.count 2) (r.count 3))
    (horizontal : ∀(R : Fin 58→Finset (Fin 58)) (s : Finset (Fin 58)) (r : List ℕ),
      r.Perm (s.toList.map (fun i=>(R i).card)) → (∀k∈r,k=2 ∨ k=3) →
      permitted (r.count 2) (r.count 3) → ∃h : Fin 58→Fin 58,∀i∈s,∀j∈s,i≠j→
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)) :
    OMA.S_mo_271115.hasColumnTransversal 58 := by
  classical
  apply ToroidalSide50Restore.restore_from_core 58
  apply ToroidalSide50Restore.Bridge.core
  intro A mass paired
  obtain ⟨v,r,perm,entries,budget⟩ := vertical A mass paired
  let R := physicalRow A v
  let s := univ.filter (fun y=>2≤(R y).card)
  obtain ⟨h,apart⟩:=horizontal R s r perm entries budget
  exact ⟨v,h,fun i hi j hj ne=> apart i hi j hj ne⟩

end ToroidalSide58
end

section
namespace ToroidalSide58
/-- Every 58 marked cells on the torus can be moved into distinct columns
by one round of column shifts followed by one round of row shifts. -/
theorem transversal_58 : OMA.S_mo_271115.hasColumnTransversal 58 :=
  physical_of_profiles ToroidalSide58Strong.permitted ToroidalSide58Irreducible.shape58
    ToroidalSide58Packing.all_rows
end ToroidalSide58
end
end ToroidalR8FiftyEight

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1.H4 :=
  ToroidalR8FiftyEight.ToroidalSide58.transversal_58
