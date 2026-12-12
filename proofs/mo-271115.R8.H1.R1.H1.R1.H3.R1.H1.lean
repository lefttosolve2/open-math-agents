import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H3_R1

/-! Rotate columns into rows of the certified sizes.
Credit: @Katsurado
-/

namespace ToroidalR8FiniteBand
section
namespace ToroidalPartial
open Finset
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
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
def curve (n e : ℕ) (sizes : List ℕ) : ℕ :=
  sizes.foldl (fun empty size => empty*(n-size)/n) e
theorem curve_mono (n : ℕ) (sizes : List ℕ) {a b : ℕ} (ab : a ≤ b) :
    curve n a sizes ≤ curve n b sizes := by
  induction sizes generalizing a b with
  | nil => exact ab
  | cons s tail ih =>
    exact ih (Nat.div_le_div_right (Nat.mul_le_mul_right (n-s) ab))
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
namespace ToroidalSide55Strong
open Finset ToroidalSide35Empty
abbrev State := List ℕ
def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f
def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)
def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (55*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))
def permitted (p t : ℕ) : Prop := t ≤ 7 ∧ p≤([18,18,16,14,11,9,7,4] : List ℕ).getD t 0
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
end ToroidalSide55Strong
end
section
namespace ToroidalSide55Irreducible
open ToroidalSide55Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t<8 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=55-r-2*p-3*t
  [55-(y+p+t),y,p,t]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=55-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 55 ∧ (t=0 ∨ bound<55*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound<55*(b*first+c*j)))
private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 3 a [x,y,p,t] [e,f,g,k] [0,b,c,d] =
      ((55*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(55*(e:ℤ)-a*x)+(b:ℤ)*(55*f-a*y)+(c:ℤ)*(55*g-a*p)+(d:ℤ)*(55*k-a*t)=_
  push_cast
  ring
private theorem move_wins (a : ℕ) (rest : List ℕ) (p t b c d nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t (b,c,d) nextCap=true)
    (after : ∀p' t', p'< width nextCap t' → Wins rest (shape rest.sum p' t')) :
    Wins (a::rest) (shape (a+rest.sum) p t) := by
  let y:=55-(a+rest.sum)-2*p-3*t
  let x:=55-(y+p+t)
  let bound:=a*(b*y+c*p+d*t)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t ≤ 55 ∧ (t=0 ∨ bound<55*d) := of_decide_eq_true ok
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
  have sc : 55*(b*f+c*g+d*k) ≤ bound := by
    have z : ((55*(b*f+c*g+d*k):ℕ):ℤ)≤((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound<55*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
end ToroidalSide55Irreducible
end
section
namespace ToroidalSide55Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,3,0),(2,5,0),(1,2,0),(1,22,0),(3,8,0),(13,250,0),(1,17,0),(13,262,0),(1,4,0),(11,225,0),(3,7,0),(12,209,0),(1,15,0),(14,183,0),(3,55,0),(13,207,0),(13,164,0),(2,7,0),(1,1,5),(9,113,61),(1,3,6),(19,252,0),(1,1,6),(1,2,6),(11,270,0),(21,235,0),(1,1,7),(12,253,0),(23,220,0),(13,238,0),(14,225,0),(11,280,0),(11,235,0),(4,77,0),(13,219,0),(13,176,0),(1,3,5),(10,243,0),(10,197,0),(11,180,0),(4,55,0),(11,190,0),(3,44,0),(1,11,0),(13,121,0),(5,103,0),(11,145,0),(10,169,0),(1,16,0),(57,364,0),(71,337,0),(3,4,0),(46,375,0),(61,350,0),(5,6,0),(11,128,0),(49,361,0),(5,26,0),(18,391,0),(7,74,0),(52,349,0),(69,328,0),(7,10,0),(7,9,0),(5,7,0),(1,1,10),(1,1,9),(5,8,43),(1,1,12),(1,1,11),(4,7,38),(53,338,0),(43,350,0),(3,17,0),(31,360,0),(46,335,0),(61,310,0),(17,368,0),(11,115,0),(7,46,0),(5,23,0),(2,3,0),(1,1,8),(5,8,38),(1,2,9),(1,2,10),(4,7,35),(1,2,11),(8,65,0),(29,336,0),(43,309,0),(16,345,0),(31,320,0),(46,295,0),(17,329,0),(11,102,0),(49,283,0),(5,8,0),(4,7,0),(3,5,0),(1,2,7),(1,2,8),(4,7,31),(20,169,0),(29,350,0),(43,323,0),(2,45,0),(31,335,0),(23,155,0),(17,345,0),(33,322,0),(49,299,0),(2,5,14),(1,3,8),(2,5,15),(1,3,9),(2,5,17),(2,5,18),(27,325,0),(5,112,0),(29,309,0),(1,20,0),(31,295,0),(5,9,0),(13,168,153),(1,3,10),(27,338,0),(1,10,12),(3,70,0),(29,323,0),(16,335,0),(1,10,0),(1,4,9),(25,312,0),(1,4,10),(14,325,0),(27,296,0),(29,282,0),(16,295,0),(7,169,0),(15,323,0),(1,24,0),(7,148,0),(5,94,0),(7,127,0),(15,241,0),(3,77,0),(1,4,8),(1,3,7),(61,136,0),(4,3,0),(2,1,0),(1,1,4),(1,1,3),(1,2,5),(71,165,0),(5,4,0),(4,5,15),(4,5,16),(3,4,14),(3,4,15),(79,192,0),(6,5,0),(5,6,22),(4,5,18),(5,6,24),(3,4,17),(7,6,0),(6,7,31),(5,6,26),(5,7,31),(2,3,15),(1,3,11),(1,4,13),(1,1,17),(3,4,19),(6,7,35),(5,7,37),(1,1,13),(1,3,14),(1,1,18),(8,9,0),(7,9,50),(3,4,21),(2,3,18),(1,2,12),(1,1,16),(1,1,28),(4,5,0),(7,10,58),(3,4,24),(1,1,15),(1,1,14),(1,1,23),(1,1,22),(8,11,0),(7,11,66),(7,10,63),(3,4,26),(1,2,13),(7,12,75),(7,11,72),(7,10,69),(1,3,16),(79,325,0),(3,4,33),(7,12,81),(1,4,19),(71,336,0),(85,309,0),(61,345,0),(19,80,0),(91,295,0),(4,5,52),(5,6,62),(3,4,38),(49,352,0),(65,329,0),(9,34,0),(97,283,0),(5,51,0),(13,84,0),(23,105,0),(43,147,0),(19,360,0),(37,341,0),(55,322,0),(73,303,0),(91,284,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)
def gateData0 : Array RowGate := #[
  ⟨[],0x14828c3d14d3,0x0,0⟩,
  ⟨[2],0x1,0x0,0⟩,
  ⟨[3],0xd,0x0,0⟩,
  ⟨[4],0x110620a352,0x13000000000000000000000000000000000000000000000000000000009b991313000000000000000000000000000000000000000000000000000099999999991300000000000000000000000000000000000000000000000099999999999999990000000000000000000000000000000000000000000099999999999999999999000000000000000000000000000000000000009a9a9a999999999999999999990000000000000000000000000000989796000000000000000000000000000000,0⟩,
  ⟨[5],0x114828d3d1,0x1b0000000000000000000000000000000000000000000000000000001818171717000000000000000000000000000000000000000000000000a11818181717171700000000000000000000000000000000000000000000a0131313131313131717000000000000000000000000000000000000009f99999913131313131313131300000000000000000000000000000000009e9999999999991313131313131313000000000000000000000000000000979d9c0000000000000000000000000000,0⟩,
  ⟨[6],0x10624c3d0,0x74535343000000000000000000000000000000000000000000000000000066661b1b1b530000000000000000000000000000000000000000000000a7656565171b1b1b1b0000000000000000000000000000000000000000a6131313171717171717171b0000000000000000000000000000000000a5a413131313131313171717171717000000000000000000000000000000009da3a200000000000000000000000000,0⟩,
  ⟨[7],0x10c520b390,0xaf0000000000000000000000000000000000000000000000000000000000ae4545000000000000000000000000000000000000000000000000000000ad43434242000000000000000000000000000000000000000000000000ac55555353535343000000000000000000000000000000000000000000ab171717661b1b1b1b5353000000000000000000000000000000000000aaa913171717171717171b1b1b1b000000000000000000000000000000009da3a800000000000000000000000000,0⟩,
  ⟨[8],0x8418a34f,0xafb500000000000000000000000000000000000000000000000000000000b44545b3000000000000000000000000000000000000000000000000000056434242424200000000000000000000000000000000000000000000b255555553535343434300000000000000000000000000000000000000b1b017171b1b1b1b1b1b5353530000000000000000000000000000000000a3a800000000000000000000000000,0⟩,
  ⟨[9],0x4314934f,0xbc0000000000000000000000000000000000000000000000000000000000bbbbaf000000000000000000000000000000000000000000000000000000ba464545450000000000000000000000000000000000000000000000b9565643434242424200000000000000000000000000000000000000b8b8b71b1b55535353534343430000000000000000000000000000000000a3a80000b600000000000000000000,0⟩,
  ⟨[10],0x210730e,0xc3c200000000000000000000000000000000000000000000000000000000c1c1c0c000000000000000000000000000000000000000000000000000ba4246464646450000000000000000000000000000000000000000bfbfbe565643434343434242000000000000000000000000000000000000a80000b6bd000000000000000000,0⟩,
  ⟨[11],0xc62ce,0xafb5b50000000000000000000000000000000000000000000000000000c84545b3b3b3000000000000000000000000000000000000000000c7c6c55843424242424646000000000000000000000000000000000000a80000b6bdc40000000000000000,0⟩,
  ⟨[12],0x528d,0xccc1c1c1c000000000000000000000000000000000000000000000cbcac942424646464645000000000000000000000000000000000000000000b6bdc40000000000000000,0⟩,
  ⟨[13],0x420c,0xd0bbbbaf000000000000000000000000000000000000000000000000cfce4646454545b3000000000000000000000000000000000000000000b6bdc400cd000000000000,0⟩,
  ⟨[14],0x8,0xd2d10000000000,0⟩,
  ⟨[15],0x1cc,0xd8d7d6b3c1c1c1000000000000000000000000000000000000000000b6bdc400d5d4d300000000,0⟩,
  ⟨[16],0x7,0xdcdbdad9000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x7,0xa3e0dfdedd0000,0⟩,
  ⟨[18],0x7,0xa3e5e4e3e2e100,0⟩,
  ⟨[19],0x1,0x0,0⟩,
  ⟨[20],0x1,0x0,0⟩,
  ⟨[21],0x1,0x0,0⟩,
  ⟨[22],0x1,0x0,0⟩,
  ⟨[23],0x1,0x0,0⟩,
  ⟨[24],0x1,0x0,0⟩,
  ⟨[25],0x1,0x0,0⟩,
  ⟨[26],0x1,0x0,0⟩,
  ⟨[27],0x1,0x0,0⟩,
  ⟨[55],0x1,0x0,0⟩,
  ⟨[8,7],0x520b,0x65651b1b1b0000000000000000000000000000000000000000000000006565171717171b1b0000000000000000000000000000000000000000006463620000000000000000,6⟩,
  ⟨[8,8],0x31ca,0x721b1b000000000000000000000000000000000000000000000000007171171717171b0000000000000000000000000000000000000000000003036200000000000000,7⟩,
  ⟨[8,10],0x149,0x95181717170000000000000000000000000000000000000000000000020b0b000000000000,9⟩,
  ⟨[9,7],0x31cb,0x5553430000000000000000000000000000000000000000000000000066661b1b1b1b530000000000000000000000000000000000000000006463635200000000000000,6⟩]
def gateData2 : Array RowGate := #[
  ⟨[9,8],0x2189,0x7453000000000000000000000000000000000000000000000000000073731b1b1b1b0000000000000000000000000000000000000000000000030352000000000000,7⟩,
  ⟨[9,9],0x2189,0x725300000000000000000000000000000000000000000000000000007272651b1b1b00000000000000000000000000000000000000000000000b0b0b000000000000,8⟩,
  ⟨[9,11],0x108,0x94951b1b0000000000000000000000000000000000000000000000000105050300000000,10⟩,
  ⟨[10,6],0x31ca,0x56424200000000000000000000000000000000000000000000000000555453535353430000000000000000000000000000000000000000000052344034000000000000,5⟩,
  ⟨[10,7],0x218a,0x564200000000000000000000000000000000000000000000000000006667535353530000000000000000000000000000000000000000000063635252000000000000,6⟩,
  ⟨[10,8],0x149,0x75665353530000000000000000000000000000000000000000000000030352620000000000,7⟩,
  ⟨[10,9],0x1148,0x4300000000000000000000000000000000000000000000000000000074741b53530000000000000000000000000000000000000000000000000b0b7c0000000000,8⟩,
  ⟨[10,10],0x107,0x85721b53000000000000000000000000000000000000000000000000000b0b0300000000,9⟩,
  ⟨[10,11],0xc7,0x72941b0000000000000000000000000000000000000000000000000001050500000000,10⟩,
  ⟨[11,5],0x218b,0x464500000000000000000000000000000000000000000000000000004443434343420000000000000000000000000000000000000000004141403f34000000000000,4⟩,
  ⟨[11,6],0x218a,0x584600000000000000000000000000000000000000000000000000005557434343430000000000000000000000000000000000000000000052524034410000000000,5⟩,
  ⟨[11,7],0x14a,0x55554343430000000000000000000000000000000000000000000063636352620000000000,6⟩,
  ⟨[11,8],0x108,0x767643430000000000000000000000000000000000000000000000000303626300000000,7⟩,
  ⟨[11,9],0x108,0x747453430000000000000000000000000000000000000000000000000b0b0b0300000000,8⟩,
  ⟨[11,10],0x6,0xb0b0b000000,9⟩,
  ⟨[11,11],0xc7,0x8585530000000000000000000000000000000000000000000000000001050505000000,10⟩]
def gateData3 : Array RowGate := #[
  ⟨[11,15],0x45,0x1b0000000000000000000000000000000000000000000000000000000909099300,14⟩,
  ⟨[12,5],0x14b,0x47434242420000000000000000000000000000000000000000004141403f34410000000000,4⟩,
  ⟨[12,6],0x109,0x564342420000000000000000000000000000000000000000000000524034415200000000,5⟩,
  ⟨[12,7],0x109,0x565643420000000000000000000000000000000000000000000000636352626300000000,6⟩,
  ⟨[12,8],0x6,0x626303000000,7⟩,
  ⟨[12,9],0xc7,0x7e7d43000000000000000000000000000000000000000000000000000b0b030b000000,8⟩,
  ⟨[12,10],0xc7,0x87854300000000000000000000000000000000000000000000000000020b0b0b860000,9⟩,
  ⟨[12,11],0x5,0x505010000,10⟩,
  ⟨[12,12],0x86,0x85530000000000000000000000000000000000000000000000000000010505018e00,11⟩,
  ⟨[13,5],0x7,0x34414800000000,4⟩,
  ⟨[13,6],0x6,0x415259000000,5⟩,
  ⟨[13,7],0x6,0x626368000000,6⟩,
  ⟨[13,8],0x6,0x626303770000,7⟩,
  ⟨[13,9],0x86,0x804200000000000000000000000000000000000000000000000000000b030b7f0000,8⟩,
  ⟨[13,10],0x5,0xb0b898800,9⟩,
  ⟨[13,11],0x5,0x505018c00,10⟩]
def gateData4 : Array RowGate := #[
  ⟨[13,12],0x5,0x105018f00,11⟩,
  ⟨[13,13],0x5,0x101019100,12⟩,
  ⟨[14,4],0x7,0x34333200000000,3⟩,
  ⟨[14,5],0x6,0x414a49000000,4⟩,
  ⟨[14,6],0x6,0x41525b5a0000,5⟩,
  ⟨[14,7],0x6,0x62636a690000,6⟩,
  ⟨[14,8],0x5,0x6303797800,7⟩,
  ⟨[14,9],0x5,0xb0b828100,8⟩,
  ⟨[14,10],0x5,0xb0b8a2e00,9⟩,
  ⟨[14,11],0x5,0x505018d00,10⟩,
  ⟨[14,12],0x4,0x5019000,11⟩,
  ⟨[14,13],0x4,0x1019200,12⟩,
  ⟨[14,14],0x1,0x0,13⟩,
  ⟨[15,4],0x6,0x373635000000,3⟩,
  ⟨[15,5],0x6,0x414d4c4b0000,4⟩,
  ⟨[15,6],0x6,0x41525e5d5c00,5⟩]
def gateData5 : Array RowGate := #[
  ⟨[15,7],0x5,0x636d6c6b00,6⟩,
  ⟨[15,8],0x5,0x63037b7a00,7⟩,
  ⟨[15,9],0x5,0xb0b848300,8⟩,
  ⟨[15,10],0x5,0xb0b028b00,9⟩,
  ⟨[15,11],0x1,0x0,10⟩,
  ⟨[15,12],0x1,0x0,11⟩,
  ⟨[15,13],0x1,0x0,12⟩,
  ⟨[15,14],0x1,0x0,13⟩,
  ⟨[15,15],0x1,0x0,14⟩,
  ⟨[16,4],0x6,0x373a39380000,3⟩,
  ⟨[16,5],0x6,0x4151504f4e00,4⟩,
  ⟨[16,6],0x5,0x5261605f00,5⟩,
  ⟨[16,7],0x5,0x63706f6e00,6⟩,
  ⟨[16,8],0x1,0x0,7⟩,
  ⟨[16,9],0x1,0x0,8⟩,
  ⟨[16,10],0x1,0x0,9⟩]
def gateData6 : Array RowGate := #[
  ⟨[16,11],0x1,0x0,10⟩,
  ⟨[16,12],0x1,0x0,11⟩,
  ⟨[16,13],0x1,0x0,12⟩,
  ⟨[16,14],0x1,0x0,13⟩,
  ⟨[16,15],0x1,0x0,14⟩,
  ⟨[16,16],0x1,0x0,15⟩,
  ⟨[17,4],0x6,0x373e3d3c3b00,3⟩,
  ⟨[17,5],0x1,0x0,4⟩,
  ⟨[17,6],0x1,0x0,5⟩,
  ⟨[17,7],0x1,0x0,6⟩,
  ⟨[17,8],0x1,0x0,7⟩,
  ⟨[17,9],0x1,0x0,8⟩,
  ⟨[17,10],0x1,0x0,9⟩,
  ⟨[17,11],0x1,0x0,10⟩,
  ⟨[17,12],0x1,0x0,11⟩,
  ⟨[17,13],0x1,0x0,12⟩]
def gateData7 : Array RowGate := #[
  ⟨[17,14],0x1,0x0,13⟩,
  ⟨[17,15],0x1,0x0,14⟩,
  ⟨[17,16],0x1,0x0,15⟩,
  ⟨[17,17],0x1,0x0,16⟩,
  ⟨[18,4],0x1,0x0,3⟩,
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
  ⟨[18,15],0x1,0x0,14⟩]
def gateData8 : Array RowGate := #[
  ⟨[18,16],0x1,0x0,15⟩,
  ⟨[18,17],0x1,0x0,16⟩,
  ⟨[18,18],0x1,0x0,17⟩,
  ⟨[19,3],0x1,0x0,2⟩,
  ⟨[19,4],0x1,0x0,3⟩,
  ⟨[19,5],0x1,0x0,4⟩,
  ⟨[19,6],0x1,0x0,5⟩,
  ⟨[19,7],0x1,0x0,6⟩,
  ⟨[19,8],0x1,0x0,7⟩,
  ⟨[19,9],0x1,0x0,8⟩,
  ⟨[19,10],0x1,0x0,9⟩,
  ⟨[19,11],0x1,0x0,10⟩,
  ⟨[19,12],0x1,0x0,11⟩,
  ⟨[19,13],0x1,0x0,12⟩,
  ⟨[19,14],0x1,0x0,13⟩,
  ⟨[19,15],0x1,0x0,14⟩]
def gateData9 : Array RowGate := #[
  ⟨[19,16],0x1,0x0,15⟩,
  ⟨[19,17],0x1,0x0,16⟩,
  ⟨[20,3],0x1,0x0,2⟩,
  ⟨[20,4],0x1,0x0,3⟩,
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
  ⟨[21,3],0x1,0x0,2⟩]
def gateData10 : Array RowGate := #[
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
  ⟨[22,3],0x1,0x0,2⟩,
  ⟨[22,4],0x1,0x0,3⟩,
  ⟨[22,5],0x1,0x0,4⟩,
  ⟨[22,6],0x1,0x0,5⟩,
  ⟨[22,7],0x1,0x0,6⟩,
  ⟨[22,8],0x1,0x0,7⟩]
def gateData11 : Array RowGate := #[
  ⟨[22,9],0x1,0x0,8⟩,
  ⟨[22,10],0x1,0x0,9⟩,
  ⟨[22,11],0x1,0x0,10⟩,
  ⟨[23,3],0x1,0x0,2⟩,
  ⟨[23,4],0x1,0x0,3⟩,
  ⟨[23,5],0x1,0x0,4⟩,
  ⟨[23,6],0x1,0x0,5⟩,
  ⟨[23,7],0x1,0x0,6⟩,
  ⟨[23,8],0x1,0x0,7⟩,
  ⟨[23,9],0x1,0x0,8⟩,
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩,
  ⟨[24,5],0x1,0x0,4⟩,
  ⟨[24,6],0x1,0x0,5⟩,
  ⟨[24,7],0x1,0x0,6⟩,
  ⟨[25,3],0x1,0x0,2⟩]
def gateData12 : Array RowGate := #[
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[28,27],0x1,0x0,26⟩,
  ⟨[29,26],0x1,0x0,25⟩,
  ⟨[30,25],0x1,0x0,24⟩,
  ⟨[31,24],0x1,0x0,23⟩,
  ⟨[32,23],0x1,0x0,22⟩,
  ⟨[33,22],0x1,0x0,21⟩,
  ⟨[34,21],0x1,0x0,20⟩,
  ⟨[35,20],0x1,0x0,19⟩,
  ⟨[36,19],0x1,0x0,18⟩,
  ⟨[37,18],0x1,0x0,17⟩,
  ⟨[38,17],0x1,0x0,16⟩,
  ⟨[39,16],0x1,0x0,15⟩,
  ⟨[40,15],0x1,0x0,14⟩]
def gateData13 : Array RowGate := #[
  ⟨[41,14],0x1,0x0,13⟩,
  ⟨[42,13],0x1,0x0,12⟩,
  ⟨[43,12],0x1,0x0,11⟩,
  ⟨[44,11],0x1,0x0,10⟩,
  ⟨[45,10],0x1,0x0,9⟩,
  ⟨[46,9],0x1,0x0,8⟩,
  ⟨[47,8],0x1,0x0,7⟩,
  ⟨[48,7],0x1,0x0,6⟩,
  ⟨[49,6],0x1,0x0,5⟩,
  ⟨[50,5],0x1,0x0,4⟩,
  ⟨[51,4],0x1,0x0,3⟩,
  ⟨[52,3],0x1,0x0,2⟩,
  ⟨[53,2],0x1,0x0,1⟩,
  ⟨[8,8,7],0xc7,0x1514130000000000000000000000000000000000000000000000000003030b05000000,28⟩,
  ⟨[8,8,8],0x86,0x2513000000000000000000000000000000000000000000000000000002020b020000,29⟩,
  ⟨[9,8,7],0xc6,0x1518170000000000000000000000000000000000000000000000000000030b05160000,28⟩]
def gateData14 : Array RowGate := #[
  ⟨[9,8,8],0x85,0x1517000000000000000000000000000000000000000000000000000000020b022600,29⟩,
  ⟨[9,9,7],0x86,0x15170000000000000000000000000000000000000000000000000000010105010000,31⟩,
  ⟨[9,9,8],0x4,0x2022700,32⟩,
  ⟨[9,9,9],0x45,0x130000000000000000000000000000000000000000000000000000000202022e00,33⟩,
  ⟨[9,9,11],0x4,0x1013000,34⟩,
  ⟨[9,10,9],0x44,0x130000000000000000000000000000000000000000000000000000000002023100,38⟩,
  ⟨[10,8,7],0x45,0x1b0000000000000000000000000000000000000000000000000000000b051a1900,28⟩,
  ⟨[10,8,8],0x4,0xb020a00,29⟩,
  ⟨[10,9,7],0x4,0x5012000,31⟩,
  ⟨[10,9,8],0x4,0x2022800,32⟩,
  ⟨[10,9,9],0x4,0x2022a00,33⟩,
  ⟨[10,10,6],0x4,0xb020a00,35⟩,
  ⟨[10,10,7],0x4,0x1012100,36⟩,
  ⟨[10,10,8],0x4,0x1012a00,37⟩,
  ⟨[10,10,9],0x3,0x22f00,38⟩,
  ⟨[10,10,10],0x3,0x20300,39⟩]
def gateData15 : Array RowGate := #[
  ⟨[10,10,11],0x3,0x10100,40⟩,
  ⟨[10,11,11],0x3,0x10100,47⟩,
  ⟨[10,11,15],0x2,0x100,48⟩,
  ⟨[10,13,13],0x2,0x900,65⟩,
  ⟨[11,8,7],0x4,0x51d1c00,28⟩,
  ⟨[11,8,8],0x4,0xb020c00,29⟩,
  ⟨[11,8,10],0x4,0x1012b00,30⟩,
  ⟨[11,9,7],0x4,0x5010400,31⟩,
  ⟨[11,9,8],0x4,0x2022900,32⟩,
  ⟨[11,9,9],0x44,0x170000000000000000000000000000000000000000000000000000000002022b00,33⟩,
  ⟨[11,10,6],0x4,0xb020c00,35⟩,
  ⟨[11,10,7],0x4,0x1010f00,36⟩,
  ⟨[11,10,8],0x4,0x1012b00,37⟩,
  ⟨[11,10,9],0x3,0x22c00,38⟩,
  ⟨[11,10,10],0x1,0x0,39⟩,
  ⟨[11,11,5],0x4,0x5010400,41⟩]
def gateData16 : Array RowGate := #[
  ⟨[11,11,6],0x4,0x1010f00,42⟩,
  ⟨[11,11,7],0x4,0x12122200,43⟩,
  ⟨[11,11,8],0x3,0x12c00,44⟩,
  ⟨[11,11,9],0x3,0x10100,45⟩,
  ⟨[11,11,10],0x1,0x0,46⟩,
  ⟨[11,11,11],0x3,0x10100,47⟩,
  ⟨[11,12,12],0x2,0x100,56⟩,
  ⟨[12,8,7],0x4,0x5031e00,28⟩,
  ⟨[12,8,8],0x4,0xb020d00,29⟩,
  ⟨[12,9,7],0x4,0x5010600,31⟩,
  ⟨[12,9,8],0x1,0x0,32⟩,
  ⟨[12,9,9],0x3,0x21100,33⟩,
  ⟨[12,10,6],0x4,0xb020d00,35⟩,
  ⟨[12,10,7],0x4,0x1011000,36⟩,
  ⟨[12,10,8],0x3,0x10100,37⟩,
  ⟨[12,10,9],0x3,0x22d00,38⟩]
def gateData17 : Array RowGate := #[
  ⟨[12,10,10],0x1,0x0,39⟩,
  ⟨[12,11,5],0x4,0x5010600,41⟩,
  ⟨[12,11,6],0x4,0x1011000,42⟩,
  ⟨[12,11,7],0x3,0x122300,43⟩,
  ⟨[12,11,8],0x3,0x12d00,44⟩,
  ⟨[12,11,9],0x1,0x0,45⟩,
  ⟨[12,11,10],0x1,0x0,46⟩,
  ⟨[12,11,11],0x1,0x0,47⟩,
  ⟨[12,12,5],0x4,0x9090800,49⟩,
  ⟨[12,12,6],0x3,0x121100,50⟩,
  ⟨[12,12,7],0x3,0x122400,51⟩,
  ⟨[12,12,8],0x1,0x0,52⟩,
  ⟨[12,12,9],0x1,0x0,53⟩,
  ⟨[12,12,10],0x1,0x0,54⟩,
  ⟨[12,12,11],0x1,0x0,55⟩,
  ⟨[12,12,12],0x1,0x0,56⟩]
def gateData18 : Array RowGate := #[
  ⟨[13,8,7],0x4,0x5031f00,28⟩,
  ⟨[13,8,8],0x4,0x2020e00,29⟩,
  ⟨[13,9,7],0x4,0x1010700,31⟩,
  ⟨[13,9,8],0x1,0x0,32⟩,
  ⟨[13,9,9],0x1,0x0,33⟩,
  ⟨[13,10,6],0x4,0x2020e00,35⟩,
  ⟨[13,10,7],0x1,0x0,36⟩,
  ⟨[13,10,8],0x1,0x0,37⟩,
  ⟨[13,10,9],0x1,0x0,38⟩,
  ⟨[13,10,10],0x1,0x0,39⟩,
  ⟨[13,11,5],0x4,0x1010700,41⟩,
  ⟨[13,11,6],0x1,0x0,42⟩,
  ⟨[13,11,7],0x1,0x0,43⟩,
  ⟨[13,11,8],0x1,0x0,44⟩,
  ⟨[13,11,9],0x1,0x0,45⟩,
  ⟨[13,11,10],0x1,0x0,46⟩]
def gateData19 : Array RowGate := #[
  ⟨[13,11,11],0x1,0x0,47⟩,
  ⟨[13,12,5],0x1,0x0,49⟩,
  ⟨[13,12,6],0x1,0x0,50⟩,
  ⟨[13,12,7],0x1,0x0,51⟩,
  ⟨[13,12,8],0x1,0x0,52⟩,
  ⟨[13,12,9],0x1,0x0,53⟩,
  ⟨[13,12,10],0x1,0x0,54⟩,
  ⟨[13,12,11],0x1,0x0,55⟩,
  ⟨[13,12,12],0x1,0x0,56⟩,
  ⟨[13,13,5],0x1,0x0,57⟩,
  ⟨[13,13,6],0x1,0x0,58⟩,
  ⟨[13,13,7],0x1,0x0,59⟩,
  ⟨[13,13,8],0x1,0x0,60⟩,
  ⟨[13,13,9],0x2,0x100,61⟩,
  ⟨[13,13,10],0x1,0x0,62⟩,
  ⟨[13,13,11],0x1,0x0,63⟩]
def gateData20 : Array RowGate := #[
  ⟨[13,13,12],0x1,0x0,64⟩,
  ⟨[13,13,13],0x1,0x0,65⟩,
  ⟨[14,8,7],0x1,0x0,28⟩,
  ⟨[14,8,8],0x1,0x0,29⟩,
  ⟨[14,9,7],0x1,0x0,31⟩,
  ⟨[14,9,8],0x1,0x0,32⟩,
  ⟨[14,9,9],0x1,0x0,33⟩,
  ⟨[14,10,6],0x1,0x0,35⟩,
  ⟨[14,10,7],0x1,0x0,36⟩,
  ⟨[14,10,8],0x1,0x0,37⟩,
  ⟨[14,10,9],0x1,0x0,38⟩,
  ⟨[14,10,10],0x1,0x0,39⟩,
  ⟨[14,11,5],0x1,0x0,41⟩,
  ⟨[14,11,6],0x1,0x0,42⟩,
  ⟨[14,11,7],0x1,0x0,43⟩,
  ⟨[14,11,8],0x1,0x0,44⟩]
def gateData21 : Array RowGate := #[
  ⟨[14,11,9],0x1,0x0,45⟩,
  ⟨[14,11,10],0x1,0x0,46⟩,
  ⟨[14,11,11],0x1,0x0,47⟩,
  ⟨[14,12,5],0x1,0x0,49⟩,
  ⟨[14,12,6],0x1,0x0,50⟩,
  ⟨[14,12,7],0x1,0x0,51⟩,
  ⟨[14,12,8],0x1,0x0,52⟩,
  ⟨[14,12,9],0x2,0x100,53⟩,
  ⟨[14,12,10],0x2,0x100,54⟩,
  ⟨[14,12,11],0x1,0x0,55⟩,
  ⟨[14,12,12],0x1,0x0,56⟩,
  ⟨[14,13,5],0x1,0x0,57⟩,
  ⟨[14,13,6],0x1,0x0,58⟩,
  ⟨[14,13,7],0x1,0x0,59⟩,
  ⟨[14,13,8],0x1,0x0,60⟩,
  ⟨[14,13,9],0x1,0x0,61⟩]
def gateData22 : Array RowGate := #[
  ⟨[14,13,10],0x1,0x0,62⟩,
  ⟨[14,13,11],0x1,0x0,63⟩,
  ⟨[14,13,12],0x1,0x0,64⟩,
  ⟨[14,13,13],0x1,0x0,65⟩,
  ⟨[14,14,4],0x1,0x0,66⟩,
  ⟨[14,14,5],0x1,0x0,67⟩,
  ⟨[14,14,6],0x1,0x0,68⟩,
  ⟨[14,14,7],0x1,0x0,69⟩,
  ⟨[14,14,8],0x1,0x0,70⟩,
  ⟨[14,14,9],0x1,0x0,71⟩,
  ⟨[14,14,10],0x1,0x0,72⟩,
  ⟨[14,14,11],0x1,0x0,73⟩,
  ⟨[14,14,12],0x1,0x0,74⟩,
  ⟨[14,14,13],0x1,0x0,75⟩,
  ⟨[15,8,7],0x1,0x0,28⟩,
  ⟨[15,8,8],0x1,0x0,29⟩]
def gateData23 : Array RowGate := #[
  ⟨[15,9,7],0x1,0x0,31⟩,
  ⟨[15,9,8],0x1,0x0,32⟩,
  ⟨[15,9,9],0x1,0x0,33⟩,
  ⟨[15,10,6],0x1,0x0,35⟩,
  ⟨[15,10,7],0x1,0x0,36⟩,
  ⟨[15,10,8],0x1,0x0,37⟩,
  ⟨[15,10,9],0x1,0x0,38⟩,
  ⟨[15,10,10],0x1,0x0,39⟩,
  ⟨[15,11,5],0x1,0x0,41⟩,
  ⟨[15,11,6],0x1,0x0,42⟩,
  ⟨[15,11,7],0x1,0x0,43⟩,
  ⟨[15,11,8],0x1,0x0,44⟩,
  ⟨[15,11,9],0x1,0x0,45⟩,
  ⟨[15,11,10],0x1,0x0,46⟩,
  ⟨[15,11,11],0x1,0x0,47⟩,
  ⟨[15,12,5],0x1,0x0,49⟩]
def gateData24 : Array RowGate := #[
  ⟨[15,12,6],0x1,0x0,50⟩,
  ⟨[15,12,7],0x1,0x0,51⟩,
  ⟨[15,12,8],0x1,0x0,52⟩,
  ⟨[15,12,9],0x1,0x0,53⟩,
  ⟨[15,12,10],0x1,0x0,54⟩,
  ⟨[15,12,11],0x1,0x0,55⟩,
  ⟨[15,12,12],0x1,0x0,56⟩,
  ⟨[15,13,5],0x1,0x0,57⟩,
  ⟨[15,13,6],0x1,0x0,58⟩,
  ⟨[15,13,7],0x1,0x0,59⟩,
  ⟨[15,13,8],0x1,0x0,60⟩,
  ⟨[15,13,9],0x1,0x0,61⟩,
  ⟨[15,13,10],0x1,0x0,62⟩,
  ⟨[15,13,11],0x1,0x0,63⟩,
  ⟨[15,13,12],0x1,0x0,64⟩,
  ⟨[15,14,4],0x1,0x0,66⟩]
def gateData25 : Array RowGate := #[
  ⟨[15,14,5],0x1,0x0,67⟩,
  ⟨[15,14,6],0x1,0x0,68⟩,
  ⟨[15,14,7],0x1,0x0,69⟩,
  ⟨[15,14,8],0x1,0x0,70⟩,
  ⟨[15,14,9],0x1,0x0,71⟩,
  ⟨[15,14,10],0x1,0x0,72⟩,
  ⟨[15,14,11],0x1,0x0,73⟩,
  ⟨[15,15,4],0x1,0x0,77⟩,
  ⟨[15,15,5],0x1,0x0,78⟩,
  ⟨[15,15,6],0x1,0x0,79⟩,
  ⟨[15,15,7],0x1,0x0,80⟩,
  ⟨[15,15,8],0x1,0x0,81⟩,
  ⟨[15,15,9],0x1,0x0,82⟩,
  ⟨[15,15,10],0x1,0x0,83⟩,
  ⟨[16,8,7],0x1,0x0,28⟩,
  ⟨[16,8,8],0x1,0x0,29⟩]
def gateData26 : Array RowGate := #[
  ⟨[16,9,7],0x1,0x0,31⟩,
  ⟨[16,9,8],0x1,0x0,32⟩,
  ⟨[16,9,9],0x1,0x0,33⟩,
  ⟨[16,10,6],0x1,0x0,35⟩,
  ⟨[16,10,7],0x1,0x0,36⟩,
  ⟨[16,10,8],0x1,0x0,37⟩,
  ⟨[16,10,9],0x1,0x0,38⟩,
  ⟨[16,10,10],0x1,0x0,39⟩,
  ⟨[16,11,5],0x1,0x0,41⟩,
  ⟨[16,11,6],0x1,0x0,42⟩,
  ⟨[16,11,7],0x1,0x0,43⟩,
  ⟨[16,11,8],0x1,0x0,44⟩,
  ⟨[16,11,9],0x1,0x0,45⟩,
  ⟨[16,11,10],0x1,0x0,46⟩,
  ⟨[16,11,11],0x1,0x0,47⟩,
  ⟨[16,12,5],0x1,0x0,49⟩]
def gateData27 : Array RowGate := #[
  ⟨[16,12,6],0x1,0x0,50⟩,
  ⟨[16,12,7],0x1,0x0,51⟩,
  ⟨[16,12,8],0x1,0x0,52⟩,
  ⟨[16,12,9],0x1,0x0,53⟩,
  ⟨[16,12,10],0x1,0x0,54⟩,
  ⟨[16,12,11],0x1,0x0,55⟩,
  ⟨[16,13,5],0x1,0x0,57⟩,
  ⟨[16,13,6],0x1,0x0,58⟩,
  ⟨[16,13,7],0x1,0x0,59⟩,
  ⟨[16,13,8],0x1,0x0,60⟩,
  ⟨[16,13,9],0x1,0x0,61⟩,
  ⟨[16,13,10],0x1,0x0,62⟩,
  ⟨[16,14,4],0x1,0x0,66⟩,
  ⟨[16,14,5],0x1,0x0,67⟩,
  ⟨[16,14,6],0x1,0x0,68⟩,
  ⟨[16,14,7],0x1,0x0,69⟩]
def gateData28 : Array RowGate := #[
  ⟨[16,14,8],0x1,0x0,70⟩,
  ⟨[16,14,9],0x1,0x0,71⟩,
  ⟨[16,15,4],0x1,0x0,77⟩,
  ⟨[16,15,5],0x1,0x0,78⟩,
  ⟨[16,15,6],0x1,0x0,79⟩,
  ⟨[16,15,7],0x1,0x0,80⟩,
  ⟨[16,15,8],0x1,0x0,81⟩,
  ⟨[16,16,4],0x1,0x0,89⟩,
  ⟨[16,16,5],0x1,0x0,90⟩,
  ⟨[16,16,6],0x1,0x0,91⟩,
  ⟨[16,16,7],0x1,0x0,92⟩,
  ⟨[17,8,7],0x1,0x0,28⟩,
  ⟨[17,8,8],0x1,0x0,29⟩,
  ⟨[17,9,7],0x1,0x0,31⟩,
  ⟨[17,9,8],0x1,0x0,32⟩,
  ⟨[17,9,9],0x1,0x0,33⟩]
def gateData29 : Array RowGate := #[
  ⟨[17,10,6],0x1,0x0,35⟩,
  ⟨[17,10,7],0x1,0x0,36⟩,
  ⟨[17,10,8],0x1,0x0,37⟩,
  ⟨[17,10,9],0x1,0x0,38⟩,
  ⟨[17,10,10],0x1,0x0,39⟩,
  ⟨[17,11,5],0x1,0x0,41⟩,
  ⟨[17,11,6],0x1,0x0,42⟩,
  ⟨[17,11,7],0x1,0x0,43⟩,
  ⟨[17,11,8],0x1,0x0,44⟩,
  ⟨[17,11,9],0x1,0x0,45⟩,
  ⟨[17,11,10],0x1,0x0,46⟩,
  ⟨[17,12,5],0x1,0x0,49⟩,
  ⟨[17,12,6],0x1,0x0,50⟩,
  ⟨[17,12,7],0x1,0x0,51⟩,
  ⟨[17,12,8],0x1,0x0,52⟩,
  ⟨[17,12,9],0x1,0x0,53⟩]
def gateData30 : Array RowGate := #[
  ⟨[17,13,5],0x1,0x0,57⟩,
  ⟨[17,13,6],0x1,0x0,58⟩,
  ⟨[17,13,7],0x1,0x0,59⟩,
  ⟨[17,13,8],0x1,0x0,60⟩,
  ⟨[17,14,4],0x1,0x0,66⟩,
  ⟨[17,14,5],0x1,0x0,67⟩,
  ⟨[17,14,6],0x1,0x0,68⟩,
  ⟨[17,14,7],0x1,0x0,69⟩,
  ⟨[17,15,4],0x1,0x0,77⟩,
  ⟨[17,15,5],0x1,0x0,78⟩,
  ⟨[17,15,6],0x1,0x0,79⟩,
  ⟨[17,16,4],0x1,0x0,89⟩,
  ⟨[17,16,5],0x1,0x0,90⟩,
  ⟨[17,17,4],0x1,0x0,102⟩,
  ⟨[18,8,7],0x1,0x0,28⟩,
  ⟨[18,8,8],0x1,0x0,29⟩]
def gateData31 : Array RowGate := #[
  ⟨[18,9,7],0x1,0x0,31⟩,
  ⟨[18,9,8],0x1,0x0,32⟩,
  ⟨[18,9,9],0x1,0x0,33⟩,
  ⟨[18,10,6],0x1,0x0,35⟩,
  ⟨[18,10,7],0x1,0x0,36⟩,
  ⟨[18,10,8],0x1,0x0,37⟩,
  ⟨[18,10,9],0x1,0x0,38⟩,
  ⟨[18,11,5],0x1,0x0,41⟩,
  ⟨[18,11,6],0x1,0x0,42⟩,
  ⟨[18,11,7],0x1,0x0,43⟩,
  ⟨[18,11,8],0x1,0x0,44⟩,
  ⟨[18,12,5],0x1,0x0,49⟩,
  ⟨[18,12,6],0x1,0x0,50⟩,
  ⟨[18,12,7],0x1,0x0,51⟩,
  ⟨[18,13,5],0x1,0x0,57⟩,
  ⟨[18,13,6],0x1,0x0,58⟩]
def gateData32 : Array RowGate := #[
  ⟨[18,14,4],0x1,0x0,66⟩,
  ⟨[18,14,5],0x1,0x0,67⟩,
  ⟨[18,15,4],0x1,0x0,77⟩,
  ⟨[19,8,7],0x1,0x0,28⟩,
  ⟨[19,8,8],0x1,0x0,29⟩,
  ⟨[19,9,7],0x1,0x0,31⟩,
  ⟨[19,9,8],0x1,0x0,32⟩,
  ⟨[19,10,6],0x1,0x0,35⟩,
  ⟨[19,10,7],0x1,0x0,36⟩,
  ⟨[19,11,5],0x1,0x0,41⟩,
  ⟨[19,11,6],0x1,0x0,42⟩,
  ⟨[19,12,5],0x1,0x0,49⟩,
  ⟨[19,18,18],0x1,0x0,130⟩,
  ⟨[19,19,17],0x1,0x0,145⟩,
  ⟨[20,8,7],0x1,0x0,28⟩,
  ⟨[20,18,17],0x1,0x0,129⟩]
def gateData33 : Array RowGate := #[
  ⟨[20,19,16],0x1,0x0,144⟩,
  ⟨[20,20,15],0x1,0x0,158⟩,
  ⟨[21,17,17],0x1,0x0,115⟩,
  ⟨[21,18,16],0x1,0x0,128⟩,
  ⟨[21,19,15],0x1,0x0,143⟩,
  ⟨[21,20,14],0x1,0x0,157⟩,
  ⟨[21,21,13],0x1,0x0,169⟩,
  ⟨[22,17,16],0x1,0x0,114⟩,
  ⟨[22,18,15],0x1,0x0,127⟩,
  ⟨[22,19,14],0x1,0x0,142⟩,
  ⟨[22,20,13],0x1,0x0,156⟩,
  ⟨[22,21,12],0x1,0x0,168⟩,
  ⟨[22,22,11],0x1,0x0,178⟩,
  ⟨[23,16,16],0x1,0x0,101⟩,
  ⟨[23,17,15],0x1,0x0,113⟩,
  ⟨[23,18,14],0x1,0x0,126⟩]
def gateData34 : Array RowGate := #[
  ⟨[23,19,13],0x1,0x0,141⟩,
  ⟨[23,20,12],0x1,0x0,155⟩,
  ⟨[23,21,11],0x1,0x0,167⟩,
  ⟨[23,22,10],0x1,0x0,177⟩,
  ⟨[23,23,9],0x1,0x0,185⟩,
  ⟨[24,16,15],0x1,0x0,100⟩,
  ⟨[24,17,14],0x1,0x0,112⟩,
  ⟨[24,18,13],0x1,0x0,125⟩,
  ⟨[24,19,12],0x1,0x0,140⟩,
  ⟨[24,20,11],0x1,0x0,154⟩,
  ⟨[24,21,10],0x1,0x0,166⟩,
  ⟨[24,22,9],0x1,0x0,176⟩,
  ⟨[24,23,8],0x1,0x0,184⟩,
  ⟨[24,24,7],0x1,0x0,190⟩,
  ⟨[25,15,15],0x1,0x0,88⟩,
  ⟨[25,16,14],0x1,0x0,99⟩]
def gateData35 : Array RowGate := #[
  ⟨[25,17,13],0x1,0x0,111⟩,
  ⟨[25,18,12],0x1,0x0,124⟩,
  ⟨[25,19,11],0x1,0x0,139⟩,
  ⟨[25,20,10],0x1,0x0,153⟩,
  ⟨[25,21,9],0x1,0x0,165⟩,
  ⟨[25,22,8],0x1,0x0,175⟩,
  ⟨[25,23,7],0x1,0x0,183⟩,
  ⟨[25,24,6],0x1,0x0,189⟩,
  ⟨[25,25,5],0x1,0x0,193⟩,
  ⟨[26,15,14],0x1,0x0,87⟩,
  ⟨[26,16,13],0x1,0x0,98⟩,
  ⟨[26,17,12],0x1,0x0,110⟩,
  ⟨[26,18,11],0x1,0x0,123⟩,
  ⟨[26,19,10],0x1,0x0,138⟩,
  ⟨[26,20,9],0x1,0x0,152⟩,
  ⟨[26,21,8],0x1,0x0,164⟩]
def gateData36 : Array RowGate := #[
  ⟨[26,22,7],0x1,0x0,174⟩,
  ⟨[26,23,6],0x1,0x0,182⟩,
  ⟨[26,24,5],0x1,0x0,188⟩,
  ⟨[26,25,4],0x1,0x0,192⟩,
  ⟨[26,26,3],0x1,0x0,194⟩,
  ⟨[27,14,14],0x1,0x0,76⟩,
  ⟨[27,15,13],0x1,0x0,86⟩,
  ⟨[27,16,12],0x1,0x0,97⟩,
  ⟨[27,17,11],0x1,0x0,109⟩,
  ⟨[27,18,10],0x1,0x0,122⟩,
  ⟨[27,19,9],0x1,0x0,137⟩,
  ⟨[27,20,8],0x1,0x0,151⟩,
  ⟨[27,21,7],0x1,0x0,163⟩,
  ⟨[27,22,6],0x1,0x0,173⟩,
  ⟨[27,23,5],0x1,0x0,181⟩,
  ⟨[27,24,4],0x1,0x0,187⟩]
def gateData37 : Array RowGate := #[
  ⟨[27,25,3],0x1,0x0,191⟩,
  ⟨[28,14,13],0x1,0x0,75⟩,
  ⟨[28,15,12],0x1,0x0,85⟩,
  ⟨[28,16,11],0x1,0x0,96⟩,
  ⟨[28,17,10],0x1,0x0,108⟩,
  ⟨[28,18,9],0x1,0x0,121⟩,
  ⟨[28,19,8],0x1,0x0,136⟩,
  ⟨[28,20,7],0x1,0x0,150⟩,
  ⟨[28,21,6],0x1,0x0,162⟩,
  ⟨[28,22,5],0x1,0x0,172⟩,
  ⟨[28,23,4],0x1,0x0,180⟩,
  ⟨[28,24,3],0x1,0x0,186⟩,
  ⟨[29,13,13],0x1,0x0,65⟩,
  ⟨[29,14,12],0x1,0x0,74⟩,
  ⟨[29,15,11],0x1,0x0,84⟩,
  ⟨[29,16,10],0x1,0x0,95⟩]
def gateData38 : Array RowGate := #[
  ⟨[29,17,9],0x1,0x0,107⟩,
  ⟨[29,18,8],0x1,0x0,120⟩,
  ⟨[29,19,7],0x1,0x0,135⟩,
  ⟨[29,20,6],0x1,0x0,149⟩,
  ⟨[29,21,5],0x1,0x0,161⟩,
  ⟨[29,22,4],0x1,0x0,171⟩,
  ⟨[29,23,3],0x1,0x0,179⟩,
  ⟨[30,13,12],0x1,0x0,64⟩,
  ⟨[30,14,11],0x1,0x0,73⟩,
  ⟨[30,15,10],0x1,0x0,83⟩,
  ⟨[30,16,9],0x1,0x0,94⟩,
  ⟨[30,17,8],0x1,0x0,106⟩,
  ⟨[30,18,7],0x1,0x0,119⟩,
  ⟨[30,19,6],0x1,0x0,134⟩,
  ⟨[30,20,5],0x1,0x0,148⟩,
  ⟨[30,21,4],0x1,0x0,160⟩]
def gateData39 : Array RowGate := #[
  ⟨[30,22,3],0x1,0x0,170⟩,
  ⟨[31,12,12],0x1,0x0,56⟩,
  ⟨[31,13,11],0x1,0x0,63⟩,
  ⟨[31,14,10],0x1,0x0,72⟩,
  ⟨[31,15,9],0x1,0x0,82⟩,
  ⟨[31,16,8],0x1,0x0,93⟩,
  ⟨[31,17,7],0x1,0x0,105⟩,
  ⟨[31,18,6],0x1,0x0,118⟩,
  ⟨[31,19,5],0x1,0x0,133⟩,
  ⟨[31,20,4],0x1,0x0,147⟩,
  ⟨[31,21,3],0x1,0x0,159⟩,
  ⟨[32,12,11],0x1,0x0,55⟩,
  ⟨[32,13,10],0x1,0x0,62⟩,
  ⟨[32,14,9],0x1,0x0,71⟩,
  ⟨[32,15,8],0x1,0x0,81⟩,
  ⟨[32,16,7],0x1,0x0,92⟩]
def gateData40 : Array RowGate := #[
  ⟨[32,17,6],0x1,0x0,104⟩,
  ⟨[32,18,5],0x1,0x0,117⟩,
  ⟨[32,19,4],0x1,0x0,132⟩,
  ⟨[32,20,3],0x1,0x0,146⟩,
  ⟨[33,11,11],0x1,0x0,47⟩,
  ⟨[33,12,10],0x1,0x0,54⟩,
  ⟨[33,13,9],0x1,0x0,61⟩,
  ⟨[33,14,8],0x1,0x0,70⟩,
  ⟨[33,15,7],0x1,0x0,80⟩,
  ⟨[33,16,6],0x1,0x0,91⟩,
  ⟨[33,17,5],0x1,0x0,103⟩,
  ⟨[33,18,4],0x1,0x0,116⟩,
  ⟨[33,19,3],0x1,0x0,131⟩,
  ⟨[34,11,10],0x1,0x0,46⟩,
  ⟨[34,12,9],0x1,0x0,53⟩,
  ⟨[34,13,8],0x1,0x0,60⟩]
def gateData41 : Array RowGate := #[
  ⟨[34,14,7],0x1,0x0,69⟩,
  ⟨[34,15,6],0x1,0x0,79⟩,
  ⟨[34,16,5],0x1,0x0,90⟩,
  ⟨[34,17,4],0x1,0x0,102⟩,
  ⟨[35,10,10],0x1,0x0,39⟩,
  ⟨[35,11,9],0x1,0x0,45⟩,
  ⟨[35,12,8],0x1,0x0,52⟩,
  ⟨[35,13,7],0x1,0x0,59⟩,
  ⟨[35,14,6],0x1,0x0,68⟩,
  ⟨[35,15,5],0x1,0x0,78⟩,
  ⟨[35,16,4],0x1,0x0,89⟩,
  ⟨[36,10,9],0x1,0x0,38⟩,
  ⟨[36,11,8],0x1,0x0,44⟩,
  ⟨[36,12,7],0x1,0x0,51⟩,
  ⟨[36,13,6],0x1,0x0,58⟩,
  ⟨[36,14,5],0x1,0x0,67⟩]
def gateData42 : Array RowGate := #[
  ⟨[36,15,4],0x1,0x0,77⟩,
  ⟨[37,9,9],0x1,0x0,33⟩,
  ⟨[37,10,8],0x1,0x0,37⟩,
  ⟨[37,11,7],0x1,0x0,43⟩,
  ⟨[37,12,6],0x1,0x0,50⟩,
  ⟨[37,13,5],0x1,0x0,57⟩,
  ⟨[37,14,4],0x1,0x0,66⟩,
  ⟨[38,9,8],0x1,0x0,32⟩,
  ⟨[38,10,7],0x1,0x0,36⟩,
  ⟨[38,11,6],0x1,0x0,42⟩,
  ⟨[38,12,5],0x1,0x0,49⟩,
  ⟨[39,8,8],0x1,0x0,29⟩,
  ⟨[39,9,7],0x1,0x0,31⟩,
  ⟨[39,10,6],0x1,0x0,35⟩,
  ⟨[39,11,5],0x1,0x0,41⟩,
  ⟨[40,8,7],0x1,0x0,28⟩]
def gateData43 : Array RowGate := #[
  ⟨[8,8,8,7],0x4,0x1020100,221⟩,
  ⟨[8,8,8,8],0x3,0x10100,222⟩,
  ⟨[8,11,8,10],0x2,0x100,246⟩,
  ⟨[9,8,8,7],0x3,0x20100,221⟩,
  ⟨[9,8,8,8],0x3,0x10100,222⟩,
  ⟨[9,9,8,7],0x3,0x30300,223⟩,
  ⟨[9,9,8,8],0x2,0x300,224⟩,
  ⟨[9,9,9,7],0x3,0x10100,225⟩,
  ⟨[9,9,9,8],0x1,0x0,226⟩,
  ⟨[9,9,9,9],0x2,0x100,227⟩,
  ⟨[9,9,9,11],0x2,0x100,228⟩,
  ⟨[9,9,10,9],0x2,0x300,229⟩,
  ⟨[10,8,8,7],0x3,0x10100,221⟩,
  ⟨[10,8,8,8],0x1,0x0,222⟩,
  ⟨[10,9,8,7],0x3,0x30300,223⟩,
  ⟨[10,9,8,8],0x2,0x300,224⟩]
def gateData44 : Array RowGate := #[
  ⟨[10,9,9,7],0x2,0x100,225⟩,
  ⟨[10,9,9,8],0x1,0x0,226⟩,
  ⟨[10,9,9,9],0x1,0x0,227⟩,
  ⟨[10,10,8,7],0x2,0x100,230⟩,
  ⟨[10,10,8,8],0x1,0x0,231⟩,
  ⟨[10,10,9,7],0x1,0x0,232⟩,
  ⟨[10,10,9,8],0x1,0x0,233⟩,
  ⟨[10,10,9,9],0x1,0x0,234⟩,
  ⟨[10,10,10,6],0x1,0x0,235⟩,
  ⟨[10,10,10,7],0x1,0x0,236⟩,
  ⟨[10,10,10,8],0x1,0x0,237⟩,
  ⟨[10,10,10,9],0x1,0x0,238⟩,
  ⟨[10,10,10,10],0x1,0x0,239⟩,
  ⟨[10,10,11,15],0x1,0x0,242⟩,
  ⟨[10,10,13,13],0x1,0x0,243⟩,
  ⟨[10,11,9,9],0x2,0x300,249⟩]
def gateData45 : Array RowGate := #[
  ⟨[10,11,12,12],0x1,0x0,262⟩,
  ⟨[10,14,12,10],0x1,0x0,344⟩,
  ⟨[11,8,8,7],0x1,0x0,221⟩,
  ⟨[11,8,8,8],0x1,0x0,222⟩,
  ⟨[11,9,8,7],0x1,0x0,223⟩,
  ⟨[11,9,8,8],0x1,0x0,224⟩,
  ⟨[11,9,9,7],0x1,0x0,225⟩,
  ⟨[11,9,9,8],0x1,0x0,226⟩,
  ⟨[11,9,9,9],0x1,0x0,227⟩,
  ⟨[11,10,8,7],0x1,0x0,230⟩,
  ⟨[11,10,8,8],0x1,0x0,231⟩,
  ⟨[11,10,9,7],0x1,0x0,232⟩,
  ⟨[11,10,9,8],0x1,0x0,233⟩,
  ⟨[11,10,9,9],0x1,0x0,234⟩,
  ⟨[11,10,10,6],0x1,0x0,235⟩,
  ⟨[11,10,10,7],0x1,0x0,236⟩]
def gateData46 : Array RowGate := #[
  ⟨[11,10,10,8],0x1,0x0,237⟩,
  ⟨[11,10,10,10],0x1,0x0,239⟩,
  ⟨[11,10,10,11],0x1,0x0,240⟩,
  ⟨[11,10,11,11],0x1,0x0,241⟩,
  ⟨[11,11,8,7],0x1,0x0,244⟩,
  ⟨[11,11,8,8],0x1,0x0,245⟩,
  ⟨[11,11,9,7],0x1,0x0,247⟩,
  ⟨[11,11,9,8],0x1,0x0,248⟩,
  ⟨[11,11,9,9],0x1,0x0,249⟩,
  ⟨[11,11,10,6],0x1,0x0,250⟩,
  ⟨[11,11,10,7],0x1,0x0,251⟩,
  ⟨[11,11,10,8],0x1,0x0,252⟩,
  ⟨[11,11,10,9],0x1,0x0,253⟩,
  ⟨[11,11,11,5],0x1,0x0,255⟩,
  ⟨[11,11,11,6],0x1,0x0,256⟩,
  ⟨[11,11,11,7],0x1,0x0,257⟩]
def gateData47 : Array RowGate := #[
  ⟨[11,11,11,8],0x1,0x0,258⟩,
  ⟨[11,11,11,9],0x1,0x0,259⟩,
  ⟨[11,11,11,11],0x1,0x0,261⟩,
  ⟨[12,8,8,7],0x1,0x0,221⟩,
  ⟨[12,8,8,8],0x1,0x0,222⟩,
  ⟨[12,9,8,7],0x1,0x0,223⟩,
  ⟨[12,9,8,8],0x1,0x0,224⟩,
  ⟨[12,9,9,7],0x1,0x0,225⟩,
  ⟨[12,9,9,8],0x1,0x0,226⟩,
  ⟨[12,9,9,9],0x1,0x0,227⟩,
  ⟨[12,10,8,7],0x1,0x0,230⟩,
  ⟨[12,10,8,8],0x1,0x0,231⟩,
  ⟨[12,10,9,7],0x1,0x0,232⟩,
  ⟨[12,10,9,8],0x1,0x0,233⟩,
  ⟨[12,10,9,9],0x1,0x0,234⟩,
  ⟨[12,10,10,6],0x1,0x0,235⟩]
def gateData48 : Array RowGate := #[
  ⟨[12,10,10,7],0x1,0x0,236⟩,
  ⟨[12,10,10,8],0x1,0x0,237⟩,
  ⟨[12,10,10,10],0x1,0x0,239⟩,
  ⟨[12,11,8,7],0x1,0x0,244⟩,
  ⟨[12,11,8,8],0x1,0x0,245⟩,
  ⟨[12,11,9,7],0x1,0x0,247⟩,
  ⟨[12,11,9,8],0x1,0x0,248⟩,
  ⟨[12,11,9,9],0x1,0x0,249⟩,
  ⟨[12,11,10,6],0x1,0x0,250⟩,
  ⟨[12,11,10,7],0x1,0x0,251⟩,
  ⟨[12,11,10,8],0x1,0x0,252⟩,
  ⟨[12,11,10,9],0x1,0x0,253⟩,
  ⟨[12,11,11,5],0x1,0x0,255⟩,
  ⟨[12,11,11,6],0x1,0x0,256⟩,
  ⟨[12,11,11,7],0x1,0x0,257⟩,
  ⟨[12,11,11,8],0x1,0x0,258⟩]
def gateData49 : Array RowGate := #[
  ⟨[12,11,11,9],0x1,0x0,259⟩,
  ⟨[12,12,8,7],0x1,0x0,263⟩,
  ⟨[12,12,8,8],0x1,0x0,264⟩,
  ⟨[12,12,9,7],0x1,0x0,265⟩,
  ⟨[12,12,9,9],0x1,0x0,267⟩,
  ⟨[12,12,10,6],0x1,0x0,268⟩,
  ⟨[12,12,10,7],0x1,0x0,269⟩,
  ⟨[12,12,10,8],0x1,0x0,270⟩,
  ⟨[12,12,10,9],0x1,0x0,271⟩,
  ⟨[12,12,11,5],0x1,0x0,273⟩,
  ⟨[12,12,11,6],0x1,0x0,274⟩,
  ⟨[12,12,11,7],0x1,0x0,275⟩,
  ⟨[12,12,11,8],0x1,0x0,276⟩,
  ⟨[12,12,12,5],0x1,0x0,280⟩,
  ⟨[12,12,12,6],0x1,0x0,281⟩,
  ⟨[12,12,12,7],0x1,0x0,282⟩]
def gateData50 : Array RowGate := #[
  ⟨[12,13,13,9],0x1,0x0,317⟩,
  ⟨[12,14,12,9],0x1,0x0,343⟩,
  ⟨[13,8,8,7],0x1,0x0,221⟩,
  ⟨[13,8,8,8],0x1,0x0,222⟩,
  ⟨[13,9,8,7],0x1,0x0,223⟩,
  ⟨[13,9,8,8],0x1,0x0,224⟩,
  ⟨[13,9,9,7],0x1,0x0,225⟩,
  ⟨[13,9,9,8],0x1,0x0,226⟩,
  ⟨[13,9,9,9],0x1,0x0,227⟩,
  ⟨[13,10,8,7],0x1,0x0,230⟩,
  ⟨[13,10,8,8],0x1,0x0,231⟩,
  ⟨[13,10,9,7],0x1,0x0,232⟩,
  ⟨[13,10,9,8],0x1,0x0,233⟩,
  ⟨[13,10,9,9],0x1,0x0,234⟩,
  ⟨[13,10,10,6],0x1,0x0,235⟩,
  ⟨[13,10,10,7],0x1,0x0,236⟩]
def gateData51 : Array RowGate := #[
  ⟨[13,10,10,8],0x1,0x0,237⟩,
  ⟨[13,11,8,7],0x1,0x0,244⟩,
  ⟨[13,11,8,8],0x1,0x0,245⟩,
  ⟨[13,11,9,7],0x1,0x0,247⟩,
  ⟨[13,11,9,8],0x1,0x0,248⟩,
  ⟨[13,11,9,9],0x1,0x0,249⟩,
  ⟨[13,11,10,6],0x1,0x0,250⟩,
  ⟨[13,11,10,7],0x1,0x0,251⟩,
  ⟨[13,11,10,8],0x1,0x0,252⟩,
  ⟨[13,11,11,5],0x1,0x0,255⟩,
  ⟨[13,11,11,6],0x1,0x0,256⟩,
  ⟨[13,11,11,7],0x1,0x0,257⟩,
  ⟨[13,12,8,7],0x1,0x0,263⟩,
  ⟨[13,12,8,8],0x1,0x0,264⟩,
  ⟨[13,12,9,7],0x1,0x0,265⟩,
  ⟨[13,12,10,6],0x1,0x0,268⟩]
def gateData52 : Array RowGate := #[
  ⟨[13,12,10,7],0x1,0x0,269⟩,
  ⟨[13,12,11,5],0x1,0x0,273⟩,
  ⟨[13,12,11,6],0x1,0x0,274⟩,
  ⟨[13,12,12,5],0x1,0x0,280⟩,
  ⟨[13,13,8,7],0x1,0x0,288⟩,
  ⟨[13,13,8,8],0x1,0x0,289⟩,
  ⟨[13,13,9,7],0x1,0x0,290⟩,
  ⟨[13,13,10,6],0x1,0x0,293⟩,
  ⟨[13,13,11,5],0x1,0x0,298⟩,
  ⟨[14,8,8,7],0x1,0x0,221⟩,
  ⟨[14,8,8,8],0x1,0x0,222⟩,
  ⟨[14,9,8,7],0x1,0x0,223⟩,
  ⟨[14,9,8,8],0x1,0x0,224⟩,
  ⟨[14,9,9,7],0x1,0x0,225⟩,
  ⟨[14,9,9,8],0x1,0x0,226⟩,
  ⟨[14,9,9,9],0x1,0x0,227⟩]
def gateData53 : Array RowGate := #[
  ⟨[14,10,8,7],0x1,0x0,230⟩,
  ⟨[14,10,8,8],0x1,0x0,231⟩,
  ⟨[14,10,9,7],0x1,0x0,232⟩,
  ⟨[14,10,9,8],0x1,0x0,233⟩,
  ⟨[14,10,10,6],0x1,0x0,235⟩,
  ⟨[14,10,10,7],0x1,0x0,236⟩,
  ⟨[14,11,8,7],0x1,0x0,244⟩,
  ⟨[14,11,8,8],0x1,0x0,245⟩,
  ⟨[14,11,9,7],0x1,0x0,247⟩,
  ⟨[14,11,10,6],0x1,0x0,250⟩,
  ⟨[14,11,11,5],0x1,0x0,255⟩,
  ⟨[14,12,8,7],0x1,0x0,263⟩,
  ⟨[14,14,14,13],0x1,0x0,365⟩,
  ⟨[15,8,8,7],0x1,0x0,221⟩,
  ⟨[15,8,8,8],0x1,0x0,222⟩,
  ⟨[15,9,8,7],0x1,0x0,223⟩]
def gateData54 : Array RowGate := #[
  ⟨[15,9,8,8],0x1,0x0,224⟩,
  ⟨[15,9,9,7],0x1,0x0,225⟩,
  ⟨[15,10,8,7],0x1,0x0,230⟩,
  ⟨[15,14,13,13],0x1,0x0,355⟩,
  ⟨[15,14,14,12],0x1,0x0,364⟩,
  ⟨[15,15,13,12],0x1,0x0,398⟩,
  ⟨[15,15,14,11],0x1,0x0,406⟩,
  ⟨[15,15,15,10],0x1,0x0,413⟩,
  ⟨[16,8,8,7],0x1,0x0,221⟩,
  ⟨[16,13,13,13],0x1,0x0,321⟩,
  ⟨[16,14,13,12],0x1,0x0,354⟩,
  ⟨[16,14,14,11],0x1,0x0,363⟩,
  ⟨[16,15,12,12],0x1,0x0,390⟩,
  ⟨[16,15,13,11],0x1,0x0,397⟩,
  ⟨[16,15,14,10],0x1,0x0,405⟩,
  ⟨[16,15,15,9],0x1,0x0,412⟩]
def gateData55 : Array RowGate := #[
  ⟨[16,16,12,11],0x1,0x0,437⟩,
  ⟨[16,16,13,10],0x1,0x0,443⟩,
  ⟨[16,16,14,9],0x1,0x0,449⟩,
  ⟨[16,16,15,8],0x1,0x0,454⟩,
  ⟨[16,16,16,7],0x1,0x0,458⟩,
  ⟨[17,13,13,12],0x1,0x0,320⟩,
  ⟨[17,14,12,12],0x1,0x0,346⟩,
  ⟨[17,14,13,11],0x1,0x0,353⟩,
  ⟨[17,14,14,10],0x1,0x0,362⟩,
  ⟨[17,15,12,11],0x1,0x0,389⟩,
  ⟨[17,15,13,10],0x1,0x0,396⟩,
  ⟨[17,15,14,9],0x1,0x0,404⟩,
  ⟨[17,15,15,8],0x1,0x0,411⟩,
  ⟨[17,16,11,11],0x1,0x0,430⟩,
  ⟨[17,16,12,10],0x1,0x0,436⟩,
  ⟨[17,16,13,9],0x1,0x0,442⟩]
def gateData56 : Array RowGate := #[
  ⟨[17,16,14,8],0x1,0x0,448⟩,
  ⟨[17,16,15,7],0x1,0x0,453⟩,
  ⟨[17,16,16,6],0x1,0x0,457⟩,
  ⟨[17,17,11,10],0x1,0x0,474⟩,
  ⟨[17,17,12,9],0x1,0x0,479⟩,
  ⟨[17,17,13,8],0x1,0x0,483⟩,
  ⟨[17,17,14,7],0x1,0x0,487⟩,
  ⟨[17,17,15,6],0x1,0x0,490⟩,
  ⟨[17,17,16,5],0x1,0x0,492⟩,
  ⟨[17,17,17,4],0x1,0x0,493⟩,
  ⟨[18,13,12,12],0x1,0x0,312⟩,
  ⟨[18,13,13,11],0x1,0x0,319⟩,
  ⟨[18,14,12,11],0x1,0x0,345⟩,
  ⟨[18,14,13,10],0x1,0x0,352⟩,
  ⟨[18,14,14,9],0x1,0x0,361⟩,
  ⟨[18,15,11,11],0x1,0x0,382⟩]
def gateData57 : Array RowGate := #[
  ⟨[18,15,12,10],0x1,0x0,388⟩,
  ⟨[18,15,13,9],0x1,0x0,395⟩,
  ⟨[18,15,14,8],0x1,0x0,403⟩,
  ⟨[18,15,15,7],0x1,0x0,410⟩,
  ⟨[18,16,11,10],0x1,0x0,429⟩,
  ⟨[18,16,12,9],0x1,0x0,435⟩,
  ⟨[18,16,13,8],0x1,0x0,441⟩,
  ⟨[18,16,14,7],0x1,0x0,447⟩,
  ⟨[18,16,15,6],0x1,0x0,452⟩,
  ⟨[18,16,16,5],0x1,0x0,456⟩,
  ⟨[18,17,10,10],0x1,0x0,468⟩,
  ⟨[18,17,11,9],0x1,0x0,473⟩,
  ⟨[18,17,12,8],0x1,0x0,478⟩,
  ⟨[18,17,13,7],0x1,0x0,482⟩,
  ⟨[18,17,14,6],0x1,0x0,486⟩,
  ⟨[18,17,15,5],0x1,0x0,489⟩]
def gateData58 : Array RowGate := #[
  ⟨[18,17,16,4],0x1,0x0,491⟩,
  ⟨[18,18,10,9],0x1,0x0,502⟩,
  ⟨[18,18,11,8],0x1,0x0,506⟩,
  ⟨[18,18,12,7],0x1,0x0,509⟩,
  ⟨[18,18,13,6],0x1,0x0,511⟩,
  ⟨[18,18,14,5],0x1,0x0,513⟩,
  ⟨[18,18,15,4],0x1,0x0,514⟩,
  ⟨[19,12,12,12],0x1,0x0,287⟩,
  ⟨[19,13,12,11],0x1,0x0,311⟩,
  ⟨[19,13,13,10],0x1,0x0,318⟩,
  ⟨[19,14,11,11],0x1,0x0,338⟩,
  ⟨[19,14,12,10],0x1,0x0,344⟩,
  ⟨[19,14,13,9],0x1,0x0,351⟩,
  ⟨[19,14,14,8],0x1,0x0,360⟩,
  ⟨[19,15,11,10],0x1,0x0,381⟩,
  ⟨[19,15,12,9],0x1,0x0,387⟩]
def gateData59 : Array RowGate := #[
  ⟨[19,15,13,8],0x1,0x0,394⟩,
  ⟨[19,15,14,7],0x1,0x0,402⟩,
  ⟨[19,15,15,6],0x1,0x0,409⟩,
  ⟨[19,16,10,10],0x1,0x0,423⟩,
  ⟨[19,16,11,9],0x1,0x0,428⟩,
  ⟨[19,16,12,8],0x1,0x0,434⟩,
  ⟨[19,16,13,7],0x1,0x0,440⟩,
  ⟨[19,16,14,6],0x1,0x0,446⟩,
  ⟨[19,16,15,5],0x1,0x0,451⟩,
  ⟨[19,16,16,4],0x1,0x0,455⟩,
  ⟨[19,17,10,9],0x1,0x0,467⟩,
  ⟨[19,17,11,8],0x1,0x0,472⟩,
  ⟨[19,17,12,7],0x1,0x0,477⟩,
  ⟨[19,17,13,6],0x1,0x0,481⟩,
  ⟨[19,17,14,5],0x1,0x0,485⟩,
  ⟨[19,17,15,4],0x1,0x0,488⟩]
def gateData60 : Array RowGate := #[
  ⟨[19,18,9,9],0x1,0x0,498⟩,
  ⟨[19,18,10,8],0x1,0x0,501⟩,
  ⟨[19,18,11,7],0x1,0x0,505⟩,
  ⟨[19,18,12,6],0x1,0x0,508⟩,
  ⟨[19,18,13,5],0x1,0x0,510⟩,
  ⟨[19,18,14,4],0x1,0x0,512⟩,
  ⟨[19,19,9,8],0x1,0x0,518⟩,
  ⟨[19,19,10,7],0x1,0x0,520⟩,
  ⟨[19,19,11,6],0x1,0x0,522⟩,
  ⟨[19,19,12,5],0x1,0x0,523⟩,
  ⟨[20,12,12,11],0x1,0x0,286⟩,
  ⟨[20,13,11,11],0x1,0x0,304⟩,
  ⟨[20,13,12,10],0x1,0x0,310⟩,
  ⟨[20,13,13,9],0x1,0x0,317⟩,
  ⟨[20,14,11,10],0x1,0x0,337⟩,
  ⟨[20,14,12,9],0x1,0x0,343⟩]
def gateData61 : Array RowGate := #[
  ⟨[20,14,13,8],0x1,0x0,350⟩,
  ⟨[20,14,14,7],0x1,0x0,359⟩,
  ⟨[20,15,10,10],0x1,0x0,375⟩,
  ⟨[20,15,11,9],0x1,0x0,380⟩,
  ⟨[20,15,12,8],0x1,0x0,386⟩,
  ⟨[20,15,13,7],0x1,0x0,393⟩,
  ⟨[20,15,14,6],0x1,0x0,401⟩,
  ⟨[20,15,15,5],0x1,0x0,408⟩,
  ⟨[20,16,10,9],0x1,0x0,422⟩,
  ⟨[20,16,11,8],0x1,0x0,427⟩,
  ⟨[20,16,12,7],0x1,0x0,433⟩,
  ⟨[20,16,13,6],0x1,0x0,439⟩,
  ⟨[20,16,14,5],0x1,0x0,445⟩,
  ⟨[20,16,15,4],0x1,0x0,450⟩,
  ⟨[20,17,9,9],0x1,0x0,463⟩,
  ⟨[20,17,10,8],0x1,0x0,466⟩]
def gateData62 : Array RowGate := #[
  ⟨[20,17,11,7],0x1,0x0,471⟩,
  ⟨[20,17,12,6],0x1,0x0,476⟩,
  ⟨[20,17,13,5],0x1,0x0,480⟩,
  ⟨[20,17,14,4],0x1,0x0,484⟩,
  ⟨[20,18,9,8],0x1,0x0,497⟩,
  ⟨[20,18,10,7],0x1,0x0,500⟩,
  ⟨[20,18,11,6],0x1,0x0,504⟩,
  ⟨[20,18,12,5],0x1,0x0,507⟩,
  ⟨[20,19,8,8],0x1,0x0,516⟩,
  ⟨[20,19,9,7],0x1,0x0,517⟩,
  ⟨[20,19,10,6],0x1,0x0,519⟩,
  ⟨[20,19,11,5],0x1,0x0,521⟩,
  ⟨[20,20,8,7],0x1,0x0,526⟩,
  ⟨[21,12,11,11],0x1,0x0,279⟩,
  ⟨[21,12,12,10],0x1,0x0,285⟩,
  ⟨[21,13,11,10],0x1,0x0,303⟩]
def gateData63 : Array RowGate := #[
  ⟨[21,13,12,9],0x1,0x0,309⟩,
  ⟨[21,13,13,8],0x1,0x0,316⟩,
  ⟨[21,14,10,10],0x1,0x0,331⟩,
  ⟨[21,14,11,9],0x1,0x0,336⟩,
  ⟨[21,14,12,8],0x1,0x0,342⟩,
  ⟨[21,14,13,7],0x1,0x0,349⟩,
  ⟨[21,14,14,6],0x1,0x0,358⟩,
  ⟨[21,15,10,9],0x1,0x0,374⟩,
  ⟨[21,15,11,8],0x1,0x0,379⟩,
  ⟨[21,15,12,7],0x1,0x0,385⟩,
  ⟨[21,15,13,6],0x1,0x0,392⟩,
  ⟨[21,15,14,5],0x1,0x0,400⟩,
  ⟨[21,15,15,4],0x1,0x0,407⟩,
  ⟨[21,16,9,9],0x1,0x0,418⟩,
  ⟨[21,16,10,8],0x1,0x0,421⟩,
  ⟨[21,16,11,7],0x1,0x0,426⟩]
def gateData64 : Array RowGate := #[
  ⟨[21,16,12,6],0x1,0x0,432⟩,
  ⟨[21,16,13,5],0x1,0x0,438⟩,
  ⟨[21,16,14,4],0x1,0x0,444⟩,
  ⟨[21,17,9,8],0x1,0x0,462⟩,
  ⟨[21,17,10,7],0x1,0x0,465⟩,
  ⟨[21,17,11,6],0x1,0x0,470⟩,
  ⟨[21,17,12,5],0x1,0x0,475⟩,
  ⟨[21,18,8,8],0x1,0x0,495⟩,
  ⟨[21,18,9,7],0x1,0x0,496⟩,
  ⟨[21,18,10,6],0x1,0x0,499⟩,
  ⟨[21,18,11,5],0x1,0x0,503⟩,
  ⟨[21,19,8,7],0x1,0x0,515⟩,
  ⟨[22,11,11,11],0x1,0x0,261⟩,
  ⟨[22,12,11,10],0x1,0x0,278⟩,
  ⟨[22,12,12,9],0x1,0x0,284⟩,
  ⟨[22,13,10,10],0x1,0x0,297⟩]
def gateData65 : Array RowGate := #[
  ⟨[22,13,11,9],0x1,0x0,302⟩,
  ⟨[22,13,12,8],0x1,0x0,308⟩,
  ⟨[22,13,13,7],0x1,0x0,315⟩,
  ⟨[22,14,10,9],0x1,0x0,330⟩,
  ⟨[22,14,11,8],0x1,0x0,335⟩,
  ⟨[22,14,12,7],0x1,0x0,341⟩,
  ⟨[22,14,13,6],0x1,0x0,348⟩,
  ⟨[22,14,14,5],0x1,0x0,357⟩,
  ⟨[22,15,9,9],0x1,0x0,370⟩,
  ⟨[22,15,10,8],0x1,0x0,373⟩,
  ⟨[22,15,11,7],0x1,0x0,378⟩,
  ⟨[22,15,12,6],0x1,0x0,384⟩,
  ⟨[22,15,13,5],0x1,0x0,391⟩,
  ⟨[22,15,14,4],0x1,0x0,399⟩,
  ⟨[22,16,9,8],0x1,0x0,417⟩,
  ⟨[22,16,10,7],0x1,0x0,420⟩]
def gateData66 : Array RowGate := #[
  ⟨[22,16,11,6],0x1,0x0,425⟩,
  ⟨[22,16,12,5],0x1,0x0,431⟩,
  ⟨[22,17,8,8],0x1,0x0,460⟩,
  ⟨[22,17,9,7],0x1,0x0,461⟩,
  ⟨[22,17,10,6],0x1,0x0,464⟩,
  ⟨[22,17,11,5],0x1,0x0,469⟩,
  ⟨[22,18,8,7],0x1,0x0,494⟩,
  ⟨[23,11,11,10],0x1,0x0,260⟩,
  ⟨[23,12,10,10],0x1,0x0,272⟩,
  ⟨[23,12,11,9],0x1,0x0,277⟩,
  ⟨[23,12,12,8],0x1,0x0,283⟩,
  ⟨[23,13,10,9],0x1,0x0,296⟩,
  ⟨[23,13,11,8],0x1,0x0,301⟩,
  ⟨[23,13,12,7],0x1,0x0,307⟩,
  ⟨[23,13,13,6],0x1,0x0,314⟩,
  ⟨[23,14,9,9],0x1,0x0,326⟩]
def gateData67 : Array RowGate := #[
  ⟨[23,14,10,8],0x1,0x0,329⟩,
  ⟨[23,14,11,7],0x1,0x0,334⟩,
  ⟨[23,14,12,6],0x1,0x0,340⟩,
  ⟨[23,14,13,5],0x1,0x0,347⟩,
  ⟨[23,14,14,4],0x1,0x0,356⟩,
  ⟨[23,15,9,8],0x1,0x0,369⟩,
  ⟨[23,15,10,7],0x1,0x0,372⟩,
  ⟨[23,15,11,6],0x1,0x0,377⟩,
  ⟨[23,15,12,5],0x1,0x0,383⟩,
  ⟨[23,16,8,8],0x1,0x0,415⟩,
  ⟨[23,16,9,7],0x1,0x0,416⟩,
  ⟨[23,16,10,6],0x1,0x0,419⟩,
  ⟨[23,16,11,5],0x1,0x0,424⟩,
  ⟨[23,17,8,7],0x1,0x0,459⟩,
  ⟨[24,11,10,10],0x1,0x0,254⟩,
  ⟨[24,11,11,9],0x1,0x0,259⟩]
def gateData68 : Array RowGate := #[
  ⟨[24,12,10,9],0x1,0x0,271⟩,
  ⟨[24,12,11,8],0x1,0x0,276⟩,
  ⟨[24,12,12,7],0x1,0x0,282⟩,
  ⟨[24,13,9,9],0x1,0x0,292⟩,
  ⟨[24,13,10,8],0x1,0x0,295⟩,
  ⟨[24,13,11,7],0x1,0x0,300⟩,
  ⟨[24,13,12,6],0x1,0x0,306⟩,
  ⟨[24,13,13,5],0x1,0x0,313⟩,
  ⟨[24,14,9,8],0x1,0x0,325⟩,
  ⟨[24,14,10,7],0x1,0x0,328⟩,
  ⟨[24,14,11,6],0x1,0x0,333⟩,
  ⟨[24,14,12,5],0x1,0x0,339⟩,
  ⟨[24,15,8,8],0x1,0x0,367⟩,
  ⟨[24,15,9,7],0x1,0x0,368⟩,
  ⟨[24,15,10,6],0x1,0x0,371⟩,
  ⟨[24,15,11,5],0x1,0x0,376⟩]
def gateData69 : Array RowGate := #[
  ⟨[24,16,8,7],0x1,0x0,414⟩,
  ⟨[25,10,10,10],0x1,0x0,239⟩,
  ⟨[25,11,10,9],0x1,0x0,253⟩,
  ⟨[25,11,11,8],0x1,0x0,258⟩,
  ⟨[25,12,9,9],0x1,0x0,267⟩,
  ⟨[25,12,10,8],0x1,0x0,270⟩,
  ⟨[25,12,11,7],0x1,0x0,275⟩,
  ⟨[25,12,12,6],0x1,0x0,281⟩,
  ⟨[25,13,9,8],0x1,0x0,291⟩,
  ⟨[25,13,10,7],0x1,0x0,294⟩,
  ⟨[25,13,11,6],0x1,0x0,299⟩,
  ⟨[25,13,12,5],0x1,0x0,305⟩,
  ⟨[25,14,8,8],0x1,0x0,323⟩,
  ⟨[25,14,9,7],0x1,0x0,324⟩,
  ⟨[25,14,10,6],0x1,0x0,327⟩,
  ⟨[25,14,11,5],0x1,0x0,332⟩]
def gateData70 : Array RowGate := #[
  ⟨[25,15,8,7],0x1,0x0,366⟩,
  ⟨[26,10,10,9],0x1,0x0,238⟩,
  ⟨[26,11,9,9],0x1,0x0,249⟩,
  ⟨[26,11,10,8],0x1,0x0,252⟩,
  ⟨[26,11,11,7],0x1,0x0,257⟩,
  ⟨[26,12,9,8],0x1,0x0,266⟩,
  ⟨[26,12,10,7],0x1,0x0,269⟩,
  ⟨[26,12,11,6],0x1,0x0,274⟩,
  ⟨[26,12,12,5],0x1,0x0,280⟩,
  ⟨[26,13,8,8],0x1,0x0,289⟩,
  ⟨[26,13,9,7],0x1,0x0,290⟩,
  ⟨[26,13,10,6],0x1,0x0,293⟩,
  ⟨[26,13,11,5],0x1,0x0,298⟩,
  ⟨[26,14,8,7],0x1,0x0,322⟩,
  ⟨[27,10,9,9],0x1,0x0,234⟩,
  ⟨[27,10,10,8],0x1,0x0,237⟩]
def gateData71 : Array RowGate := #[
  ⟨[27,11,9,8],0x1,0x0,248⟩,
  ⟨[27,11,10,7],0x1,0x0,251⟩,
  ⟨[27,11,11,6],0x1,0x0,256⟩,
  ⟨[27,12,8,8],0x1,0x0,264⟩,
  ⟨[27,12,9,7],0x1,0x0,265⟩,
  ⟨[27,12,10,6],0x1,0x0,268⟩,
  ⟨[27,12,11,5],0x1,0x0,273⟩,
  ⟨[27,13,8,7],0x1,0x0,288⟩,
  ⟨[28,9,9,9],0x1,0x0,227⟩,
  ⟨[28,10,9,8],0x1,0x0,233⟩,
  ⟨[28,10,10,7],0x1,0x0,236⟩,
  ⟨[28,11,8,8],0x1,0x0,245⟩,
  ⟨[28,11,9,7],0x1,0x0,247⟩,
  ⟨[28,11,10,6],0x1,0x0,250⟩,
  ⟨[28,11,11,5],0x1,0x0,255⟩,
  ⟨[28,12,8,7],0x1,0x0,263⟩]
def gateData72 : Array RowGate := #[
  ⟨[29,9,9,8],0x1,0x0,226⟩,
  ⟨[29,10,8,8],0x1,0x0,231⟩,
  ⟨[29,10,9,7],0x1,0x0,232⟩,
  ⟨[29,10,10,6],0x1,0x0,235⟩,
  ⟨[29,11,8,7],0x1,0x0,244⟩,
  ⟨[30,9,8,8],0x1,0x0,224⟩,
  ⟨[30,9,9,7],0x1,0x0,225⟩,
  ⟨[30,10,8,7],0x1,0x0,230⟩,
  ⟨[31,8,8,8],0x1,0x0,222⟩,
  ⟨[31,9,8,7],0x1,0x0,223⟩,
  ⟨[32,8,8,7],0x1,0x0,221⟩,
  ⟨[8,8,8,8,7],0x2,0x100,688⟩,
  ⟨[8,8,8,8,8],0x1,0x0,689⟩,
  ⟨[8,10,11,9,9],0x1,0x0,719⟩,
  ⟨[8,12,13,13,9],0x1,0x0,800⟩,
  ⟨[8,12,14,12,9],0x1,0x0,801⟩]
def gateData73 : Array RowGate := #[
  ⟨[9,8,8,8,7],0x1,0x0,688⟩,
  ⟨[9,8,8,8,8],0x1,0x0,689⟩,
  ⟨[9,9,8,8,7],0x1,0x0,691⟩,
  ⟨[9,9,8,8,8],0x1,0x0,692⟩,
  ⟨[9,9,9,8,7],0x1,0x0,693⟩,
  ⟨[9,9,9,8,8],0x1,0x0,694⟩,
  ⟨[9,9,9,9,7],0x1,0x0,695⟩,
  ⟨[9,9,9,9,9],0x1,0x0,697⟩,
  ⟨[9,9,9,9,11],0x1,0x0,698⟩,
  ⟨[9,10,10,11,15],0x1,0x0,717⟩,
  ⟨[9,10,10,13,13],0x1,0x0,718⟩,
  ⟨[9,10,14,12,10],0x1,0x0,721⟩,
  ⟨[10,8,8,8,7],0x1,0x0,688⟩,
  ⟨[10,8,8,8,8],0x1,0x0,689⟩,
  ⟨[10,8,11,8,10],0x1,0x0,690⟩,
  ⟨[10,9,8,8,7],0x1,0x0,691⟩]
def gateData74 : Array RowGate := #[
  ⟨[10,9,8,8,8],0x1,0x0,692⟩,
  ⟨[10,9,9,8,7],0x1,0x0,693⟩,
  ⟨[10,9,9,9,7],0x1,0x0,695⟩,
  ⟨[10,9,9,10,9],0x1,0x0,699⟩,
  ⟨[10,10,8,8,7],0x1,0x0,700⟩,
  ⟨[10,10,9,8,7],0x1,0x0,702⟩,
  ⟨[10,10,9,8,8],0x1,0x0,703⟩,
  ⟨[10,10,9,9,7],0x1,0x0,704⟩,
  ⟨[10,10,10,8,7],0x1,0x0,707⟩,
  ⟨[10,10,11,12,12],0x1,0x0,720⟩,
  ⟨[11,8,8,8,7],0x1,0x0,688⟩,
  ⟨[11,8,8,8,8],0x1,0x0,689⟩,
  ⟨[11,9,8,8,7],0x1,0x0,691⟩,
  ⟨[11,9,8,8,8],0x1,0x0,692⟩,
  ⟨[11,9,9,8,7],0x1,0x0,693⟩,
  ⟨[11,10,8,8,7],0x1,0x0,700⟩]
def gateData75 : Array RowGate := #[
  ⟨[11,11,11,11,11],0x1,0x0,754⟩,
  ⟨[12,8,8,8,7],0x1,0x0,688⟩,
  ⟨[12,11,10,11,11],0x1,0x0,739⟩,
  ⟨[12,12,11,11,9],0x1,0x0,784⟩,
  ⟨[12,12,12,10,9],0x1,0x0,792⟩,
  ⟨[12,12,12,11,8],0x1,0x0,796⟩,
  ⟨[12,12,12,12,7],0x1,0x0,799⟩,
  ⟨[13,11,10,10,11],0x1,0x0,738⟩,
  ⟨[13,11,11,11,9],0x1,0x0,753⟩,
  ⟨[13,12,10,10,10],0x1,0x0,770⟩,
  ⟨[13,12,11,10,9],0x1,0x0,779⟩,
  ⟨[13,12,11,11,8],0x1,0x0,783⟩,
  ⟨[13,12,12,9,9],0x1,0x0,788⟩,
  ⟨[13,12,12,10,8],0x1,0x0,791⟩,
  ⟨[13,12,12,11,7],0x1,0x0,795⟩,
  ⟨[13,12,12,12,6],0x1,0x0,798⟩]
def gateData76 : Array RowGate := #[
  ⟨[13,13,11,9,9],0x1,0x0,821⟩,
  ⟨[13,13,11,10,8],0x1,0x0,824⟩,
  ⟨[13,13,11,11,7],0x1,0x0,827⟩,
  ⟨[13,13,12,10,7],0x1,0x0,832⟩,
  ⟨[13,13,12,11,6],0x1,0x0,834⟩,
  ⟨[13,13,12,12,5],0x1,0x0,835⟩,
  ⟨[13,13,13,8,8],0x1,0x0,837⟩,
  ⟨[13,13,13,9,7],0x1,0x0,838⟩,
  ⟨[13,13,13,10,6],0x1,0x0,839⟩,
  ⟨[13,13,13,11,5],0x1,0x0,840⟩,
  ⟨[14,11,10,10,10],0x1,0x0,737⟩,
  ⟨[14,11,11,10,9],0x1,0x0,748⟩,
  ⟨[14,11,11,11,8],0x1,0x0,752⟩,
  ⟨[14,12,11,9,9],0x1,0x0,775⟩,
  ⟨[14,12,11,10,8],0x1,0x0,778⟩,
  ⟨[14,12,11,11,7],0x1,0x0,782⟩]
def gateData77 : Array RowGate := #[
  ⟨[14,12,12,10,7],0x1,0x0,790⟩,
  ⟨[14,12,12,11,6],0x1,0x0,794⟩,
  ⟨[14,12,12,12,5],0x1,0x0,797⟩,
  ⟨[14,13,10,9,9],0x1,0x0,813⟩,
  ⟨[14,13,10,10,8],0x1,0x0,816⟩,
  ⟨[14,13,11,9,8],0x1,0x0,820⟩,
  ⟨[14,13,11,10,7],0x1,0x0,823⟩,
  ⟨[14,13,11,11,6],0x1,0x0,826⟩,
  ⟨[14,13,12,8,8],0x1,0x0,829⟩,
  ⟨[14,13,12,9,7],0x1,0x0,830⟩,
  ⟨[14,13,12,10,6],0x1,0x0,831⟩,
  ⟨[14,13,12,11,5],0x1,0x0,833⟩,
  ⟨[14,13,13,8,7],0x1,0x0,836⟩,
  ⟨[14,14,9,9,9],0x1,0x0,847⟩,
  ⟨[14,14,10,9,8],0x1,0x0,851⟩,
  ⟨[14,14,10,10,7],0x1,0x0,853⟩]
def gateData78 : Array RowGate := #[
  ⟨[14,14,11,8,8],0x1,0x0,855⟩,
  ⟨[14,14,11,9,7],0x1,0x0,856⟩,
  ⟨[14,14,11,10,6],0x1,0x0,857⟩,
  ⟨[14,14,11,11,5],0x1,0x0,858⟩,
  ⟨[14,14,12,8,7],0x1,0x0,859⟩,
  ⟨[15,10,10,10,10],0x1,0x0,716⟩,
  ⟨[15,11,11,9,9],0x1,0x0,744⟩,
  ⟨[15,11,11,10,8],0x1,0x0,747⟩,
  ⟨[15,11,11,11,7],0x1,0x0,751⟩,
  ⟨[15,12,10,9,9],0x1,0x0,766⟩,
  ⟨[15,12,10,10,8],0x1,0x0,769⟩,
  ⟨[15,12,11,9,8],0x1,0x0,774⟩,
  ⟨[15,12,11,10,7],0x1,0x0,777⟩,
  ⟨[15,12,11,11,6],0x1,0x0,781⟩,
  ⟨[15,12,12,8,8],0x1,0x0,786⟩,
  ⟨[15,12,12,9,7],0x1,0x0,787⟩]
def gateData79 : Array RowGate := #[
  ⟨[15,12,12,10,6],0x1,0x0,789⟩,
  ⟨[15,12,12,11,5],0x1,0x0,793⟩,
  ⟨[15,13,9,9,9],0x1,0x0,808⟩,
  ⟨[15,13,10,9,8],0x1,0x0,812⟩,
  ⟨[15,13,10,10,7],0x1,0x0,815⟩,
  ⟨[15,13,11,8,8],0x1,0x0,818⟩,
  ⟨[15,13,11,9,7],0x1,0x0,819⟩,
  ⟨[15,13,11,10,6],0x1,0x0,822⟩,
  ⟨[15,13,11,11,5],0x1,0x0,825⟩,
  ⟨[15,13,12,8,7],0x1,0x0,828⟩,
  ⟨[15,14,9,9,8],0x1,0x0,846⟩,
  ⟨[15,14,10,8,8],0x1,0x0,849⟩,
  ⟨[15,14,10,9,7],0x1,0x0,850⟩,
  ⟨[15,14,10,10,6],0x1,0x0,852⟩,
  ⟨[15,14,11,8,7],0x1,0x0,854⟩,
  ⟨[15,15,9,8,8],0x1,0x0,864⟩]
def gateData80 : Array RowGate := #[
  ⟨[15,15,9,9,7],0x1,0x0,865⟩,
  ⟨[15,15,10,8,7],0x1,0x0,866⟩,
  ⟨[16,10,10,10,9],0x1,0x0,715⟩,
  ⟨[16,11,10,9,9],0x1,0x0,733⟩,
  ⟨[16,11,10,10,8],0x1,0x0,736⟩,
  ⟨[16,11,11,9,8],0x1,0x0,743⟩,
  ⟨[16,11,11,10,7],0x1,0x0,746⟩,
  ⟨[16,11,11,11,6],0x1,0x0,750⟩,
  ⟨[16,12,9,9,9],0x1,0x0,761⟩,
  ⟨[16,12,10,9,8],0x1,0x0,765⟩,
  ⟨[16,12,10,10,7],0x1,0x0,768⟩,
  ⟨[16,12,11,8,8],0x1,0x0,772⟩,
  ⟨[16,12,11,9,7],0x1,0x0,773⟩,
  ⟨[16,12,11,10,6],0x1,0x0,776⟩,
  ⟨[16,12,11,11,5],0x1,0x0,780⟩,
  ⟨[16,12,12,8,7],0x1,0x0,785⟩]
def gateData81 : Array RowGate := #[
  ⟨[16,13,9,9,8],0x1,0x0,807⟩,
  ⟨[16,13,10,8,8],0x1,0x0,810⟩,
  ⟨[16,13,10,9,7],0x1,0x0,811⟩,
  ⟨[16,13,10,10,6],0x1,0x0,814⟩,
  ⟨[16,13,11,8,7],0x1,0x0,817⟩,
  ⟨[16,14,9,8,8],0x1,0x0,844⟩,
  ⟨[16,14,9,9,7],0x1,0x0,845⟩,
  ⟨[16,14,10,8,7],0x1,0x0,848⟩,
  ⟨[16,15,8,8,8],0x1,0x0,862⟩,
  ⟨[16,15,9,8,7],0x1,0x0,863⟩,
  ⟨[16,16,8,8,7],0x1,0x0,872⟩,
  ⟨[17,10,10,9,9],0x1,0x0,711⟩,
  ⟨[17,10,10,10,8],0x1,0x0,714⟩,
  ⟨[17,11,9,9,9],0x1,0x0,728⟩,
  ⟨[17,11,10,9,8],0x1,0x0,732⟩,
  ⟨[17,11,10,10,7],0x1,0x0,735⟩]
def gateData82 : Array RowGate := #[
  ⟨[17,11,11,8,8],0x1,0x0,741⟩,
  ⟨[17,11,11,9,7],0x1,0x0,742⟩,
  ⟨[17,11,11,10,6],0x1,0x0,745⟩,
  ⟨[17,11,11,11,5],0x1,0x0,749⟩,
  ⟨[17,12,9,9,8],0x1,0x0,760⟩,
  ⟨[17,12,10,8,8],0x1,0x0,763⟩,
  ⟨[17,12,10,9,7],0x1,0x0,764⟩,
  ⟨[17,12,10,10,6],0x1,0x0,767⟩,
  ⟨[17,12,11,8,7],0x1,0x0,771⟩,
  ⟨[17,13,9,8,8],0x1,0x0,805⟩,
  ⟨[17,13,9,9,7],0x1,0x0,806⟩,
  ⟨[17,13,10,8,7],0x1,0x0,809⟩,
  ⟨[17,14,8,8,8],0x1,0x0,842⟩,
  ⟨[17,14,9,8,7],0x1,0x0,843⟩,
  ⟨[17,15,8,8,7],0x1,0x0,861⟩,
  ⟨[18,10,9,9,9],0x1,0x0,706⟩]
def gateData83 : Array RowGate := #[
  ⟨[18,10,10,9,8],0x1,0x0,710⟩,
  ⟨[18,10,10,10,7],0x1,0x0,713⟩,
  ⟨[18,11,9,9,8],0x1,0x0,727⟩,
  ⟨[18,11,10,8,8],0x1,0x0,730⟩,
  ⟨[18,11,10,9,7],0x1,0x0,731⟩,
  ⟨[18,11,10,10,6],0x1,0x0,734⟩,
  ⟨[18,11,11,8,7],0x1,0x0,740⟩,
  ⟨[18,12,9,8,8],0x1,0x0,758⟩,
  ⟨[18,12,9,9,7],0x1,0x0,759⟩,
  ⟨[18,12,10,8,7],0x1,0x0,762⟩,
  ⟨[18,13,8,8,8],0x1,0x0,803⟩,
  ⟨[18,13,9,8,7],0x1,0x0,804⟩,
  ⟨[18,14,8,8,7],0x1,0x0,841⟩,
  ⟨[19,9,9,9,9],0x1,0x0,697⟩,
  ⟨[19,10,9,9,8],0x1,0x0,705⟩,
  ⟨[19,10,10,8,8],0x1,0x0,708⟩]
def gateData84 : Array RowGate := #[
  ⟨[19,10,10,9,7],0x1,0x0,709⟩,
  ⟨[19,10,10,10,6],0x1,0x0,712⟩,
  ⟨[19,11,9,8,8],0x1,0x0,725⟩,
  ⟨[19,11,9,9,7],0x1,0x0,726⟩,
  ⟨[19,11,10,8,7],0x1,0x0,729⟩,
  ⟨[19,12,8,8,8],0x1,0x0,756⟩,
  ⟨[19,12,9,8,7],0x1,0x0,757⟩,
  ⟨[19,13,8,8,7],0x1,0x0,802⟩,
  ⟨[20,9,9,9,8],0x1,0x0,696⟩,
  ⟨[20,10,9,8,8],0x1,0x0,703⟩,
  ⟨[20,10,9,9,7],0x1,0x0,704⟩,
  ⟨[20,10,10,8,7],0x1,0x0,707⟩,
  ⟨[20,11,8,8,8],0x1,0x0,723⟩,
  ⟨[20,11,9,8,7],0x1,0x0,724⟩,
  ⟨[20,12,8,8,7],0x1,0x0,755⟩,
  ⟨[21,9,9,8,8],0x1,0x0,694⟩]
def gateData85 : Array RowGate := #[
  ⟨[21,9,9,9,7],0x1,0x0,695⟩,
  ⟨[21,10,8,8,8],0x1,0x0,701⟩,
  ⟨[21,10,9,8,7],0x1,0x0,702⟩,
  ⟨[21,11,8,8,7],0x1,0x0,722⟩,
  ⟨[22,9,8,8,8],0x1,0x0,692⟩,
  ⟨[22,9,9,8,7],0x1,0x0,693⟩,
  ⟨[22,10,8,8,7],0x1,0x0,700⟩,
  ⟨[23,8,8,8,8],0x1,0x0,689⟩,
  ⟨[23,9,8,8,7],0x1,0x0,691⟩,
  ⟨[24,8,8,8,7],0x1,0x0,688⟩,
  ⟨[8,8,8,8,8,7],0x1,0x0,1163⟩,
  ⟨[8,8,10,11,9,9],0x1,0x0,1165⟩,
  ⟨[8,9,9,9,9,11],0x1,0x0,1176⟩,
  ⟨[8,10,8,11,8,10],0x1,0x0,1182⟩,
  ⟨[8,10,9,9,10,9],0x1,0x0,1187⟩,
  ⟨[10,9,9,9,9,9],0x1,0x0,1175⟩]
def gateData86 : Array RowGate := #[
  ⟨[10,10,10,9,8,8],0x1,0x0,1190⟩,
  ⟨[10,10,10,9,9,7],0x1,0x0,1191⟩,
  ⟨[10,10,10,10,8,7],0x1,0x0,1192⟩,
  ⟨[11,10,9,9,9,7],0x1,0x0,1186⟩,
  ⟨[11,10,10,9,8,7],0x1,0x0,1189⟩,
  ⟨[11,11,9,8,8,8],0x1,0x0,1197⟩,
  ⟨[11,11,9,9,8,7],0x1,0x0,1198⟩,
  ⟨[11,11,10,8,8,7],0x1,0x0,1199⟩,
  ⟨[12,9,9,9,8,8],0x1,0x0,1173⟩,
  ⟨[12,9,9,9,9,7],0x1,0x0,1174⟩,
  ⟨[12,10,9,8,8,8],0x1,0x0,1184⟩,
  ⟨[12,10,9,9,8,7],0x1,0x0,1185⟩,
  ⟨[12,10,10,8,8,7],0x1,0x0,1188⟩,
  ⟨[12,11,8,8,8,8],0x1,0x0,1195⟩,
  ⟨[12,11,9,8,8,7],0x1,0x0,1196⟩,
  ⟨[12,12,8,8,8,7],0x1,0x0,1201⟩]
def gateData87 : Array RowGate := #[
  ⟨[13,9,9,8,8,8],0x1,0x0,1171⟩,
  ⟨[13,9,9,9,8,7],0x1,0x0,1172⟩,
  ⟨[13,10,8,8,8,8],0x1,0x0,1181⟩,
  ⟨[13,10,9,8,8,7],0x1,0x0,1183⟩,
  ⟨[13,11,8,8,8,7],0x1,0x0,1194⟩,
  ⟨[14,9,8,8,8,8],0x1,0x0,1169⟩,
  ⟨[14,9,9,8,8,7],0x1,0x0,1170⟩,
  ⟨[14,10,8,8,8,7],0x1,0x0,1180⟩,
  ⟨[15,8,8,8,8,8],0x1,0x0,1164⟩,
  ⟨[15,9,8,8,8,7],0x1,0x0,1168⟩,
  ⟨[16,8,8,8,8,7],0x1,0x0,1163⟩,
  ⟨[8,8,8,8,8,8,7],0x1,0x0,1370⟩]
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
  | _ => default
def gateCount : ℕ := 1404
def rootIDs : List ℕ := [220,652,643,634,624,614,603,592,580,219,1076,1053,1026,995,965,678,1020,989,959,934,672,953,928,666,905,659,651,642,633,623,613,602,591,579,218,1315,1294,1272,1251,1150,1265,1243,1142,1225,1132,1119,1103,1084,1061,1034,1003,686,1234,1221,1128,1115,1099,1080,1057,1030,999,969,682,1095,1075,1052,1025,994,964,677,1047,1019,988,958,933,671,983,952,927,665,921,904,658,650,641,632,622,612,601,590,578,568,217,1345,1333,1319,1299,1277,1155,1314,1293,1271,1250,1149,1264,1242,1141,1224,1131,1118,1102,1083,1060,1033,1002,685,1287,1261,1239,1138,1233,1220,1127,1114,1098,1079,1056,1029,998,968,681,1215,1111,1094,1074,1051,1024,993,963,676,1070,1046,1018,987,957,932,670,1014,982,951,926,664,946,920,903,657,898,649,640,631,621,611,600,589,577,567,216,1403,1402,1401,1399,1396,1391,1369,1398,1395,1390,1368,1388,1383,1366,1363,1358,1351,1340,1326,1306,1162,1393,1387,1382,1365,1380,1362,1357,1350,1339,1325,1305,1161,1378,1355,1348,1337,1323,1303,1281,1159,1334,1320,1300,1278,1156,1295,1273,1252,1151,1244,1143,1133,1120,1104,1085,1062,1035,1004,687,1385,1379,1360,1377,1354,1347,1336,1322,1302,1280,1158,1344,1332,1318,1298,1276,1154,1313,1292,1270,1249,1148,1263,1241,1140,1223,1130,1117,1101,1082,1059,1032,1001,684,1329,1311,1290,1268,1247,1146,1286,1260,1238,1137,1232,1219,1126,1113,1097,1078,1055,1028,997,967,680,1256,1231,1218,1124,1214,1110,1093,1073,1050,1023,992,962,675,1206,1090,1069,1045,1017,986,956,931,669,1042,1013,981,950,925,663,977,945,919,902,656,915,897,648,884,639,630,620,610,599,588,576,566,557,215,1400,1397,1394,1389,1367,1392,1386,1381,1364,1373,1361,1356,1349,1338,1324,1304,1160,1384,1371,1359,1376,1353,1346,1335,1321,1301,1279,1157,1343,1331,1317,1297,1275,1153,1312,1291,1269,1248,1147,1262,1240,1139,1222,1129,1116,1100,1081,1058,1031,1000,683,1372,1374,1352,1342,1330,1316,1296,1274,1152,1328,1310,1289,1267,1246,1145,1285,1259,1237,1136,1167,1166,1125,1112,1096,1077,1054,1027,996,966,679,1308,1284,1258,1236,1135,1255,1230,1217,1123,1213,1109,1092,1072,1049,1022,991,961,674,1228,1211,1107,1205,1089,1068,1044,1016,985,955,930,668,1066,1041,1012,980,949,924,662,1009,976,944,918,901,655,941,914,896,647,892,883,638,629,619,609,598,587,575,565,556,214,1375,1341,1327,1309,1288,1266,1245,1144,1307,1283,1257,1235,1134,1254,1229,1216,1122,1212,1108,1091,1071,1048,1021,990,960,673,1282,1177,1179,1178,1121,1227,1210,1106,1204,1088,1067,1043,1015,984,954,929,667,1208,1203,1087,1065,1040,1011,979,948,923,661,1038,1008,975,943,917,900,654,973,940,913,895,646,910,891,882,637,879,628,618,608,597,586,574,564,555,548,213,1253,1226,1209,1105,1207,1193,1086,1064,1039,1010,978,947,922,660,1202,1063,1037,1007,974,942,916,899,653,1006,972,939,912,894,645,937,909,890,881,636,888,878,627,871,617,607,596,585,573,563,554,547,212,1200,1036,1005,971,938,911,893,644,970,936,908,889,880,635,907,887,877,626,875,870,616,606,595,584,572,562,553,546,540,211,935,906,886,876,625,885,874,869,615,868,605,594,583,571,561,552,545,539,210,873,867,604,860,593,582,570,560,551,544,538,534,209,581,569,559,550,543,537,533,208,558,549,542,536,532,529,207,541,535,531,528,206,530,527,525,205,524,204,203,202,201,200,199,198,197,196,195,27]
end ToroidalSide55Irreducible
end
section
namespace ToroidalSide55Irreducible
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
theorem gateBlocks (b:ℕ) (h:b<88) : gateBlock b=true := by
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
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i<1404:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit
end ToroidalSide55Irreducible
end
section
namespace ToroidalSide55Irreducible
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 55 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))
def profiles := enum 27 2 0 55
private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 55 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=>55 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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
theorem listed (s : List ℕ) (sum : s.sum=55) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=>55 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 27 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m
end ToroidalSide55Irreducible
end
section
namespace ToroidalSide55Irreducible
open ToroidalSide55Strong
def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=55 ∧ 0 < width (gateData id).cap 0)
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
    ∃w,w.Perm s ∧ Wins w [55,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=55 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩
end ToroidalSide55Irreducible
end
section
namespace ToroidalSide40Reshift
open Finset ToroidalSmallColumns
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]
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
def base (A : K → Finset K) (v : K → K) (c y : K) : ℕ :=
  ((row A univ v y).erase c).card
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
def level (load : K → ℕ) (k : ℕ) := univ.filter (fun y => load y=k)
def added (load : K → ℕ) (A : Finset K) (t y : K) :=
  load y + if y-t∈A then 1 else 0
theorem zero_transition (load : K → ℕ) (A : Finset K) (t : K) :
    (level (added load A t) 0).card + hits (level load 0) A t = (level load 0).card := by
  classical
  simp only [hits,level,card_filter,sum_filter]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : y-t∈A <;> by_cases h : load y=0 <;> simp [added,hy,h]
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
def inc (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :=
  ((level (load A v) k).filter (fun y => c∈row A univ v y)).card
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
namespace ToroidalSide55Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 55
def hist (d : ℕ) (r : K → ℕ) := tab d (fun j => (level r j).card)
def hitvec (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) := tab d (fun j => hits (level r j) A z)
theorem hist_at (d : ℕ) (r : K → ℕ) {k : ℕ} (klt : k < d+1) :
    (hist d r).getD k 0=(level r k).card := tab_at d _ klt
theorem hit_at (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) {k : ℕ} (klt : k < d+1) :
    (hitvec d r A z).getD k 0=hits (level r k) A z := tab_at d _ klt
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
end ToroidalSide55Strong
end
section
namespace ToroidalSide55Strong
open Finset ToroidalSmallColumns ToroidalSide35Empty ToroidalSide40Reshift ToroidalSide40Incidence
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
theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 55 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]
theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [55,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 3 (fun _=>0)=[55,0,0,0] := hist_initial 3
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
    (win : Wins sizes [55,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)
end ToroidalSide55Strong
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
namespace ToroidalSide55Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide55Strong
private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→55 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=>55 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))
def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [55,0,0,0]
theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=55)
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
  change c.sum=55 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=>55 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=55)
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
end ToroidalSide55Irreducible
end
section
namespace ToroidalSide55Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide55Strong
theorem shape55 (A : K→Finset K) (mass : (∑i,(A i).card)=55)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ permitted (r.count 2) (r.count 3) :=
  shape_of_wins winner A mass two
end ToroidalSide55Irreducible
end
end ToroidalR8FiniteBand

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H3_R1.H1 := ToroidalR8FiniteBand.ToroidalSide55Irreducible.shape55
