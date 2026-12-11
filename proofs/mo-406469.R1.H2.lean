import OMAReductions.R_mo_406469_R1

-- Step mo-406469.R1.H2: hypothesis H2 of reduction mo-406469.R1
-- Credit: @aren209
-- H2 := ∀ N K : ℕ, 0 < N → 0 < K → ∀ kinetic : Bool,     let n := N * K     let W := completedWalks n     let a := totals N kinetic n 0 (0, 0) {(0, 0)} ∅     a.1 = (∑ w ∈ W, walkWeight kinetic w)

/-! Equivalence between the first component of `totals` and the weighted sum over `completedWalks`. -/

namespace Mo406469H2

open OMA.S_mo_406469
open scoped BigOperators

private noncomputable def walkSum (kinetic : Bool) : ℕ → Point → Finset Point → ℚ
  | 0, _, _ => 1
  | r + 1, p, visited =>
      let next := options p visited
      ∑ v ∈ next, stepWeight kinetic next * walkSum kinetic r v (insert v visited)

private lemma fst_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, Prod.fst_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Prod.fst_add, ih]

private lemma totals_fst_eq (N : ℕ) (kinetic : Bool) (r t : ℕ) (p : Point)
    (visited marbles : Finset Point) :
    (totals N kinetic r t p visited marbles).1 = walkSum kinetic r p visited := by
  induction r generalizing t p visited marbles with
  | zero => rfl
  | succ r ih =>
    dsimp only [totals, walkSum]
    rw [fst_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact congrArg (stepWeight kinetic (options p visited) * ·) (ih _ v _ _)

private def invDir (q : Point) : Fin 4 :=
  if q = (1, 0) then 0 else if q = (-1, 0) then 1 else if q = (0, 1) then 2 else 3

private lemma invDir_displacement (j : Fin 4) : invDir (displacement j) = j := by
  fin_cases j <;> simp only [displacement, invDir] <;> decide

private lemma add_displacement_invDir {p v : Point} {visited : Finset Point}
    (hv : v ∈ options p visited) :
    p + displacement (invDir (v - p)) = v := by
  rw [options, Finset.mem_sdiff, Finset.mem_image] at hv
  obtain ⟨⟨j, _, hj⟩, _⟩ := hv
  have hsub : v - p = displacement j := by
    rw [← hj]
    exact add_sub_cancel_left p (displacement j)
  rw [hsub, invDir_displacement j, hj]

private lemma eq_invDir_of_add_eq {p v : Point} {j : Fin 4} (h : p + displacement j = v) :
    j = invDir (v - p) := by
  have hsub : v - p = displacement j := by
    rw [← h]
    exact add_sub_cancel_left p (displacement j)
  rw [hsub, invDir_displacement]

private lemma position_zero {n : ℕ} (w : Fin n → Fin 4) : position w 0 = 0 := by
  unfold position
  have h : Finset.univ.filter (fun j : Fin n => j.val < 0) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact Nat.not_lt_zero j.val
  rw [h, Finset.sum_empty]

private lemma position_cons_succ {r : ℕ} (j : Fin 4) (w' : Fin r → Fin 4) (t : ℕ) :
    position (Fin.cons j w') (t + 1) = displacement j + position w' t := by
  unfold position
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  rw [Fin.val_zero, if_pos (Nat.zero_lt_succ t), Fin.cons_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ, Fin.cons_succ]
  split_ifs <;> first | rfl | omega

private lemma position_succ_of_lt {n : ℕ} (w : Fin n → Fin 4) {t : ℕ} (ht : t < n) :
    position w (t + 1) = position w t + displacement (w ⟨t, ht⟩) := by
  unfold position
  have hset : Finset.univ.filter (fun j : Fin n => j.val < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun j : Fin n => j.val < t)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨t, ht⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val < t) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]
  rw [hset, Finset.sum_insert hnot, add_comm]

private def posFrom {r : ℕ} (p : Point) (w : Fin r → Fin 4) (t : ℕ) : Point :=
  p + position w t

private def seenFrom {r : ℕ} (p : Point) (visited : Finset Point) (w : Fin r → Fin 4) (t : ℕ) :
    Finset Point :=
  visited ∪ (Finset.range (t + 1)).image (posFrom p w)

private lemma posFrom_zero {r : ℕ} (p : Point) (w : Fin r → Fin 4) :
    posFrom p w 0 = p := by
  rw [posFrom, position_zero, add_zero]

private lemma posFrom_cons_succ {r : ℕ} (p : Point) (j : Fin 4) (w' : Fin r → Fin 4) (t : ℕ) :
    posFrom p (Fin.cons j w') (t + 1) = posFrom (p + displacement j) w' t := by
  simp only [posFrom, position_cons_succ, add_assoc]

private lemma seenFrom_zero {r : ℕ} {p : Point} {visited : Finset Point}
    (hp : p ∈ visited) (w : Fin r → Fin 4) :
    seenFrom p visited w 0 = visited := by
  ext x
  simp only [seenFrom, zero_add, Finset.range_one, Finset.image_singleton, posFrom_zero,
    Finset.mem_union, Finset.mem_singleton]
  exact ⟨fun h => h.elim id fun hx => hx ▸ hp, Or.inl⟩

private lemma seenFrom_cons_succ {r : ℕ} {p : Point} {visited : Finset Point}
    (hp : p ∈ visited) (j : Fin 4) (w' : Fin r → Fin 4) (t : ℕ) :
    seenFrom p visited (Fin.cons j w') (t + 1) =
      seenFrom (p + displacement j) (insert (p + displacement j) visited) w' t := by
  ext x
  simp only [seenFrom, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro (hx | ⟨s, hs, rfl⟩)
    · exact Or.inl (Or.inr hx)
    · cases s with
      | zero =>
        rw [posFrom_zero]
        exact Or.inl (Or.inr hp)
      | succ u =>
        rw [posFrom_cons_succ]
        exact Or.inr ⟨u, Nat.lt_of_succ_lt_succ hs, rfl⟩
  · rintro ((rfl | hx) | ⟨u, hu, rfl⟩)
    · refine Or.inr ⟨1, by omega, ?_⟩
      rw [posFrom_cons_succ, posFrom_zero]
    · exact Or.inl hx
    · refine Or.inr ⟨u + 1, Nat.succ_lt_succ hu, ?_⟩
      rw [posFrom_cons_succ]

private def validWalks (r : ℕ) (p : Point) (visited : Finset Point) :
    Finset (Fin r → Fin 4) :=
  Finset.univ.filter fun w =>
    ∀ t : Fin r, posFrom p w (t.val + 1) ∉ seenFrom p visited w t.val

private noncomputable def extWeight {r : ℕ} (kinetic : Bool) (p : Point)
    (visited : Finset Point) (w : Fin r → Fin 4) : ℚ :=
  ∏ t ∈ Finset.range r, stepWeight kinetic (options (posFrom p w t) (seenFrom p visited w t))

private lemma extWeight_cons {r : ℕ} (kinetic : Bool) {p : Point} {visited : Finset Point}
    (hp : p ∈ visited) (j : Fin 4) (w' : Fin r → Fin 4) :
    extWeight kinetic p visited (Fin.cons j w') =
      stepWeight kinetic (options p visited) *
        extWeight kinetic (p + displacement j) (insert (p + displacement j) visited) w' := by
  unfold extWeight
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · rw [posFrom_zero, seenFrom_zero hp]
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [posFrom_cons_succ, seenFrom_cons_succ hp]

private lemma walkSum_eq_sum_extWeight (kinetic : Bool) (r : ℕ) (p : Point)
    (visited : Finset Point) (hp : p ∈ visited) :
    walkSum kinetic r p visited =
      ∑ w ∈ validWalks r p visited, extWeight kinetic p visited w := by
  induction r generalizing p visited with
  | zero =>
    have hv : validWalks 0 p visited = {fun i => Fin.elim0 i} := by
      ext w
      simp only [validWalks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ t => Fin.elim0 t⟩
    rw [hv, walkSum, Finset.sum_singleton]
    simp only [extWeight, Finset.prod_range_zero]
  | succ r ih =>
    rw [walkSum]
    let g : (Fin (r + 1) → Fin 4) → Point := fun w => p + displacement (w 0)
    have hmaps : ∀ w ∈ validWalks (r + 1) p visited, g w ∈ options p visited := by
      intro w hw
      simp only [validWalks, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have h0 := hw 0
      have hp1 : posFrom p w ((0 : Fin (r + 1)).val + 1) = g w := by
        rw [Fin.val_zero, zero_add, posFrom, position_succ_of_lt w (Nat.zero_lt_succ r),
          position_zero, zero_add]
        rfl
      rw [hp1, Fin.val_zero, seenFrom_zero hp] at h0
      rw [options, Finset.mem_sdiff, Finset.mem_image]
      exact ⟨⟨w 0, Finset.mem_univ _, rfl⟩, h0⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_eq : p + displacement (invDir (v - p)) = v := add_displacement_invDir hv
    rw [ih v (insert v visited) (Finset.mem_insert_self v visited), Finset.mul_sum]
    refine Finset.sum_of_injOn (fun w' : Fin r → Fin 4 => Fin.cons (invDir (v - p)) w') ?_ ?_ ?_ ?_
    · intro w₁ _ w₂ _ heq
      funext i
      have := congrArg (fun f => f i.succ) heq
      simpa only [Fin.cons_succ] using this
    · intro w' hw'
      simp only [Finset.mem_coe, Finset.mem_filter, validWalks, Finset.mem_univ,
        true_and] at hw' ⊢
      refine ⟨fun t => ?_, ?_⟩
      · refine Fin.cases ?_ ?_ t
        · rw [Fin.val_zero, zero_add, posFrom_cons_succ, posFrom_zero, hv_eq, seenFrom_zero hp]
          exact (Finset.mem_sdiff.mp hv).2
        · intro s
          rw [Fin.val_succ, posFrom_cons_succ, seenFrom_cons_succ hp, hv_eq]
          exact hw' s
      · dsimp only [g]
        rw [Fin.cons_zero]
        exact hv_eq
    · intro w hw hnot
      exfalso
      simp only [Finset.mem_filter, validWalks, Finset.mem_univ, true_and] at hw
      obtain ⟨hw_valid, hgw⟩ := hw
      apply hnot
      refine ⟨Fin.tail w, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, validWalks, Finset.mem_univ, true_and]
        intro s
        have hs := hw_valid s.succ
        rw [← Fin.cons_self_tail w] at hs
        rw [Fin.val_succ, posFrom_cons_succ, seenFrom_cons_succ hp] at hs
        have hw0 : p + displacement (w 0) = v := hgw
        rwa [hw0] at hs
      · have hj : invDir (v - p) = w 0 := (eq_invDir_of_add_eq hgw).symm
        dsimp only
        rw [hj]
        exact Fin.cons_self_tail w
    · intro w' _
      rw [extWeight_cons kinetic hp, hv_eq]

private lemma posFrom_origin {n : ℕ} (w : Fin n → Fin 4) (t : ℕ) :
    posFrom (0, 0) w t = position w t := by
  change (0 : Point) + position w t = position w t
  exact zero_add _

private lemma seenFrom_origin {n : ℕ} (w : Fin n → Fin 4) (t : ℕ) :
    seenFrom (0, 0) {(0, 0)} w t = seen w t := by
  unfold seenFrom seen
  have hpos : posFrom (0, 0) w = position w := funext (posFrom_origin w)
  rw [hpos, Finset.union_eq_right]
  intro x hx
  rw [Finset.mem_singleton] at hx
  subst hx
  rw [Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t), position_zero w⟩

private lemma validWalks_origin (n : ℕ) :
    validWalks n (0, 0) {(0, 0)} = completedWalks n := by
  classical
  ext w
  simp only [validWalks, completedWalks, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [posFrom_origin, seenFrom_origin]
  constructor
  · intro h a b hab
    dsimp only at hab
    by_contra hne
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
    · let t : Fin n := ⟨b.val - 1, by omega⟩
      have ht : t.val + 1 = b.val := by simp only [t]; omega
      have hmem : position w (t.val + 1) ∈ seen w t.val := by
        rw [ht, ← hab, seen, Finset.mem_image]
        exact ⟨a.val, Finset.mem_range.mpr (by simp only [t]; omega), rfl⟩
      exact h t hmem
    · exact hne (Fin.ext heq)
    · let t : Fin n := ⟨a.val - 1, by omega⟩
      have ht : t.val + 1 = a.val := by simp only [t]; omega
      have hmem : position w (t.val + 1) ∈ seen w t.val := by
        rw [ht, hab, seen, Finset.mem_image]
        exact ⟨b.val, Finset.mem_range.mpr (by simp only [t]; omega), rfl⟩
      exact h t hmem
  · intro hinj t hmem
    rw [seen, Finset.mem_image] at hmem
    obtain ⟨s, hs, hseq⟩ := hmem
    rw [Finset.mem_range] at hs
    have heq := hinj (a₁ := ⟨s, by omega⟩) (a₂ := ⟨t.val + 1, by omega⟩) (by dsimp only; exact hseq)
    have := congrArg Fin.val heq
    dsimp only at this
    omega

private lemma extWeight_origin (kinetic : Bool) {n : ℕ} (w : Fin n → Fin 4) :
    extWeight kinetic (0, 0) {(0, 0)} w = walkWeight kinetic w := by
  unfold extWeight walkWeight
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [posFrom_origin, seenFrom_origin]

end Mo406469H2

theorem OMA.solution : OMA.R_mo_406469_R1.H2 := by
  intro N K _ _ kinetic
  dsimp only
  rw [Mo406469H2.totals_fst_eq]
  rw [Mo406469H2.walkSum_eq_sum_extWeight kinetic (N * K) (0, 0) {(0, 0)}
    (Finset.mem_singleton_self _)]
  rw [Mo406469H2.validWalks_origin (N * K)]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact Mo406469H2.extWeight_origin kinetic w
