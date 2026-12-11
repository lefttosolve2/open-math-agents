import OMAStatements.S_mo_430678

/-! ## Proof Implementation -/

namespace OMA.P_mo_430678

open OMA.S_mo_430678

/-! ### Part 1: Singular Cohomology Functoriality and Homotopy Invariance -/

private lemma cohomMap_id (X : Type) [TopologicalSpace X] (i : ℕ) :
    cohomMap (ContinuousMap.id X) i = LinearMap.id := by
  cases i <;> (ext c; rfl)

private lemma cohomMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (i : ℕ) :
    cohomMap (g.comp f) i = (cohomMap f i).comp (cohomMap g i) := by
  cases i <;> (ext c; rfl)

private lemma val_succAbove {n : ℕ} (j : Fin (n + 1)) (r : Fin n) :
    (j.succAbove r).val = if r.val < j.val then r.val else r.val + 1 := by
  unfold Fin.succAbove
  by_cases h : r.val < j.val
  · have h' : r.castSucc < j := h
    simp [h, h']
  · have h' : ¬ r.castSucc < j := h
    simp [h, h']

private def degenIdx {n : ℕ} (k : Fin (n + 1)) (r : Fin (n + 2)) : Fin (n + 1) :=
  if h : r.val ≤ k.val then ⟨r.val, Nat.lt_of_le_of_lt h k.isLt⟩
  else ⟨r.val - 1, by omega⟩

private lemma val_degenIdx {n : ℕ} (k : Fin (n + 1)) (r : Fin (n + 2)) :
    (degenIdx k r).val = if r.val ≤ k.val then r.val else r.val - 1 := by
  simp only [degenIdx]
  split_ifs <;> rfl

private def prismDegen (n : ℕ) (k : Fin (n + 1)) : C(StdSimplex (n + 1), StdSimplex n) where
  toFun t :=
    ⟨fun m => ∑ r : Fin (n + 2), if degenIdx k r = m then t.1 r else 0,
      ⟨fun m => Finset.sum_nonneg fun r _ => by
          split_ifs
          · exact t.2.1 r
          · exact le_refl 0,
        by
          rw [Finset.sum_comm]
          have h : ∀ r : Fin (n + 2),
              (∑ m : Fin (n + 1), if degenIdx k r = m then t.1 r else 0) = t.1 r := fun r => by
            simp
          simp_rw [h]
          exact t.2.2⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun m =>
        continuous_finsetSum _ fun r _ => by
          split_ifs
          · exact (continuous_apply r).comp continuous_subtype_val
          · exact continuous_const)
      _

private def prismTime (n : ℕ) (k : Fin (n + 1)) : C(StdSimplex (n + 1), unitInterval) where
  toFun t :=
    ⟨∑ r : Fin (n + 2), if k.val < r.val then t.1 r else 0,
      ⟨Finset.sum_nonneg fun r _ => by
          split_ifs
          · exact t.2.1 r
          · exact le_refl 0,
        calc
          (∑ r : Fin (n + 2), if k.val < r.val then t.1 r else 0)
              ≤ ∑ r : Fin (n + 2), t.1 r := Finset.sum_le_sum fun r _ => by
                split_ifs
                · exact le_refl _
                · exact t.2.1 r
          _ = 1 := t.2.2⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_finsetSum _ fun r _ => by
        split_ifs
        · exact (continuous_apply r).comp continuous_subtype_val
        · exact continuous_const)
      _

private def prismMap (n : ℕ) (k : Fin (n + 1)) :
    C(StdSimplex (n + 1), unitInterval × StdSimplex n) :=
  (prismTime n k).prodMk (prismDegen n k)

private lemma sum_faceMap_ite {n : ℕ} (j : Fin (n + 2)) (P : Fin (n + 2) → Prop)
    [DecidablePred P] (t : StdSimplex n) :
    (∑ r : Fin (n + 2), if P r then (faceMap n j t).1 r else 0) =
      ∑ r : Fin (n + 1), if P (j.succAbove r) then t.1 r else 0 := by
  rw [Fin.sum_univ_succAbove _ j]
  have h0 : (faceMap n j t).1 j = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) j 0 t.1
  have hs : ∀ r : Fin (n + 1), (faceMap n j t).1 (j.succAbove r) = t.1 r := fun r =>
    Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j 0 t.1 r
  simp [h0, hs]

private lemma degenIdx_succAbove_eq {n : ℕ} (k : Fin (n + 1)) (j : Fin (n + 2))
    (hjk : j.val = k.val ∨ j.val = k.val + 1) (r : Fin (n + 1)) :
    degenIdx k (j.succAbove r) = r := by
  apply Fin.ext
  rw [val_degenIdx, val_succAbove]
  split_ifs <;> omega

private lemma prismDegen_comp_faceMap_diag {n : ℕ} (k : Fin (n + 1)) (j : Fin (n + 2))
    (hjk : j.val = k.val ∨ j.val = k.val + 1) :
    (prismDegen n k).comp (faceMap n j) = ContinuousMap.id (StdSimplex n) := by
  ext t m
  change (∑ r : Fin (n + 2), if degenIdx k r = m then (faceMap n j t).1 r else 0) = t.1 m
  rw [sum_faceMap_ite]
  simp [degenIdx_succAbove_eq k j hjk]

private lemma prismTime_comp_faceMap_eq {n : ℕ} (k : Fin (n + 1)) (j : Fin (n + 2))
    (hjk : j.val = k.val) (t : StdSimplex n) :
    (prismTime n k (faceMap n j t) : ℝ) =
      ∑ r : Fin (n + 1), if k.val ≤ r.val then t.1 r else 0 := by
  change (∑ r : Fin (n + 2), if k.val < r.val then (faceMap n j t).1 r else 0) = _
  rw [sum_faceMap_ite]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hiff : k.val < (j.succAbove r).val ↔ k.val ≤ r.val := by
    rw [val_succAbove]
    split_ifs <;> omega
  simp [hiff]

private lemma prismTime_comp_faceMap_succ {n : ℕ} (k : Fin (n + 1)) (j : Fin (n + 2))
    (hjk : j.val = k.val + 1) (t : StdSimplex n) :
    (prismTime n k (faceMap n j t) : ℝ) =
      ∑ r : Fin (n + 1), if k.val + 1 ≤ r.val then t.1 r else 0 := by
  change (∑ r : Fin (n + 2), if k.val < r.val then (faceMap n j t).1 r else 0) = _
  rw [sum_faceMap_ite]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hiff : k.val < (j.succAbove r).val ↔ k.val + 1 ≤ r.val := by
    rw [val_succAbove]
    split_ifs <;> omega
  simp [hiff]

private lemma prismMap_comp_faceMap_zero (n : ℕ) :
    (prismMap n 0).comp (faceMap n 0) =
      (ContinuousMap.const (StdSimplex n) (1 : unitInterval)).prodMk
        (ContinuousMap.id (StdSimplex n)) := by
  ext t
  · change (prismTime n 0 (faceMap n 0 t) : ℝ) = (1 : ℝ)
    rw [prismTime_comp_faceMap_eq 0 0 rfl]
    simpa using t.2.2
  · exact congrArg (fun g : C(StdSimplex n, StdSimplex n) => (g t).1 _)
      (prismDegen_comp_faceMap_diag 0 0 (Or.inl rfl))

private lemma prismMap_comp_faceMap_last (n : ℕ) :
    (prismMap n (Fin.last n)).comp (faceMap n (Fin.last (n + 1))) =
      (ContinuousMap.const (StdSimplex n) (0 : unitInterval)).prodMk
        (ContinuousMap.id (StdSimplex n)) := by
  ext t
  · change (prismTime n (Fin.last n) (faceMap n (Fin.last (n + 1)) t) : ℝ) = (0 : ℝ)
    rw [prismTime_comp_faceMap_succ (Fin.last n) (Fin.last (n + 1)) rfl]
    refine Finset.sum_eq_zero fun r _ => ?_
    have : ¬ (n + 1 ≤ r.val) := by omega
    simp [this]
  · exact congrArg (fun g : C(StdSimplex n, StdSimplex n) => (g t).1 _)
      (prismDegen_comp_faceMap_diag (Fin.last n) (Fin.last (n + 1)) (Or.inr rfl))

private lemma prismMap_comp_faceMap_cancel {m : ℕ} (r : Fin (m + 1)) :
    (prismMap (m + 1) r.castSucc).comp (faceMap (m + 1) r.succ.castSucc) =
      (prismMap (m + 1) r.succ).comp (faceMap (m + 1) r.succ.castSucc) := by
  ext t
  · change (prismTime (m + 1) r.castSucc (faceMap (m + 1) r.succ.castSucc t) : ℝ) =
      (prismTime (m + 1) r.succ (faceMap (m + 1) r.succ.castSucc t) : ℝ)
    rw [prismTime_comp_faceMap_succ r.castSucc r.succ.castSucc rfl,
      prismTime_comp_faceMap_eq r.succ r.succ.castSucc rfl]
    rfl
  · have h1 := prismDegen_comp_faceMap_diag r.castSucc r.succ.castSucc (Or.inr rfl)
    have h2 := prismDegen_comp_faceMap_diag r.succ r.succ.castSucc (Or.inl rfl)
    exact congrArg (fun g : C(StdSimplex (m + 1), StdSimplex (m + 1)) => (g t).1 _)
      (h1.trans h2.symm)

private lemma prismMap_comp_faceMap_lt {m : ℕ} (k : Fin (m + 2)) (j : Fin (m + 3))
    (hjk : j.val < k.val) :
    (prismMap (m + 1) k).comp (faceMap (m + 1) j) =
      (ContinuousMap.prodMap (ContinuousMap.id unitInterval)
        (faceMap m ⟨j.val, by omega⟩)).comp (prismMap m ⟨k.val - 1, by omega⟩) := by
  let j' : Fin (m + 2) := ⟨j.val, by omega⟩
  let k' : Fin (m + 1) := ⟨k.val - 1, by omega⟩
  ext t
  · change (∑ r : Fin (m + 3), if k.val < r.val then (faceMap (m + 1) j t).1 r else 0) =
      ∑ r : Fin (m + 2), if k'.val < r.val then t.1 r else 0
    rw [sum_faceMap_ite]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : k.val < (j.succAbove r).val ↔ k'.val < r.val := by
      rw [val_succAbove]
      simp only [k']
      split_ifs <;> omega
    simp [hiff]
  · rename_i i
    change (∑ r : Fin (m + 3), if degenIdx k r = i then (faceMap (m + 1) j t).1 r else 0) =
      (faceMap m j' (prismDegen m k' t)).1 i
    rw [sum_faceMap_ite]
    have hdeg : ∀ r : Fin (m + 2), degenIdx k (j.succAbove r) = j'.succAbove (degenIdx k' r) := by
      intro r
      apply Fin.ext
      rw [val_degenIdx, val_succAbove, val_succAbove, val_degenIdx]
      simp only [j', k']
      split_ifs <;> omega
    simp_rw [hdeg]
    refine j'.succAboveCases ?_ ?_ i
    · change _ = Fin.insertNth (α := fun _ => ℝ) j' 0 (prismDegen m k' t).1 j'
      rw [Fin.insertNth_apply_same (α := fun _ => ℝ) j' 0]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [Fin.succAbove_ne]
    · intro s
      change _ = Fin.insertNth (α := fun _ => ℝ) j' 0 (prismDegen m k' t).1 (j'.succAbove s)
      rw [Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j' 0]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Fin.succAbove_right_injective.eq_iff]

private lemma prismMap_comp_faceMap_gt {m : ℕ} (k : Fin (m + 2)) (j : Fin (m + 3))
    (hjk : k.val + 1 < j.val) :
    (prismMap (m + 1) k).comp (faceMap (m + 1) j) =
      (ContinuousMap.prodMap (ContinuousMap.id unitInterval)
        (faceMap m ⟨j.val - 1, by omega⟩)).comp (prismMap m ⟨k.val, by omega⟩) := by
  let j' : Fin (m + 2) := ⟨j.val - 1, by omega⟩
  let k' : Fin (m + 1) := ⟨k.val, by omega⟩
  ext t
  · change (∑ r : Fin (m + 3), if k.val < r.val then (faceMap (m + 1) j t).1 r else 0) =
      ∑ r : Fin (m + 2), if k'.val < r.val then t.1 r else 0
    rw [sum_faceMap_ite]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : k.val < (j.succAbove r).val ↔ k'.val < r.val := by
      rw [val_succAbove]
      simp only [k']
      split_ifs <;> omega
    simp [hiff]
  · rename_i i
    change (∑ r : Fin (m + 3), if degenIdx k r = i then (faceMap (m + 1) j t).1 r else 0) =
      (faceMap m j' (prismDegen m k' t)).1 i
    rw [sum_faceMap_ite]
    have hdeg : ∀ r : Fin (m + 2), degenIdx k (j.succAbove r) = j'.succAbove (degenIdx k' r) := by
      intro r
      apply Fin.ext
      rw [val_degenIdx, val_succAbove, val_succAbove, val_degenIdx]
      simp only [j', k']
      split_ifs <;> omega
    simp_rw [hdeg]
    refine j'.succAboveCases ?_ ?_ i
    · change _ = Fin.insertNth (α := fun _ => ℝ) j' 0 (prismDegen m k' t).1 j'
      rw [Fin.insertNth_apply_same (α := fun _ => ℝ) j' 0]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [Fin.succAbove_ne]
    · intro s
      change _ = Fin.insertNth (α := fun _ => ℝ) j' 0 (prismDegen m k' t).1 (j'.succAbove s)
      rw [Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j' 0]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Fin.succAbove_right_injective.eq_iff]

private def prismOp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {g₀ g₁ : C(X, Y)} (H : ContinuousMap.Homotopy g₀ g₁) (n : ℕ)
    (c : SingCochain Y (n + 1)) : SingCochain X n := fun σ =>
  ∑ k : Fin (n + 1),
    (-1 : ℝ) ^ (k : ℕ) *
      c (H.toContinuousMap.comp
        ((ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ).comp (prismMap n k)))

private lemma prism_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {g₀ g₁ : C(X, Y)} (H : ContinuousMap.Homotopy g₀ g₁)
    (c : SingCochain Y 0) (σ : C(StdSimplex 0, X)) :
    prismOp H 0 (coboundary Y 0 c) σ = cochainPullback g₁ 0 c σ - cochainPullback g₀ 0 c σ := by
  have h1 :
      (H.toContinuousMap.comp
        ((ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ).comp (prismMap 0 0))).comp
          (faceMap 0 0) = g₁.comp σ := by
    rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, prismMap_comp_faceMap_zero]
    ext t
    exact H.apply_one (σ t)
  have h0 :
      (H.toContinuousMap.comp
        ((ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ).comp (prismMap 0 0))).comp
          (faceMap 0 1) = g₀.comp σ := by
    have hlast := prismMap_comp_faceMap_last 0
    change (H.toContinuousMap.comp
        ((ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ).comp
          (prismMap 0 (Fin.last 0)))).comp (faceMap 0 (Fin.last 1)) = g₀.comp σ
    rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, hlast]
    ext t
    exact H.apply_zero (σ t)
  simp only [prismOp, coboundary, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  rw [h1, h0]
  change (-1 : ℝ) ^ (0 : ℕ) * ((-1 : ℝ) ^ (0 : ℕ) * c (g₁.comp σ) +
    (-1 : ℝ) ^ (1 : ℕ) * c (g₀.comp σ)) = c (g₁.comp σ) - c (g₀.comp σ)
  norm_num
  ring

private lemma prism_succ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {g₀ g₁ : C(X, Y)} (H : ContinuousMap.Homotopy g₀ g₁) (m : ℕ)
    (c : SingCochain Y (m + 1)) (σ : C(StdSimplex (m + 1), X)) :
    prismOp H (m + 1) (coboundary Y (m + 1) c) σ + coboundary X m (prismOp H m c) σ =
      cochainPullback g₁ (m + 1) c σ - cochainPullback g₀ (m + 1) c σ := by
  let T : Fin (m + 2) → Fin (m + 3) → ℝ := fun k j =>
    (-1 : ℝ) ^ (k.val + j.val) *
      c (H.toContinuousMap.comp
        ((ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ).comp
          ((prismMap (m + 1) k).comp (faceMap (m + 1) j))))
  let U : Fin (m + 2) → Fin (m + 1) → ℝ := fun j' k' =>
    (-1 : ℝ) ^ (j'.val + k'.val) *
      c (H.toContinuousMap.comp
        ((ContinuousMap.prodMap (ContinuousMap.id unitInterval) (σ.comp (faceMap m j'))).comp
          (prismMap m k')))
  have hL1 : prismOp H (m + 1) (coboundary Y (m + 1) c) σ =
      ∑ p : Fin (m + 2) × Fin (m + 3), T p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    simp only [prismOp, coboundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [T, pow_add, mul_assoc]
    rfl
  have hL2 : coboundary X m (prismOp H m c) σ =
      ∑ q : Fin (m + 2) × Fin (m + 1), U q.1 q.2 := by
    rw [Fintype.sum_prod_type]
    simp only [prismOp, coboundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun k' _ => ?_
    simp only [U, pow_add, mul_assoc]
  rw [hL1, hL2]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin (m + 2) × Fin (m + 3)))
    (fun p => p.2.val = p.1.val ∨ p.2.val = p.1.val + 1) (fun p => T p.1 p.2)
  rw [← hsplit]
  have hoff :
      (∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 3) =>
          ¬(p.2.val = p.1.val ∨ p.2.val = p.1.val + 1)), T p.1 p.2) =
        -(∑ q : Fin (m + 2) × Fin (m + 1), U q.1 q.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp =>
        let hnot := (Finset.mem_filter.mp hp).2
        if h : p.2.val < p.1.val then
          (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩)
        else
          (⟨p.2.val - 1, by omega⟩, ⟨p.1.val, by omega⟩))
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      split_ifs at heq with ha hb hb
      · simp only [Prod.mk.injEq, Fin.ext_iff] at heq
        ext <;> omega
      · simp only [Prod.mk.injEq, Fin.ext_iff] at heq
        omega
      · simp only [Prod.mk.injEq, Fin.ext_iff] at heq
        omega
      · simp only [Prod.mk.injEq, Fin.ext_iff] at heq
        ext <;> omega
    · intro q _
      by_cases hq : q.1.val ≤ q.2.val
      · refine ⟨(⟨q.2.val + 1, by omega⟩, ⟨q.1.val, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · have hlt : q.1.val < q.2.val + 1 := by omega
          simp [hlt]
      · refine ⟨(⟨q.2.val, by omega⟩, ⟨q.1.val + 1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · have hnot : ¬ (q.1.val + 1 < q.2.val) := by omega
          simp [hnot]
    · intro p hp
      have hnot := (Finset.mem_filter.mp hp).2
      by_cases hlt : p.2.val < p.1.val
      · simp only [hlt, dite_true, T, U]
        rw [prismMap_comp_faceMap_lt p.1 p.2 hlt]
        have hcomp :
            (ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ).comp
              ((ContinuousMap.prodMap (ContinuousMap.id unitInterval)
                (faceMap m ⟨p.2.val, by omega⟩)).comp (prismMap m ⟨p.1.val - 1, by omega⟩)) =
              (ContinuousMap.prodMap (ContinuousMap.id unitInterval)
                (σ.comp (faceMap m ⟨p.2.val, by omega⟩))).comp
                (prismMap m ⟨p.1.val - 1, by omega⟩) := by
          ext t <;> rfl
        rw [hcomp]
        have hexp : p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      · have hgt : p.1.val + 1 < p.2.val := by omega
        simp only [hlt, dite_false, T, U]
        rw [prismMap_comp_faceMap_gt p.1 p.2 hgt]
        have hcomp :
            (ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ).comp
              ((ContinuousMap.prodMap (ContinuousMap.id unitInterval)
                (faceMap m ⟨p.2.val - 1, by omega⟩)).comp (prismMap m ⟨p.1.val, by omega⟩)) =
              (ContinuousMap.prodMap (ContinuousMap.id unitInterval)
                (σ.comp (faceMap m ⟨p.2.val - 1, by omega⟩))).comp
                (prismMap m ⟨p.1.val, by omega⟩) := by
          ext t <;> rfl
        rw [hcomp]
        have hexp : p.1.val + p.2.val = ((p.2.val - 1) + p.1.val) + 1 := by omega
        rw [hexp, pow_succ]
        ring
  have hdiag :
      (∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 3) =>
          p.2.val = p.1.val ∨ p.2.val = p.1.val + 1), T p.1 p.2) =
        cochainPullback g₁ (m + 1) c σ - cochainPullback g₀ (m + 1) c σ := by
    have hsplit2 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 3) =>
        p.2.val = p.1.val ∨ p.2.val = p.1.val + 1))
      (fun p => p.2.val = p.1.val) (fun p => T p.1 p.2)
    rw [← hsplit2]
    have hS3 :
        (∑ p ∈ (Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 3) =>
            p.2.val = p.1.val ∨ p.2.val = p.1.val + 1)).filter (fun p => p.2.val = p.1.val),
            T p.1 p.2) =
          ∑ k : Fin (m + 2), T k k.castSucc := by
      refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.2.val = p₁.1.val := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.2.val = p₂.1.val := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (Fin.ext (by omega))
      · intro k _
        refine ⟨(k, k.castSucc), ?_, rfl⟩
        simp
      · intro p hp
        have h1 : p.2.val = p.1.val := (Finset.mem_filter.mp hp).2
        have hp2 : p.2 = p.1.castSucc := Fin.ext h1
        rw [hp2]
    have hS4 :
        (∑ p ∈ (Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 3) =>
            p.2.val = p.1.val ∨ p.2.val = p.1.val + 1)).filter (fun p => ¬p.2.val = p.1.val),
            T p.1 p.2) =
          ∑ k : Fin (m + 2), T k k.succ := by
      refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := Finset.mem_filter.mp hp₁
        have h1' := (Finset.mem_filter.mp h1.1).2
        have h2 := Finset.mem_filter.mp hp₂
        have h2' := (Finset.mem_filter.mp h2.1).2
        exact Prod.ext heq (Fin.ext (by omega))
      · intro k _
        refine ⟨(k, k.succ), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
        exact ⟨Or.inr trivial, by omega⟩
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h1' := (Finset.mem_filter.mp h1.1).2
        have hval : p.2.val = p.1.val + 1 := h1'.resolve_left h1.2
        have hp2 : p.2 = p.1.succ := Fin.ext (by simpa [Fin.val_succ] using hval)
        rw [hp2]
    rw [hS3, hS4, Fin.sum_univ_succ (f := fun k => T k k.castSucc),
      Fin.sum_univ_castSucc (f := fun k => T k k.succ)]
    have hcancel : ∀ r : Fin (m + 1),
        T r.succ r.succ.castSucc + T r.castSucc r.castSucc.succ = 0 := by
      intro r
      have hsucc_eq : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
      rw [hsucc_eq]
      simp only [T]
      rw [prismMap_comp_faceMap_cancel r]
      have hsign1 : (-1 : ℝ) ^ (r.succ.val + r.succ.castSucc.val) = 1 := by
        have : r.succ.val + r.succ.castSucc.val = 2 * (r.val + 1) := by simp; omega
        rw [this, pow_mul]
        norm_num
      have hsign2 : (-1 : ℝ) ^ (r.castSucc.val + r.succ.castSucc.val) = -1 := by
        have : r.castSucc.val + r.succ.castSucc.val = 2 * r.val + 1 := by simp; omega
        rw [this, pow_add, pow_mul]
        norm_num
      rw [hsign1, hsign2]
      ring
    have hsum_cancel :
        (∑ r : Fin (m + 1), T r.succ r.succ.castSucc) +
          (∑ r : Fin (m + 1), T r.castSucc r.castSucc.succ) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun r _ => hcancel r
    have hT0 : T 0 (0 : Fin (m + 2)).castSucc = cochainPullback g₁ (m + 1) c σ := by
      simp only [T, Fin.val_zero, Fin.val_castSucc, add_zero, pow_zero, one_mul]
      change c (H.toContinuousMap.comp
        ((ContinuousMap.prodMap (ContinuousMap.id unitInterval) σ).comp
          ((prismMap (m + 1) 0).comp (faceMap (m + 1) 0)))) = c (g₁.comp σ)
      rw [prismMap_comp_faceMap_zero]
      congr 1
      ext t
      exact H.apply_one (σ t)
    have hTlast :
        T (Fin.last (m + 1)) (Fin.last (m + 1)).succ = -cochainPullback g₀ (m + 1) c σ := by
      have hsign : (-1 : ℝ) ^ ((Fin.last (m + 1)).val + (Fin.last (m + 1)).succ.val) = -1 := by
        have : (Fin.last (m + 1)).val + (Fin.last (m + 1)).succ.val = 2 * (m + 1) + 1 := by
          simp; omega
        rw [this, pow_add, pow_mul]
        norm_num
      simp only [T, hsign, neg_one_mul]
      have hlast_eq : (Fin.last (m + 1)).succ = Fin.last (m + 2) := Fin.ext rfl
      rw [hlast_eq, prismMap_comp_faceMap_last]
      congr 2
      ext t
      exact H.apply_zero (σ t)
    rw [hT0, hTlast]
    linarith [hsum_cancel]
  linarith [hoff, hdiag]

private lemma cohomMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {g₀ g₁ : C(X, Y)} (H : ContinuousMap.Homotopy g₀ g₁) (i : ℕ) :
    cohomMap g₀ i = cohomMap g₁ i := by
  cases i with
  | zero =>
    ext c
    change Submodule.Quotient.mk (cocyclePullback g₀ 0 c) =
      Submodule.Quotient.mk (cocyclePullback g₁ 0 c)
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    funext σ
    have hc : coboundary Y 0 c.1 = 0 := LinearMap.mem_ker.mp c.2
    have h := prism_zero H c.1 σ
    rw [hc] at h
    have hz : prismOp H 0 0 σ = 0 := by simp [prismOp]
    rw [hz] at h
    exact (sub_eq_zero.mp h.symm).symm
  | succ m =>
    ext c
    change Submodule.Quotient.mk (cocyclePullback g₀ (m + 1) c) =
      Submodule.Quotient.mk (cocyclePullback g₁ (m + 1) c)
    symm
    rw [Submodule.Quotient.eq]
    refine ⟨prismOp H m c.1, ?_⟩
    funext σ
    have hc : coboundary Y (m + 1) c.1 = 0 := LinearMap.mem_ker.mp c.2
    have h := prism_succ H m c.1 σ
    rw [hc] at h
    have hz : prismOp H (m + 1) 0 σ = 0 := by simp [prismOp]
    rw [hz, zero_add] at h
    exact h

/-! ### Part 2: Homotopy Lifting Property for Locally Trivial Bundles over Compact T2 Bases -/

private def clampUnit (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 x)⟩⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampUnit_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (clampUnit x : ℝ) = x := by
  simp [clampUnit, min_eq_right h1, max_eq_right h0]

private lemma clampUnit_of_le_zero {x : ℝ} (h0 : x ≤ 0) : clampUnit x = 0 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 0
  rw [min_eq_right (le_trans h0 (by norm_num)), max_eq_left h0]

private lemma clampUnit_of_one_le {x : ℝ} (h1 : 1 ≤ x) : clampUnit x = 1 := by
  apply Subtype.ext
  change max 0 (min 1 x) = 1
  rw [min_eq_left h1, max_eq_right (by norm_num)]

private lemma hlp_of_cover {M N Z : Type}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
    {p : M → N} (H : C(unitInterval × Z, N)) (g : C(Z, M))
    (hg : ∀ z : Z, p (g z) = H (0, z))
    (R : ℕ) (f : Fin R → C(Z, ℝ))
    (U : Fin R → Set N) (F : Fin R → Type) [∀ r, TopologicalSpace (F r)]
    (φ : ∀ r, (p ⁻¹' U r) ≃ₜ (U r × F r))
    (hφ : ∀ r (e : p ⁻¹' U r), (φ r e).1.1 = p e.1)
    (hU : ∀ r z, (1 / 2 : ℝ) ≤ f r z → ∀ t : unitInterval, H (t, z) ∈ U r)
    (hcov : ∀ z, ∃ r, (1 / 2 : ℝ) < f r z) :
    ∃ G : C(unitInterval × Z, M),
      (∀ z : Z, G (0, z) = g z) ∧ (∀ t z, p (G (t, z)) = H (t, z)) := by
  let ρ : Fin R → Z → ℝ := fun r z => max 0 (f r z - 1 / 2)
  have hρ_cont : ∀ r, Continuous (ρ r) := fun r =>
    continuous_const.max ((f r).continuous.sub continuous_const)
  have hρ_nonneg : ∀ r z, 0 ≤ ρ r z := fun r z => le_max_left 0 _
  let S : Z → ℝ := fun z => ∑ r : Fin R, ρ r z
  have hS_pos : ∀ z, 0 < S z := fun z => by
    obtain ⟨r₀, hr₀⟩ := hcov z
    have hpos : 0 < ρ r₀ z := lt_max_of_lt_right (by linarith)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun r _ => hρ_nonneg r z) (Finset.mem_univ r₀))
  have hS_cont : Continuous S := continuous_finsetSum _ fun r _ => hρ_cont r
  let ψ : Fin R → Z → ℝ := fun r z => ρ r z / S z
  have hψ_cont : ∀ r, Continuous (ψ r) := fun r =>
    (hρ_cont r).div hS_cont fun z => ne_of_gt (hS_pos z)
  have hψ_nonneg : ∀ r z, 0 ≤ ψ r z := fun r z =>
    div_nonneg (hρ_nonneg r z) (le_of_lt (hS_pos z))
  have hψ_sum : ∀ z, (∑ r : Fin R, ψ r z) = 1 := fun z => by
    simp only [ψ, ← Finset.sum_div]
    exact div_self (ne_of_gt (hS_pos z))
  let τ : ℕ → C(Z, unitInterval) := fun k =>
    ⟨fun z =>
      ⟨∑ r : Fin R, if r.val < k then ψ r z else 0,
        ⟨Finset.sum_nonneg fun r _ => by
            split_ifs
            · exact hψ_nonneg r z
            · exact le_refl 0,
          calc
            (∑ r : Fin R, if r.val < k then ψ r z else 0)
                ≤ ∑ r : Fin R, ψ r z := Finset.sum_le_sum fun r _ => by
                  split_ifs
                  · exact le_refl _
                  · exact hψ_nonneg r z
            _ = 1 := hψ_sum z⟩⟩,
      Continuous.subtype_mk
        (continuous_finsetSum _ fun r _ => by
          split_ifs
          · exact hψ_cont r
          · exact continuous_const)
        _⟩
  have hτ_zero : ∀ z, τ 0 z = 0 := fun z => by
    apply Subtype.ext
    change (∑ r : Fin R, if r.val < 0 then ψ r z else 0) = 0
    simp
  have hτ_R : ∀ z, τ R z = 1 := fun z => by
    apply Subtype.ext
    change (∑ r : Fin R, if r.val < R then ψ r z else 0) = 1
    have : ∀ r : Fin R, r.val < R := fun r => r.isLt
    simp_rw [if_pos (this _)]
    exact hψ_sum z
  have hτ_mono : ∀ k z, τ k z ≤ τ (k + 1) z := fun k z => by
    change (∑ r : Fin R, if r.val < k then ψ r z else 0) ≤
      ∑ r : Fin R, if r.val < k + 1 then ψ r z else 0
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with h1 h2
    · exact le_refl _
    · omega
    · exact hψ_nonneg r z
    · exact le_refl _
  have hτ_eq_of_le : ∀ (k : ℕ) (hk : k < R) (z : Z),
      f ⟨k, hk⟩ z ≤ 1 / 2 → τ (k + 1) z = τ k z := by
    intro k hk z hle
    apply Subtype.ext
    change (∑ r : Fin R, if r.val < k + 1 then ψ r z else 0) =
      ∑ r : Fin R, if r.val < k then ψ r z else 0
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : r.val < k
    · have h2 : r.val < k + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : r.val < k + 1
      · have hrk : r = ⟨k, hk⟩ := Fin.ext (show r.val = k by omega)
        subst hrk
        simp only [h1, h2, ite_true, ite_false, ψ, ρ]
        have : max 0 (f ⟨k, hk⟩ z - 1 / 2) = 0 := max_eq_left (by linarith)
        rw [this, zero_div]
      · simp [h1, h2]
  have hind : ∀ k : ℕ, k ≤ R →
      ∃ G : C(unitInterval × Z, M),
        (∀ z, G (0, z) = g z) ∧
        (∀ t z, p (G (t, z)) = H (min t (τ k z), z)) ∧
        (∀ t z, G (t, z) = G (min t (τ k z), z)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨fun q => g q.2, g.continuous.comp continuous_snd⟩,
        fun _ => rfl,
        fun t z => by
          have : min t (τ 0 z) = 0 := by
            rw [hτ_zero z, min_eq_right (show (0 : unitInterval) ≤ t from t.2.1)]
          rw [this]
          exact hg z,
        fun _ _ => rfl⟩
    | succ k ih =>
      intro hkR
      have hk : k < R := by omega
      obtain ⟨Gk, hGk0, hGkp, hGkconst⟩ := ih (by omega)
      let r : Fin R := ⟨k, hk⟩
      let C_set : Set (unitInterval × Z) := {q | (1 / 2 : ℝ) ≤ f r q.2}
      let D_set : Set (unitInterval × Z) := {q | f r q.2 ≤ (1 / 2 : ℝ)}
      have hC_closed : IsClosed C_set :=
        isClosed_le continuous_const ((f r).continuous.comp continuous_snd)
      have hD_closed : IsClosed D_set :=
        isClosed_le ((f r).continuous.comp continuous_snd) continuous_const
      let stepC : ∀ q : unitInterval × Z, (1 / 2 : ℝ) ≤ f r q.2 → M := fun q hq =>
        if q.1 ≤ τ k q.2 then Gk q
        else
          ((φ r).symm
            (⟨H (min q.1 (τ (k + 1) q.2), q.2), hU r q.2 hq _⟩,
              (φ r ⟨Gk (τ k q.2, q.2), by
                have hp := hGkp (τ k q.2) q.2
                rw [min_self] at hp
                show p (Gk (τ k q.2, q.2)) ∈ U r
                rw [hp]
                exact hU r q.2 hq _⟩).2)).1
      let GnextFun : unitInterval × Z → M := fun q =>
        if hq : (1 / 2 : ℝ) ≤ f r q.2 then stepC q hq else Gk q
      have hstepC_agree_t : ∀ q (hq : (1 / 2 : ℝ) ≤ f r q.2), q.1 = τ k q.2 →
          ((φ r).symm
            (⟨H (min q.1 (τ (k + 1) q.2), q.2), hU r q.2 hq _⟩,
              (φ r ⟨Gk (τ k q.2, q.2), by
                have hp := hGkp (τ k q.2) q.2
                rw [min_self] at hp
                show p (Gk (τ k q.2, q.2)) ∈ U r
                rw [hp]
                exact hU r q.2 hq _⟩).2)).1 = Gk q := by
        intro q hq hqt
        have hmin : min q.1 (τ (k + 1) q.2) = τ k q.2 := by
          rw [hqt, min_eq_left (hτ_mono k q.2)]
        have hp : p (Gk (τ k q.2, q.2)) = H (τ k q.2, q.2) := by
          have := hGkp (τ k q.2) q.2
          rwa [min_self] at this
        have hpair :
            ((⟨H (min q.1 (τ (k + 1) q.2), q.2), hU r q.2 hq _⟩ : U r),
              (φ r ⟨Gk (τ k q.2, q.2), by
                show p (Gk (τ k q.2, q.2)) ∈ U r; rw [hp]; exact hU r q.2 hq _⟩).2) =
              φ r ⟨Gk (τ k q.2, q.2), by
                show p (Gk (τ k q.2, q.2)) ∈ U r; rw [hp]; exact hU r q.2 hq _⟩ := by
          apply Prod.ext
          · apply Subtype.ext
            change H (min q.1 (τ (k + 1) q.2), q.2) =
              ((φ r ⟨Gk (τ k q.2, q.2), by
                show p (Gk (τ k q.2, q.2)) ∈ U r; rw [hp]; exact hU r q.2 hq _⟩).1 : N)
            rw [hφ r, hp, hmin]
          · rfl
        rw [hpair, (φ r).symm_apply_apply]
        cases q
        simp only at hqt ⊢
        rw [hqt]
      have hGnext_on_D : ∀ q ∈ D_set, GnextFun q = Gk q := by
        intro q hqD
        simp only [GnextFun]
        split_ifs with hqC
        · simp only [stepC]
          split_ifs with hle
          · rfl
          · have hτeq : τ (k + 1) q.2 = τ k q.2 := hτ_eq_of_le k hk q.2 hqD
            have hmin : min q.1 (τ (k + 1) q.2) = τ k q.2 := by
              rw [hτeq, min_eq_right (le_of_not_ge hle)]
            have hp : p (Gk (τ k q.2, q.2)) = H (τ k q.2, q.2) := by
              have := hGkp (τ k q.2) q.2
              rwa [min_self] at this
            have hpair :
                ((⟨H (min q.1 (τ (k + 1) q.2), q.2), hU r q.2 hqC _⟩ : U r),
                  (φ r ⟨Gk (τ k q.2, q.2), by
                    show p (Gk (τ k q.2, q.2)) ∈ U r; rw [hp]; exact hU r q.2 hqC _⟩).2) =
                  φ r ⟨Gk (τ k q.2, q.2), by
                    show p (Gk (τ k q.2, q.2)) ∈ U r; rw [hp]; exact hU r q.2 hqC _⟩ := by
              apply Prod.ext
              · apply Subtype.ext
                change H (min q.1 (τ (k + 1) q.2), q.2) =
                  ((φ r ⟨Gk (τ k q.2, q.2), by
                    show p (Gk (τ k q.2, q.2)) ∈ U r; rw [hp]; exact hU r q.2 hqC _⟩).1 : N)
                rw [hφ r, hp, hmin]
              · rfl
            rw [hpair, (φ r).symm_apply_apply]
            have hc := hGkconst q.1 q.2
            rw [min_eq_right (le_of_not_ge hle)] at hc
            exact hc.symm
        · rfl
      have hC_cont : ContinuousOn GnextFun C_set := by
        let C1 : Set (unitInterval × Z) := C_set ∩ {q | q.1 ≤ τ k q.2}
        let C2 : Set (unitInterval × Z) := C_set ∩ {q | τ k q.2 ≤ q.1}
        have hC_eq : C_set = C1 ∪ C2 := by
          ext q
          simp only [C1, C2, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · intro hq
            rcases le_total q.1 (τ k q.2) with h | h
            · exact Or.inl ⟨hq, h⟩
            · exact Or.inr ⟨hq, h⟩
          · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
        have hC1_closed : IsClosed C1 :=
          hC_closed.inter (isClosed_le continuous_fst ((τ k).continuous.comp continuous_snd))
        have hC2_closed : IsClosed C2 :=
          hC_closed.inter (isClosed_le ((τ k).continuous.comp continuous_snd) continuous_fst)
        rw [hC_eq]
        refine ContinuousOn.union_of_isClosed ?_ ?_ hC1_closed hC2_closed
        · refine Gk.continuous.continuousOn.congr fun q hq => ?_
          have hq1 : (1 / 2 : ℝ) ≤ f r q.2 := hq.1
          have hq2 : q.1 ≤ τ k q.2 := hq.2
          simp only [GnextFun, stepC, hq1, dite_true, hq2, ite_true]
        · have hsub : Continuous (fun q : C2 =>
              ((φ r).symm
                (⟨H (min q.1.1 (τ (k + 1) q.1.2), q.1.2), hU r q.1.2 q.2.1 _⟩,
                  (φ r ⟨Gk (τ k q.1.2, q.1.2), by
                    have hp := hGkp (τ k q.1.2) q.1.2
                    rw [min_self] at hp
                    show p (Gk (τ k q.1.2, q.1.2)) ∈ U r
                    rw [hp]
                    exact hU r q.1.2 q.2.1 _⟩).2)).1) := by
            refine continuous_subtype_val.comp ((φ r).symm.continuous.comp ?_)
            refine Continuous.prodMk ?_ ?_
            · refine Continuous.subtype_mk ?_ _
              exact H.continuous.comp
                (((continuous_fst.comp continuous_subtype_val).min
                  ((τ (k + 1)).continuous.comp
                    (continuous_snd.comp continuous_subtype_val))).prodMk
                  (continuous_snd.comp continuous_subtype_val))
            · refine continuous_snd.comp ((φ r).continuous.comp (Continuous.subtype_mk ?_ _))
              exact Gk.continuous.comp
                (((τ k).continuous.comp (continuous_snd.comp continuous_subtype_val)).prodMk
                  (continuous_snd.comp continuous_subtype_val))
          rw [continuousOn_iff_continuous_domRestrict]
          refine hsub.congr fun q => ?_
          have hq1 : (1 / 2 : ℝ) ≤ f r q.1.2 := q.2.1
          have hq2 : τ k q.1.2 ≤ q.1.1 := q.2.2
          simp only [Set.domRestrict_apply, GnextFun, stepC, hq1, dite_true]
          split_ifs with hle
          · exact hstepC_agree_t q.1 hq1 (le_antisymm hle hq2)
          · rfl
      have hD_cont : ContinuousOn GnextFun D_set :=
        Gk.continuous.continuousOn.congr hGnext_on_D
      have hCD_univ : C_set ∪ D_set = Set.univ := by
        ext q
        simp only [C_set, D_set, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_total (1 / 2 : ℝ) (f r q.2)
      have hGnext_cont : Continuous GnextFun := by
        rw [← continuousOn_univ, ← hCD_univ]
        exact hC_cont.union_of_isClosed hD_cont hC_closed hD_closed
      refine ⟨⟨GnextFun, hGnext_cont⟩, ?_, ?_, ?_⟩
      · intro z
        change GnextFun (0, z) = g z
        simp only [GnextFun, stepC]
        split_ifs with hq hle
        · exact hGk0 z
        · exact absurd (τ k z).2.1 hle
        · exact hGk0 z
      · intro t z
        change p (GnextFun (t, z)) = H (min t (τ (k + 1) z), z)
        by_cases hq : (1 / 2 : ℝ) ≤ f r z
        · simp only [GnextFun, stepC, hq, dite_true]
          split_ifs with hle
          · rw [hGkp t z, min_eq_left hle, min_eq_left (le_trans hle (hτ_mono k z))]
          · rw [← hφ r, (φ r).apply_symm_apply]
        · have hqD : (t, z) ∈ D_set := le_of_not_ge hq
          rw [hGnext_on_D (t, z) hqD, hGkp t z, hτ_eq_of_le k hk z hqD]
      · intro t z
        change GnextFun (t, z) = GnextFun (min t (τ (k + 1) z), z)
        by_cases hq : (1 / 2 : ℝ) ≤ f r z
        · simp only [GnextFun, stepC, hq, dite_true]
          by_cases hle : t ≤ τ k z
          · have hmin1 : min t (τ (k + 1) z) = t := min_eq_left (le_trans hle (hτ_mono k z))
            simp [hle, hmin1]
          · by_cases hle2 : min t (τ (k + 1) z) ≤ τ k z
            · have hmin_eq : min t (τ (k + 1) z) = τ k z := by
                have h1 : τ k z ≤ t := le_of_not_ge hle
                have h2 : τ k z ≤ τ (k + 1) z := hτ_mono k z
                exact le_antisymm hle2 (le_min h1 h2)
              simp only [hle, hle2, ite_false, ite_true]
              rw [hmin_eq]
              have := hstepC_agree_t (τ k z, z) hq rfl
              simpa [min_eq_left (hτ_mono k z), hmin_eq] using this
            · simp only [hle, hle2, ite_false, min_assoc, min_self]
        · have hqD : (t, z) ∈ D_set := le_of_not_ge hq
          have hqD' : (min t (τ (k + 1) z), z) ∈ D_set := hqD
          rw [hGnext_on_D (t, z) hqD, hGnext_on_D _ hqD', hτ_eq_of_le k hk z hqD]
          exact hGkconst t z
  obtain ⟨GR, hGR0, hGRp, _⟩ := hind R (le_refl R)
  refine ⟨GR, hGR0, fun t z => ?_⟩
  rw [hGRp t z, hτ_R z, min_eq_left (show t ≤ (1 : unitInterval) from t.2.2)]

private lemma hlp_compact {M N Z : Type}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z]
    {p : M → N}
    (hp_triv : ∀ x : N, ∃ (U : Set N) (_ : IsOpen U) (_ : x ∈ U)
      (φ : (p ⁻¹' U) ≃ₜ (U × (p ⁻¹' ({x} : Set N)))),
      ∀ e : p ⁻¹' U, (φ e).1.1 = p e.1)
    (H : C(unitInterval × Z, N)) (g : C(Z, M))
    (hg : ∀ z : Z, p (g z) = H (0, z)) :
    ∃ G : C(unitInterval × Z, M),
      (∀ z : Z, G (0, z) = g z) ∧ (∀ t z, p (G (t, z)) = H (t, z)) := by
  by_cases hZ : IsEmpty Z
  · refine ⟨⟨fun q => isEmptyElim q.2, continuous_of_discreteTopology⟩,
      fun z => isEmptyElim z, fun _ z => isEmptyElim z⟩
  have hZne : Nonempty Z := not_isEmpty_iff.mp hZ
  have hlocal : ∀ z : Z, ∃ (δ : ℝ) (_ : 0 < δ) (V : Set Z) (_ : IsOpen V) (_ : z ∈ V),
      ∀ (a b : unitInterval), (b : ℝ) - (a : ℝ) < δ →
        ∃ (x : N) (U : Set N) (_ : IsOpen U) (_ : x ∈ U)
          (φ : (p ⁻¹' U) ≃ₜ (U × (p ⁻¹' ({x} : Set N)))),
          (∀ e : p ⁻¹' U, (φ e).1.1 = p e.1) ∧
          ∀ (t : unitInterval) (w : Z), a ≤ t → t ≤ b → w ∈ V → H (t, w) ∈ U := by
    intro z
    have hpt : ∀ t : unitInterval, ∃ (ε : ℝ) (_ : 0 < ε) (Vt : Set Z) (_ : IsOpen Vt) (_ : z ∈ Vt)
        (U : Set N) (_ : IsOpen U) (_ : H (t, z) ∈ U)
        (φ : (p ⁻¹' U) ≃ₜ (U × (p ⁻¹' ({H (t, z)} : Set N)))),
        (∀ e : p ⁻¹' U, (φ e).1.1 = p e.1) ∧
        ∀ s w, s ∈ Metric.ball t ε → w ∈ Vt → H (s, w) ∈ U := by
      intro t
      obtain ⟨U, hUopen, hUmem, φ, hφ⟩ := hp_triv (H (t, z))
      have hpre : IsOpen (H ⁻¹' U) := hUopen.preimage H.continuous
      have hmem : (t, z) ∈ H ⁻¹' U := hUmem
      rw [isOpen_prod_iff] at hpre
      obtain ⟨W, Vt, hWopen, hVtopen, htW, hzVt, hsub⟩ := hpre t z hmem
      obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hWopen t htW
      exact ⟨ε, hεpos, Vt, hVtopen, hzVt, U, hUopen, hUmem, φ, hφ,
        fun s w hs hw => hsub ⟨hball hs, hw⟩⟩
    choose ε hε Vt hVt hzVt Ut hUt hUtm φt hφt hmap using hpt
    have hcovI : (Set.univ : Set unitInterval) ⊆ ⋃ t : unitInterval, Metric.ball t (ε t / 2) :=
      fun t _ => Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (half_pos (hε t))⟩
    obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover
      (fun t => Metric.ball t (ε t / 2)) (fun _ => Metric.isOpen_ball) hcovI
    have hS_ne : S.Nonempty := by
      have h0 : (0 : unitInterval) ∈ ⋃ t ∈ S, Metric.ball t (ε t / 2) := hScov (Set.mem_univ 0)
      rcases Set.mem_iUnion₂.mp h0 with ⟨t, ht, _⟩
      exact ⟨t, ht⟩
    let δ : ℝ := S.inf' hS_ne (fun t => ε t / 2)
    have hδpos : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun t _ => half_pos (hε t)
    let V : Set Z := ⋂ t ∈ S, Vt t
    have hVopen : IsOpen V := isOpen_biInter_finset fun t _ => hVt t
    have hzV : z ∈ V := Set.mem_iInter₂.mpr fun t _ => hzVt t
    refine ⟨δ, hδpos, V, hVopen, hzV, fun a b hab => ?_⟩
    have ha : a ∈ ⋃ t ∈ S, Metric.ball t (ε t / 2) := hScov (Set.mem_univ a)
    rcases Set.mem_iUnion₂.mp ha with ⟨t₀, ht₀S, ha_ball⟩
    have hδle : δ ≤ ε t₀ / 2 := Finset.inf'_le _ ht₀S
    refine ⟨H (t₀, z), Ut t₀, hUt t₀, hUtm t₀, φt t₀, hφt t₀, fun s w has hsb hw => ?_⟩
    have hdist_sa : dist s a < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 : (a : ℝ) ≤ (s : ℝ) := has
      have h2 : (s : ℝ) ≤ (b : ℝ) := hsb
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hs_ball : s ∈ Metric.ball t₀ (ε t₀) := by
      rw [Metric.mem_ball] at ha_ball ⊢
      calc dist s t₀ ≤ dist s a + dist a t₀ := dist_triangle s a t₀
        _ < δ + ε t₀ / 2 := add_lt_add hdist_sa ha_ball
        _ ≤ ε t₀ / 2 + ε t₀ / 2 := by linarith
        _ = ε t₀ := add_halves _
    exact hmap t₀ s w hs_ball (Set.mem_iInter₂.mp hw t₀ ht₀S)
  choose δ hδ V hV hzV hVprop using hlocal
  have hury : ∀ z : Z, ∃ fz : C(Z, ℝ), fz z = 1 ∧ (∀ w, w ∉ V z → fz w = 0) ∧
      ∀ w, fz w ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    have hdisj : Disjoint ({z} : Set Z) (V z)ᶜ := by
      rw [Set.disjoint_singleton_left, Set.mem_compl_iff, not_not]
      exact hzV z
    obtain ⟨fz, h0, h1, hIcc⟩ := exists_continuous_zero_one_of_isClosed
      (hV z).isClosed_compl isClosed_singleton hdisj.symm
    exact ⟨fz, h1 (Set.mem_singleton z), fun w hw => h0 hw, hIcc⟩
  choose fz hfz1 hfz0 hfzIcc using hury
  have hcovZ : (Set.univ : Set Z) ⊆ ⋃ z : Z, {w | (1 / 2 : ℝ) < fz z w} := fun z _ =>
    Set.mem_iUnion.mpr ⟨z, by show (1 / 2 : ℝ) < fz z z; rw [hfz1 z]; norm_num⟩
  obtain ⟨SZ, hSZcov⟩ := isCompact_univ.elim_finite_subcover
    (fun z => {w | (1 / 2 : ℝ) < fz z w})
    (fun z => isOpen_lt continuous_const (fz z).continuous) hcovZ
  have hSZ_ne : SZ.Nonempty := by
    obtain ⟨z₀⟩ := hZne
    rcases Set.mem_iUnion₂.mp (hSZcov (Set.mem_univ z₀)) with ⟨z, hz, _⟩
    exact ⟨z, hz⟩
  let δ₀ : ℝ := SZ.inf' hSZ_ne δ
  have hδ₀pos : 0 < δ₀ := (Finset.lt_inf'_iff hSZ_ne).mpr fun z _ => hδ z
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ₀)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have : (0 : ℝ) < 1 / δ₀ := div_pos one_pos hδ₀pos
    linarith
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hstep_lt : (1 : ℝ) / (m : ℝ) < δ₀ := by
    rw [div_lt_iff₀ hm_real]
    have h1 : 1 < (m : ℝ) * δ₀ := by
      have := (div_lt_iff₀ hδ₀pos).mp hm
      linarith
    linarith
  -- Enumerate SZ as Fin R
  let eSZ : Fin SZ.card ≃ ↥SZ := SZ.equivFin.symm
  let R := SZ.card
  -- Inductive step over j ≤ m subintervals
  have hsub_lift : ∀ j : ℕ, j ≤ m →
      ∃ G : C(unitInterval × Z, M),
        (∀ z, G (0, z) = g z) ∧
        (∀ t z, p (G (t, z)) = H (min t (clampUnit ((j : ℝ) / (m : ℝ))), z)) ∧
        (∀ t z, G (t, z) = G (min t (clampUnit ((j : ℝ) / (m : ℝ))), z)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⟨fun q => g q.2, g.continuous.comp continuous_snd⟩,
        fun _ => rfl,
        fun t z => by
          have hc0 : clampUnit ((0 : ℕ) / (m : ℝ)) = 0 := by
            simp [clampUnit_of_le_zero]
          rw [hc0, min_eq_right (show (0 : unitInterval) ≤ t from t.2.1)]
          exact hg z,
        fun _ _ => rfl⟩
    | succ j ih =>
      intro hjm
      obtain ⟨Gj, hGj0, hGjp, hGjconst⟩ := ih (by omega)
      let a : unitInterval := clampUnit ((j : ℝ) / (m : ℝ))
      let b : unitInterval := clampUnit (((j + 1 : ℕ) : ℝ) / (m : ℝ))
      have ha_val : (a : ℝ) = (j : ℝ) / (m : ℝ) := by
        apply clampUnit_of_mem
        · exact div_nonneg (Nat.cast_nonneg j) (le_of_lt hm_real)
        · rw [div_le_one hm_real]; exact_mod_cast (show j ≤ m by omega)
      have hb_val : (b : ℝ) = ((j + 1 : ℕ) : ℝ) / (m : ℝ) := by
        apply clampUnit_of_mem
        · exact div_nonneg (Nat.cast_nonneg (j + 1)) (le_of_lt hm_real)
        · rw [div_le_one hm_real]; exact_mod_cast hjm
      have hab_le : a ≤ b := by
        show (a : ℝ) ≤ (b : ℝ)
        rw [ha_val, hb_val]
        apply div_le_div_of_nonneg_right _ (le_of_lt hm_real)
        exact_mod_cast Nat.le_succ j
      have hba_lt : ∀ z ∈ SZ, (b : ℝ) - (a : ℝ) < δ z := by
        intro z hz
        have hdiff : (b : ℝ) - (a : ℝ) = 1 / (m : ℝ) := by
          rw [hb_val, ha_val, Nat.cast_add, Nat.cast_one]
          ring
        rw [hdiff]
        exact lt_of_lt_of_le hstep_lt (Finset.inf'_le δ hz)
      -- Sub-homotopy on [a, b]
      let Hj : C(unitInterval × Z, N) :=
        ⟨fun q => H (clampUnit (((j : ℝ) + (q.1 : ℝ)) / (m : ℝ)), q.2),
          H.continuous.comp
            ((continuous_clampUnit.comp
              ((continuous_const.add
                (continuous_subtype_val.comp continuous_fst)).div_const _)).prodMk
              continuous_snd)⟩
      let gj : C(Z, M) := ⟨fun z => Gj (a, z), Gj.continuous.comp (Continuous.prodMk_right a)⟩
      have hgj : ∀ z, p (gj z) = Hj (0, z) := fun z => by
        have hp := hGjp a z
        rw [min_self] at hp
        simpa [gj, Hj, a] using hp
      -- Extract cover data for each r : Fin R
      have hcover_r : ∀ r : Fin R, ∃ (x : N) (U : Set N) (_ : IsOpen U) (_ : x ∈ U)
          (φ : (p ⁻¹' U) ≃ₜ (U × (p ⁻¹' ({x} : Set N)))),
          (∀ e : p ⁻¹' U, (φ e).1.1 = p e.1) ∧
          ∀ w : Z, (1 / 2 : ℝ) ≤ fz (eSZ r).1 w → ∀ s : unitInterval, Hj (s, w) ∈ U := by
        intro r
        obtain ⟨x, U, hUo, hUm, φ, hφ, hmap⟩ :=
          hVprop (eSZ r).1 a b (hba_lt (eSZ r).1 (eSZ r).2)
        refine ⟨x, U, hUo, hUm, φ, hφ, fun w hw s => ?_⟩
        have hwV : w ∈ V (eSZ r).1 := by
          by_contra hnot
          have := hfz0 (eSZ r).1 w hnot
          linarith
        have ht_ge : a ≤ clampUnit (((j : ℝ) + (s : ℝ)) / (m : ℝ)) := by
          show (a : ℝ) ≤ (clampUnit (((j : ℝ) + (s : ℝ)) / (m : ℝ)) : ℝ)
          rw [ha_val, clampUnit_of_mem]
          · apply div_le_div_of_nonneg_right _ (le_of_lt hm_real)
            linarith [s.2.1]
          · exact div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j, s.2.1]) (le_of_lt hm_real)
          · rw [div_le_one hm_real]
            have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
            linarith [s.2.2]
        have ht_le : clampUnit (((j : ℝ) + (s : ℝ)) / (m : ℝ)) ≤ b := by
          show (clampUnit (((j : ℝ) + (s : ℝ)) / (m : ℝ)) : ℝ) ≤ (b : ℝ)
          rw [hb_val, clampUnit_of_mem]
          · apply div_le_div_of_nonneg_right _ (le_of_lt hm_real)
            push_cast
            linarith [s.2.2]
          · exact div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j, s.2.1]) (le_of_lt hm_real)
          · rw [div_le_one hm_real]
            have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
            linarith [s.2.2]
        exact hmap _ w ht_ge ht_le hwV
      choose x_r U_r hUo_r hUm_r φ_r hφ_r hmap_r using hcover_r
      have hcov_r : ∀ w : Z, ∃ r : Fin R, (1 / 2 : ℝ) < fz (eSZ r).1 w := fun w => by
        rcases Set.mem_iUnion₂.mp (hSZcov (Set.mem_univ w)) with ⟨z, hz, hlt⟩
        exact ⟨eSZ.symm ⟨z, hz⟩, by simpa using hlt⟩
      obtain ⟨Lj, hLj0, hLjp⟩ := hlp_of_cover Hj gj hgj R (fun r => fz (eSZ r).1)
        U_r (fun r => ↥(p ⁻¹' ({x_r r} : Set N))) φ_r hφ_r hmap_r hcov_r
      -- Glue Gj on t ≤ a and Lj(clamp((m*t - j)), z) on a ≤ t
      let GnextFun : unitInterval × Z → M := fun q =>
        if q.1 ≤ a then Gj q
        else Lj (clampUnit ((m : ℝ) * (q.1 : ℝ) - (j : ℝ)), q.2)
      let S1 : Set (unitInterval × Z) := {q | q.1 ≤ a}
      let S2 : Set (unitInterval × Z) := {q | a ≤ q.1}
      have hS1_cl : IsClosed S1 := isClosed_le continuous_fst continuous_const
      have hS2_cl : IsClosed S2 := isClosed_le continuous_const continuous_fst
      have hS12 : S1 ∪ S2 = Set.univ := by
        ext q
        simp only [S1, S2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_total q.1 a
      have hGnext_cont : Continuous GnextFun := by
        rw [← continuousOn_univ, ← hS12]
        refine ContinuousOn.union_of_isClosed ?_ ?_ hS1_cl hS2_cl
        · refine Gj.continuous.continuousOn.congr fun q hq => ?_
          have hqa : q.1 ≤ a := hq
          simp only [GnextFun, hqa, ite_true]
        · have hLcont : Continuous (fun q : unitInterval × Z =>
              Lj (clampUnit ((m : ℝ) * (q.1 : ℝ) - (j : ℝ)), q.2)) :=
            Lj.continuous.comp
              ((continuous_clampUnit.comp
                ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
                  continuous_const)).prodMk continuous_snd)
          refine hLcont.continuousOn.congr fun q hq => ?_
          have hqa_ge : a ≤ q.1 := hq
          simp only [GnextFun]
          split_ifs with hle
          · have hqa : q.1 = a := le_antisymm hle hqa_ge
            have h0 : (m : ℝ) * (q.1 : ℝ) - (j : ℝ) = 0 := by
              rw [hqa, ha_val, mul_div_cancel₀ _ (ne_of_gt hm_real), sub_self]
            rw [h0, clampUnit_of_le_zero (le_refl 0), hLj0]
            change Gj q = Gj (a, q.2)
            cases q
            simp only at hqa ⊢
            rw [hqa]
          · rfl
      refine ⟨⟨GnextFun, hGnext_cont⟩, ?_, ?_, ?_⟩
      · intro z
        change GnextFun (0, z) = g z
        have h0a : (0 : unitInterval) ≤ a := a.2.1
        simp only [GnextFun, h0a, ite_true]
        exact hGj0 z
      · intro t z
        change p (GnextFun (t, z)) = H (min t b, z)
        simp only [GnextFun]
        split_ifs with hle
        · rw [hGjp t z, min_eq_left hle, min_eq_left (le_trans hle hab_le)]
        · rw [hLjp]
          change H (clampUnit (((j : ℝ) +
            (clampUnit ((m : ℝ) * (t : ℝ) - (j : ℝ)) : ℝ)) / (m : ℝ)), z) = H (min t b, z)
          congr 1
          refine Prod.ext ?_ rfl
          apply Subtype.ext
          have hat : (a : ℝ) ≤ (t : ℝ) := le_of_not_ge hle
          by_cases htb : t ≤ b
          · have htb' : (t : ℝ) ≤ (b : ℝ) := htb
            rw [min_eq_left htb]
            have hmt0 : 0 ≤ (m : ℝ) * (t : ℝ) - (j : ℝ) := by
              rw [ha_val, div_le_iff₀ hm_real] at hat
              linarith
            have hmt1 : (m : ℝ) * (t : ℝ) - (j : ℝ) ≤ 1 := by
              rw [hb_val, le_div_iff₀ hm_real, Nat.cast_add, Nat.cast_one] at htb'
              linarith
            change (clampUnit (((j : ℝ) + (clampUnit ((m : ℝ) * (t : ℝ) - (j : ℝ)) : ℝ)) /
                (m : ℝ)) : ℝ) = (t : ℝ)
            rw [clampUnit_of_mem hmt0 hmt1]
            have hsimp : ((j : ℝ) + ((m : ℝ) * (t : ℝ) - (j : ℝ))) / (m : ℝ) = (t : ℝ) := by
              field_simp [ne_of_gt hm_real]
              ring
            rw [hsimp, clampUnit_of_mem t.2.1 t.2.2]
          · have hbt : (b : ℝ) ≤ (t : ℝ) := le_of_not_ge htb
            rw [min_eq_right (le_of_not_ge htb)]
            have hmt1 : 1 ≤ (m : ℝ) * (t : ℝ) - (j : ℝ) := by
              rw [hb_val, div_le_iff₀ hm_real, Nat.cast_add, Nat.cast_one] at hbt
              linarith
            change (clampUnit (((j : ℝ) + (clampUnit ((m : ℝ) * (t : ℝ) - (j : ℝ)) : ℝ)) /
                (m : ℝ)) : ℝ) = (b : ℝ)
            rw [clampUnit_of_one_le hmt1]
            change (clampUnit (((j : ℝ) + 1) / (m : ℝ)) : ℝ) = (b : ℝ)
            rw [hb_val, Nat.cast_add, Nat.cast_one]
            exact clampUnit_of_mem
              (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) (le_of_lt hm_real))
              (by rw [div_le_one hm_real]; exact_mod_cast hjm)
      · intro t z
        change GnextFun (t, z) = GnextFun (min t b, z)
        by_cases htb : t ≤ b
        · rw [min_eq_left htb]
        · have hbt : b ≤ t := le_of_not_ge htb
          rw [min_eq_right hbt]
          have hnot_ta : ¬ (t ≤ a) := fun h => htb (le_trans h hab_le)
          simp only [GnextFun, hnot_ta, ite_false]
          have hmt1 : 1 ≤ (m : ℝ) * (t : ℝ) - (j : ℝ) := by
            have hbt' : (b : ℝ) ≤ (t : ℝ) := hbt
            rw [hb_val, div_le_iff₀ hm_real, Nat.cast_add, Nat.cast_one] at hbt'
            linarith
          rw [clampUnit_of_one_le hmt1]
          split_ifs with hba
          · exfalso
            have : (b : ℝ) ≤ (a : ℝ) := hba
            rw [hb_val, ha_val, Nat.cast_add, Nat.cast_one] at this
            have := (div_le_div_iff_of_pos_right hm_real).mp this
            linarith
          · have hmb1 : (m : ℝ) * (b : ℝ) - (j : ℝ) = 1 := by
              rw [hb_val, mul_div_cancel₀ _ (ne_of_gt hm_real), Nat.cast_add, Nat.cast_one]
              ring
            rw [hmb1, clampUnit_of_one_le (le_refl 1)]
  obtain ⟨Gm, hGm0, hGmp, _⟩ := hsub_lift m (le_refl m)
  refine ⟨Gm, hGm0, fun t z => ?_⟩
  have hcm : clampUnit ((m : ℝ) / (m : ℝ)) = 1 := by
    rw [div_self (ne_of_gt hm_real)]
    exact clampUnit_of_one_le (le_refl 1)
  rw [hGmp t z, hcm, min_eq_left (show t ≤ (1 : unitInterval) from t.2.2)]

/-! ### Part 3: Square Boundary Homeomorphism and Relative HLP on the Open Box -/

private def sqNorm (q : ℝ × ℝ) : ℝ := max |q.1| |q.2|

private lemma continuous_sqNorm : Continuous sqNorm :=
  (continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)

private lemma sqNorm_nonneg (q : ℝ × ℝ) : 0 ≤ sqNorm q :=
  le_trans (abs_nonneg q.1) (le_max_left _ _)

private lemma sqNorm_eq_zero {q : ℝ × ℝ} : sqNorm q = 0 ↔ q = (0, 0) := by
  constructor
  · intro h
    have h1 : |q.1| ≤ 0 := h ▸ le_max_left _ _
    have h2 : |q.2| ≤ 0 := h ▸ le_max_right _ _
    exact Prod.ext (abs_nonpos_iff.mp h1) (abs_nonpos_iff.mp h2)
  · rintro rfl
    simp [sqNorm]

private noncomputable def bdryFwd (q : ℝ × ℝ) : ℝ × ℝ :=
  if q.2 = -1 then (max (-1) (min 1 (3 * q.1)), max (-1) (3 * |q.1| - 2))
  else if q.2 = 1 then (q.1 / 3, 1)
  else if q.1 = 1 then ((2 - q.2) / 3, 1)
  else (-(2 - q.2) / 3, 1)

private noncomputable def bdryInv (q : ℝ × ℝ) : ℝ × ℝ :=
  if q.2 = 1 then (max (-1) (min 1 (3 * q.1)), min 1 (2 - 3 * |q.1|))
  else if q.2 = -1 then (q.1 / 3, -1)
  else if q.1 = 1 then ((q.2 + 2) / 3, -1)
  else (-(q.2 + 2) / 3, -1)

private def bdrySet : Set (ℝ × ℝ) := {q | sqNorm q = 1}

private lemma bdrySet_cases {q : ℝ × ℝ} (hq : q ∈ bdrySet) :
    (|q.1| ≤ 1 ∧ |q.2| ≤ 1) ∧ (q.2 = -1 ∨ q.2 = 1 ∨ q.1 = 1 ∨ q.1 = -1) := by
  have hnorm : max |q.1| |q.2| = 1 := hq
  have h1 : |q.1| ≤ 1 := hnorm ▸ le_max_left _ _
  have h2 : |q.2| ≤ 1 := hnorm ▸ le_max_right _ _
  refine ⟨⟨h1, h2⟩, ?_⟩
  rcases max_choice |q.1| |q.2| with hm | hm
  · have ha : |q.1| = 1 := hm.symm.trans hnorm
    rcases eq_or_eq_neg_of_abs_eq ha with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · have ha : |q.2| = 1 := hm.symm.trans hnorm
    rcases eq_or_eq_neg_of_abs_eq ha with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

private lemma bdryFwd_mem {q : ℝ × ℝ} (hq : q ∈ bdrySet) : bdryFwd q ∈ bdrySet := by
  obtain ⟨⟨h1, h2⟩, hcases⟩ := bdrySet_cases hq
  have hx1 : -1 ≤ q.1 ∧ q.1 ≤ 1 := abs_le.mp h1
  have hy1 : -1 ≤ q.2 ∧ q.2 ≤ 1 := abs_le.mp h2
  show max |(bdryFwd q).1| |(bdryFwd q).2| = 1
  simp only [bdryFwd]
  split_ifs with hb ht hr
  · by_cases hxa : |q.1| ≤ 1 / 3
    · have h3 : -1 ≤ 3 * q.1 ∧ 3 * q.1 ≤ 1 := by
        have := abs_le.mp hxa; constructor <;> linarith
      have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = 3 * q.1 := by
        rw [min_eq_right h3.2, max_eq_right h3.1]
      have hm2 : max (-1 : ℝ) (3 * |q.1| - 2) = -1 := max_eq_left (by linarith)
      rw [hm1, hm2]
      have : |3 * q.1| ≤ 1 := abs_le.mpr h3
      rw [show |(-1 : ℝ)| = 1 by norm_num, max_eq_right this]
    · push Not at hxa
      have hm2 : max (-1 : ℝ) (3 * |q.1| - 2) = 3 * |q.1| - 2 := max_eq_right (by linarith)
      have h2le : |3 * |q.1| - 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rcases le_or_gt 0 q.1 with hpos | hneg
      · have hq1 : 1 / 3 < q.1 := by rwa [abs_of_nonneg hpos] at hxa
        have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = 1 := by
          rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        rw [hm1, hm2, abs_one, max_eq_left h2le]
      · have hq1 : q.1 < -(1 / 3) := by
          have := abs_of_neg hneg; rw [this] at hxa; linarith
        have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = -1 := by
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hm1, hm2, show |(-1 : ℝ)| = 1 by norm_num, max_eq_left h2le]
  · rw [abs_one, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
  · rw [abs_one, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
  · rw [abs_one, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]

private lemma bdryInv_mem {q : ℝ × ℝ} (hq : q ∈ bdrySet) : bdryInv q ∈ bdrySet := by
  obtain ⟨⟨h1, h2⟩, hcases⟩ := bdrySet_cases hq
  have hx1 : -1 ≤ q.1 ∧ q.1 ≤ 1 := abs_le.mp h1
  have hy1 : -1 ≤ q.2 ∧ q.2 ≤ 1 := abs_le.mp h2
  show max |(bdryInv q).1| |(bdryInv q).2| = 1
  simp only [bdryInv]
  split_ifs with ht hb hr
  · by_cases hxa : |q.1| ≤ 1 / 3
    · have h3 : -1 ≤ 3 * q.1 ∧ 3 * q.1 ≤ 1 := by
        have := abs_le.mp hxa; constructor <;> linarith
      have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = 3 * q.1 := by
        rw [min_eq_right h3.2, max_eq_right h3.1]
      have hm2 : min (1 : ℝ) (2 - 3 * |q.1|) = 1 := min_eq_left (by linarith)
      rw [hm1, hm2, abs_one, max_eq_right (abs_le.mpr h3)]
    · push Not at hxa
      have hm2 : min (1 : ℝ) (2 - 3 * |q.1|) = 2 - 3 * |q.1| := min_eq_right (by linarith)
      have h2le : |2 - 3 * abs q.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rcases le_or_gt 0 q.1 with hpos | hneg
      · have hq1 : 1 / 3 < q.1 := by rwa [abs_of_nonneg hpos] at hxa
        have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = 1 := by
          rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        rw [hm1, hm2, abs_one, max_eq_left h2le]
      · have hq1 : q.1 < -(1 / 3) := by
          have := abs_of_neg hneg; rw [this] at hxa; linarith
        have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = -1 := by
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hm1, hm2, show |(-1 : ℝ)| = 1 by norm_num, max_eq_left h2le]
  · rw [show |(-1 : ℝ)| = 1 by norm_num, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
  · rw [show |(-1 : ℝ)| = 1 by norm_num, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
  · rw [show |(-1 : ℝ)| = 1 by norm_num, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]

private lemma bdryInv_bdryFwd {q : ℝ × ℝ} (hq : q ∈ bdrySet) : bdryInv (bdryFwd q) = q := by
  obtain ⟨⟨h1, h2⟩, hcases⟩ := bdrySet_cases hq
  have hx1 : -1 ≤ q.1 ∧ q.1 ≤ 1 := abs_le.mp h1
  have hy1 : -1 ≤ q.2 ∧ q.2 ≤ 1 := abs_le.mp h2
  rcases hcases with hb | ht | hr | hl
  · -- q.2 = -1
    have hbf : bdryFwd q = (max (-1) (min 1 (3 * q.1)), max (-1) (3 * |q.1| - 2)) := by
      simp [bdryFwd, hb]
    rw [hbf]
    by_cases hxa : |q.1| ≤ 1 / 3
    · have h3 : -1 ≤ 3 * q.1 ∧ 3 * q.1 ≤ 1 := by
        have := abs_le.mp hxa; constructor <;> linarith
      have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = 3 * q.1 := by
        rw [min_eq_right h3.2, max_eq_right h3.1]
      have hm2 : max (-1 : ℝ) (3 * |q.1| - 2) = -1 := max_eq_left (by linarith)
      rw [hm1, hm2]
      simp only [bdryInv, show (-1 : ℝ) ≠ 1 by norm_num, ite_false, ite_true]
      exact Prod.ext (by ring) hb.symm
    · push Not at hxa
      have hm2 : max (-1 : ℝ) (3 * |q.1| - 2) = 3 * |q.1| - 2 := max_eq_right (by linarith)
      rcases le_or_gt 0 q.1 with hpos | hneg
      · have hq1 : 1 / 3 < q.1 := by rwa [abs_of_nonneg hpos] at hxa
        have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = 1 := by
          rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        rw [hm1, hm2, abs_of_nonneg hpos]
        by_cases hq1e : q.1 = 1
        · rw [hq1e]
          simp only [bdryInv]
          norm_num
          exact Prod.ext hq1e.symm hb.symm
        · have hq1lt : q.1 < 1 := lt_of_le_of_ne hx1.2 hq1e
          have hlt1 : 3 * q.1 - 2 < 1 := by linarith
          have hgt : -1 < 3 * q.1 - 2 := by linarith
          simp only [bdryInv, ne_of_lt hlt1, ne_of_gt hgt, ite_false, ite_true]
          exact Prod.ext (by ring) hb.symm
      · have hq1 : q.1 < -(1 / 3) := by
          have := abs_of_neg hneg; rw [this] at hxa; linarith
        have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = -1 := by
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hm1, hm2, abs_of_neg hneg]
        by_cases hq1e : q.1 = -1
        · rw [hq1e]
          simp only [bdryInv]
          norm_num
          exact Prod.ext hq1e.symm hb.symm
        · have hq1gt : -1 < q.1 := lt_of_le_of_ne hx1.1 (Ne.symm hq1e)
          have hlt1 : 3 * -q.1 - 2 < 1 := by linarith
          have hgt : -1 < 3 * -q.1 - 2 := by linarith
          simp only [bdryInv, ne_of_lt hlt1, ne_of_gt hgt, show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
          exact Prod.ext (by ring) hb.symm
  · -- q.2 = 1
    have hbf : bdryFwd q = (q.1 / 3, 1) := by
      simp [bdryFwd, ht, show (1 : ℝ) ≠ -1 by norm_num]
    rw [hbf]
    simp only [bdryInv, ite_true]
    have h3 : 3 * (q.1 / 3) = q.1 := by ring
    have ha3 : 3 * |q.1 / 3| = |q.1| := by
      rw [abs_div, show |(3 : ℝ)| = 3 by norm_num]; ring
    rw [h3, ha3, min_eq_right hx1.2, max_eq_right hx1.1, min_eq_left (by linarith)]
    exact Prod.ext rfl ht.symm
  · -- q.1 = 1
    by_cases hb : q.2 = -1
    · have hq_eq : q = (1, -1) := Prod.ext hr hb
      rw [hq_eq]; simp [bdryFwd, bdryInv]; norm_num
    · by_cases ht : q.2 = 1
      · have hq_eq : q = (1, 1) := Prod.ext hr ht
        rw [hq_eq]; simp [bdryFwd, bdryInv]; norm_num
      · have hbf : bdryFwd q = ((2 - q.2) / 3, 1) := by simp [bdryFwd, hb, ht, hr]
        rw [hbf]
        simp only [bdryInv, ite_true]
        have hpos : 0 ≤ (2 - q.2) / 3 := by linarith
        rw [abs_of_nonneg hpos]
        have h3 : 3 * ((2 - q.2) / 3) = 2 - q.2 := by ring
        rw [h3, min_eq_left (by linarith), max_eq_right (by norm_num),
          show 2 - (2 - q.2) = q.2 by ring, min_eq_right hy1.2]
        exact Prod.ext hr.symm rfl
  · -- q.1 = -1
    by_cases hb : q.2 = -1
    · have hq_eq : q = (-1, -1) := Prod.ext hl hb
      rw [hq_eq]; simp [bdryFwd, bdryInv]; norm_num
    · by_cases ht : q.2 = 1
      · have hq_eq : q = (-1, 1) := Prod.ext hl ht
        rw [hq_eq]; simp [bdryFwd, bdryInv]; norm_num
      · have hbf : bdryFwd q = (-(2 - q.2) / 3, 1) := by
          simp [bdryFwd, hb, ht, hl, show (-1 : ℝ) ≠ 1 by norm_num]
        rw [hbf]
        simp only [bdryInv, ite_true]
        have hneg : -(2 - q.2) / 3 ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        have h3a : 3 * (-(2 - q.2) / 3) = -(2 - q.2) := by ring
        have h3b : 3 * -(-(2 - q.2) / 3) = 2 - q.2 := by ring
        rw [h3a, h3b, min_eq_right (by linarith), max_eq_left (by linarith),
          show 2 - (2 - q.2) = q.2 by ring, min_eq_right hy1.2]
        exact Prod.ext hl.symm rfl

private lemma bdryFwd_bdryInv {q : ℝ × ℝ} (hq : q ∈ bdrySet) : bdryFwd (bdryInv q) = q := by
  obtain ⟨⟨h1, h2⟩, hcases⟩ := bdrySet_cases hq
  have hx1 : -1 ≤ q.1 ∧ q.1 ≤ 1 := abs_le.mp h1
  have hy1 : -1 ≤ q.2 ∧ q.2 ≤ 1 := abs_le.mp h2
  rcases hcases with hb | ht | hr | hl
  · -- q.2 = -1
    have hbi : bdryInv q = (q.1 / 3, -1) := by
      simp [bdryInv, hb, show (-1 : ℝ) ≠ 1 by norm_num]
    rw [hbi]
    simp only [bdryFwd, ite_true]
    have h3 : 3 * (q.1 / 3) = q.1 := by ring
    have ha3 : 3 * |q.1 / 3| = |q.1| := by
      rw [abs_div, show |(3 : ℝ)| = 3 by norm_num]; ring
    rw [h3, ha3, min_eq_right hx1.2, max_eq_right hx1.1, max_eq_left (by linarith)]
    exact Prod.ext rfl hb.symm
  · -- q.2 = 1
    have hbi : bdryInv q = (max (-1) (min 1 (3 * q.1)), min 1 (2 - 3 * |q.1|)) := by
      simp [bdryInv, ht]
    rw [hbi]
    by_cases hxa : |q.1| ≤ 1 / 3
    · have h3 : -1 ≤ 3 * q.1 ∧ 3 * q.1 ≤ 1 := by
        have := abs_le.mp hxa; constructor <;> linarith
      have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = 3 * q.1 := by
        rw [min_eq_right h3.2, max_eq_right h3.1]
      have hm2 : min (1 : ℝ) (2 - 3 * |q.1|) = 1 := min_eq_left (by linarith)
      rw [hm1, hm2]
      simp only [bdryFwd, show (1 : ℝ) ≠ -1 by norm_num, ite_false, ite_true]
      exact Prod.ext (by ring) ht.symm
    · push Not at hxa
      have hm2 : min (1 : ℝ) (2 - 3 * |q.1|) = 2 - 3 * |q.1| := min_eq_right (by linarith)
      rcases le_or_gt 0 q.1 with hpos | hneg
      · have hq1 : 1 / 3 < q.1 := by rwa [abs_of_nonneg hpos] at hxa
        have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = 1 := by
          rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        rw [hm1, hm2, abs_of_nonneg hpos]
        by_cases hq1e : q.1 = 1
        · rw [hq1e]
          simp only [bdryFwd]
          norm_num
          exact Prod.ext hq1e.symm ht.symm
        · have hq1lt : q.1 < 1 := lt_of_le_of_ne hx1.2 hq1e
          have hgt : -1 < 2 - 3 * q.1 := by linarith
          have hlt : 2 - 3 * q.1 < 1 := by linarith
          simp only [bdryFwd, ne_of_gt hgt, ne_of_lt hlt, ite_false, ite_true]
          exact Prod.ext (by ring) ht.symm
      · have hq1 : q.1 < -(1 / 3) := by
          have := abs_of_neg hneg; rw [this] at hxa; linarith
        have hm1 : max (-1 : ℝ) (min 1 (3 * q.1)) = -1 := by
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hm1, hm2, abs_of_neg hneg]
        by_cases hq1e : q.1 = -1
        · rw [hq1e]
          simp only [bdryFwd]
          norm_num
          exact Prod.ext hq1e.symm ht.symm
        · have hq1gt : -1 < q.1 := lt_of_le_of_ne hx1.1 (Ne.symm hq1e)
          have hgt : -1 < 2 - 3 * -q.1 := by linarith
          have hlt : 2 - 3 * -q.1 < 1 := by linarith
          simp only [bdryFwd, ne_of_gt hgt, ne_of_lt hlt, show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
          exact Prod.ext (by ring) ht.symm
  · -- q.1 = 1
    by_cases ht : q.2 = 1
    · have hq_eq : q = (1, 1) := Prod.ext hr ht
      rw [hq_eq]; simp [bdryFwd, bdryInv]; norm_num
    · by_cases hb : q.2 = -1
      · have hq_eq : q = (1, -1) := Prod.ext hr hb
        rw [hq_eq]; simp [bdryFwd, bdryInv]; norm_num
      · have hbi : bdryInv q = ((q.2 + 2) / 3, -1) := by simp [bdryInv, ht, hb, hr]
        rw [hbi]
        simp only [bdryFwd, ite_true]
        have hpos : 0 ≤ (q.2 + 2) / 3 := by linarith
        rw [abs_of_nonneg hpos]
        have h3 : 3 * ((q.2 + 2) / 3) = q.2 + 2 := by ring
        rw [h3, min_eq_left (by linarith), max_eq_right (by norm_num),
          show q.2 + 2 - 2 = q.2 by ring, max_eq_right hy1.1]
        exact Prod.ext hr.symm rfl
  · -- q.1 = -1
    by_cases ht : q.2 = 1
    · have hq_eq : q = (-1, 1) := Prod.ext hl ht
      rw [hq_eq]; simp [bdryFwd, bdryInv]; norm_num
    · by_cases hb : q.2 = -1
      · have hq_eq : q = (-1, -1) := Prod.ext hl hb
        rw [hq_eq]; simp [bdryFwd, bdryInv]; norm_num
      · have hbi : bdryInv q = (-(q.2 + 2) / 3, -1) := by
          simp [bdryInv, ht, hb, hl, show (-1 : ℝ) ≠ 1 by norm_num]
        rw [hbi]
        simp only [bdryFwd, ite_true]
        have hneg : -(q.2 + 2) / 3 ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        have h3a : 3 * (-(q.2 + 2) / 3) = -(q.2 + 2) := by ring
        have h3b : 3 * -(-(q.2 + 2) / 3) = q.2 + 2 := by ring
        rw [h3a, h3b, min_eq_right (by linarith), max_eq_left (by linarith),
          show q.2 + 2 - 2 = q.2 by ring, max_eq_right hy1.1]
        exact Prod.ext hl.symm rfl

private lemma continuousOn_bdryFwd : ContinuousOn bdryFwd bdrySet := by
  let Eb : Set (ℝ × ℝ) := bdrySet ∩ {q | q.2 = -1}
  let Et : Set (ℝ × ℝ) := bdrySet ∩ {q | q.2 = 1}
  let Er : Set (ℝ × ℝ) := bdrySet ∩ {q | q.1 = 1}
  let El : Set (ℝ × ℝ) := bdrySet ∩ {q | q.1 = -1}
  have hclB : IsClosed bdrySet := isClosed_eq continuous_sqNorm continuous_const
  have hEb : IsClosed Eb := hclB.inter (isClosed_eq continuous_snd continuous_const)
  have hEt : IsClosed Et := hclB.inter (isClosed_eq continuous_snd continuous_const)
  have hEr : IsClosed Er := hclB.inter (isClosed_eq continuous_fst continuous_const)
  have hEl : IsClosed El := hclB.inter (isClosed_eq continuous_fst continuous_const)
  have hunion : bdrySet = (Eb ∪ Et) ∪ (Er ∪ El) := by
    ext q
    constructor
    · intro hq
      rcases (bdrySet_cases hq).2 with h | h | h | h
      · exact Or.inl (Or.inl ⟨hq, h⟩)
      · exact Or.inl (Or.inr ⟨hq, h⟩)
      · exact Or.inr (Or.inl ⟨hq, h⟩)
      · exact Or.inr (Or.inr ⟨hq, h⟩)
    · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | (⟨hq, _⟩ | ⟨hq, _⟩)) <;> exact hq
  rw [hunion]
  refine ContinuousOn.union_of_isClosed
    (ContinuousOn.union_of_isClosed ?_ ?_ hEb hEt)
    (ContinuousOn.union_of_isClosed ?_ ?_ hEr hEl)
    (hEb.union hEt) (hEr.union hEl)
  · have hc : Continuous (fun q : ℝ × ℝ =>
        (max (-1 : ℝ) (min 1 (3 * q.1)), max (-1 : ℝ) (3 * |q.1| - 2))) := by fun_prop
    refine hc.continuousOn.congr fun q hq => ?_
    have hy : q.2 = -1 := hq.2
    simp [bdryFwd, hy]
  · have hc : Continuous (fun q : ℝ × ℝ => (q.1 / 3, (1 : ℝ))) := by fun_prop
    refine hc.continuousOn.congr fun q hq => ?_
    have hy : q.2 = 1 := hq.2
    simp [bdryFwd, hy, show (1 : ℝ) ≠ -1 by norm_num]
  · have hc : Continuous (fun q : ℝ × ℝ => ((2 - q.2) / 3, (1 : ℝ))) := by fun_prop
    refine hc.continuousOn.congr fun q hq => ?_
    have hx : q.1 = 1 := hq.2
    simp only [bdryFwd, hx]
    split_ifs with hb ht
    · rw [hb]; norm_num
    · rw [ht]; norm_num
    · rfl
  · have hc : Continuous (fun q : ℝ × ℝ => (-(2 - q.2) / 3, (1 : ℝ))) := by fun_prop
    refine hc.continuousOn.congr fun q hq => ?_
    have hx : q.1 = -1 := hq.2
    simp only [bdryFwd, hx, show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
    split_ifs with hb ht
    · rw [hb]; norm_num
    · rw [ht]; norm_num
    · rfl

private lemma continuousOn_bdryInv : ContinuousOn bdryInv bdrySet := by
  let Eb : Set (ℝ × ℝ) := bdrySet ∩ {q | q.2 = -1}
  let Et : Set (ℝ × ℝ) := bdrySet ∩ {q | q.2 = 1}
  let Er : Set (ℝ × ℝ) := bdrySet ∩ {q | q.1 = 1}
  let El : Set (ℝ × ℝ) := bdrySet ∩ {q | q.1 = -1}
  have hclB : IsClosed bdrySet := isClosed_eq continuous_sqNorm continuous_const
  have hEb : IsClosed Eb := hclB.inter (isClosed_eq continuous_snd continuous_const)
  have hEt : IsClosed Et := hclB.inter (isClosed_eq continuous_snd continuous_const)
  have hEr : IsClosed Er := hclB.inter (isClosed_eq continuous_fst continuous_const)
  have hEl : IsClosed El := hclB.inter (isClosed_eq continuous_fst continuous_const)
  have hunion : bdrySet = (Eb ∪ Et) ∪ (Er ∪ El) := by
    ext q
    constructor
    · intro hq
      rcases (bdrySet_cases hq).2 with h | h | h | h
      · exact Or.inl (Or.inl ⟨hq, h⟩)
      · exact Or.inl (Or.inr ⟨hq, h⟩)
      · exact Or.inr (Or.inl ⟨hq, h⟩)
      · exact Or.inr (Or.inr ⟨hq, h⟩)
    · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | (⟨hq, _⟩ | ⟨hq, _⟩)) <;> exact hq
  rw [hunion]
  refine ContinuousOn.union_of_isClosed
    (ContinuousOn.union_of_isClosed ?_ ?_ hEb hEt)
    (ContinuousOn.union_of_isClosed ?_ ?_ hEr hEl)
    (hEb.union hEt) (hEr.union hEl)
  · have hc : Continuous (fun q : ℝ × ℝ => (q.1 / 3, (-1 : ℝ))) := by fun_prop
    refine hc.continuousOn.congr fun q hq => ?_
    have hy : q.2 = -1 := hq.2
    simp [bdryInv, hy, show (-1 : ℝ) ≠ 1 by norm_num]
  · have hc : Continuous (fun q : ℝ × ℝ =>
        (max (-1 : ℝ) (min 1 (3 * q.1)), min (1 : ℝ) (2 - 3 * |q.1|))) := by fun_prop
    refine hc.continuousOn.congr fun q hq => ?_
    have hy : q.2 = 1 := hq.2
    simp [bdryInv, hy]
  · have hc : Continuous (fun q : ℝ × ℝ => ((q.2 + 2) / 3, (-1 : ℝ))) := by fun_prop
    refine hc.continuousOn.congr fun q hq => ?_
    have hx : q.1 = 1 := hq.2
    simp only [bdryInv, hx]
    split_ifs with ht hb
    · rw [ht]; norm_num
    · rw [hb]; norm_num
    · rfl
  · have hc : Continuous (fun q : ℝ × ℝ => (-(q.2 + 2) / 3, (-1 : ℝ))) := by fun_prop
    refine hc.continuousOn.congr fun q hq => ?_
    have hx : q.1 = -1 := hq.2
    simp only [bdryInv, hx, show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
    split_ifs with ht hb
    · rw [ht]; norm_num
    · rw [hb]; norm_num
    · rfl

private noncomputable def radExt (b : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let r := sqNorm q
  if r = 0 then (0, 0) else (r * (b (q.1 / r, q.2 / r)).1, r * (b (q.1 / r, q.2 / r)).2)

private lemma sqNorm_div_self {q : ℝ × ℝ} (hr : sqNorm q ≠ 0) :
    (q.1 / sqNorm q, q.2 / sqNorm q) ∈ bdrySet := by
  have hpos : 0 < sqNorm q := lt_of_le_of_ne (sqNorm_nonneg q) (Ne.symm hr)
  show max |q.1 / sqNorm q| |q.2 / sqNorm q| = 1
  rw [abs_div, abs_div, abs_of_pos hpos]
  apply le_antisymm
  · exact max_le ((div_le_one hpos).mpr (le_max_left _ _))
      ((div_le_one hpos).mpr (le_max_right _ _))
  · rcases max_choice |q.1| |q.2| with hm | hm
    · have h1 : |q.1| / sqNorm q = 1 := by
        show |q.1| / max |q.1| |q.2| = 1
        rw [hm, div_self (hm ▸ hr)]
      exact h1 ▸ le_max_left _ _
    · have h2 : |q.2| / sqNorm q = 1 := by
        show |q.2| / max |q.1| |q.2| = 1
        rw [hm, div_self (hm ▸ hr)]
      exact h2 ▸ le_max_right _ _

private lemma sqNorm_radExt {b : ℝ × ℝ → ℝ × ℝ} (hb : ∀ q ∈ bdrySet, b q ∈ bdrySet) (q : ℝ × ℝ) :
    sqNorm (radExt b q) = sqNorm q := by
  simp only [radExt]
  split_ifs with hr
  · rw [hr]; simp [sqNorm]
  · have hpos : 0 < sqNorm q := lt_of_le_of_ne (sqNorm_nonneg q) (Ne.symm hr)
    have hmem : b (q.1 / sqNorm q, q.2 / sqNorm q) ∈ bdrySet := hb _ (sqNorm_div_self hr)
    show max |sqNorm q * (b (q.1 / sqNorm q, q.2 / sqNorm q)).1|
        |sqNorm q * (b (q.1 / sqNorm q, q.2 / sqNorm q)).2| = sqNorm q
    rw [abs_mul, abs_mul, abs_of_pos hpos, ← mul_max_of_nonneg _ _ (le_of_lt hpos)]
    change sqNorm q * sqNorm (b (q.1 / sqNorm q, q.2 / sqNorm q)) = sqNorm q
    rw [hmem, mul_one]

private lemma continuous_radExt {b : ℝ × ℝ → ℝ × ℝ}
    (hb_cont : ContinuousOn b bdrySet) (hb_mem : ∀ q ∈ bdrySet, b q ∈ bdrySet) :
    Continuous (radExt b) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  by_cases h0 : sqNorm q₀ = 0
  · have hq0 : q₀ = (0, 0) := sqNorm_eq_zero.mp h0
    subst hq0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun q hq => ?_⟩
    have hnorm : sqNorm q < ε := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hq
      simpa [sqNorm] using hq
    have hrad0 : radExt b (0, 0) = (0, 0) := by simp [radExt, sqNorm]
    rw [hrad0, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    change sqNorm (radExt b q) < ε
    rwa [sqNorm_radExt hb_mem]
  · have hopen : IsOpen {q : ℝ × ℝ | sqNorm q ≠ 0} :=
      isOpen_ne.preimage continuous_sqNorm
    let g : ℝ × ℝ → ℝ × ℝ := fun q =>
      (sqNorm q * (b (q.1 / sqNorm q, q.2 / sqNorm q)).1,
        sqNorm q * (b (q.1 / sqNorm q, q.2 / sqNorm q)).2)
    have hcongr : radExt b =ᶠ[nhds q₀] g := by
      filter_upwards [hopen.mem_nhds h0] with q hq
      simp [radExt, g, hq]
    refine ContinuousAt.congr ?_ hcongr.symm
    have hdiv : ContinuousAt (fun q : ℝ × ℝ => (q.1 / sqNorm q, q.2 / sqNorm q)) q₀ :=
      (continuousAt_fst.div continuous_sqNorm.continuousAt h0).prodMk
        (continuousAt_snd.div continuous_sqNorm.continuousAt h0)
    have hcomp : ContinuousAt (fun q : ℝ × ℝ => b (q.1 / sqNorm q, q.2 / sqNorm q)) q₀ := by
      have hmem : (q₀.1 / sqNorm q₀, q₀.2 / sqNorm q₀) ∈ bdrySet := sqNorm_div_self h0
      have hcw : ContinuousWithinAt b bdrySet (q₀.1 / sqNorm q₀, q₀.2 / sqNorm q₀) :=
        hb_cont _ hmem
      have htend : Filter.Tendsto (fun q : ℝ × ℝ => (q.1 / sqNorm q, q.2 / sqNorm q))
          (nhds q₀) (nhdsWithin (q₀.1 / sqNorm q₀, q₀.2 / sqNorm q₀) bdrySet) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv.tendsto (by
          filter_upwards [hopen.mem_nhds h0] with q hq
          exact sqNorm_div_self hq)
      exact hcw.tendsto.comp htend
    exact (continuous_sqNorm.continuousAt.mul (continuousAt_fst.comp hcomp)).prodMk
      (continuous_sqNorm.continuousAt.mul (continuousAt_snd.comp hcomp))

private lemma radExt_comp_eq {b₁ b₂ : ℝ × ℝ → ℝ × ℝ}
    (hb₂ : ∀ q ∈ bdrySet, b₂ q ∈ bdrySet)
    (hinv : ∀ q ∈ bdrySet, b₁ (b₂ q) = q) (q : ℝ × ℝ) :
    radExt b₁ (radExt b₂ q) = q := by
  by_cases hr : sqNorm q = 0
  · have hq0 : q = (0, 0) := sqNorm_eq_zero.mp hr
    subst hq0
    simp [radExt, sqNorm]
  · have hr2 : sqNorm (radExt b₂ q) = sqNorm q := sqNorm_radExt hb₂ q
    have hstep : radExt b₂ q =
        (sqNorm q * (b₂ (q.1 / sqNorm q, q.2 / sqNorm q)).1,
          sqNorm q * (b₂ (q.1 / sqNorm q, q.2 / sqNorm q)).2) := by
      simp [radExt, hr]
    rw [radExt, hr2, if_neg hr, hstep]
    have hdiv :
        (sqNorm q * (b₂ (q.1 / sqNorm q, q.2 / sqNorm q)).1 / sqNorm q,
          sqNorm q * (b₂ (q.1 / sqNorm q, q.2 / sqNorm q)).2 / sqNorm q) =
          b₂ (q.1 / sqNorm q, q.2 / sqNorm q) := by
      apply Prod.ext <;> exact mul_div_cancel_left₀ _ hr
    rw [hdiv, hinv _ (sqNorm_div_self hr)]
    exact Prod.ext (mul_div_cancel₀ _ hr) (mul_div_cancel₀ _ hr)

private def toQ (p : unitInterval × unitInterval) : ℝ × ℝ :=
  (2 * (p.1 : ℝ) - 1, 2 * (p.2 : ℝ) - 1)

private noncomputable def fromQ (q : ℝ × ℝ) : unitInterval × unitInterval :=
  (clampUnit ((q.1 + 1) / 2), clampUnit ((q.2 + 1) / 2))

private lemma sqNorm_toQ_le (p : unitInterval × unitInterval) : sqNorm (toQ p) ≤ 1 := by
  show max |2 * (p.1 : ℝ) - 1| |2 * (p.2 : ℝ) - 1| ≤ 1
  exact max_le (abs_le.mpr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩)
    (abs_le.mpr ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)

private lemma fromQ_toQ (p : unitInterval × unitInterval) : fromQ (toQ p) = p := by
  apply Prod.ext <;> apply Subtype.ext
  · change (clampUnit ((2 * (p.1 : ℝ) - 1 + 1) / 2) : ℝ) = (p.1 : ℝ)
    rw [show (2 * (p.1 : ℝ) - 1 + 1) / 2 = (p.1 : ℝ) by ring, clampUnit_of_mem p.1.2.1 p.1.2.2]
  · change (clampUnit ((2 * (p.2 : ℝ) - 1 + 1) / 2) : ℝ) = (p.2 : ℝ)
    rw [show (2 * (p.2 : ℝ) - 1 + 1) / 2 = (p.2 : ℝ) by ring, clampUnit_of_mem p.2.2.1 p.2.2.2]

private lemma toQ_fromQ {q : ℝ × ℝ} (hq : sqNorm q ≤ 1) : toQ (fromQ q) = q := by
  have h1 : -1 ≤ q.1 ∧ q.1 ≤ 1 := abs_le.mp (le_trans (le_max_left _ _) hq)
  have h2 : -1 ≤ q.2 ∧ q.2 ≤ 1 := abs_le.mp (le_trans (le_max_right _ _) hq)
  apply Prod.ext
  · change 2 * (clampUnit ((q.1 + 1) / 2) : ℝ) - 1 = q.1
    rw [clampUnit_of_mem (by linarith) (by linarith)]; ring
  · change 2 * (clampUnit ((q.2 + 1) / 2) : ℝ) - 1 = q.2
    rw [clampUnit_of_mem (by linarith) (by linarith)]; ring

private noncomputable def sqHomeo :
    (unitInterval × unitInterval) ≃ₜ (unitInterval × unitInterval) where
  toFun p := fromQ (radExt bdryFwd (toQ p))
  invFun p := fromQ (radExt bdryInv (toQ p))
  left_inv p := by
    dsimp only
    have hle : sqNorm (radExt bdryFwd (toQ p)) ≤ 1 := by
      rw [sqNorm_radExt (fun _ h => bdryFwd_mem h)]
      exact sqNorm_toQ_le p
    rw [toQ_fromQ hle, radExt_comp_eq (fun _ h => bdryFwd_mem h) (fun _ h => bdryInv_bdryFwd h),
      fromQ_toQ]
  right_inv p := by
    dsimp only
    have hle : sqNorm (radExt bdryInv (toQ p)) ≤ 1 := by
      rw [sqNorm_radExt (fun _ h => bdryInv_mem h)]
      exact sqNorm_toQ_le p
    rw [toQ_fromQ hle, radExt_comp_eq (fun _ h => bdryInv_mem h) (fun _ h => bdryFwd_bdryInv h),
      fromQ_toQ]
  continuous_toFun :=
    ((continuous_clampUnit.comp ((continuous_fst.add continuous_const).div_const 2)).prodMk
      (continuous_clampUnit.comp ((continuous_snd.add continuous_const).div_const 2))).comp
      ((continuous_radExt continuousOn_bdryFwd (fun _ h => bdryFwd_mem h)).comp
        (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
            continuous_const).prodMk
          ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
            continuous_const)))
  continuous_invFun :=
    ((continuous_clampUnit.comp ((continuous_fst.add continuous_const).div_const 2)).prodMk
      (continuous_clampUnit.comp ((continuous_snd.add continuous_const).div_const 2))).comp
      ((continuous_radExt continuousOn_bdryInv (fun _ h => bdryInv_mem h)).comp
        (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
            continuous_const).prodMk
          ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
            continuous_const)))

private lemma sqHomeo_bottom (u : unitInterval) :
    ((u : ℝ) ≤ 1 / 3 → (sqHomeo (u, 0)).1 = 0) ∧
    (1 / 3 ≤ (u : ℝ) → (u : ℝ) ≤ 2 / 3 →
      (sqHomeo (u, 0)).1 = clampUnit (3 * (u : ℝ) - 1) ∧ (sqHomeo (u, 0)).2 = 0) ∧
    (2 / 3 ≤ (u : ℝ) → (sqHomeo (u, 0)).1 = 1) := by
  have hnorm : sqNorm (toQ (u, 0)) = 1 := by
    show max |2 * (u : ℝ) - 1| |2 * (0 : ℝ) - 1| = 1
    rw [show |2 * (0 : ℝ) - 1| = 1 by norm_num,
      max_eq_right (abs_le.mpr ⟨by linarith [u.2.1], by linarith [u.2.2]⟩)]
  have hrad : radExt bdryFwd (toQ (u, 0)) = bdryFwd (2 * (u : ℝ) - 1, -1) := by
    rw [radExt, hnorm, if_neg one_ne_zero]
    simp [toQ]
  have hval : sqHomeo (u, 0) =
      fromQ (max (-1) (min 1 (3 * (2 * (u : ℝ) - 1))),
        max (-1) (3 * |2 * (u : ℝ) - 1| - 2)) := by
    change fromQ (radExt bdryFwd (toQ (u, 0))) = _
    rw [hrad]
    simp [bdryFwd]
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    rw [hval]
    apply Subtype.ext
    change (clampUnit ((max (-1) (min 1 (3 * (2 * (u : ℝ) - 1))) + 1) / 2) : ℝ) = 0
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    norm_num [clampUnit]
  · intro hu1 hu2
    rw [hval]
    have ha : |2 * (u : ℝ) - 1| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hm1 : max (-1 : ℝ) (min 1 (3 * (2 * (u : ℝ) - 1))) = 6 * (u : ℝ) - 3 := by
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    have hm2 : max (-1 : ℝ) (3 * |2 * (u : ℝ) - 1| - 2) = -1 := max_eq_left (by linarith)
    rw [hm1, hm2]
    constructor
    · apply Subtype.ext
      change (clampUnit ((6 * (u : ℝ) - 3 + 1) / 2) : ℝ) = (clampUnit (3 * (u : ℝ) - 1) : ℝ)
      congr 2; ring
    · apply Subtype.ext
      change (clampUnit ((-1 + 1) / 2) : ℝ) = 0
      norm_num [clampUnit]
  · intro hu
    rw [hval]
    apply Subtype.ext
    change (clampUnit ((max (-1) (min 1 (3 * (2 * (u : ℝ) - 1))) + 1) / 2) : ℝ) = 1
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    norm_num [clampUnit]

private lemma sqHomeo_symm_corners :
    sqHomeo.symm (0, 1) = (0, 0) ∧ sqHomeo.symm (1, 1) = (1, 0) := by
  constructor
  · change fromQ (radExt bdryInv (toQ (0, 1))) = (0, 0)
    have hto : toQ (0, 1) = (-1, 1) := by simp [toQ]; norm_num
    rw [hto]
    have hnorm : sqNorm (-1, 1) = 1 := by simp [sqNorm]
    rw [radExt, hnorm, if_neg one_ne_zero]
    apply Prod.ext <;> apply Subtype.ext <;> norm_num [bdryInv, fromQ, clampUnit]
  · change fromQ (radExt bdryInv (toQ (1, 1))) = (1, 0)
    have hto : toQ (1, 1) = (1, 1) := by simp [toQ]; norm_num
    rw [hto]
    have hnorm : sqNorm (1, 1) = 1 := by simp [sqNorm]
    rw [radExt, hnorm, if_neg one_ne_zero]
    apply Prod.ext <;> apply Subtype.ext <;> norm_num [bdryInv, fromQ, clampUnit]

private lemma hlp_rel_box {M N Z : Type}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z]
    {p : M → N}
    (hp_triv : ∀ x : N, ∃ (U : Set N) (_ : IsOpen U) (_ : x ∈ U)
      (φ : (p ⁻¹' U) ≃ₜ (U × (p ⁻¹' ({x} : Set N)))),
      ∀ e : p ⁻¹' U, (φ e).1.1 = p e.1)
    (J : C(unitInterval × unitInterval × Z, N))
    (b : C(unitInterval × Z, M))
    (hb : ∀ t z, p (b (t, z)) = J (0, t, z))
    (hJ0 : ∀ s z, J (s, 0, z) = J (0, 0, z))
    (hJ1 : ∀ s z, J (s, 1, z) = J (0, 1, z)) :
    ∃ F : C(unitInterval × Z, M),
      (∀ z, F (0, z) = b (0, z)) ∧
      (∀ z, F (1, z) = b (1, z)) ∧
      (∀ t z, p (F (t, z)) = J (1, t, z)) := by
  let J' : C(unitInterval × (unitInterval × Z), N) :=
    ⟨fun q => J ((sqHomeo (q.2.1, q.1)).2, (sqHomeo (q.2.1, q.1)).1, q.2.2),
      J.continuous.comp
        ((continuous_snd.comp (sqHomeo.continuous.comp
          ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).prodMk
        ((continuous_fst.comp (sqHomeo.continuous.comp
          ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).prodMk
          (continuous_snd.comp continuous_snd)))⟩
  let gbox : C(unitInterval × Z, M) :=
    ⟨fun q => b (clampUnit (3 * (q.1 : ℝ) - 1), q.2),
      b.continuous.comp
        ((continuous_clampUnit.comp
          ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
            continuous_const)).prodMk continuous_snd)⟩
  have hgbox : ∀ q : unitInterval × Z, p (gbox q) = J' (0, q) := by
    intro ⟨u, z⟩
    change p (b (clampUnit (3 * (u : ℝ) - 1), z)) =
      J ((sqHomeo (u, 0)).2, (sqHomeo (u, 0)).1, z)
    rw [hb]
    obtain ⟨hb1, hb2, hb3⟩ := sqHomeo_bottom u
    by_cases h1 : (u : ℝ) ≤ 1 / 3
    · rw [hb1 h1, hJ0, clampUnit_of_le_zero (by linarith)]
    · by_cases h2 : (u : ℝ) ≤ 2 / 3
      · obtain ⟨hc1, hc2⟩ := hb2 (le_of_not_ge h1) h2
        rw [hc1, hc2]
      · rw [hb3 (le_of_not_ge h2), hJ1, clampUnit_of_one_le (by linarith)]
  obtain ⟨G', hG'0, hG'p⟩ := hlp_compact hp_triv J' gbox hgbox
  let F : C(unitInterval × Z, M) :=
    ⟨fun q => G' ((sqHomeo.symm (q.1, 1)).2, (sqHomeo.symm (q.1, 1)).1, q.2),
      G'.continuous.comp
        ((continuous_snd.comp (sqHomeo.symm.continuous.comp
          (continuous_fst.prodMk continuous_const))).prodMk
        ((continuous_fst.comp (sqHomeo.symm.continuous.comp
          (continuous_fst.prodMk continuous_const))).prodMk continuous_snd))⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z
    change G' ((sqHomeo.symm (0, 1)).2, (sqHomeo.symm (0, 1)).1, z) = b (0, z)
    rw [sqHomeo_symm_corners.1, hG'0]
    change b (clampUnit (3 * (0 : ℝ) - 1), z) = b (0, z)
    rw [clampUnit_of_le_zero (by norm_num)]
  · intro z
    change G' ((sqHomeo.symm (1, 1)).2, (sqHomeo.symm (1, 1)).1, z) = b (1, z)
    rw [sqHomeo_symm_corners.2, hG'0]
    change b (clampUnit (3 * (1 : ℝ) - 1), z) = b (1, z)
    rw [clampUnit_of_one_le (by norm_num)]
  · intro t z
    change p (G' ((sqHomeo.symm (t, 1)).2, (sqHomeo.symm (t, 1)).1, z)) = J (1, t, z)
    rw [hG'p]
    change J ((sqHomeo ((sqHomeo.symm (t, 1)).1, (sqHomeo.symm (t, 1)).2)).2,
      (sqHomeo ((sqHomeo.symm (t, 1)).1, (sqHomeo.symm (t, 1)).2)).1, z) = J (1, t, z)
    rw [Prod.mk.eta, sqHomeo.apply_symm_apply]

/-! ### Part 4: Dold's Fiberwise Homotopy Equivalence Lemma -/

private lemma fiberwise_right_inv {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N] [CompactSpace M] [T2Space M]
    {p₀ p₁ : M → N} (hp₁_cont : Continuous p₁)
    (hp₀_triv : ∀ x : N, ∃ (U : Set N) (_ : IsOpen U) (_ : x ∈ U)
      (φ : (p₀ ⁻¹' U) ≃ₜ (U × (p₀ ⁻¹' ({x} : Set N)))),
      ∀ e : p₀ ⁻¹' U, (φ e).1.1 = p₀ e.1)
    (hp₁_triv : ∀ x : N, ∃ (U : Set N) (_ : IsOpen U) (_ : x ∈ U)
      (φ : (p₁ ⁻¹' U) ≃ₜ (U × (p₁ ⁻¹' ({x} : Set N)))),
      ∀ e : p₁ ⁻¹' U, (φ e).1.1 = p₁ e.1)
    (A : C(M, M)) (hA : ∀ m, p₁ (A m) = p₀ m)
    (g : C(M, M)) (K : ContinuousMap.Homotopy (A.comp g) (ContinuousMap.id M)) :
    ∃ (B : C(M, M)) (_ : ∀ m, p₀ (B m) = p₁ m)
      (_ : ContinuousMap.Homotopy g B)
      (F : C(unitInterval × M, M)),
      (∀ m, F (0, m) = A (B m)) ∧
      (∀ m, F (1, m) = m) ∧
      (∀ t m, p₁ (F (t, m)) = p₁ m) := by
  let pK : C(unitInterval × M, N) := ⟨fun q => p₁ (K q), hp₁_cont.comp K.continuous⟩
  have hgpK : ∀ m, p₀ (g m) = pK (0, m) := fun m => by
    change p₀ (g m) = p₁ (K (0, m))
    rw [K.apply_zero, ← hA]
    rfl
  obtain ⟨Kt, hKt0, hKtp⟩ := hlp_compact hp₀_triv pK g hgpK
  let B : C(M, M) := ⟨fun m => Kt (1, m), Kt.continuous.comp (Continuous.prodMk_right 1)⟩
  have hB : ∀ m, p₀ (B m) = p₁ m := fun m => by
    change p₀ (Kt (1, m)) = p₁ m
    rw [hKtp]
    change p₁ (K (1, m)) = p₁ m
    rw [K.apply_one]
    rfl
  let H_gB : ContinuousMap.Homotopy g B :=
    ⟨Kt, fun m => hKt0 m, fun _ => rfl⟩
  -- Concatenate A ∘ Kt(1 - 2t, ·) and K(2t - 1, ·)
  let LFun : unitInterval × M → M := fun q =>
    if (q.1 : ℝ) ≤ 1 / 2 then A (Kt (clampUnit (1 - 2 * (q.1 : ℝ)), q.2))
    else K (clampUnit (2 * (q.1 : ℝ) - 1), q.2)
  let S1 : Set (unitInterval × M) := {q | (q.1 : ℝ) ≤ 1 / 2}
  let S2 : Set (unitInterval × M) := {q | 1 / 2 ≤ (q.1 : ℝ)}
  have hS1_cl : IsClosed S1 :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hS2_cl : IsClosed S2 :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  have hS12 : S1 ∪ S2 = Set.univ := by
    ext q; simp only [S1, S2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total (q.1 : ℝ) (1 / 2)
  have hL_cont : Continuous LFun := by
    rw [← continuousOn_univ, ← hS12]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS1_cl hS2_cl
    · have hc1 : Continuous (fun q : unitInterval × M =>
          A (Kt (clampUnit (1 - 2 * (q.1 : ℝ)), q.2))) :=
        A.continuous.comp (Kt.continuous.comp
          ((continuous_clampUnit.comp (continuous_const.sub
            (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).prodMk
            continuous_snd))
      refine hc1.continuousOn.congr fun q hq => ?_
      have hq1 : (q.1 : ℝ) ≤ 1 / 2 := hq
      simp only [LFun, hq1, ite_true]
    · have hc2 : Continuous (fun q : unitInterval × M =>
          K (clampUnit (2 * (q.1 : ℝ) - 1), q.2)) :=
        K.continuous.comp
          ((continuous_clampUnit.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
              continuous_const)).prodMk continuous_snd)
      refine hc2.continuousOn.congr fun q hq => ?_
      simp only [LFun]
      split_ifs with hle
      · have hhalf : (q.1 : ℝ) = 1 / 2 := le_antisymm hle hq
        rw [hhalf]
        have h0a : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
        have h0b : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
        rw [h0a, h0b, clampUnit_of_le_zero (le_refl 0), hKt0, K.apply_zero]
        rfl
      · rfl
  let L : C(unitInterval × M, M) := ⟨LFun, hL_cont⟩
  let J : C(unitInterval × unitInterval × M, N) :=
    ⟨fun q => p₁ (K (clampUnit (1 - (1 - (q.1 : ℝ)) * (1 - |2 * (q.2.1 : ℝ) - 1|)), q.2.2)),
      hp₁_cont.comp (K.continuous.comp
        ((continuous_clampUnit.comp
          (continuous_const.sub
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_const.sub
                (continuous_abs.comp
                  ((continuous_const.mul
                    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).sub
                    continuous_const)))))).prodMk
          (continuous_snd.comp continuous_snd)))⟩
  have hLp : ∀ t m, p₁ (L (t, m)) = J (0, t, m) := by
    intro t m
    change p₁ (LFun (t, m)) =
      p₁ (K (clampUnit (1 - (1 - (0 : ℝ)) * (1 - |2 * (t : ℝ) - 1|)), m))
    have hsimp : 1 - (1 - (0 : ℝ)) * (1 - |2 * (t : ℝ) - 1|) = |2 * (t : ℝ) - 1| := by ring
    rw [hsimp]
    simp only [LFun]
    split_ifs with hle
    · rw [hA, hKtp]
      change p₁ (K (clampUnit (1 - 2 * (t : ℝ)), m)) = p₁ (K (clampUnit |2 * (t : ℝ) - 1|, m))
      have habs : |2 * (t : ℝ) - 1| = 1 - 2 * (t : ℝ) := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
    · have habs : |2 * (t : ℝ) - 1| = 2 * (t : ℝ) - 1 := abs_of_nonneg (by linarith)
      rw [habs]
  have hJ0 : ∀ s m, J (s, 0, m) = J (0, 0, m) := fun s m => by
    change p₁ (K (clampUnit (1 - (1 - (s : ℝ)) * (1 - |2 * (0 : ℝ) - 1|)), m)) =
      p₁ (K (clampUnit (1 - (1 - (0 : ℝ)) * (1 - |2 * (0 : ℝ) - 1|)), m))
    norm_num
  have hJ1 : ∀ s m, J (s, 1, m) = J (0, 1, m) := fun s m => by
    change p₁ (K (clampUnit (1 - (1 - (s : ℝ)) * (1 - |2 * (1 : ℝ) - 1|)), m)) =
      p₁ (K (clampUnit (1 - (1 - (0 : ℝ)) * (1 - |2 * (1 : ℝ) - 1|)), m))
    norm_num
  obtain ⟨F, hF0, hF1, hFp⟩ := hlp_rel_box hp₁_triv J L hLp hJ0 hJ1
  refine ⟨B, hB, H_gB, F, ?_, ?_, ?_⟩
  · intro m
    rw [hF0 m]
    change LFun (0, m) = A (B m)
    simp only [LFun, show ((0 : unitInterval) : ℝ) ≤ 1 / 2 by norm_num, ite_true]
    change A (Kt (clampUnit (1 - 2 * (0 : ℝ)), m)) = A (B m)
    have : (1 : ℝ) - 2 * 0 = 1 := by norm_num
    rw [this, clampUnit_of_one_le (le_refl 1)]
    rfl
  · intro m
    rw [hF1 m]
    change LFun (1, m) = m
    simp only [LFun, show ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) by norm_num, ite_false]
    change K (clampUnit (2 * (1 : ℝ) - 1), m) = m
    have : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [this, clampUnit_of_one_le (le_refl 1), K.apply_one]
    rfl
  · intro t m
    rw [hFp t m]
    change p₁ (K (clampUnit (1 - (1 - (1 : ℝ)) * (1 - |2 * (t : ℝ) - 1|)), m)) = p₁ m
    have : 1 - (1 - (1 : ℝ)) * (1 - |2 * (t : ℝ) - 1|) = 1 := by ring
    rw [this, clampUnit_of_one_le (le_refl 1), K.apply_one]
    rfl

/-! ### Part 5: Local Path-Connectedness of Manifolds and Main Theorem -/

private lemma exists_open_pathConnected_nhds {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {U : Set N} (hU : IsOpen U) (y₀ : U) :
    ∃ W : Set U, IsOpen W ∧ y₀ ∈ W ∧ ∀ y ∈ W, Joined y₀ y := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) y₀.1
  have hy_src : y₀.1 ∈ e.source := mem_chart_source _ y₀.1
  have hy_tgt : e y₀.1 ∈ e.target := e.map_source hy_src
  have hopen_pre : IsOpen (e.target ∩ e.symm ⁻¹' (U ∩ e.source)) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (hU.inter e.open_source)
  have hmem_pre : e y₀.1 ∈ e.target ∩ e.symm ⁻¹' (U ∩ e.source) := by
    refine ⟨hy_tgt, ?_⟩
    show e.symm (e y₀.1) ∈ U ∩ e.source
    rw [e.left_inv hy_src]
    exact ⟨y₀.2, hy_src⟩
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen_pre (e y₀.1) hmem_pre
  let V : Set N := e.source ∩ e ⁻¹' Metric.ball (e y₀.1) ε
  have hVopen : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  let W : Set U := Subtype.val ⁻¹' V
  refine ⟨W, hVopen.preimage continuous_subtype_val,
    ⟨hy_src, Metric.mem_ball_self hεpos⟩, ?_⟩
  intro y hy
  have hconv : IsPathConnected (Metric.ball (e y₀.1) ε) :=
    (convex_ball (e y₀.1) ε).isPathConnected (Metric.nonempty_ball.mpr hεpos)
  obtain ⟨γ, hγ⟩ := hconv.joinedIn (e y₀.1) (Metric.mem_ball_self hεpos) (e y.1) hy.2
  refine ⟨⟨⟨fun t => ⟨e.symm (γ t), ((hball (hγ t)).2).1⟩,
    Continuous.subtype_mk
      (e.continuousOn_symm.comp_continuous γ.continuous fun t => (hball (hγ t)).1) _⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    change e.symm (γ 0) = y₀.1
    rw [γ.source, e.left_inv hy_src]
  · apply Subtype.ext
    change e.symm (γ 1) = y.1
    rw [γ.target, e.left_inv hy.1]

private def fiberRestrict {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {f₀ f₁ : M → N} (Φ : C(M, M)) (hΦ : ∀ m, f₁ (Φ m) = f₀ m) (x : N) :
    C(f₀ ⁻¹' ({x} : Set N), f₁ ⁻¹' ({x} : Set N)) where
  toFun p := ⟨Φ p.1, by
    show f₁ (Φ p.1) = x
    rw [hΦ]
    exact p.2⟩
  continuous_toFun := Continuous.subtype_mk (Φ.continuous.comp continuous_subtype_val) _

private theorem main_proof :
    ∀ {m n : ℕ} {M N : Type}
      [TopologicalSpace M] [TopologicalSpace N]
      [T2Space M] [T2Space N]
      [SecondCountableTopology M] [SecondCountableTopology N]
      [CompactSpace M] [CompactSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
      [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin m))) (⊤ : ℕ∞) M]
      [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞) N]
      (f₀ f₁ : M → N)
      (hf₀ : IsSmoothFibration m n f₀) (hf₁ : IsSmoothFibration m n f₁)
      (_ : Nonempty (ContinuousMap.Homotopy
        (⟨f₀, hf₀.1.continuous⟩ : C(M, N)) (⟨f₁, hf₁.1.continuous⟩ : C(M, N))))
      (i : ℕ),
      AreIsoFlatCohomBundles f₀ f₁ i := by
  intro m n M N _ _ _ _ _ _ _ _ _ _ _ _ f₀ f₁ hf₀ hf₁ ⟨H⟩ i
  have hf₀_cont : Continuous f₀ := hf₀.1.continuous
  have hf₁_cont : Continuous f₁ := hf₁.1.continuous
  -- Step 1: Lift H.symm along f₁ starting at id_M to get Φ with f₁ ∘ Φ = f₀ and Φ ≃ id_M
  obtain ⟨H₁, hH₁0, hH₁p⟩ := hlp_compact hf₁.2 H.symm.toContinuousMap (ContinuousMap.id M)
    (fun x => by
      change f₁ x = H.symm (0, x)
      rw [H.symm.apply_zero]
      rfl)
  let Φ : C(M, M) := ⟨fun x => H₁ (1, x), H₁.continuous.comp (Continuous.prodMk_right 1)⟩
  have hΦ : ∀ x, f₁ (Φ x) = f₀ x := fun x => by
    change f₁ (H₁ (1, x)) = f₀ x
    rw [hH₁p]
    change H.symm (1, x) = f₀ x
    rw [H.symm.apply_one]
    rfl
  let K_Φ : ContinuousMap.Homotopy (Φ.comp (ContinuousMap.id M)) (ContinuousMap.id M) :=
    (ContinuousMap.Homotopy.mk H₁ hH₁0 (fun _ => rfl)).symm
  -- Step 2: Apply Dold's right-inverse lemma to Φ to get Ψ with f₀ ∘ Ψ = f₁ and Φ ∘ Ψ ≃_{/N} id
  obtain ⟨Ψ, hΨ, H_idΨ, F₁, hF₁0, hF₁1, hF₁p⟩ :=
    fiberwise_right_inv hf₁_cont hf₀.2 hf₁.2 Φ hΦ (ContinuousMap.id M) K_Φ
  -- Step 3: Apply Dold's right-inverse lemma to Ψ to get Φ' with f₁ ∘ Φ' = f₀ and Ψ ∘ Φ' ≃_{/N} id
  let K_Ψ : ContinuousMap.Homotopy (Ψ.comp (ContinuousMap.id M)) (ContinuousMap.id M) :=
    H_idΨ.symm
  obtain ⟨Φ', hΦ', _, F₀, hF₀0, hF₀1, hF₀p⟩ :=
    fiberwise_right_inv hf₀_cont hf₁.2 hf₀.2 Ψ hΨ (ContinuousMap.id M) K_Ψ
  -- Step 4: Construct fiberwise linear equivalences Θ x = (Ψ|_x)^* with inverse (Φ|_x)^*
  have h_right : ∀ x : N,
      (cohomMap (fiberRestrict Ψ hΨ x) i).comp (cohomMap (fiberRestrict Φ hΦ x) i) =
        LinearMap.id := by
    intro x
    rw [← cohomMap_comp, ← cohomMap_id]
    let HF₁x : ContinuousMap.Homotopy
        ((fiberRestrict Φ hΦ x).comp (fiberRestrict Ψ hΨ x))
        (ContinuousMap.id (f₁ ⁻¹' ({x} : Set N))) :=
      { toFun := fun q => ⟨F₁ (q.1, q.2.1), by
          show f₁ (F₁ (q.1, q.2.1)) = x
          rw [hF₁p]
          exact q.2.2⟩
        continuous_toFun := Continuous.subtype_mk
          (F₁.continuous.comp
            (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
          (fun q => by
            show f₁ (F₁ (q.1, q.2.1)) = x
            rw [hF₁p]
            exact q.2.2)
        map_zero_left := fun p => Subtype.ext (hF₁0 p.1)
        map_one_left := fun p => Subtype.ext (hF₁1 p.1) }
    exact cohomMap_eq_of_homotopy HF₁x i
  have h_left' : ∀ x : N,
      (cohomMap (fiberRestrict Φ' hΦ' x) i).comp (cohomMap (fiberRestrict Ψ hΨ x) i) =
        LinearMap.id := by
    intro x
    rw [← cohomMap_comp, ← cohomMap_id]
    let HF₀x : ContinuousMap.Homotopy
        ((fiberRestrict Ψ hΨ x).comp (fiberRestrict Φ' hΦ' x))
        (ContinuousMap.id (f₀ ⁻¹' ({x} : Set N))) :=
      { toFun := fun q => ⟨F₀ (q.1, q.2.1), by
          show f₀ (F₀ (q.1, q.2.1)) = x
          rw [hF₀p]
          exact q.2.2⟩
        continuous_toFun := Continuous.subtype_mk
          (F₀.continuous.comp
            (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
          (fun q => by
            show f₀ (F₀ (q.1, q.2.1)) = x
            rw [hF₀p]
            exact q.2.2)
        map_zero_left := fun p => Subtype.ext (hF₀0 p.1)
        map_one_left := fun p => Subtype.ext (hF₀1 p.1) }
    exact cohomMap_eq_of_homotopy HF₀x i
  have h_left : ∀ x : N,
      (cohomMap (fiberRestrict Φ hΦ x) i).comp (cohomMap (fiberRestrict Ψ hΨ x) i) =
        LinearMap.id := by
    intro x
    have hΦ_eq : cohomMap (fiberRestrict Φ hΦ x) i = cohomMap (fiberRestrict Φ' hΦ' x) i := by
      calc cohomMap (fiberRestrict Φ hΦ x) i
          = LinearMap.id.comp (cohomMap (fiberRestrict Φ hΦ x) i) := (LinearMap.id_comp _).symm
        _ = ((cohomMap (fiberRestrict Φ' hΦ' x) i).comp (cohomMap (fiberRestrict Ψ hΨ x) i)).comp
              (cohomMap (fiberRestrict Φ hΦ x) i) := by rw [h_left' x]
        _ = (cohomMap (fiberRestrict Φ' hΦ' x) i).comp
              ((cohomMap (fiberRestrict Ψ hΨ x) i).comp (cohomMap (fiberRestrict Φ hΦ x) i)) :=
              LinearMap.comp_assoc _ _ _
        _ = (cohomMap (fiberRestrict Φ' hΦ' x) i).comp LinearMap.id := by rw [h_right x]
        _ = cohomMap (fiberRestrict Φ' hΦ' x) i := LinearMap.comp_id _
    rw [hΦ_eq]
    exact h_left' x
  let Θ : ∀ x : N, SingularCohomology (f₀ ⁻¹' ({x} : Set N)) i ≃ₗ[ℝ]
      SingularCohomology (f₁ ⁻¹' ({x} : Set N)) i := fun x =>
    LinearEquiv.ofLinearMap (cohomMap (fiberRestrict Ψ hΨ x) i)
      (cohomMap (fiberRestrict Φ hΦ x) i) (h_right x) (h_left x)
  refine ⟨Θ, ?_⟩
  -- Step 5: Prove local constancy in every pair of local trivializations over any open U ⊆ N
  intro U hU F₀ F₁ _ _ φ₀ _ φ₁ hφ₁
  let locMap : U → SingularCohomology F₀ i →ₗ[ℝ] SingularCohomology F₁ i := fun y =>
    (cohomMap (trivFiberInv φ₁ hφ₁ y) i).comp
      ((Θ y.1).toLinearMap.comp (cohomMap (trivFiberTo φ₀ y) i))
  let G : C(U × F₁, F₀) :=
    ⟨fun q => (φ₀ ⟨Ψ (φ₁.symm q).1, by
        show f₀ (Ψ (φ₁.symm q).1) ∈ U
        rw [hΨ]
        exact (φ₁.symm q).2⟩).2,
      continuous_snd.comp (φ₀.continuous.comp
        (Continuous.subtype_mk
          (Ψ.continuous.comp (continuous_subtype_val.comp φ₁.symm.continuous))
          (fun q => by
            show f₀ (Ψ (φ₁.symm q).1) ∈ U
            rw [hΨ]
            exact (φ₁.symm q).2)))⟩
  have hloc_eq : ∀ y : U,
      locMap y = cohomMap
        (⟨fun q => G (y, q), G.continuous.comp (Continuous.prodMk_right y)⟩) i := by
    intro y
    change (cohomMap (trivFiberInv φ₁ hφ₁ y) i).comp
      ((cohomMap (fiberRestrict Ψ hΨ y.1) i).comp (cohomMap (trivFiberTo φ₀ y) i)) = _
    rw [← cohomMap_comp, ← cohomMap_comp]
    rfl
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y₀
  obtain ⟨W, hWopen, hy₀W, hWjoin⟩ := exists_open_pathConnected_nhds (n := n) hU y₀
  filter_upwards [hWopen.mem_nhds hy₀W] with y hy
  obtain ⟨γ⟩ := hWjoin y hy
  change locMap y = locMap y₀
  rw [hloc_eq y, hloc_eq y₀]
  let Hγ : ContinuousMap.Homotopy
      (⟨fun q => G (y₀, q), G.continuous.comp (Continuous.prodMk_right y₀)⟩ : C(F₁, F₀))
      (⟨fun q => G (y, q), G.continuous.comp (Continuous.prodMk_right y)⟩ : C(F₁, F₀)) :=
    ⟨⟨fun q => G (γ q.1, q.2),
      G.continuous.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)⟩,
      fun q => by simp [γ.source],
      fun q => by simp [γ.target]⟩
  exact (cohomMap_eq_of_homotopy Hγ i).symm

end OMA.P_mo_430678

theorem OMA.solution : type_of% @OMA.S_mo_430678.main :=
  OMA.P_mo_430678.main_proof
