import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R6.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R6.H2.R2
-- Credit: @tarnhold

open scoped Classical in
private lemma branching_lower {X : Type} [Fintype X] (V : Finset X) (C : X → X → Prop) (m q : ℕ)
    (hbranch : ∀ P : Finset X, P ⊆ V → P.card ≤ m →
      q ≤ (V.filter (fun x => ∀ y ∈ P, ¬ C y x)).card) :
    ∀ k : ℕ, k ≤ m →
      q ^ k ≤
        (Finset.univ.filter (fun f : Fin k → X =>
          (∀ i, f i ∈ V) ∧ ∀ i j, i < j → ¬ C (f i) (f j))).card := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : (Finset.univ.filter (fun f : Fin 0 → X =>
        (∀ i, f i ∈ V) ∧ ∀ i j, i < j → ¬ C (f i) (f j))).card = 1 := by
      have hne : (Finset.univ.filter (fun f : Fin 0 → X =>
          (∀ i, f i ∈ V) ∧ ∀ i j, i < j → ¬ C (f i) (f j))) = {Fin.elim0} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · rintro rfl; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      rw [hne, Finset.card_singleton]
    rw [h1]
    simp
  | succ k ih =>
    intro hkm
    have hk : k ≤ m := Nat.le_of_succ_le hkm
    have hprev := ih hk
    let A : Finset (Fin k → X) :=
      Finset.univ.filter (fun f : Fin k → X =>
        (∀ i, f i ∈ V) ∧ ∀ i j, i < j → ¬ C (f i) (f j))
    let B : Finset (Fin (k + 1) → X) :=
      Finset.univ.filter (fun f : Fin (k + 1) → X =>
        (∀ i, f i ∈ V) ∧ ∀ i j, i < j → ¬ C (f i) (f j))
    let extOf : (Fin k → X) → Finset X := fun f =>
      V.filter (fun x => ∀ i : Fin k, ¬ C (f i) x)
    have hBcard : ∑ f ∈ A, (extOf f).card ≤ B.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun p => Fin.snoc p.1 p.2) ?_ ?_
      · intro p hp
        obtain ⟨hfA, hx⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hfV, hfC⟩ := (Finset.mem_filter.mp hfA).2
        obtain ⟨hxV, hxC⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa using hxV
          · intro j; simpa using hfV j
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ ?_ j
          · intro hij'
            have hi_lt : i.val < k := hij'
            let i' : Fin k := ⟨i.val, hi_lt⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            simpa using hxC i'
          · intro j' hij'
            have hi_lt : i.val < k := lt_trans hij' j'.isLt
            let i' : Fin k := ⟨i.val, hi_lt⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            simpa using hfC i' j' hij'
      · intro p1 _ p2 _ heq
        have h1 : p1.1 = p2.1 := by
          funext i
          have := congrFun heq i.castSucc
          simpa using this
        have h2 : p1.2 = p2.2 := by
          have := congrFun heq (Fin.last k)
          simpa using this
        exact Sigma.ext h1 (heq_of_eq h2)
    have hstep : ∀ f ∈ A, q ≤ (extOf f).card := by
      intro f hfA
      have hfV := (Finset.mem_filter.mp hfA).2.1
      let P : Finset X := Finset.univ.image f
      have hPV : P ⊆ V := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hfV i
      have hPcard : P.card ≤ m := by
        calc
          P.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
          _ ≤ m := hk
      have hq := hbranch P hPV hPcard
      have heq : V.filter (fun x => ∀ y ∈ P, ¬ C y x) = extOf f := by
        ext x
        simp only [extOf, P, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hxV, h⟩; exact ⟨hxV, fun i => h (f i) ⟨i, rfl⟩⟩
        · rintro ⟨hxV, h⟩; exact ⟨hxV, fun y ⟨i, hy⟩ => hy ▸ h i⟩
      rwa [heq] at hq
    calc
      q ^ (k + 1) = q ^ k * q := pow_succ q k
      _ ≤ A.card * q := Nat.mul_le_mul_right q hprev
      _ = ∑ _f ∈ A, q := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ A, (extOf f).card := Finset.sum_le_sum hstep
      _ ≤ B.card := hBcard

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R2.H2 := by
  classical
  intro X _ V C m q hlt
  by_contra hno
  push Not at hno
  have hbranch : ∀ P : Finset X, P ⊆ V → P.card ≤ m →
      q ≤ (V.filter (fun x => ∀ y ∈ P, ¬ C y x)).card := by
    intro P hPV hPcard
    let R : Finset X := V.filter (fun x => ∀ y ∈ P, ¬ C y x)
    by_contra hRlt
    push Not at hRlt
    obtain ⟨x, hxV, hxnotR, hnotC⟩ := hno P hPV R hPcard hRlt
    exact hxnotR (Finset.mem_filter.mpr ⟨hxV, hnotC⟩)
  have hge := branching_lower V C m q hbranch m le_rfl
  have hncard :
      ({f : Fin m → X | (∀ i, f i ∈ V) ∧ ∀ i j, i < j → ¬ C (f i) (f j)} : Set _).ncard =
        (Finset.univ.filter (fun f : Fin m → X =>
          (∀ i, f i ∈ V) ∧ ∀ i j, i < j → ¬ C (f i) (f j))).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp
  omega
