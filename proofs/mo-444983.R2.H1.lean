import OMAReductions.R_mo_444983_R2

/-! Credit: @bigdegenenergy. -/

namespace OMA.Mo444983RankOne

open OMA.S_mo_444983 (ext)

private def addable (μ : YoungDiagram) : Set (ℕ × ℕ) :=
  {x | x ∉ μ ∧ ∀ y, y ≤ x → y ≠ x → y ∈ μ}

-- A length-one chain is specified by its endpoint, which in turn is specified by its new cell.
private lemma count_addable (μ : YoungDiagram) : ext μ 1 = (addable μ).ncard := by
  classical
  let C : Set (Fin 2 → YoungDiagram) := {c | c 0 = μ ∧
    ∀ i : Fin 1, c i.castSucc ≤ c i.succ ∧
      (c i.succ).cells.card = (c i.castSucc).cells.card + 1}
  let D : Set YoungDiagram := {ν | μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1}
  change C.ncard = (addable μ).ncard
  have hCD : Set.BijOn (fun c : Fin 2 → YoungDiagram => c 1) C D := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      change c 0 = μ ∧ _ at hc
      have h : c 0 ≤ c 1 ∧ (c 1).cells.card = (c 0).cells.card + 1 := hc.2 0
      change μ ≤ c 1 ∧ (c 1).cells.card = μ.cells.card + 1
      simpa only [hc.1] using h
    · intro c hc d hd he
      funext i
      change c 0 = μ ∧ _ at hc
      change d 0 = μ ∧ _ at hd
      fin_cases i
      · exact hc.1.trans hd.1.symm
      · exact he
    · intro ν hν
      change μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1 at hν
      refine ⟨Fin.cases μ (fun _ : Fin 1 => ν), ⟨rfl, ?_⟩, rfl⟩
      intro i
      fin_cases i
      exact hν
  let add : ℕ × ℕ → YoungDiagram := fun x =>
    if hx : x ∈ addable μ then
      ⟨insert x μ.cells, by
        intro b a hab hb
        change b ∈ insert x μ.cells at hb
        change a ∈ insert x μ.cells
        rcases Finset.mem_insert.mp hb with hbx | hb
        · subst b
          by_cases hax : a = x
          · exact Finset.mem_insert.mpr (Or.inl hax)
          · exact Finset.mem_insert.mpr (Or.inr (hx.2 a hab hax))
        · exact Finset.mem_insert.mpr (Or.inr (μ.isLowerSet hab hb))⟩
    else μ
  have hadd : ∀ x ∈ addable μ, (add x).cells = insert x μ.cells := by
    intro x hx
    unfold add
    rw [dif_pos hx]
  have hAD : Set.BijOn add (addable μ) D := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change μ ≤ add x ∧ (add x).cells.card = μ.cells.card + 1
      rw [← YoungDiagram.cells_subset_iff, hadd x hx]
      exact ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hx.1⟩
    · intro x hx y hy he
      have hh : x ∈ (add x).cells := by simp [hadd x hx]
      rw [he, hadd y hy] at hh
      exact Finset.eq_of_mem_insert_of_notMem hh hx.1
    · intro ν hν
      change μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1 at hν
      have hsub := YoungDiagram.cells_subset_iff.mpr hν.1
      have hone : (ν.cells \ μ.cells).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hν.2, Nat.add_sub_cancel_left]
      obtain ⟨x, hsing⟩ := Finset.card_eq_one.mp hone
      have hmem : x ∈ ν.cells \ μ.cells := by rw [hsing]; simp
      obtain ⟨hxν, hxμ⟩ := Finset.mem_sdiff.mp hmem
      have hrest : ∀ y ∈ ν.cells, y ≠ x → y ∈ μ.cells := by
        intro y hy hne
        by_contra hn
        have hh : y ∈ ν.cells \ μ.cells := Finset.mem_sdiff.mpr ⟨hy, hn⟩
        rw [hsing, Finset.mem_singleton] at hh
        exact hne hh
      have hx : x ∈ addable μ := ⟨hxμ, fun y hle hne => hrest y (ν.isLowerSet hle hxν) hne⟩
      refine ⟨x, hx, YoungDiagram.ext ?_⟩
      rw [hadd x hx]
      ext y
      rw [Finset.mem_insert]
      constructor
      · rintro (rfl | hy)
        · exact hxν
        · exact hsub hy
      · intro hy
        by_cases h : y = x
        · exact Or.inl h
        · exact Or.inr (hrest y hy h)
  exact hCD.ncard_eq.trans hAD.ncard_eq.symm

private lemma axial_cells (μ : YoungDiagram) (r w : ℕ)
    (hr : ∀ i : ℕ, (i, 0) ∈ μ ↔ i < r) (hw : ∀ j : ℕ, (0, j) ∈ μ ↔ j < w) :
    (r, 0) ∈ addable μ ∧ (0, w) ∈ addable μ := by
  constructor
  · refine ⟨fun h => (lt_irrefl r) ((hr r).mp h), ?_⟩
    rintro ⟨i, j⟩ hle hne
    change i ≤ r ∧ j ≤ 0 at hle
    obtain rfl : j = 0 := by omega
    apply (hr i).mpr
    by_contra! hi
    exact hne (congrArg (fun n : ℕ => (n, 0)) (by omega : i = r))
  · refine ⟨fun h => (lt_irrefl w) ((hw w).mp h), ?_⟩
    rintro ⟨i, j⟩ hle hne
    change i ≤ 0 ∧ j ≤ w at hle
    obtain rfl : i = 0 := by omega
    apply (hw j).mpr
    by_contra! hj
    exact hne (congrArg (fun n : ℕ => (0, n)) (by omega : j = w))

private lemma eq_of_le_of_addable {μ : YoungDiagram} {x y : ℕ × ℕ}
    (hx : x ∈ addable μ) (hy : y ∈ addable μ) (h : y ≤ x) : x = y := by
  by_contra hne
  exact hy.1 (hx.2 y h (Ne.symm hne))

private lemma rank_one_rectangle (μ : YoungDiagram) :
    ext μ 1 = 2 ↔
      ∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ μ ↔ i < r ∧ j < w := by
  classical
  rw [count_addable]
  constructor
  · intro htwo
    have hzero : (0, 0) ∈ μ := by
      by_contra hn
      have hA : addable μ = {((0, 0) : ℕ × ℕ)} := by
        have h0 : (0, 0) ∈ addable μ := by
          refine ⟨hn, ?_⟩
          rintro ⟨i, j⟩ hle hne
          change i ≤ 0 ∧ j ≤ 0 at hle
          obtain rfl : i = 0 := by omega
          obtain rfl : j = 0 := by omega
          exact (hne rfl).elim
        ext x
        rw [Set.mem_singleton_iff]
        exact ⟨fun hx => eq_of_le_of_addable hx h0 ⟨Nat.zero_le _, Nat.zero_le _⟩,
          fun he => he.symm ▸ h0⟩
      rw [hA, Set.ncard_singleton] at htwo
      omega
    let r := μ.colLen 0
    let w := μ.rowLen 0
    have hr (i : ℕ) : (i, 0) ∈ μ ↔ i < r := YoungDiagram.mem_iff_lt_colLen
    have hw (j : ℕ) : (0, j) ∈ μ ↔ j < w := YoungDiagram.mem_iff_lt_rowLen
    have hrpos : 0 < r := (hr 0).mp hzero
    have hwpos : 0 < w := (hw 0).mp hzero
    obtain ⟨hb, ha⟩ := axial_cells μ r w hr hw
    have hab : (0, w) ≠ (r, 0) := fun e => Nat.ne_of_gt hrpos (congrArg Prod.fst e).symm
    have hfin : (addable μ).Finite := by
      refine (Set.finite_Iic (r, w)).subset (fun x hx => ?_)
      change x.1 ≤ r ∧ x.2 ≤ w
      constructor
      · by_contra! h
        have he := eq_of_le_of_addable hx hb ⟨h.le, Nat.zero_le _⟩
        exact h.ne (congrArg Prod.fst he).symm
      · by_contra! h
        have he := eq_of_le_of_addable hx ha ⟨Nat.zero_le _, h.le⟩
        exact h.ne (congrArg Prod.snd he).symm
    have hA : ({(0, w), (r, 0)} : Set (ℕ × ℕ)) = addable μ := by
      apply Set.eq_of_subset_of_ncard_le _ _ hfin
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb
      · rw [Set.ncard_pair hab, htwo]
    refine ⟨r, w, hrpos, hwpos, fun i j => ⟨?_, ?_⟩⟩
    · intro hij
      exact ⟨(hr i).mp (μ.isLowerSet (show (i, 0) ≤ (i, j) from ⟨le_rfl, Nat.zero_le _⟩) hij),
        (hw j).mp (μ.isLowerSet (show (0, j) ≤ (i, j) from ⟨Nat.zero_le _, le_rfl⟩) hij)⟩
    · rintro ⟨hi, hj⟩
      by_contra hn
      -- A missing cell in the box has a minimal missing predecessor, also in the box.
      have hex : ∃ n : ℕ, ∃ x : ℕ × ℕ, x ≤ (i, j) ∧ x ∉ μ ∧ x.1 + x.2 = n :=
        ⟨i + j, (i, j), le_rfl, hn, rfl⟩
      obtain ⟨x, hxi, hxm, hsum⟩ := Nat.find_spec hex
      have hx : x ∈ addable μ := by
        refine ⟨hxm, fun y hy hne => ?_⟩
        by_contra hym
        have hmin := Nat.find_min' hex ⟨y, hy.trans hxi, hym, rfl⟩
        change y.1 ≤ x.1 ∧ y.2 ≤ x.2 at hy
        exact hne (Prod.ext (by omega) (by omega))
      rw [← hA] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      change x.1 ≤ i ∧ x.2 ≤ j at hxi
      rcases hx with he | he
      · have h := congrArg Prod.snd he
        change x.2 = w at h
        omega
      · have h := congrArg Prod.fst he
        change x.1 = r at h
        omega
  · rintro ⟨r, w, hr, hw, hrect⟩
    obtain ⟨hb, ha⟩ := axial_cells μ r w
      (fun i => by simpa only [hw, and_true] using hrect i 0)
      (fun j => by simpa only [hr, true_and] using hrect 0 j)
    have hA : addable μ = {(0, w), (r, 0)} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        by_cases hi : x.1 < r
        · left
          have hj : w ≤ x.2 := by
            by_contra! hj
            exact hx.1 ((hrect x.1 x.2).mpr ⟨hi, hj⟩)
          exact eq_of_le_of_addable hx ha ⟨Nat.zero_le _, hj⟩
        · exact Or.inr (eq_of_le_of_addable hx hb ⟨Nat.le_of_not_gt hi, Nat.zero_le _⟩)
      · rintro (rfl | rfl)
        · exact ha
        · exact hb
    rw [hA]
    exact Set.ncard_pair (fun e => Nat.ne_of_gt hr (congrArg Prod.fst e).symm)

end OMA.Mo444983RankOne

/-- Equality of the rank-one counts preserves being a nonempty rectangle. -/
theorem OMA.solution : OMA.R_mo_444983_R2.H1 := by
  intro μ ν hμ hν heq
  apply hν
  exact (OMA.Mo444983RankOne.rank_one_rectangle ν).mp
    (heq.symm.trans ((OMA.Mo444983RankOne.rank_one_rectangle μ).mpr hμ))
