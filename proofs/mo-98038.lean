import OMAStatements.S_mo_98038

open OMA.S_mo_98038

private lemma letter_val_le {r : ℕ} {parent : Parents r}
    (hparent : ∀ i, (parent i).val < i.succ.val)
    (i : Edges r) (x : States r) :
    (letter parent i x).val ≤ x.val := by
  unfold letter
  split_ifs with h
  · simpa [h] using Nat.le_of_lt (hparent i)
  · exact le_rfl

private lemma run_val_le {r : ℕ} {parent : Parents r}
    (hparent : ∀ i, (parent i).val < i.succ.val)
    (w : List (Edges r)) (x : States r) :
    (run parent w x).val ≤ x.val := by
  induction w generalizing x with
  | nil => simp [run]
  | cons i w ih =>
      change (run parent w (letter parent i x)).val ≤ x.val
      exact le_trans (ih (letter parent i x)) (letter_val_le hparent i x)

private lemma run_succ_of_not_mem {r : ℕ} (parent : Parents r)
    (w : List (Edges r)) (i : Edges r) (h : i ∉ w) :
    run parent w i.succ = i.succ := by
  induction w with
  | nil => rfl
  | cons j w ih =>
      have hmem : i ≠ j ∧ i ∉ w := by simpa using h
      have hij : i ≠ j := hmem.1
      have htail : i ∉ w := hmem.2
      have hneq : i.succ ≠ j.succ := by
        intro hEq
        apply hij
        ext
        have := congrArg Fin.val hEq
        simp at this
        omega
      change run parent w (letter parent j i.succ) = i.succ
      have hletter : letter parent j i.succ = i.succ := by
        simp [letter, hneq]
      rw [hletter]
      exact ih htail

private lemma mem_of_run_eq_zero {r : ℕ} {parent : Parents r}
    (hparent : ∀ i, (parent i).val < i.succ.val)
    {w : List (Edges r)} {i : Edges r}
    (hconst : ∀ x : States r, run parent w x = run parent w 0) :
    i ∈ w := by
  by_contra hi
  have hfix : run parent w i.succ = i.succ := run_succ_of_not_mem parent w i hi
  have hEq : i.succ = run parent w (0 : States r) := by
    calc
      i.succ = run parent w i.succ := hfix.symm
      _ = run parent w (0 : States r) := hconst i.succ
  have hle : (run parent w (0 : States r)).val ≤ (0 : States r).val :=
    run_val_le hparent w (0 : States r)
  have hzero : (run parent w (0 : States r)).val = 0 := by
    exact Nat.eq_zero_of_le_zero (by simpa using hle)
  have hval : (i.succ : States r).val = 0 := by
    rw [hEq, hzero]
  have : i.val + 1 = 0 := by simpa using hval
  omega

private def downEdges : (r : ℕ) → List (Fin r)
  | 0 => []
  | r + 1 => ⟨r, Nat.lt_succ_self r⟩ :: (downEdges r).map Fin.castSucc

private lemma downEdges_length (r : ℕ) : (downEdges r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp [downEdges, ih]

private def restrictParent {r : ℕ} (parent : Parents (r + 1))
    (hparent : ∀ i, (parent i).val < i.succ.val) : Parents r :=
  fun i => ⟨(parent (Fin.castSucc i)).val, by
    have h := hparent (Fin.castSucc i)
    have hi : (Fin.castSucc i).succ.val = i.val + 1 := by simp
    rw [hi] at h
    omega⟩

private lemma letter_castSucc {r : ℕ} (parent : Parents (r + 1))
    (hparent : ∀ i, (parent i).val < i.succ.val)
    (i : Fin r) (x : Fin (r + 1)) :
    letter parent (Fin.castSucc i) (Fin.castSucc x) =
      Fin.castSucc (letter (restrictParent parent hparent) i x) := by
  by_cases h : x = i.succ
  · subst h
    have hcast : Fin.castSucc (i.succ) = (Fin.castSucc i).succ := by
      ext
      simp
    simp [letter, restrictParent, hcast]
  · have hcast_ne : Fin.castSucc x ≠ (Fin.castSucc i).succ := by
      intro hEq
      apply h
      ext
      have hval := congrArg Fin.val hEq
      simp at hval
      simpa using hval
    simp [letter, restrictParent, h, hcast_ne]

private lemma run_castSucc {r : ℕ} (parent : Parents (r + 1))
    (hparent : ∀ i, (parent i).val < i.succ.val)
    (w : List (Fin r)) (x : Fin (r + 1)) :
    run parent (w.map Fin.castSucc) (Fin.castSucc x) =
      Fin.castSucc (run (restrictParent parent hparent) w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
      simp only [List.map_cons, run]
      rw [letter_castSucc parent hparent i x]
      exact ih (letter (restrictParent parent hparent) i x)

private lemma run_down_eq_zero (r : ℕ) :
    ∀ (parent : Parents r), (∀ i, (parent i).val < i.succ.val) →
      ∀ x : States r, run parent (downEdges r) x = 0 := by
  induction r with
  | zero =>
      intro parent hparent x
      fin_cases x
      simp [downEdges, run]
  | succ r ih =>
      intro parent hparent x
      let e : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
      let parent' := restrictParent parent hparent
      have hparent' : ∀ i : Fin r, (parent' i).val < i.succ.val := by
        intro i
        have h := hparent (Fin.castSucc i)
        simpa [parent', restrictParent] using h
      have hdown : downEdges (r + 1) = e :: (downEdges r).map Fin.castSucc := by
        rfl
      rw [hdown]
      have hylt : (letter parent e x).val < r + 1 := by
        unfold letter
        split_ifs with hx
        · simpa [e] using hparent e
        · have hxne : x ≠ e.succ := hx
          have hxval : x.val ≠ r + 1 := by
            intro hv
            apply hxne
            ext
            simp [e, hv]
          have hxlt : x.val < r + 1 := by
            have := x.isLt
            omega
          exact hxlt
      let y : States r := ⟨(letter parent e x).val, hylt⟩
      have hy : Fin.castSucc y = letter parent e x := by
        ext
        simp [y]
      calc
        run parent (e :: (downEdges r).map Fin.castSucc) x
            = run parent ((downEdges r).map Fin.castSucc) (letter parent e x) := rfl
        _ = run parent ((downEdges r).map Fin.castSucc) (Fin.castSucc y) := by rw [hy]
        _ = Fin.castSucc (run parent' (downEdges r) y) := by
              simpa [parent'] using run_castSucc parent hparent (downEdges r) y
        _ = Fin.castSucc (0 : States r) := by rw [ih parent' hparent' y]
        _ = 0 := by simp

private lemma downEdges_resets_univ {r : ℕ} (parent : Parents r)
    (hparent : ∀ i, (parent i).val < i.succ.val) :
    resets parent Finset.univ (downEdges r) := by
  constructor
  · intro i hi
    simp
  · intro x
    rw [run_down_eq_zero r parent hparent x]
    rw [run_down_eq_zero r parent hparent 0]

private lemma exists_reset_univ {r : ℕ} (parent : Parents r)
    (hparent : ∀ i, (parent i).val < i.succ.val) :
    ∃ w, resets parent Finset.univ w :=
  ⟨downEdges r, downEdges_resets_univ parent hparent⟩

private lemma exists_reset_iff_univ {r : ℕ} (parent : Parents r)
    (hparent : ∀ i, (parent i).val < i.succ.val) (kept : Finset (Edges r)) :
    (∃ w, resets parent kept w) ↔ kept = Finset.univ := by
  constructor
  · rintro ⟨w, hw⟩
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    have hiw : i ∈ w := mem_of_run_eq_zero hparent hw.2
    exact hw.1 i hiw
  · intro hkept
    rw [hkept]
    exact exists_reset_univ parent hparent

private lemma reset_length_ge {r : ℕ} {parent : Parents r}
    (hparent : ∀ i, (parent i).val < i.succ.val)
    {kept : Finset (Edges r)} {w : List (Edges r)}
    (hw : resets parent kept w) : r ≤ w.length := by
  have hall : ∀ i : Edges r, i ∈ w := fun i => mem_of_run_eq_zero (i := i) hparent hw.2
  have hsubset : (Finset.univ : Finset (Edges r)) ⊆ w.toFinset := by
    intro i hi
    simpa using hall i
  have hcard1 : (Finset.univ : Finset (Edges r)).card ≤ w.toFinset.card :=
    Finset.card_le_card hsubset
  have hcard2 : w.toFinset.card ≤ w.length := List.toFinset_card_le w
  have : Fintype.card (Edges r) ≤ w.length := by
    calc
      Fintype.card (Edges r) = (Finset.univ : Finset (Edges r)).card := by simp
      _ ≤ w.toFinset.card := hcard1
      _ ≤ w.length := hcard2
  simpa [Edges] using this

theorem OMA.solution : type_of% @OMA.S_mo_98038.main := by
  intro r parent hparent
  refine ⟨?_, ?_, ?_⟩
  · intro kept
    exact exists_reset_iff_univ parent hparent kept
  · intro kept
    by_cases h : kept = Finset.univ
    · rw [h]
      rw [if_pos rfl]
      unfold shortest
      apply le_antisymm
      · have hmem : (r : WithTop ℕ) ∈
            {l : WithTop ℕ | ∃ w, resets parent Finset.univ w ∧
              (w.length : WithTop ℕ) = l} := by
          refine ⟨downEdges r, downEdges_resets_univ parent hparent, ?_⟩
          rw [downEdges_length]
        exact sInf_le hmem
      · apply le_sInf
        intro l hl
        rcases hl with ⟨w, hw, hlen⟩
        have hge : r ≤ w.length := reset_length_ge hparent hw
        have hcoe : (r : WithTop ℕ) ≤ (w.length : WithTop ℕ) := by
          exact WithTop.coe_le_coe.mpr hge
        simpa [hlen] using hcoe
    · rw [if_neg h]
      unfold shortest
      have hS : {l : WithTop ℕ | ∃ w, resets parent kept w ∧
            (w.length : WithTop ℕ) = l} = ∅ := by
        ext l
        constructor
        · intro hl
          rcases hl with ⟨w, hw, hlen⟩
          have hku : kept = Finset.univ :=
            (exists_reset_iff_univ parent hparent kept).mp ⟨w, hw⟩
          exact (h hku).elim
        · intro hl
          simp at hl
      rw [hS]
      simp
  · classical
    unfold probability
    have hout : outcomes parent = {Finset.univ} := by
      unfold outcomes
      ext kept
      simp [exists_reset_iff_univ parent hparent kept]
    have hcard : (outcomes parent).card = 1 := by
      rw [hout]
      simp
    have hden : (Fintype.card (Finset (Edges r)) : ℝ) = (2 : ℝ) ^ r := by
      rw [Fintype.card_finset]
      simp [Edges]
    rw [hcard, hden]
    norm_num
