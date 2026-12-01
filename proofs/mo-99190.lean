import OMAStatements.S_mo_99190

open OMA.S_mo_99190

private theorem leaves_pos (t : Tree) : 0 < t.leaves := by
  induction t <;> simp_all [Tree.leaves]

private theorem longest_lt (t : Tree) : t.longest < t.leaves := by
  induction t with
  | leaf => decide
  | node l r hl hr =>
    simp only [Tree.longest, Tree.leaves]
    have := leaves_pos l
    have := leaves_pos r
    omega

private theorem mem_shapes (h : ℕ) (t : Tree) (ht : t.longest ≤ h) :
    t ∈ Tree.shapes h := by
  induction h generalizing t with
  | zero => cases t <;> simp_all [Tree.longest, Tree.shapes]
  | succ h ih =>
    cases t with
    | leaf => simp [Tree.shapes]
    | node l r =>
      simp only [Tree.longest] at ht
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨l, ih l (by omega), List.mem_map.mpr ⟨r, ih r (by omega), rfl⟩⟩

private theorem mem_root (t u : Tree) (c : ℕ) :
    (u, c) ∈ t.rootRebuilds ↔ u.leaves = t.leaves ∧ c = t.leaves - 1 := by
  constructor
  · intro h
    obtain ⟨v, hv, he⟩ := List.mem_map.mp h
    obtain ⟨_, hn⟩ := List.mem_filter.mp hv
    cases he
    exact ⟨beq_iff_eq.mp hn, rfl⟩
  · rintro ⟨he, rfl⟩
    apply List.mem_map.mpr
    refine ⟨u, List.mem_filter.mpr ⟨mem_shapes _ _ ?_, beq_iff_eq.mpr he⟩, rfl⟩
    rw [← he]
    exact (longest_lt u).le

private theorem mem_rebuild (t u : Tree) (c : ℕ) :
    (u, c) ∈ t.rebuilds ↔ t.Rebuild u c := by
  induction t generalizing u c with
  | leaf =>
    rw [Tree.rebuilds, mem_root]
    exact ⟨fun ⟨h, hc⟩ => hc ▸ Tree.Rebuild.root h,
      fun h => by cases h with | root hn => exact ⟨hn, rfl⟩⟩
  | node l r il ir =>
    simp only [Tree.rebuilds, List.mem_append, mem_root]
    constructor
    · rintro ((⟨h, rfl⟩ | h) | h)
      · exact .root h
      · obtain ⟨⟨v, d⟩, hv, he⟩ := List.mem_map.mp h
        cases he
        exact .left ((il _ _).mp hv)
      · obtain ⟨⟨v, d⟩, hv, he⟩ := List.mem_map.mp h
        cases he
        exact .right ((ir _ _).mp hv)
    · intro h
      cases h with
      | root hn => exact Or.inl (Or.inl ⟨hn, rfl⟩)
      | left hv => exact Or.inl (Or.inr (List.mem_map.mpr ⟨_, (il _ _).mpr hv, rfl⟩))
      | right hv => exact Or.inr (List.mem_map.mpr ⟨_, (ir _ _).mpr hv, rfl⟩)

private theorem outer {α : Type} (xs : List α) (f : α → ℕ∞) (b : ℕ) :
    xs.foldr (fun x acc => if f x ≤ acc then acc else f x) 0 ≤ (b : ℕ∞) ↔
      ∀ x ∈ xs, f x ≤ (b : ℕ∞) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.forall_mem_cons, ← ih]
    split
    · rename_i h
      exact ⟨fun h' => ⟨h.trans h', h'⟩, And.right⟩
    · rename_i h
      exact ⟨fun h' => ⟨h', (le_of_not_ge h).trans h'⟩, And.left⟩

private theorem foldRebuilds_le (xs : List (Tree × ℕ)) (f : Tree → ℕ∞) (b : ℕ) :
    xs.foldr (fun (u, c) acc => if u.Optimal then
      if (c : ℕ∞) + f u ≤ acc then (c : ℕ∞) + f u else acc else acc) ⊤ ≤
      (b : ℕ∞) ↔ ∃ p ∈ xs, p.1.Optimal ∧ (p.2 : ℕ∞) + f p.1 ≤ (b : ℕ∞) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨u, c⟩ := p
    simp only [List.foldr_cons, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    rw [← ih]
    by_cases ho : u.Optimal
    · simp only [ho, if_true, true_and]
      split
      · rename_i h
        exact ⟨Or.inl, fun ht => ht.elim id (fun hb => h.trans hb)⟩
      · rename_i h
        exact ⟨Or.inr, fun ht => ht.elim (fun hb => (le_of_not_ge h).trans hb) id⟩
    · simp [ho]

private theorem budget (v : ℕ∞) (b c : ℕ) :
    (c : ℕ∞) + v ≤ (b : ℕ∞) ↔ c ≤ b ∧ v ≤ ((b - c : ℕ) : ℕ∞) := by
  cases v using ENat.recTopCoe with
  | top => simp
  | coe v => exact_mod_cast (show c + v ≤ b ↔ c ≤ b ∧ v ≤ b - c by omega)

private theorem wins_iff (n : ℕ) (t : Tree) (b : ℕ) :
    Wins n t (b : ℤ) ↔ required n t ≤ (b : ℕ∞) := by
  induction n generalizing t b with
  | zero => simp [Wins, required]
  | succ n ih =>
    rw [Wins, required, outer]
    apply forall_congr'
    intro a
    apply imp_congr_right
    intro _
    rw [foldRebuilds_le]
    constructor
    · rintro ⟨u, c, h, ho, hN, hw⟩
      have hc : c ≤ b := by omega
      have he : ((b - c : ℕ) : ℤ) = (b : ℤ) - (c : ℤ) := by omega
      exact ⟨(u, c), (mem_rebuild _ _ _).mpr h, ho,
        (budget _ _ _).mpr ⟨hc, (ih _ _).mp (he ▸ hw)⟩⟩
    · rintro ⟨⟨u, c⟩, h, ho, hcost⟩
      obtain ⟨hc, hv⟩ := (budget _ _ _).mp hcost
      have he : ((b - c : ℕ) : ℤ) = (b : ℤ) - (c : ℤ) := by omega
      exact ⟨u, c, (mem_rebuild _ _ _).mp h, ho, by omega, he ▸ (ih _ _).mpr hv⟩

theorem OMA.solution : type_of% @OMA.S_mo_99190.main := by
  intro N K
  exact wins_iff (2 ^ K - 1) .leaf N
