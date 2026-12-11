import OMAStatements.S_oeis_a080070

/-!
The first tree in each nonempty forest is a leaf. A symmetric forest must
have a matching terminal leaf, and deleting both leaves preserves symmetry.
The finite certificate handles indices through 512. The two remaining cases
separate an interior with one tree from an interior with multiple trees.
-/

namespace OMA.R_oeis_a080070_R2

open OMA.S_oeis_a080070

private def flipWord (w : List Bool) : List Bool := (w.map not).reverse

private theorem append_word (s t : BT) : (s.fappend t).word = s.word ++ t.word := by
  induction s with
  | leaf => simp [BT.fappend, BT.word]
  | node l r _ ih => simp [BT.fappend, BT.word, ih, List.append_assoc]

private theorem refl_word (t : BT) : t.refl.word = flipWord t.word := by
  induction t with
  | leaf => simp [BT.refl, BT.word, flipWord]
  | node l r hl hr =>
    simp [BT.refl, BT.word, append_word, hl, hr, flipWord, List.reverse_append, List.append_assoc]

private theorem append_empty (t : BT) : t.fappend .leaf = t := by
  induction t with
  | leaf => rfl
  | node l r _ ih => simp [BT.fappend, ih]

private theorem append_assoc (r s t : BT) : (r.fappend s).fappend t = r.fappend (s.fappend t) := by
  induction r with
  | leaf => rfl
  | node l r _ ih => simp [BT.fappend, ih]

private theorem refl_append (s t : BT) : (s.fappend t).refl = t.refl.fappend s.refl := by
  induction s with
  | leaf => simp [BT.fappend, BT.refl, append_empty]
  | node l r _ ih => simp [BT.fappend, BT.refl, ih, append_assoc]

private theorem refl_refl (t : BT) : t.refl.refl = t := by
  induction t with
  | leaf => rfl
  | node l r hl hr => simp [BT.refl, BT.fappend, refl_append, hl, hr]

private theorem mirror_length (t : BT) : t.mirror.word.length = t.word.length := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    simp only [BT.mirror, BT.word, List.length_cons, List.length_append, hl, hr]
    omega

private theorem refl_length (t : BT) : t.refl.word.length = t.word.length := by
  simp [refl_word, flipWord]

private def next (t : BT) : BT := BT.node .leaf t.refl.mirror

private theorem seq_length (n : ℕ) : (seqT n).word.length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (next (seqT n)).word.length = _
    simp only [next, BT.word, List.length_append, List.length_cons, List.length_nil,
      mirror_length, refl_length, ih]
    omega

private def middle (n : ℕ) : BT := (seqT n).refl.mirror.refl

private def symmetric (t : BT) : Prop := flipWord t.word = t.word

private def reflInto : BT → BT → BT
  | .leaf, z => z
  | .node l r, z => reflInto r (.node (reflInto l .leaf) z)

private theorem reflInto_spec (t z : BT) : reflInto t z = t.refl.fappend z := by
  induction t generalizing z with
  | leaf => rfl
  | node l r hl hr =>
    simp only [reflInto, hl, append_empty, hr, BT.refl, append_assoc, BT.fappend]

private def wordInto : BT → List Bool → List Bool
  | .leaf, z => z
  | .node l r, z => true :: wordInto l (false :: wordInto r z)

private theorem wordInto_spec (t : BT) (z : List Bool) : wordInto t z = t.word ++ z := by
  induction t generalizing z with
  | leaf => rfl
  | node l r hl hr => simp [wordInto, BT.word, hl, hr, List.append_assoc]

private def good (n : ℕ) (t u : BT) : Bool :=
  (wordInto u [] == wordInto t []) == decide (n ∈ ({0, 1, 2, 4} : Finset ℕ))

private theorem good_spec (n : ℕ) (t : BT) (h : good n t (reflInto t .leaf) = true) :
    symmetric t ↔ n ∈ ({0, 1, 2, 4} : Finset ℕ) := by
  have he : (flipWord t.word == t.word) = decide (n ∈ ({0, 1, 2, 4} : Finset ℕ)) := by
    simpa only [good, reflInto_spec, append_empty, wordInto_spec, List.append_nil, refl_word] using
      (beq_iff_eq.mp h)
  exact ⟨fun hs => of_decide_eq_true (he.symm.trans (beq_iff_eq.mpr hs)),
    fun hm => beq_iff_eq.mp (he.trans (decide_eq_true hm))⟩

private def check : ℕ → ℕ → BT → Bool
  | 0, _, _ => true
  | k + 1, n, t =>
    let u := reflInto t .leaf
    good n t u && check k (n + 1) (.node .leaf u.mirror)

private theorem check_sound {k n m : ℕ} (h : check k n (seqT n) = true)
    (hl : n ≤ m) (hu : m < n + k) : symmetric (seqT m) ↔ m ∈ ({0, 1, 2, 4} : Finset ℕ) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    have hc : good n (seqT n) (reflInto (seqT n) .leaf) = true ∧
        check k (n + 1) (seqT (n + 1)) = true := by
      let t := seqT n
      let u := reflInto t .leaf
      change (good n t u && check k (n + 1) (.node .leaf u.mirror)) = true at h
      have hh := Bool.and_eq_true_iff.mp h
      have he : BT.node .leaf u.mirror = seqT (n + 1) := by
        change BT.node .leaf (reflInto (seqT n) .leaf).mirror = _
        simp only [reflInto_spec, append_empty, seqT, BT.mirror]
      exact ⟨hh.1, he ▸ hh.2⟩
    by_cases he : n = m
    · subst m
      exact good_spec n (seqT n) hc.1
    · exact ih hc.2 (by omega) (by omega)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
private theorem checked : check 513 0 .leaf = true := by decide +kernel

private theorem small (n : ℕ) (hn : n ≤ 512) :
    symmetric (seqT n) ↔ n ∈ ({0, 1, 2, 4} : Finset ℕ) :=
  check_sound checked (by omega : 0 ≤ n) (by omega)

private theorem remove_leaves {n : ℕ} (hn : 1 < n) (h : symmetric (seqT (n + 1))) :
    ∃ r : BT, middle n = .node .leaf r ∧ r ≠ .leaf ∧ symmetric r := by
  let g := (seqT n).refl.mirror
  have hlen : g.word.length = 2 * n := (mirror_length _).trans ((refl_length _).trans (seq_length _))
  have hw : g.refl.word ++ [true, false] = [true, false] ++ g.word := by
    change flipWord (BT.node .leaf g).word = (BT.node .leaf g).word at h
    rw [← refl_word] at h
    simpa [BT.refl, BT.word, append_word] using h
  cases he : g.refl with
  | leaf =>
    rw [he] at hw
    have hlen' := congrArg List.length hw
    simp [BT.word, hlen] at hlen'
    omega
  | node l r =>
    cases l with
    | leaf =>
      have h₁ : r.word ++ [true, false] = g.word := by
        have hh := hw
        rw [he] at hh
        simpa [BT.word, List.append_assoc] using hh
      have h₂ : g.word = r.refl.word ++ [true, false] := by
        have hg : g = (BT.node .leaf r).refl := by rw [← he, refl_refl]
        rw [hg]
        simp [BT.refl, BT.word, append_word]
      have hs : r.word = r.refl.word := List.append_cancel_right (h₁.trans h₂)
      have hr : r ≠ .leaf := by
        intro hr
        subst r
        have ht := congrArg List.length h₁
        simp [BT.word, hlen] at ht
        omega
      exact ⟨r, he, hr, by rw [symmetric, ← refl_word, hs]⟩
    | node l r' =>
      rw [he] at hw
      simp [BT.word, List.append_assoc] at hw

/-- The remaining interiors consisting of a single tree. -/
def H1 : Prop := ∀ n : ℕ, 512 < n + 1 → ∀ l : BT,
  middle n = .node .leaf (.node l .leaf) → ¬ symmetric (.node l .leaf)

/-- The remaining interiors with more than one tree. -/
def H2 : Prop := ∀ n : ℕ, 512 < n + 1 → ∀ l r : BT, r ≠ .leaf →
  middle n = .node .leaf (.node l r) → ¬ symmetric (.node l r)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080070.main := by
  intro single multiple n
  change symmetric (seqT n) ↔ _
  by_cases hn : n ≤ 512
  · exact small n hn
  have hnot : n ∉ ({0, 1, 2, 4} : Finset ℕ) := by simp; omega
  refine ⟨fun hs => ?_, fun hm => (hnot hm).elim⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, he, hr, hsym⟩ := remove_leaves (by omega : 1 < k) hs
  exfalso
  cases r with
  | leaf => exact hr rfl
  | node l r =>
    by_cases hr : r = .leaf
    · subst r
      exact single k (by omega) l he hsym
    · exact multiple k (by omega) l r hr he hsym

end OMA.R_oeis_a080070_R2
