import OMAStatements.S_mo_343466

open OMA.S_mo_343466

theorem OMA.solution : type_of% @OMA.S_mo_343466.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => 0, fun s => Complex.exp (-s), ?_, ?_, ?_, ?_⟩
  · intro offset L
    let I := {n : ℕ // (n : ℝ) + offset = L}
    have : Subsingleton I := ⟨by
      intro a b
      apply Subtype.ext
      exact_mod_cast (show (a.val : ℝ) = (b.val : ℝ) by
        have ha := a.property
        have hb := b.property
        linarith)⟩
    let : Fintype I := Fintype.ofFinite I
    have hf : Module.finrank ℚ (WeightSlice offset L) = Fintype.card I :=
      Module.finrank_fintype_fun_eq_card ℚ
    rw [hf]
    unfold sliceDimension
    split_ifs with h
    · obtain ⟨n, hn⟩ := h
      let : Unique I := ⟨⟨⟨n, hn⟩⟩, fun _ => Subsingleton.elim _ _⟩
      simp
    · have : IsEmpty I := ⟨fun n => h ⟨n.val, n.property⟩⟩
      simp
  · intro L hL x h
    refine ⟨?_, ?_⟩
    · intro n hn
      have := h.1 n hn
      linarith
    · intro n hn
      have hb := h.2 n hn
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  · intro L hL x h
    refine ⟨?_, ?_⟩
    · intro n hn
      have := h.1 n hn
      linarith
    · intro n hn
      have := h.2 n hn
      linarith
  · intro L hL j
    obtain ⟨N, hN⟩ := exists_nat_gt (L - j)
    refine (Set.finite_lt_nat N).subset ?_
    intro n hn
    change (n : ℝ) + j ≤ L at hn
    exact_mod_cast (show (n : ℝ) < N by linarith)
  · intro x
    let N := ((x.1.support ∪ x.2.support).sup id)
    refine ⟨(N : ℝ) + 2, by positivity, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro n hn
      have hb : n ≤ N := Finset.le_sup (f := id) (Finset.mem_union_left _ hn)
      exact add_le_add (by exact_mod_cast hb) (by norm_num)
    · intro n hn
      have hb : n ≤ N := Finset.le_sup (f := id) (Finset.mem_union_right _ hn)
      exact add_le_add (by exact_mod_cast hb) (by norm_num)
    · intro n hn
      have hb : n ≤ N := Finset.le_sup (f := id) (Finset.mem_union_left _ hn)
      exact add_le_add (by exact_mod_cast hb) (by norm_num)
    · intro n hn
      have hb : n ≤ N := Finset.le_sup (f := id) (Finset.mem_union_right _ hn)
      exact add_le_add (by exact_mod_cast hb) le_rfl
  · fun_prop
  · fun_prop
  · intro s
    constructor
    · simp [series]
    · unfold series
      rw [tsum_eq_single (1 : ℝ)]
      · have h2 : ¬ ∃ n : ℕ, (n : ℝ) + 2 = 1 := by
          rintro ⟨n, hn⟩
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        simp [sliceDimension, h2]
      · intro L hL
        have h : (∃ n : ℕ, (n : ℝ) + 1 = L) ↔
            (∃ n : ℕ, (n : ℝ) + 2 = L) := by
          constructor
          · rintro ⟨n, hn⟩
            cases n with
            | zero =>
              exact (hL (by simpa using hn.symm)).elim
            | succ n =>
              exact ⟨n, by push_cast at hn; linarith⟩
          · rintro ⟨n, hn⟩
            exact ⟨n + 1, by push_cast; linarith⟩
        simp [sliceDimension, h]
  · simp
