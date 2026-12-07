import OMAStatements.S_mo_343466

open OMA.S_mo_343466

private lemma finite_nat_real_le (c : ℝ) : Set.Finite {n : ℕ | (n : ℝ) ≤ c} := by
  obtain ⟨N, hN⟩ := exists_nat_ge c
  refine Set.Finite.subset (Set.finite_Iic N) ?_
  intro n hn
  have hnN : (n : ℝ) ≤ (N : ℝ) := le_trans hn hN
  exact_mod_cast hnN

private lemma finite_nat_offset_le (offset L : ℝ) :
    Set.Finite {n : ℕ | (n : ℝ) + offset ≤ L} := by
  refine (finite_nat_real_le (L - offset)).subset ?_
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  change (n : ℝ) ≤ L - offset
  linarith

private lemma finrank_weightSlice (offset L : ℝ) :
    (Module.finrank ℚ (WeightSlice offset L) : ℤ) = sliceDimension offset L := by
  classical
  have hfin : Set.Finite {n : ℕ | (n : ℝ) + offset = L} := by
    refine (finite_nat_offset_le offset L).subset ?_
    intro n hn
    exact le_of_eq hn
  haveI : Fintype {n : ℕ // (n : ℝ) + offset = L} := hfin.fintype
  unfold sliceDimension
  change (Module.finrank ℚ ({n : ℕ // (n : ℝ) + offset = L} → ℚ) : ℤ) =
    (if ∃ n : ℕ, (n : ℝ) + offset = L then 1 else 0)
  by_cases h : ∃ n : ℕ, (n : ℝ) + offset = L
  · rw [if_pos h]
    rw [Module.finrank_fintype_fun_eq_card]
    have hcard : Fintype.card {n : ℕ // (n : ℝ) + offset = L} = 1 := by
      obtain ⟨n, hn⟩ := h
      haveI : Unique {n : ℕ // (n : ℝ) + offset = L} :=
        { default := ⟨n, hn⟩
          uniq := by
            intro x
            apply Subtype.ext
            have hx : (x.1 : ℝ) + offset = L := x.2
            have hxn : (x.1 : ℝ) = (n : ℝ) := by linarith
            exact_mod_cast hxn }
      simp
    rw [hcard]
    norm_num
  · rw [if_neg h]
    rw [Module.finrank_fintype_fun_eq_card]
    haveI : IsEmpty {n : ℕ // (n : ℝ) + offset = L} := ⟨fun x => h ⟨x.1, x.2⟩⟩
    simp

private lemma sublevel_1_to_2 (L : ℝ) (hL : 0 ≤ L) (x : Chains)
    (hx : sublevel 1 L x) : sublevel 2 (2 * L) x := by
  rcases hx with ⟨hx1, hx2⟩
  constructor
  · intro n hn
    have h := hx1 n hn
    linarith
  · intro n hn
    have h := hx2 n hn
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
    by_cases hL1 : 1 ≤ L
    · linarith
    · have hLlt : L < 1 := lt_of_not_ge hL1
      linarith

private lemma sublevel_2_to_1 (L : ℝ) (_hL : 0 ≤ L) (x : Chains)
    (hx : sublevel 2 L x) : sublevel 1 (2 * L) x := by
  rcases hx with ⟨hx1, hx2⟩
  constructor
  · intro n hn
    have h := hx1 n hn
    linarith
  · intro n hn
    have h := hx2 n hn
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
    linarith

private lemma exists_sublevel (x : Chains) :
    ∃ L : ℝ, 0 ≤ L ∧ sublevel 1 L x ∧ sublevel 2 L x := by
  classical
  let N : ℕ := max (x.1.support.sup id) (x.2.support.sup id)
  let L : ℝ := (N : ℝ) + 2
  refine ⟨L, ?_, ?_, ?_⟩
  · dsimp [L]
    have hN : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.zero_le N
    linarith
  · constructor
    · intro n hn
      have hnN : n ≤ N := by
        have h1 : n ≤ x.1.support.sup id := Finset.le_sup (f := id) hn
        dsimp [N]
        exact le_trans h1 (le_max_left _ _)
      have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      dsimp [L]
      linarith
    · intro n hn
      have hnN : n ≤ N := by
        have h1 : n ≤ x.2.support.sup id := Finset.le_sup (f := id) hn
        dsimp [N]
        exact le_trans h1 (le_max_right _ _)
      have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      dsimp [L]
      linarith
  · constructor
    · intro n hn
      have hnN : n ≤ N := by
        have h1 : n ≤ x.1.support.sup id := Finset.le_sup (f := id) hn
        dsimp [N]
        exact le_trans h1 (le_max_left _ _)
      have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      dsimp [L]
      linarith
    · intro n hn
      have hnN : n ≤ N := by
        have h1 : n ≤ x.2.support.sup id := Finset.le_sup (f := id) hn
        dsimp [N]
        exact le_trans h1 (le_max_right _ _)
      have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      dsimp [L]
      linarith

private lemma sliceDimension_diff_two (L : ℝ) :
    sliceDimension 1 L - sliceDimension 2 L =
      if L = 1 then 1 else 0 := by
  classical
  unfold sliceDimension
  by_cases hL : L = 1
  · subst L
    have h1 : (∃ n : ℕ, (n : ℝ) + 1 = 1) := ⟨0, by norm_num⟩
    have h2 : ¬ (∃ n : ℕ, (n : ℝ) + 2 = 1) := by
      rintro ⟨n, hn⟩
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
      linarith
    rw [if_pos h1, if_neg h2]
    norm_num
  · have hiff : (∃ n : ℕ, (n : ℝ) + 1 = L) ↔
        (∃ n : ℕ, (n : ℝ) + 2 = L) := by
      constructor
      · rintro ⟨n, hn⟩
        cases n with
        | zero =>
            norm_num at hn
            exact absurd hn.symm hL
        | succ k =>
            refine ⟨k, ?_⟩
            push_cast at hn ⊢
            linarith
      · rintro ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        push_cast at hn ⊢
        linarith
    by_cases h1 : ∃ n : ℕ, (n : ℝ) + 1 = L
    · rw [if_pos h1, if_pos (hiff.mp h1), if_neg hL]
      norm_num
    · have h2 : ¬ ∃ n : ℕ, (n : ℝ) + 2 = L := by
        intro h2
        exact h1 (hiff.mpr h2)
      rw [if_neg h1, if_neg h2, if_neg hL]
      norm_num

private lemma series_one_eq (s : ℂ) : series 1 s = 0 := by
  simp [series]

private lemma series_two_eq (s : ℂ) : series 2 s = Complex.exp (-s) := by
  unfold series
  let coeff : ℝ → ℂ := fun L =>
    ((sliceDimension 1 L - sliceDimension 2 L : ℤ) : ℂ) *
      Complex.exp (-((L : ℝ) : ℂ) * s)
  have hsingle : (∑' L : ℝ, coeff L) = coeff 1 := by
    refine tsum_eq_single (b := (1 : ℝ)) ?_
    intro L hL
    have hc : sliceDimension 1 L - sliceDimension 2 L = 0 := by
      rw [sliceDimension_diff_two]
      simp [hL]
    have hcC : ((sliceDimension 1 L : ℤ) : ℂ) - ((sliceDimension 2 L : ℤ) : ℂ) = 0 := by
      rw [← Int.cast_sub, hc, Int.cast_zero]
    simp only [coeff]
    rw [Int.cast_sub, hcC]
    simp
  change (∑' L : ℝ, coeff L) = Complex.exp (-s)
  rw [hsingle]
  have hc1 : ((sliceDimension 1 (1:ℝ) - sliceDimension 2 (1:ℝ) : ℤ) : ℂ) = 1 := by
    rw [sliceDimension_diff_two]
    norm_num
  simp only [coeff]
  rw [hc1]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_343466.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro offset L
    exact finrank_weightSlice offset L
  · intro L hL x hx
    exact sublevel_1_to_2 L hL x hx
  · intro L hL x hx
    exact sublevel_2_to_1 L hL x hx
  · intro L _hL j
    exact finite_nat_offset_le j L
  · intro x
    exact exists_sublevel x
  · refine ⟨fun _ => 0, fun s => Complex.exp (-s), ?_, ?_, ?_, ?_⟩
    · exact differentiable_const 0
    · exact Complex.differentiable_exp.comp (differentiable_id.neg)
    · intro s
      constructor
      · simpa using series_one_eq s
      · simpa using series_two_eq s
    · simpa using (zero_ne_one : (0 : ℂ) ≠ 1)
