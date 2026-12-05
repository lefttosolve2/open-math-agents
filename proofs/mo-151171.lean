import OMAStatements.S_mo_151171
import Mathlib

-- The statement is false as formalized: B = Set.univ, k = 1 is an asymptotic basis of order 1,
-- but its representation count is at most 2 for every n, while c * log n tends to infinity.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151171.main) := by
  intro h
  have hbasis : OMA.S_mo_151171.IsAsymptoticAddBasis Set.univ 1 := by
    unfold OMA.S_mo_151171.IsAsymptoticAddBasis
    exact Filter.Eventually.of_forall
      (fun n => ⟨fun _ => n, fun _ => Set.mem_univ _, by simp⟩)
  obtain ⟨c, hc, hfreq⟩ := h Set.univ 1 hbasis
  have hcount : ∀ n : ℕ, OMA.S_mo_151171.representationCount Set.univ 1 n ≤ 2 := by
    intro n
    unfold OMA.S_mo_151171.representationCount
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : {f : Fin 0 → ℕ | Monotone f ∧ Set.range f ⊆ Set.univ ∧ ∑ i, f i = n}.ncard ≤ 1 :=
      Set.ncard_le_one_of_subsingleton _
    have h1 : {f : Fin 1 → ℕ | Monotone f ∧ Set.range f ⊆ Set.univ ∧ ∑ i, f i = n}.ncard ≤ 1 := by
      have hsub : {f : Fin 1 → ℕ | Monotone f ∧ Set.range f ⊆ Set.univ ∧ ∑ i, f i = n} ⊆
          {fun _ => n} := by
        intro f hf
        obtain ⟨-, -, hsum⟩ := hf
        rw [Set.mem_singleton_iff]
        funext i
        rw [Fin.sum_univ_one] at hsum
        rw [Subsingleton.elim i 0]
        exact hsum
      calc {f : Fin 1 → ℕ | Monotone f ∧ Set.range f ⊆ Set.univ ∧ ∑ i, f i = n}.ncard
          ≤ ({fun _ => n} : Set (Fin 1 → ℕ)).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_singleton _)
        _ = 1 := Set.ncard_singleton _
    omega
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 / c < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (2 / c)
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev).exists
  have hle : (OMA.S_mo_151171.representationCount Set.univ 1 n : ℝ) ≤ 2 := by
    exact_mod_cast hcount n
  have hgt : 2 < c * Real.log (n : ℝ) := by
    rw [div_lt_iff₀ hc] at hn2
    linarith
  linarith
