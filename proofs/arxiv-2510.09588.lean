import OMAStatements.S_arxiv_2510_09588

-- Problem: On a sequence of singular ball quotient surfaces on the line K^2 = 9 chi - 18 (invariants)
-- Upstream: formal-conjectures statements/arxiv-2510.09588.lean:0 (declaration OMA.S_arxiv_2510_09588.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- By induction, inv (m + 2) = (3 ^ (m + 2), 3 ^ m + 2); everything else is arithmetic, and the
-- ratio is 9 / (1 + 2 / 3 ^ m), which tends to 9.

open OMA.S_arxiv_2510_09588 in
theorem OMA.key (m : ℕ) : inv (m + 2) = ((3 : ℤ) ^ (m + 2), (3 : ℤ) ^ m + 2) := by
  induction m with
  | zero => simp [inv, tripleCover]
  | succ m ih =>
    rw [show m + 1 + 2 = m + 3 from rfl, inv, ih]
    simp only [tripleCover]
    refine Prod.ext ?_ ?_ <;> simp <;> ring

open OMA.S_arxiv_2510_09588 Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_09588.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hk := OMA.key m
    have e1 : m + 2 - 2 = m := by omega
    have e2 : m + 2 - 1 = m + 1 := by omega
    simp only [invS, tripleCover, hk, e1, e2]
    refine ⟨trivial, trivial, ?_, ?_, ?_⟩ <;> ring
  · rw [← tendsto_add_atTop_iff_nat 2]
    have h : ∀ m : ℕ, ((inv (m + 2)).1 : ℝ) / ((inv (m + 2)).2 : ℝ) =
        9 / (1 + 2 * (1 / 3 : ℝ) ^ m) := by
      intro m
      rw [OMA.key]
      push_cast
      have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
      rw [one_div, inv_pow]
      field_simp
      ring
    have h0 : Tendsto (fun m : ℕ => (1 / 3 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim := (tendsto_const_nhds (x := (9 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add (h0.const_mul 2)) (by norm_num)
    have e : (9 : ℝ) / (1 + 2 * 0) = 9 := by norm_num
    rw [e] at hlim
    exact hlim.congr fun m => (h m).symm
