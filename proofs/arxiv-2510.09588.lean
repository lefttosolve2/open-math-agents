import OMAStatements.S_arxiv_2510_09588
import Mathlib

/-!
By induction `inv (n + 2) = (3 ^ (n + 2), 3 ^ n + 2)`: the base case is a computation and the step is one
application of `tripleCover 2 0`. The five identities follow by substitution. For the limit,
`3 ^ (n + 2) / (3 ^ n + 2) = 9 - 18 / (3 ^ n + 2)` and `3 ^ n + 2` tends to infinity.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_09588.main := by
  have key : ∀ n : ℕ, OMA.S_arxiv_2510_09588.inv (n + 2) = ((3 : ℤ) ^ (n + 2), 3 ^ n + 2) := by
    intro n
    induction n with
    | zero => decide
    | succ k ih =>
      show OMA.S_arxiv_2510_09588.tripleCover 2 0 (OMA.S_arxiv_2510_09588.inv (k + 2)) = _
      rw [ih]
      refine Prod.ext ?_ ?_ <;> simp only [OMA.S_arxiv_2510_09588.tripleCover] <;> ring
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hk := key k
    have e1 : k + 2 - 2 = k := by omega
    have e2 : k + 2 - 1 = k + 1 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [hk]
    · simp only [hk, e1]
    · simp only [OMA.S_arxiv_2510_09588.invS, hk, OMA.S_arxiv_2510_09588.tripleCover]
      ring
    · simp only [OMA.S_arxiv_2510_09588.invS, hk, OMA.S_arxiv_2510_09588.tripleCover, e2]
      ring
    · simp only [hk]
      ring
  · rw [← Filter.tendsto_add_atTop_iff_nat 2]
    have h1 : Filter.Tendsto (fun n : ℕ => (3 : ℝ) ^ n + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have h2 : Filter.Tendsto (fun n : ℕ => (18 : ℝ) / ((3 : ℝ) ^ n + 2)) Filter.atTop (nhds 0) :=
      h1.const_div_atTop 18
    have h3 : Filter.Tendsto (fun n : ℕ => (9 : ℝ) - 18 / ((3 : ℝ) ^ n + 2)) Filter.atTop
        (nhds (9 - 0)) := tendsto_const_nhds.sub h2
    rw [sub_zero] at h3
    refine h3.congr fun n => ?_
    have hpos : (3 : ℝ) ^ n + 2 ≠ 0 := by positivity
    simp only [key n]
    push_cast
    rw [eq_div_iff hpos, sub_mul, div_mul_cancel₀ _ hpos]
    ring
