import OMAReductions.R_Erdos1029_erdos_1029_R3

-- Reduction Erdos1029.erdos_1029.R3.H1.R2 of step Erdos1029.erdos_1029.R3.H1
-- Credit: @thehalvo

/-! A statistical criterion for growth of consecutive Ramsey numbers.

The first condition allows a sparse set of exceptions of arbitrary size.
The second requires only a comparison with one forward average at each index.
The window may depend on the index, and there is no pointwise comparison
between consecutive values.
-/

namespace OMA.R_Erdos1029_erdos_1029_R3_H1_R2

open Filter Finset SimpleGraph
open scoped Topology

/-- The average shortfall below a fixed level above the fourth root of two tends to zero. -/
def H1 : Prop :=
  ∃ c : ℝ, Real.sqrt (Real.sqrt 2) < c ∧
    Tendsto (fun N : ℕ =>
      (∑ j ∈ range N, max (c - (classicalRamsey (j+1) j : ℝ) /
        (classicalRamsey j j : ℝ)) 0) / (N : ℝ)) atTop (𝓝 0)

/-- Uniform access to a forward interval of comparable length on which
the average ratio does not appreciably exceed the initial ratio. -/
def H2 : Prop :=
  let a := fun j : ℕ => (classicalRamsey (j+1) j : ℝ) / (classicalRamsey j j : ℝ)
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ C * m ∧ m ≤ n ∧
      ∑ j ∈ Ico n (n + m), a j ≤ (m : ℝ) * (a n + ε)

/-- The positive part of the shortfall on any window is bounded by the
total shortfall. The mean bound then controls the value at the left endpoint. -/
lemma window (a : ℕ → ℝ) (c ε : ℝ) (n m : ℕ) (hm : m ≤ n)
    (hmean : ∑ j ∈ Ico n (n + m), a j ≤ (m : ℝ) * (a n + ε)) :
    (m : ℝ) * (c - (a n + ε)) ≤ ∑ j ∈ range (2*n), max (c - a j) 0 := by
  have hsub : Ico n (n+m) ⊆ range (2*n) := by
    intro j hj
    have hj' := (mem_Ico.mp hj).2
    exact mem_range.mpr (by omega)
  calc
    (m : ℝ) * (c - (a n + ε)) ≤ ∑ j ∈ Ico n (n+m), (c - a j) := by
      rw [sum_sub_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
        nsmul_eq_mul, mul_sub]
      exact sub_le_sub_left hmean _
    _ ≤ ∑ j ∈ Ico n (n+m), max (c - a j) 0 := sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ ∑ j ∈ range (2*n), max (c - a j) 0 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_right _ _)

/-- A quantitative one sided Tauberian argument. No convergence or
boundedness of the original sequence is assumed. -/
lemma statistical_lower (a : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun N : ℕ => (∑ j ∈ range N, max (c - a j) 0) / (N : ℝ))
      atTop (𝓝 0))
    (hloc : ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ C * m ∧ m ≤ n ∧
        ∑ j ∈ Ico n (n + m), a j ≤ (m : ℝ) * (a n + ε))
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, c - 2 * ε ≤ a n := by
  obtain ⟨C,hC,hwin⟩ := hloc ε he
  have hCp : 0 < (C : ℝ) := by exact_mod_cast hC
  have hsmall := h.eventually (gt_mem_nhds (show 0 < ε / (2 * (C : ℝ)) by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hsmall
  filter_upwards [hwin, eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hnN hn1
  obtain ⟨m,hnm,hm,hmean⟩ := hn
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hmp : 0 < (m : ℝ) := by
    have hpos : 0 < m := Nat.pos_of_ne_zero (by intro hz; rw [hz, mul_zero] at hnm; omega)
    exact_mod_cast hpos
  have heq : (n : ℝ) ≤ (C : ℝ) * (m : ℝ) := by exact_mod_cast hnm
  have ht : (∑ j ∈ range (2*n), max (c - a j) 0) / ((2*n : ℕ) : ℝ) <
      ε / (2 * (C : ℝ)) := hN (2*n) (by omega)
  push_cast at ht
  have hu : (m : ℝ) * (c - (a n + ε)) < (m : ℝ) * ε := by
    calc
      _ ≤ _ := window a c ε n m hm hmean
      _ < ε / (2 * (C : ℝ)) * (2 * (n : ℝ)) := (div_lt_iff₀ (by positivity)).mp ht
      _ ≤ ε / (2 * (C : ℝ)) * (2 * ((C : ℝ) * (m : ℝ))) := by gcongr
      _ = _ := by field_simp
  linarith only [(mul_lt_mul_iff_right₀ hmp).mp hu]

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R3.H1 := by
  rintro ⟨c,hc,h⟩ hloc
  let t := Real.sqrt (Real.sqrt 2)
  let a := fun j : ℕ => (classicalRamsey (j+1) j : ℝ) / (classicalRamsey j j : ℝ)
  let ε := (c - t) / 4
  have ht : t < c := hc
  have he : 0 < ε := by unfold ε; linarith
  refine ⟨(c - t) / 2, by linarith, ?_⟩
  filter_upwards [statistical_lower a c h hloc ε he, eventually_ge_atTop 1] with n hn hn1
  have hr : 0 < (classicalRamsey n n : ℝ) := by
    have hb := OMA.R_Erdos1029_erdos_1029_R3.le_classicalRamsey_diag hn1
    exact_mod_cast (lt_of_lt_of_le (show 0 < n from hn1) hb)
  apply (le_div_iff₀ hr).mp
  change t + (c - t) / 2 ≤ a n
  unfold ε at hn
  linarith only [hn]

end OMA.R_Erdos1029_erdos_1029_R3_H1_R2

