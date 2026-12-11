import OMAStatements.S_oeis_a007782

-- Reduction oeis-a007782.R1 of A007782: Number of factors in the infinite word formed by the Kolakoski sequence A000002.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a007782_R1

open Filter Topology OMA.S_oeis_a007782

/-- Dekking's language characterization. The finite derivative takes run lengths and
deletes a boundary run of length one. A word is smooth when every iterate is binary. -/
def H1 : Prop :=
  let derivative : List ℕ → List ℕ := fun w =>
    let lengths := (w.splitBy (· == ·)).map List.length
    (lengths.zipIdx.filter fun (len, i) =>
      !(len == 1 && (i == 0 || i + 1 == lengths.length))).map Prod.fst
  ∀ w : List ℕ,
    (∃ i n : ℕ, w = (List.range n).map fun t => kol (i + t)) ↔
      ∀ k, ∀ x ∈ (derivative^[k]) w, x = 1 ∨ x = 2

/-- The independent enumeration problem for finite smooth words over `{1, 2}`. -/
def H2 : Prop :=
  let derivative : List ℕ → List ℕ := fun w =>
    let lengths := (w.splitBy (· == ·)).map List.length
    (lengths.zipIdx.filter fun (len, i) =>
      !(len == 1 && (i == 0 || i + 1 == lengths.length))).map Prod.fst
  let count := fun n : ℕ => Set.ncard {w : List ℕ |
    w.length = n ∧ ∀ k, ∀ x ∈ (derivative^[k]) w, x = 1 ∨ x = 2}
  let α := Real.log 3 / Real.log (3 / 2)
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ α ≤ (count n : ℝ) ∧ (count n : ℝ) ≤ C * (n : ℝ) ^ α

private theorem log_scaled_power_limit {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Tendsto (fun n : ℕ => Real.log (c * (n : ℝ) ^ α) / Real.log n) atTop (𝓝 α) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (hlog.const_div_atTop (Real.log c)).add_const α
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn'
  have hlog₀ := (Real.log_pos hn').ne'
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hn₀ α).ne', Real.log_rpow hn₀,
    add_div, mul_div_assoc, div_self hlog₀, mul_one]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007782.main := by
  intro hLanguage hGrowth
  let derivative : List ℕ → List ℕ := fun w =>
    let lengths := (w.splitBy (· == ·)).map List.length
    (lengths.zipIdx.filter fun (len, i) =>
      !(len == 1 && (i == 0 || i + 1 == lengths.length))).map Prod.fst
  let count := fun n : ℕ => Set.ncard {w : List ℕ |
    w.length = n ∧ ∀ k, ∀ x ∈ (derivative^[k]) w, x = 1 ∨ x = 2}
  have hCount (n : ℕ) : a n = count n := by
    unfold a count
    congr 1
    ext w
    change (∃ i : ℕ, w = (List.range n).map fun t => kol (i + t)) ↔
      w.length = n ∧ (∀ k, ∀ x ∈ (derivative^[k]) w, x = 1 ∨ x = 2)
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨by simp, (hLanguage _).mp ⟨i, n, rfl⟩⟩
    · rintro ⟨hw, hs⟩
      obtain ⟨i, m, hm⟩ := (hLanguage w).mpr hs
      have hlen : w.length = m := by simp [hm]
      exact ⟨i, (hw.symm.trans hlen) ▸ hm⟩
  rcases hGrowth with ⟨c, C, hc, hC, hBounds⟩
  let α := Real.log 3 / Real.log (3 / 2)
  change Tendsto (fun n : ℕ => Real.log (a n) / Real.log n) atTop (𝓝 α)
  have hevent : ∀ᶠ n : ℕ in atTop,
      Real.log (c * (n : ℝ) ^ α) / Real.log n ≤ Real.log (a n) / Real.log n ∧
        Real.log (a n) / Real.log n ≤ Real.log (C * (n : ℝ) ^ α) / Real.log n := by
    filter_upwards [hBounds, eventually_ge_atTop (2 : ℕ)] with n h hn
    change c * (n : ℝ) ^ α ≤ (count n : ℝ) ∧ (count n : ℝ) ≤ C * (n : ℝ) ^ α at h
    rw [← hCount n] at h
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlo := mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans hn') α)
    have hlog := (Real.log_pos hn').le
    exact ⟨div_le_div_of_nonneg_right (Real.log_le_log hlo h.1) hlog,
      div_le_div_of_nonneg_right (Real.log_le_log (hlo.trans_le h.1) h.2) hlog⟩
  exact (log_scaled_power_limit hc α).squeeze' (log_scaled_power_limit hC α)
    (hevent.mono fun _ h => h.1) (hevent.mono fun _ h => h.2)

end OMA.R_oeis_a007782_R1
