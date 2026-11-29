import OMAReductions.R_Erdos1221_erdos_1221_parts_i_R1

-- Step Erdos1221.erdos_1221.parts.i.R1.H1: hypothesis H1 of reduction Erdos1221.erdos_1221.parts.i.R1
-- Credit: @rubencampanacho

open Filter Erdos1221
open scoped ENNReal

private lemma pts_fract_eq (a : ℕ → ℝ) (n : ℕ) :
    pts (fun k => Int.fract (a k)) n = pts a n := by
  ext j
  exact Int.fract_fract (a j)

private lemma rSpan_fract_eq (a : ℕ → ℝ) (n r i : ℕ) :
    rSpan (fun k => Int.fract (a k)) n r i = rSpan a n r i := by
  simp only [rSpan, unrolled, sortedPoint, pts_fract_eq]

private lemma maxSpan_fract_eq (a : ℕ → ℝ) (n r : ℕ) :
    maxSpan (fun k => Int.fract (a k)) n r = maxSpan a n r := by
  simp only [maxSpan, rSpan_fract_eq]

theorem OMA.solution : OMA.R_Erdos1221_erdos_1221_parts_i_R1.H1 := by
  intro hH2 K
  let M : ℕ := ⌈K⌉₊
  obtain ⟨R, hR⟩ := hH2 M
  rw [eventually_atTop]
  refine ⟨R, fun r hr => ?_⟩
  have hlt_real : (r : ℝ) + K < ((r + M + 1 : ℕ) : ℝ) := by
    have hK : K ≤ (M : ℝ) := Nat.le_ceil K
    push_cast
    linarith
  have hpos_real : (0 : ℝ) < ((r + M + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < r + M + 1)
  have hlt : ENNReal.ofReal ((r : ℝ) + K) < ENNReal.ofReal ((r + M + 1 : ℕ) : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff hpos_real).mpr hlt_real
  refine lt_of_lt_of_le hlt ?_
  unfold bigLambda
  refine le_iInf fun a => le_iInf fun ha => ?_
  let a' : ℕ → ℝ := fun k => Int.fract (a k)
  have ha'_range : ∀ k, 0 ≤ a' k ∧ a' k < 1 :=
    fun k => ⟨Int.fract_nonneg (a k), Int.fract_lt_one (a k)⟩
  have hfreq : ∃ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((r + M + 1 : ℕ) : ℝ) ≤
        ENNReal.ofReal ((n : ℝ) * maxSpan a n r) := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hnN, i, hspan⟩ := hR r hr a' ha'_range ha N
    refine ⟨n, hnN, ENNReal.ofReal_le_ofReal ?_⟩
    have hle_max : rSpan a' n r i ≤ maxSpan a' n r := by
      unfold maxSpan
      exact le_ciSup (f := fun j : Fin n => rSpan a' n r j) (Set.finite_range _).bddAbove i
    rw [maxSpan_fract_eq] at hle_max
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact hspan.trans (mul_le_mul_of_nonneg_left hle_max hn0)
  exact le_limsup_of_frequently_le hfreq (by isBoundedDefault)
