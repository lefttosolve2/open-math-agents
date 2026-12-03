import OMAStatements.S_mo_119025

open Matrix Polynomial Filter OMA.S_mo_119025
open scoped Topology Asymptotics

private noncomputable def a (t : ℕ) : ℝ := 1 + 1 / ((t : ℝ) + 1)

private noncomputable def s (t : ℕ) : ℝ := 1 - 1 / ((t : ℝ) + 2)^2

private noncomputable def chain (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1+u)/2, (1-u)/2; (1-u)/2, (1+u)/2]

private lemma sBounds (t : ℕ) : 3/4 ≤ s t ∧ s t < 1 := by
  have hd : 0 < ((t : ℝ) + 2)^2 := by positivity
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hh : (4 : ℝ) ≤ ((t : ℝ) + 2)^2 := by nlinarith [sq_nonneg (t : ℝ)]
  have hle : 1 / ((t : ℝ) + 2)^2 ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) hh
  constructor
  · dsimp [s]
    linarith
  · exact sub_lt_self _ (one_div_pos.mpr hd)

private lemma chainPos (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) :
    ∀ i j, 0 < chain u i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [chain] <;> linarith

private lemma chainStochastic (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) :
    chain u ∈ rowStochastic ℝ (Fin 2) := by
  apply Matrix.mem_rowStochastic_iff_sum.mpr
  refine ⟨fun i j => (chainPos u h0 h1 i j).le, fun i => ?_⟩
  fin_cases i <;> simp [chain, Fin.sum_univ_two] <;> ring

private lemma chainSpectrum (u : ℝ) (h0 : 0 ≤ u) : SecondModulus (chain u) u := by
  have ht : (chain u).trace = 1+u := by
    simp [Matrix.trace, Fin.sum_univ_two, chain] <;> ring
  have hd : (chain u).det = u := by
    simp [Matrix.det_fin_two_of, chain] <;> ring
  refine ⟨X - C (u : ℂ), ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, ht, hd]
    simp [map_sub, map_mul, map_pow, map_add, Polynomial.C_add] <;> ring
  · constructor
    · exact ⟨(u : ℂ), by simp [Polynomial.IsRoot], by simp [Real.norm_eq_abs, abs_of_nonneg h0]⟩
    · rintro r ⟨z, hz, hzr⟩
      have hz' : z = (u : ℂ) := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hz)
      rw [hz'] at hzr
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hzr.symm.le

theorem OMA.solution : type_of% @OMA.S_mo_119025.main := by
  rintro ⟨rate, hrate, h⟩
  let x (t : ℕ) : Fin 2 → ℝ := ![a t, -a t]
  have h0 (t : ℕ) : 0 ≤ s t := le_trans (by norm_num) (sBounds t).1
  have hsmin : IsLeast (Set.range s) (3/4) := by
    refine ⟨⟨0, by norm_num [s]⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (sBounds t).1
  have hrec (t : ℕ) : x (t+1) = chain (s t) *ᵥ x t := by
    have ha : s t * a t = a (t+1) := by
      simp only [a, s, Nat.cast_add, Nat.cast_one]
      have h₁ : (t : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (t : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      <;> ring
    ext i
    fin_cases i <;> simp [x, chain, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      nlinarith only [ha]
  obtain ⟨c, hc⟩ := h 2 (fun t => chain (s t)) x s (3/4)
    (fun t => chainStochastic (s t) (h0 t) (sBounds t).2)
    (fun t => ⟨1, by decide, by simpa using chainPos (s t) (h0 t) (sBounds t).2⟩)
    (fun t => ⟨chainSpectrum (s t) (h0 t), (sBounds t).2⟩) hsmin hrec
  have ht : Tendsto (rate (3/4)) atTop (𝓝 0) := hrate _ (by norm_num : (3/4 : ℝ) ∈ Set.Ico 0 1)
  have hcx (i : Fin 2) : Tendsto (fun t => x t i) atTop (𝓝 c) := by
    have htemp := ((hc i).trans_tendsto ht).add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c))
    simpa only [sub_add_cancel, zero_add] using htemp
  have hseq : Tendsto a atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℕ => 1 / ((t : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    change Tendsto (fun t : ℕ => 1 + 1 / ((t : ℝ) + 1)) atTop (𝓝 1)
    simpa only [add_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hinv)
  have hplus : Tendsto (fun t => x t 0) atTop (𝓝 1) := hseq
  have hminus : Tendsto (fun t => x t 1) atTop (𝓝 (-1)) := hseq.neg
  have hc₀ := tendsto_nhds_unique (hcx 0) hplus
  have hc₁ := tendsto_nhds_unique (hcx 1) hminus
  linarith
