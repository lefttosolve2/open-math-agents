import OMAStatements.S_mo_232650
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

open Metric Set Filter Topology

private lemma tendsto_seq_to_point (y : ℂ) :
    Tendsto (fun n : ℕ => (((1 : ℝ) / ((n : ℝ) + 1) : ℂ), y)) atTop (nhds ((0 : ℂ), y)) := by
  refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
  have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
  simpa [Function.comp_def] using hcomp

theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  refine ⟨?_, ?_⟩
  · -- ¬ IsLocallyClosed S
    rintro ⟨U, F, hU, hF, hUF⟩
    have h00_mem : ((0 : ℂ), (0 : ℂ)) ∈ U := by
      have : ((0 : ℂ), (0 : ℂ)) ∈ OMA.S_mo_232650.S := Or.inr rfl
      rw [hUF] at this
      exact this.1
    rw [Metric.isOpen_iff] at hU
    obtain ⟨r, hr_pos, hr_sub⟩ := hU ((0 : ℂ), (0 : ℂ)) h00_mem
    let y : ℂ := ((r / 2 : ℝ) : ℂ)
    have hy_ne : y ≠ 0 := by
      dsimp only [y]
      exact_mod_cast (ne_of_gt (half_pos hr_pos))
    have h0y_U : ((0 : ℂ), y) ∈ U := by
      apply hr_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      have hdy : dist y (0 : ℂ) = r / 2 := by
        rw [dist_zero_right]
        dsimp only [y]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
      rw [dist_self, hdy, max_eq_right (le_of_lt (half_pos hr_pos))]
      linarith
    have hseq_F : ∀ n : ℕ, (((1 : ℝ) / ((n : ℝ) + 1) : ℂ), y) ∈ F := by
      intro n
      have hne : ((1 : ℝ) / ((n : ℝ) + 1) : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      have hmemS : (((1 : ℝ) / ((n : ℝ) + 1) : ℂ), y) ∈ OMA.S_mo_232650.S := Or.inl hne
      rw [hUF] at hmemS
      exact hmemS.2
    have h0y_F : ((0 : ℂ), y) ∈ F :=
      hF.mem_of_tendsto (tendsto_seq_to_point y) (Eventually.of_forall hseq_F)
    have h0y_S : ((0 : ℂ), y) ∈ OMA.S_mo_232650.S := by
      rw [hUF]
      exact ⟨h0y_U, h0y_F⟩
    rcases h0y_S with h1 | h2
    · exact h1 rfl
    · exact hy_ne h2
  · -- ¬ LocallyCompactSpace S
    intro hLC
    let p0 : OMA.S_mo_232650.S := ⟨((0 : ℂ), (0 : ℂ)), Or.inr rfl⟩
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds p0
    rw [nhds_induced] at hK_nhds
    rcases hK_nhds with ⟨W, hW_nhds, hW_sub⟩
    rw [Metric.mem_nhds_iff] at hW_nhds
    obtain ⟨r, hr_pos, hr_sub⟩ := hW_nhds
    let y : ℂ := ((r / 2 : ℝ) : ℂ)
    have hy_ne : y ≠ 0 := by
      dsimp only [y]
      exact_mod_cast (ne_of_gt (half_pos hr_pos))
    have hKimg_closed : IsClosed (Subtype.val '' K) :=
      (hK_comp.image continuous_subtype_val).isClosed
    have hseq_ev : ∀ᶠ n : ℕ in atTop, (((1 : ℝ) / ((n : ℝ) + 1) : ℂ), y) ∈ Subtype.val '' K := by
      have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hev_lt : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) < r :=
        hreal.eventually (Iio_mem_nhds hr_pos)
      filter_upwards [hev_lt] with n hn
      have hne : ((1 : ℝ) / ((n : ℝ) + 1) : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      let q : OMA.S_mo_232650.S := ⟨(((1 : ℝ) / ((n : ℝ) + 1) : ℂ), y), Or.inl hne⟩
      refine ⟨q, hW_sub (hr_sub ?_), rfl⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      have h1 : dist ((1 : ℝ) / ((n : ℝ) + 1) : ℂ) (0 : ℂ) < r := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
        exact hn
      have h2 : dist y (0 : ℂ) < r := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hr_pos)]
        linarith
      exact max_lt h1 h2
    have h0y_mem : ((0 : ℂ), y) ∈ Subtype.val '' K :=
      hKimg_closed.mem_of_tendsto (tendsto_seq_to_point y) hseq_ev
    rcases h0y_mem with ⟨q, _, hq_eq⟩
    have h0y_S : ((0 : ℂ), y) ∈ OMA.S_mo_232650.S := hq_eq ▸ q.2
    rcases h0y_S with h1 | h2
    · exact h1 rfl
    · exact hy_ne h2
