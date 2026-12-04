import OMAStatements.S_mo_232650
import Mathlib

open OMA.S_mo_232650 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  have h0_tend : Tendsto (fun n : ℕ => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
  have hclosure : closure S = Set.univ := by
    ext ⟨x, y⟩
    simp only [Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · subst hx
      exact mem_closure_of_tendsto (h0_tend.prodMk_nhds (tendsto_const_nhds (x := y)))
        (Eventually.of_forall fun n => Or.inl (by
          dsimp only
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact_mod_cast hpos.ne'))
    · exact subset_closure (Or.inl hx)
  have hnot_open : ¬ IsOpen S := by
    intro hopen
    have hmem : S ∈ 𝓝 ((0 : ℂ), (0 : ℂ)) := hopen.mem_nhds (Or.inr rfl)
    have htend : Tendsto (fun n : ℕ => ((0 : ℂ), (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)))
        atTop (𝓝 ((0 : ℂ), (0 : ℂ))) :=
      tendsto_const_nhds.prodMk_nhds h0_tend
    have hev : ∀ᶠ n : ℕ in atTop, ((0 : ℂ), (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) ∈ S :=
      htend.eventually hmem
    obtain ⟨n, hn⟩ := hev.exists
    rcases hn with h1 | h2
    · exact h1 rfl
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hne : (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      exact hne h2
  constructor
  · intro hlc
    rcases hlc with ⟨U, Z, hU, hZ, hEq⟩
    have hSZ : S ⊆ Z := hEq.subset.trans Set.inter_subset_right
    have huniv : Set.univ ⊆ Z := by
      rw [← hclosure]
      exact hZ.closure_subset_iff.mpr hSZ
    have hZuniv : Z = Set.univ := Set.eq_univ_of_univ_subset huniv
    rw [hZuniv, Set.inter_univ] at hEq
    rw [hEq] at hnot_open
    exact hnot_open hU
  · intro hlc
    let p0 : S := ⟨(0, 0), Or.inr rfl⟩
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds p0
    let K' : Set (ℂ × ℂ) := Subtype.val '' K
    have hK'_closed : IsClosed K' := (hK_comp.image continuous_subtype_val).isClosed
    rw [Metric.mem_nhds_iff] at hK_nhds
    obtain ⟨ε, hε_pos, hball⟩ := hK_nhds
    let w : ℕ → ℂ × ℂ := fun n =>
      (((ε / (2 * ((n : ℝ) + 2)) : ℝ) : ℂ), ((ε / 2 : ℝ) : ℂ))
    have hw_mem : ∀ n : ℕ, w n ∈ K' := by
      intro n
      have h1pos : 0 < ε / (2 * ((n : ℝ) + 2)) := by positivity
      have hwS : w n ∈ S := Or.inl (by dsimp [w]; exact_mod_cast h1pos.ne')
      refine ⟨⟨w n, hwS⟩, ?_, rfl⟩
      apply hball
      rw [Metric.mem_ball]
      change dist (w n) ((0 : ℂ), (0 : ℂ)) < ε
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h1pos.le, Real.norm_of_nonneg (by positivity)]
      refine max_lt ?_ (by linarith)
      have hden : (2 : ℝ) < 2 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlt : ε / (2 * ((n : ℝ) + 2)) < ε / 2 :=
        div_lt_div_of_pos_left hε_pos (by norm_num) hden
      linarith
    have hw_tend : Tendsto w atTop (𝓝 ((0 : ℂ), ((ε / 2 : ℝ) : ℂ))) := by
      have hfirst : Tendsto (fun n : ℕ => ((ε / (2 * ((n : ℝ) + 2)) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        have h1 : Tendsto (fun n : ℕ => (ε / 2) * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
          have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
            refine h.congr fun n => ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
            ring
          simpa using hinv.const_mul (ε / 2)
        have h2 : Tendsto (fun n : ℕ => ε / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
          refine h1.congr fun n => ?_
          have hden : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hden]
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h2
      exact hfirst.prodMk_nhds tendsto_const_nhds
    have hz_mem : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ K' :=
      hK'_closed.mem_of_tendsto hw_tend (Eventually.of_forall hw_mem)
    rcases hz_mem with ⟨⟨z, hzS⟩, _, hzEq⟩
    change z = ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) at hzEq
    rw [hzEq] at hzS
    rcases hzS with h1 | h2
    · exact h1 rfl
    · have hpos : (0 : ℝ) < ε / 2 := by positivity
      have hne : (((ε / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      exact hne h2
