import OMAStatements.S_mo_232650
import Mathlib

open OMA.S_mo_232650 Filter Topology

theorem OMA.pt232650 (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε / 2) :
    (((δ : ℝ) : ℂ), (((ε / 2 : ℝ)) : ℂ)) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) ε := by
  rw [Metric.mem_ball, Prod.dist_eq]
  simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg hδ0, abs_of_pos (by positivity : (0 : ℝ) < ε / 2)]
  exact lt_of_le_of_lt (max_le hδ le_rfl) (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  have hdense : Dense S :=
    ((dense_compl_singleton (0 : ℂ)).prod dense_univ).mono (by
      rintro ⟨a, b⟩ ⟨ha, -⟩
      exact Or.inl ha)
  have hnot : ∀ ε : ℝ, 0 < ε → (((0 : ℝ) : ℂ), (((ε / 2 : ℝ)) : ℂ)) ∉ S := by
    intro ε hε h
    rcases h with h | h
    · exact h Complex.ofReal_zero
    · exact (Complex.ofReal_ne_zero.2 (by positivity : (ε / 2 : ℝ) ≠ 0)) h
  constructor
  · rintro ⟨U, Z, hU, hZ, hS⟩
    have hSZ : S ⊆ Z := fun x hx => (hS ▸ hx : x ∈ U ∩ Z).2
    have hZuniv : Z = Set.univ := by
      have h1 : closure S ⊆ Z := closure_minimal hSZ hZ
      rw [hdense.closure_eq] at h1
      exact Set.univ_subset_iff.1 h1
    have hopen : IsOpen S := by
      rw [hS, hZuniv, Set.inter_univ]
      exact hU
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen ((0 : ℂ), (0 : ℂ)) (Or.inr rfl)
    have hq := OMA.pt232650 ε hε 0 le_rfl (by positivity)
    exact hnot ε hε (hball hq)
  · intro hlc
    obtain ⟨K, hKc, hKnhd⟩ := exists_compact_mem_nhds (⟨((0 : ℂ), (0 : ℂ)), Or.inr rfl⟩ : S)
    rw [mem_nhds_subtype] at hKnhd
    obtain ⟨t, ht, hsub⟩ := hKnhd
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
    have hclosed : IsClosed (Subtype.val '' K) := (hKc.image continuous_subtype_val).isClosed
    have hq : ∀ n : ℕ, ((((ε / (2 * ((n : ℝ) + 2)) : ℝ)) : ℂ), (((ε / 2 : ℝ)) : ℂ))
        ∈ Subtype.val '' K := by
      intro n
      have hpos : (0 : ℝ) < ε / (2 * ((n : ℝ) + 2)) := by positivity
      have hle : ε / (2 * ((n : ℝ) + 2)) ≤ ε / 2 := by
        apply div_le_div_of_nonneg_left hε.le (by norm_num)
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hS : ((((ε / (2 * ((n : ℝ) + 2)) : ℝ)) : ℂ), (((ε / 2 : ℝ)) : ℂ)) ∈ S :=
        Or.inl (Complex.ofReal_ne_zero.2 hpos.ne')
      exact ⟨⟨_, hS⟩, hsub (hball (OMA.pt232650 ε hε _ hpos.le hle)), rfl⟩
    have hlim1 : Tendsto (fun n : ℕ => ε / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      apply Tendsto.const_mul_atTop (by norm_num)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hlim2 : Tendsto (fun n : ℕ => (((ε / (2 * ((n : ℝ) + 2)) : ℝ)) : ℂ)) atTop
        (𝓝 (((0 : ℝ)) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp hlim1
    have hlim : Tendsto (fun n : ℕ => ((((ε / (2 * ((n : ℝ) + 2)) : ℝ)) : ℂ), (((ε / 2 : ℝ)) : ℂ)))
        atTop (𝓝 ((((0 : ℝ)) : ℂ), (((ε / 2 : ℝ)) : ℂ))) := hlim2.prodMk_nhds tendsto_const_nhds
    have hmem := hclosed.mem_of_tendsto hlim (Eventually.of_forall hq)
    obtain ⟨y, -, hy⟩ := hmem
    exact hnot ε hε (hy ▸ y.2)
