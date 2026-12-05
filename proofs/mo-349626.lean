import OMAStatements.S_mo_349626
open OMA.S_mo_349626
namespace OMAAux_S_mo_349626
open Filter Topology
theorem main_aux : ¬ (∀ c r : ℕ → ℝ, (∀ n, 0 < r n) →
      (∀ n, circleDisk (c n) (r n) ⊆ circleDisk (c (n+1)) (r (n+1))) →
      WeaklyLocallyCompactSpace
        {p : ℝ × ℝ // p ∈ ⋃ n, circleDisk (c n) (r n)}) := by
  intro H
  set c : ℕ → ℝ := fun n => n + 1 with hc
  have hmem : ∀ n : ℕ, ∀ p : ℝ × ℝ, p ∈ circleDisk (c n) (c n) ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 2 * c n * p.1 := by
    intro n p
    simp only [circleDisk, Set.mem_setOf_eq]
    constructor <;> intro h <;> nlinarith
  have hcpos : ∀ n, 0 < c n := fun n => by simp only [hc]; positivity
  have h1 : ∀ n, circleDisk (c n) (c n) ⊆ circleDisk (c (n+1)) (c (n+1)) := by
    intro n p hp
    rw [hmem] at hp ⊢
    have h0 : 0 ≤ p.1 := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg p.1, sq_nonneg p.2, mul_neg_of_pos_of_neg (hcpos n) h]
    have : c n ≤ c (n+1) := by simp [hc]
    nlinarith
  have W := H c c hcpos h1
  set U := ⋃ n, circleDisk (c n) (c n) with hU
  have h0 : ((0, 0) : ℝ × ℝ) ∈ U := by
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [hmem]; simp
  obtain ⟨K, hK, hKn⟩ := W.exists_compact_mem_nhds ⟨(0,0), h0⟩
  have hKc : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hKn
  have hin : ∀ t : ℝ, 0 < t → t < ε → ((t, ε/2) : ℝ × ℝ) ∈ Subtype.val '' K := by
    intro t ht hte
    have hU' : ((t, ε/2) : ℝ × ℝ) ∈ U := by
      obtain ⟨n, hn⟩ := exists_nat_ge ((t^2 + (ε/2)^2) / (2 * t))
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      rw [hmem]
      rw [div_le_iff₀ (by positivity)] at hn
      simp only [hc]
      nlinarith
    refine ⟨⟨_, hU'⟩, hball ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    refine max_lt ?_ ?_
    · simp [abs_of_pos ht, hte]
    · simp [abs_of_pos hε]
      linarith
  have hlim : ((0, ε/2) : ℝ × ℝ) ∈ Subtype.val '' K := by
    have T : Tendsto (fun t : ℝ => ((t, ε/2) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, ε/2)) :=
      ((Continuous.prodMk_left (ε/2)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine hKc.mem_of_tendsto T ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact hin t ht.1 ht.2
  obtain ⟨q, _, hq⟩ := hlim
  have := q.2
  rw [hq] at this
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp this
  rw [hmem] at hn
  simp at hn
  linarith
end OMAAux_S_mo_349626

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by exact @OMAAux_S_mo_349626.main_aux
