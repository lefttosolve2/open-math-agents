import OMAStatements.S_arxiv_2403_04911

open OMA.S_arxiv_2403_04911

private lemma dotProduct_self_pos {d : ℕ} {k : Fin d → ℝ} (hk : k ≠ 0) :
    0 < k ⬝ᵥ k := by
  have hex : ∃ i : Fin d, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  rcases hex with ⟨i, hi⟩
  unfold dotProduct
  refine Finset.sum_pos' (fun j _ => mul_self_nonneg (k j)) ⟨i, Finset.mem_univ i, ?_⟩
  exact mul_self_pos.mpr hi

private lemma leray_apply {d : ℕ} (k v : Fin d → ℝ) :
    leray k v = v - ((k ⬝ᵥ k)⁻¹ * (k ⬝ᵥ v)) • k := by
  simp [leray, smul_smul]

private lemma ker_leray {d : ℕ} {k : Fin d → ℝ} (hk : k ≠ 0) :
    LinearMap.ker (leray k) = Submodule.span ℝ {k} := by
  have hpos := dotProduct_self_pos hk
  have hne : k ⬝ᵥ k ≠ 0 := ne_of_gt hpos
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_span_singleton, leray_apply]
  constructor
  · intro hv
    refine ⟨(k ⬝ᵥ k)⁻¹ * (k ⬝ᵥ v), ?_⟩
    exact (sub_eq_zero.mp hv).symm
  · rintro ⟨c, rfl⟩
    have hdot : k ⬝ᵥ (c • k) = c * (k ⬝ᵥ k) := by
      simp [dotProduct_smul, smul_eq_mul]
    rw [hdot]
    have hcoef : (k ⬝ᵥ k)⁻¹ * (c * (k ⬝ᵥ k)) = c := by
      field_simp [hne]
    rw [hcoef, sub_self]

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_04911.main := by
  intro d k hk
  have hker := ker_leray hk
  refine ⟨hker, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (leray k)
  rw [hker, Module.finrank_fin_fun ℝ, finrank_span_singleton hk] at hrn
  omega
