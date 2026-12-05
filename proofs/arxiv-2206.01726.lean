import OMAStatements.S_arxiv_2206_01726

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem infDist_submodule (F : Submodule ℝ E) (x : E) :
    Metric.infDist x (F : Set E) = ‖x - F.starProjection x‖ := by
  rw [Metric.infDist_eq_iInf, Submodule.starProjection_minimal]
  simp only [dist_eq_norm]
  rfl

private theorem infDist_sup_span (F : Submodule ℝ E) (x y : E) :
    let p := x - F.starProjection x
    let q := y - F.starProjection y
    Metric.infDist x ((F ⊔ ℝ ∙ y : Submodule ℝ E) : Set E) =
      ‖p - (ℝ ∙ q).starProjection p‖ := by
  intro p q
  let Q := ℝ ∙ q
  let s := Q.starProjection p
  have hp : p ∈ Fᗮ := F.sub_starProjection_mem_orthogonal x
  have hq : q ∈ Fᗮ := F.sub_starProjection_mem_orthogonal y
  have hs : s ∈ Q := Q.starProjection_apply_mem p
  have hy : F.starProjection y ∈ F := F.starProjection_apply_mem y
  have heq : F ⊔ ℝ ∙ y = F ⊔ Q := by
    apply le_antisymm
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      have hadd := (F ⊔ Q).add_mem
        (Submodule.mem_sup_left hy) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self q))
      simpa [q] using hadd
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      exact (F ⊔ ℝ ∙ y).sub_mem
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)) (Submodule.mem_sup_left hy)
  have hr := (show Q ≤ Fᗮ from (Submodule.span_singleton_le_iff_mem _ _).mpr hq) hs
  have hpF : p - s ∈ Fᗮ := Fᗮ.sub_mem hp hr
  have hpQ : p - s ∈ Qᗮ := Q.sub_starProjection_mem_orthogonal p
  have hdecomp : x - (F.starProjection x + s) = p - s := by
    dsimp [p]
    abel
  have hproj : (F ⊔ Q).starProjection x = F.starProjection x + s := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact (F ⊔ Q).add_mem
        (Submodule.mem_sup_left (F.starProjection_apply_mem x)) (Submodule.mem_sup_right hs)
    · rw [hdecomp]
      apply (Submodule.mem_orthogonal' _ _).2
      intro w hw
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
      rw [inner_add_right, (Submodule.mem_orthogonal' _ _).1 hpF a ha,
        (Submodule.mem_orthogonal' _ _).1 hpQ b hb, add_zero]
  rw [heq, infDist_submodule, hproj, hdecomp]

omit [FiniteDimensional ℝ E] in
private theorem gram_formula (x y : E) :
    ‖y‖ ^ 2 * ‖x - (ℝ ∙ y).starProjection x‖ ^ 2 =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := by
  by_cases hy : y = 0
  · simp [hy]
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [Submodule.starProjection_singleton, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm x y]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  field_simp
  ring

private theorem infDist_positive {F : Submodule ℝ E} {x : E} (hx : x ∉ F) :
    0 < Metric.infDist x (F : Set E) := by
  rw [infDist_submodule, norm_pos_iff, sub_ne_zero]
  intro he
  rw [he] at hx
  exact hx (F.starProjection_apply_mem x)

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01726.main := by
  intro k F v₁ v₂ hdim
  have hv₂ : v₂ ∉ F ⊔ ℝ ∙ v₁ := by
    intro hv₂
    have heq : F ⊔ Submodule.span ℝ {v₁, v₂} = F ⊔ ℝ ∙ v₁ := by
      rw [Submodule.span_insert, ← sup_assoc,
        sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₂)]
    have hle : Module.finrank ℝ (F ⊔ ℝ ∙ v₁ : Submodule ℝ _) ≤ Module.finrank ℝ F + 1 := by
      by_cases hv₁ : v₁ ∈ F
      · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₁)]
        omega
      · rw [Submodule.finrank_sup_span_singleton hv₁]
    rw [heq] at hdim
    omega
  have hpos := infDist_positive hv₂
  apply (le_div_iff₀ hpos).2
  let p := v₁ - F.starProjection v₁
  let q := v₂ - F.starProjection v₂
  rw [infDist_submodule F v₁, infDist_sup_span F v₂ v₁, infDist_sup_span F v₁ v₂]
  change ‖p‖ * ‖q - (ℝ ∙ p).starProjection q‖ ≤ ‖p - (ℝ ∙ q).starProjection p‖ * ‖v₂‖
  have hsym : ‖p‖ * ‖q - (ℝ ∙ p).starProjection q‖ =
      ‖p - (ℝ ∙ q).starProjection p‖ * ‖q‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_comm ‖p - (ℝ ∙ q).starProjection p‖, mul_pow, mul_pow, gram_formula q p,
      gram_formula p q, real_inner_comm p q, mul_comm (‖q‖ ^ 2)]
  rw [hsym]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  change ‖v₂ - F.starProjection v₂‖ ≤ ‖v₂‖
  rw [← Submodule.starProjection_orthogonal_val]
  exact Fᗮ.norm_starProjection_apply_le v₂
