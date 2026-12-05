import OMAStatements.S_arxiv_2309_16872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16872.main := by
  intro n K hne hcomp hconv W u hu hu0 P
  have key : ∀ (w : OMA.S_arxiv_2309_16872.Space n), w ∈ W →
      ∀ y : OMA.S_arxiv_2309_16872.Space n,
      inner ℝ (W.starProjection y) w = inner ℝ y w := by
    intro w hw y
    have h := Submodule.starProjection_inner_eq_zero (K := W) y w hw
    rw [inner_sub_left] at h
    linarith
  ext v
  simp only [Set.mem_inter_iff, SetLike.mem_coe, OMA.S_arxiv_2309_16872.normalCone,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨hvW, hv⟩
    refine ⟨hvW, ?_⟩
    rintro x ⟨hxK, hx⟩
    have h1 : W.starProjection x ∈ OMA.S_arxiv_2309_16872.exposedFace P u := by
      refine ⟨⟨x, hxK, rfl⟩, ?_⟩
      rintro y' ⟨y, hyK, rfl⟩
      rw [key u hu, key u hu]
      exact hx y hyK
    obtain ⟨_, h2⟩ := hv h1
    refine ⟨hxK, fun y hyK => ?_⟩
    have h3 := h2 (W.starProjection y) ⟨y, hyK, rfl⟩
    rw [key v hvW, key v hvW] at h3
    exact h3
  · rintro ⟨hvW, hv⟩
    refine ⟨hvW, ?_⟩
    rintro x' ⟨⟨x, hxK, rfl⟩, hx⟩
    have h1 : x ∈ OMA.S_arxiv_2309_16872.exposedFace K u := by
      refine ⟨hxK, fun y hyK => ?_⟩
      have h3 := hx (W.starProjection y) ⟨y, hyK, rfl⟩
      rw [key u hu, key u hu] at h3
      exact h3
    obtain ⟨_, h2⟩ := hv h1
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rintro y' ⟨y, hyK, rfl⟩
    rw [key v hvW, key v hvW]
    exact h2 y hyK
