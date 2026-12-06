import OMAStatements.S_arxiv_2309_16872
import Mathlib

namespace P10K2Face

open OMA.S_arxiv_2309_16872

theorem inner_proj {n : ℕ} (W : Submodule ℝ (Space n)) {w : Space n} (hw : w ∈ W)
    (y : Space n) : inner ℝ (W.starProjection y) w = inner ℝ y w := by
  have h : inner ℝ (y - W.starProjection y) w = 0 :=
    Submodule.inner_left_of_mem_orthogonal hw (Submodule.sub_starProjection_mem_orthogonal y)
  rw [inner_sub_left] at h
  linarith

theorem face_iff {n : ℕ} (K : Set (Space n)) (W : Submodule ℝ (Space n)) {w : Space n}
    (hw : w ∈ W) {x : Space n} (hx : x ∈ K) :
    W.starProjection x ∈ exposedFace (W.starProjection '' K) w ↔ x ∈ exposedFace K w := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := h (W.starProjection y) ⟨y, hy, rfl⟩
    rwa [inner_proj W hw, inner_proj W hw] at this
  · rintro ⟨-, h⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [inner_proj W hw, inner_proj W hw]
    exact h y hy

end P10K2Face

open OMA.S_arxiv_2309_16872 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16872.main := by
  intro n K _ _ _ W u huW _
  ext v
  constructor
  · rintro ⟨hvW, hv⟩
    refine ⟨hvW, ?_⟩
    intro x hx
    have hxK : x ∈ K := hx.1
    have h1 := (P10K2Face.face_iff K W huW hxK).mpr hx
    have h2 := hv h1
    exact (P10K2Face.face_iff K W hvW hxK).mp h2
  · rintro ⟨hvW, hv⟩
    refine ⟨hvW, ?_⟩
    intro z hz
    obtain ⟨x, hxK, rfl⟩ := hz.1
    have h1 := (P10K2Face.face_iff K W huW hxK).mp hz
    exact (P10K2Face.face_iff K W hvW hxK).mpr (hv h1)
