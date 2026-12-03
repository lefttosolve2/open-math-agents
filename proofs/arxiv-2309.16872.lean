import OMAStatements.S_arxiv_2309_16872
import Mathlib

open OMA.S_arxiv_2309_16872

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16872.main := by
  intro n K _ _ _ W u hu _
  have hinner : ∀ (x w : Space n), w ∈ W → inner ℝ (W.starProjection x) w = inner ℝ x w := by
    intro x w hw
    have horth : x - W.starProjection x ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have h0 : inner ℝ (x - W.starProjection x) w = 0 := by
      rw [real_inner_comm]
      exact horth w hw
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0.symm
  have hface_iff : ∀ x ∈ K, W.starProjection x ∈ exposedFace (W.starProjection '' K) u ↔
      x ∈ exposedFace K u := by
    intro x hx
    simp only [exposedFace, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro ⟨_, hle⟩
      refine ⟨hx, fun y hy => ?_⟩
      have h1 := hle (W.starProjection y) ⟨y, hy, rfl⟩
      rwa [hinner y u hu, hinner x u hu] at h1
    · intro ⟨_, hle⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [hinner y u hu, hinner x u hu]
      exact hle y hy
  ext v
  simp only [Set.mem_inter_iff, SetLike.mem_coe, normalCone, Set.mem_ofPred_eq]
  constructor
  · intro ⟨hvW, hvP⟩
    refine ⟨hvW, fun x hx => ?_⟩
    have hxK : x ∈ K := hx.1
    have hpx : W.starProjection x ∈ exposedFace (W.starProjection '' K) u :=
      (hface_iff x hxK).mpr hx
    have hpxv : W.starProjection x ∈ exposedFace (W.starProjection '' K) v := hvP hpx
    refine ⟨hxK, fun y hy => ?_⟩
    have h1 := hpxv.2 (W.starProjection y) ⟨y, hy, rfl⟩
    rwa [hinner y v hvW, hinner x v hvW] at h1
  · intro ⟨hvW, hvK⟩
    refine ⟨hvW, fun p hp => ?_⟩
    obtain ⟨x, hxK, rfl⟩ := hp.1
    have hx : x ∈ exposedFace K u := (hface_iff x hxK).mp hp
    have hxv : x ∈ exposedFace K v := hvK hx
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hinner y v hvW, hinner x v hvW]
    exact hxv.2 y hy
