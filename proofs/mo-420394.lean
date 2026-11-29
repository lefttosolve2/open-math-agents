import OMAStatements.S_mo_420394
import Mathlib

namespace OMA.Proof_mo_420394

open scoped Pointwise

/-- In a nontrivial finite-dimensional real normed space, a convex set not containing `0` lies in
a closed half-space `{x | 0 ≤ f x}` for some nonzero linear functional `f`. -/
theorem sep_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (S : Set E) (hS : Convex ℝ S) (h0 : (0 : E) ∉ S) :
    ∃ f : E →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ s ∈ S, 0 ≤ f s := by
  by_cases hne : (interior S).Nonempty
  · obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point hS.interior isOpen_interior
      (fun h => h0 (interior_subset h))
    have hsub : interior S ⊆ {y | g y ≤ 0} := fun y hy => by
      have := hg y hy
      rw [map_zero] at this
      exact le_of_lt this
    have hcl : closure (interior S) ⊆ {y | g y ≤ 0} :=
      closure_minimal hsub (isClosed_le g.continuous continuous_const)
    rw [hS.closure_interior_eq_closure_of_nonempty_interior hne] at hcl
    refine ⟨-(g : E →ₗ[ℝ] ℝ), ?_, ?_⟩
    · intro h
      obtain ⟨x, hx⟩ := hne
      have h1 := hg x hx
      have h2 : (-(g : E →ₗ[ℝ] ℝ)) x = 0 := by rw [h]; rfl
      rw [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, neg_eq_zero] at h2
      rw [h2, map_zero] at h1
      exact lt_irrefl _ h1
    · intro s hs
      have := hcl (subset_closure hs)
      simp only [Set.mem_setOf_eq] at this
      rw [LinearMap.neg_apply, ContinuousLinearMap.coe_coe]
      linarith
  · by_cases hSe : S.Nonempty
    · obtain ⟨s0, hs0⟩ := hSe
      have hA : affineSpan ℝ S ≠ ⊤ := fun h => hne ((hS.interior_nonempty_iff_affineSpan_eq_top).2 h)
      have hdir : (affineSpan ℝ S).direction ≠ ⊤ := fun h =>
        hA ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨s0, subset_affineSpan ℝ S hs0⟩).1 h)
      obtain ⟨f, hf0, hker⟩ :=
        (affineSpan ℝ S).direction.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hdir)
      have hconst : ∀ s ∈ S, f s = f s0 := by
        intro s hs
        have hmem : s -ᵥ s0 ∈ (affineSpan ℝ S).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hs) (subset_affineSpan ℝ S hs0)
        have := hker hmem
        rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
        exact this
      by_cases hpos : 0 ≤ f s0
      · exact ⟨f, hf0, fun s hs => by rw [hconst s hs]; exact hpos⟩
      · refine ⟨-f, neg_ne_zero.2 hf0, fun s hs => ?_⟩
        rw [LinearMap.neg_apply, hconst s hs]
        linarith
    · obtain ⟨f, hf0, -⟩ := (⊥ : Submodule ℝ E).exists_le_ker_of_lt_top bot_lt_top
      exact ⟨f, hf0, fun s hs => (hSe ⟨s, hs⟩).elim⟩

theorem main_proof : ∀ (n : ℕ), 0 < n → ∀ C D : Set (Fin n → ℝ), IsClosed C → IsClosed D →
    Convex ℝ C → Convex ℝ D → Disjoint C D →
    ∃ a : Fin n → ℝ, a ≠ 0 ∧ ∀ c ∈ C, ∀ d ∈ D, dotProduct a d ≤ dotProduct a c := by
  intro n hn C D _ _ hC hD hCD
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h0 : (0 : Fin n → ℝ) ∉ C - D := by
    rintro ⟨c, hc, d, hd, hcd⟩
    rw [sub_eq_zero] at hcd
    exact Set.disjoint_left.mp hCD hc (hcd ▸ hd)
  obtain ⟨f, hf0, hf⟩ := sep_zero (C - D) (hC.sub hD) h0
  set a : Fin n → ℝ := fun i => f (fun j => if i = j then 1 else 0) with ha
  have hfa : ∀ x, f x = dotProduct a x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x, dotProduct]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_eq_mul, mul_comm]
  refine ⟨a, ?_, ?_⟩
  · intro ha0
    apply hf0
    refine LinearMap.ext fun x => ?_
    rw [hfa, ha0, zero_dotProduct]
    rfl
  · intro c hc d hd
    have := hf (c - d) ⟨c, hc, d, hd, rfl⟩
    rw [map_sub, hfa, hfa] at this
    linarith

end OMA.Proof_mo_420394

theorem OMA.solution : type_of% @OMA.S_mo_420394.main :=
  OMA.Proof_mo_420394.main_proof
