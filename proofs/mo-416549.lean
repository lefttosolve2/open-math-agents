import OMAStatements.S_mo_416549
import Mathlib

-- Problem: MathOverflow 416549 -- a countably infinite compact Hausdorff space is homeomorphic
-- to the one-point compactification of ℕ iff it has exactly one non-isolated point.
-- Upstream: statements/mo-416549.lean (declaration OMA.S_mo_416549.main)
-- Credit: @timlantin (AI-assisted: proof found and formalized with Claude Code)
--
-- Proof idea.  (→) In OnePoint ℕ every point of ℕ is open (ℕ is discrete and openly embedded),
-- while {∞} is not open since ℕ is dense (ℕ is not compact); transport along the homeomorphism.
-- (←) The complement of p is countably infinite and discrete, so a bijection with ℕ is an
-- embedding ℕ → X whose range is {p}ᶜ; the uniqueness of the one-point compactification
-- (OnePoint.equivOfIsEmbeddingOfRangeEq) finishes.

theorem OMA.solution : type_of% @OMA.S_mo_416549.main := by
  intro X _ _ _ _ _
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm OnePoint.infty, fun x => ?_⟩
    have himg : IsOpen ({x} : Set X) ↔ IsOpen ({e x} : Set (OnePoint ℕ)) := by
      rw [← e.isOpen_image, Set.image_singleton]
    rw [himg]
    constructor
    · intro ho hx
      have hex : e x = OnePoint.infty := by rw [hx]; simp
      rw [hex] at ho
      obtain ⟨y, hy, n, hn⟩ :=
        (OnePoint.denseRange_coe (X := ℕ)).inter_open_nonempty _ ho (Set.singleton_nonempty _)
      rw [Set.mem_singleton_iff] at hy
      rw [hy] at hn
      exact OnePoint.coe_ne_infty n hn
    · intro hx
      have hex : e x ≠ OnePoint.infty := by
        intro h
        apply hx
        rw [← h]; simp
      obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.mp hex
      rw [← hn, ← Set.image_singleton]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete _)
  · rintro ⟨p, hp⟩
    haveI : Infinite {x : X // x ≠ p} := by
      have h : ({x : X | x ≠ p} : Set X).Infinite := by
        have h2 := (Set.infinite_univ (α := X)).diff (Set.finite_singleton p)
        refine h2.mono ?_
        intro x hx
        exact hx.2
      exact h.to_subtype
    haveI : DiscreteTopology {x : X // x ≠ p} := by
      rw [← singletons_open_iff_discrete]
      intro a
      have h1 : IsOpen ({a.1} : Set X) := (hp a.1).mpr a.2
      have h2 : ({a} : Set {x : X // x ≠ p}) = Subtype.val ⁻¹' ({a.1} : Set X) := by
        ext b
        simp [Subtype.ext_iff]
      rw [h2]
      exact h1.preimage continuous_subtype_val
    obtain ⟨g⟩ := nonempty_equiv_of_countable (α := ℕ) (β := {x : X // x ≠ p})
    let h : ℕ ≃ₜ {x : X // x ≠ p} :=
      { toEquiv := g
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    have hemb : Topology.IsEmbedding (fun n : ℕ => (h n : X)) :=
      Topology.IsEmbedding.subtypeVal.comp h.isEmbedding
    have hrange : Set.range (fun n : ℕ => (h n : X)) = {p}ᶜ := by
      ext x
      constructor
      · rintro ⟨n, rfl⟩
        exact (h n).2
      · intro hx
        exact ⟨h.symm ⟨x, hx⟩, by simp⟩
    exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq p _ hemb hrange).symm⟩
