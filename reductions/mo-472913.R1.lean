import OMAStatements.S_mo_472913

-- A four-direction criterion for concurrence of maximal-area sections.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_472913_R1

open Set MeasureTheory OMA.S_mo_472913

/-- For a fixed normal, the set of levels attaining maximal section area is closed and
convex. Upper semicontinuity gives closedness and Brunn–Minkowski gives convexity. -/
def H1 : Prop :=
  ∀ (K : Set E3), Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ∀ (u : E3), u ≠ 0 →
      IsClosed {t : ℝ | ∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u t)} ∧
      Convex ℝ {t : ℝ | ∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u t)}

/-- Symmetry of all maximal sections gives a compact convex interior region where any
four directions admit simultaneously maximal sections. The point can depend on the four
directions, and the maximizing level need not be unique. -/
def H2 : Prop :=
  ∀ (K : Set E3), Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∀ (u : E3), u ≠ 0 → ∀ t : ℝ,
      (∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u t)) →
      IsCentrallySymmetric (planeSection K u t)) →
    ∃ C : Set E3, IsCompact C ∧ Convex ℝ C ∧ C ⊆ interior K ∧
      ∀ I : Finset {u : E3 // u ≠ 0}, I.card ≤ 4 → ∃ p ∈ C,
        ∀ u ∈ I, ∀ s : ℝ, μH[2] (planeSection K u.val s) ≤
          μH[2] (planeSection K u.val (inner ℝ p u.val))

/-- The three-dimensional concurrent-maxima criterion of Makai, Martini and Ódor,
Corollary 3.2 in https://www.renyi.hu/~makai/maxsect.pdf. -/
def H3 : Prop :=
  ∀ (K : Set E3), Convex ℝ K → IsCompact K → ∀ p ∈ interior K,
    (∀ (u : E3), u ≠ 0 → ∀ s : ℝ, μH[2] (planeSection K u s) ≤
      μH[2] (planeSection K u (inner ℝ p u))) →
    ∀ x ∈ K, (2 : ℝ) • p - x ∈ K

/-- Compact Helly applied to the inverse images of the permitted scalar levels. -/
private theorem exists_common_level (C : Set E3) (hC : IsCompact C) (hconv : Convex ℝ C)
    (A : {u : E3 // u ≠ 0} → Set ℝ) (hA : ∀ u, IsClosed (A u) ∧ Convex ℝ (A u))
    (hfour : ∀ I : Finset {u : E3 // u ≠ 0}, I.card ≤ 4 →
      ∃ p ∈ C, ∀ u ∈ I, inner ℝ p u.val ∈ A u) :
    ∃ p ∈ C, ∀ u : {u : E3 // u ≠ 0}, inner ℝ p u.val ∈ A u := by
  classical
  let F (u : {u : E3 // u ≠ 0}) : Set E3 := C ∩ (innerSLFlip ℝ u.val) ⁻¹' A u
  have hFconv : ∀ u, Convex ℝ (F u) := fun u ↦
    hconv.inter ((hA u).2.linear_preimage (innerSLFlip ℝ u.val).toLinearMap)
  have hFcompact : ∀ u, IsCompact (F u) := fun u ↦
    hC.inter_right ((hA u).1.preimage (innerSLFlip ℝ u.val).continuous)
  have hFinter (I : Finset {u : E3 // u ≠ 0})
      (hI : I.card ≤ Module.finrank ℝ E3 + 1) : (⋂ u ∈ I, F u).Nonempty := by
    have hcard : I.card ≤ 4 := by simpa using hI
    obtain ⟨p, hp, hpu⟩ := hfour I hcard
    refine ⟨p, mem_iInter.mpr (fun u ↦ mem_iInter.mpr (fun hu ↦ ?_))⟩
    exact ⟨hp, hpu u hu⟩
  obtain ⟨p, hp⟩ := Convex.helly_theorem_compact' hFconv hFcompact hFinter
  obtain ⟨u, hu⟩ := exists_ne (0 : E3)
  exact ⟨p, ((mem_iInter.mp hp) ⟨u, hu⟩).1, fun v ↦ ((mem_iInter.mp hp) v).2⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_472913.main := by
  intro hlevels hfour hrigid K hconv hcompact hinter hsymm
  obtain ⟨C, hC, hCconv, hCsub, hCfour⟩ := hfour K hconv hcompact hinter hsymm
  obtain ⟨p, hp, hpmax⟩ := exists_common_level C hC hCconv
    (fun u ↦ {t : ℝ | ∀ s : ℝ, μH[2] (planeSection K u.val s) ≤
      μH[2] (planeSection K u.val t)})
    (fun u ↦ hlevels K hconv hcompact hinter u.val u.property) hCfour
  exact ⟨p, hrigid K hconv hcompact p (hCsub hp) (fun u hu ↦ hpmax ⟨u, hu⟩)⟩

end OMA.R_mo_472913_R1
