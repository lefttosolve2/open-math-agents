import OMAStatements.S_mo_179780
import Mathlib

namespace OMA179780

open Filter Topology Set OnePoint

/-- A compact subset of a countable disjoint union misses all summands from some index on. -/
lemma compact_tail {σ : ℕ → Type} [∀ n, TopologicalSpace (σ n)] {K : Set (Σ n, σ n)}
    (hK : IsCompact K) : ∃ N : ℕ, ∀ n ≥ N, ∀ y : σ n, (⟨n, y⟩ : Σ n, σ n) ∉ K := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun n : ℕ => range (Sigma.mk n : σ n → Σ n, σ n))
    (fun n => isOpen_range_sigmaMk) (fun p _ => mem_iUnion.2 ⟨p.1, ⟨p.2, rfl⟩⟩)
  refine ⟨t.sup id + 1, fun n hn y hy => ?_⟩
  have hmem := ht hy
  simp only [mem_iUnion, mem_range] at hmem
  obtain ⟨i, hi, z, hz⟩ := hmem
  have hin : i = n := congrArg Sigma.fst hz
  subst hin
  have hle : i ≤ t.sup id := Finset.le_sup (f := id) hi
  omega

/-- Continuous maps on the compactification are determined by the value at infinity and the
values on the points of the slices. -/
lemma ext_of_units {slice : ℕ → Type} [∀ n, TopologicalSpace (slice n)]
    (F₁ F₂ : C(OnePoint (Σ n, StoneCech (slice n)), ℂ)) (h0 : F₁ ∞ = F₂ ∞)
    (h : ∀ n (x : slice n), F₁ ↑(⟨n, stoneCechUnit x⟩ : Σ n, StoneCech (slice n)) =
      F₂ ↑(⟨n, stoneCechUnit x⟩ : Σ n, StoneCech (slice n))) : F₁ = F₂ := by
  ext p
  induction p using OnePoint.rec with
  | infty => exact h0
  | coe p =>
    obtain ⟨n, y⟩ := p
    have c : ∀ F : C(OnePoint (Σ n, StoneCech (slice n)), ℂ),
        Continuous (fun y : StoneCech (slice n) => F ↑(⟨n, y⟩ : Σ n, StoneCech (slice n))) :=
      fun F => F.continuous.comp (OnePoint.continuous_coe.comp continuous_sigmaMk)
    exact denseRange_stoneCechUnit.induction_on y (isClosed_eq (c F₁) (c F₂)) (fun x => h n x)

/-- Existence of the extension. -/
lemma forward {slice : ℕ → Type} [∀ n, TopologicalSpace (slice n)]
    [∀ n, DiscreteTopology (slice n)] (f : (Σ n, slice n) → ℂ) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C)
    (htail : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : slice n, ‖f ⟨n, x⟩‖ < ε) :
    ∃ F : C(OnePoint (Σ n, StoneCech (slice n)), ℂ),
        F ∞ = 0 ∧ ∀ n (x : slice n), F ↑(⟨n, stoneCechUnit x⟩ :
          Σ n, StoneCech (slice n)) = f ⟨n, x⟩ := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) C) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 C)
  let g : ∀ n, slice n → Metric.closedBall (0 : ℂ) C := fun n x =>
    ⟨f ⟨n, x⟩, by simpa using hC ⟨n, x⟩⟩
  have hg : ∀ n, Continuous (g n) := fun n => continuous_of_discreteTopology
  let e : ∀ n, StoneCech (slice n) → ℂ := fun n y => (stoneCechExtend (hg n) y).1
  have he : ∀ n, Continuous (e n) := fun n =>
    continuous_subtype_val.comp (continuous_stoneCechExtend (hg n))
  have heu : ∀ n (x : slice n), e n (stoneCechUnit x) = f ⟨n, x⟩ := fun n x => by
    show (stoneCechExtend (hg n) (stoneCechUnit x)).1 = _
    rw [stoneCechExtend_stoneCechUnit]
  let G : C((Σ n, StoneCech (slice n)), ℂ) := ⟨fun p => e p.1 p.2, continuous_sigma he⟩
  have htend : Tendsto G (coclosedCompact (Σ n, StoneCech (slice n))) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := htail (ε / 2) (by positivity)
    have hle : ∀ n ≥ N, ∀ y : StoneCech (slice n), ‖e n y‖ ≤ ε / 2 := fun n hn y =>
      denseRange_stoneCechUnit.induction_on y (isClosed_le (he n).norm continuous_const)
        (fun x => by rw [heu]; exact (hN n hn x).le)
    refine hasBasis_coclosedCompact.mem_iff.2
      ⟨⋃ i ∈ Finset.range N, range (Sigma.mk i), ⟨?_, ?_⟩, ?_⟩
    · exact isClosed_biUnion_finset (fun i _ => isClosed_range_sigmaMk)
    · exact (Finset.range N).isCompact_biUnion (fun i _ => isCompact_range continuous_sigmaMk)
    · rintro ⟨n, y⟩ hp
      have hn : N ≤ n := by
        by_contra hlt
        exact hp (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (not_le.1 hlt), ⟨y, rfl⟩⟩)
      show dist (e n y) 0 < ε
      rw [dist_zero_right]
      linarith [hle n hn y]
  exact ⟨OnePoint.continuousMapMk G 0 htend, rfl, fun n x => heu n x⟩

/-- The converse: restrictions are bounded and vanish uniformly in the tail. -/
lemma backward {slice : ℕ → Type} [∀ n, TopologicalSpace (slice n)]
    (f : (Σ n, slice n) → ℂ) (F : C(OnePoint (Σ n, StoneCech (slice n)), ℂ))
    (hF0 : F ∞ = 0)
    (hF : ∀ n (x : slice n), F ↑(⟨n, stoneCechUnit x⟩ : Σ n, StoneCech (slice n)) = f ⟨n, x⟩) :
    (∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : slice n, ‖f ⟨n, x⟩‖ < ε := by
  constructor
  · obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    rintro ⟨n, x⟩
    rw [← hF n x]
    exact (hC _ (mem_univ _)).trans (le_max_left _ _)
  · intro ε hε
    have hnhds : Metric.ball (0 : ℂ) ε ∈ 𝓝 (F ∞) := by
      rw [hF0]; exact Metric.ball_mem_nhds 0 hε
    obtain ⟨t, -, htc, hmaps⟩ :=
      OnePoint.continuousAt_infty.1 F.continuous.continuousAt _ hnhds
    obtain ⟨N, hN⟩ := compact_tail htc
    refine ⟨N, fun n hn x => ?_⟩
    have hmem := hmaps (hN n hn (stoneCechUnit x))
    rw [← hF n x]
    simpa using hmem

end OMA179780

theorem OMA.solution : type_of% @OMA.S_mo_179780.main := by
  intro slice _ _ f
  constructor
  · rintro ⟨⟨C, -, hC⟩, htail⟩
    obtain ⟨F, hF0, hF⟩ := OMA179780.forward f C hC htail
    refine ⟨F, ⟨hF0, hF⟩, ?_⟩
    rintro F' ⟨hF0', hF'⟩
    exact OMA179780.ext_of_units F' F (hF0'.trans hF0.symm)
      (fun n x => (hF' n x).trans (hF n x).symm)
  · rintro ⟨F, ⟨hF0, hF⟩, -⟩
    exact OMA179780.backward f F hF0 hF
