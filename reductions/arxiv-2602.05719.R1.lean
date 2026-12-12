import OMAStatements.S_arxiv_2602_05719

-- Reduction arxiv-2602.05719.R1 of Finite energy subspace for time-periodic Schrödinger operators
-- Credit: @para1lel
-- Separate approximation by regular spectral vectors from their propagation estimates.

namespace OMA.R_arxiv_2602_05719_R1

open Filter MeasureTheory OMA.S_arxiv_2602_05719

private theorem restrictedNorm_le_add {X : Type} [MeasurableSpace X]
    {m ν : Measure X} (hν : ν ≤ m) (f g : Lp ℂ 2 m) :
    (eLpNorm (f : X → ℂ) 2 ν).toReal ≤ ‖f - g‖ + (eLpNorm (g : X → ℂ) 2 ν).toReal := by
  have heq : ((f - g : Lp ℂ 2 m) : X → ℂ) =ᵐ[ν] (f : X → ℂ) - (g : X → ℂ) :=
    ae_mono hν (Lp.coeFn_sub f g)
  have hfmeas : AEStronglyMeasurable (f : X → ℂ) ν :=
    (Lp.aestronglyMeasurable f).mono_measure hν
  have hgmeas : AEStronglyMeasurable (g : X → ℂ) ν :=
    (Lp.aestronglyMeasurable g).mono_measure hν
  have htriangle : eLpNorm (f : X → ℂ) 2 ν ≤
      eLpNorm ((f - g : Lp ℂ 2 m) : X → ℂ) 2 ν + eLpNorm (g : X → ℂ) 2 ν := by
    simpa only [sub_add_cancel, ← eLpNorm_congr_ae heq] using
      eLpNorm_add_le (hfmeas.sub hgmeas) hgmeas (by norm_num : (1 : ENNReal) ≤ 2)
  have hdiff := eLpNorm_mono_measure (p := 2) ((f - g : Lp ℂ 2 m) : X → ℂ) hν
  have hgtop := ((eLpNorm_mono_measure (p := 2) (g : X → ℂ) hν).trans_lt
    (Lp.eLpNorm_lt_top g)).ne
  have hsum := ENNReal.add_ne_top.mpr ⟨Lp.eLpNorm_ne_top (f - g), hgtop⟩
  calc
    _ ≤ (eLpNorm ((f - g : Lp ℂ 2 m) : X → ℂ) 2 m + eLpNorm (g : X → ℂ) 2 ν).toReal :=
      ENNReal.toReal_mono hsum (htriangle.trans (add_le_add hdiff le_rfl))
    _ = _ := by rw [ENNReal.toReal_add (Lp.eLpNorm_ne_top (f - g)) hgtop, ← Lp.norm_def]

private theorem highEnergyNorm_le_add {d : ℕ} (E : ℝ) (ψ χ : State d) :
    highEnergyNorm E ψ ≤ ‖ψ - χ‖ + highEnergyNorm E χ := by
  let ν := (volume : Measure (Position d)).restrict {ξ | E < kineticEnergy ξ}
  let F := Lp.fourierTransformₗᵢ (Position d) ℂ
  have hν : ν ≤ volume := Measure.restrict_le_self
  have hbound := restrictedNorm_le_add hν (F ψ) (F χ)
  rw [← F.map_sub ψ χ, F.norm_map] at hbound
  exact hbound

/-- Kinetic-domain vectors are dense in the orthogonal complement of the monodromy eigenvectors. -/
def H1 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (A : Finset (Submodule ℝ (Position d))),
    ⊥ ∈ A → ⊤ ∈ A → (∀ S ∈ A, ∀ T ∈ A, S ⊓ T ∈ A) →
    (∃ S ∈ A, S ≠ ⊥ ∧ S ≠ ⊤) →
    ∀ (μ : ℝ), 0 < μ → μ < 1 / 2 →
    ∀ (V : (S : Submodule ℝ (Position d)) → ℝ × ↥(Sᗮ) → ℝ),
    (∀ S ∈ A, S ≠ ⊤ → isShortRange μ (V S)) →
    ∀ (U : ℝ → ℝ → State d ≃ₗᵢ[ℂ] State d), isPropagator (totalPotential A V) U →
    ∀ (ψ : State d),
    (∀ (φ : State d) (z : ℂ), U 1 0 φ = z • φ → inner ℂ φ ψ = 0) →
    ∀ δ : ℝ, 0 < δ → ∃ χ : State d,
      MemLp (kineticProduct χ) 2 volume ∧ ‖ψ - χ‖ < δ ∧
      (∀ (φ : State d) (z : ℂ), U 1 0 φ = z • φ → inner ℂ φ χ = 0)

/-- The high-energy propagation estimates are needed only for data in the kinetic domain. -/
def H2 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (A : Finset (Submodule ℝ (Position d))),
    ⊥ ∈ A → ⊤ ∈ A → (∀ S ∈ A, ∀ T ∈ A, S ⊓ T ∈ A) →
    (∃ S ∈ A, S ≠ ⊥ ∧ S ≠ ⊤) →
    ∀ (μ : ℝ), 0 < μ → μ < 1 / 2 →
    ∀ (V : (S : Submodule ℝ (Position d)) → ℝ × ↥(Sᗮ) → ℝ),
    (∀ S ∈ A, S ≠ ⊤ → isShortRange μ (V S)) →
    ∀ (U : ℝ → ℝ → State d ≃ₗᵢ[ℂ] State d), isPropagator (totalPotential A V) U →
    ∀ (χ : State d), MemLp (kineticProduct χ) 2 volume →
    (∀ (φ : State d) (z : ℂ), U 1 0 φ = z • φ → inner ℂ φ χ = 0) →
    hasFiniteEnergyAlong atTop (fun t => U t 0 χ) ∧
    hasFiniteEnergyAlong atBot (fun t => U t 0 χ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_05719.main := by
  intro hdensity hregular d hd A hbot htop hinter hproper μ hμ hμ' V hV U hU ψ hψ
  have htransfer (direction : Filter ℝ)
      (h : ∀ (χ : State d), MemLp (kineticProduct χ) 2 volume →
        (∀ (φ : State d) (z : ℂ), U 1 0 φ = z • φ → inner ℂ φ χ = 0) →
        hasFiniteEnergyAlong direction (fun t => U t 0 χ)) :
      hasFiniteEnergyAlong direction (fun t => U t 0 ψ) := by
    intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    obtain ⟨χ, hχ, hclose, horth⟩ :=
      hdensity d hd A hbot htop hinter hproper μ hμ hμ' V hV U hU ψ hψ (ε / 2) hhalf
    obtain ⟨E, hE, htail⟩ := h χ hχ horth (ε / 2) hhalf
    refine ⟨E, hE, ?_⟩
    filter_upwards [htail] with t ht
    have hbound := highEnergyNorm_le_add E (U t 0 ψ) (U t 0 χ)
    rw [← (U t 0).map_sub ψ χ, (U t 0).norm_map] at hbound
    linarith
  exact ⟨htransfer atTop (fun χ hχ horth =>
      (hregular d hd A hbot htop hinter hproper μ hμ hμ' V hV U hU χ hχ horth).1),
    htransfer atBot (fun χ hχ horth =>
      (hregular d hd A hbot htop hinter hproper μ hμ hμ' V hV U hU χ hχ horth).2)⟩

end OMA.R_arxiv_2602_05719_R1
