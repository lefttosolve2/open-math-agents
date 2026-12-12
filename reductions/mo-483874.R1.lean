import OMAStatements.S_mo_483874

-- Reduction of mo-483874 via straight-line Moser steps.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_483874_R1

open ContinuousAlternatingMap OMA.S_mo_483874
open scoped Manifold ContDiff

/-- The space of closed forms standard at infinity admits a polygonal path
from the input to the standard form through pointwise nondegenerate forms. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ form : PhaseSpace n → PhaseSpace n [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiff ℝ ∞ form → (∀ x, extDeriv form x = 0) →
      (∀ x v, (∀ w, form x ![v, w] = 0) → v = 0) →
      (∃ K : Set (PhaseSpace n), IsCompact K ∧
        ∀ x ∉ K, ∀ v w, form x ![v, w] = standard v w) →
      ∃ (m : ℕ) (forms : ℕ → PhaseSpace n → PhaseSpace n [⋀^Fin 2]→L[ℝ] ℝ)
        (K : Set (PhaseSpace n)),
        forms 0 = form ∧ (∀ x v w, forms m x ![v, w] = standard v w) ∧
        IsCompact K ∧
        (∀ i ≤ m, ContDiff ℝ ∞ (forms i) ∧ (∀ x, extDeriv (forms i) x = 0) ∧
          ∀ x ∉ K, forms i x = form x) ∧
        ∀ i < m, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
          (∀ w, (1 - t) * forms i x ![v, w] + t * forms (i + 1) x ![v, w] = 0) →
          v = 0

/-- A straight segment of symplectic forms with fixed values off a compact
set admits a Moser diffeomorphism between its endpoints. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ a b : PhaseSpace n → PhaseSpace n [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      (∀ x, extDeriv a x = 0) → (∀ x, extDeriv b x = 0) →
      (∃ K : Set (PhaseSpace n), IsCompact K ∧ ∀ x ∉ K, a x = b x) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
        (∀ w, (1 - t) * a x ![v, w] + t * b x ![v, w] = 0) → v = 0) →
      ∃ e : Diffeomorph (𝓘(ℝ, PhaseSpace n)) (𝓘(ℝ, PhaseSpace n))
          (PhaseSpace n) (PhaseSpace n) ∞,
        ∀ x v w, a x ![v, w] =
          b (e x) ![fderiv ℝ (fun z => e z) x v, fderiv ℝ (fun z => e z) x w]

private theorem fderiv_trans {n : ℕ}
    (e f : Diffeomorph (𝓘(ℝ, PhaseSpace n)) (𝓘(ℝ, PhaseSpace n))
      (PhaseSpace n) (PhaseSpace n) ∞) (x v : PhaseSpace n) :
    fderiv ℝ (fun z => e.trans f z) x v =
      fderiv ℝ (fun z => f z) (e x) (fderiv ℝ (fun z => e z) x v) := by
  change fderiv ℝ (f ∘ e) x v = _
  rw [fderiv_comp x (f.contDiff.differentiable (by simp) (e x))
    (e.contDiff.differentiable (by simp) x)]
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_mo_483874.main := by
  intro hChain hMoser n hn form hSmooth hClosed hNondeg hInfinity
  obtain ⟨m, forms, K, hStart, hEnd, hK, hForm, hSegment⟩ :=
    hChain n hn form hSmooth hClosed hNondeg hInfinity
  have hPullback (i : ℕ) (hi : i ≤ m) :
      ∃ e : Diffeomorph (𝓘(ℝ, PhaseSpace n)) (𝓘(ℝ, PhaseSpace n))
          (PhaseSpace n) (PhaseSpace n) ∞,
        ∀ x v w, form x ![v, w] =
          forms i (e x) ![fderiv ℝ (fun z => e z) x v, fderiv ℝ (fun z => e z) x w] := by
    induction i with
    | zero =>
      refine ⟨Diffeomorph.refl (𝓘(ℝ, PhaseSpace n)) (PhaseSpace n) ∞, ?_⟩
      intro x v w
      change form x ![v, w] = forms 0 x ![fderiv ℝ id x v, fderiv ℝ id x w]
      rw [hStart, fderiv_id]
      rfl
    | succ i ih =>
      have hi' : i < m := by omega
      obtain ⟨e, he⟩ := ih hi'.le
      obtain ⟨f, hf⟩ := hMoser n hn (forms i) (forms (i + 1))
        (hForm i hi'.le).1 (hForm (i + 1) hi).1
        (hForm i hi'.le).2.1 (hForm (i + 1) hi).2.1
        ⟨K, hK, fun x hx => ((hForm i hi'.le).2.2 x hx).trans
          ((hForm (i + 1) hi).2.2 x hx).symm⟩ (hSegment i hi')
      refine ⟨e.trans f, fun x v w => ?_⟩
      rw [he x v w, hf, fderiv_trans, fderiv_trans]
      rfl
  obtain ⟨e, he⟩ := hPullback m le_rfl
  exact ⟨e, fun x v w => (he x v w).trans (hEnd _ _ _)⟩

end OMA.R_mo_483874_R1
