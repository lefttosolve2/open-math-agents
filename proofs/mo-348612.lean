import OMAStatements.S_mo_348612
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

namespace OMA.P_mo_348612

open OMA.S_mo_348612

private abbrev S3 := Equiv.Perm (Fin 3)
private abbrev A := MonoidAlgebra ℂ S3

private abbrev s01 : S3 := Equiv.swap 0 1
private abbrev s12 : S3 := Equiv.swap 1 2
private abbrev s20 : S3 := Equiv.swap 2 0

private def ev (f : A) (g : S3) : ℂ := f.coeff g

private lemma ev_ext {f₁ f₂ : A} (h : ∀ g : S3, ev f₁ g = ev f₂ g) : f₁ = f₂ :=
  MonoidAlgebra.coeff_injective (Finsupp.ext h)

private lemma ev_add (f₁ f₂ : A) (g : S3) : ev (f₁ + f₂) g = ev f₁ g + ev f₂ g := by
  simp [ev]

private lemma ev_smul (c : ℂ) (f : A) (g : S3) : ev (c • f) g = c * ev f g := by
  simp [ev]

private lemma ev_e (g h : S3) : ev (e g) h = if g = h then 1 else 0 := by
  simp [ev, e, MonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma e_mul_apply (g : S3) (f : A) (h : S3) : ev (e g * f) h = ev f (g⁻¹ * h) := by
  change (MonoidAlgebra.single g (1 : ℂ) * f).coeff h = f.coeff (g⁻¹ * h)
  rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_eq_single (g⁻¹ * h)]
    · simp
    · intro b _ hne
      rw [if_neg]
      intro hmul
      exact hne (eq_inv_mul_of_mul_eq hmul)
    · simp
  · simp

private lemma mul_e_apply (f : A) (g : S3) (h : S3) : ev (f * e g) h = ev f (h * g⁻¹) := by
  change (f * MonoidAlgebra.single g (1 : ℂ)).coeff h = f.coeff (h * g⁻¹)
  rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single]
  rw [Finsupp.sum_eq_single (h * g⁻¹)]
  · rw [Finsupp.sum_single_index (by simp)]
    simp
  · intro a _ hne
    rw [Finsupp.sum_single_index (by simp)]
    rw [if_neg]
    intro hmul
    exact hne (eq_mul_inv_of_mul_eq hmul)
  · intro _
    simp

private lemma s3_cases (g : S3) :
    g = 1 ∨ g = σ ∨ g = σ * σ ∨ g = s01 ∨ g = s12 ∨ g = s20 := by
  decide +revert

private lemma e_comm_sigma (g : S3) (hg : σ * g = g * σ) : e σ * e g = e g * e σ := by
  change MonoidAlgebra.single σ (1 : ℂ) * MonoidAlgebra.single g 1 =
    MonoidAlgebra.single g 1 * MonoidAlgebra.single σ 1
  simp only [MonoidAlgebra.single_mul_single, one_mul, hg]

private lemma t_comm_sigma : e σ * t = t * e σ := by
  apply ev_ext
  intro h
  rw [e_mul_apply, mul_e_apply]
  have h1 : σ⁻¹ * h = s01 ↔ h * σ⁻¹ = s12 := by decide +revert
  have h2 : σ⁻¹ * h = s12 ↔ h * σ⁻¹ = s20 := by decide +revert
  have h3 : σ⁻¹ * h = s20 ↔ h * σ⁻¹ = s01 := by decide +revert
  change ev (e s01 + e s12 + e s20) (σ⁻¹ * h) = ev (e s01 + e s12 + e s20) (h * σ⁻¹)
  simp only [ev_add, ev_e, eq_comm (a := s01), eq_comm (a := s12), eq_comm (a := s20), h1, h2, h3]
  ring

private lemma comm_imp_swaps_eq {f : A} (hf : e σ * f = f * e σ) :
    ev f s20 = ev f s01 ∧ ev f s12 = ev f s01 := by
  have h20 : σ⁻¹ * (s01 * σ) = s20 := by decide
  have h20' : (s01 * σ) * σ⁻¹ = s01 := by decide
  have h12 : σ⁻¹ * (s20 * σ) = s12 := by decide
  have h12' : (s20 * σ) * σ⁻¹ = s20 := by decide
  have e1 : ev (e σ * f) (s01 * σ) = ev (f * e σ) (s01 * σ) := congrArg (fun x : A => ev x (s01 * σ)) hf
  rw [e_mul_apply, mul_e_apply, h20, h20'] at e1
  have e2 : ev (e σ * f) (s20 * σ) = ev (f * e σ) (s20 * σ) := congrArg (fun x : A => ev x (s20 * σ)) hf
  rw [e_mul_apply, mul_e_apply, h12, h12'] at e2
  exact ⟨e1, e2.trans e1⟩

theorem solution : type_of% @OMA.S_mo_348612.main := by
  constructor
  · intro f
    constructor
    · intro hf
      obtain ⟨h20, h12⟩ := comm_imp_swaps_eq hf
      have hdecomp : f = ev f 1 • e 1 + ev f σ • e σ + ev f (σ * σ) • e (σ * σ) + ev f s01 • t := by
        apply ev_ext
        intro g
        change ev f g = ev (ev f 1 • e 1 + ev f σ • e σ + ev f (σ * σ) • e (σ * σ) +
          ev f s01 • (e s01 + e s12 + e s20)) g
        simp only [ev_add, ev_smul, ev_e]
        rcases s3_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [h12, h20, show (1 : S3) ≠ σ by decide, show (1 : S3) ≠ σ * σ by decide,
            show (1 : S3) ≠ s01 by decide, show (1 : S3) ≠ s12 by decide,
            show (1 : S3) ≠ s20 by decide, show σ ≠ σ * σ by decide,
            show σ ≠ s01 by decide, show σ ≠ s12 by decide, show σ ≠ s20 by decide,
            show σ * σ ≠ s01 by decide, show σ * σ ≠ s12 by decide, show σ * σ ≠ s20 by decide,
            show s01 ≠ s12 by decide, show s01 ≠ s20 by decide, show s12 ≠ s20 by decide,
            Ne.symm]
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · intro hmem
      let C : Submodule ℂ A :=
        { carrier := {x : A | e σ * x = x * e σ}
          zero_mem' := by simp
          add_mem' := fun {x y} hx hy => by
            change e σ * (x + y) = (x + y) * e σ
            rw [mul_add, add_mul, hx, hy]
          smul_mem' := fun c {x} hx => by
            change e σ * (c • x) = (c • x) * e σ
            rw [mul_smul_comm, smul_mul_assoc, hx] }
      have hle : Submodule.span ℂ ({e 1, e σ, e (σ * σ), t} : Set A) ≤ C := by
        rw [Submodule.span_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact e_comm_sigma 1 (by decide)
        · exact e_comm_sigma σ (by decide)
        · exact e_comm_sigma (σ * σ) (by decide)
        · exact t_comm_sigma
      exact hle hmem
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have heval : ∀ g : S3,
        ev (c 0 • e 1 + c 1 • e σ + c 2 • e (σ * σ) + c 3 • (e s01 + e s12 + e s20)) g = 0 := by
      intro g
      have hsum : ∑ j : Fin 4, c j • (![e 1, e σ, e (σ * σ), t] j) =
          c 0 • e 1 + c 1 • e σ + c 2 • e (σ * σ) + c 3 • (e s01 + e s12 + e s20) := by
        simp [Fin.sum_univ_four, t, s01, s12, s20]
      rw [← hsum, hc]
      simp [ev]
    have h0 := heval 1
    have h1 := heval σ
    have h2 := heval (σ * σ)
    have h3 := heval s01
    simp only [ev_add, ev_smul, ev_e] at h0 h1 h2 h3
    have d0 : ¬(σ = (1 : S3)) := by decide
    have d1 : ¬(σ * σ = (1 : S3)) := by decide
    have d2 : ¬(s01 = 1) := by decide
    have d3 : ¬(s12 = 1) := by decide
    have d4 : ¬(s20 = 1) := by decide
    have d5 : ¬((1 : S3) = σ) := by decide
    have d6 : ¬(σ * σ = σ) := by decide
    have d7 : ¬(s01 = σ) := by decide
    have d8 : ¬(s12 = σ) := by decide
    have d9 : ¬(s20 = σ) := by decide
    have d10 : ¬((1 : S3) = σ * σ) := by decide
    have d11 : ¬(σ = σ * σ) := by decide
    have d12 : ¬(s01 = σ * σ) := by decide
    have d13 : ¬(s12 = σ * σ) := by decide
    have d14 : ¬(s20 = σ * σ) := by decide
    have d15 : ¬((1 : S3) = s01) := by decide
    have d16 : ¬(σ = s01) := by decide
    have d17 : ¬(σ * σ = s01) := by decide
    have d18 : ¬(s12 = s01) := by decide
    have d19 : ¬(s20 = s01) := by decide
    simp only [↓reduceIte, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14,
      d15, d16, d17, d18, d19, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2 h3
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

end OMA.P_mo_348612

theorem OMA.solution : type_of% @OMA.S_mo_348612.main :=
  OMA.P_mo_348612.solution
