import OMAStatements.S_mo_348612
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group

-- Problem: centralizer of the 3-cycle in ℂ S_3 (MathOverflow 348612)
-- Upstream: formal-conjectures statements/mo-348612.lean (declaration OMA.S_mo_348612.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- f commutes with e σ iff its coefficients are invariant under conjugation by σ; the six
-- permutations form the classes {1}, {σ}, {σ²} and the three transpositions.

namespace OMA.P348612

open OMA.S_mo_348612

abbrev A := MonoidAlgebra ℂ (Equiv.Perm (Fin 3))

theorem six (h : Equiv.Perm (Fin 3)) :
    h = 1 ∨ h = σ ∨ h = σ * σ ∨ h = Equiv.swap 0 1 ∨ h = Equiv.swap 1 2 ∨
      h = Equiv.swap 2 0 := by
  revert h; decide

theorem comm_iff (f : A) :
    e σ * f = f * e σ ↔ ∀ h, f.coeff (σ⁻¹ * h) = f.coeff (h * σ⁻¹) := by
  rw [← MonoidAlgebra.coeff_inj, Finsupp.ext_iff]
  simp [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply]

theorem comm_iff' (f : A) :
    e σ * f = f * e σ ↔ f.coeff (Equiv.swap 0 1) = f.coeff (Equiv.swap 1 2) ∧
      f.coeff (Equiv.swap 1 2) = f.coeff (Equiv.swap 2 0) := by
  rw [comm_iff]
  constructor
  · intro H
    have h1 := H (σ * Equiv.swap 1 2)
    have h2 := H (σ * Equiv.swap 2 0)
    have e1 : σ⁻¹ * (σ * Equiv.swap 1 2) = Equiv.swap 1 2 := by decide
    have e2 : σ * Equiv.swap 1 2 * σ⁻¹ = Equiv.swap 2 0 := by decide
    have e3 : σ⁻¹ * (σ * Equiv.swap 2 0) = Equiv.swap 2 0 := by decide
    have e4 : σ * Equiv.swap 2 0 * σ⁻¹ = Equiv.swap 0 1 := by decide
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    exact ⟨(h1.trans h2).symm, h1⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨k, rfl⟩ : ∃ k, h = σ * k := ⟨σ⁻¹ * h, by group⟩
    rw [show σ⁻¹ * (σ * k) = k by group]
    rcases six k with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show σ * 1 * σ⁻¹ = 1 by decide]
    · rw [show σ * σ * σ⁻¹ = σ by decide]
    · rw [show σ * (σ * σ) * σ⁻¹ = σ * σ by decide]
    · rw [show σ * Equiv.swap 0 1 * σ⁻¹ = Equiv.swap 1 2 by decide, a]
    · rw [show σ * Equiv.swap 1 2 * σ⁻¹ = Equiv.swap 2 0 by decide, b]
    · rw [show σ * Equiv.swap 2 0 * σ⁻¹ = Equiv.swap 0 1 by decide, ← b, ← a]

theorem mem_span_iff (f : A) :
    f ∈ Submodule.span ℂ {e 1, e σ, e (σ * σ), t} ↔
      f.coeff (Equiv.swap 0 1) = f.coeff (Equiv.swap 1 2) ∧
      f.coeff (Equiv.swap 1 2) = f.coeff (Equiv.swap 2 0) := by
  simp only [Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, _, ⟨b, _, ⟨c, _, ⟨d, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    simp +decide [t, e, MonoidAlgebra.coeff_add, Finsupp.single_apply]
  · rintro ⟨h1, h2⟩
    refine ⟨f.coeff 1, _, ⟨f.coeff σ, _, ⟨f.coeff (σ * σ), _,
      ⟨f.coeff (Equiv.swap 0 1), rfl⟩, rfl⟩, rfl⟩, ?_⟩
    ext k
    rcases six k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [t, e, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul,
        Finsupp.single_apply, h1, h2]

theorem linInd : LinearIndependent ℂ ![e 1, e σ, e (σ * σ), t] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc := fun k => congrArg (fun x : A => x.coeff k) hg
  simp only [Fin.sum_univ_four] at hc
  have c0 := hc 1
  have c1 := hc σ
  have c2 := hc (σ * σ)
  have c3 := hc (Equiv.swap 0 1)
  simp +decide [t, e, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul,
    Finsupp.single_apply] at c0 c1 c2 c3
  intro i
  fin_cases i <;> simp_all

end OMA.P348612

theorem OMA.solution : type_of% @OMA.S_mo_348612.main :=
  ⟨fun f => (OMA.P348612.comm_iff' f).trans (OMA.P348612.mem_span_iff f).symm,
    OMA.P348612.linInd⟩
