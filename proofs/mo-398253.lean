import OMAStatements.S_mo_398253
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

-- Problem: k <= N - 2 skewforms have a common 2-dimensional isotropic subspace
-- (MathOverflow 398253)
-- Credit: @yhay81
-- Fix u ≠ 0. The kernel of v ↦ (α_i(u, v))_i has dimension ≥ N - k ≥ 2 and contains u, so it
-- has some v outside the line through u; span{u, v} is isotropic for every alternating α_i.

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_398253.main := by
  intro F _ V _ _ _ k α halt hdim
  have hpos : 0 < finrank F V := by omega
  obtain ⟨u, hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := V)).1 hpos
  let φ : V →ₗ[F] (Fin k → F) := LinearMap.pi (fun i => α i u)
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hr : finrank F (LinearMap.range φ) ≤ k := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  have hker : 2 ≤ finrank F (LinearMap.ker φ) := by omega
  have hmemker : ∀ v, v ∈ LinearMap.ker φ ↔ ∀ i, α i u v = 0 := by
    intro v
    rw [LinearMap.mem_ker]
    constructor
    · intro h i; exact congrFun h i
    · intro h; funext i; exact h i
  obtain ⟨v, hvk, hvu⟩ : ∃ v ∈ LinearMap.ker φ, v ∉ Submodule.span F {u} := by
    by_contra hc
    push Not at hc
    have hle : LinearMap.ker φ ≤ Submodule.span F {u} := fun v hv => hc v hv
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton hu] at this
    omega
  have hli : LinearIndependent F ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]
    intro a ha
    exact hvu (Submodule.mem_span_singleton.2 ⟨a, ha⟩)
  refine ⟨Submodule.span F (Set.range ![u, v]), ?_, ?_⟩
  · rw [finrank_span_eq_card hli]; simp
  · intro i
    have huv : α i u v = 0 := (hmemker v).1 hvk i
    have hvu' : α i v u = 0 := by
      have h := halt i (u + v)
      simp only [map_add, LinearMap.add_apply, halt i u, halt i v, huv, zero_add,
        add_zero] at h
      exact h
    have hgen : ∀ x ∈ Set.range ![u, v], ∀ y ∈ Set.range ![u, v], α i x y = 0 := by
      rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
      fin_cases a <;> fin_cases b <;> simp [halt, huv, hvu']
    have hstep : ∀ x ∈ Set.range ![u, v],
        Submodule.span F (Set.range ![u, v]) ≤ LinearMap.ker (α i x) := by
      intro x hx
      rw [Submodule.span_le]
      intro y hy
      exact hgen x hx y hy
    intro x hx y hy
    have hle : Submodule.span F (Set.range ![u, v]) ≤ LinearMap.ker ((α i).flip y) := by
      rw [Submodule.span_le]
      intro x' hx'
      exact hstep x' hx' hy
    exact hle hx
