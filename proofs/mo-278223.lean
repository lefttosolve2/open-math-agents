import OMAStatements.S_mo_278223
import Mathlib

/-!
Every error set is contained in a pointwise product of finitely many finite sets.
Composition: the error of f ∘ g at (x, y) is d1 * f e * d2 with d1, d2 errors of f and e an error of g.
Product, (←): the error is e * [f x, z] * ([f y, e'] * e' * [f y, g x]) with z = f y * e' * g x * (f y)⁻¹ * (g x)⁻¹.
Product, (→): take f = g = id; every commutator [a, b] is the error of x ↦ x * x at (b, b⁻¹ * a * b).
-/

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_278223.main := by
  intro G _
  refine ⟨fun f g hf hg => ?_, ⟨fun h => ?_, fun hC f g hf hg => ?_⟩⟩
  · unfold OMA.S_mo_278223.Almost at hf hg ⊢
    refine ((hf.mul (hg.image f)).mul hf).subset ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    show f (g (x * y)) * (f (g x) * f (g y))⁻¹ ∈ _
    obtain ⟨e, he⟩ : ∃ e, e = g (x * y) * (g x * g y)⁻¹ := ⟨_, rfl⟩
    have hgu : g (x * y) = e * (g x * g y) := by rw [he]; group
    have key : f (g (x * y)) * (f (g x) * f (g y))⁻¹ =
        (f (e * (g x * g y)) * (f e * f (g x * g y))⁻¹) * f e *
          (f (g x * g y) * (f (g x) * f (g y))⁻¹) := by
      rw [hgu]; group
    rw [key]
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_range_self (e, g x * g y))
      (Set.mem_image_of_mem f ⟨(x, y), he.symm⟩)) (Set.mem_range_self (g x, g y))
  · have hid : OMA.S_mo_278223.Almost (id : G → G) := by
      refine (Set.finite_singleton (1 : G)).subset ?_
      rintro _ ⟨⟨x, y⟩, rfl⟩
      show (x * y) * (x * y)⁻¹ ∈ ({1} : Set G)
      exact Set.mem_singleton_iff.mpr (mul_inv_cancel _)
    have h2 := h id id hid hid
    unfold OMA.S_mo_278223.Almost at h2
    refine h2.subset ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨(b, b⁻¹ * a * b), ?_⟩
    show (b * (b⁻¹ * a * b)) * (b * (b⁻¹ * a * b)) *
      ((b * b) * ((b⁻¹ * a * b) * (b⁻¹ * a * b)))⁻¹ = a * b * a⁻¹ * b⁻¹
    group
  · unfold OMA.S_mo_278223.Almost at hf hg ⊢
    refine ((hf.mul hC).mul ((hC.mul hg).mul hC)).subset ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    show f (x * y) * g (x * y) * ((f x * g x) * (f y * g y))⁻¹ ∈ _
    obtain ⟨e, he⟩ : ∃ e, e = f (x * y) * (f x * f y)⁻¹ := ⟨_, rfl⟩
    obtain ⟨e', he'⟩ : ∃ e', e' = g (x * y) * (g x * g y)⁻¹ := ⟨_, rfl⟩
    have hfu : f (x * y) = e * (f x * f y) := by rw [he]; group
    have hgu : g (x * y) = e' * (g x * g y) := by rw [he']; group
    have key : f (x * y) * g (x * y) * ((f x * g x) * (f y * g y))⁻¹ =
        e * (f x * (f y * e' * g x * (f y)⁻¹ * (g x)⁻¹) * (f x)⁻¹ *
          (f y * e' * g x * (f y)⁻¹ * (g x)⁻¹)⁻¹) *
        ((f y * e' * (f y)⁻¹ * e'⁻¹) * e' * (f y * g x * (f y)⁻¹ * (g x)⁻¹)) := by
      rw [hfu, hgu]; group
    rw [key]
    exact Set.mul_mem_mul (Set.mul_mem_mul ⟨(x, y), he.symm⟩
      (Set.mem_range_self (f x, f y * e' * g x * (f y)⁻¹ * (g x)⁻¹)))
      (Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_range_self (f y, e')) ⟨(x, y), he'.symm⟩)
        (Set.mem_range_self (f y, g x)))
