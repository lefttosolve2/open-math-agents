import OMAStatements.S_mo_316933
import Mathlib

open OMA.S_mo_316933

open Polynomial

namespace MO316933P

lemma solve (u p : ℂ) (hp : p.im ≠ 0) : ∃ α β : ℝ, (α : ℂ) + (β : ℂ) * p = u := by
  refine ⟨u.re - u.im / p.im * p.re, u.im / p.im, ?_⟩
  apply Complex.ext
  · simp
  · simp
    field_simp

lemma key (φ : ℝ[X] →ₗ[ℝ] ℂ) (A : Subalgebra ℝ ℝ[X]) (hA : ∀ f, f ∈ A ↔ φ f = 0)
    (v : ℂ) (hv : v.im ≠ 0) (a : ℝ[X]) (ha : a ∈ A) (hmul : ∀ h, φ (h * a) = v * φ h)
    (f0 : ℝ[X]) (hf0 : φ f0 ≠ 0) :
    IsCoatom A ∧ Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2 := by
  -- spanning
  have span : ∀ h : ℝ[X], φ h ≠ 0 → ∀ w : ℂ, ∃ α β : ℝ,
      φ (α • h + β • (h * a)) = w := by
    intro h hh w
    obtain ⟨α, β, hαβ⟩ := solve (w / φ h) v hv
    refine ⟨α, β, ?_⟩
    rw [map_add, map_smul, map_smul, hmul, Complex.real_smul, Complex.real_smul]
    have : w = ((α : ℂ) + (β : ℂ) * v) * φ h := by
      rw [hαβ]
      field_simp
    rw [this]
    ring
  constructor
  · constructor
    · intro htop
      apply hf0
      rw [← hA, htop]
      exact Algebra.mem_top
    · intro B hAB
      obtain ⟨h, hhB, hhA⟩ := SetLike.exists_of_lt hAB
      have hh : φ h ≠ 0 := fun e => hhA ((hA h).2 e)
      rw [eq_top_iff]
      intro f _
      obtain ⟨α, β, hαβ⟩ := span h hh (φ f)
      have h1 : f - (α • h + β • (h * a)) ∈ B := by
        apply hAB.le
        rw [hA, map_sub, hαβ, sub_self]
      have h2 : α • h + β • (h * a) ∈ B :=
        B.add_mem (B.smul_mem hhB α) (B.smul_mem (B.mul_mem hhB (hAB.le ha)) β)
      have := B.add_mem h1 h2
      simpa using this
  · have hker : Subalgebra.toSubmodule A = LinearMap.ker φ := by
      ext f
      rw [LinearMap.mem_ker, ← hA]
      rfl
    have hs : Function.Surjective φ := by
      intro w
      obtain ⟨α, β, e⟩ := span f0 hf0 w
      exact ⟨_, e⟩
    rw [hker, (LinearMap.quotKerEquivOfSurjective φ hs).finrank_eq, Complex.finrank_real_complex]

noncomputable def A1 (z : ℂ) : Subalgebra ℝ ℝ[X] where
  carrier := {f | aeval z (derivative f) = 0}
  mul_mem' := by
    intro f g hf hg
    simp only [Set.mem_setOf_eq] at *
    rw [derivative_mul, map_add, map_mul, map_mul, hf, hg]
    ring
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_setOf_eq] at *
    rw [derivative_add, map_add, hf, hg, add_zero]
  algebraMap_mem' := by
    intro r
    simp

noncomputable def A2 (z w : ℂ) : Subalgebra ℝ ℝ[X] where
  carrier := {f | aeval z f = aeval w f}
  mul_mem' := by
    intro f g hf hg
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul, map_mul, hf, hg]
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, map_add, hf, hg]
  algebraMap_mem' := by
    intro r
    simp

/-- the real quadratic with roots z and conj z -/
noncomputable def q (z : ℂ) : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)

lemma q_eval (z u : ℂ) : aeval u (q z) = (u - z) * (u - (starRingEnd ℂ) z) := by
  unfold q
  apply Complex.ext <;> simp [pow_two] <;> ring

lemma part1 (z : ℂ) (hz : z.im ≠ 0) : ∃ A : Subalgebra ℝ ℝ[X],
    (A : Set ℝ[X]) = {f | aeval z (derivative f) = 0} ∧ IsCoatom A ∧
      Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2 := by
  let φ : ℝ[X] →ₗ[ℝ] ℂ := (aeval z).toLinearMap ∘ₗ derivative
  have hφ : ∀ f, φ f = aeval z (derivative f) := fun f => rfl
  let a : ℝ[X] := C (1 / 3) * X ^ 3 - C z.re * X ^ 2 + C (z.re ^ 2 + z.im ^ 2) * X
  have hda : aeval z (derivative a) = 0 := by
    simp only [a, derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
      derivative_X, zero_mul, zero_add]
    apply Complex.ext <;> simp [pow_two] <;> ring
  have hva : (aeval z a).im = 2 / 3 * z.im ^ 3 := by
    simp only [a]
    simp [pow_succ, pow_two]
    ring
  refine ⟨A1 z, rfl, key φ (A1 z) (fun f => by rw [hφ]; rfl) (aeval z a) ?_ a hda ?_ X ?_⟩
  · rw [hva]
    positivity
  · intro h
    rw [hφ, hφ, derivative_mul, map_add, map_mul, map_mul, hda]
    ring
  · rw [hφ, derivative_X, map_one]
    exact one_ne_zero

lemma part2 (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hwz : w ≠ z)
    (hwz' : w ≠ (starRingEnd ℂ) z) : ∃ A : Subalgebra ℝ ℝ[X],
      (A : Set ℝ[X]) = {f | aeval z f = aeval w f} ∧ IsCoatom A ∧
        Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2 := by
  let φ : ℝ[X] →ₗ[ℝ] ℂ := (aeval z).toLinearMap - (aeval w).toLinearMap
  have hφ : ∀ f, φ f = aeval z f - aeval w f := fun f => rfl
  have hqwz : aeval z (q w) ≠ 0 := by
    rw [q_eval]
    refine mul_ne_zero (sub_ne_zero.2 (Ne.symm hwz)) (sub_ne_zero.2 ?_)
    intro e
    apply hwz'
    rw [e]
    simp
  have hqzw : aeval w (q z) ≠ 0 := by
    rw [q_eval]
    exact mul_ne_zero (sub_ne_zero.2 hwz) (sub_ne_zero.2 hwz')
  have hqzz : aeval z (q z) = 0 := by
    rw [q_eval]
    simp
  have hqww : aeval w (q w) = 0 := by
    rw [q_eval]
    simp
  obtain ⟨α1, β1, e1⟩ := solve (Complex.I / aeval z (q w)) z hz
  obtain ⟨α2, β2, e2⟩ := solve (Complex.I / aeval w (q z)) w hw
  let a : ℝ[X] := (C α1 + C β1 * X) * q w + (C α2 + C β2 * X) * q z
  have haz : aeval z a = Complex.I := by
    simp only [a, map_add, map_mul, aeval_C, aeval_X, hqzz, mul_zero, add_zero]
    simp only [Complex.coe_algebraMap] at *
    rw [e1]
    field_simp
  have haw : aeval w a = Complex.I := by
    simp only [a, map_add, map_mul, aeval_C, aeval_X, hqww, mul_zero, zero_add]
    simp only [Complex.coe_algebraMap] at *
    rw [e2]
    field_simp
  refine ⟨A2 z w, rfl, key φ (A2 z w) (fun f => by rw [hφ, sub_eq_zero]; rfl) Complex.I
    (by simp) a ?_ ?_ X ?_⟩
  · show aeval z a = aeval w a
    rw [haz, haw]
  · intro h
    rw [hφ, hφ, map_mul, map_mul, haz, haw]
    ring
  · rw [hφ, aeval_X, aeval_X]
    exact sub_ne_zero.2 (Ne.symm hwz)

end MO316933P

theorem OMA.solution : type_of% @OMA.S_mo_316933.main :=
  ⟨MO316933P.part1, fun z w hz hw h1 h2 => MO316933P.part2 z w hz hw h1 h2⟩
