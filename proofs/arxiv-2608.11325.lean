import OMAStatements.S_arxiv_2608_11325
import Mathlib

namespace Ax260811325

open Polynomial OMA.S_arxiv_2608_11325

theorem alg {R : Type*} [CommRing R] (x : R) (c h ρ : ℕ → ℕ) (n : ℕ)
    (hc : ∀ k, c k = h k + ρ k + ρ (k + 1)) (h0 : ρ 0 = 0) (hn : ρ (n + 1) = 0) :
    ∑ k ∈ Finset.range (n + 1), (c k : R) * x ^ k =
      ∑ k ∈ Finset.range (n + 1), (h k : R) * x ^ k +
        (1 + x) * ∑ k ∈ Finset.range (n + 1), (ρ (k + 1) : R) * x ^ k := by
  have key : ∑ k ∈ Finset.range (n + 1), (ρ k : R) * x ^ k
      = x * ∑ k ∈ Finset.range (n + 1), (ρ (k + 1) : R) * x ^ k := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ _ n, h0, hn]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have e : ∑ k ∈ Finset.range (n + 1), (c k : R) * x ^ k
      = ∑ k ∈ Finset.range (n + 1), (h k : R) * x ^ k
        + ∑ k ∈ Finset.range (n + 1), (ρ k : R) * x ^ k
        + ∑ k ∈ Finset.range (n + 1), (ρ (k + 1) : R) * x ^ k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hc k]
    push_cast
    ring
  rw [e, key]
  ring

theorem rank_bot (K : Type) [Field K] (C : ℕ → Type) [∀ k, AddCommGroup (C k)]
    [∀ k, Module K (C k)] (d : ∀ k, C (k + 1) →ₗ[K] C k) (n : ℕ)
    (hs : Subsingleton (C (n + 1))) : r C d (n + 1) = 0 := by
  show Module.finrank K (LinearMap.range (d n)) = 0
  have h0 : d n = 0 := LinearMap.ext (fun x => by rw [Subsingleton.elim x 0, map_zero]; rfl)
  rw [h0, LinearMap.range_zero, finrank_bot]

theorem part1 (K : Type) [Field K] (C : ℕ → Type) [∀ k, AddCommGroup (C k)]
    [∀ k, Module K (C k)] [∀ k, Module.Finite K (C k)] (d : ∀ k, C (k + 1) →ₗ[K] C k)
    (hd : ∀ k, d k ∘ₗ d (k + 1) = 0) (k : ℕ) :
    Module.finrank K (C k) = Module.finrank K (H C d k) + r C d k + r C d (k + 1) := by
  have hle : LinearMap.range (d k) ≤ Z C d k := by
    cases k with
    | zero => exact le_top
    | succ k => exact LinearMap.range_le_ker_iff.mpr (hd k)
  have h1 : Module.finrank K (H C d k)
      + Module.finrank K ((LinearMap.range (d k)).comap (Z C d k).subtype)
      = Module.finrank K (Z C d k) := Submodule.finrank_quotient_add_finrank _
  have h2 : Module.finrank K ((LinearMap.range (d k)).comap (Z C d k).subtype)
      = Module.finrank K (LinearMap.range (d k)) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 : Module.finrank K (Z C d k) + r C d k = Module.finrank K (C k) := by
    cases k with
    | zero =>
      show Module.finrank K (⊤ : Submodule K (C 0)) + 0 = _
      rw [finrank_top, add_zero]
    | succ k =>
      show Module.finrank K (LinearMap.ker (d k)) + Module.finrank K (LinearMap.range (d k)) = _
      rw [add_comm]
      exact LinearMap.finrank_range_add_finrank_ker (d k)
  have h4 : r C d (k + 1) = Module.finrank K (LinearMap.range (d k)) := rfl
  omega

theorem main' (K : Type) [Field K] (C : ℕ → Type) [∀ k, AddCommGroup (C k)]
    [∀ k, Module K (C k)] [∀ k, Module.Finite K (C k)] (d : ∀ k, C (k + 1) →ₗ[K] C k)
    (hd : ∀ k, d k ∘ₗ d (k + 1) = 0) (n : ℕ) (hs : ∀ k, n < k → Subsingleton (C k)) :
    (∀ k, Module.finrank K (C k) = Module.finrank K (H C d k) + r C d k + r C d (k + 1)) ∧
    (∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ[X]) * X ^ k =
      ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ[X]) * X ^ k +
        (1 + X) * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k) ∧
    (∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ) * (-1) ^ k =
      ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ) * (-1) ^ k) := by
  have p1 := part1 K C d hd
  have hn := rank_bot K C d n (hs (n + 1) (Nat.lt_succ_self n))
  refine ⟨p1, ?_, ?_⟩
  · exact alg (X : ℤ[X]) (fun k => Module.finrank K (C k))
      (fun k => Module.finrank K (H C d k)) (fun k => r C d k) n p1 rfl hn
  · have h := alg (-1 : ℤ) (fun k => Module.finrank K (C k))
      (fun k => Module.finrank K (H C d k)) (fun k => r C d k) n p1 rfl hn
    simp only [add_neg_cancel, zero_mul, add_zero] at h
    exact h

end Ax260811325

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11325.main := fun K _ C _ _ _ d hd n hs => Ax260811325.main' K C d hd n hs
