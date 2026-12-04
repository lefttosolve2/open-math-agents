import OMAStatements.S_mo_346180
import Mathlib

namespace OMA.P_mo_346180

open Set MvPolynomial

theorem part1 {R : Type*} [CommRing R] (I : Ideal R) (Q : Finset (Ideal R)) (f : R)
    (hQ : Q.inf id = I) (hprim : ∀ J ∈ Q, J.IsPrimary) (g : R) :
    (∃ n : ℕ, f ^ n * g ∈ I) ↔ ∀ J ∈ Q, f ∉ J.radical → g ∈ J := by
  classical
  have hmem : ∀ x : R, x ∈ I ↔ ∀ J ∈ Q, x ∈ J := by
    intro x
    rw [← hQ, Submodule.mem_finsetInf]
    rfl
  constructor
  · rintro ⟨n, hn⟩ J hJ hf
    have h1 : g * f ^ n ∈ J := by
      rw [mul_comm]
      exact (hmem _).1 hn J hJ
    rcases (Ideal.isPrimary_iff.1 (hprim J hJ)).2 h1 with h | h
    · exact h
    · exact absurd (Ideal.mem_radical_of_pow_mem h) hf
  · intro h
    have key : ∀ S : Finset (Ideal R), (∀ J ∈ S, ∃ m : ℕ, f ^ m * g ∈ J) →
        ∃ n : ℕ, ∀ J ∈ S, f ^ n * g ∈ J := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, fun J hJ => absurd hJ (Finset.notMem_empty J)⟩
      | insert a s ha ih =>
        intro hS
        obtain ⟨n₁, hn₁⟩ := hS a (Finset.mem_insert_self a s)
        obtain ⟨n₂, hn₂⟩ := ih (fun J hJ => hS J (Finset.mem_insert_of_mem hJ))
        refine ⟨n₁ + n₂, ?_⟩
        intro J hJ
        rcases Finset.mem_insert.1 hJ with rfl | hJ'
        · have e : f ^ (n₁ + n₂) * g = f ^ n₂ * (f ^ n₁ * g) := by ring
          rw [e]
          exact Ideal.mul_mem_left _ _ hn₁
        · have e : f ^ (n₁ + n₂) * g = f ^ n₁ * (f ^ n₂ * g) := by ring
          rw [e]
          exact Ideal.mul_mem_left _ _ (hn₂ J hJ')
    have hex : ∀ J ∈ Q, ∃ m : ℕ, f ^ m * g ∈ J := by
      intro J hJ
      by_cases hf : f ∈ J.radical
      · obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.1 hf
        exact ⟨m, Ideal.mul_mem_right _ _ hm⟩
      · refine ⟨0, ?_⟩
        rw [pow_zero, one_mul]
        exact h J hJ hf
    obtain ⟨n, hn⟩ := key Q hex
    exact ⟨n, (hmem _).2 hn⟩

theorem part2 {k σ : Type*} [Field k] [IsAlgClosed k] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    zeroLocus k (vanishingIdeal k (zeroLocus k I \ {x | aeval x f = 0})) =
      {x : σ → k | ∀ g : MvPolynomial σ k, (∃ n : ℕ, f ^ n * g ∈ I) → aeval x g = 0} := by
  ext x
  rw [mem_zeroLocus_iff, Set.mem_setOf_eq]
  constructor
  · rintro hx g ⟨n, hn⟩
    apply hx
    rw [mem_vanishingIdeal_iff]
    intro y hy
    have h1 : aeval y (f ^ n * g) = 0 := (mem_zeroLocus_iff.1 hy.1) _ hn
    rw [map_mul, map_pow] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (pow_ne_zero n hy.2)
    · exact h
  · intro hx h hh
    rw [mem_vanishingIdeal_iff] at hh
    have h1 : f * h ∈ vanishingIdeal k (zeroLocus k I) := by
      rw [mem_vanishingIdeal_iff]
      intro y hy
      rw [map_mul]
      by_cases hf : aeval y f = 0
      · rw [hf, zero_mul]
      · rw [hh y ⟨hy, hf⟩, mul_zero]
    rw [vanishingIdeal_zeroLocus_eq_radical] at h1
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.1 h1
    rw [mul_pow] at hn
    have h2 := hx (h ^ n) ⟨n, hn⟩
    rw [map_pow] at h2
    exact eq_zero_of_pow_eq_zero h2

end OMA.P_mo_346180

theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  refine ⟨?_, ?_⟩
  · intro R _ I Q f hQ hprim g
    exact OMA.P_mo_346180.part1 I Q f hQ hprim g
  · intro k σ _ _ _ I f
    exact OMA.P_mo_346180.part2 I f
