import OMAStatements.S_mo_328156
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_328156

open Polynomial

theorem x173_bezout {R : Type*} [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (p nInv pInv : R) (h1 : nInv * (n : R) = 1) (h2 : pInv * p = 1) :
    ∃ U V : Polynomial R,
      U * eisensteinDerivPoly n + V * eisensteinPoly n p = 1 := by
  refine ⟨C (nInv * pInv) * X, -C pInv, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  generalize hc : ((m + 1 : ℕ) : R) = c at h1
  simp only [eisensteinDerivPoly, eisensteinPoly, Nat.add_sub_cancel, hc]
  calc C (nInv * pInv) * X * (C c * X ^ m) + -C pInv * (X ^ (m + 1) - C p)
      = C pInv * X ^ (m + 1) * C (nInv * c) - C pInv * X ^ (m + 1) + C (pInv * p) := by
        simp only [map_mul]; ring
    _ = 1 := by rw [h1, h2, map_one]; ring

theorem x173_sol :
    ((∀ {K : Type*} [CommRing K] (f : Jet1_3 K), jet1IsEtale f → jet1IsRegular f) ∧
     (∀ {K : Type*} [CommRing K] [Nontrivial K],
        jet1IsRegular (eisensteinJet : Jet1_3 K) ∧ ¬ jet1IsEtale (eisensteinJet : Jet1_3 K) ∧
        jet1IsRegular (branchJet : Jet1_3 K) ∧ ¬ jet1IsEtale (branchJet : Jet1_3 K))) ∧
    (∀ {A : Type*} [CommRing A] [Nontrivial A] (f : Polynomial A),
      f.Monic → f ≠ 1 → ∀ g : Polynomial A,
        ∃! rq : Polynomial A × Polynomial A,
          g = rq.1 + f * rq.2 ∧ rq.1.degree < f.degree) ∧
    (∀ {R : Type*} [CommRing R] (n : ℕ), 1 ≤ n →
      ∀ (p nInv pInv : R), nInv * (n : R) = 1 → pInv * p = 1 →
        ∃ U V : Polynomial R,
          U * eisensteinDerivPoly n + V * eisensteinPoly n p = 1) ∧
    (∀ {K : Type*} [Field K] (n : ℕ), 2 ≤ n →
      (∀ x : K, (branchJacobian n x).1 ≠ 0 ∨ (branchJacobian n x).2 ≠ 0) ∧
      (branchJacobian n (0 : K)).2 = 0 ∧
      ((n : K) = 0 → ∀ x : K, (branchJacobian n x).2 = 0)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro K _ f hf
    exact ⟨hf.1, Or.inr (Or.inr hf.2)⟩
  · intro K _ _
    refine ⟨⟨rfl, Or.inl ?_⟩, ?_, ⟨rfl, Or.inr (Or.inl ?_)⟩, ?_⟩
    · show (-1 : K) ≠ 0
      exact neg_ne_zero.mpr one_ne_zero
    · intro h
      exact h.2 rfl
    · show (-1 : K) ≠ 0
      exact neg_ne_zero.mpr one_ne_zero
    · intro h
      exact h.2 rfl
  · intro A _ _ f hf _ g
    refine ⟨(g %ₘ f, g /ₘ f), ⟨(modByMonic_add_div g f).symm, degree_modByMonic_lt g hf⟩, ?_⟩
    rintro ⟨r, q⟩ ⟨h1, h2⟩
    have hu := div_modByMonic_unique (f := g) q r hf ⟨h1.symm, h2⟩
    simp only [Prod.mk.injEq]
    exact ⟨hu.2.symm, hu.1.symm⟩
  · intro R _ n hn p nInv pInv h1 h2
    exact x173_bezout n hn p nInv pInv h1 h2
  · intro K _ n hn
    refine ⟨?_, ?_, ?_⟩
    · intro x
      left
      show (-1 : K) ≠ 0
      exact neg_ne_zero.mpr one_ne_zero
    · show (n : K) * (0 : K) ^ (n - 1) = 0
      rw [zero_pow (by omega), mul_zero]
    · intro h x
      show (n : K) * x ^ (n - 1) = 0
      rw [h, zero_mul]

end OMA.S_mo_328156

theorem OMA.solution : type_of% @OMA.S_mo_328156.main := OMA.S_mo_328156.x173_sol
