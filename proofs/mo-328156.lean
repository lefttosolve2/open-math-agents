import OMAStatements.S_mo_328156
import Mathlib

namespace OMA.Sol328156
open OMA.S_mo_328156 Polynomial

theorem divpart {A : Type*} [CommRing A] [Nontrivial A] (f : Polynomial A)
    (hf : f.Monic) (_ : f ≠ 1) (g : Polynomial A) :
    ∃! rq : Polynomial A × Polynomial A, g = rq.1 + f * rq.2 ∧ rq.1.degree < f.degree := by
  refine ⟨(g %ₘ f, g /ₘ f), ⟨(modByMonic_add_div g f).symm, ?_⟩, ?_⟩
  · have h1 : f ≠ 1 := ‹_›
    by_cases h0 : f.degree = 0
    · exact absurd (eq_one_of_monic_natDegree_zero hf (natDegree_eq_of_degree_eq_some h0)) h1
    · exact degree_modByMonic_lt g hf
  · rintro ⟨r, q⟩ ⟨hg, hr⟩
    have := (div_modByMonic_unique (f := g) q r hf ⟨hg.symm, hr⟩)
    simp only [Prod.mk.injEq]
    exact ⟨this.2.symm, this.1.symm⟩

end OMA.Sol328156

/-- Jet facts are by inspection; division by a monic is `modByMonic`/`divByMonic` with uniqueness;
`U = pInv·nInv·X`, `V = -pInv` give the Bezout identity; the Jacobian facts are direct. -/
theorem OMA.solution : type_of% @OMA.S_mo_328156.main := by
  open OMA.S_mo_328156 Polynomial in
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro K _ f hf; exact ⟨hf.1, Or.inr (Or.inr hf.2)⟩
  · intro K _ _
    simp [jet1IsRegular, jet1IsEtale, eisensteinJet, branchJet]
  · intro A _ _ f hf h1 g; exact OMA.Sol328156.divpart f hf h1 g
  · intro R _ n hn p nInv pInv hn' hp
    refine ⟨C (pInv * nInv) * X, -C pInv, ?_⟩
    simp only [eisensteinDerivPoly, eisensteinPoly]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e1 : (C (pInv * nInv) * X * (C ((m + 1 : ℕ) : R) * X ^ m) : Polynomial R)
        = C (pInv * (nInv * ((m + 1 : ℕ) : R))) * X ^ (m + 1) := by
      simp only [C_mul, pow_succ]; ring
    rw [e1, hn', mul_one]
    have e2 : (-C pInv * (X ^ (m + 1) - C p) : Polynomial R) = C (pInv * p) - C pInv * X ^ (m + 1) := by
      simp only [C_mul]; ring
    rw [e2, hp, C_1]; ring
  · intro K _ n hn
    refine ⟨fun x => Or.inl (by simp [branchJacobian]), ?_, ?_⟩
    · simp only [branchJacobian]
      rw [zero_pow (by omega), mul_zero]
    · intro h x; simp [branchJacobian, h]
