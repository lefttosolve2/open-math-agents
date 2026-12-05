import OMAStatements.S_mo_208017
import Mathlib

namespace Mo208017

open OMA.S_mo_208017
open scoped DirectSum

private lemma aeval_component_eight (φ : Fin 2 → Level11Form 2) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.totalDegree ≤ 2) :
    (MvPolynomial.aeval (fun i => DirectSum.of Level11Form 2 (φ i)) P) 8 = 0 := by
  rw [P.as_sum, map_sum, DirectSum.sum_apply]
  refine Finset.sum_eq_zero (fun d hd => ?_)
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, DirectSum.smul_apply]
  have hd_deg : d 0 + d 1 ≤ 2 := by
    have h1 : d.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
    have h2 : d.sum (fun _ e => e) = d 0 + d 1 := by
      simp [Finsupp.sum_fintype, Fin.sum_univ_two]
    omega
  have hprod : (d.prod fun i k => (DirectSum.of Level11Form 2 (φ i)) ^ k) 8 = 0 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    have hpow : ∀ (f : Level11Form 2) (k : ℕ),
        ∃ g : Level11Form (2 * (k : ℤ)), (DirectSum.of Level11Form 2 f) ^ k = DirectSum.of Level11Form (2 * (k : ℤ)) g := by
      intro f k
      induction k with
      | zero =>
        change ∃ g : Level11Form 0, (DirectSum.of Level11Form 2 f) ^ 0 = DirectSum.of Level11Form 0 g
        exact ⟨GradedMonoid.GOne.one, by rw [pow_zero]; rfl⟩
      | succ k ih =>
        obtain ⟨g, hg⟩ := ih
        rw [pow_succ, hg, DirectSum.of_mul_of]
        have hidx : 2 * (k : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        exact ⟨hidx ▸ GradedMonoid.GMul.mul g f, by cases hidx; rfl⟩
    obtain ⟨g0, hg0⟩ := hpow (φ 0) (d 0)
    obtain ⟨g1, hg1⟩ := hpow (φ 1) (d 1)
    rw [hg0, hg1, DirectSum.of_mul_of]
    have hne : (2 * (d 0 : ℤ) + 2 * (d 1 : ℤ)) ≠ (8 : ℤ) := by omega
    exact DirectSum.of_eq_of_ne _ _ _ hne.symm
  rw [hprod, smul_zero]

private theorem proof_main :
    ∀ (φ : Fin 2 → Level11Form 2) (C : Level11Form 4) (P : MvPolynomial (Fin 2) ℂ),
      C ≠ 0 → P.totalDegree = 2 →
        (DirectSum.of Level11Form 4 C) ^ 2 ≠
          MvPolynomial.aeval (fun i => DirectSum.of Level11Form 2 (φ i)) P := by
  intro φ C P hC hP heq
  have h8 := congrArg (fun x : ⨁ k : ℤ, Level11Form k => x 8) heq
  rw [aeval_component_eight φ P hP.le] at h8
  rw [sq, DirectSum.of_mul_of] at h8
  have hmul_zero : GradedMonoid.GMul.mul C C = 0 := by
    simpa [DirectSum.of_eq_same] using h8
  apply hC
  ext z
  have hz : (GradedMonoid.GMul.mul C C) z = 0 := by rw [hmul_zero]; rfl
  have hsq : C z * C z = 0 := hz
  exact mul_self_eq_zero.mp hsq

end Mo208017

theorem OMA.solution : type_of% @OMA.S_mo_208017.main := Mo208017.proof_main
