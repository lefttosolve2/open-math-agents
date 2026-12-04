import OMAStatements.S_arxiv_2309_01388
import Mathlib

open LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388.main := by
  intro k A _ _ _ m g l r generates x x₀ orbit weights hasLimit limitValue fixed
  refine ⟨(Finset.univ.sup fun i => (r i).natAbs) + 1, fun n hn => ?_⟩
  have hr : ∀ i, (r i).natAbs < n := by
    intro i
    have : (r i).natAbs ≤ Finset.univ.sup fun i => (r i).natAbs :=
      Finset.le_sup (f := fun i => (r i).natAbs) (Finset.mem_univ i)
    omega
  -- each generator lands on a polynomial monomial
  have hmono : ∀ i, ∃ e : ℕ, orbit n (g i) = Polynomial.toLaurent
      (Polynomial.C (x (g i)) * Polynomial.X ^ e) ∧
      x₀ (g i) = Polynomial.aeval (0 : k) (Polynomial.C (x (g i)) * Polynomial.X ^ e) := by
    intro i
    by_cases hx : x (g i) = 0
    · refine ⟨0, ?_, ?_⟩
      · rw [weights, hx]; simp
      · rw [limitValue, hx]; simp
    · have hl := hasLimit i hx
      have hri := hr i
      rcases eq_or_lt_of_le hl with h0 | hpos
      · have hr0 : r i = 0 := by
          apply fixed i
          rw [limitValue, if_pos h0.symm]; exact hx
        refine ⟨0, ?_, ?_⟩
        · rw [weights, ← h0, hr0]; simp
        · rw [limitValue, if_pos h0.symm]; simp
      · have he : 0 < (n : ℤ) * l i + r i := by
          have h1 : (n : ℤ) ≤ (n : ℤ) * l i := by nlinarith
          have h2 : -(r i) < (n : ℤ) := by omega
          linarith
        refine ⟨((n : ℤ) * l i + r i).toNat, ?_, ?_⟩
        · rw [weights, Polynomial.toLaurent_C_mul_X_pow, Int.toNat_of_nonneg he.le]
        · rw [limitValue, if_neg (ne_of_gt hpos)]
          have : ((n : ℤ) * l i + r i).toNat ≠ 0 := by omega
          simp [zero_pow this]
  have hrange : ∀ a, orbit n a ∈ (Polynomial.toLaurentAlg : Polynomial k →ₐ[k] _).range := by
    intro a
    have ha : a ∈ Algebra.adjoin k (Set.range g) := by rw [generates]; trivial
    have : Algebra.adjoin k (Set.range g) ≤
        (Polynomial.toLaurentAlg.range).comap (orbit n) := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨e, he, -⟩ := hmono i
      exact ⟨_, he.symm⟩
    exact this ha
  have inj : Function.Injective (Polynomial.toLaurentAlg : Polynomial k →ₐ[k] k[T;T⁻¹]) := by
    rw [Polynomial.coe_toLaurentAlg]; exact Polynomial.toLaurent_injective
  let ext := (AlgEquiv.ofInjective _ inj).symm.toAlgHom.comp ((orbit n).codRestrict _ hrange)
  have hcomp : Polynomial.toLaurentAlg.comp ext = orbit n := by
    refine AlgHom.ext fun a => ?_
    show Polynomial.toLaurentAlg ((AlgEquiv.ofInjective _ inj).symm
      ((orbit n).codRestrict _ hrange a)) = orbit n a
    have h := congrArg Subtype.val
      ((AlgEquiv.ofInjective _ inj).apply_symm_apply ((orbit n).codRestrict _ hrange a))
    rw [AlgEquiv.ofInjective_apply] at h
    exact h
  refine ⟨ext, hcomp, ?_⟩
  apply AlgHom.ext_of_adjoin_eq_top generates
  rintro _ ⟨i, rfl⟩
  obtain ⟨e, he, he0⟩ := hmono i
  have hext : ext (g i) = Polynomial.C (x (g i)) * Polynomial.X ^ e := by
    apply inj
    have := congrArg (fun φ => φ (g i)) hcomp
    simp only [AlgHom.comp_apply] at this
    rw [this, he]; rfl
  simp only [AlgHom.comp_apply]
  rw [hext, he0]
