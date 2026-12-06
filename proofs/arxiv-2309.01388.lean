import OMAStatements.S_arxiv_2309_01388
import Mathlib

namespace OMA.P_arxiv_2309_01388

open LaurentPolynomial

theorem gen_poly {k : Type*} [Field k] (c d : k) (L R : ℤ) (n : ℕ)
    (hL : c ≠ 0 → 0 ≤ L) (hd : d = if L = 0 then c else 0)
    (hR : d ≠ 0 → R = 0) (hn : R.natAbs < n) :
    ∃ p : Polynomial k, Polynomial.toLaurent p = C c * T ((n : ℤ) * L + R) ∧
      Polynomial.eval 0 p = d := by
  by_cases hc : c = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [hc]
    · subst hc; split_ifs at hd <;> simp [hd]
  · have hL0 := hL hc
    rcases eq_or_lt_of_le hL0 with h0 | hpos
    · have hd' : d = c := by rw [hd, if_pos h0.symm]
      have hR0 : R = 0 := hR (by rw [hd']; exact hc)
      refine ⟨Polynomial.C c, ?_, ?_⟩
      · rw [Polynomial.toLaurent_C, ← h0, hR0]; simp
      · simp [hd']
    · have hd' : d = 0 := by rw [hd, if_neg (ne_of_gt hpos)]
      have he : (0 : ℤ) < (n : ℤ) * L + R := by
        have h1 : (n : ℤ) ≤ (n : ℤ) * L := by nlinarith
        have h2 : -R ≤ (R.natAbs : ℤ) := by omega
        omega
      obtain ⟨e, he'⟩ : ∃ e : ℕ, (e : ℤ) = (n : ℤ) * L + R := ⟨((n : ℤ) * L + R).toNat, by omega⟩
      refine ⟨Polynomial.C c * Polynomial.X ^ e, ?_, ?_⟩
      · rw [Polynomial.toLaurent_C_mul_X_pow, he']
      · have : e ≠ 0 := by omega
        simp [hd', this]

theorem solution_main : type_of% @OMA.S_arxiv_2309_01388.main := by
  intro k A _ _ _ m g l r generates x x₀ orbit weights hasLimit limitValue fixed
  refine ⟨(∑ i, (r i).natAbs) + 1, fun n hn => ?_⟩
  have hrn : ∀ i, (r i).natAbs < n := by
    intro i
    have := Finset.single_le_sum (f := fun i => (r i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hp : ∀ i, ∃ p : Polynomial k, Polynomial.toLaurent p = orbit n (g i) ∧
      Polynomial.eval 0 p = x₀ (g i) := by
    intro i
    rw [weights]
    exact gen_poly _ _ _ _ _ (hasLimit i) (limitValue i) (fixed i) (hrn i)
  set f : Polynomial k →ₐ[k] LaurentPolynomial k := Polynomial.toLaurentAlg with hf
  have finj : Function.Injective f := by
    intro a b h
    exact Polynomial.toLaurent_injective (by simpa [hf] using h)
  have hmem : ∀ a, orbit n a ∈ f.range := by
    have hle : Algebra.adjoin k (Set.range g) ≤ f.range.comap (orbit n) := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, hp1, -⟩ := hp i
      exact ⟨p, by simpa [hf] using hp1⟩
    intro a
    have : a ∈ Algebra.adjoin k (Set.range g) := by rw [generates]; trivial
    exact hle this
  let E := AlgEquiv.ofInjective f finj
  let ext : A →ₐ[k] Polynomial k :=
    (E.symm : f.range →ₐ[k] Polynomial k).comp ((orbit n).codRestrict f.range hmem)
  have hext : ∀ a, f (ext a) = orbit n a := by
    intro a
    have h1 := AlgEquiv.ofInjective_apply f finj (E.symm ((orbit n).codRestrict f.range hmem a))
    have h2 : E (E.symm ((orbit n).codRestrict f.range hmem a)) =
        (orbit n).codRestrict f.range hmem a := E.apply_symm_apply _
    have h3 : ((E (E.symm ((orbit n).codRestrict f.range hmem a)) : f.range) :
        LaurentPolynomial k) = orbit n a := by rw [h2]; rfl
    rw [← h3]
    exact h1.symm
  refine ⟨ext, ?_, ?_⟩
  · exact AlgHom.ext fun a => hext a
  · apply AlgHom.ext_of_adjoin_eq_top generates
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp1, hp2⟩ := hp i
    have : ext (g i) = p := by
      apply finj
      rw [hext]
      simpa [hf] using hp1.symm
    simp [this, hp2]

end OMA.P_arxiv_2309_01388

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388.main :=
  OMA.P_arxiv_2309_01388.solution_main
